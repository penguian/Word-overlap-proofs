#!/usr/bin/env python3
"""Cancellable CaDiCaL 1.9.5 timeout helpers for PySAT probes.

In ``python-sat`` 1.9.dev25, ``Cadical195.interrupt()`` raises
``NotImplementedError``. These helpers run CaDiCaL inside a child process so
wall-clock deadlines terminate stalled ``solve()`` calls cleanly.
"""

from __future__ import annotations

import multiprocessing
import threading
import time
from multiprocessing.connection import Connection
from typing import Any, Callable

from pysat.solvers import Cadical195


def _mp_context() -> multiprocessing.context.BaseContext:
    if "fork" in multiprocessing.get_all_start_methods():
        return multiprocessing.get_context("fork")
    return multiprocessing.get_context()


def _terminate_process(proc: multiprocessing.Process) -> None:
    if proc.is_alive():
        proc.terminate()
        proc.join(timeout=1.0)
    if proc.is_alive():
        proc.kill()
        proc.join(timeout=1.0)


def _cadical_oneshot_worker(
    conn: Connection,
    clauses: list[list[int]],
    assumptions: list[int] | None,
) -> None:
    try:
        with Cadical195(bootstrap_with=clauses) as solver:
            if assumptions:
                sat = bool(solver.solve(assumptions=assumptions))
            else:
                sat = bool(solver.solve())
            model = list(solver.get_model()) if sat else None
        conn.send(("ok", sat, model))
    except BaseException as exc:  # pragma: no cover - propagated to parent
        conn.send(("err", exc, None))
    finally:
        conn.close()


def solve_cadical_with_timeout(
    clauses: list[list[int]],
    assumptions: list[int] | None = None,
    timeout_s: float | None = None,
    cancel_event: threading.Event | None = None,
) -> tuple[bool | None, list[int] | None]:
    """Solve ``clauses`` with ``Cadical195`` under a hard timeout or cancel event.

    Returns ``(True, model)`` for SAT, ``(False, None)`` for UNSAT, and
    ``(None, None)`` on timeout or cancellation.
    """
    if cancel_event is not None and cancel_event.is_set():
        return None, None
    if timeout_s is not None and timeout_s <= 0:
        return None, None
    if timeout_s is None and cancel_event is None:
        with Cadical195(bootstrap_with=clauses) as solver:
            if assumptions:
                sat = bool(solver.solve(assumptions=assumptions))
            else:
                sat = bool(solver.solve())
            model = list(solver.get_model()) if sat else None
        return sat, model

    ctx = _mp_context()
    parent_conn, child_conn = ctx.Pipe(duplex=False)
    proc = ctx.Process(
        target=_cadical_oneshot_worker,
        args=(child_conn, clauses, assumptions),
        daemon=False,
    )
    proc.start()
    child_conn.close()
    deadline = None if timeout_s is None else (time.monotonic() + timeout_s)
    try:
        while True:
            if cancel_event is not None and cancel_event.is_set():
                _terminate_process(proc)
                return None, None
            if deadline is not None:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    _terminate_process(proc)
                    return None, None
                wait_slice = min(0.05, remaining)
            else:
                wait_slice = 0.05
            if parent_conn.poll(wait_slice):
                break
        status, sat, model = parent_conn.recv()
        proc.join(timeout=1.0)
        if status == "err":
            raise sat
        return sat, model
    finally:
        parent_conn.close()
        _terminate_process(proc)


def _cegar_loop_worker(conn: Connection) -> None:
    try:
        while True:
            msg = conn.recv()
            if msg is None:
                break
            fn, args, deadline = msg
            try:
                result = fn(*args, deadline=deadline)
                conn.send(("ok", result))
            except BaseException as exc:
                conn.send(("err", exc))
    except EOFError:
        pass
    finally:
        conn.close()


class CancellableCegarWorker:
    """Reusable child process executing CEGAR tasks under hard deadlines."""

    def __init__(self) -> None:
        self._ctx = _mp_context()
        self._proc: multiprocessing.Process | None = None
        self._conn: Connection | None = None

    def _ensure_started(self) -> None:
        if self._proc is not None and self._proc.is_alive():
            return
        self.close()
        parent_conn, child_conn = self._ctx.Pipe(duplex=True)
        proc = self._ctx.Process(
            target=_cegar_loop_worker,
            args=(child_conn,),
            daemon=False,
        )
        proc.start()
        child_conn.close()
        self._proc = proc
        self._conn = parent_conn

    def close(self) -> None:
        conn, proc = self._conn, self._proc
        self._conn = None
        self._proc = None
        if conn is not None:
            try:
                if proc is not None and proc.is_alive():
                    conn.send(None)
            except (BrokenPipeError, OSError):
                pass
            finally:
                conn.close()
        if proc is not None:
            proc.join(timeout=0.5)
            _terminate_process(proc)

    def _kill(self) -> None:
        conn, proc = self._conn, self._proc
        self._conn = None
        self._proc = None
        if conn is not None:
            conn.close()
        if proc is not None:
            _terminate_process(proc)

    def __enter__(self) -> CancellableCegarWorker:
        self._ensure_started()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def run_task(
        self,
        fn: Callable[..., tuple[str, Any, int]],
        args: tuple[Any, ...],
        deadline: float | None,
    ) -> tuple[str, Any, int]:
        """Run ``fn(*args, deadline=deadline)``, returning TIMEOUT if past deadline."""
        if deadline is not None:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return "TIMEOUT", None, 0
        else:
            remaining = None

        self._ensure_started()
        assert self._conn is not None
        self._conn.send((fn, args, deadline))

        if remaining is not None:
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not self._conn.poll(remaining):
                self._kill()
                return "TIMEOUT", None, 0

        try:
            status, payload = self._conn.recv()
        except EOFError as exc:
            self._kill()
            raise RuntimeError("CEGAR worker exited unexpectedly") from exc

        if status == "err":
            raise payload
        return payload
