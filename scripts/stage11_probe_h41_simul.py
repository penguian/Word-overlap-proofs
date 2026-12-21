#!/usr/bin/env python3
"""
Stage 11 Probe 2b: H4.1 Simultaneous Target-Free Deletion Probe on `Rect11Norm3`.

Tests whether simultaneous left-or-right target-free segment deletions on `(X, Y)`
(preserving `Rect11Norm3` up to the Klein four-group of swap-and-reversal symmetries)
reduce the 31 previously irreducible `Rect11Norm3` examples, and sweeps `q in (3, 4)`
with `max(mX, mY) >= 2*d* + 5`.
"""

from __future__ import annotations

import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from pysat.solvers import Cadical195
from stage11_probe_pair11 import (
    STAR,
    build_rect11_cnf,
    check_rect11,
    drop_seg,
    fmt_word,
)


def parse_word(s: str) -> tuple[int, ...]:
    return tuple(STAR if ch == "*" else int(ch) for ch in s)


def check_rect11_up_to_sym(
    X: tuple[int, ...],
    Y: tuple[int, ...],
    dstar: int,
    blocked_cols: tuple[int, ...] = (0, 1, 2),
) -> tuple[bool, str]:
    mX, mY = len(X), len(Y)
    if mX < 2 * dstar + 1 or mY < 2 * dstar + 1:
        return False, "len"
    if max(mX, mY) < 2 * dstar + 3:
        return False, "small"
    sxs = [i for i, v in enumerate(X) if v == STAR]
    sys_ = [j for j, v in enumerate(Y) if v == STAR]
    if len(sxs) != 1 or len(sys_) != 1:
        return False, "stars"
    sx, sy = sxs[0], sys_[0]
    if min(sx, mX - 1 - sx, sy, mY - 1 - sy) != dstar:
        return False, "minDist"
    if mX == mY and sx == sy:
        return False, "sym_eq"

    rX, rY = X[::-1], Y[::-1]
    for A, B in ((X, Y), (Y, X), (rX, rY), (rY, rX)):
        sA = A.index(STAR)
        sB = B.index(STAR)
        if sB == dstar and sA >= dstar:
            delta0 = sA - dstar
            if check_rect11(A, B, dstar, delta0, blocked_cols=blocked_cols)[0]:
                return True, "ok"
    return False, "no_sym_ok"


def target_free_cuts(W: tuple[int, ...], s: int, dstar: int) -> list[tuple[str, int, int]]:
    """Return all target-free deletions (side, cut, p) keeping len >= 2*dstar+1."""
    m = len(W)
    max_p = m - (2 * dstar + 1)
    if max_p < 1:
        return []
    out: list[tuple[str, int, int]] = []
    # Left of star: cut + p <= s
    for p in range(1, min(max_p, s) + 1):
        for cut in range(0, s - p + 1):
            out.append(("L", cut, p))
    # Right of star: cut >= s + 1
    right_len = m - 1 - s
    for p in range(1, min(max_p, right_len) + 1):
        for cut in range(s + 1, m - p + 1):
            out.append(("R", cut, p))
    return out


def find_contraction(
    X: tuple[int, ...],
    Y: tuple[int, ...],
    dstar: int,
    blocked_cols: tuple[int, ...] = (0, 1, 2),
) -> tuple[str, tuple] | None:
    mX, mY = len(X), len(Y)
    sx = X.index(STAR)
    sy = Y.index(STAR)
    cutsX = target_free_cuts(X, sx, dstar)
    cutsY = target_free_cuts(Y, sy, dstar)

    # 1. Single-word left-or-right target-free deletion
    for side, cut, p in cutsX:
        if max(mX - p, mY) < 2 * dstar + 3:
            continue
        Xp = drop_seg(X, cut, p)
        if check_rect11_up_to_sym(Xp, Y, dstar, blocked_cols)[0]:
            return (f"single_X_{side}", (cut, p))
    for side, cut, p in cutsY:
        if max(mX, mY - p) < 2 * dstar + 3:
            continue
        Yp = drop_seg(Y, cut, p)
        if check_rect11_up_to_sym(X, Yp, dstar, blocked_cols)[0]:
            return (f"single_Y_{side}", (cut, p))

    # Group by (side, p) for simultaneous search
    by_p_X: dict[int, list[tuple[str, int, tuple[int, ...]]]] = {}
    for side, cut, p in cutsX:
        by_p_X.setdefault(p, []).append((side, cut, drop_seg(X, cut, p)))
    by_p_Y: dict[int, list[tuple[str, int, tuple[int, ...]]]] = {}
    for side, cut, p in cutsY:
        by_p_Y.setdefault(p, []).append((side, cut, drop_seg(Y, cut, p)))

    # 2. Simultaneous equal-length pX = pY = p
    for p in sorted(set(by_p_X) & set(by_p_Y)):
        if max(mX - p, mY - p) < 2 * dstar + 3:
            continue
        for sX, cX, Xp in by_p_X[p]:
            for sY, cY, Yp in by_p_Y[p]:
                if check_rect11_up_to_sym(Xp, Yp, dstar, blocked_cols)[0]:
                    return (f"simul_eq_{sX}{sY}", (cX, cY, p))

    # 3. Simultaneous arbitrary-length pX != pY
    for pX, xs in by_p_X.items():
        for pY, ys in by_p_Y.items():
            if pX == pY:
                continue
            if max(mX - pX, mY - pY) < 2 * dstar + 3:
                continue
            for sX, cX, Xp in xs:
                for sY, cY, Yp in ys:
                    if check_rect11_up_to_sym(Xp, Yp, dstar, blocked_cols)[0]:
                        return (f"simul_diff_{sX}{sY}", (cX, pX, cY, pY))

    return None


def main() -> None:
    t0 = time.monotonic()

    # Sanity check on known witness
    cnf_chk, dec_chk, _ = build_rect11_cnf(7, 7, 2, 2, q=4, blocked_cols=(0, 1, 2), reach_cols=(0, 1, 2))
    with Cadical195(bootstrap_with=cnf_chk.clauses) as sc:
        assert sc.solve(), "Sanity check failed!"
        Xw, Yw = dec_chk(sc.get_model())
        assert check_rect11_up_to_sym(Xw, Yw, 2, (0, 1, 2))[0], f"Sym sanity failed on {Xw}, {Yw}"
    print(f"Sanity check OK: ({fmt_word(Xw)}, {fmt_word(Yw)})")

    print("\n=== Explicit test on two previously irreducible examples ===")
    explicit = [
        (1, 7, 7, 4, "02212*2", "2*20221"),
        (1, 8, 4, 2, "120*2002", "0*20"),
    ]
    for dstar, mX, mY, delta0, sx_s, sy_s in explicit:
        X, Y = parse_word(sx_s), parse_word(sy_s)
        ok, why = check_rect11(X, Y, dstar, delta0, (0, 1, 2))
        print(f"  ({dstar},{mX},{mY},{delta0}, '{sx_s}', '{sy_s}') valid={ok} ({why})")
        if ok:
            res = find_contraction(X, Y, dstar, (0, 1, 2))
            if res is None:
                print("    -> STILL IRREDUCIBLE")
            else:
                kind, info = res
                if kind.startswith("single_X"):
                    cut, p = info
                    Xp = drop_seg(X, cut, p)
                    print(f"    -> {kind} cut={cut} p={p} => ('{fmt_word(Xp)}', '{fmt_word(Y)}')")
                elif kind.startswith("single_Y"):
                    cut, p = info
                    Yp = drop_seg(Y, cut, p)
                    print(f"    -> {kind} cut={cut} p={p} => ('{fmt_word(X)}', '{fmt_word(Yp)}')")
                elif kind.startswith("simul_eq"):
                    cX, cY, p = info
                    Xp, Yp = drop_seg(X, cX, p), drop_seg(Y, cY, p)
                    print(f"    -> {kind} cX={cX} cY={cY} p={p} => ('{fmt_word(Xp)}', '{fmt_word(Yp)}')")
                else:
                    cX, pX, cY, pY = info
                    Xp, Yp = drop_seg(X, cX, pX), drop_seg(Y, cY, pY)
                    print(f"    -> {kind} cX={cX},pX={pX} cY={cY},pY={pY} => ('{fmt_word(Xp)}', '{fmt_word(Yp)}')")

    print("\n=== Full H4.1 simultaneous deletion sweep ===")
    for q in (3, 4):
        total = 0
        single = 0
        simul_eq = {"LL": 0, "LR": 0, "RL": 0, "RR": 0}
        simul_diff = 0
        irred = 0
        irred_ex: list[tuple] = []
        simul_ex: list[tuple] = []

        for dstar in (1, 2):
            for mX in range(2 * dstar + 3, 2 * dstar + 7):
                for mY in range(2 * dstar + 1, min(mX, 2 * dstar + 6) + 1):
                    if max(mX, mY) < 2 * dstar + 5:
                        continue
                    for delta0 in range(0, mX - 2 * dstar):
                        if delta0 == 0 and not (mY < mX):
                            continue
                        cnf, decode, block_cl = build_rect11_cnf(
                            mX, mY, dstar, delta0, q=q,
                            blocked_cols=(0, 1, 2), reach_cols=(0, 1, 2),
                        )
                        with Cadical195(bootstrap_with=cnf.clauses) as s:
                            seen = 0
                            while seen < 10 and s.solve():
                                X, Y = decode(s.get_model())
                                s.add_clause(block_cl(X, Y))
                                if not check_rect11(X, Y, dstar, delta0, (0, 1, 2))[0]:
                                    continue
                                seen += 1
                                total += 1
                                res = find_contraction(X, Y, dstar, (0, 1, 2))
                                if res is None:
                                    irred += 1
                                    if len(irred_ex) < 5:
                                        irred_ex.append((dstar, mX, mY, delta0, fmt_word(X), fmt_word(Y)))
                                else:
                                    kind, info = res
                                    if kind.startswith("single_"):
                                        single += 1
                                    elif kind.startswith("simul_eq_"):
                                        pair = kind[-2:]
                                        simul_eq[pair] += 1
                                        if len(simul_ex) < 3:
                                            simul_ex.append((dstar, mX, mY, delta0, fmt_word(X), fmt_word(Y), kind, info))
                                    elif kind.startswith("simul_diff_"):
                                        simul_diff += 1
                                        if len(simul_ex) < 3:
                                            simul_ex.append((dstar, mX, mY, delta0, fmt_word(X), fmt_word(Y), kind, info))

        eq_sum = sum(simul_eq.values())
        print(
            f"q={q}: total={total}, single={single}, "
            f"simul_eq={eq_sum} {simul_eq}, simul_diff={simul_diff}, irreducible={irred}"
        )
        for ex in simul_ex:
            print("  SIMUL EX:", ex)
        for ex in irred_ex:
            print("  IRRED EX:", ex)

    print(f"\nElapsed: {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
