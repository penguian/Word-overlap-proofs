#!/usr/bin/env python3
"""
Stage 8 SAT probes for equal-length quadrant ceilings (`XX <= 2`, `XY + YX <= 2`,
`XX + YY <= 3` disjoint) and `2H_single` (`|S| = 1` with `ShellReach2`), pushing up
to `m = 12..16` with canonical colour-symmetry breaking.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import time

from stage7_eq_len_regime2 import (
    build_eq_len_cnf,
    extract_vals,
    solve_cnf_timed,
    verify_eq_len_model,
)


def run_quad_task(task: tuple) -> dict:
    (
        suite,
        label,
        m,
        dstar,
        q,
        single_star,
        require_star_conn,
        reach2_cols,
        color_conn_cols,
        query_kind,
        timeout_s,
    ) = task

    base = build_eq_len_cnf(
        m,
        dstar,
        q,
        single_star=single_star,
        require_uvz=False,
        require_star_conn=require_star_conn,
        reach2_cols=reach2_cols,
        color_conn_cols=color_conn_cols,
    )
    cnf = base["cnf"]
    blk_col = base["blk_col"]
    blk_E_col = base["blk_E_col"]

    if query_kind == "XX3":
        min_block_k = 3
        for c in (0, 1, 2):
            cnf.append([blk_E_col[(0, c)]])
    elif query_kind == "XY3":
        min_block_k = 3
        for c in (0, 1, 2):
            cnf.append([blk_E_col[(1, c)]])
    elif query_kind == "Cross3":
        min_block_k = 3
        for c in (0, 1, 2):
            cnf.append([blk_E_col[(1, c)], blk_E_col[(2, c)]])
    elif query_kind == "XX2_YY2":
        min_block_k = 4
        cnf.append([blk_E_col[(0, 0)]])
        cnf.append([blk_E_col[(0, 1)]])
        cnf.append([blk_E_col[(3, 2)]])
        cnf.append([blk_E_col[(3, 3)]])
    elif query_kind == "blk4":
        min_block_k = 4
        for c in (0, 1, 2, 3):
            cnf.append([blk_col[c]])
    else:
        raise ValueError(query_kind)

    status, model, dt = solve_cnf_timed(cnf, timeout_s)
    desc = ""
    if status == "SAT":
        vals = extract_vals(model, base["x"], q)
        desc, info = verify_eq_len_model(
            m,
            dstar,
            q,
            vals,
            require_star_conn=require_star_conn,
            require_reach2_cols=reach2_cols,
            require_color_conn_cols=color_conn_cols,
            min_block_k=min_block_k,
            single_star=single_star,
            require_uvz=False,
        )
        if query_kind == "XX3":
            assert len(info["blk_by_E"][0]) >= 3
        elif query_kind == "XY3":
            assert len(info["blk_by_E"][1]) >= 3
        elif query_kind == "Cross3":
            assert len(info["blk_by_E"][1] | info["blk_by_E"][2]) >= 3
        elif query_kind == "XX2_YY2":
            assert len(info["blk_by_E"][0]) >= 2
            assert len(info["blk_by_E"][3]) >= 2
            assert len(info["blk_by_E"][0] | info["blk_by_E"][3]) >= 4

    return {
        "suite": suite,
        "label": label,
        "m": m,
        "dstar": dstar,
        "q": q,
        "status": status,
        "dt": dt,
        "desc": desc,
    }


def valid_dstars(m: int, max_d: int | None = None) -> list[int]:
    ds = [d for d in range(1, m) if 2 * d + 3 <= m]
    if max_d is not None:
        ds = [d for d in ds if d <= max_d]
    return ds


def main() -> None:
    t0 = time.monotonic()
    tasks = []
    R4 = frozenset({0, 1, 2, 3})
    R3 = frozenset({0, 1, 2})
    C3 = frozenset({3})
    EMPTY = frozenset()

    # Suite A: XX >= 3 in Square Regime 2
    for m in range(12, 17):
        for d in valid_dstars(m, 3):
            tasks.append(("SuiteA_XX3", "XX3_allreach", m, d, 4, False, True, R4, EMPTY, "XX3", 45.0))
    for m in range(12, 16):
        for d in valid_dstars(m, 3):
            tasks.append(("SuiteA_XX3", "XX3_3reach_cc3", m, d, 4, False, True, R3, C3, "XX3", 45.0))
    for m in range(6, 14):
        for d in valid_dstars(m, 3):
            tasks.append(("SuiteA_XX3", "XX3_starconn_only", m, d, 4, False, True, EMPTY, EMPTY, "XX3", 20.0))

    # Suite B: XY + YX >= 3 and XY >= 3
    for m in range(12, 15):
        for d in valid_dstars(m, 3):
            tasks.append(("SuiteB_Cross3", "Cross3_allreach", m, d, 4, False, True, R4, EMPTY, "Cross3", 45.0))
    for m in range(5, 13):
        for d in valid_dstars(m, 3):
            tasks.append(("SuiteB_Cross3", "Cross3_3reach_cc3", m, d, 4, False, True, R3, C3, "Cross3", 30.0))
            tasks.append(("SuiteB_Cross3", "Cross3_starconn_only", m, d, 4, False, True, EMPTY, EMPTY, "Cross3", 20.0))
            tasks.append(("SuiteB_Cross3", "Cross3_raw", m, d, 4, False, False, EMPTY, EMPTY, "Cross3", 20.0))
    for m in range(5, 17):
        for d in valid_dstars(m, 3):
            tasks.append(("SuiteB_Cross3", "XY3_allreach", m, d, 4, False, True, R4, EMPTY, "XY3", 30.0))

    # Suite C: XX = 2, YY = 2 Disjoint
    for m in range(5, 16):
        for d in valid_dstars(m, 4):
            tasks.append(("SuiteC_XX2_YY2", "XX2_YY2_full", m, d, 4, False, True, R4, EMPTY, "XX2_YY2", 30.0))
    for m in range(5, 13):
        for d in valid_dstars(m, 3):
            tasks.append(("SuiteC_XX2_YY2", "XX2_YY2_starconn_only", m, d, 4, False, True, EMPTY, EMPTY, "XX2_YY2", 20.0))

    # Suite D: 2H_single WITH ShellReach2
    for m in range(5, 17):
        for d in valid_dstars(m):
            tasks.append(("SuiteD_2H_single", "2H_single_blk4_q4", m, d, 4, True, False, R4, EMPTY, "blk4", 25.0))
            tasks.append(("SuiteD_2H_single", "2H_single_XX3_q4", m, d, 4, True, False, R4, EMPTY, "XX3", 20.0))
    for m in range(5, 15):
        for d in valid_dstars(m):
            tasks.append(("SuiteD_2H_single", "2H_single_blk4_q5", m, d, 5, True, False, R4, frozenset({4}), "blk4", 25.0))

    print(f"Dispatching {len(tasks)} Stage 8 SAT tasks...", flush=True)
    results = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(run_quad_task, t) for t in tasks]
        for fut in as_completed(futs):
            results.append(fut.result())

    by_suite: dict[str, list[dict]] = {}
    for r in results:
        by_suite.setdefault(r["suite"], []).append(r)

    for suite in sorted(by_suite):
        print(f"\n=== {suite} ===", flush=True)
        rows = sorted(by_suite[suite], key=lambda r: (r["label"], r["m"], r["dstar"]))
        for r in rows:
            extra = f" -> {r['desc']}" if r["desc"] else ""
            print(f"  {r['label']:24s} m={r['m']:2d} d*={r['dstar']} : {r['status']:7s} ({r['dt']:.2f}s){extra}", flush=True)

    print(f"\nTotal Stage 8 runtime: {time.monotonic() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
