#!/usr/bin/env python3
"""
Stage 10 deep SAT analysis for Square Regime 2:
  - Suite 1: Remaining `2H_single` (`UVZ`) base cases:
      * `1a_short_pV_YX`: `1 <= pV <= d*`, NO `ShellReach2`, `blk = 4` & `YX` blocked colour counts.
      * `1b_subcase2c`: minimal `pV` of `V` with `L - d* < 2*pV <= L + d* + 1`,
        checking `blk = 4` (`q = 4, 5`) and `blk = 3` (`ColorConn({3})`, with/without `YY(pV) in F`).
      * `1c_case3_no_V_period`: `V` has NO period `p <= L - d* - 1`, checking `blk = 4` (`q = 4, 5`)
        and `blk = 3` WITH `ShellReach2({0, 1, 2})` and `ColorConn({3})`.
  - Suite 2: `XX2_YY2` & `1c_overlap3` `ShellReach2` obstruction and `XX2_YY1` anatomy.
  - Suite 3: `WideOnly_blk3` WITH `ShellReach2({0, 1, 2})` + `ColorConn({3})` in `2*d*+3 <= m <= 4*d*+4`.
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import time
from pysat.solvers import Cadical195

from stage4_unequal_len_sat_probes import unequal_pos_dist_own
from stage7_eq_len_regime2 import (
    build_eq_len_cnf,
    extract_vals,
    get_eq_len_shifts,
    get_shift_pairs,
    verify_eq_len_model,
)


def solve_cadical(cnf) -> tuple[str, list[int] | None, float]:
    t0 = time.monotonic()
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        res = solver.solve()
        dt = time.monotonic() - t0
        if res is True:
            return "SAT", solver.get_model(), dt
        return "UNSAT", None, dt


def valid_dstars(m: int, max_d: int | None = None) -> list[int]:
    ds = [d for d in range(1, m) if 2 * d + 3 <= m]
    if max_d is not None:
        ds = [d for d in ds if d <= max_d]
    return ds


def run_suite1_task(task: tuple) -> dict:
    kind, m, dstar, q, p_arg = task
    EMPTY = frozenset()
    R3 = frozenset({0, 1, 2})
    R4 = frozenset({0, 1, 2, 3})
    L = m - dstar - 1

    if kind == "1a_short_pV_blk4":
        base = build_eq_len_cnf(
            m, dstar, q, single_star=True, require_uvz=True,
            require_star_conn=False, reach2_cols=EMPTY, color_conn_cols=EMPTY,
        )
        cnf = base["cnf"]
        pvs = [base["fm"][(1, dstar + 1 + p)] for p in range(1, dstar + 1) if dstar + 1 + p < m]
        cnf.append(pvs)
        for c in (0, 1, 2, 3):
            cnf.append([base["blk_col"][c]])
        min_blk = 4
        rcols, ccols = EMPTY, EMPTY
    elif kind == "1a_short_pV_YX":
        # p_arg is target count k in {1, 2, 3} of distinct YX-blocked colours (any r >= 1)
        base = build_eq_len_cnf(
            m, dstar, q, single_star=True, require_uvz=True,
            require_star_conn=False, reach2_cols=EMPTY, color_conn_cols=EMPTY,
        )
        cnf = base["cnf"]
        pvs = [base["fm"][(1, dstar + 1 + p)] for p in range(1, dstar + 1) if dstar + 1 + p < m]
        cnf.append(pvs)
        for c in range(p_arg):
            cnf.append([base["blk_E_col"][(2, c)]])
        min_blk = p_arg
        rcols, ccols = EMPTY, EMPTY
    elif kind in ("1b_sub2c_blk4", "1b_sub2c_blk3", "1b_sub2c_blk3_noYY"):
        reach = R4 if kind == "1b_sub2c_blk4" else R3
        cc = frozenset({4}) if (kind == "1b_sub2c_blk4" and q == 5) else (
            frozenset({3}) if kind != "1b_sub2c_blk4" else EMPTY
        )
        base = build_eq_len_cnf(
            m, dstar, q, single_star=True, require_uvz=True,
            require_star_conn=False, reach2_cols=reach, color_conn_cols=cc,
        )
        cnf = base["cnf"]
        # Force pV = p_arg as minimal period of V
        cnf.append([base["fm"][(1, dstar + 1 + p_arg)]])
        for q0 in range(1, p_arg):
            cnf.append([-base["fm"][(1, dstar + 1 + q0)]])
        k = 4 if kind == "1b_sub2c_blk4" else 3
        for c in range(k):
            cnf.append([base["blk_col"][c]])
        if kind == "1b_sub2c_blk3_noYY":
            cnf.append([-base["fm"][(3, p_arg)]])
        min_blk = k
        rcols, ccols = reach, cc
    elif kind in ("1c_case3_blk4", "1c_case3_blk3"):
        reach = R4 if kind == "1c_case3_blk4" else R3
        cc = frozenset({4}) if (kind == "1c_case3_blk4" and q == 5) else (
            frozenset({3}) if kind == "1c_case3_blk3" else EMPTY
        )
        base = build_eq_len_cnf(
            m, dstar, q, single_star=True, require_uvz=True,
            require_star_conn=False, reach2_cols=reach, color_conn_cols=cc,
        )
        cnf = base["cnf"]
        for p in range(1, L - dstar):
            cnf.append([-base["fm"][(1, dstar + 1 + p)]])
        k = 4 if kind == "1c_case3_blk4" else 3
        for c in range(k):
            cnf.append([base["blk_col"][c]])
        min_blk = k
        rcols, ccols = reach, cc
    else:
        raise ValueError(kind)

    status, model, dt = solve_cadical(cnf)
    desc = ""
    info_extra = ""
    if status == "SAT":
        vals = extract_vals(model, base["x"], q)
        desc, info = verify_eq_len_model(
            m, dstar, q, vals,
            require_star_conn=False,
            require_reach2_cols=rcols,
            require_color_conn_cols=ccols,
            min_block_k=min_blk,
            single_star=True,
            require_uvz=True,
        )
        if kind == "1b_sub2c_blk3":
            has_yyp = f"YY({p_arg})" in info["fm_shifts"]
            info_extra = f" YY(pV)={has_yyp}"
    return {
        "kind": kind, "m": m, "dstar": dstar, "q": q, "p_arg": p_arg,
        "status": status, "dt": dt, "desc": desc + info_extra,
    }


def run_suite2_task(task: tuple) -> dict:
    kind, m, dstar, q = task
    EMPTY = frozenset()
    R3 = frozenset({0, 1, 2})
    if kind == "2a_overlap3_inspect":
        base = build_eq_len_cnf(
            m, dstar, q, single_star=False, require_uvz=False,
            require_star_conn=True, reach2_cols=EMPTY, color_conn_cols=EMPTY,
        )
        cnf = base["cnf"]
        cnf.append([base["blk_E_col"][(0, 0)]])
        cnf.append([base["blk_E_col"][(0, 1)]])
        cnf.append([base["blk_E_col"][(3, 1)]])
        cnf.append([base["blk_E_col"][(3, 2)]])
        rcols, ccols, min_blk = EMPTY, EMPTY, 3
    elif kind == "2b_XX2_YY1_full":
        base = build_eq_len_cnf(
            m, dstar, q, single_star=False, require_uvz=False,
            require_star_conn=True, reach2_cols=R3, color_conn_cols=frozenset({3}),
        )
        cnf = base["cnf"]
        cnf.append([base["blk_E_col"][(0, 0)]])
        cnf.append([base["blk_E_col"][(0, 1)]])
        cnf.append([base["blk_E_col"][(3, 2)]])
        rcols, ccols, min_blk = R3, frozenset({3}), 3
    elif kind == "2c_overlap3_full":
        cc = frozenset({3}) if q == 4 else frozenset({3, 4})
        base = build_eq_len_cnf(
            m, dstar, q, single_star=False, require_uvz=False,
            require_star_conn=True, reach2_cols=R3, color_conn_cols=cc,
        )
        cnf = base["cnf"]
        cnf.append([base["blk_E_col"][(0, 0)]])
        cnf.append([base["blk_E_col"][(0, 1)]])
        cnf.append([base["blk_E_col"][(3, 1)]])
        cnf.append([base["blk_E_col"][(3, 2)]])
        rcols, ccols, min_blk = R3, cc, 3
    else:
        raise ValueError(kind)

    status, model, dt = solve_cadical(cnf)
    desc = ""
    extra = ""
    if status == "SAT":
        vals = extract_vals(model, base["x"], q)
        desc, _ = verify_eq_len_model(
            m, dstar, q, vals,
            require_star_conn=True,
            require_reach2_cols=rcols,
            require_color_conn_cols=ccols,
            min_block_k=min_blk,
        )
        if kind == "2a_overlap3_inspect":
            N = 2 * m
            adj: dict[int, set[int]] = {u: set() for u in range(N)}
            for E, s in get_eq_len_shifts(m, for_fm=True):
                pairs = get_shift_pairs(m, E, s)
                if all(vals[u] == vals[v] for u, v in pairs):
                    for u, v in pairs:
                        if u != v:
                            adj[u].add(v)
                            adj[v].add(u)
            shell = {u for u in range(N) if unequal_pos_dist_own(u, m, m) <= dstar}
            vis = set(shell)
            st = list(shell)
            while st:
                cur = st.pop()
                for nb in adj[cur]:
                    if nb not in vis:
                        vis.add(nb)
                        st.append(nb)
            unreached = [
                f"{'X' if u < m else 'Y'}[{u if u < m else u - m}]:c{vals[u]}"
                for u in range(N)
                if vals[u] in (0, 1, 2) and u not in vis
            ]
            extra = f" | unreached={unreached}"
    return {
        "kind": kind, "m": m, "dstar": dstar, "q": q,
        "status": status, "dt": dt, "desc": desc + extra,
    }


def run_suite3_task(task: tuple) -> dict:
    m, dstar = task
    q = 4
    R3 = frozenset({0, 1, 2})
    C3 = frozenset({3})
    base = build_eq_len_cnf(
        m, dstar, q, single_star=False, require_uvz=False,
        require_star_conn=True, reach2_cols=R3, color_conn_cols=C3,
    )
    cnf = base["cnf"]
    for (E, s), fv in base["fm"].items():
        if s < m - 2 * dstar - 2:
            cnf.append([-fv])
    for c in (0, 1, 2):
        cnf.append([base["blk_col"][c]])
    status, model, dt = solve_cadical(cnf)
    desc = ""
    if status == "SAT":
        vals = extract_vals(model, base["x"], q)
        desc, _ = verify_eq_len_model(
            m, dstar, q, vals,
            require_star_conn=True,
            require_reach2_cols=R3,
            require_color_conn_cols=C3,
            min_block_k=3,
        )
    return {"m": m, "dstar": dstar, "status": status, "dt": dt, "desc": desc}


def main() -> None:
    t0 = time.monotonic()

    # Suite 1 tasks
    s1_tasks = []
    for m in range(5, 15):
        for d in valid_dstars(m, 4):
            s1_tasks.append(("1a_short_pV_blk4", m, d, 4, 0))
            for k in (1, 2, 3):
                s1_tasks.append(("1a_short_pV_YX", m, d, 4, k))
    for m in range(5, 16):
        for d in valid_dstars(m, 3):
            L = m - d - 1
            for pV in range(1, L):
                if L - d < 2 * pV <= L + d + 1 and pV <= L - d - 1:
                    s1_tasks.append(("1b_sub2c_blk4", m, d, 4, pV))
                    s1_tasks.append(("1b_sub2c_blk3", m, d, 4, pV))
                    s1_tasks.append(("1b_sub2c_blk3_noYY", m, d, 4, pV))
                    if m <= 12:
                        s1_tasks.append(("1b_sub2c_blk4", m, d, 5, pV))
    for m in range(5, 16):
        for d in valid_dstars(m, 3):
            s1_tasks.append(("1c_case3_blk4", m, d, 4, 0))
            if m <= 12:
                s1_tasks.append(("1c_case3_blk4", m, d, 5, 0))
    for m in range(5, 17):
        for d in valid_dstars(m, 3):
            s1_tasks.append(("1c_case3_blk3", m, d, 4, 0))

    # Suite 2 tasks
    s2_tasks = []
    for m in range(7, 13):
        for d in (1, 2):
            if 2 * d + 3 <= m:
                s2_tasks.append(("2a_overlap3_inspect", m, d, 4))
    for m in range(6, 14):
        for d in valid_dstars(m, 3):
            s2_tasks.append(("2b_XX2_YY1_full", m, d, 4))
    for m in range(5, 13):
        for d in valid_dstars(m, 3):
            s2_tasks.append(("2c_overlap3_full", m, d, 4))
            if m <= 11:
                s2_tasks.append(("2c_overlap3_full", m, d, 5))

    # Suite 3 tasks
    s3_tasks = [(m, d) for m in range(5, 15) for d in valid_dstars(m, 3)]

    print(
        f"Dispatching Stage 10 SAT tasks: S1={len(s1_tasks)}, S2={len(s2_tasks)}, S3={len(s3_tasks)}...",
        flush=True,
    )

    with ProcessPoolExecutor(max_workers=8) as ex:
        s1_futs = [ex.submit(run_suite1_task, t) for t in s1_tasks]
        s2_futs = [ex.submit(run_suite2_task, t) for t in s2_tasks]
        s3_futs = [ex.submit(run_suite3_task, t) for t in s3_tasks]
        s1_res = [f.result() for f in s1_futs]
        s2_res = [f.result() for f in s2_futs]
        s3_res = [f.result() for f in s3_futs]

    print("\n=== Suite 1: 2H_single Remaining Base Cases ===")
    for kind in (
        "1a_short_pV_blk4",
        "1a_short_pV_YX",
        "1b_sub2c_blk4",
        "1b_sub2c_blk3",
        "1b_sub2c_blk3_noYY",
        "1c_case3_blk4",
        "1c_case3_blk3",
    ):
        rows = sorted(
            [r for r in s1_res if r["kind"] == kind],
            key=lambda x: (x["p_arg"], x["q"], x["m"], x["dstar"]),
        )
        sats = [r for r in rows if r["status"] == "SAT"]
        print(f"  -- {kind}: {len(sats)} SAT / {len(rows)} total --")
        if kind == "1a_short_pV_YX":
            for k in (1, 2, 3):
                sub = [r for r in rows if r["p_arg"] == k]
                sub_sat = [r for r in sub if r["status"] == "SAT"]
                print(f"     k={k}: {len(sub_sat)} SAT / {len(sub)} total")
                for r in sub_sat[:2]:
                    print(f"       m={r['m']:2d} d*={r['dstar']} : {r['desc']}")
        elif kind in ("1b_sub2c_blk3", "1b_sub2c_blk3_noYY"):
            for r in sats[:12]:
                print(f"     m={r['m']:2d} d*={r['dstar']} pV={r['p_arg']} q={r['q']} ({r['dt']:.2f}s): {r['desc']}")
        elif kind == "1c_case3_blk3":
            for r in rows:
                extra = f" -> {r['desc']}" if r["desc"] else ""
                print(f"     m={r['m']:2d} d*={r['dstar']} : {r['status']:7s} ({r['dt']:.2f}s){extra}")
        else:
            for r in sats[:8]:
                print(f"     m={r['m']:2d} d*={r['dstar']} p={r['p_arg']} q={r['q']} ({r['dt']:.2f}s): {r['desc']}")

    print("\n=== Suite 2: XX2_YY2 & 1c_overlap3 ShellReach2 Obstruction ===")
    for kind in ("2a_overlap3_inspect", "2b_XX2_YY1_full", "2c_overlap3_full"):
        rows = sorted([r for r in s2_res if r["kind"] == kind], key=lambda x: (x["q"], x["m"], x["dstar"]))
        sats = [r for r in rows if r["status"] == "SAT"]
        print(f"  -- {kind}: {len(sats)} SAT / {len(rows)} total --")
        for r in sats[:10]:
            print(f"     m={r['m']:2d} d*={r['dstar']} q={r['q']} ({r['dt']:.2f}s): {r['desc']}")

    print("\n=== Suite 3: WideOnly_blk3 WITH ShellReach2 + ColorConn(3) ===")
    for r in sorted(s3_res, key=lambda x: (x["dstar"], x["m"])):
        extra = f" -> {r['desc']}" if r["desc"] else ""
        print(f"  m={r['m']:2d} d*={r['dstar']} : {r['status']:7s} ({r['dt']:.2f}s){extra}")

    print(f"\nTotal Stage 10 runtime: {time.monotonic() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
