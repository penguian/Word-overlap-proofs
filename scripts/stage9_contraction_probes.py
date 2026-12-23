#!/usr/bin/env python3
"""
Stage 9 probes for Square Regime 2 contraction, trichotomy, and `XX2_YY2` anatomy:

  - Suite 1: `XX2_YY2` anatomy via forced `XY(delta0) in F`:
      * 1a: `XX2_YY2` with `XY(delta0) in F`, `TargetConn`, NO `ShellReach2` (`m = 6..12`).
      * 1b: `XX2_YY2` with `XY(delta0) in F`, `TargetConn`, WITH `ShellReach2` (`m = 12..16`).
      * 1c: `XX2_YY2_overlap3` (`XX` blocks `{0,1}`, `YY` blocks `{1,2}`, `m = 5..11`).
  - Suite 2: Empirical pure-Python test of `UVZ`-core contraction `C2`:
      `(X, Y) -> (X[:m - q0], Y[q0:])` across harvested `2H_single`, `XX3`,
      `multi_star_F_cross_only`, and general `blk = 3` witnesses (`m = 6..16`).
  - Suite 3: Direct SAT search for `C2`-contraction failure on `blk_col[0]`
      under `XY(delta0) in F` + minimal `XY(delta0 + q0) in F` (`m = 6..11`).
  - Suite 4: `F`-structure trichotomy (`WideOnly`, `SelfOnly`, `SelfOnly_no_cross_F`,
      `m = 5..14`).
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import time
from pysat.formula import CNF
from pysat.solvers import Cadical195

from stage4_unequal_len_sat_probes import unequal_pos_dist_own
from stage7_eq_len_regime2 import (
    build_eq_len_cnf,
    extract_vals,
    get_eq_len_shifts,
    get_shift_pairs,
    verify_eq_len_model,
)


def solve_cadical(cnf: CNF) -> tuple[str, list[int] | None, float]:
    t0 = time.monotonic()
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        res = solver.solve()
        dt = time.monotonic() - t0
        if res is True:
            return "SAT", solver.get_model(), dt
        return "UNSAT", None, dt


def run_suite1_task(task: tuple) -> dict:
    kind, m, dstar, delta0 = task
    R4 = frozenset({0, 1, 2, 3})
    EMPTY = frozenset()
    reach2 = EMPTY if kind == "1a_no_reach" else R4
    base = build_eq_len_cnf(
        m,
        dstar,
        4,
        single_star=False,
        require_uvz=False,
        require_star_conn=True,
        reach2_cols=reach2,
        color_conn_cols=EMPTY,
    )
    cnf = base["cnf"]
    blk_E_col = base["blk_E_col"]
    if kind in ("1a_no_reach", "1b_full"):
        cnf.append([base["fm"][(1, delta0)]])
        cnf.append([blk_E_col[(0, 0)]])
        cnf.append([blk_E_col[(0, 1)]])
        cnf.append([blk_E_col[(3, 2)]])
        cnf.append([blk_E_col[(3, 3)]])
        min_blk = 4
    else:
        cnf.append([blk_E_col[(0, 0)]])
        cnf.append([blk_E_col[(0, 1)]])
        cnf.append([blk_E_col[(3, 1)]])
        cnf.append([blk_E_col[(3, 2)]])
        min_blk = 3

    status, model, dt = solve_cadical(cnf)
    desc = ""
    if status == "SAT":
        vals = extract_vals(model, base["x"], 4)
        desc, info = verify_eq_len_model(
            m,
            dstar,
            4,
            vals,
            require_star_conn=True,
            require_reach2_cols=reach2,
            require_color_conn_cols=EMPTY,
            min_block_k=min_blk,
        )
        if kind in ("1a_no_reach", "1b_full"):
            assert {0, 1} <= info["blk_by_E"][0] and {2, 3} <= info["blk_by_E"][3]
        else:
            assert {0, 1} <= info["blk_by_E"][0] and {1, 2} <= info["blk_by_E"][3]
    return {"kind": kind, "m": m, "dstar": dstar, "delta0": delta0, "status": status, "dt": dt, "desc": desc}


def check_c2_contraction_on_vals(m: int, dstar: int, q: int, vals: list[int], delta0: int, q0: int) -> tuple[bool, str]:
    """Check in pure Python whether `X' = X[:m-q0], Y' = Y[q0:]` preserves
    `d*`, `TargetConn`, `ShellReach2` on blocked colours, and all blocked colours."""
    TARGET = q
    ename = ("XX", "XY", "YX", "YY")

    # Original blocked colours
    orig_blk: dict[int, list[str]] = {}
    for c in range(q):
        hits = []
        for E, s in get_eq_len_shifts(m, for_fm=False):
            pairs = get_shift_pairs(m, E, s)
            ok = True
            has_sc = False
            for u, v in pairs:
                au, av = vals[u], vals[v]
                if (au == TARGET and av == c) or (av == TARGET and au == c):
                    has_sc = True
                elif au != av:
                    ok = False
                    break
            if ok and has_sc:
                hits.append(f"{ename[E]}({s})")
        if hits:
            orig_blk[c] = hits

    m2 = m - q0
    X2 = vals[:m2]
    Y2 = vals[m + q0 : 2 * m]
    vals2 = X2 + Y2
    N2 = 2 * m2

    stars2 = [u for u in range(N2) if vals2[u] == TARGET]
    if not stars2:
        return False, "fail(i):no_stars"
    d2 = min(unequal_pos_dist_own(u, m2, m2) for u in stars2)
    if d2 != dstar:
        return False, f"fail(i):d*_changed({dstar}->{d2})"

    adj2: dict[int, set[int]] = {u: set() for u in range(N2)}
    fm2 = []
    for E, s in get_eq_len_shifts(m2, for_fm=True):
        pairs = get_shift_pairs(m2, E, s)
        if all(vals2[u] == vals2[v] for u, v in pairs):
            fm2.append(f"{ename[E]}({s})")
            for u, v in pairs:
                if u != v:
                    adj2[u].add(v)
                    adj2[v].add(u)

    # (ii) TargetConn
    seen_s = {stars2[0]}
    st = [stars2[0]]
    while st:
        cur = st.pop()
        for nb in adj2[cur]:
            if vals2[nb] == TARGET and nb not in seen_s:
                seen_s.add(nb)
                st.append(nb)
    if len(seen_s) != len(stars2):
        return False, "fail(ii):TargetConn"

    # (iii) ShellReach2 on orig blocked colours
    shell2 = {u for u in range(N2) if unequal_pos_dist_own(u, m2, m2) <= d2}
    vis2 = set(shell2)
    st = list(shell2)
    while st:
        cur = st.pop()
        for nb in adj2[cur]:
            if nb not in vis2:
                vis2.add(nb)
                st.append(nb)
    unreached = [u for u in range(N2) if vals2[u] in orig_blk and u not in vis2]
    if unreached:
        return False, f"fail(iii):ShellReach2(u={unreached[0]},c={vals2[unreached[0]]})"

    # (iv) Every orig blocked colour still blocked in (X', Y')
    lost = []
    new_blk = {}
    for c in sorted(orig_blk):
        hits = []
        for E, s in get_eq_len_shifts(m2, for_fm=False):
            pairs = get_shift_pairs(m2, E, s)
            ok = True
            has_sc = False
            for u, v in pairs:
                au, av = vals2[u], vals2[v]
                if (au == TARGET and av == c) or (av == TARGET and au == c):
                    has_sc = True
                elif au != av:
                    ok = False
                    break
            if ok and has_sc:
                hits.append(f"{ename[E]}({s})")
        if not hits:
            lost.append(c)
        else:
            new_blk[c] = hits[0]
    if lost:
        return False, f"fail(iv):lost_blk({lost},orig={ {c: orig_blk[c][0] for c in lost} })"

    return True, f"PASS(m'={m2},d'={d2},F'={fm2},blk'={new_blk})"


def parse_word_str(wx: str, wy: str, q: int) -> list[int]:
    TARGET = q
    res = []
    for ch in wx + wy:
        res.append(TARGET if ch == "*" else int(ch))
    return res


def harvest_and_test_suite2() -> list[str]:
    lines: list[str] = []
    # Fixed Stage 8 XX3 witnesses (and check both (X, Y) and swapped (Y, X))
    fixed_xx3 = [
        ("Stage8_XX3_m12_d1", 12, 1, 4, "1*2112102112", "211210211210"),
        ("Stage8_XX3_m13_d1", 13, 1, 4, "2*212*20212*2", "212*20212*202"),
        ("Stage8_XX3_m14_d1", 14, 1, 4, "0*020*001020*0", "020*001020*001"),
        ("Stage8_XX3_m16_d2", 16, 2, 4, "2000210020002*00", "1002000210020002"),
    ]
    for name, m, dstar, q, wx, wy in fixed_xx3:
        vals = parse_word_str(wx, wy, q)
        desc, _ = verify_eq_len_model(m, dstar, q, vals, require_star_conn=True, require_reach2_cols={0, 1, 2, 3}, require_color_conn_cols=set(), min_block_k=3)
        for sw, v_use in (("XY", vals), ("YX->XY", vals[m:] + vals[:m])):
            # find valid (delta0, min q0)
            found = False
            for d0 in range(1, m - dstar - 1):
                if all(v_use[d0 + j] == v_use[m + j] for j in range(m - d0)):
                    for q0 in range(1, m - d0 - dstar):
                        if all(v_use[d0 + q0 + j] == v_use[m + j] for j in range(m - d0 - q0)):
                            ok, msg = check_c2_contraction_on_vals(m, dstar, q, v_use, d0, q0)
                            lines.append(f"  {name}[{sw}] d0={d0} q0={q0} -> {msg}")
                            found = True
                            break
                    if found:
                        break

    # Harvest SAT witnesses across m = 6..13 for 4 families
    R3 = frozenset({0, 1, 2})
    EMPTY = frozenset()
    harvest_specs = []
    for m in range(6, 13):
        for dstar in range(1, m):
            if 2 * dstar + 3 > m:
                continue
            # 1) 2H_single with XY(d*+1) + another XY(d*+1+q0)
            harvest_specs.append(("2H_single_UVZ2", m, dstar, True, False))
            # 2) multi_star F_cross_only
            harvest_specs.append(("multi_star_cross", m, dstar, False, True))
            # 3) general blk3 with XY(d0) and XY(d0+q0)
            harvest_specs.append(("gen_XY_period", m, dstar, False, False))

    for kind, m, dstar, single_star, cross_only in harvest_specs:
        base = build_eq_len_cnf(
            m,
            dstar,
            4,
            single_star=single_star,
            require_uvz=single_star,
            require_star_conn=True,
            reach2_cols=R3,
            color_conn_cols=EMPTY,
        )
        cnf = base["cnf"]
        fm = base["fm"]
        for c in (0, 1, 2):
            cnf.append([base["blk_col"][c]])
        if single_star:
            # Also require at least one q0 >= 1 with XY(d*+1+q0) in F and m-(d*+1)-q0 >= d*+1
            extra_fms = [fm[(1, dstar + 1 + q0)] for q0 in range(1, m - 2 * dstar - 1)]
            if not extra_fms:
                continue
            cnf.append(extra_fms)
        elif cross_only:
            for (E, s), fv in fm.items():
                if E in (0, 3):
                    cnf.append([-fv])
            cnf.append([base["x"][u][4] for u in range(2 * m)])
            # At least two XY shifts in F with gap leaving L' >= d*+1
            pair_vars = []
            for d0 in range(1, m - dstar - 2):
                for q0 in range(1, m - d0 - dstar):
                    # Just allow XY(d0) & XY(d0+q0) or symmetric YX
                    pv = base["vp"].id(("pairxy", d0, q0))
                    cnf.append([-pv, fm[(1, d0)]])
                    cnf.append([-pv, fm[(1, d0 + q0)]])
                    pair_vars.append(pv)
            if not pair_vars:
                continue
            cnf.append(pair_vars)
        else:
            pair_vars = []
            for d0 in range(1, m - dstar - 2):
                for q0 in range(1, m - d0 - dstar):
                    if m - d0 - q0 >= 2 * dstar + 1:
                        pv = base["vp"].id(("gpair", d0, q0))
                        cnf.append([-pv, fm[(1, d0)]])
                        cnf.append([-pv, fm[(1, d0 + q0)]])
                        pair_vars.append(pv)
            if not pair_vars:
                continue
            cnf.append(pair_vars)

        status, model, dt = solve_cadical(cnf)
        if status != "SAT":
            lines.append(f"  {kind:18s} m={m:2d} d*={dstar} : UNSAT ({dt:.2f}s)")
            continue
        vals = extract_vals(model, base["x"], 4)
        desc, _ = verify_eq_len_model(
            m,
            dstar,
            4,
            vals,
            require_star_conn=True,
            require_reach2_cols=R3,
            require_color_conn_cols=EMPTY,
            min_block_k=3,
            single_star=single_star,
            require_uvz=single_star,
        )
        picked = None
        d0_range = [dstar + 1] if single_star else list(range(1, m - dstar - 1))
        for d0 in d0_range:
            if all(vals[d0 + j] == vals[m + j] for j in range(m - d0)):
                for q0 in range(1, m - d0 - dstar):
                    if all(vals[d0 + q0 + j] == vals[m + j] for j in range(m - d0 - q0)):
                        picked = (d0, q0)
                        break
                if picked:
                    break
        if picked is None:
            lines.append(f"  {kind:18s} m={m:2d} d*={dstar} : SAT no-(d0,q0) {desc}")
        else:
            d0, q0 = picked
            ok, msg = check_c2_contraction_on_vals(m, dstar, 4, vals, d0, q0)
            lines.append(f"  {kind:18s} m={m:2d} d*={dstar} d0={d0} q0={q0} -> {msg} | orig: {desc}")

    return lines


def run_suite3_task(task: tuple) -> dict:
    m, dstar, delta0, q0, single_star = task
    q = 4
    TARGET = q
    base = build_eq_len_cnf(
        m,
        dstar,
        q,
        single_star=single_star,
        require_uvz=False,
        require_star_conn=True,
        reach2_cols=frozenset({0, 1, 2, 3}),
        color_conn_cols=frozenset(),
    )
    cnf, vp, x, fm = base["cnf"], base["vp"], base["x"], base["fm"]
    cnf.append([fm[(1, delta0)]])
    cnf.append([fm[(1, delta0 + q0)]])
    for qp in range(1, q0):
        cnf.append([-fm[(1, delta0 + qp)]])
    cnf.append([base["blk_col"][0]])

    # Forbid colour 0 from having ANY blocking shift in X' = W[:m-q0], Y' = W[m+q0:2*m]
    m2 = m - q0
    for E2, s2 in get_eq_len_shifts(m2, for_fm=False):
        pairs2 = get_shift_pairs(m2, E2, s2)
        orig_pairs = []
        for u2, v2 in pairs2:
            u = u2 if u2 < m2 else (m + q0 + (u2 - m2))
            v = v2 if v2 < m2 else (m + q0 + (v2 - m2))
            orig_pairs.append((u, v))
        bad_vars = []
        for idx, (u, v) in enumerate(orig_pairs):
            bv = vp.id(("cbad", E2, s2, idx))
            bad_vars.append(bv)
            for a in range(q + 1):
                for b in range(q + 1):
                    valid_ab = (a == b) or (a == TARGET and b == 0) or (a == 0 and b == TARGET)
                    if not valid_ab:
                        cnf.append([-x[u][a], -x[v][b], bv])
                    else:
                        cnf.append([-bv, -x[u][a], -x[v][b]])
        for u, v in orig_pairs:
            cnf.append(bad_vars + [-x[u][TARGET], -x[v][0]])
            cnf.append(bad_vars + [-x[u][0], -x[v][TARGET]])

    status, model, dt = solve_cadical(cnf)
    desc = ""
    cmsg = ""
    if status == "SAT":
        vals = extract_vals(model, x, q)
        desc, _ = verify_eq_len_model(
            m, dstar, q, vals,
            require_star_conn=True,
            require_reach2_cols={0, 1, 2, 3},
            require_color_conn_cols=set(),
            min_block_k=1,
            single_star=single_star,
        )
        ok, cmsg = check_c2_contraction_on_vals(m, dstar, q, vals, delta0, q0)
        assert not ok and "fail(iv)" in cmsg or not ok, f"Expected contraction failure, got {cmsg}"
    return {
        "m": m, "dstar": dstar, "delta0": delta0, "q0": q0,
        "single_star": single_star, "status": status, "dt": dt,
        "desc": desc, "cmsg": cmsg,
    }


def run_suite4_task(task: tuple) -> dict:
    kind, m, dstar = task
    q = 4
    TARGET = q
    base = build_eq_len_cnf(
        m,
        dstar,
        q,
        single_star=False,
        require_uvz=False,
        require_star_conn=True,
        reach2_cols=frozenset({0, 1, 2, 3}),
        color_conn_cols=frozenset(),
    )
    cnf, fm = base["cnf"], base["fm"]
    if kind == "WideOnly_blk4":
        min_blk = 4
        for c in (0, 1, 2, 3):
            cnf.append([base["blk_col"][c]])
        for (E, s), fv in fm.items():
            if s < m - 2 * dstar - 2:
                cnf.append([-fv])
    elif kind == "WideOnly_blk3":
        min_blk = 3
        for c in (0, 1, 2):
            cnf.append([base["blk_col"][c]])
        for (E, s), fv in fm.items():
            if s < m - 2 * dstar - 2:
                cnf.append([-fv])
    elif kind == "SelfOnly_blk4":
        min_blk = 4
        for c in (0, 1, 2, 3):
            cnf.append([base["blk_col"][c]])
        for j in range(m):
            cnf.append([-base["x"][m + j][TARGET]])
    elif kind == "SelfOnly_no_cross_F_blk4":
        min_blk = 4
        for c in (0, 1, 2, 3):
            cnf.append([base["blk_col"][c]])
        for j in range(m):
            cnf.append([-base["x"][m + j][TARGET]])
        for (E, s), fv in fm.items():
            if E in (1, 2):
                cnf.append([-fv])
    else:
        raise ValueError(kind)

    status, model, dt = solve_cadical(cnf)
    desc = ""
    if status == "SAT":
        vals = extract_vals(model, base["x"], q)
        desc, _ = verify_eq_len_model(
            m, dstar, q, vals,
            require_star_conn=True,
            require_reach2_cols={0, 1, 2, 3},
            require_color_conn_cols=set(),
            min_block_k=min_blk,
        )
    return {"kind": kind, "m": m, "dstar": dstar, "status": status, "dt": dt, "desc": desc}


def main() -> None:
    t0 = time.monotonic()

    # Suite 1
    s1_tasks = []
    for m in range(6, 13):
        for d in (1, 2):
            if 2 * d + 3 <= m:
                for d0 in range(1, m - 2 * d):
                    s1_tasks.append(("1a_no_reach", m, d, d0))
    for m in range(12, 17):
        for d in (1, 2):
            if 2 * d + 3 <= m:
                for d0 in range(1, m - 2 * d):
                    s1_tasks.append(("1b_full", m, d, d0))
    for m in range(5, 12):
        for d in range(1, 4):
            if 2 * d + 3 <= m:
                s1_tasks.append(("1c_overlap3", m, d, 0))

    print(f"Running Suite 1 ({len(s1_tasks)} tasks)...", flush=True)
    s1_res = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        for r in ex.map(run_suite1_task, s1_tasks):
            s1_res.append(r)

    print("\n=== Suite 1: XX2_YY2 & Overlap Anatomy ===")
    by_1a = {}
    for r in s1_res:
        if r["kind"] == "1a_no_reach":
            by_1a.setdefault((r["m"], r["dstar"]), []).append(r)
    for (m, d), rows in sorted(by_1a.items()):
        sat_d0 = [r["delta0"] for r in rows if r["status"] == "SAT"]
        unsat_d0 = [r["delta0"] for r in rows if r["status"] == "UNSAT"]
        sample = next((r["desc"] for r in rows if r["status"] == "SAT"), "")
        print(f"  1a_no_reach (m={m:2d}, d*={d}): SAT delta0={sat_d0} UNSAT delta0={unsat_d0}" + (f" | eg: {sample}" if sample else ""))

    by_1b = {}
    for r in s1_res:
        if r["kind"] == "1b_full":
            by_1b.setdefault((r["m"], r["dstar"]), []).append(r)
    for (m, d), rows in sorted(by_1b.items()):
        sats = [r for r in rows if r["status"] == "SAT"]
        tot_dt = sum(r["dt"] for r in rows)
        if sats:
            for s in sats:
                print(f"  1b_full (m={m:2d}, d*={d}, d0={s['delta0']}): SAT ({s['dt']:.2f}s) -> {s['desc']}")
        else:
            print(f"  1b_full (m={m:2d}, d*={d}): ALL {len(rows)} delta0 UNSAT ({tot_dt:.2f}s total)")

    for r in sorted([x for x in s1_res if x["kind"] == "1c_overlap3"], key=lambda x: (x["m"], x["dstar"])):
        extra = f" -> {r['desc']}" if r["desc"] else ""
        print(f"  1c_overlap3 (m={r['m']:2d}, d*={r['dstar']}): {r['status']:7s} ({r['dt']:.2f}s){extra}")

    # Suite 2
    print("\n=== Suite 2: Empirical C2 Contraction Tests ===", flush=True)
    for ln in harvest_and_test_suite2():
        print(ln, flush=True)

    # Suite 3
    s3_tasks = []
    for single_star in (True, False):
        for m in range(6, 12):
            for d in (1, 2):
                if 2 * d + 3 <= m:
                    for d0 in ([d + 1] if single_star else range(1, m - d - 1)):
                        for q0 in range(1, m - d0 - d):
                            s3_tasks.append((m, d, d0, q0, single_star))
    print(f"\nRunning Suite 3 ({len(s3_tasks)} tasks)...", flush=True)
    s3_res = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        for r in ex.map(run_suite3_task, s3_tasks):
            s3_res.append(r)

    print("\n=== Suite 3: Direct SAT Search for C2-Contraction Failure on c=0 ===")
    for single_star in (True, False):
        sub = [r for r in s3_res if r["single_star"] == single_star]
        sats = [r for r in sub if r["status"] == "SAT"]
        tag = "2H_single" if single_star else "General_Square"
        print(f"  {tag}: {len(sub)} tasks, {len(sats)} SAT contraction failures", flush=True)
        for r in sats[:12]:
            print(f"    SAT m={r['m']:2d} d*={r['dstar']} d0={r['delta0']} q0={r['q0']} ({r['dt']:.2f}s): {r['cmsg']} | {r['desc']}")

    # Suite 4
    s4_tasks = []
    for m in range(5, 13):
        for d in range(1, 4):
            if 2 * d + 3 <= m:
                s4_tasks.append(("WideOnly_blk4", m, d))
                s4_tasks.append(("WideOnly_blk3", m, d))
                s4_tasks.append(("SelfOnly_blk4", m, d))
    for m in range(5, 15):
        for d in range(1, 4):
            if 2 * d + 3 <= m:
                s4_tasks.append(("SelfOnly_no_cross_F_blk4", m, d))

    print(f"\nRunning Suite 4 ({len(s4_tasks)} tasks)...", flush=True)
    s4_res = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        for r in ex.map(run_suite4_task, s4_tasks):
            s4_res.append(r)

    print("\n=== Suite 4: F-Structure Trichotomy ===")
    for kind in ("WideOnly_blk4", "WideOnly_blk3", "SelfOnly_blk4", "SelfOnly_no_cross_F_blk4"):
        rows = sorted([r for r in s4_res if r["kind"] == kind], key=lambda x: (x["m"], x["dstar"]))
        for r in rows:
            extra = f" -> {r['desc']}" if r["desc"] else ""
            print(f"  {kind:25s} m={r['m']:2d} d*={r['dstar']} : {r['status']:7s} ({r['dt']:.2f}s){extra}")

    print(f"\nTotal Stage 9 runtime: {time.monotonic() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
