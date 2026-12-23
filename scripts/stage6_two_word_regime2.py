#!/usr/bin/env python3
"""
Verification suite for Two-Word Regime 2 (max(mX, mY) > 2*d* + 2) under 2H_min / U_any.

Suites:
  A. Universal Push Lemmas (arbitrary S, ? allowed outside windows, no F, no boundary shell):
     - 3_cross_push: S(d1)[c0], S(d2)[c1], S(d3)[c2] with 1 <= d2-d1, d3-d2 <= d*
     - xx_2cross_push: XX(t)[c0], S(d1)[c1], S(d2)[c2] with 1 <= t, d2-d1 <= d*
     - xx_yy_cross_push: XX(t)[c0], YY(r)[c1], S(d)[c2] with 1 <= t, r <= d*
  B. Pure-Python verification of the (13, 7) genuine U_any realization of eff_XX = 3:
     W = (0*02030*020*0, 030*020)
  C. Extended 2H_relaxed (q=4, block_k=4, 60s timeout) on (13,6), (13,7), (14,7), (14,8), (15,7).
  D. Fixed-d* 2H_min probes (45s timeout):
     - block_k=4 on (15,8) d*=1, (16,8) d*=2, (17,9) d*=2
     - XX>=4 on (19,9) d*=1, (21,11) d*=2, (23,11) d*=2
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import time
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

from sat_timeout import solve_cadical_with_timeout
from stage4_unequal_len_sat_probes import (
    analyze_unequal_matrix_pure_python,
    unequal_aligned_pos,
    unequal_all_shifts,
    unequal_pos_dist_own,
    unequal_width,
)
from stage6_boundary_shell_horizon import run_horizon_probe


def make_cross_pairs(mX: int, mY: int, delta: int) -> list[tuple[int, int]]:
    lo = max(0, delta)
    hi = min(mX, mY + delta) - 1
    return [(x, mX + (x - delta)) for x in range(lo, hi + 1)]


def add_blk_pairs(vp: IDPool, cnf: CNF, val, pairs: list[tuple[int, int]], c: int, q: int, tag) -> int:
    TARGET, HOLE = q, q + 1
    w = vp.id(("w", tag))
    sc_lits = []
    for j, (u, v) in enumerate(pairs):
        cnf.append([-w, -val(u, HOLE)])
        cnf.append([-w, -val(v, HOLE)])
        for a in range(q + 1):
            for b in range(q + 1):
                if a != b and {a, b} != {TARGET, c}:
                    cnf.append([-w, -val(u, a), -val(v, b)])
        sc = vp.id(("sc", tag, j))
        sc_lits.append(sc)
        cnf.append([-sc, val(u, TARGET), val(v, TARGET)])
        cnf.append([-sc, val(u, c), val(v, c)])
        cnf.append([-sc, -val(u, TARGET), -val(v, TARGET)])
        cnf.append([-sc, -val(u, c), -val(v, c)])
    cnf.append([-w] + sc_lits)
    return w


def run_push_probe(task):
    kind, mX, mY = task
    t0 = time.monotonic()
    q = 3
    TARGET, ns = q, q + 2
    N = mX + mY
    vp = IDPool()
    cnf = CNF()

    def val(u: int, a: int) -> int:
        return vp.id(("val", u, a))

    for u in range(N):
        cnf.append([val(u, a) for a in range(ns)])
        for a1 in range(ns):
            for a2 in range(a1 + 1, ns):
                cnf.append([-val(u, a1), -val(u, a2)])
    cnf.append([val(u, TARGET) for u in range(N)])

    D_max = (max(mX, mY) - 1) // 2
    star_le = {}
    for d in range(D_max + 1):
        sl = vp.id(("sle", d))
        star_le[d] = sl
        us = [val(u, TARGET) for u in range(N) if unequal_pos_dist_own(u, mX, mY) <= d]
        for vu in us:
            cnf.append([-vu, sl])
        cnf.append([-sl] + us)

    deltas = list(range(-(mY - 1), mX))
    hits = []

    if kind == "3_cross_push":
        bw = {
            (c, d): add_blk_pairs(vp, cnf, val, make_cross_pairs(mX, mY, d), c, q, ("cr", c, d))
            for c in range(3)
            for d in deltas
        }
        for d1 in deltas:
            for p in range(1, D_max + 1):
                d2 = d1 + p
                if d2 >= mX:
                    break
                for qg in range(1, D_max + 1):
                    d3 = d2 + qg
                    if d3 >= mX:
                        break
                    mx = max(p, qg)
                    h = vp.id(("h3", d1, d2, d3))
                    hits.append(h)
                    cnf.append([-h, bw[(0, d1)]])
                    cnf.append([-h, bw[(1, d2)]])
                    cnf.append([-h, bw[(2, d3)]])
                    cnf.append([-h, -star_le[mx - 1]])
    elif kind == "xx_2cross_push":
        bw_xx = {
            t: add_blk_pairs(vp, cnf, val, [(j, j + t) for j in range(mX - t)], 0, q, ("xx", t))
            for t in range(1, D_max + 1)
        }
        bw_cr = {
            (c, d): add_blk_pairs(vp, cnf, val, make_cross_pairs(mX, mY, d), c, q, ("cr", c, d))
            for c in (1, 2)
            for d in deltas
        }
        for t in range(1, D_max + 1):
            for d1 in deltas:
                for p in range(1, D_max + 1):
                    d2 = d1 + p
                    if d2 >= mX:
                        break
                    mx = max(t, p)
                    h = vp.id(("hx", t, d1, d2))
                    hits.append(h)
                    cnf.append([-h, bw_xx[t]])
                    cnf.append([-h, bw_cr[(1, d1)]])
                    cnf.append([-h, bw_cr[(2, d2)]])
                    cnf.append([-h, -star_le[mx - 1]])
    elif kind == "xx_yy_cross_push":
        DX = (mX - 1) // 2
        DY = (mY - 1) // 2
        bw_xx = {
            t: add_blk_pairs(vp, cnf, val, [(j, j + t) for j in range(mX - t)], 0, q, ("xx", t))
            for t in range(1, DX + 1)
        }
        bw_yy = {
            r: add_blk_pairs(vp, cnf, val, [(mX + j, mX + j + r) for j in range(mY - r)], 1, q, ("yy", r))
            for r in range(1, DY + 1)
        }
        bw_cr = [
            add_blk_pairs(vp, cnf, val, make_cross_pairs(mX, mY, d), 2, q, ("cr", d))
            for d in deltas
        ]
        cnf.append(bw_cr)
        for t in range(1, DX + 1):
            for r in range(1, DY + 1):
                mx = max(t, r)
                if mx > D_max:
                    continue
                h = vp.id(("hxy", t, r))
                hits.append(h)
                cnf.append([-h, bw_xx[t]])
                cnf.append([-h, bw_yy[r]])
                cnf.append([-h, -star_le[mx - 1]])
    else:
        raise ValueError(kind)

    if not hits:
        return (kind, mX, mY, "VACUOUS", time.monotonic() - t0, "")
    cnf.append(hits)
    with Cadical195(bootstrap_with=cnf.clauses) as slv:
        res = slv.solve()
        dt = time.monotonic() - t0
        if res:
            mdl = set(slv.get_model())
            syms = "012*?"
            vals = [[a for a in range(ns) if val(u, a) in mdl][0] for u in range(N)]
            ds = min(unequal_pos_dist_own(u, mX, mY) for u, v in enumerate(vals) if v == TARGET)
            return (kind, mX, mY, "SAT", dt, f"({''.join(syms[v] for v in vals[:mX])}, {''.join(syms[v] for v in vals[mX:])}) d*={ds}")
        return (kind, mX, mY, "UNSAT", dt, "")


def run_fixed_dstar(task):
    mX, mY, dstar, xx_only, timeout_s = task
    t0 = time.monotonic()
    q = 4
    TARGET, HOLE, ns = 4, 5, 6
    N = mX + mY
    vp = IDPool()
    cnf = CNF()

    def val(u: int, a: int) -> int:
        return vp.id(("val", u, a))

    for u in range(N):
        cnf.append([val(u, a) for a in range(ns)])
        for a1 in range(ns):
            for a2 in range(a1 + 1, ns):
                cnf.append([-val(u, a1), -val(u, a2)])
    for u in range(N):
        if unequal_pos_dist_own(u, mX, mY) < dstar:
            cnf.append([-val(u, TARGET)])
    cnf.append([val(u, TARGET) for u in range(N) if unequal_pos_dist_own(u, mX, mY) == dstar])

    shifts = unequal_all_shifts(mX, mY, include_yx0=False)
    for c in range(4):
        wits = []
        for ti, (E, s) in enumerate(shifts):
            if xx_only and E != 0:
                continue
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            wits.append(add_blk_pairs(vp, cnf, val, pairs, c, q, ("b", c, ti)))
        cnf.append(wits)

    fm = []
    for ti, (E, s) in enumerate(shifts):
        f = vp.id(("fm", ti))
        fm.append(f)
        if mX == mY and E == 1 and s == 0:
            cnf.append([-f])
            continue
        pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
        for u, v in pairs:
            for a in range(ns):
                cnf.append([-f, -val(u, a), val(v, a)])
                cnf.append([-f, val(u, a), -val(v, a)])
    fm_edge = {}
    for u in range(N):
        for w in range(u + 1, N):
            fe = vp.id(("fe", u, w))
            fm_edge[(u, w)] = fe
            trig = [
                fm[ti]
                for ti, (E, s) in enumerate(shifts)
                if any(
                    (a == u and b == w) or (a == w and b == u)
                    for a, b in [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
                )
            ]
            cnf.append([-fe] + trig)

    L_max = N - 1
    root = [vp.id(("rt", u)) for u in range(N)]
    for u in range(N):
        cnf.append([-root[u], val(u, TARGET)])
        for w in range(u):
            cnf.append([-root[u], -val(w, TARGET)])
    cnf.append(root)

    def slvl(u: int, t: int) -> int:
        return vp.id(("slvl", u, t))

    for u in range(N):
        for t in range(1, L_max + 1):
            cnf.append([-slvl(u, t), val(u, TARGET)])
        for t in range(2, L_max + 1):
            cnf.append([-slvl(u, t), slvl(u, t - 1)])
        cnf.append([-root[u], -slvl(u, 1)])
        if u > 0:
            pls = []
            for w in range(N):
                if w == u:
                    continue
                pw = vp.id(("sp", u, w))
                pls.append(pw)
                cnf.append([-pw, fm_edge[(min(u, w), max(u, w))]])
                cnf.append([-pw, val(w, TARGET)])
                cnf.append([-pw, -root[u]])
                cnf.append([-pw, slvl(u, 1)])
                for t in range(1, L_max):
                    cnf.append([-pw, -slvl(w, t), slvl(u, t + 1)])
                cnf.append([-pw, -slvl(w, L_max)])
            cnf.append([-val(u, TARGET), root[u]] + pls)

    anchor = [vp.id(("anc", u)) for u in range(N)]
    for u in range(N):
        if unequal_pos_dist_own(u, mX, mY) <= dstar:
            cnf.append([-anchor[u], -val(u, HOLE)])
            cnf.append([val(u, HOLE), anchor[u]])
        else:
            cnf.append([-anchor[u]])

    def vlvl(u: int, t: int) -> int:
        return vp.id(("vlvl", u, t))

    for u in range(N):
        for t in range(1, L_max + 1):
            cnf.append([-vlvl(u, t), -val(u, HOLE)])
        for t in range(2, L_max + 1):
            cnf.append([-vlvl(u, t), vlvl(u, t - 1)])
        cnf.append([-anchor[u], -vlvl(u, 1)])
        pls = []
        for w in range(N):
            if w == u:
                continue
            pw = vp.id(("vp", u, w))
            pls.append(pw)
            cnf.append([-pw, fm_edge[(min(u, w), max(u, w))]])
            cnf.append([-pw, -val(w, HOLE)])
            cnf.append([-pw, -anchor[u]])
            cnf.append([-pw, vlvl(u, 1)])
            for t in range(1, L_max):
                cnf.append([-pw, -vlvl(w, t), vlvl(u, t + 1)])
            cnf.append([-pw, -vlvl(w, L_max)])
        cnf.append([val(u, HOLE), anchor[u]] + pls)

    res, raw_mdl = solve_cadical_with_timeout(cnf.clauses, timeout_s=timeout_s)
    dt = time.monotonic() - t0
    info = ""
    if res is True and raw_mdl is not None:
        mdl = set(raw_mdl)
        syms = "0123*?"
        vals = [[a for a in range(ns) if val(u, a) in mdl][0] for u in range(N)]
        ename = ("XX", "XY", "YX", "YY")
        fms = [f"{ename[E]}({s})" for ti, (E, s) in enumerate(shifts) if fm[ti] in mdl]
        info = f"({''.join(syms[v] for v in vals[:mX])}, {''.join(syms[v] for v in vals[mX:])}) F={fms}"
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return (mX, mY, dstar, xx_only, st, dt, info)


def verify_13_7_witness() -> None:
    wx, wy = "0*02030*020*0", "030*020"
    mX, mY = len(wx), len(wy)
    X_w = tuple(99 if ch == "*" else int(ch) for ch in wx)
    Y_w = tuple(99 if ch == "*" else int(ch) for ch in wy)
    words, lens = (X_w, Y_w), (mX, mY)
    M_bits = {}
    for E in range(4):
        a = 0 if E in (0, 1) else 1
        b = 0 if E in (0, 2) else 1
        for s in range(lens[a]):
            wd = min(lens[a] - s, lens[b])
            M_bits[(E, s)] = all(words[a][s + j] == words[b][j] for j in range(wd))
    real, comps, members, _, mds, _, _ = analyze_unequal_matrix_pure_python(mX, mY, M_bits)
    assert real
    stars = [u for u, ch in enumerate(wx + wy) if ch == "*"]
    star_cls = {comps[u] for u in stars}
    assert len(star_cls) == 1
    vstar = next(iter(star_cls))
    assert members[vstar] == [1, 7, 11, 16]
    assert mds[vstar] == 1
    col_sets = sorted(
        sorted({int((wx + wy)[u]) for u in us if (wx + wy)[u] != "*"})
        for cl, us in members.items()
        if cl != vstar
    )
    assert col_sets == [[0], [2], [3]], f"Unexpected colour sets: {col_sets}"

    ename = ("XX", "XY", "YX", "YY")
    fms = [
        f"{ename[E]}({s})"
        for (E, s), bit in M_bits.items()
        if bit and not (E in (0, 2, 3) and s == 0)
    ]
    assert fms == ["XX(10)", "XX(12)", "XY(4)", "XY(12)", "YX(2)", "YX(6)", "YY(6)"], f"Unexpected F: {fms}"

    # Verify XX blocking shifts
    xx_blk = {}
    for c in (0, 1, 2, 3):
        hits = []
        for s in range(1, mX):
            ok = True
            has_sc = False
            for j in range(mX - s):
                a, b = wx[j], wx[j + s]
                if (a == "*" and b == str(c)) or (b == "*" and a == str(c)):
                    has_sc = True
                elif a != b:
                    ok = False
                    break
            if ok and has_sc:
                hits.append(s)
        if hits:
            xx_blk[c] = hits
    assert xx_blk == {0: [11], 2: [8], 3: [6]}, f"Unexpected xx_blk: {xx_blk}"

    print("=== Suite B: Verified (13, 7) Genuine U_any Witness for eff_XX = 3 ===")
    print(f"  W = ({wx}, {wy}), d* = {mds[vstar]}, v* = {vstar}, members = {members[vstar]}")
    print(f"  non-v* colour sets = {col_sets}, F = {fms}, XX blocking = {xx_blk}")


def _check_cross_blk(wx: str, wy: str, delta: int, c: str) -> bool:
    lo = max(0, delta)
    hi = min(len(wx), len(wy) + delta)
    has_sc = False
    for x in range(lo, hi):
        a, b = wx[x], wy[x - delta]
        if "?" in (a, b):
            return False
        if (a == "*" and b == c) or (b == "*" and a == c):
            has_sc = True
        elif a != b:
            return False
    return has_sc


def _check_xx_blk(w: str, t: int, c: str) -> bool:
    has_sc = False
    for j in range(len(w) - t):
        a, b = w[j], w[j + t]
        if "?" in (a, b):
            return False
        if (a == "*" and b == c) or (b == "*" and a == c):
            has_sc = True
        elif a != b:
            return False
    return has_sc


def verify_push_counterexamples() -> None:
    # 1. Unguarded 3_cross_push fails when S(d2) is non-staggered (contained in X):
    wx1, wy1 = "012**20120**010", "120*201"
    ds1 = min(unequal_pos_dist_own(u, len(wx1), len(wy1)) for u, ch in enumerate(wx1 + wy1) if ch == "*")
    assert (len(wx1), len(wy1), ds1) == (15, 7, 3)
    assert all(_check_cross_blk(wx1, wy1, d, c) for d, c in [(1, "0"), (4, "1"), (7, "2")])

    # 2. Unguarded xx_2cross_push fails when mY < t:
    wx2, wy2 = "0112*1120", "211"
    ds2 = min(unequal_pos_dist_own(u, len(wx2), len(wy2)) for u, ch in enumerate(wx2 + wy2) if ch == "*")
    assert (len(wx2), len(wy2), ds2) == (9, 3, 4)
    assert _check_xx_blk(wx2, 4, "0") and _check_cross_blk(wx2, wy2, 3, "1") and _check_cross_blk(wx2, wy2, 4, "2")

    # 3. Unguarded xx_yy_cross_push fails when overlapWidth < t + r:
    wx3, wy3 = "220122*1220", "0120*2012"
    ds3 = min(unequal_pos_dist_own(u, len(wx3), len(wy3)) for u, ch in enumerate(wx3 + wy3) if ch == "*")
    assert (len(wx3), len(wy3), ds3) == (11, 9, 4)
    assert _check_xx_blk(wx3, 4, "0") and _check_xx_blk(wy3, 3, "1") and _check_cross_blk(wx3, wy3, -4, "2")

    print("  Verified sharp push counterexamples: 3_cross@(15,7) d*=3, xx_2cross@(9,3) d*=4, xx_yy_cross@(11,9) d*=4")


def main() -> None:
    shapes_push = [
        (4, 4), (5, 5), (6, 6), (7, 7), (8, 8),
        (5, 3), (6, 4), (7, 3), (7, 5), (8, 4), (9, 5),
        (9, 7), (10, 7), (10, 8), (11, 5), (11, 6), (11, 7), (11, 9), (12, 6), (12, 9), (13, 11),
    ]
    shapes_xxyy = [
        (4, 4), (5, 5), (6, 6), (7, 7), (8, 8),
        (6, 4), (7, 5), (8, 5),
        (9, 7), (10, 7), (10, 8), (11, 7), (11, 9),
    ]

    with ThreadPoolExecutor(max_workers=6) as ex:
        # Suite A: Universal Push Lemmas
        push_tasks = (
            [("3_cross_push", mX, mY) for mX, mY in shapes_push]
            + [("xx_2cross_push", mX, mY) for mX, mY in shapes_push]
            + [("xx_yy_cross_push", mX, mY) for mX, mY in shapes_xxyy]
        )
        push_res = {}
        for fut in as_completed([ex.submit(run_push_probe, t) for t in push_tasks]):
            kind, mX, mY, st, dt, info = fut.result()
            push_res.setdefault(kind, {})[(mX, mY)] = (st, dt, info)

        print("=== Suite A: Universal Push Lemmas (no F, no vis, arbitrary S) ===")
        for kind, sh_list in [
            ("3_cross_push", shapes_push),
            ("xx_2cross_push", shapes_push),
            ("xx_yy_cross_push", shapes_xxyy),
        ]:
            print(f"  [{kind}]")
            for mX, mY in sh_list:
                st, dt, info = push_res[kind][(mX, mY)]
                print(f"    ({mX:2d},{mY:2d}): {st:7s} {dt:5.2f}s" + (f" {info}" if info else ""))

        # Suite B: (13, 7) verification
        print()
        verify_13_7_witness()
        verify_push_counterexamples()

        # Suite C: Extended 2H_relaxed
        c_shapes = [(13, 6), (13, 7), (14, 7), (14, 8), (15, 7)]
        c_futs = [ex.submit(run_horizon_probe, (mX, mY, "2H_relaxed", 4, 4, 60.0)) for mX, mY in c_shapes]
        c_res = {}
        for fut in as_completed(c_futs):
            mX, mY, md, q, bk, st, dt, info = fut.result()
            c_res[(mX, mY)] = (st, dt, info)

        print("\n=== Suite C: Extended 2H_relaxed (q=4, block_k=4) ===")
        for mX, mY in c_shapes:
            st, dt, info = c_res[(mX, mY)]
            print(f"  ({mX:2d},{mY:2d}): {st:7s} {dt:5.2f}s" + (f" {info}" if info else ""))

        # Suite D: Fixed-d* 2H_min probes
        d_tasks = [
            (15, 8, 1, False, 45.0),
            (16, 8, 2, False, 45.0),
            (17, 9, 2, False, 45.0),
            (19, 9, 1, True, 45.0),
            (21, 11, 2, True, 45.0),
            (23, 11, 2, True, 45.0),
        ]
        d_res = {}
        for fut in as_completed([ex.submit(run_fixed_dstar, t) for t in d_tasks]):
            mX, mY, ds, xxo, st, dt, info = fut.result()
            d_res[(mX, mY, ds, xxo)] = (st, dt, info)

        print("\n=== Suite D: Fixed-d* 2H_min Probes ===")
        for mX, mY, ds, xxo, _ in d_tasks:
            st, dt, info = d_res[(mX, mY, ds, xxo)]
            tag = "XX>=4" if xxo else "blk=4"
            print(f"  ({mX:2d},{mY:2d}) d*={ds} {tag}: {st:7s} {dt:5.2f}s" + (f" {info}" if info else ""))


if __name__ == "__main__":
    main()
