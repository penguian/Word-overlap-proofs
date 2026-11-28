#!/usr/bin/env python3
"""
Deep probes on unequal-length correlation matrices (mX > mY >= 1).

Four suites:
  - Suite 4: Exact RGS anatomy of q_min(M) = 4 and hyperedge gaps (mX + mY <= 8).
  - Suite 1: Larger & skewed rectangular G2 probes (`R1_4core`, `R2_M2own`, `R3_XY>=3`,
             `R3_all4_distinct`) up to (12, 5).
  - Suite 3: Forbidden graph structure in rectangular G2 (`M2_simplicial`, `has_K33`).
  - Suite 2: Rectangular unified `U_any` conservation laws (`q = 4` up to (10, 5),
             `q = 5` `eff_total>=4` up to (9, 5), plus `eff_all4_distinct`).
"""

from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

from stage4_rect_sat_probes import (
    add_rect_comp_dist_vars,
    analyze_rect_matrix_pure_python,
    encode_rect_g2_base,
    extract_mbits,
    rect_aligned_slots,
    rect_all_shifts,
    rect_len,
    rect_width,
    run_r1,
    run_r2,
    run_r3,
    run_r4_simplicial,
)


# -------------------- Suite 4: Exact RGS Anatomy (mX + mY <= 8) --------------------
def _rgfs(n: int):
    cur = [0] * n

    def gen(pos: int, k: int):
        if pos == n:
            yield tuple(cur)
            return
        for c in range(k + 1):
            cur[pos] = c
            yield from gen(pos + 1, max(k, c + 1))

    yield from gen(0, 0)


def _rect_mbits_from_words(X: tuple[int, ...], Y: tuple[int, ...]) -> dict[tuple[int, int], bool]:
    words = (X, Y)
    lens = (len(X), len(Y))
    M_bits: dict[tuple[int, int], bool] = {}
    for E in range(4):
        a = 0 if E in (0, 1) else 1
        b = 0 if E in (0, 2) else 1
        mA, mB = lens[a], lens[b]
        for s in range(mA):
            w = min(mA - s, mB)
            M_bits[(E, s)] = all(words[a][s + j] == words[b][j] for j in range(w))
    return M_bits


def _min_coloring(k: int, edges: list[tuple[int, int]], clauses: list[list[tuple[int, int]]]) -> int:
    for q in range(1, k + 1):
        col = [-1] * k

        def bt(v: int) -> bool:
            if v == k:
                return all(any(col[a] != col[b] for a, b in cl) for cl in clauses)
            for c in range(q):
                col[v] = c
                if all(col[a] != col[b] for a, b in edges if col[a] != -1 and col[b] != -1):
                    if bt(v + 1):
                        return True
            col[v] = -1
            return False

        if bt(0):
            return q
    return k


def inspect_small_rect_q4() -> None:
    print("=== Suite 4: Exact RGS Anatomy for Unequal Lengths (mX + mY <= 8, mX > mY) ===", flush=True)
    t0 = time.monotonic()
    q4_witnesses = []
    gap_examples = []
    gap_counts = Counter()
    total_mats = 0

    for mX in range(2, 8):
        for mY in range(1, mX):
            if mX + mY > 8:
                continue
            seen_sigs = set()
            for w in _rgfs(mX + mY):
                X, Y = w[:mX], w[mX:]
                M_bits = _rect_mbits_from_words(X, Y)
                sig = tuple(M_bits[(E, s)] for E in range(4) for s in range(rect_len(E, mX, mY)))
                if sig in seen_sigs:
                    continue
                seen_sigs.add(sig)
                total_mats += 1

                real, comps, members, adj, mds, raw_clauses, (qx, qy) = analyze_rect_matrix_pure_python(mX, mY, M_bits)
                assert real
                classes = sorted(adj.keys())
                idx = {c: i for i, c in enumerate(classes)}
                k = len(classes)
                g2_edges = sorted({(min(idx[u], idx[v]), max(idx[u], idx[v])) for u in classes for v in adj[u] if u < v})
                chi = _min_coloring(k, g2_edges, [])
                h_clauses = [[(idx[u], idx[v]) for u, v in sorted(cl)] for _, _, cl in raw_clauses if len(cl) >= 2]
                qmin = _min_coloring(k, g2_edges, h_clauses)

                if qmin > chi:
                    gap_counts[(mX, mY, chi, qmin)] += 1
                    if len(gap_examples) < 5:
                        gap_examples.append((mX, mY, qx, qy, k, chi, qmin, len(g2_edges), len(h_clauses)))
                if qmin == 4:
                    q4_witnesses.append((mX, mY, qx, qy, k, chi, members, adj, mds, raw_clauses))
                assert qmin <= 4, f"q_min={qmin} > 4 at ({mX},{mY}): {qx}/{qy}"

    print(f"  Scanned {total_mats} canonical rectangular matrices (mX+mY<=8) in {time.monotonic()-t0:.2f}s")
    print(f"  Hyperedge gaps q_min > chi(G2): {dict(sorted(gap_counts.items()))}")
    for gx in gap_examples:
        print(f"    Gap ({gx[0]},{gx[1]}): X={gx[2]} Y={gx[3]} | k={gx[4]}, chi(G2)={gx[5]}, q_min={gx[6]}, |E(G2)|={gx[7]}, |H>=2|={gx[8]}")
    print(f"  Exact q_min = 4 witnesses found: {len(q4_witnesses)}")
    for mX, mY, qx, qy, k, chi, members, adj, mds, raw_clauses in q4_witnesses:
        ename = ("XX", "XY", "YX", "YY")
        g2_list = sorted((u, v) for u in adj for v in adj[u] if u < v)
        h_list = [(ename[E], s, sorted(cl)) for E, s, cl in raw_clauses if len(cl) >= 2]
        print(f"    ({mX},{mY}) X={qx} Y={qy}: r={k}, chi(G2)={chi}, |E(G2)|={len(g2_list)}, |H>=2|={len(h_list)}")
        print(f"      classes (minDist): {[(c, mds[c], members[c]) for c in sorted(members)]}")
        print(f"      G2 edges: {g2_list}")
        if h_list:
            print(f"      H>=2 clauses: {h_list}")


# -------------------- Suite 3: K_{3,3} in Rectangular G2 --------------------
def run_rect_k33(task):
    mX, mY, timeout_s = task
    t0 = time.monotonic()
    base = encode_rect_g2_base(mX, mY, min_size=6)
    cnf, vp, inS, edgeS, N = base["cnf"], base["vpool"], base["inS"], base["edgeS"], base["N"]

    A = [[vp.id(("A", i, r)) for r in range(N)] for i in range(3)]
    B = [[vp.id(("B", j, r)) for r in range(N)] for j in range(3)]
    for role in A + B:
        cnf.append(role)
        for r1 in range(N):
            cnf.append([-role[r1], inS(r1)])
            for r2 in range(r1 + 1, N):
                cnf.append([-role[r1], -role[r2]])

    # Symmetry breaking: A0 < A1 < A2, B0 < B1 < B2, A0 < B0, pairwise disjoint
    for i in range(2):
        for r1 in range(N):
            for r2 in range(r1 + 1):
                cnf.append([-A[i][r1], -A[i + 1][r2]])
                cnf.append([-B[i][r1], -B[i + 1][r2]])
    for r1 in range(N):
        for r2 in range(r1 + 1):
            cnf.append([-A[0][r1], -B[0][r2]])
    for i in range(3):
        for j in range(3):
            for r in range(N):
                cnf.append([-A[i][r], -B[j][r]])
            for rA in range(N):
                for rB in range(N):
                    if rA != rB:
                        cnf.append([-A[i][rA], -B[j][rB], edgeS(min(rA, rB), max(rA, rB))])

    slv = Cadical195(bootstrap_with=cnf.clauses)
    timer = threading.Timer(timeout_s, slv.interrupt)
    timer.start()
    res = slv.solve_limited(expect_interrupt=True)
    timer.cancel()
    dt = time.monotonic() - t0
    info = ""
    if res is True:
        mdl = set(slv.get_model())
        M_bits = extract_mbits(base, mdl)
        real, _, _, adj, _, _, (qx, qy) = analyze_rect_matrix_pure_python(mX, mY, M_bits)
        assert real
        a_vs = [[r for r in range(N) if A[i][r] in mdl][0] for i in range(3)]
        b_vs = [[r for r in range(N) if B[j][r] in mdl][0] for j in range(3)]
        assert len(set(a_vs + b_vs)) == 6
        for av in a_vs:
            for bv in b_vs:
                assert bv in adj[av], "K33 failed pure-Python verifier!"
        info = f"X={qx} Y={qy} A={a_vs} B={b_vs}"
    slv.delete()
    return ("K33", mX, mY, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


# -------------------- Suite 2: Rectangular Unified U_any Conservation --------------------
def verify_rect_uany_model(
    mX: int,
    mY: int,
    q: int,
    query: str,
    M_bits: dict[tuple[int, int], bool],
    vstar: int,
    P: set[int],
    pcols: dict[int, int],
) -> str:
    real, comps, members, _, mds, _, (qx, qy) = analyze_rect_matrix_pure_python(mX, mY, M_bits)
    assert real, "M not realizable"
    classes = sorted(set(comps))
    dv = mds[vstar]
    assert vstar not in P
    for r in classes:
        if r != vstar:
            if mds[r] < dv:
                assert r in P
            if r in P:
                assert mds[r] <= dv

    all_shifts = rect_all_shifts(mX, mY, include_yx0=False)
    clauses = {}
    for E, s in all_shifts:
        if not M_bits[(E, s)]:
            dis = set()
            pairs = [rect_aligned_slots(E, s, j, mX, mY) for j in range(rect_width(E, s, mX, mY))]
            for u, v in pairs:
                if comps[u] != comps[v]:
                    dis.add((min(comps[u], comps[v]), max(comps[u], comps[v])))
            clauses[(E, s)] = dis
            if all(comps[u] in P and comps[v] in P for u, v in pairs):
                assert any(pcols[comps[u]] != pcols[comps[v]] for u, v in pairs), "P invalid!"
    if not M_bits[(1, 0)]:
        clauses[(2, 0)] = clauses[(1, 0)]

    shifts_by_E = {
        0: [(0, s) for s in range(1, mX)],
        1: [(1, s) for s in range(0, mX)],
        2: [(2, s) for s in range(0, mY)],
        3: [(3, s) for s in range(1, mY)],
    }
    ename = ("XX", "XY", "YX", "YY")
    byE = {E: {} for E in range(4)}
    for E in range(4):
        for ent, s in shifts_by_E[E]:
            if not M_bits[(ent, s)]:
                pairs = [rect_aligned_slots(ent, s, j, mX, mY) for j in range(rect_width(ent, s, mX, mY))]
                if not all((comps[u] in P or comps[u] == vstar) and (comps[v] in P or comps[v] == vstar) for u, v in pairs):
                    continue
                for cv in range(q):
                    ext = dict(pcols)
                    ext[vstar] = cv
                    if all(ext[comps[u]] == ext[comps[v]] for u, v in pairs):
                        arity = len(clauses[(ent, s)])
                        tag = "G2" if arity == 1 else f"H{arity}"
                        cont = "*" if (ent == 1 and s <= mX - mY) else ""
                        byE[E].setdefault(cv, []).append(f"{ename[ent]}({s}){cont}[{tag}]")

    cs = [set(byE[E].keys()) for E in range(4)]
    call = cs[0] | cs[1] | cs[2] | cs[3]

    if query == "eff_XX>=3":
        assert len(cs[0]) >= 3
    elif query == "eff_YY>=3":
        assert len(cs[3]) >= 3
    elif query == "eff_XY>=3":
        assert len(cs[1]) >= 3
    elif query == "eff_YX>=3":
        assert len(cs[2]) >= 3
    elif query == "eff_XX+YY>=3":
        assert len(cs[0] | cs[3]) >= 3
    elif query == "eff_XY+YX>=3":
        assert len(cs[1] | cs[2]) >= 3
    elif query == "eff_total>=4":
        assert len(call) >= 4
    elif query == "eff_all4_distinct":
        ok = any(
            len({c0, c1, c2, c3}) == 4
            for c0 in cs[0] for c1 in cs[1] for c2 in cs[2] for c3 in cs[3]
        )
        assert ok, "eff_all4_distinct failed pure-Python verifier!"
    else:
        raise ValueError(query)

    in_X = any(u < mX for u in members[vstar])
    in_Y = any(u >= mX for u in members[vstar])
    loc = "XY" if (in_X and in_Y) else ("X-only" if in_X else "Y-only")

    alpha = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    cmap = {c: (alpha[i] if i < len(alpha) else f"[{c}]") for i, c in enumerate(classes)}
    qcol = {cmap[r]: pcols[r] for r in sorted(P)}
    blk_strs = []
    for cv in sorted(call):
        srcs = []
        for E in range(4):
            srcs.extend(byE[E].get(cv, []))
        blk_strs.append(f"c={cv}:{'/'.join(srcs)}")
    return f"X={qx} Y={qy} v*={cmap[vstar]}(d*={dv},{loc}) pcols={qcol} blocked=[{', '.join(blk_strs)}]"


def run_rect_uany_conservation(task):
    mX, mY, q, query, timeout_s = task
    t0 = time.monotonic()
    base = encode_rect_g2_base(mX, mY, min_size=1)
    cnf, vp, N = base["cnf"], base["vpool"], base["N"]
    b_var, rep, same = base["b_var"], base["rep"], base["same"]
    D_max, ge_dist = add_rect_comp_dist_vars(base)

    pickV = [vp.id(("pv", r)) for r in range(N)]
    cnf.append(pickV)
    for r in range(N):
        cnf.append([-pickV[r], rep(r, r)])
        for r2 in range(r + 1, N):
            cnf.append([-pickV[r], -pickV[r2]])

    inP = [vp.id(("inP", r)) for r in range(N)]
    for r in range(N):
        cnf.append([-inP[r], rep(r, r)])
        cnf.append([-inP[r], -pickV[r]])
        for rv in range(N):
            if rv != r:
                for d in range(1, D_max + 1):
                    cnf.append([-pickV[rv], -ge_dist[r][d], ge_dist[rv][d], -inP[r]])
                    cnf.append([-pickV[rv], -rep(r, r), -ge_dist[rv][d], ge_dist[r][d], inP[r]])

    col = lambda u, c: vp.id(("col", u, c))
    for u in range(N):
        cnf.append([col(u, c) for c in range(q)])
        for c1 in range(q):
            for c2 in range(c1 + 1, q):
                cnf.append([-col(u, c1), -col(u, c2)])
    for u in range(N):
        for v in range(u + 1, N):
            for c in range(q):
                cnf.append([-same(u, v), -col(u, c), col(v, c)])
                cnf.append([-same(u, v), col(u, c), -col(v, c)])
    cnf.append([col(0, 0)])

    sInP = [vp.id(("sP", u)) for u in range(N)]
    sIsV = [vp.id(("sV", u)) for u in range(N)]
    sInPV = [vp.id(("sPV", u)) for u in range(N)]
    for u in range(N):
        for r in range(u + 1):
            cnf.append([-rep(u, r), -inP[r], sInP[u]])
            cnf.append([-rep(u, r), inP[r], -sInP[u]])
            cnf.append([-rep(u, r), -pickV[r], sIsV[u]])
            cnf.append([-rep(u, r), pickV[r], -sIsV[u]])
        cnf.append([-sInP[u], sInPV[u]])
        cnf.append([-sIsV[u], sInPV[u]])
        cnf.append([-sInPV[u], sInP[u], sIsV[u]])

    all_shifts = rect_all_shifts(mX, mY, include_yx0=False)
    for ti, (E, s) in enumerate(all_shifts):
        pairs = [rect_aligned_slots(E, s, j, mX, mY) for j in range(rect_width(E, s, mX, mY))]
        slots_t = sorted({x for p in pairs for x in p})
        suppP = vp.id(("suppP", ti))
        cnf.append([-sInP[u] for u in slots_t] + [suppP])
        for u in slots_t:
            cnf.append([-suppP, sInP[u]])
        dfs = []
        for j, (u, v) in enumerate(pairs):
            df = vp.id(("dfP", ti, j))
            for c in range(q):
                cnf.append([-df, -col(u, c), -col(v, c)])
            dfs.append(df)
        cnf.append([b_var(E, s), -suppP] + dfs)

    shifts_by_E = {
        0: [(0, s) for s in range(1, mX)],
        1: [(1, s) for s in range(0, mX)],
        2: [(2, s) for s in range(0, mY)],
        3: [(3, s) for s in range(1, mY)],
    }

    blkE = {(E, c): vp.id(("blkE", E, c)) for E in range(4) for c in range(q)}
    for E in range(4):
        for cv in range(q):
            bss = []
            for si, (ent, s) in enumerate(shifts_by_E[E]):
                pairs = [rect_aligned_slots(ent, s, j, mX, mY) for j in range(rect_width(ent, s, mX, mY))]
                slots_t = sorted({x for p in pairs for x in p})
                bs = vp.id(("bs", E, cv, si))
                bss.append(bs)
                b_ref = b_var(1, 0) if (ent == 2 and s == 0) else b_var(ent, s)
                cnf.append([-bs, -b_ref])
                for u in slots_t:
                    cnf.append([-bs, sInPV[u]])
                for u, v in pairs:
                    cnf.append([-bs, -sIsV[u], -sInP[v], col(v, cv)])
                    cnf.append([-bs, -sInP[u], -sIsV[v], col(u, cv)])
                    for k in range(q):
                        cnf.append([-bs, -sInP[u], -sInP[v], -col(u, k), col(v, k)])
            cnf.append([-blkE[(E, cv)]] + bss)

    def union_col(entries: tuple[int, ...], cv: int) -> int:
        uv = vp.id(("ucol", entries, cv))
        for E in entries:
            cnf.append([-blkE[(E, cv)], uv])
        cnf.append([-uv] + [blkE[(E, cv)] for E in entries])
        return uv

    if query == "eff_XX>=3":
        cnf.extend(CardEnc.atleast([blkE[(0, cv)] for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_YY>=3":
        cnf.extend(CardEnc.atleast([blkE[(3, cv)] for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_XY>=3":
        cnf.extend(CardEnc.atleast([blkE[(1, cv)] for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_YX>=3":
        cnf.extend(CardEnc.atleast([blkE[(2, cv)] for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_XX+YY>=3":
        cnf.extend(CardEnc.atleast([union_col((0, 3), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_XY+YX>=3":
        cnf.extend(CardEnc.atleast([union_col((1, 2), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_total>=4":
        cnf.extend(CardEnc.atleast([union_col((0, 1, 2, 3), cv) for cv in range(q)], bound=4, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_all4_distinct":
        slots = [[vp.id(("ea4", E, cv)) for cv in range(q)] for E in range(4)]
        for E in range(4):
            cnf.append(slots[E])
            for c1 in range(q):
                cnf.append([-slots[E][c1], blkE[(E, c1)]])
                for c2 in range(c1 + 1, q):
                    cnf.append([-slots[E][c1], -slots[E][c2]])
        for cv in range(q):
            for E1 in range(4):
                for E2 in range(E1 + 1, 4):
                    cnf.append([-slots[E1][cv], -slots[E2][cv]])
    else:
        raise ValueError(query)

    slv = Cadical195(bootstrap_with=cnf.clauses)
    timer = threading.Timer(timeout_s, slv.interrupt)
    timer.start()
    res = slv.solve_limited(expect_interrupt=True)
    timer.cancel()
    dt = time.monotonic() - t0
    info = ""
    if res is True:
        mdl = set(slv.get_model())
        M_bits = extract_mbits(base, mdl)
        vstar = [r for r in range(N) if pickV[r] in mdl][0]
        P = {r for r in range(N) if inP[r] in mdl}
        pcols = {r: [c for c in range(q) if col(r, c) in mdl][0] for r in P}
        info = verify_rect_uany_model(mX, mY, q, query, M_bits, vstar, P, pcols)
    slv.delete()
    return (q, mX, mY, query, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


def main() -> None:
    inspect_small_rect_q4()

    # Suite 1: Larger & skewed rectangular G2 probes
    print("\n=== Suite 1: Larger & Skewed Rectangular G2 Probes ===", flush=True)
    s1_r1_shapes = [(9, 3), (9, 7), (10, 4), (10, 5), (10, 6), (11, 4), (11, 5)]
    s1_r2_shapes = [(9, 3), (9, 7), (10, 4), (10, 5), (10, 6), (11, 3), (11, 4), (11, 5), (11, 6), (12, 4), (12, 5)]
    s1_a4_shapes = [(9, 5), (9, 6), (10, 4), (10, 5), (10, 6), (11, 5)]

    s1_tasks = (
        [(run_r1, (mX, mY, 35.0), ("R1", mX, mY)) for mX, mY in s1_r1_shapes]
        + [(run_r2, (mX, mY, 35.0), ("R2", mX, mY)) for mX, mY in s1_r2_shapes]
        + [(run_r3, (mX, mY, "XY>=3", 35.0), ("XY>=3", mX, mY)) for mX, mY in s1_r2_shapes]
        + [(run_r3, (mX, mY, "all4_distinct", 35.0), ("all4", mX, mY)) for mX, mY in s1_a4_shapes]
    )
    s1_res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        fut_map = {ex.submit(fn, arg): key for fn, arg, key in s1_tasks}
        for fut in as_completed(fut_map):
            key = fut_map[fut]
            out = fut.result()
            st, dt, info = out[-3], out[-2], out[-1]
            s1_res[key] = (st, dt, info)

    for mX, mY in s1_r2_shapes:
        r1 = f"{s1_res[('R1',mX,mY)][0]}({s1_res[('R1',mX,mY)][1]:.2f}s)" if ('R1', mX, mY) in s1_res else "-"
        r2 = f"{s1_res[('R2',mX,mY)][0]}({s1_res[('R2',mX,mY)][1]:.2f}s)"
        xy = f"{s1_res[('XY>=3',mX,mY)][0]}({s1_res[('XY>=3',mX,mY)][1]:.2f}s)"
        a4 = f"{s1_res[('all4',mX,mY)][0]}({s1_res[('all4',mX,mY)][1]:.2f}s)" if ('all4', mX, mY) in s1_res else "-"
        print(f"  ({mX:2d},{mY:2d}) | 4-core: {r1:14s} | M2_own: {r2:14s} | XY>=3: {xy:14s} | all4: {a4}")
        for tag in ("R1", "R2", "XY>=3", "all4"):
            if (tag, mX, mY) in s1_res and s1_res[(tag, mX, mY)][0] == "SAT":
                print(f"    [SAT {tag} ({mX},{mY})] {s1_res[(tag, mX, mY)][2]}")

    # Suite 3: Rectangular M2_simplicial & has_K33
    print("\n=== Suite 3: Rectangular M2_simplicial & has_K33 ===", flush=True)
    simp_shapes = [(9, 4), (9, 5), (9, 6), (10, 4), (10, 5)]
    k33_shapes = [(5, 4), (6, 4), (6, 5), (7, 4), (7, 5), (8, 4), (8, 5), (9, 5)]
    s3_res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(run_r4_simplicial, (mX, mY, 35.0)) for mX, mY in simp_shapes] + [
            ex.submit(run_rect_k33, (mX, mY, 35.0)) for mX, mY in k33_shapes
        ]
        for fut in as_completed(futs):
            kind, mX, mY, st, dt, info = fut.result()
            s3_res[(kind, mX, mY)] = (st, dt, info)
    for mX, mY in sorted(set(simp_shapes) | set(k33_shapes)):
        sp = f"{s3_res[('M2_simplicial',mX,mY)][0]}({s3_res[('M2_simplicial',mX,mY)][1]:.2f}s)" if ('M2_simplicial', mX, mY) in s3_res else "-"
        k3 = f"{s3_res[('K33',mX,mY)][0]}({s3_res[('K33',mX,mY)][1]:.2f}s)" if ('K33', mX, mY) in s3_res else "-"
        print(f"  ({mX:2d},{mY:2d}) | M2_simplicial: {sp:14s} | has_K33: {k3}")
        for tag in ("M2_simplicial", "K33"):
            if (tag, mX, mY) in s3_res and s3_res[(tag, mX, mY)][0] == "SAT":
                print(f"    [SAT {tag} ({mX},{mY})] {s3_res[(tag, mX, mY)][2]}")

    # Suite 2: Rectangular unified U_any conservation laws
    print("\n=== Suite 2: Rectangular Unified U_any Conservation Laws ===", flush=True)
    u_full_shapes = [(5, 3), (6, 3), (6, 4), (7, 3), (7, 4), (7, 5), (8, 3), (8, 4), (8, 5), (9, 4), (9, 5), (9, 6)]
    u_full_queries = ["eff_XX>=3", "eff_YY>=3", "eff_XY>=3", "eff_YX>=3", "eff_XX+YY>=3", "eff_XY+YX>=3", "eff_all4_distinct", "eff_total>=4"]
    u_10_shapes = [(10, 4), (10, 5)]
    u_10_queries = ["eff_XX>=3", "eff_XY>=3", "eff_total>=4"]
    q5_shapes = [(5, 3), (6, 4), (7, 4), (7, 5), (8, 4), (8, 5), (9, 4), (9, 5)]

    u_tasks = (
        [(mX, mY, 4, qy, 35.0) for mX, mY in u_full_shapes for qy in u_full_queries]
        + [(mX, mY, 4, qy, 35.0) for mX, mY in u_10_shapes for qy in u_10_queries]
        + [(mX, mY, 5, "eff_total>=4", 35.0) for mX, mY in q5_shapes]
    )
    u_res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_rect_uany_conservation, t) for t in u_tasks]):
            q, mX, mY, qy, st, dt, info = fut.result()
            u_res[(q, mX, mY, qy)] = (st, dt, info)

    hdr = " (mX,mY) | " + " | ".join(f"{qy.replace('eff_',''):^13s}" for qy in u_full_queries)
    print("\nRectangular q = 4 Unified Table:")
    print(hdr)
    print("-" * len(hdr))
    for mX, mY in u_full_shapes + u_10_shapes:
        cells = []
        for qy in u_full_queries:
            if (4, mX, mY, qy) in u_res:
                st, dt, _ = u_res[(4, mX, mY, qy)]
                cells.append(f"{st:7s} {dt:4.1f}s")
            else:
                cells.append(f"{'-':^13s}")
        print(f" ({mX:2d},{mY:2d}) | " + " | ".join(cells))
        for qy in u_full_queries:
            if (4, mX, mY, qy) in u_res and u_res[(4, mX, mY, qy)][0] == "SAT":
                print(f"    [q=4 SAT ({mX},{mY}) {qy}] {u_res[(4, mX, mY, qy)][2]}")

    print("\nRectangular q = 5 (`eff_total>=4`):")
    for mX, mY in q5_shapes:
        st, dt, info = u_res[(5, mX, mY, "eff_total>=4")]
        print(f"  ({mX:2d},{mY:2d}): {st:7s} ({dt:5.2f}s) {info}")


if __name__ == "__main__":
    main()
