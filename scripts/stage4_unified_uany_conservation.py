#!/usr/bin/env python3
"""
Unified U_any + M2_strong conservation probes.

Tests whether our M2_strong per-entry conservation laws (`XX<=2`, `XY<=2`,
`XX+YY<=2`, `XY+YX<=2`) and palette-independent `<=3` total bound hold for
*effective colour-blocking shifts* in `U_any` (combining G_2(M)-edges and
critical H_{>=2}(M)-hyperedges under any valid partial q-colouring of a
reverse-M2 prefix P):

  - Suite C: 1-word `U_any` Rosetta Stone test (`q = 2` and `q = 3`, `m = 3..10`),
    testing whether a single word's autocorrelation can block >= 2 colours at v*.
  - Suite A: 2-word `q = 4` effective per-entry conservation laws (`m = 4..10`),
    plus `eff_total>=4` cross-check against `U_any`.
  - Suite B: 2-word `q = 5` palette-independence test (`m = 4..9`, `eff_total>=4`).
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

from stage0a_g2_sat import aligned_slots, analyze_matrix_pure_python, encode_g2_base
from stage0_peeling_sat import add_comp_dist_vars


# -------------------- 1-Word Unified U_any (Suite C) --------------------
def analyze_1word_pure_python(m: int, v_bits: dict[int, bool]):
    par = list(range(m))

    def find(x: int) -> int:
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                par[rb] = ra
            else:
                par[ra] = rb

    for s in range(1, m):
        if v_bits[s]:
            for j in range(m - s):
                union(s + j, j)
    comps = [find(i) for i in range(m)]
    classes = sorted(set(comps))
    members = {c: [i for i in range(m) if comps[i] == c] for c in classes}
    mds = {c: min(min(i, m - 1 - i) for i in members[c]) for c in classes}

    adj = {c: set() for c in classes}
    clauses = {}
    for s in range(1, m):
        if not v_bits[s]:
            dis = set()
            for j in range(m - s):
                cu, cv = comps[s + j], comps[j]
                if cu != cv:
                    dis.add((min(cu, cv), max(cu, cv)))
            if not dis:
                return False, comps, members, mds, {}, {}
            clauses[s] = dis
            if len(dis) == 1:
                a, b = next(iter(dis))
                adj[a].add(b)
                adj[b].add(a)
    alpha = "abcdefghijklmnopqrstuvwxyz"
    cmap = {c: alpha[idx] for idx, c in enumerate(classes)}
    qword = "".join(cmap[comps[i]] for i in range(m))
    return True, comps, members, mds, adj, clauses, qword


def run_1word_uany(task):
    m, q, timeout_s = task
    t0 = time.monotonic()
    vp = IDPool()
    cnf = CNF()

    def b_var(s: int) -> int:
        return vp.id(("b1", s))

    def rep(i: int, r: int) -> int:
        return vp.id(("rep1", i, r))

    def same(i: int, j: int) -> int:
        return vp.id(("same1", i, j))

    cnf.append([b_var(0)])
    for i in range(m):
        cnf.append([rep(i, r) for r in range(i + 1)])
        for r1 in range(i + 1):
            for r2 in range(r1 + 1, i + 1):
                cnf.append([-rep(i, r1), -rep(i, r2)])

    for i in range(m):
        for j in range(i + 1, m):
            sm = same(i, j)
            for r in range(i + 1):
                cnf.append([-rep(i, r), -rep(j, r), sm])
                cnf.append([-rep(i, r), rep(j, r), -sm])
            al = b_var(j - i)
            for r in range(i + 1):
                cnf.append([-al, -rep(i, r), rep(j, r)])
                cnf.append([-al, rep(i, r), -rep(j, r)])
            for r in range(i + 1, j + 1):
                cnf.append([-al, -rep(j, r)])

    L_max = m - 1
    ge_lvl = lambda i, t: vp.id(("gl1", i, t))
    for i in range(m):
        for t in range(2, L_max + 1):
            cnf.append([-ge_lvl(i, t), ge_lvl(i, t - 1)])
        cnf.append([-rep(i, i), -ge_lvl(i, 1)])
        if i > 0:
            nbrs = [w for w in range(m) if w != i]
            pl = [vp.id(("p1", i, w)) for w in nbrs]
            cnf.append([rep(i, i)] + pl)
            for w, pw in zip(nbrs, pl):
                al = b_var(abs(i - w))
                cnf.append([-pw, al])
                cnf.append([-pw, -rep(i, i)])
                cnf.append([-pw, ge_lvl(i, 1)])
                for t in range(1, L_max):
                    cnf.append([-pw, -ge_lvl(w, t), ge_lvl(i, t + 1)])
                cnf.append([-pw, -ge_lvl(w, L_max)])

    # Realizability
    for s in range(1, m):
        cnf.append([b_var(s)] + [-same(j, s + j) for j in range(m - s)])

    # minDist(C_r)
    D_max = (m - 1) // 2
    ge_dist = {}
    for r in range(m):
        ge_dist[r] = {}
        for d in range(1, D_max + 1):
            gd = vp.id(("gd1", r, d))
            ge_dist[r][d] = gd
            bad = [rep(i, r) for i in range(r, m) if min(i, m - 1 - i) < d]
            for bu in bad:
                cnf.append([-gd, -bu])
            cnf.append(bad + [gd])

    pickV = [vp.id(("pv1", r)) for r in range(m)]
    cnf.append(pickV)
    for r in range(m):
        cnf.append([-pickV[r], rep(r, r)])
        for r2 in range(r + 1, m):
            cnf.append([-pickV[r], -pickV[r2]])

    inP = [vp.id(("inP1", r)) for r in range(m)]
    for r in range(m):
        cnf.append([-inP[r], rep(r, r)])
        cnf.append([-inP[r], -pickV[r]])
        for rv in range(m):
            if rv != r:
                for d in range(1, D_max + 1):
                    cnf.append([-pickV[rv], -ge_dist[r][d], ge_dist[rv][d], -inP[r]])
                    cnf.append([-pickV[rv], -rep(r, r), -ge_dist[rv][d], ge_dist[r][d], inP[r]])

    col = lambda i, c: vp.id(("c1", i, c))
    for i in range(m):
        cnf.append([col(i, c) for c in range(q)])
        for c1 in range(q):
            for c2 in range(c1 + 1, q):
                cnf.append([-col(i, c1), -col(i, c2)])
    for i in range(m):
        for j in range(i + 1, m):
            for c in range(q):
                cnf.append([-same(i, j), -col(i, c), col(j, c)])
                cnf.append([-same(i, j), col(i, c), -col(j, c)])
    cnf.append([col(0, 0)])

    sInP = [vp.id(("sP1", i)) for i in range(m)]
    sIsV = [vp.id(("sV1", i)) for i in range(m)]
    sInPV = [vp.id(("sPV1", i)) for i in range(m)]
    for i in range(m):
        for r in range(i + 1):
            cnf.append([-rep(i, r), -inP[r], sInP[i]])
            cnf.append([-rep(i, r), inP[r], -sInP[i]])
            cnf.append([-rep(i, r), -pickV[r], sIsV[i]])
            cnf.append([-rep(i, r), pickV[r], -sIsV[i]])
        cnf.append([-sInP[i], sInPV[i]])
        cnf.append([-sIsV[i], sInPV[i]])
        cnf.append([-sInPV[i], sInP[i], sIsV[i]])

    # P valid
    for s in range(1, m):
        pairs = [(s + j, j) for j in range(m - s)]
        slots = sorted({x for p in pairs for x in p})
        suppP = vp.id(("suppP1", s))
        cnf.append([-sInP[u] for u in slots] + [suppP])
        for u in slots:
            cnf.append([-suppP, sInP[u]])
        dfs = []
        for j, (u, v) in enumerate(pairs):
            df = vp.id(("df1", s, j))
            for c in range(q):
                cnf.append([-df, -col(u, c), -col(v, c)])
            dfs.append(df)
        cnf.append([b_var(s), -suppP] + dfs)

    # Blocked colours at v*: >= 2 distinct colours blocked
    blk_c = [vp.id(("blkc1", c)) for c in range(q)]
    for cv in range(q):
        bss = []
        for s in range(1, m):
            pairs = [(s + j, j) for j in range(m - s)]
            slots = sorted({x for p in pairs for x in p})
            bs = vp.id(("bs1", cv, s))
            bss.append(bs)
            cnf.append([-bs, -b_var(s)])
            for u in slots:
                cnf.append([-bs, sInPV[u]])
            for u, v in pairs:
                cnf.append([-bs, -sIsV[u], -sInP[v], col(v, cv)])
                cnf.append([-bs, -sInP[u], -sIsV[v], col(u, cv)])
                for k in range(q):
                    cnf.append([-bs, -sInP[u], -sInP[v], -col(u, k), col(v, k)])
        cnf.append([-blk_c[cv]] + bss)
    cnf.extend(CardEnc.atleast(blk_c, bound=2, vpool=vp, encoding=EncType.seqcounter))

    slv = Cadical195(bootstrap_with=cnf.clauses)
    timer = threading.Timer(timeout_s, slv.interrupt)
    timer.start()
    res = slv.solve_limited(expect_interrupt=True)
    timer.cancel()
    dt = time.monotonic() - t0
    info = ""
    if res is True:
        mdl = set(slv.get_model())
        v_bits = {s: (b_var(s) in mdl) for s in range(m)}
        vstar = [r for r in range(m) if pickV[r] in mdl][0]
        P = sorted(r for r in range(m) if inP[r] in mdl)
        pcols = {r: [c for c in range(q) if col(r, c) in mdl][0] for r in P}
        real, comps, _, mds, _, clauses, qword = analyze_1word_pure_python(m, v_bits)
        assert real
        dv = mds[vstar]
        for r in set(comps):
            if r != vstar:
                if mds[r] < dv:
                    assert r in P
                if r in P:
                    assert mds[r] <= dv
        for s in range(1, m):
            if not v_bits[s]:
                pairs = [(s + j, j) for j in range(m - s)]
                if all(comps[u] in P and comps[v] in P for u, v in pairs):
                    assert any(pcols[comps[u]] != pcols[comps[v]] for u, v in pairs)
        blocked = {}
        for cv in range(q):
            ext = dict(pcols)
            ext[vstar] = cv
            for s in range(1, m):
                if not v_bits[s]:
                    pairs = [(s + j, j) for j in range(m - s)]
                    if all(comps[u] in ext and comps[v] in ext for u, v in pairs):
                        if all(ext[comps[u]] == ext[comps[v]] for u, v in pairs):
                            kind = "G2" if len(clauses[s]) == 1 else f"H{len(clauses[s])}"
                            blocked.setdefault(cv, []).append(f"s={s}[{kind}]")
        assert len(blocked) >= 2, "1-word U_any verifier failed!"
        info = f"w={qword} v*={vstar}(d*={dv}) pcols={pcols} blocked={blocked}"
    slv.delete()
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return ("1W", m, q, st, dt, info)


# -------------------- 2-Word Unified U_any Conservation (Suites A & B) --------------------
def verify_uany_model(
    m: int,
    q: int,
    query: str,
    M_bits: dict[tuple[int, int], bool],
    vstar: int,
    P: set[int],
    pcols: dict[int, int],
) -> str:
    real, comps, members, adj = analyze_matrix_pure_python(m, M_bits)
    assert real, "M not realizable"
    classes = sorted(set(comps))
    mds = {c: min(min(u % m, m - 1 - (u % m)) for u in members[c]) for c in classes}
    dv = mds[vstar]
    assert vstar not in P
    for r in classes:
        if r != vstar:
            if mds[r] < dv:
                assert r in P
            if r in P:
                assert mds[r] <= dv

    all_shifts = [(1, 0)] + [(E, s) for E in range(4) for s in range(1, m)]
    clauses = {}
    for E, s in all_shifts:
        if not M_bits[(E, s)]:
            dis = set()
            for j in range(m - s):
                u, v = aligned_slots(E, s, j, m)
                if comps[u] != comps[v]:
                    dis.add((min(comps[u], comps[v]), max(comps[u], comps[v])))
            clauses[(E, s)] = dis
            pairs = [aligned_slots(E, s, j, m) for j in range(m - s)]
            if all(comps[u] in P and comps[v] in P for u, v in pairs):
                assert any(pcols[comps[u]] != pcols[comps[v]] for u, v in pairs), "P invalid!"

    shifts_by_E = {
        0: [(0, s) for s in range(1, m)],
        1: [(1, s) for s in range(0, m)],
        2: [(2, s) for s in range(1, m)],
        3: [(3, s) for s in range(1, m)],
    }
    ename = ("XX", "XY", "YX", "YY")
    byE = {E: {} for E in range(4)}
    for E in range(4):
        for ent, s in shifts_by_E[E]:
            if not M_bits[(ent, s)]:
                pairs = [aligned_slots(ent, s, j, m) for j in range(m - s)]
                if not all((comps[u] in P or comps[u] == vstar) and (comps[v] in P or comps[v] == vstar) for u, v in pairs):
                    continue
                for cv in range(q):
                    ext = dict(pcols)
                    ext[vstar] = cv
                    if all(ext[comps[u]] == ext[comps[v]] for u, v in pairs):
                        arity = len(clauses[(ent, s)])
                        tag = "G2" if arity == 1 else f"H{arity}"
                        byE[E].setdefault(cv, []).append(f"{ename[ent]}({s})[{tag}]")

    c0 = set(byE[0].keys())
    c1 = set(byE[1].keys())
    c2 = set(byE[2].keys())
    c3 = set(byE[3].keys())
    call = c0 | c1 | c2 | c3

    if query == "eff_XX>=3":
        assert len(c0) >= 3
    elif query == "eff_XY>=3":
        assert len(c1) >= 3
    elif query == "eff_XX+YY>=3":
        assert len(c0 | c3) >= 3
    elif query == "eff_XY+YX>=3":
        assert len(c1 | c2) >= 3
    elif query == "eff_total>=4":
        assert len(call) >= 4
    else:
        raise ValueError(query)

    alpha = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    cmap = {c: (alpha[i] if i < len(alpha) else f"[{c}]") for i, c in enumerate(classes)}
    qx = "".join(cmap[comps[i]] for i in range(m))
    qy = "".join(cmap[comps[m + j]] for j in range(m))
    qcol = {cmap[r]: pcols[r] for r in sorted(P)}
    blk_strs = []
    for cv in sorted(call):
        srcs = []
        for E in range(4):
            srcs.extend(byE[E].get(cv, []))
        blk_strs.append(f"c={cv}:{'/'.join(srcs)}")
    return f"X={qx} Y={qy} v*={cmap[vstar]}(d*={dv}) pcols={qcol} blocked=[{', '.join(blk_strs)}]"


def run_2word_uany(task):
    m, q, query, timeout_s = task
    t0 = time.monotonic()
    symbreak = query not in ("eff_XX>=3", "eff_XY>=3")
    base = encode_g2_base(m, min_size=1, symbreak=symbreak)
    cnf, vp, N = base["cnf"], base["vpool"], base["N"]
    b_var, rep, same = base["b_var"], base["rep"], base["same"]
    D_max, ge_dist = add_comp_dist_vars(base)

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

    # P valid on all 0-shifts supported inside P
    all_shifts = [(1, 0)] + [(E, s) for E in range(4) for s in range(1, m)]
    for ti, (E, s) in enumerate(all_shifts):
        pairs = [aligned_slots(E, s, j, m) for j in range(m - s)]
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
        guard = [-suppP] if (E == 1 and s == 0) else [b_var(E, s), -suppP]
        cnf.append(guard + dfs)

    shifts_by_E = {
        0: [(0, s) for s in range(1, m)],
        1: [(1, s) for s in range(0, m)],
        2: [(2, s) for s in range(1, m)],
        3: [(3, s) for s in range(1, m)],
    }

    blkE = {(E, c): vp.id(("blkE", E, c)) for E in range(4) for c in range(q)}
    for E in range(4):
        for cv in range(q):
            bss = []
            for si, (ent, s) in enumerate(shifts_by_E[E]):
                pairs = [aligned_slots(ent, s, j, m) for j in range(m - s)]
                slots_t = sorted({x for p in pairs for x in p})
                bs = vp.id(("bs", E, cv, si))
                bss.append(bs)
                if not (ent == 1 and s == 0):
                    cnf.append([-bs, -b_var(ent, s)])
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
    elif query == "eff_XY>=3":
        cnf.extend(CardEnc.atleast([blkE[(1, cv)] for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_XX+YY>=3":
        cnf.extend(CardEnc.atleast([union_col((0, 3), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_XY+YX>=3":
        cnf.extend(CardEnc.atleast([union_col((1, 2), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "eff_total>=4":
        cnf.extend(CardEnc.atleast([union_col((0, 1, 2, 3), cv) for cv in range(q)], bound=4, vpool=vp, encoding=EncType.seqcounter))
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
        M_bits = {(E, s): (b_var(E, s) in mdl) for E in range(4) for s in range(m)}
        vstar = [r for r in range(N) if pickV[r] in mdl][0]
        P = {r for r in range(N) if inP[r] in mdl}
        pcols = {r: [c for c in range(q) if col(r, c) in mdl][0] for r in P}
        info = verify_uany_model(m, q, query, M_bits, vstar, P, pcols)
    slv.delete()
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return ("2W", m, q, query, st, dt, info)


def main() -> None:
    print("=== Suite C: 1-word U_any Rosetta Stone (`1w_eff >= 2`, m = 3..10, q = 2, 3) ===", flush=True)
    c_tasks = [(m, q, 30.0) for q in (2, 3) for m in range(3, 11)]
    c_res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_1word_uany, t) for t in c_tasks]):
            _, m, q, st, dt, info = fut.result()
            c_res[(q, m)] = (st, dt, info)
    for m in range(3, 11):
        s2, d2, i2 = c_res[(2, m)]
        s3, d3, i3 = c_res[(3, m)]
        print(f"  m={m:2d} | q=2: {s2:7s} ({d2:5.2f}s) | q=3: {s3:7s} ({d3:5.2f}s)")
        if i2:
            print(f"    [q=2 SAT] {i2}")
        if i3:
            print(f"    [q=3 SAT] {i3}")

    print("\n=== Suite A: 2-word q = 4 unified U_any conservation laws (m = 4..10) ===", flush=True)
    a_queries = ["eff_XX>=3", "eff_XY>=3", "eff_XX+YY>=3", "eff_XY+YX>=3", "eff_total>=4"]
    a_tasks = [(m, 4, qy, 45.0) for m in range(4, 11) for qy in a_queries]
    print("=== Suite B: 2-word q = 5 unified U_any `eff_total >= 4` (m = 4..9) ===", flush=True)
    b_tasks = [(m, 5, "eff_total>=4", 45.0) for m in range(4, 10)]

    ab_res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_2word_uany, t) for t in (a_tasks + b_tasks)]):
            _, m, q, qy, st, dt, info = fut.result()
            ab_res[(q, m, qy)] = (st, dt, info)

    print("\nSuite A Table (q = 4):")
    hdr = "   m | " + " | ".join(f"{qy:^14s}" for qy in a_queries)
    print(hdr)
    print("-" * len(hdr))
    for m in range(4, 11):
        cells = [f"{ab_res[(4, m, qy)][0]:7s} {ab_res[(4, m, qy)][1]:5.2f}s" for qy in a_queries]
        print(f"  {m:2d} | " + " | ".join(cells))
        for qy in a_queries:
            st, _, info = ab_res[(4, m, qy)]
            if st == "SAT":
                print(f"    [q=4 SAT m={m} {qy}] {info}")

    print("\nSuite B Table (q = 5, eff_total >= 4):")
    for m in range(4, 10):
        st, dt, info = ab_res[(5, m, "eff_total>=4")]
        print(f"  m={m:2d}: {st:7s} ({dt:5.2f}s) {info}")


if __name__ == "__main__":
    main()
