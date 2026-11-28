#!/usr/bin/env python3
"""
Rectangular (unequal-length, mX > mY >= 1) SAT probes for word-pair overlap saturation.

Tests whether the square-case structural invariants (`G2` 3-degeneracy, `M2_strong` under
`own` boundary distance, per-entry conservation laws, `M2_simplicial`, and universal 1-step
reverse-`M2` 4-colour extendability `U_any`) survive for unequal lengths (mX, mY) under
Gemini's rectangular overlap definition `width(A, B, s) = min(len(A) - s, len(B))`.
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195


def rect_len(E: int, mX: int, mY: int) -> int:
    return mX if E in (0, 1) else mY


def rect_width(E: int, s: int, mX: int, mY: int) -> int:
    if E == 0:
        return mX - s
    if E == 1:
        return min(mX - s, mY)
    if E == 2:
        return min(mY - s, mX)
    return mY - s


def rect_aligned_slots(E: int, s: int, j: int, mX: int, mY: int) -> tuple[int, int]:
    """Return slot indices in 0..mX+mY-1 aligned by entry E (0=XX,1=XY,2=YX,3=YY), shift s, offset j."""
    u_off = 0 if E in (0, 1) else mX
    v_off = 0 if E in (0, 2) else mX
    return u_off + s + j, v_off + j


def rect_slot_dist_own(u: int, mX: int, mY: int) -> int:
    if u < mX:
        return min(u, mX - 1 - u)
    j = u - mX
    return min(j, mY - 1 - j)


def rect_all_shifts(mX: int, mY: int, include_yx0: bool = False) -> list[tuple[int, int]]:
    shifts = [(1, 0)]
    if include_yx0:
        shifts.append((2, 0))
    for E in range(4):
        for s in range(1, rect_len(E, mX, mY)):
            shifts.append((E, s))
    return shifts


def analyze_rect_matrix_pure_python(mX: int, mY: int, M_bits: dict[tuple[int, int], bool]):
    """
    Pure-Python verifier for rectangular M_bits.
    Returns (realizable, comps, members, adj, min_dists_own, clauses, quot_words).
    """
    N = mX + mY
    par = list(range(N))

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

    if not M_bits[(0, 0)] or not M_bits[(3, 0)] or M_bits[(1, 0)] != M_bits[(2, 0)]:
        return False, [], {}, {}, {}, [], ("", "")

    for E in range(4):
        for s in range(rect_len(E, mX, mY)):
            if M_bits[(E, s)]:
                for j in range(rect_width(E, s, mX, mY)):
                    u, v = rect_aligned_slots(E, s, j, mX, mY)
                    union(u, v)

    comps = [find(i) for i in range(N)]
    distinct_comps = sorted(set(comps))
    members: dict[int, list[int]] = {c: [] for c in distinct_comps}
    for i, c in enumerate(comps):
        members[c].append(i)

    min_dists = {
        c: min(rect_slot_dist_own(u, mX, mY) for u in members[c]) for c in distinct_comps
    }

    adj: dict[int, set[int]] = {c: set() for c in distinct_comps}
    clauses: list[tuple[int, int, frozenset[tuple[int, int]]]] = []
    for E, s in rect_all_shifts(mX, mY, include_yx0=False):
        if not M_bits[(E, s)]:
            disagree = set()
            for j in range(rect_width(E, s, mX, mY)):
                u, v = rect_aligned_slots(E, s, j, mX, mY)
                cu, cv = comps[u], comps[v]
                if cu != cv:
                    disagree.add((min(cu, cv), max(cu, cv)))
            if not disagree:
                return False, comps, members, {}, min_dists, [], ("", "")
            clauses.append((E, s, frozenset(disagree)))
            if len(disagree) == 1:
                a, b = next(iter(disagree))
                adj[a].add(b)
                adj[b].add(a)

    alpha = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    cmap = {c: (alpha[i] if i < len(alpha) else f"[{c}]") for i, c in enumerate(distinct_comps)}
    qx = "".join(cmap[comps[i]] for i in range(mX))
    qy = "".join(cmap[comps[mX + j]] for j in range(mY))
    return True, comps, members, adj, min_dists, clauses, (qx, qy)


def encode_rect_g2_base(mX: int, mY: int, min_size: int = 1) -> dict:
    """
    Build base CNF + handles for any realizable rectangular correlation matrix M of shape (mX, mY),
    mX >= mY >= 1, and a subset S of equivalence classes with induced G_2(M)-edges `edgeS`.
    """
    assert mX >= mY >= 1
    N = mX + mY
    vpool = IDPool()
    cnf = CNF()

    def b_var(E: int, s: int) -> int:
        return vpool.id(("b", E, s))

    cnf.append([b_var(0, 0)])
    cnf.append([b_var(3, 0)])
    # b(1, 0) <-> b(2, 0) because both align X[0..mY-1] with Y[0..mY-1]
    cnf.append([-b_var(1, 0), b_var(2, 0)])
    cnf.append([b_var(1, 0), -b_var(2, 0)])

    def adj_lit(u: int, v: int) -> int:
        assert 0 <= u < v < N
        if u < mX and v < mX:
            return b_var(0, v - u)
        if u >= mX and v >= mX:
            return b_var(3, v - u)
        i, j = u, v - mX
        if i > j:
            return b_var(1, i - j)
        if i < j:
            return b_var(2, j - i)
        return b_var(1, 0)

    def adj_sym(u: int, w: int) -> int:
        return adj_lit(u, w) if u < w else adj_lit(w, u)

    def rep(u: int, r: int) -> int:
        return vpool.id(("rep", u, r))

    for u in range(N):
        cnf.append([rep(u, r) for r in range(u + 1)])
        for r1 in range(u + 1):
            for r2 in range(r1 + 1, u + 1):
                cnf.append([-rep(u, r1), -rep(u, r2)])

    def same(u: int, v: int) -> int:
        return vpool.id(("same", u, v))

    for u in range(N):
        for v in range(u + 1, N):
            sm = same(u, v)
            for r in range(u + 1):
                cnf.append([-rep(u, r), -rep(v, r), sm])
                cnf.append([-rep(u, r), rep(v, r), -sm])

    for u in range(N):
        for v in range(u + 1, N):
            al = adj_lit(u, v)
            for r in range(u + 1):
                cnf.append([-al, -rep(u, r), rep(v, r)])
                cnf.append([-al, rep(u, r), -rep(v, r)])
            for r in range(u + 1, v + 1):
                cnf.append([-al, -rep(v, r)])

    L_max = N - 1

    def ge_lvl(u: int, t: int) -> int:
        return vpool.id(("ge_lvl", u, t))

    for u in range(N):
        for t in range(2, L_max + 1):
            cnf.append([-ge_lvl(u, t), ge_lvl(u, t - 1)])
        cnf.append([-rep(u, u), -ge_lvl(u, 1)])
        if u > 0:
            nbrs = [w for w in range(N) if w != u]
            par_lits = [vpool.id(("par", u, w)) for w in nbrs]
            cnf.append([rep(u, u)] + par_lits)
            for w, pw in zip(nbrs, par_lits):
                al = adj_sym(u, w)
                cnf.append([-pw, al])
                cnf.append([-pw, -rep(u, u)])
                cnf.append([-pw, ge_lvl(u, 1)])
                for t in range(1, L_max):
                    cnf.append([-pw, -ge_lvl(w, t), ge_lvl(u, t + 1)])
                cnf.append([-pw, -ge_lvl(w, L_max)])

    # Realizability for all shifts except diagonal (0,0) and (3,0);
    # note (2,0) is implied by (1,0) via b(1,0) <-> b(2,0).
    for E, s in rect_all_shifts(mX, mY, include_yx0=False):
        dis = [
            -same(*sorted(rect_aligned_slots(E, s, j, mX, mY)))
            for j in range(rect_width(E, s, mX, mY))
        ]
        cnf.append([b_var(E, s)] + dis)

    def inS(r: int) -> int:
        return vpool.id(("inS", r))

    for r in range(N):
        cnf.append([-inS(r), rep(r, r)])

    if min_size >= 1:
        cnf.extend(CardEnc.atleast([inS(r) for r in range(N)], bound=min_size, vpool=vpool, encoding=EncType.seqcounter))

    shifts = rect_all_shifts(mX, mY, include_yx0=False)

    def isG2(ti: int) -> int:
        return vpool.id(("isG2", ti))

    def r_lo(ti: int, r: int) -> int:
        return vpool.id(("r_lo", ti, r))

    def r_hi(ti: int, r: int) -> int:
        return vpool.id(("r_hi", ti, r))

    for ti, (E, s) in enumerate(shifts):
        g2 = isG2(ti)
        cnf.append([-g2, -b_var(E, s)])
        los = [r_lo(ti, r) for r in range(N)]
        his = [r_hi(ti, r) for r in range(N)]
        cnf.append([-g2] + los)
        cnf.append([-g2] + his)
        for r in range(N):
            cnf.append([-r_lo(ti, r), g2])
            cnf.append([-r_lo(ti, r), inS(r)])
            cnf.append([-r_hi(ti, r), g2])
            cnf.append([-r_hi(ti, r), inS(r)])
        for r1 in range(N):
            for r2 in range(r1 + 1, N):
                cnf.append([-r_lo(ti, r1), -r_lo(ti, r2)])
                cnf.append([-r_hi(ti, r1), -r_hi(ti, r2)])
        for r1 in range(N):
            for r2 in range(r1 + 1):
                cnf.append([-r_lo(ti, r1), -r_hi(ti, r2)])

        seen_slots: set[int] = set()
        seen_pairs: set[tuple[int, int]] = set()
        for j in range(rect_width(E, s, mX, mY)):
            u, v = rect_aligned_slots(E, s, j, mX, mY)
            p_lo, p_hi = (u, v) if u < v else (v, u)
            seen_slots.add(p_lo)
            seen_slots.add(p_hi)
            seen_pairs.add((p_lo, p_hi))

        def inEnd(p: int, _ti=ti) -> int:
            return vpool.id(("inEnd", _ti, p))

        for p in sorted(seen_slots):
            ep = inEnd(p)
            for r in range(p + 1):
                cnf.append([-ep, -rep(p, r), r_lo(ti, r), r_hi(ti, r)])

        for p_lo, p_hi in sorted(seen_pairs):
            sm = same(p_lo, p_hi)
            cnf.append([-g2, sm, inEnd(p_lo)])
            cnf.append([-g2, sm, inEnd(p_hi)])

    def edgeS(r1: int, r2: int) -> int:
        return vpool.id(("edgeS", r1, r2))

    for r1 in range(N):
        for r2 in range(r1 + 1, N):
            es = edgeS(r1, r2)
            cnf.append([-es, inS(r1)])
            cnf.append([-es, inS(r2)])
            witnesses = []
            for ti in range(len(shifts)):
                se = vpool.id(("se", ti, r1, r2))
                cnf.append([-se, isG2(ti)])
                cnf.append([-se, r_lo(ti, r1)])
                cnf.append([-se, r_hi(ti, r2)])
                witnesses.append(se)
            cnf.append([-es] + witnesses)

    return {
        "mX": mX,
        "mY": mY,
        "N": N,
        "cnf": cnf,
        "vpool": vpool,
        "b_var": b_var,
        "rep": rep,
        "same": same,
        "inS": inS,
        "edgeS": edgeS,
    }


def add_min_deg_guard(base: dict, guard_var_fn, k: int, tag: str) -> None:
    N = base["N"]
    cnf = base["cnf"]
    vpool = base["vpool"]
    edgeS = base["edgeS"]
    for r in range(N):
        inc = [edgeS(min(r, r2), max(r, r2)) for r2 in range(N) if r2 != r]
        offs = [vpool.id((tag, "deg_off", r, i)) for i in range(k)]
        g = guard_var_fn(r)
        for oi in offs:
            cnf.append([-g, -oi])
        cnf.extend(CardEnc.atleast(inc + offs, bound=k, vpool=vpool, encoding=EncType.seqcounter))


def add_rect_comp_dist_vars(base: dict):
    """Exact ge_dist[r][d] <-> (rep(r,r) -> minDist_own(C_r) >= d) for d = 1..D_max."""
    mX, mY, N = base["mX"], base["mY"], base["N"]
    cnf, vpool, rep = base["cnf"], base["vpool"], base["rep"]
    D_max = (mX - 1) // 2
    ge_dist = {}
    for r in range(N):
        ge_dist[r] = {}
        for d in range(1, D_max + 1):
            gd = vpool.id(("ge_dist", r, d))
            ge_dist[r][d] = gd
            bad = [rep(u, r) for u in range(r, N) if rect_slot_dist_own(u, mX, mY) < d]
            for bu in bad:
                cnf.append([-gd, -bu])
            cnf.append(bad + [gd])
    return D_max, ge_dist


def extract_mbits(base: dict, mdl: set[int]) -> dict[tuple[int, int], bool]:
    mX, mY, b_var = base["mX"], base["mY"], base["b_var"]
    return {(E, s): (b_var(E, s) in mdl) for E in range(4) for s in range(rect_len(E, mX, mY))}


def format_rect_witness(mX: int, mY: int, M_bits: dict[tuple[int, int], bool], focus_v: int | None = None) -> str:
    real, comps, members, adj, mds, _, (qx, qy) = analyze_rect_matrix_pure_python(mX, mY, M_bits)
    assert real, "Witness failed pure-Python realizability check!"
    parts = [f"X={qx} Y={qy}"]
    if focus_v is None:
        # pick first vertex violating M2_strong if any
        for v in sorted(adj):
            dv = mds[v]
            nbs = [u for u in adj[v] if mds[u] <= dv]
            if len(nbs) >= 4:
                focus_v = v
                break
    if focus_v is not None and focus_v in adj:
        dv = mds[focus_v]
        # find shifts witnessing G2 edges from focus_v to <=dv neighbours
        nbs = sorted(u for u in adj[focus_v] if mds[u] <= dv)
        trig = {}
        for E, s in rect_all_shifts(mX, mY, include_yx0=True):
            if not M_bits[(E, s)]:
                dis = set()
                for j in range(rect_width(E, s, mX, mY)):
                    u, w = rect_aligned_slots(E, s, j, mX, mY)
                    cu, cw = comps[u], comps[w]
                    if cu != cw:
                        dis.add((min(cu, cw), max(cu, cw)))
                if len(dis) == 1:
                    a, b = next(iter(dis))
                    if focus_v in (a, b):
                        other = b if a == focus_v else a
                        if other in nbs:
                            ename = ("XX", "XY", "YX", "YY")[E]
                            trig.setdefault(other, []).append(f"{ename}({s})")
        nb_str = ", ".join(f"{u}(d={mds[u]} via {'/'.join(trig.get(u, []))})" for u in nbs)
        parts.append(f"v*={focus_v}(d*={dv}) nbrs[{len(nbs)}]=[{nb_str}]")
    return " | ".join(parts)


# -------------------- Probe R1: G2_4core --------------------
def run_r1(task):
    mX, mY, timeout_s = task
    t0 = time.monotonic()
    base = encode_rect_g2_base(mX, mY, min_size=5)
    add_min_deg_guard(base, base["inS"], k=4, tag="k4")
    slv = Cadical195(bootstrap_with=base["cnf"].clauses)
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
        active = set(adj.keys())
        ch = True
        while ch:
            ch = False
            for v in list(active):
                if sum(1 for u in adj[v] if u in active) < 4:
                    active.remove(v)
                    ch = True
        assert active, "SAT model failed 4-core verifier!"
        info = f"4-core size={len(active)} X={qx} Y={qy}"
    slv.delete()
    return ("R1", mX, mY, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


# -------------------- Probe R2: M2_strong (own distance) --------------------
def run_r2(task):
    mX, mY, timeout_s = task
    t0 = time.monotonic()
    base = encode_rect_g2_base(mX, mY, min_size=5)
    cnf, vp, inS, N = base["cnf"], base["vpool"], base["inS"], base["N"]
    D_max, ge_dist = add_rect_comp_dist_vars(base)

    pickV = [vp.id(("pickV", r)) for r in range(N)]
    cnf.append(pickV)
    for r in range(N):
        cnf.append([-pickV[r], inS(r)])
        for r2 in range(r + 1, N):
            cnf.append([-pickV[r], -pickV[r2]])

    for d in range(1, D_max + 1):
        for r1 in range(N):
            for r2 in range(N):
                if r1 != r2:
                    cnf.append([-pickV[r1], -inS(r2), -ge_dist[r2][d], ge_dist[r1][d]])

    add_min_deg_guard(base, lambda r: pickV[r], k=4, tag="m2r")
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
        real, _, _, adj, mds, _, _ = analyze_rect_matrix_pure_python(mX, mY, M_bits)
        assert real
        nbs = [u for u in adj[vstar] if mds[u] <= mds[vstar]]
        assert len(nbs) >= 4, "SAT model failed M2_own verifier!"
        info = format_rect_witness(mX, mY, M_bits, focus_v=vstar)
    slv.delete()
    return ("R2", mX, mY, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


# -------------------- Probe R3: Per-entry conservation laws --------------------
def add_rect_per_entry_g2_to_vstar(base: dict, pickV: list[int]):
    cnf, vp = base["cnf"], base["vpool"]
    b_var, rep, same, inS = base["b_var"], base["rep"], base["same"], base["inS"]
    mX, mY, N = base["mX"], base["mY"], base["N"]

    # Match square-case convention for all4_distinct, and test YX(with s=0) vs s>=1 honestly:
    # Actually s=0 gives identical edge in both XY and YX, so include s=0 in both E=1 and E=2
    # (note all4_distinct forces distinct targets u_1 != u_2 so s=0 cannot serve both!).
    shifts_by_E = {
        0: [(0, s) for s in range(1, mX)],
        1: [(1, s) for s in range(0, mX)],
        2: [(2, s) for s in range(0, mY)],
        3: [(3, s) for s in range(1, mY)],
    }

    mV = {}
    for p in range(N):
        mv = vp.id(("mV", p))
        mV[p] = mv
        ts = []
        for r in range(p + 1):
            t = vp.id(("mVt", p, r))
            cnf.append([-t, rep(p, r)])
            cnf.append([-t, pickV[r]])
            cnf.append([-rep(p, r), -pickV[r], t])
            ts.append(t)
        for t in ts:
            cnf.append([-t, mv])
        cnf.append([-mv] + ts)

    nbrE = {(E, r): vp.id(("nbrE", E, r)) for E in range(4) for r in range(N)}
    for E in range(4):
        sw_by_r = {r: [] for r in range(N)}
        for si, (ent, s) in enumerate(shifts_by_E[E]):
            w = rect_width(ent, s, mX, mY)
            seen_slots = sorted({x for j in range(w) for x in rect_aligned_slots(ent, s, j, mX, mY)})
            seen_pairs = sorted({tuple(sorted(rect_aligned_slots(ent, s, j, mX, mY))) for j in range(w)})
            b_ref = b_var(1, 0) if (ent == 2 and s == 0) else b_var(ent, s)
            for r in range(N):
                sw = vp.id(("sw", E, si, r))
                sw_by_r[r].append(sw)
                cnf.append([-sw, inS(r)])
                cnf.append([-sw, -pickV[r]])
                cnf.append([-sw, -b_ref])
                inEnd = {}
                for p in seen_slots:
                    ep = vp.id(("inE", E, si, r, p))
                    inEnd[p] = ep
                    if r <= p:
                        cnf.append([-ep, mV[p], rep(p, r)])
                    else:
                        cnf.append([-ep, mV[p]])
                for p_lo, p_hi in seen_pairs:
                    sm = same(p_lo, p_hi)
                    cnf.append([-sw, sm, inEnd[p_lo]])
                    cnf.append([-sw, sm, inEnd[p_hi]])
        for r in range(N):
            cnf.append([-nbrE[(E, r)]] + sw_by_r[r])
            cnf.append([-nbrE[(E, r)], inS(r)])
            cnf.append([-nbrE[(E, r)], -pickV[r]])
    return nbrE


def run_r3(task):
    mX, mY, query, timeout_s = task
    t0 = time.monotonic()
    base = encode_rect_g2_base(mX, mY, min_size=3)
    cnf, vp, inS, N = base["cnf"], base["vpool"], base["inS"], base["N"]
    D_max, ge_dist = add_rect_comp_dist_vars(base)

    pickV = [vp.id(("pickV", r)) for r in range(N)]
    cnf.append(pickV)
    for r in range(N):
        cnf.append([-pickV[r], inS(r)])
        for r2 in range(r + 1, N):
            cnf.append([-pickV[r], -pickV[r2]])

    for d in range(1, D_max + 1):
        for r1 in range(N):
            for r2 in range(N):
                if r1 != r2:
                    cnf.append([-pickV[r1], -inS(r2), -ge_dist[r2][d], ge_dist[r1][d]])

    nbrE = add_rect_per_entry_g2_to_vstar(base, pickV)

    def union_var(entries: tuple[int, ...], r: int) -> int:
        uv = vp.id(("uv", entries, r))
        for E in entries:
            cnf.append([-nbrE[(E, r)], uv])
        cnf.append([-uv] + [nbrE[(E, r)] for E in entries])
        return uv

    if query == "XX>=3":
        cnf.extend(CardEnc.atleast([nbrE[(0, r)] for r in range(N)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "YY>=3":
        cnf.extend(CardEnc.atleast([nbrE[(3, r)] for r in range(N)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "XY>=3":
        cnf.extend(CardEnc.atleast([nbrE[(1, r)] for r in range(N)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "YX>=3":
        cnf.extend(CardEnc.atleast([nbrE[(2, r)] for r in range(N)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "XX+YY>=3":
        cnf.extend(CardEnc.atleast([union_var((0, 3), r) for r in range(N)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "XY+YX>=3":
        cnf.extend(CardEnc.atleast([union_var((1, 2), r) for r in range(N)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "all4_distinct":
        slots = [[vp.id(("a4", E, r)) for r in range(N)] for E in range(4)]
        for E in range(4):
            cnf.append(slots[E])
            for r1 in range(N):
                cnf.append([-slots[E][r1], nbrE[(E, r1)]])
                for r2 in range(r1 + 1, N):
                    cnf.append([-slots[E][r1], -slots[E][r2]])
        for r in range(N):
            for E1 in range(4):
                for E2 in range(E1 + 1, 4):
                    cnf.append([-slots[E1][r], -slots[E2][r]])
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
        # Verify independently using pure Python!
        real, comps, _, _, mds, clauses, _ = analyze_rect_matrix_pure_python(mX, mY, M_bits)
        assert real
        dv = mds[vstar]
        byE = {E: set() for E in range(4)}
        for E, s in rect_all_shifts(mX, mY, include_yx0=True):
            if not M_bits[(E, s)]:
                dis = set()
                for j in range(rect_width(E, s, mX, mY)):
                    u, w = rect_aligned_slots(E, s, j, mX, mY)
                    cu, cw = comps[u], comps[w]
                    if cu != cw:
                        dis.add((min(cu, cw), max(cu, cw)))
                if len(dis) == 1:
                    a, b = next(iter(dis))
                    if vstar in (a, b):
                        other = b if a == vstar else a
                        if mds[other] <= dv:
                            byE[E].add(other)
        if query == "XX>=3":
            assert len(byE[0]) >= 3
        elif query == "YY>=3":
            assert len(byE[3]) >= 3
        elif query == "XY>=3":
            assert len(byE[1]) >= 3
        elif query == "YX>=3":
            assert len(byE[2]) >= 3
        elif query == "XX+YY>=3":
            assert len(byE[0] | byE[3]) >= 3
        elif query == "XY+YX>=3":
            assert len(byE[1] | byE[2]) >= 3
        elif query == "all4_distinct":
            found = False
            for u0 in byE[0]:
                for u1 in byE[1]:
                    if u1 == u0: continue
                    for u2 in byE[2]:
                        if u2 in (u0, u1): continue
                        for u3 in byE[3]:
                            if u3 not in (u0, u1, u2):
                                found = True; break
            assert found, "all4_distinct failed pure-Python verifier!"
        info = format_rect_witness(mX, mY, M_bits, focus_v=vstar)
    slv.delete()
    return (query, mX, mY, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


# -------------------- Probe R4: U_any and M2_simplicial --------------------
def run_r4_uany(task):
    mX, mY, timeout_s = task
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

    def col(u: int, c: int) -> int:
        return vp.id(("col", u, c))

    for u in range(N):
        cnf.append([col(u, c) for c in range(4)])
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                cnf.append([-col(u, c1), -col(u, c2)])
    for u in range(N):
        for v in range(u + 1, N):
            for c in range(4):
                cnf.append([-same(u, v), -col(u, c), col(v, c)])
                cnf.append([-same(u, v), col(u, c), -col(v, c)])
    cnf.append([col(0, 0)])

    sInP = [vp.id(("sP", u)) for u in range(N)]
    sIsV = [vp.id(("sV", u)) for u in range(N)]
    for u in range(N):
        for r in range(u + 1):
            cnf.append([-rep(u, r), -inP[r], sInP[u]])
            cnf.append([-rep(u, r), inP[r], -sInP[u]])
            cnf.append([-rep(u, r), -pickV[r], sIsV[u]])
            cnf.append([-rep(u, r), pickV[r], -sIsV[u]])

    shifts = rect_all_shifts(mX, mY, include_yx0=False)
    for ti, (E, s) in enumerate(shifts):
        pairs = [rect_aligned_slots(E, s, j, mX, mY) for j in range(rect_width(E, s, mX, mY))]
        slots_t = sorted({x for p in pairs for x in p})
        suppP = vp.id(("suppP", ti))
        cnf.append([-sInP[u] for u in slots_t] + [suppP])
        for u in slots_t:
            cnf.append([-suppP, sInP[u]])
        diff_lits = []
        for j, (u, v) in enumerate(pairs):
            df = vp.id(("dfP", ti, j))
            for c in range(4):
                cnf.append([-df, -col(u, c), -col(v, c)])
            diff_lits.append(df)
        cnf.append([b_var(E, s), -suppP] + diff_lits)

    sInPV = [vp.id(("sPV", u)) for u in range(N)]
    for u in range(N):
        cnf.append([-sInP[u], sInPV[u]])
        cnf.append([-sIsV[u], sInPV[u]])
        cnf.append([-sInPV[u], sInP[u], sIsV[u]])

    for cv in range(4):
        blk_shifts = []
        for ti, (E, s) in enumerate(shifts):
            pairs = [rect_aligned_slots(E, s, j, mX, mY) for j in range(rect_width(E, s, mX, mY))]
            slots_t = sorted({x for p in pairs for x in p})
            bs = vp.id(("blk", cv, ti))
            blk_shifts.append(bs)
            cnf.append([-bs, -b_var(E, s)])
            for u in slots_t:
                cnf.append([-bs, sInPV[u]])
            for u, v in pairs:
                cnf.append([-bs, -sIsV[u], -sInP[v], col(v, cv)])
                cnf.append([-bs, -sInP[u], -sIsV[v], col(u, cv)])
                for c in range(4):
                    cnf.append([-bs, -sInP[u], -sInP[v], -col(u, c), col(v, c)])
        cnf.append(blk_shifts)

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
        P = set(r for r in range(N) if inP[r] in mdl)
        pcols = {r: [c for c in range(4) if col(r, c) in mdl][0] for r in P}
        real, comps, _, _, mds, _, (qx, qy) = analyze_rect_matrix_pure_python(mX, mY, M_bits)
        assert real
        dv = mds[vstar]
        for r in set(comps):
            if r != vstar:
                if mds[r] < dv:
                    assert r in P
                if r in P:
                    assert mds[r] <= dv
        # Check P valid and all 4 colours blocked at vstar
        for E, s in shifts:
            if not M_bits[(E, s)]:
                pairs = [rect_aligned_slots(E, s, j, mX, mY) for j in range(rect_width(E, s, mX, mY))]
                if all(comps[u] in P and comps[v] in P for u, v in pairs):
                    assert any(pcols[comps[u]] != pcols[comps[v]] for u, v in pairs)
        for cv in range(4):
            ext = dict(pcols)
            ext[vstar] = cv
            ok = True
            for E, s in shifts:
                if not M_bits[(E, s)]:
                    pairs = [rect_aligned_slots(E, s, j, mX, mY) for j in range(rect_width(E, s, mX, mY))]
                    if all(comps[u] in ext and comps[v] in ext for u, v in pairs):
                        if all(ext[comps[u]] == ext[comps[v]] for u, v in pairs):
                            ok = False
                            break
            assert not ok, "U_any SAT failed verifier: colour extends!"
        info = f"X={qx} Y={qy} v*={vstar}(d*={dv}) P={sorted(P)} pcols={pcols}"
    slv.delete()
    return ("U_any", mX, mY, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


def run_r4_simplicial(task):
    mX, mY, timeout_s = task
    t0 = time.monotonic()
    base = encode_rect_g2_base(mX, mY, min_size=4)
    cnf, vp = base["cnf"], base["vpool"]
    b_var, rep, same, inS, edgeS = base["b_var"], base["rep"], base["same"], base["inS"], base["edgeS"]
    N = base["N"]
    D_max, ge_dist = add_rect_comp_dist_vars(base)
    add_min_deg_guard(base, inS, k=3, tag="c3")

    pickV = [vp.id(("vstar", r)) for r in range(N)]
    n1 = [vp.id(("n1", r)) for r in range(N)]
    n2 = [vp.id(("n2", r)) for r in range(N)]
    for role in (pickV, n1, n2):
        cnf.append(role)
        for r1 in range(N):
            cnf.append([-role[r1], inS(r1)])
            for r2 in range(r1 + 1, N):
                cnf.append([-role[r1], -role[r2]])
    for r in range(N):
        cnf.append([-pickV[r], -n1[r]])
        cnf.append([-pickV[r], -n2[r]])
        cnf.append([-n1[r], -n2[r]])
    for r1 in range(N):
        for r2 in range(r1 + 1):
            cnf.append([-n1[r1], -n2[r2]])
    for d in range(1, D_max + 1):
        for r1 in range(N):
            for r2 in range(N):
                if r1 != r2:
                    cnf.append([-pickV[r1], -inS(r2), -ge_dist[r2][d], ge_dist[r1][d]])
    for r in range(N):
        for rn in range(N):
            if r != rn:
                es = edgeS(min(r, rn), max(r, rn))
                cnf.append([-pickV[r], -n1[rn], es])
                cnf.append([-pickV[r], -n2[rn], es])

    def make_match(role, tag: str):
        cache = {}
        for p in range(N):
            mv = vp.id((tag, "m", p))
            cache[p] = mv
            terms = []
            for r in range(p + 1):
                tr = vp.id((tag, "mr", p, r))
                cnf.append([-tr, rep(p, r)])
                cnf.append([-tr, role[r]])
                cnf.append([-rep(p, r), -role[r], tr])
                terms.append(tr)
            for tr in terms:
                cnf.append([-tr, mv])
            cnf.append([-mv] + terms)
        return lambda p: cache[p]

    m_n1, m_n2 = make_match(n1, "mn1"), make_match(n2, "mn2")
    for ti, (E, s) in enumerate(rect_all_shifts(mX, mY, include_yx0=False)):
        seen_pairs = sorted({tuple(sorted(rect_aligned_slots(E, s, j, mX, mY))) for j in range(rect_width(E, s, mX, mY))})
        other_lits = []
        for p_lo, p_hi in seen_pairs:
            d1, d2 = vp.id(("ns_d1", ti, p_lo, p_hi)), vp.id(("ns_d2", ti, p_lo, p_hi))
            cnf.append([-d1, m_n1(p_lo)]); cnf.append([-d1, m_n2(p_hi)]); cnf.append([-m_n1(p_lo), -m_n2(p_hi), d1])
            cnf.append([-d2, m_n2(p_lo)]); cnf.append([-d2, m_n1(p_hi)]); cnf.append([-m_n2(p_lo), -m_n1(p_hi), d2])
            pn = vp.id(("ns_pn", ti, p_lo, p_hi))
            cnf.append([-d1, pn]); cnf.append([-d2, pn]); cnf.append([-pn, d1, d2])
            oth = vp.id(("ns_oth", ti, p_lo, p_hi))
            cnf.append([-oth, -same(p_lo, p_hi)]); cnf.append([-oth, -pn])
            other_lits.append(oth)
        cnf.append([b_var(E, s)] + other_lits)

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
        real, _, _, adj, mds, _, (qx, qy) = analyze_rect_matrix_pure_python(mX, mY, M_bits)
        assert real
        S = set(adj.keys())
        ch = True
        while ch:
            ch = False
            for v in list(S):
                if sum(1 for u in adj[v] if u in S) < 3:
                    S.remove(v); ch = True
        assert S
        best_d = max(mds[c] for c in S)
        found = None
        for c in sorted(S):
            if mds[c] == best_d:
                nbs = sorted(u for u in adj[c] if u in S)
                for i in range(len(nbs)):
                    for j in range(i + 1, len(nbs)):
                        if nbs[j] not in adj[nbs[i]]:
                            found = f"|S|={len(S)} v*={c}(d*={best_d}) missing=({nbs[i]},{nbs[j]})"
                            break
        assert found, "Simplicial SAT failed verifier!"
        info = f"{found} | X={qx} Y={qy}"
    slv.delete()
    return ("M2_simplicial", mX, mY, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


def self_test() -> None:
    print("=== Self-tests ===", flush=True)
    # 1. Square m=4 with b(1,0)=0: K4 is SAT (abcb/bcbd), 4-core and M2_strong are UNSAT
    _, mX, mY, st1, dt1, info1 = run_r1((4, 4, 15.0))
    assert st1 == "UNSAT", f"Expected UNSAT for 4x4 4-core, got {st1}"
    base = encode_rect_g2_base(4, 4, min_size=4)
    add_min_deg_guard(base, base["inS"], k=3, tag="k3")
    base["cnf"].append([-base["b_var"](1, 0)])
    slv = Cadical195(bootstrap_with=base["cnf"].clauses)
    assert slv.solve() is True
    M_bits = extract_mbits(base, set(slv.get_model()))
    real, _, _, adj, _, _, (qx, qy) = analyze_rect_matrix_pure_python(4, 4, M_bits)
    assert real and len(adj) == 4
    slv.delete()
    print(f"  4x4 b(1,0)=0 3-core: SAT (X={qx}, Y={qy}); 4-core: UNSAT ({dt1:.2f}s)")

    # 2. Prefix pair X=abca, Y=abc (4,3) accepted by pure-Python analyzer with b(1,0)=1
    M_pref = {}
    X, Y = "abca", "abc"
    for E, A, B in [(0, X, X), (1, X, Y), (2, Y, X), (3, Y, Y)]:
        for s in range(len(A)):
            w = min(len(A) - s, len(B))
            M_pref[(E, s)] = all(A[s + j] == B[j] for j in range(w))
    real, comps, _, adj, _, _, (qx, qy) = analyze_rect_matrix_pure_python(4, 3, M_pref)
    assert real and M_pref[(1, 0)] and M_pref[(2, 0)]
    print(f"  4x3 prefix X=abca, Y=abc accepted: b(1,0)=1, classes={len(adj)}, quot=({qx},{qy})")


def main() -> None:
    self_test()

    r1_shapes = [
        (5, 3), (5, 4),
        (6, 3), (6, 4), (6, 5),
        (7, 3), (7, 4), (7, 5), (7, 6),
        (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7),
        (9, 4), (9, 5), (9, 6),
    ]
    r2_shapes = r1_shapes + [(8, 1), (9, 2), (9, 3), (10, 3), (10, 4), (10, 5)]
    r3_shapes = [(5, 3), (5, 4), (6, 4), (6, 5), (7, 4), (7, 5), (7, 6), (8, 4), (8, 5), (8, 6), (9, 5)]
    r3_queries = ["XX>=3", "YY>=3", "XY>=3", "YX>=3", "XX+YY>=3", "XY+YX>=3", "all4_distinct"]
    r4_shapes = [(4, 3), (5, 3), (5, 4), (6, 3), (6, 4), (6, 5), (7, 4), (7, 5), (7, 6), (8, 4), (8, 5), (8, 6)]

    print("\n=== Probes R1 (G2_4core) & R2 (M2_strong under own distance) ===", flush=True)
    r1_res, r2_res = {}, {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(run_r1, (mX, mY, 30.0)) for mX, mY in r1_shapes] + [
            ex.submit(run_r2, (mX, mY, 30.0)) for mX, mY in r2_shapes
        ]
        for fut in as_completed(futs):
            kind, mX, mY, st, dt, info = fut.result()
            if kind == "R1":
                r1_res[(mX, mY)] = (st, dt, info)
            else:
                r2_res[(mX, mY)] = (st, dt, info)

    for mX, mY in r2_shapes:
        s1 = f"{r1_res[(mX, mY)][0]} ({r1_res[(mX, mY)][1]:.2f}s)" if (mX, mY) in r1_res else "-"
        s2 = f"{r2_res[(mX, mY)][0]} ({r2_res[(mX, mY)][1]:.2f}s)"
        print(f"  ({mX:2d},{mY:2d}) | R1 4-core: {s1:17s} | R2 M2_own: {s2}")
        if (mX, mY) in r1_res and r1_res[(mX, mY)][0] == "SAT":
            print(f"    [R1 SAT] {r1_res[(mX, mY)][2]}")
        if r2_res[(mX, mY)][0] == "SAT":
            print(f"    [R2 SAT] {r2_res[(mX, mY)][2]}")

    print("\n=== Probe R3: Rectangular per-entry conservation laws (own distance) ===", flush=True)
    r3_res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(run_r3, (mX, mY, q, 30.0)) for mX, mY in r3_shapes for q in r3_queries]
        for fut in as_completed(futs):
            q, mX, mY, st, dt, info = fut.result()
            r3_res[(mX, mY, q)] = (st, dt, info)

    hdr = " (mX,mY) | " + " | ".join(f"{q:^14s}" for q in r3_queries)
    print(hdr)
    print("-" * len(hdr))
    for mX, mY in r3_shapes:
        cells = [f"{r3_res[(mX, mY, q)][0]:7s} {r3_res[(mX, mY, q)][1]:5.2f}s" for q in r3_queries]
        print(f" ({mX:2d},{mY:2d}) | " + " | ".join(cells))
        for q in r3_queries:
            st, _, info = r3_res[(mX, mY, q)]
            if st == "SAT":
                print(f"    [R3 SAT ({mX},{mY}) {q}] {info}")

    print("\n=== Probe R4: Rectangular U_any (4-col extension) & M2_simplicial ===", flush=True)
    r4_u, r4_s = {}, {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(run_r4_uany, (mX, mY, 30.0)) for mX, mY in r4_shapes] + [
            ex.submit(run_r4_simplicial, (mX, mY, 30.0)) for mX, mY in r4_shapes
        ]
        for fut in as_completed(futs):
            kind, mX, mY, st, dt, info = fut.result()
            if kind == "U_any":
                r4_u[(mX, mY)] = (st, dt, info)
            else:
                r4_s[(mX, mY)] = (st, dt, info)

    for mX, mY in r4_shapes:
        su, du, iu = r4_u[(mX, mY)]
        ss, ds, is_ = r4_s[(mX, mY)]
        print(f"  ({mX:2d},{mY:2d}) | U_any: {su:7s} ({du:5.2f}s) | M2_simplicial: {ss:7s} ({ds:5.2f}s)")
        if iu:
            print(f"    [U_any SAT] {iu}")
        if is_:
            print(f"    [Simp  SAT] {is_}")


if __name__ == "__main__":
    main()
