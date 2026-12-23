#!/usr/bin/env python3
"""
Phase 2, Step 2: Per-entry conservation-law and minimal UNSAT-core microscope
for 2-word `M2_strong` (`m = 5..10`).

Tests which per-entry neighbour configurations at a `minDist`-maximal vertex `v*`
are realizable (`SAT`) vs impossible (`UNSAT`), and extracts minimal UNSAT
resolution cores (using `Glucose42` `get_core()`) for fixed shift templates.
"""

from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose42

from stage0a_g2_sat import aligned_pos, analyze_matrix_pure_python, encode_g2_base
from stage0_peeling_sat import add_comp_dist_vars


def add_per_entry_g2_to_vstar(base: dict, pickV: list[int]):
    r"""
    Define entry-specific neighbour variables `nbrE[E][r]` <-> `inS(r) /\ r != v* /\
    some 0-shift in entry E witnesses G2Edge(v*, r)`.
    Returns `nbrE` indexed by `(E, r)`.
    """
    cnf = base["cnf"]
    vpool = base["vpool"]
    b_var = base["b_var"]
    rep = base["rep"]
    same = base["same"]
    inS = base["inS"]
    N = base["N"]
    m = base["m"]

    shifts_by_E = {
        0: [(0, s) for s in range(1, m)],
        1: [(1, s) for s in range(0, m)],
        2: [(2, s) for s in range(1, m)],
        3: [(3, s) for s in range(1, m)],
    }

    # matchV(p) <-> comp(p) == v*
    mV = {}
    for p in range(N):
        mv = vpool.id(("mV", p))
        mV[p] = mv
        ts = []
        for r in range(p + 1):
            t = vpool.id(("mVt", p, r))
            cnf.append([-t, rep(p, r)])
            cnf.append([-t, pickV[r]])
            cnf.append([-rep(p, r), -pickV[r], t])
            ts.append(t)
        for t in ts:
            cnf.append([-t, mv])
        cnf.append([-mv] + ts)

    nbrE = {(E, r): vpool.id(("nbrE", E, r)) for E in range(4) for r in range(N)}
    for E in range(4):
        shs = shifts_by_E[E]
        # sw(E, s, r): shift (E, s) witnesses G2Edge between v* and r
        sw_by_r = {r: [] for r in range(N)}
        for si, (ent, s) in enumerate(shs):
            seen_pos = sorted({x for j in range(m - s) for x in aligned_pos(ent, s, j, m)})
            seen_pairs = sorted({tuple(sorted(aligned_pos(ent, s, j, m))) for j in range(m - s)})
            for r in range(N):
                sw = vpool.id(("sw", E, si, r))
                sw_by_r[r].append(sw)
                cnf.append([-sw, inS(r)])
                cnf.append([-sw, -pickV[r]])
                if not (ent == 1 and s == 0):
                    cnf.append([-sw, -b_var(ent, s)])

                # Position p in `{v*, r}` iff matchV(p) \/ (r <= p /\ rep[p, r])
                # Note `inEnd[p]` per (E, si, r):
                inEnd = {}
                for p in seen_pos:
                    ep = vpool.id(("inE", E, si, r, p))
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


def encode_conservation_query(m: int, query: str):
    base = encode_g2_base(m, min_size=3, symbreak=False)
    cnf = base["cnf"]
    vpool = base["vpool"]
    inS = base["inS"]
    N = base["N"]
    D_max, ge_dist = add_comp_dist_vars(base)

    pickV = [vpool.id(("pickV", r)) for r in range(N)]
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

    nbrE = add_per_entry_g2_to_vstar(base, pickV)

    def union_var(entries: tuple[int, ...], r: int) -> int:
        uv = vpool.id(("uv", entries, r))
        for E in entries:
            cnf.append([-nbrE[(E, r)], uv])
        cnf.append([-uv] + [nbrE[(E, r)] for E in entries])
        return uv

    if query == "XX>=2":
        cnf.extend(CardEnc.atleast([nbrE[(0, r)] for r in range(N)], bound=2, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XX>=3":
        cnf.extend(CardEnc.atleast([nbrE[(0, r)] for r in range(N)], bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XY>=2":
        cnf.extend(CardEnc.atleast([nbrE[(1, r)] for r in range(N)], bound=2, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XY>=3":
        cnf.extend(CardEnc.atleast([nbrE[(1, r)] for r in range(N)], bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XX+YY>=3":
        lits = [union_var((0, 3), r) for r in range(N)]
        cnf.extend(CardEnc.atleast(lits, bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XY+YX>=3":
        lits = [union_var((1, 2), r) for r in range(N)]
        cnf.extend(CardEnc.atleast(lits, bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XX+XY>=3":
        lits = [union_var((0, 1), r) for r in range(N)]
        cnf.extend(CardEnc.atleast(lits, bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "all4_distinct":
        # 4 distinct vertices u_0, u_1, u_2, u_3 in S \ {v*} with nbrE[E, u_E]
        picks = [[vpool.id(("a4", E, r)) for r in range(N)] for E in range(4)]
        for E in range(4):
            cnf.append(picks[E])
            for r1 in range(N):
                cnf.append([-picks[E][r1], nbrE[(E, r1)]])
                for r2 in range(r1 + 1, N):
                    cnf.append([-picks[E][r1], -picks[E][r2]])
        for r in range(N):
            for E1 in range(4):
                for E2 in range(E1 + 1, 4):
                    cnf.append([-picks[E1][r], -picks[E2][r]])
    else:
        raise ValueError(query)

    return base


def verify_conservation_model(m: int, query: str, M_bits: dict[tuple[int, int], bool]):
    real, comps, members, adj = analyze_matrix_pure_python(m, M_bits)
    if not real:
        return False, "not realizable"

    def md(c: int) -> int:
        return min(min(u % m, m - 1 - (u % m)) for u in members[c])

    # Per-entry witnesses on G2 edges
    names = ["XX", "XY", "YX", "YY"]
    by_pair_E: dict[tuple[int, int], set[int]] = {}
    for E in range(4):
        for s in range(m):
            if not M_bits[(E, s)]:
                dis = {tuple(sorted((comps[u], comps[v]))) for j in range(m - s) for u, v in [aligned_pos(E, s, j, m)] if comps[u] != comps[v]}
                if len(dis) == 1:
                    e = next(iter(dis))
                    by_pair_E.setdefault(e, set()).add(E)

    for v in sorted(members):
        dv = md(v)
        # nbrs u with md(u) <= dv grouped by entry
        e_nbrs = {E: set() for E in range(4)}
        for u in adj[v]:
            if md(u) <= dv:
                pair = (min(u, v), max(u, v))
                for E in by_pair_E.get(pair, set()):
                    e_nbrs[E].add(u)
        counts = tuple(len(e_nbrs[E]) for E in range(4))
        ok = False
        if query == "XX>=2":
            ok = counts[0] >= 2
        elif query == "XX>=3":
            ok = counts[0] >= 3
        elif query == "XY>=2":
            ok = counts[1] >= 2
        elif query == "XY>=3":
            ok = counts[1] >= 3
        elif query == "XX+YY>=3":
            ok = len(e_nbrs[0] | e_nbrs[3]) >= 3
        elif query == "XY+YX>=3":
            ok = len(e_nbrs[1] | e_nbrs[2]) >= 3
        elif query == "XX+XY>=3":
            ok = len(e_nbrs[0] | e_nbrs[1]) >= 3
        elif query == "all4_distinct":
            from itertools import product
            for tup in product(e_nbrs[0], e_nbrs[1], e_nbrs[2], e_nbrs[3]):
                if len(set(tup)) == 4:
                    ok = True
                    break
        if ok:
            mat = " ".join(f"{names[E]}={''.join('1' if M_bits[(E, s)] else '0' for s in range(m))}" for E in range(4))
            return True, f"v*={v}(d*={dv}) entry_cnts={counts} | {mat}"
    return False, "verified negative"


def run_one(task):
    m, query, timeout_s = task
    t0 = time.monotonic()
    base = encode_conservation_query(m, query)
    solver = Glucose42(bootstrap_with=base["cnf"].clauses)
    timer = threading.Timer(timeout_s, solver.interrupt)
    timer.start()
    res = solver.solve_limited(expect_interrupt=True)
    timer.cancel()
    dt = time.monotonic() - t0
    if res is True:
        model = set(solver.get_model())
        M_bits = {(E, s): (base["b_var"](E, s) in model) for E in range(4) for s in range(m)}
        ok, info = verify_conservation_model(m, query, M_bits)
        assert ok, f"Verifier failed for ({query}, m={m}): {info}"
        solver.delete()
        return m, query, "SAT", dt, info
    solver.delete()
    return m, query, ("UNSAT" if res is False else "TIMEOUT"), dt, ""


def extract_minimal_unsat_core_m5():
    """Extract a minimal subset of clauses/shift-assumptions showing why `all4_distinct` fails at m=5."""
    print("\n=== Minimal UNSAT-core microscope for `all4_distinct` at m=5 ===")
    m = 5
    base = encode_g2_base(m, min_size=5, symbreak=False)
    cnf = base["cnf"]
    vpool = base["vpool"]
    inS = base["inS"]
    N = base["N"]
    D_max, ge_dist = add_comp_dist_vars(base)

    # Pick v* maximizing minDist in S, with 4 distinct neighbours witnessed by shifts s_E
    pickV = [vpool.id(("cv", r)) for r in range(N)]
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

    nbrE = add_per_entry_g2_to_vstar(base, pickV)
    # Use assumption literals `act[E]` to gate each of the 4 entry requirements
    act = [vpool.id(("act_entry", E)) for E in range(4)]
    picks = [[vpool.id(("cu", E, r)) for r in range(N)] for E in range(4)]
    for E in range(4):
        cnf.append([-act[E]] + picks[E])
        for r1 in range(N):
            cnf.append([-picks[E][r1], nbrE[(E, r1)]])
            for r2 in range(r1 + 1, N):
                cnf.append([-picks[E][r1], -picks[E][r2]])
    for r in range(N):
        for E1 in range(4):
            for E2 in range(E1 + 1, 4):
                cnf.append([-picks[E1][r], -picks[E2][r]])

    # Also test minimal subset of 1-bit positions + 4 entry locks
    solver = Glucose42(bootstrap_with=cnf.clauses)
    assert not solver.solve(assumptions=act)
    core = solver.get_core()
    print(f"m=5 entry assumption core (size {len(core)}/4): entries={[E for E in range(4) if act[E] in core]}")

    # Even sharper: gate EACH 0-shift `b_var(E, s)` constraint's edge-contribution? Already checked `all4_distinct` is UNSAT;
    # check all 3-subsets of entries!
    from itertools import combinations
    for sub in combinations(range(4), 3):
        st = solver.solve(assumptions=[act[E] for E in sub])
        names = ["XX", "XY", "YX", "YY"]
        print(f"  3-entry subset {[names[e] for e in sub]}: {'SAT' if st else 'UNSAT'}")
    solver.delete()


def main() -> None:
    queries = ["XX>=2", "XX>=3", "XY>=2", "XY>=3", "XX+YY>=3", "XY+YX>=3", "XX+XY>=3", "all4_distinct"]
    tasks = [(m, q, 25.0) for m in range(5, 10) for q in queries]
    print(f"Running {len(tasks)} per-entry conservation SAT queries (m=5..9, 6 workers)", flush=True)

    res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_one, t) for t in tasks]):
            m, q, st, dt, info = fut.result()
            res[(m, q)] = (st, dt, info)

    header = "  m | " + " | ".join(f"{q:^12s}" for q in queries)
    print(header)
    print("-" * len(header))
    for m in range(5, 10):
        cells = []
        for q in queries:
            st, dt, _ = res[(m, q)]
            cells.append(f"{st:5s} {dt:5.2f}s")
        print(f"{m:3d} | " + " | ".join(cells))

    print("\nFirst SAT witnesses:")
    for q in queries:
        for m in range(5, 10):
            st, dt, info = res[(m, q)]
            if st == "SAT":
                print(f"  {q:13s} first SAT at m={m} ({dt:.2f}s): {info}")
                break

    extract_minimal_unsat_core_m5()


if __name__ == "__main__":
    main()
