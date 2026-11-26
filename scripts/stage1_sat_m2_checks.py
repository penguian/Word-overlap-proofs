#!/usr/bin/env python3
"""
Phase 1, Test 3: Exact SAT checks for:
  1. `M2_simplicial` (m = 6..11): can a minDist-maximal vertex v* in a 3-core S
     ever have two non-adjacent neighbours n1, n2 in G_2(M)?
  2. Fast subset-free `M2_strong` (`deg_{<= minDist(v*)}(v*) >= 4`) verified at
     m = 6..10 and extended via 6-worker cube-and-conquer to m = 14 and m = 15.
"""

from concurrent.futures import ProcessPoolExecutor, as_completed
import multiprocessing as mp
import threading
import time
from pysat.solvers import Cadical195, Glucose42

from stage0a_g2_sat import (
    add_min_deg_guard,
    aligned_slots,
    analyze_matrix_pure_python,
    encode_g2_base,
)
from stage0_peeling_sat import add_comp_dist_vars


def encode_m2_strong_fast(m: int):
    """Exact subset-free encoding: exists v* with >= 4 G_2-neighbours u having minDist(u) <= minDist(v*)."""
    base = encode_g2_base(m, min_size=5, symbreak=True)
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

    # For all r in S, minDist(r) <= minDist(v*)
    for d in range(1, D_max + 1):
        for r1 in range(N):
            for r2 in range(N):
                if r1 != r2:
                    cnf.append([-pickV[r1], -inS(r2), -ge_dist[r2][d], ge_dist[r1][d]])

    add_min_deg_guard(base, lambda r: pickV[r], k=4, tag="m2f")
    return base


def encode_m2_simplicial(m: int):
    """
    Encode: exists realizable M, a 3-core S, a minDist-maximal vertex v* in S,
    and two distinct neighbours n1 < n2 of v* in S such that ¬G2Edge(M, n1, n2).
    """
    base = encode_g2_base(m, min_size=4, symbreak=True)
    cnf = base["cnf"]
    vpool = base["vpool"]
    b_var = base["b_var"]
    rep = base["rep"]
    same = base["same"]
    inS = base["inS"]
    edgeS = base["edgeS"]
    N = base["N"]
    D_max, ge_dist = add_comp_dist_vars(base)

    add_min_deg_guard(base, inS, k=3, tag="c3")

    pickV = [vpool.id(("vstar", r)) for r in range(N)]
    n1 = [vpool.id(("n1", r)) for r in range(N)]
    n2 = [vpool.id(("n2", r)) for r in range(N)]

    for role in (pickV, n1, n2):
        cnf.append(role)
        for r1 in range(N):
            cnf.append([-role[r1], inS(r1)])
            for r2 in range(r1 + 1, N):
                cnf.append([-role[r1], -role[r2]])

    # Distinct roles and n1 < n2
    for r in range(N):
        cnf.append([-pickV[r], -n1[r]])
        cnf.append([-pickV[r], -n2[r]])
        cnf.append([-n1[r], -n2[r]])
    for r1 in range(N):
        for r2 in range(r1 + 1):
            cnf.append([-n1[r1], -n2[r2]])

    # v* maximizes minDist over S
    for d in range(1, D_max + 1):
        for r1 in range(N):
            for r2 in range(N):
                if r1 != r2:
                    cnf.append([-pickV[r1], -inS(r2), -ge_dist[r2][d], ge_dist[r1][d]])

    # v* is adjacent to both n1 and n2 in G_2[S]
    for r in range(N):
        for rn in range(N):
            if r != rn:
                es = edgeS(min(r, rn), max(r, rn))
                cnf.append([-pickV[r], -n1[rn], es])
                cnf.append([-pickV[r], -n2[rn], es])

    # ¬G2Edge(M, n1, n2): every 0-shift (E, s) has a disagreeing pair outside {n1, n2}
    def make_match(role, tag: str):
        cache = {}
        for p in range(N):
            mv = vpool.id((tag, "m", p))
            cache[p] = mv
            terms = []
            for r in range(p + 1):
                tr = vpool.id((tag, "mr", p, r))
                cnf.append([-tr, rep(p, r)])
                cnf.append([-tr, role[r]])
                cnf.append([-rep(p, r), -role[r], tr])
                terms.append(tr)
            for tr in terms:
                cnf.append([-tr, mv])
            cnf.append([-mv] + terms)
        return lambda p: cache[p]

    m_n1 = make_match(n1, "mn1")
    m_n2 = make_match(n2, "mn2")

    shifts = [(1, 0)] + [(E, s) for E in range(4) for s in range(1, m)]
    for ti, (E, s) in enumerate(shifts):
        seen_pairs = sorted({tuple(sorted(aligned_slots(E, s, j, m))) for j in range(m - s)})
        other_lits = []
        for p_lo, p_hi in seen_pairs:
            # pairIsN1N2 <-> (m_n1(p_lo) /\ m_n2(p_hi)) \/ (m_n2(p_lo) /\ m_n1(p_hi))
            d1 = vpool.id(("ns_d1", ti, p_lo, p_hi))
            d2 = vpool.id(("ns_d2", ti, p_lo, p_hi))
            cnf.append([-d1, m_n1(p_lo)])
            cnf.append([-d1, m_n2(p_hi)])
            cnf.append([-m_n1(p_lo), -m_n2(p_hi), d1])
            cnf.append([-d2, m_n2(p_lo)])
            cnf.append([-d2, m_n1(p_hi)])
            cnf.append([-m_n2(p_lo), -m_n1(p_hi), d2])
            pn = vpool.id(("ns_pn", ti, p_lo, p_hi))
            cnf.append([-d1, pn])
            cnf.append([-d2, pn])
            cnf.append([-pn, d1, d2])

            oth = vpool.id(("ns_oth", ti, p_lo, p_hi))
            cnf.append([-oth, -same(p_lo, p_hi)])
            cnf.append([-oth, -pn])
            other_lits.append(oth)

        if E == 1 and s == 0:
            cnf.append(other_lits)
        else:
            cnf.append([b_var(E, s)] + other_lits)

    return base


def verify_simplicial_cex(m: int, M_bits: dict[tuple[int, int], bool]) -> tuple[bool, str]:
    real, _, members, adj = analyze_matrix_pure_python(m, M_bits)
    if not real:
        return False, "not realizable"
    S = set(adj.keys())
    changed = True
    while changed:
        changed = False
        for v in list(S):
            if sum(1 for u in adj[v] if u in S) < 3:
                S.remove(v)
                changed = True
    if not S:
        return False, "empty 3-core"

    def md(c: int) -> int:
        return min(min(u % m, m - 1 - (u % m)) for u in members[c])

    best_d = max(md(c) for c in S)
    for c in sorted(S):
        if md(c) == best_d:
            nbrs = sorted(u for u in adj[c] if u in S)
            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    if nbrs[j] not in adj[nbrs[i]]:
                        return True, f"|S|={len(S)} v*={c}(d*={best_d},deg={len(nbrs)}) missing_edge=({nbrs[i]},{nbrs[j]})"
    return False, "all minDist-maximal vertices in S are simplicial"


def verify_m2_strong_cex(m: int, M_bits: dict[tuple[int, int], bool]) -> tuple[bool, str]:
    real, _, members, adj = analyze_matrix_pure_python(m, M_bits)
    if not real:
        return False, "not realizable"

    def md(c: int) -> int:
        return min(min(u % m, m - 1 - (u % m)) for u in members[c])

    for v in sorted(adj.keys()):
        dv = md(v)
        nbrs = [u for u in adj[v] if md(u) <= dv]
        if len(nbrs) >= 4:
            return True, f"v*={v}(d*={dv}) has {len(nbrs)} nbrs {sorted(nbrs)} with md<=d*"
    return False, "no M2_strong violation"


def run_simplicial_one(task):
    m, timeout_s = task
    t0 = time.monotonic()
    base = encode_m2_simplicial(m)
    solver = Glucose42(bootstrap_with=base["cnf"].clauses)
    timer = threading.Timer(timeout_s, solver.interrupt)
    timer.start()
    res = solver.solve_limited(expect_interrupt=True)
    timer.cancel()
    dt = time.monotonic() - t0
    if res is True:
        model = set(solver.get_model())
        M_bits = {(E, s): (base["b_var"](E, s) in model) for E in range(4) for s in range(m)}
        ok, info = verify_simplicial_cex(m, M_bits)
        assert ok, f"Simplicial SAT verifier failed at m={m}: {info}"
        mat_str = " ".join(
            f"{name}={''.join('1' if M_bits[(idx, s)] else '0' for s in range(m))}"
            for idx, name in enumerate(["XX", "XY", "YX", "YY"])
        )
        solver.delete()
        return m, "SAT", dt, f"{info} | {mat_str}"
    solver.delete()
    return m, ("UNSAT" if res is False else "TIMEOUT"), dt, ""


_W_CLAUSES = None


def _init_w(clauses):
    global _W_CLAUSES
    _W_CLAUSES = clauses


def _solve_cube(assumps):
    solver = Cadical195(bootstrap_with=_W_CLAUSES)
    res = solver.solve(assumptions=assumps)
    if res:
        model = set(solver.get_model())
        solver.delete()
        return "SAT", model
    solver.delete()
    return "UNSAT", None


def solve_m2_strong_fast(m: int, jobs: int = 1, cube_bits: int = 5):
    t0 = time.monotonic()
    base = encode_m2_strong_fast(m)
    cnf = base["cnf"]
    if jobs <= 1:
        solver = Cadical195(bootstrap_with=cnf.clauses)
        res = solver.solve()
        dt = time.monotonic() - t0
        if res:
            model = set(solver.get_model())
            M_bits = {(E, s): (base["b_var"](E, s) in model) for E in range(4) for s in range(m)}
            ok, info = verify_m2_strong_cex(m, M_bits)
            assert ok
            solver.delete()
            return "SAT", dt, info
        solver.delete()
        return "UNSAT", dt, ""

    cand_bits = [(E, s) for s in range(1, m) for E in (1, 0, 2, 3)]
    split_vars = [base["b_var"](E, s) for E, s in cand_bits[:cube_bits]]
    cubes = [[v if ((mask >> i) & 1) else -v for i, v in enumerate(split_vars)] for mask in range(1 << len(split_vars))]
    ctx = mp.get_context("fork")
    sat_model = None
    with ctx.Pool(processes=jobs, initializer=_init_w, initargs=(cnf.clauses,)) as pool:
        for st, model in pool.imap_unordered(_solve_cube, cubes):
            if st == "SAT":
                sat_model = model
                pool.terminate()
                break
    dt = time.monotonic() - t0
    if sat_model is not None:
        M_bits = {(E, s): (base["b_var"](E, s) in sat_model) for E in range(4) for s in range(m)}
        ok, info = verify_m2_strong_cex(m, M_bits)
        assert ok
        mat_str = " ".join(
            f"{name}={''.join('1' if M_bits[(idx, s)] else '0' for s in range(m))}"
            for idx, name in enumerate(["XX", "XY", "YX", "YY"])
        )
        return "SAT", dt, f"{info} | {mat_str}"
    return "UNSAT", dt, ""


def main() -> None:
    print("=== Stage 1 Test 3A: M2_simplicial SAT check (m = 6..11, 6 workers) ===", flush=True)
    sim_res = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(run_simplicial_one, (m, 45.0)) for m in range(6, 12)]
        for fut in as_completed(futs):
            m, st, dt, info = fut.result()
            sim_res[m] = (st, dt, info)
    for m in range(6, 12):
        st, dt, info = sim_res[m]
        print(f"m={m:2d}: {st:<7s} ({dt:5.2f}s) {info}", flush=True)

    print("\n=== Stage 1 Test 3B: Fast subset-free M2_strong (sanity m=6..10, parallel C&C m=14..15) ===", flush=True)
    for m in range(6, 11):
        st, dt, info = solve_m2_strong_fast(m, jobs=1)
        print(f"m={m:2d} (sanity): {st:<7s} ({dt:5.2f}s) {info}", flush=True)
        assert st == "UNSAT"
    for m in (14, 15):
        st, dt, info = solve_m2_strong_fast(m, jobs=6, cube_bits=5)
        print(f"m={m:2d} (jobs=6): {st:<7s} ({dt:5.2f}s) {info}", flush=True)


if __name__ == "__main__":
    main()
