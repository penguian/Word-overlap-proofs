#!/usr/bin/env python3
"""
Exact SAT check for Step B2 diamond-lock obstructions (`K_4 - e` for q=3, `K_5 - e` for q=4).

Queries:
  - `D4_exists`: G_2(M) contains a K_5 - e (sanity check: UNSAT for m <= 7, SAT at m = 8 via a Z_2 d)
  - `D3_lock`:   realizable M with a 0-shift whose disagreeing pairs are a union of two
                 distinct K_4 - e non-edges in G_2(M) (forcing all pairs equal in every 3-colouring of G_2)
  - `D4_lock`:   same for two distinct K_5 - e non-edges in G_2(M) (forcing equality in every 4-colouring of G_2)
"""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.solvers import Glucose42

from stage0a_g2_sat import aligned_slots, analyze_matrix_pure_python, encode_g2_base


def add_pair_diamond(cnf, vpool, N: int, inS, edgeS, num_common: int, tag: str):
    """
    Create role variables for a pair (u, v) with u < v and `num_common` distinct
    common neighbours in S that form a clique among themselves and connect to both u and v.
    Returns (u_var_fn, v_var_fn).
    """
    n_roles = 2 + num_common
    role = [[vpool.id((tag, "role", ri, r)) for r in range(N)] for ri in range(n_roles)]

    for ri in range(n_roles):
        cnf.append(role[ri])
        for r1 in range(N):
            cnf.append([-role[ri][r1], inS(r1)])
            for r2 in range(r1 + 1, N):
                cnf.append([-role[ri][r1], -role[ri][r2]])

    # All n_roles vertices must be distinct canonical components
    for r in range(N):
        for i1 in range(n_roles):
            for i2 in range(i1 + 1, n_roles):
                cnf.append([-role[i1][r], -role[i2][r]])

    # Enforce u < v (role 0 < role 1)
    for r1 in range(N):
        for r2 in range(r1 + 1):
            cnf.append([-role[0][r1], -role[1][r2]])

    # Common neighbours clique + edges to both u and v
    for i in range(n_roles):
        for j in range(i + 1, n_roles):
            if i == 0 and j == 1:
                continue  # non-edge pair {u, v}
            for r1 in range(N):
                for r2 in range(N):
                    if r1 != r2:
                        cnf.append([-role[i][r1], -role[j][r2], edgeS(min(r1, r2), max(r1, r2))])

    return (lambda r: role[0][r]), (lambda r: role[1][r])


def encode_diamond_query(m: int, query: str, symbreak: bool = True):
    min_sz = 5 if query in ("D4_exists", "D4_lock") else 4
    base = encode_g2_base(m, min_size=min_sz, symbreak=symbreak)
    cnf = base["cnf"]
    vpool = base["vpool"]
    b_var = base["b_var"]
    rep = base["rep"]
    same = base["same"]
    inS = base["inS"]
    edgeS = base["edgeS"]
    N = base["N"]

    if query == "D4_exists":
        add_pair_diamond(cnf, vpool, N, inS, edgeS, num_common=3, tag="d4e")
        return base, None

    k_common = 2 if query == "D3_lock" else 3
    u1, v1 = add_pair_diamond(cnf, vpool, N, inS, edgeS, num_common=k_common, tag="dA")
    u2, v2 = add_pair_diamond(cnf, vpool, N, inS, edgeS, num_common=k_common, tag="dB")

    # Pairs {u1, v1} and {u2, v2} must be distinct (with u1 < v1 and u2 < v2)
    for r1 in range(N):
        for r2 in range(r1 + 1, N):
            cnf.append([-u1(r1), -v1(r2), -u2(r1), -v2(r2)])

    # Helper match_role(p, role_fn) <-> exists r <= p with (rep[p, r] /\ role_fn(r))
    def make_match(role_fn, tag: str):
        cache = {}
        for p in range(N):
            mv = vpool.id((tag, "m", p))
            cache[p] = mv
            terms = []
            for r in range(p + 1):
                tr = vpool.id((tag, "mr", p, r))
                cnf.append([-tr, rep(p, r)])
                cnf.append([-tr, role_fn(r)])
                cnf.append([-rep(p, r), -role_fn(r), tr])
                terms.append(tr)
            for tr in terms:
                cnf.append([-tr, mv])
            cnf.append([-mv] + terms)
        return lambda p: cache[p]

    m_u1 = make_match(u1, "mu1")
    m_v1 = make_match(v1, "mv1")
    m_u2 = make_match(u2, "mu2")
    m_v2 = make_match(v2, "mv2")

    # pair_is_lock(p_lo, p_hi, m_u, m_v) <-> ({comp(p_lo), comp(p_hi)} == {u, v})
    def make_pair_is(m_u, m_v, tag: str):
        cache = {}
        for p_lo in range(N):
            for p_hi in range(p_lo + 1, N):
                pv = vpool.id((tag, "pi", p_lo, p_hi))
                d1 = vpool.id((tag, "d1", p_lo, p_hi))
                d2 = vpool.id((tag, "d2", p_lo, p_hi))
                cnf.append([-d1, m_u(p_lo)])
                cnf.append([-d1, m_v(p_hi)])
                cnf.append([-m_u(p_lo), -m_v(p_hi), d1])
                cnf.append([-d2, m_v(p_lo)])
                cnf.append([-d2, m_u(p_hi)])
                cnf.append([-m_v(p_lo), -m_u(p_hi), d2])
                cnf.append([-d1, pv])
                cnf.append([-d2, pv])
                cnf.append([-pv, d1, d2])
                cache[(p_lo, p_hi)] = pv
        return lambda p_lo, p_hi: cache[(p_lo, p_hi)]

    is_lock1 = make_pair_is(m_u1, m_v1, "lk1")
    is_lock2 = make_pair_is(m_u2, m_v2, "lk2")

    shifts = [(1, 0)] + [(E, s) for E in range(4) for s in range(1, m)]
    pickT = [vpool.id(("pickT", ti)) for ti in range(len(shifts))]
    cnf.append(pickT)
    for t1 in range(len(shifts)):
        for t2 in range(t1 + 1, len(shifts)):
            cnf.append([-pickT[t1], -pickT[t2]])

    for ti, (E, s) in enumerate(shifts):
        pt = pickT[ti]
        if not (E == 1 and s == 0):
            cnf.append([-pt, -b_var(E, s)])
        seen_pairs = sorted({tuple(sorted(aligned_slots(E, s, j, m))) for j in range(m - s)})
        hit1_lits = []
        hit2_lits = []
        for p_lo, p_hi in seen_pairs:
            sm = same(p_lo, p_hi)
            l1 = is_lock1(p_lo, p_hi)
            l2 = is_lock2(p_lo, p_hi)
            # Every disagreeing pair on shift ti must be {u1, v1} or {u2, v2}
            cnf.append([-pt, sm, l1, l2])
            h1 = vpool.id(("h1", ti, p_lo, p_hi))
            cnf.append([-h1, -sm])
            cnf.append([-h1, l1])
            hit1_lits.append(h1)
            h2 = vpool.id(("h2", ti, p_lo, p_hi))
            cnf.append([-h2, -sm])
            cnf.append([-h2, l2])
            hit2_lits.append(h2)
        cnf.append([-pt] + hit1_lits)
        cnf.append([-pt] + hit2_lits)

    return base, (u1, v1, u2, v2, pickT, shifts)


def verify_diamond_model(m: int, query: str, M_bits: dict[tuple[int, int], bool]):
    """
    Pure-Python verifier: checks realizability and verifies true diamond non-edges
    (specifically requiring that the locked pairs {u_i, v_i} are NOT G_2 edges!).
    Returns (valid, summary_str).
    """
    realizable, comps, _, adj = analyze_matrix_pure_python(m, M_bits)
    if not realizable:
        return False, "not realizable"

    nodes = sorted(adj.keys())
    if query == "D4_exists":
        from itertools import combinations
        for sub in combinations(nodes, 5):
            for u, v in combinations(sub, 2):
                rest = [x for x in sub if x not in (u, v)]
                if all(a in adj[b] for a, b in combinations(rest, 2)) and all(
                    a in adj[u] and a in adj[v] for a in rest
                ):
                    return True, f"K5-e on {sub} (non-edge {u},{v} has g2_edge={v in adj[u]})"
        return False, "no K5-e"

    k_common = 2 if query == "D3_lock" else 3
    from itertools import combinations
    locked_pairs = set()
    for u, v in combinations(nodes, 2):
        if v in adj[u]:
            continue  # require genuine non-edge in G_2(M) so colours are truly locked equal!
        common = [x for x in adj[u] if x in adj[v]]
        if len(common) >= k_common:
            for sub in combinations(common, k_common):
                if all(b in adj[a] for a, b in combinations(sub, 2)):
                    locked_pairs.add((min(u, v), max(u, v)))
                    break

    for E in range(4):
        for s in range(m):
            if not M_bits[(E, s)]:
                dis = set()
                for j in range(m - s):
                    u, v = aligned_slots(E, s, j, m)
                    cu, cv = comps[u], comps[v]
                    if cu != cv:
                        dis.add((min(cu, cv), max(cu, cv)))
                if len(dis) >= 2 and dis.issubset(locked_pairs):
                    return True, f"entry=({E},{s}) pairs={sorted(dis)}"
    return False, "no valid non-edge diamond lock"


def run_one(task):
    m, query, timeout_s = task
    t0 = time.monotonic()
    base, extra = encode_diamond_query(m, query, symbreak=True)
    cnf = base["cnf"]
    solver = Glucose42(bootstrap_with=cnf.clauses)
    deadline = t0 + timeout_s

    while True:
        rem = deadline - time.monotonic()
        if rem <= 0.05:
            solver.delete()
            return m, query, "TIMEOUT", time.monotonic() - t0, ""
        timer = threading.Timer(rem, solver.interrupt)
        timer.start()
        res = solver.solve_limited(expect_interrupt=True)
        timer.cancel()
        if res is False:
            solver.delete()
            return m, query, "UNSAT", time.monotonic() - t0, ""
        if res is None:
            solver.delete()
            return m, query, "TIMEOUT", time.monotonic() - t0, ""

        model = set(solver.get_model())
        M_bits = {(E, s): (base["b_var"](E, s) in model) for E in range(4) for s in range(m)}
        ok, info = verify_diamond_model(m, query, M_bits)
        if ok:
            mat_str = " ".join(
                f"{name}={''.join('1' if M_bits[(idx, s)] else '0' for s in range(m))}"
                for idx, name in enumerate(["XX", "XY", "YX", "YY"])
            )
            solver.delete()
            return m, query, "SAT", time.monotonic() - t0, f"{info} | {mat_str}"
        # Block this M_bits if `{u_i, v_i}` happened to be an actual G_2 edge rather than non-edge
        block = [
            -base["b_var"](E, s) if M_bits[(E, s)] else base["b_var"](E, s)
            for E in range(4) for s in range(m)
        ]
        solver.add_clause(block)


def main() -> None:
    ap = argparse.ArgumentParser(description="SAT check for diamond-lock obstructions in Step B2")
    ap.add_argument("--m-min", type=int, default=5)
    ap.add_argument("--m-max", type=int, default=12)
    ap.add_argument("--timeout", type=float, default=45.0)
    ap.add_argument("--workers", type=int, default=6)
    args = ap.parse_args()

    queries = ["D4_exists", "D3_lock", "D4_lock"]
    tasks = [(m, q, args.timeout) for m in range(args.m_min, args.m_max + 1) for q in queries]
    print(f"Running {len(tasks)} diamond-lock SAT queries (m={args.m_min}..{args.m_max}, timeout={args.timeout}s, workers={args.workers})", flush=True)

    results = {}
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(run_one, t): t for t in tasks}
        for fut in as_completed(futs):
            m, q, st, dt, info = fut.result()
            results[(m, q)] = (st, dt, info)

    header = "  m | " + " | ".join(f"{q:^14s}" for q in queries)
    print(header)
    print("-" * len(header))
    for m in range(args.m_min, args.m_max + 1):
        cells = []
        for q in queries:
            st, dt, _ = results[(m, q)]
            cells.append(f"{st:7s} {dt:5.2f}s")
        print(f"{m:3d} | " + " | ".join(cells))

    print("\nWitnesses:")
    for q in queries:
        for m in range(args.m_min, args.m_max + 1):
            st, dt, info = results[(m, q)]
            if st == "SAT":
                print(f"  {q:9s} SAT at m={m:2d} ({dt:.2f}s): {info}")


if __name__ == "__main__":
    main()
