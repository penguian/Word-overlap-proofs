#!/usr/bin/env python3
"""
Exact SAT screening of candidate peeling measures and structural bounds for `g2_three_degenerate`.

Tests whether any realizable correlation matrix M of length m violates:
  - M1 (`min_mult`): every minimum-multiplicity vertex in S has deg_S >= 4
  - M2 (`max_minDist`): every max-minDist vertex in S has deg_S >= 4
  - M3 (`interior_min_mult`): prefer interior components over boundary, then min multiplicity
  - M4 (`max_minDist_then_min_mult`): maximize minDist over S, break ties by min multiplicity
  - S1 (`excess_3n_6`): some S of size 6 or 7 has >= 3|S| - 5 induced G_2 edges
  - S2 (`has_K33`): G_2(M) contains K_{3,3} as a subgraph
"""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

from stage0a_g2_sat import (
    add_min_deg_guard,
    analyze_matrix_pure_python,
    encode_g2_base,
)


def add_exact_unary_ge(cnf, vpool, bits: list[int], max_sum: int, tag: str) -> list[int]:
    """
    Build s[c] <-> (sum(bits) >= c) for c = 1..max_sum using a bi-implicational DP sequential counter.
    Returns [s_1, ..., s_{max_sum}].
    """
    K = len(bits)
    if K == 0:
        f = vpool.id((tag, "false"))
        cnf.append([-f])
        return [f] * max_sum

    def s(i: int, c: int) -> int:
        return vpool.id((tag, "s", i, c))

    # Row i = 0
    cnf.append([-bits[0], s(0, 1)])
    cnf.append([bits[0], -s(0, 1)])
    for c in range(2, max_sum + 1):
        cnf.append([-s(0, c)])

    for i in range(1, K):
        # c = 1: s[i, 1] <-> (s[i-1, 1] \/ bits[i])
        cnf.append([-s(i - 1, 1), s(i, 1)])
        cnf.append([-bits[i], s(i, 1)])
        cnf.append([-s(i, 1), s(i - 1, 1), bits[i]])
        for c in range(2, max_sum + 1):
            # s[i, c] <-> (s[i-1, c] \/ (bits[i] /\ s[i-1, c-1]))
            cnf.append([-s(i - 1, c), s(i, c)])
            cnf.append([-bits[i], -s(i - 1, c - 1), s(i, c)])
            cnf.append([-s(i, c), s(i - 1, c), bits[i]])
            cnf.append([-s(i, c), s(i - 1, c), s(i - 1, c - 1)])

    return [s(K - 1, c) for c in range(1, max_sum + 1)]


def add_min_rank_opt(cnf, vpool, N: int, inS, ge_rank_fn, R_max: int, opt_fn, tag: str) -> None:
    r"""
    Exact encoding of:
      minRank = min_{r in S} rank(r),
      opt(r) <-> (inS(r) /\ rank(r) == minRank),
      and at least one r has opt(r).
    Here ge_rank_fn(r, t) for t = 1..R_max is an order-encoded predicate (rank(r) >= t).
    """
    def ge_min(t: int) -> int:
        return vpool.id((tag, "ge_min", t))

    for t in range(2, R_max + 1):
        cnf.append([-ge_min(t), ge_min(t - 1)])

    for r in range(N):
        ir = inS(r)
        opt_r = opt_fn(r)
        cnf.append([-opt_r, ir])
        # inS(r) -> rank(r) >= minRank
        # opt(r) -> rank(r) <= minRank  (i.e. opt(r) -> !ge_rank(r, t) \/ ge_min(t))
        gt_lits = []
        for t in range(1, R_max + 1):
            gr = ge_rank_fn(r, t)
            gm = ge_min(t)
            cnf.append([-ir, -gm, gr])
            cnf.append([-opt_r, -gr, gm])
            gt = vpool.id((tag, "gt", r, t))
            cnf.append([-gt, gr])
            cnf.append([-gt, -gm])
            gt_lits.append(gt)
        # (inS(r) /\ !opt(r)) -> exists t with (rank(r) >= t /\ !ge_min(t))
        cnf.append([-ir, opt_r] + gt_lits)

    cnf.append([opt_fn(r) for r in range(N)])


def add_comp_size_vars(base: dict):
    """Add exact ge_size[r][c] <-> (|C_r| >= c) for 0 <= r < N, c = 1..N."""
    N = base["N"]
    cnf = base["cnf"]
    vpool = base["vpool"]
    rep = base["rep"]
    ge_size = {}
    for r in range(N):
        # rep(u, r) for u = r..N-1; when rep(r, r) holds, there is always >= 1 member (r itself)
        tail = [rep(u, r) for u in range(r + 1, N)]
        tail_ge = add_exact_unary_ge(cnf, vpool, tail, max_sum=N - 1, tag=f"sz_{r}")
        ge_size[r] = tail_ge  # tail_ge[t-1] <-> (|C_r| - 1 >= t) for t = 1..N-1
    return ge_size


def add_comp_dist_vars(base: dict):
    """Add exact ge_dist[r][d] <-> (rep(r,r) -> minDist(C_r) >= d) for d = 1..D_max."""
    m = base["m"]
    N = base["N"]
    cnf = base["cnf"]
    vpool = base["vpool"]
    rep = base["rep"]
    D_max = (m - 1) // 2

    def slot_dist(u: int) -> int:
        pos = u % m
        return min(pos, m - 1 - pos)

    ge_dist = {}
    for r in range(N):
        ge_dist[r] = {}
        for d in range(1, D_max + 1):
            gd = vpool.id(("ge_dist", r, d))
            ge_dist[r][d] = gd
            bad = [rep(u, r) for u in range(r, N) if slot_dist(u) < d]
            for bu in bad:
                cnf.append([-gd, -bu])
            cnf.append(bad + [gd])
    return D_max, ge_dist


def encode_query(m: int, query: str, symbreak: bool = True):
    base = encode_g2_base(m, min_size=5 if query.startswith("M") else 6, symbreak=symbreak)
    cnf = base["cnf"]
    vpool = base["vpool"]
    N = base["N"]
    inS = base["inS"]

    if query == "M1":
        ge_size = add_comp_size_vars(base)

        def opt(r: int) -> int:
            return vpool.id(("opt", r))

        add_min_rank_opt(
            cnf, vpool, N, inS,
            ge_rank_fn=lambda r, t: ge_size[r][t - 1],
            R_max=N - 1,
            opt_fn=opt,
            tag="m1",
        )
        add_min_deg_guard(base, opt, k=4, tag="m1g")

    elif query in ("M2", "M2_strong"):
        D_max, ge_dist = add_comp_dist_vars(base)

        def opt(r: int) -> int:
            return vpool.id(("opt", r))

        def ge_rank(r: int, t: int) -> int:
            # rank = D_max - minDist >= t  <->  minDist <= D_max - t  <->  !ge_dist[r][D_max - t + 1]
            return -ge_dist[r][D_max - t + 1]

        opt_fn = opt
        if D_max >= 1:
            add_min_rank_opt(cnf, vpool, N, inS, ge_rank_fn=ge_rank, R_max=D_max, opt_fn=opt, tag="m2")
        else:
            opt_fn = inS
        if query == "M2":
            add_min_deg_guard(base, opt_fn, k=4, tag="m2g")
        else:
            pick = [vpool.id(("m2_pick", r)) for r in range(N)]
            cnf.append(pick)
            for r in range(N):
                cnf.append([-pick[r], opt_fn(r)])
                for r2 in range(r + 1, N):
                    cnf.append([-pick[r], -pick[r2]])
            add_min_deg_guard(base, lambda r: pick[r], k=4, tag="m2sg")

    elif query in ("M3", "M3_strong"):
        ge_size = add_comp_size_vars(base)
        rep = base["rep"]
        bdry_slots = sorted({0, m - 1, m, 2 * m - 1})

        def is_bdry(r: int) -> int:
            return vpool.id(("bdry", r))

        for r in range(N):
            br = is_bdry(r)
            bs = [rep(u, r) for u in bdry_slots if u >= r]
            for bu in bs:
                cnf.append([-bu, br])
            cnf.append([-br] + bs)

        def opt_tier(r: int) -> int:
            return vpool.id(("opt_tier", r))

        add_min_rank_opt(
            cnf, vpool, N, inS,
            ge_rank_fn=lambda r, _t: is_bdry(r),
            R_max=1,
            opt_fn=opt_tier,
            tag="m3_t",
        )

        def opt(r: int) -> int:
            return vpool.id(("opt", r))

        add_min_rank_opt(
            cnf, vpool, N, opt_tier,
            ge_rank_fn=lambda r, t: ge_size[r][t - 1],
            R_max=N - 1,
            opt_fn=opt,
            tag="m3_s",
        )
        if query == "M3":
            add_min_deg_guard(base, opt, k=4, tag="m3g")
        else:
            pick = [vpool.id(("m3_pick", r)) for r in range(N)]
            cnf.append(pick)
            for r in range(N):
                cnf.append([-pick[r], opt(r)])
                for r2 in range(r + 1, N):
                    cnf.append([-pick[r], -pick[r2]])
            add_min_deg_guard(base, lambda r: pick[r], k=4, tag="m3sg")

    elif query == "M4":
        ge_size = add_comp_size_vars(base)
        D_max, ge_dist = add_comp_dist_vars(base)

        def opt_dist(r: int) -> int:
            return vpool.id(("opt_dist", r))

        if D_max >= 1:
            add_min_rank_opt(
                cnf, vpool, N, inS,
                ge_rank_fn=lambda r, t: -ge_dist[r][D_max - t + 1],
                R_max=D_max,
                opt_fn=opt_dist,
                tag="m4_d",
            )
            tier_fn = opt_dist
        else:
            tier_fn = inS

        def opt(r: int) -> int:
            return vpool.id(("opt", r))

        add_min_rank_opt(
            cnf, vpool, N, tier_fn,
            ge_rank_fn=lambda r, t: ge_size[r][t - 1],
            R_max=N - 1,
            opt_fn=opt,
            tag="m4_s",
        )
        add_min_deg_guard(base, opt, k=4, tag="m4g")

    elif query in ("S1_6", "S1_7"):
        target_n = 6 if query == "S1_6" else 7
        target_e = 3 * target_n - 5
        inS_lits = [inS(r) for r in range(N)]
        cnf.extend(CardEnc.equals(inS_lits, bound=target_n, vpool=vpool, encoding=EncType.seqcounter))
        all_edges = [base["edgeS"](r1, r2) for r1 in range(N) for r2 in range(r1 + 1, N)]
        cnf.extend(CardEnc.atleast(all_edges, bound=target_e, vpool=vpool, encoding=EncType.totalizer))

    elif query == "S2_K33":
        # Six distinct canonical vertices partitioned into A (0..2) and B (3..5) with all 9 edges
        role = [[vpool.id(("k33", role_idx, r)) for r in range(N)] for role_idx in range(6)]
        for idx in range(6):
            cnf.append(role[idx])
            for r1 in range(N):
                for r2 in range(r1 + 1, N):
                    cnf.append([-role[idx][r1], -role[idx][r2]])
                cnf.append([-role[idx][r1], inS(r1)])
        for r in range(N):
            for i1 in range(6):
                for i2 in range(i1 + 1, 6):
                    cnf.append([-role[i1][r], -role[i2][r]])
        edgeS = base["edgeS"]
        for i in range(3):
            for j in range(3, 6):
                for r1 in range(N):
                    for r2 in range(N):
                        if r1 != r2:
                            cnf.append([-role[i][r1], -role[j][r2], edgeS(min(r1, r2), max(r1, r2))])
    else:
        raise ValueError(f"Unknown query: {query}")

    return base


def verify_query_model(m: int, query: str, M_bits: dict[tuple[int, int], bool], active_S: list[int]) -> bool:
    realizable, _, members, adj = analyze_matrix_pure_python(m, M_bits)
    if not realizable:
        return False
    S = set(active_S)
    if not S.issubset(adj.keys()):
        return False
    degS = {c: sum(1 for u in adj[c] if u in S) for c in S}
    mult = {c: len(members[c]) for c in S}

    def min_dist(c: int) -> int:
        return min(min(u % m, m - 1 - (u % m)) for u in members[c])

    def is_bdry(c: int) -> bool:
        return any((u % m) in (0, m - 1) for u in members[c])

    if query == "M1":
        best = min(mult[c] for c in S)
        return all(degS[c] >= 4 for c in S if mult[c] == best)
    elif query == "M2":
        best = max(min_dist(c) for c in S)
        return all(degS[c] >= 4 for c in S if min_dist(c) == best)
    elif query == "M2_strong":
        best = max(min_dist(c) for c in S)
        return any(degS[c] >= 4 for c in S if min_dist(c) == best)
    elif query == "M3":
        has_int = any(not is_bdry(c) for c in S)
        pool = [c for c in S if (not is_bdry(c)) == has_int]
        best = min(mult[c] for c in pool)
        return all(degS[c] >= 4 for c in pool if mult[c] == best)
    elif query == "M3_strong":
        has_int = any(not is_bdry(c) for c in S)
        pool = [c for c in S if (not is_bdry(c)) == has_int]
        best = min(mult[c] for c in pool)
        return any(degS[c] >= 4 for c in pool if mult[c] == best)
    elif query == "M4":
        best_d = max(min_dist(c) for c in S)
        pool = [c for c in S if min_dist(c) == best_d]
        best_m = min(mult[c] for c in pool)
        return all(degS[c] >= 4 for c in pool if mult[c] == best_m)
    elif query in ("S1_6", "S1_7"):
        target_n = 6 if query == "S1_6" else 7
        edges = sum(1 for u in S for v in adj[u] if u < v and v in S)
        return len(S) == target_n and edges >= 3 * target_n - 5
    elif query == "S2_K33":
        nodes = sorted(S)
        from itertools import combinations
        for sub in combinations(nodes, 6):
            for A in combinations(sub, 3):
                B = [x for x in sub if x not in A]
                if all(b in adj[a] for a in A for b in B):
                    return True
        return False
    return False


def run_one(task):
    m, query, timeout_s = task
    t0 = time.monotonic()
    base = encode_query(m, query, symbreak=True)
    cnf = base["cnf"]
    solver = Cadical195(bootstrap_with=cnf.clauses)
    timer = threading.Timer(timeout_s, solver.interrupt)
    timer.start()
    res = solver.solve_limited(expect_interrupt=True)
    timer.cancel()
    elapsed = time.monotonic() - t0
    if res is True:
        model = set(solver.get_model())
        M_bits = {(E, s): (base["b_var"](E, s) in model) for E in range(4) for s in range(m)}
        active_S = [r for r in range(base["N"]) if base["inS"](r) in model]
        ok = verify_query_model(m, query, M_bits, active_S)
        assert ok, f"Verification FAILED on SAT model for ({query}, m={m})!"
        mat_str = " ".join(
            f"{name}={''.join('1' if M_bits[(idx, s)] else '0' for s in range(m))}"
            for idx, name in enumerate(["XX", "XY", "YX", "YY"])
        )
        solver.delete()
        return m, query, "SAT", elapsed, len(active_S), mat_str
    solver.delete()
    if res is False:
        return m, query, "UNSAT", elapsed, 0, ""
    return m, query, "TIMEOUT", elapsed, 0, ""


def main() -> None:
    ap = argparse.ArgumentParser(description="SAT screen of peeling measures & structural bounds")
    ap.add_argument("--m-min", type=int, default=5)
    ap.add_argument("--m-max", type=int, default=11)
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument(
        "--queries",
        nargs="+",
        default=["M1", "M2", "M3", "M4", "S1_6", "S1_7", "S2_K33"],
        help="Subset of queries to run",
    )
    args = ap.parse_args()

    queries = args.queries
    tasks = [(m, q, args.timeout) for m in range(args.m_min, args.m_max + 1) for q in queries]
    print(f"Running {len(tasks)} SAT peeling/structure queries (m={args.m_min}..{args.m_max}, timeout={args.timeout}s, workers={args.workers})", flush=True)

    results = {}
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(run_one, t): t for t in tasks}
        for fut in as_completed(futs):
            m, q, st, dt, nS, mstr = fut.result()
            results[(m, q)] = (st, dt, nS, mstr)

    header = "  m | " + " | ".join(f"{q:^13s}" for q in queries)
    print(header)
    print("-" * len(header))
    for m in range(args.m_min, args.m_max + 1):
        cells = []
        for q in queries:
            st, dt, _, _ = results[(m, q)]
            cells.append(f"{st:5s} {dt:5.2f}s ")
        print(f"{m:3d} | " + " | ".join(cells))

    print("\nFirst SAT counterexamples per property:")
    for q in queries:
        for m in range(args.m_min, args.m_max + 1):
            st, dt, nS, mstr = results[(m, q)]
            if st == "SAT":
                print(f"  {q:6s} refuted at m={m:2d} (|S|={nS}, {dt:.2f}s): {mstr}")
                break


if __name__ == "__main__":
    main()
