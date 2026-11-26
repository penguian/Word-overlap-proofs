#!/usr/bin/env python3
"""
Stage 0A: Exact SAT search (PySAT + CaDiCaL) for a k-core in G_2(M).

Encodes the existence of a realizable 2x2 correlation matrix M of length m
(over any alphabet size q, via `realizable_iff_validColoring`) whose 2-edge
subgraph G_2(M) contains a k-core (default k = 4, testing `g2_three_degenerate`).
"""

import argparse
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195


def aligned_slots(E: int, s: int, j: int, m: int) -> tuple[int, int]:
    """Return slot indices (0..2m-1) aligned by entry E (0=XX,1=XY,2=YX,3=YY), shift s, offset j."""
    u_off = 0 if E in (0, 1) else m
    v_off = 0 if E in (0, 2) else m
    return u_off + s + j, v_off + j


def verify_model_pure_python(m: int, k: int, M_bits: dict[tuple[int, int], bool]) -> tuple[bool, int, list[int]]:
    """Independent pure-Python check of realizability and k-core existence for extracted matrix M."""
    N = 2 * m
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

    for E in range(4):
        for s in range(m):
            if M_bits[(E, s)]:
                for j in range(m - s):
                    u, v = aligned_slots(E, s, j, m)
                    union(u, v)

    comps = [find(i) for i in range(N)]
    distinct_comps = sorted(set(comps))
    # Verify X != Y (realizability at XY[0] = False)
    if M_bits[(1, 0)] or M_bits[(2, 0)] or not M_bits[(0, 0)] or not M_bits[(3, 0)]:
        return False, 0, []
    if all(comps[i] == comps[m + i] for i in range(m)):
        return False, 0, []

    adj: dict[int, set[int]] = {c: set() for c in distinct_comps}
    for E in range(4):
        for s in range(m):
            if not M_bits[(E, s)]:
                disagree = set()
                for j in range(m - s):
                    u, v = aligned_slots(E, s, j, m)
                    cu, cv = comps[u], comps[v]
                    if cu != cv:
                        disagree.add((min(cu, cv), max(cu, cv)))
                if not disagree:
                    return False, 0, []
                if len(disagree) == 1:
                    a, b = next(iter(disagree))
                    adj[a].add(b)
                    adj[b].add(a)

    # Peel to k-core
    active = set(distinct_comps)
    changed = True
    while changed:
        changed = False
        for v in list(active):
            if sum(1 for u in adj[v] if u in active) < k:
                active.remove(v)
                changed = True
    edges = sum(1 for u in active for v in adj[u] if u < v and v in active)
    return len(active) > 0, edges, sorted(active)


def encode_g2_kcore(m: int, k: int = 4, symbreak: bool = True):
    """Build CNF + variable pool checking whether some realizable M has a k-core in G_2(M)."""
    N = 2 * m
    vpool = IDPool()
    cnf = CNF()

    # Matrix bits b[E, s] for E in {0:XX, 1:XY, 2:YX, 3:YY}, s in 0..m-1
    def b_var(E: int, s: int) -> int:
        return vpool.id(("b", E, s))

    # Diagonal shift 0 is always 1; cross shift 0 is always 0
    cnf.append([b_var(0, 0)])
    cnf.append([b_var(3, 0)])
    cnf.append([-b_var(1, 0)])
    cnf.append([-b_var(2, 0)])

    # Helper to encode lex(A) >= lex(B) over lists A, B of equal length
    def add_lex_ge(A: list[int], B: list[int], tag: str) -> None:
        if not A:
            return
        # eq_pref[i] means A[0..i-1] == B[0..i-1]; eq_pref[0] is unconditionally True
        for i in range(len(A)):
            if i == 0:
                cnf.append([A[0], -B[0]])  # A[0] >= B[0]
            else:
                eq_prev = vpool.id((tag, "eq", i))
                # eq_prev <-> AND_{t < i} (A[t] == B[t]) -> only need forward: eq_prev <- ...
                # Encode eq[t] <-> (A[t] == B[t]) for t < i
                eq_bits = []
                for t in range(i):
                    eb = vpool.id((tag, "bit", t))
                    cnf.append([-A[t], -B[t], eb])
                    cnf.append([A[t], B[t], eb])
                    cnf.append([-A[t], B[t], -eb])
                    cnf.append([A[t], -B[t], -eb])
                    eq_bits.append(eb)
                # (AND eq_bits) -> eq_prev
                cnf.append([-x for x in eq_bits] + [eq_prev])
                cnf.append([-eq_prev, A[i], -B[i]])

    if symbreak and m >= 2:
        # Independent {I, T, V, TV} generators:
        #   T  swaps XY <-> YX and fixes XX, YY  -> enforce lex(XY[1..]) >= lex(YX[1..])
        #   TV swaps XX <-> YY and fixes XY, YX  -> enforce lex(XX[1..]) >= lex(YY[1..])
        add_lex_ge([b_var(1, s) for s in range(1, m)], [b_var(2, s) for s in range(1, m)], "xy_yx")
        add_lex_ge([b_var(0, s) for s in range(1, m)], [b_var(3, s) for s in range(1, m)], "xx_yy")

    # Map every unordered pair (u, v) with 0 <= u < v < N to its unique 1-bit adjacency literal (or None if never aligned)
    def adj_lit(u: int, v: int):
        assert u < v
        if u < m and v < m:
            return b_var(0, v - u)
        if u >= m and v >= m:
            return b_var(3, v - u)
        i, j = u, v - m
        if i > j:
            return b_var(1, i - j)
        if i < j:
            return b_var(2, j - i)
        return None  # (x_i, y_i) is never 1-bit adjacent

    def adj_sym(u: int, w: int):
        return adj_lit(u, w) if u < w else adj_lit(w, u)

    # Canonical minimum-slot representative rep(u, r) for 0 <= r <= u < N
    def rep(u: int, r: int) -> int:
        return vpool.id(("rep", u, r))

    for u in range(N):
        reps_u = [rep(u, r) for r in range(u + 1)]
        cnf.append(reps_u)  # at least one
        for r1 in range(u + 1):
            for r2 in range(r1 + 1, u + 1):
                cnf.append([-rep(u, r1), -rep(u, r2)])

    # same(u, v) for 0 <= u < v < N
    def same(u: int, v: int) -> int:
        return vpool.id(("same", u, v))

    for u in range(N):
        for v in range(u + 1, N):
            sm = same(u, v)
            for r in range(u + 1):
                cnf.append([-rep(u, r), -rep(v, r), sm])
                cnf.append([-rep(u, r), rep(v, r), -sm])

    # 1-bit adjacency forces same component: adj(u, v) -> rep(u) = rep(v)
    for u in range(N):
        for v in range(u + 1, N):
            al = adj_lit(u, v)
            if al is None:
                continue
            for r in range(u + 1):
                cnf.append([-al, -rep(u, r), rep(v, r)])
                cnf.append([-al, rep(u, r), -rep(v, r)])
            for r in range(u + 1, v + 1):
                cnf.append([-al, -rep(v, r)])

    # Spanning-tree anti-merge: if !rep(u, u), u has parent w with adj(u, w) and level(w) < level(u)
    L_max = N - 1

    def ge_lvl(u: int, t: int) -> int:
        return vpool.id(("ge_lvl", u, t))

    for u in range(N):
        for t in range(2, L_max + 1):
            cnf.append([-ge_lvl(u, t), ge_lvl(u, t - 1)])
        # If root (rep(u, u)), level is 0 (!ge_lvl(u, 1))
        cnf.append([-rep(u, u), -ge_lvl(u, 1)])
        if u > 0:
            nbrs = [w for w in range(N) if w != u and adj_sym(u, w) is not None]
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

    # Realizability constraints:
    # (1) X != Y: some i has !same(x_i, y_i)
    cnf.append([-same(i, m + i) for i in range(m)])
    # (2) Every 0-shift (E, s) with s > 0 has some disagreeing aligned pair
    for E in range(4):
        for s in range(1, m):
            dis = [-same(*sorted(aligned_slots(E, s, j, m))) for j in range(m - s)]
            cnf.append([b_var(E, s)] + dis)

    # K-core subset S of component representatives
    def inS(r: int) -> int:
        return vpool.id(("inS", r))

    for r in range(N):
        cnf.append([-inS(r), rep(r, r)])

    # At least k + 1 vertices in S
    cnf.extend(CardEnc.atleast([inS(r) for r in range(N)], bound=k + 1, vpool=vpool, encoding=EncType.seqcounter))

    # G_2 candidate shifts: (XY, 0) plus all (E, s) with s > 0
    shifts: list[tuple[int, int]] = [(1, 0)] + [(E, s) for E in range(4) for s in range(1, m)]

    def isG2(ti: int) -> int:
        return vpool.id(("isG2", ti))

    def r_lo(ti: int, r: int) -> int:
        return vpool.id(("r_lo", ti, r))

    def r_hi(ti: int, r: int) -> int:
        return vpool.id(("r_hi", ti, r))

    for ti, (E, s) in enumerate(shifts):
        g2 = isG2(ti)
        if not (E == 1 and s == 0):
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
        # Strict ordering r_lo < r_hi
        for r1 in range(N):
            for r2 in range(r1 + 1):
                cnf.append([-r_lo(ti, r1), -r_hi(ti, r2)])

        # Deduplicate aligned slot pairs across offsets j for shift ti
        seen_slots: set[int] = set()
        seen_pairs: set[tuple[int, int]] = set()
        for j in range(m - s):
            u, v = aligned_slots(E, s, j, m)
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

    # Induced edges in G_2[S]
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

    # Every vertex in S has degree >= k inside S
    for r in range(N):
        inc = [edgeS(min(r, r2), max(r, r2)) for r2 in range(N) if r2 != r]
        offs = [vpool.id(("deg_off", r, i)) for i in range(k)]
        for oi in offs:
            cnf.append([-inS(r), -oi])
        cnf.extend(CardEnc.atleast(inc + offs, bound=k, vpool=vpool, encoding=EncType.seqcounter))

    return cnf, vpool, b_var


def solve_instance(m: int, k: int = 4, timeout_s: float = 45.0, symbreak: bool = True):
    t0 = time.monotonic()
    cnf, vpool, b_var = encode_g2_kcore(m, k=k, symbreak=symbreak)
    t_enc = time.monotonic() - t0
    solver = Cadical195(bootstrap_with=cnf.clauses)

    timed_out = False

    def on_timeout():
        nonlocal timed_out
        timed_out = True
        solver.interrupt()

    timer = threading.Timer(timeout_s, on_timeout) if timeout_s > 0 else None
    t1 = time.monotonic()
    if timer:
        timer.start()
    res = solver.solve_limited(expect_interrupt=True)
    if timer:
        timer.cancel()
    t_solve = time.monotonic() - t1

    if res is True:
        model = set(solver.get_model())
        M_bits = {(E, s): (b_var(E, s) in model) for E in range(4) for s in range(m)}
        ok, edges, active = verify_model_pure_python(m, k, M_bits)
        if not ok:
            raise AssertionError(f"SAT model at m={m}, k={k} FAILED independent pure-Python verifier!")
        solver.delete()
        return "SAT", t_enc, t_solve, len(cnf.clauses), vpool.top, (M_bits, edges, active)
    solver.delete()
    if res is False:
        return "UNSAT", t_enc, t_solve, len(cnf.clauses), vpool.top, None
    return "TIMEOUT", t_enc, t_solve, len(cnf.clauses), vpool.top, None


def self_test() -> None:
    tests = [
        (3, 3, True, "UNSAT"),
        (4, 3, True, "SAT"),
        (4, 3, False, "SAT"),
        (8, 3, True, "SAT"),
        (4, 4, True, "UNSAT"),
        (5, 4, True, "UNSAT"),
    ]
    for m, k, sb, exp in tests:
        status, t_enc, t_solve, nc, nv, extra = solve_instance(m, k=k, timeout_s=30.0, symbreak=sb)
        info = f"nodes={len(extra[2])} edges={extra[1]}" if extra else ""
        print(f"[self-test] m={m} k={k} sym={sb}: {status} (vars={nv}, clauses={nc}, enc={t_enc:.3f}s, solve={t_solve:.3f}s) {info}")
        assert status == exp, f"Expected {exp}, got {status}"
    print("All Stage 0A self-tests PASSED.")


def main() -> None:
    ap = argparse.ArgumentParser(description="Stage 0A exact SAT search for k-cores in G_2(M)")
    ap.add_argument("--self-test", action="store_true", help="Run correctness self-tests")
    ap.add_argument("--k", type=int, default=4, help="Core degree to search for (default: 4)")
    ap.add_argument("--m-min", type=int, default=6, help="Minimum word length")
    ap.add_argument("--m-max", type=int, default=14, help="Maximum word length")
    ap.add_argument("--timeout", type=float, default=30.0, help="Per-m SAT timeout in seconds")
    ap.add_argument("--no-symbreak", action="store_true", help="Disable {I,T,V,TV} symmetry breaking")
    args = ap.parse_args()

    if args.self_test:
        self_test()
        return

    print(f"Stage 0A exact CaDiCaL search: k={args.k}, m={args.m_min}..{args.m_max}, timeout={args.timeout}s/m, symbreak={not args.no_symbreak}")
    for m in range(args.m_min, args.m_max + 1):
        status, t_enc, t_solve, nc, nv, extra = solve_instance(
            m, k=args.k, timeout_s=args.timeout, symbreak=not args.no_symbreak
        )
        print(f"m={m:2d}: {status:<7s} (vars={nv:5d}, clauses={nc:6d}, enc={t_enc:5.2f}s, solve={t_solve:6.2f}s)", flush=True)
        if status == "SAT" and extra is not None:
            M_bits, edges, active = extra
            print(f"  *** VERIFIED {args.k}-CORE: active_comps={active}, edges={edges}", flush=True)
            for idx, name in enumerate(["XX", "XY", "YX", "YY"]):
                print(f"      {name} = {''.join('1' if M_bits[(idx, s)] else '0' for s in range(m))}")
        if status == "TIMEOUT":
            print(f"Stopping sweep at m={m} after hitting {args.timeout:.1f}s timeout.", flush=True)
            break


if __name__ == "__main__":
    main()
