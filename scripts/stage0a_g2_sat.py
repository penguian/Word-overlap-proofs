#!/usr/bin/env python3
"""
Stage 0A: Exact SAT search (PySAT + CaDiCaL) for a k-core in G_2(M),
with shared base encoder for peeling-measure screening and cube-and-conquer
parallelism across multiple CPU cores.
"""

import argparse
import multiprocessing as mp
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


def analyze_matrix_pure_python(m: int, M_bits: dict[tuple[int, int], bool]):
    """Compute exact 1-bit components and G_2(M) adjacency from M_bits alone."""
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
    members: dict[int, list[int]] = {c: [] for c in distinct_comps}
    for i, c in enumerate(comps):
        members[c].append(i)

    if M_bits[(1, 0)] or M_bits[(2, 0)] or not M_bits[(0, 0)] or not M_bits[(3, 0)]:
        return False, comps, members, {}
    if all(comps[i] == comps[m + i] for i in range(m)):
        return False, comps, members, {}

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
                    return False, comps, members, {}
                if len(disagree) == 1:
                    a, b = next(iter(disagree))
                    adj[a].add(b)
                    adj[b].add(a)

    return True, comps, members, adj


def verify_model_pure_python(m: int, k: int, M_bits: dict[tuple[int, int], bool]) -> tuple[bool, int, list[int]]:
    """Independent pure-Python check of realizability and k-core existence for extracted matrix M."""
    realizable, _, _, adj = analyze_matrix_pure_python(m, M_bits)
    if not realizable:
        return False, 0, []

    active = set(adj.keys())
    changed = True
    while changed:
        changed = False
        for v in list(active):
            if sum(1 for u in adj[v] if u in active) < k:
                active.remove(v)
                changed = True
    edges = sum(1 for u in active for v in adj[u] if u < v and v in active)
    return len(active) > 0, edges, sorted(active)


def encode_g2_base(m: int, min_size: int = 1, symbreak: bool = True) -> dict:
    """
    Build base CNF + handles for any realizable 2x2 correlation matrix M of length m
    and a subset S of G_2(M) components with induced edges `edgeS`.
    """
    N = 2 * m
    vpool = IDPool()
    cnf = CNF()

    def b_var(E: int, s: int) -> int:
        return vpool.id(("b", E, s))

    cnf.append([b_var(0, 0)])
    cnf.append([b_var(3, 0)])
    cnf.append([-b_var(1, 0)])
    cnf.append([-b_var(2, 0)])

    def add_lex_ge(A: list[int], B: list[int], tag: str) -> None:
        if not A:
            return
        for i in range(len(A)):
            if i == 0:
                cnf.append([A[0], -B[0]])
            else:
                eq_prev = vpool.id((tag, "eq", i))
                eq_bits = []
                for t in range(i):
                    eb = vpool.id((tag, "bit", t))
                    cnf.append([-A[t], -B[t], eb])
                    cnf.append([A[t], B[t], eb])
                    cnf.append([-A[t], B[t], -eb])
                    cnf.append([A[t], -B[t], -eb])
                    eq_bits.append(eb)
                cnf.append([-x for x in eq_bits] + [eq_prev])
                cnf.append([-eq_prev, A[i], -B[i]])

    if symbreak and m >= 2:
        add_lex_ge([b_var(1, s) for s in range(1, m)], [b_var(2, s) for s in range(1, m)], "xy_yx")
        add_lex_ge([b_var(0, s) for s in range(1, m)], [b_var(3, s) for s in range(1, m)], "xx_yy")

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
        return None

    def adj_sym(u: int, w: int):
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
            if al is None:
                continue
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

    # Realizability
    cnf.append([-same(i, m + i) for i in range(m)])
    for E in range(4):
        for s in range(1, m):
            dis = [-same(*sorted(aligned_slots(E, s, j, m))) for j in range(m - s)]
            cnf.append([b_var(E, s)] + dis)

    # Subset S of canonical component representatives
    def inS(r: int) -> int:
        return vpool.id(("inS", r))

    for r in range(N):
        cnf.append([-inS(r), rep(r, r)])

    if min_size >= 1:
        cnf.extend(CardEnc.atleast([inS(r) for r in range(N)], bound=min_size, vpool=vpool, encoding=EncType.seqcounter))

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
        for r1 in range(N):
            for r2 in range(r1 + 1):
                cnf.append([-r_lo(ti, r1), -r_hi(ti, r2)])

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
        "m": m,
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
    """Enforce guard(r) -> deg_{edgeS}(r) >= k for every canonical root r."""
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


def encode_g2_kcore(m: int, k: int = 4, symbreak: bool = True):
    base = encode_g2_base(m, min_size=k + 1, symbreak=symbreak)
    add_min_deg_guard(base, base["inS"], k=k, tag="kcore")
    return base["cnf"], base["vpool"], base["b_var"]


_WORKER_CLAUSES = None
_WORKER_DEADLINE = None


def _init_cube_worker(clauses, deadline):
    global _WORKER_CLAUSES, _WORKER_DEADLINE
    _WORKER_CLAUSES = clauses
    _WORKER_DEADLINE = deadline


def _solve_cube(assumps: list[int]):
    rem = _WORKER_DEADLINE - time.monotonic()
    if rem <= 0.05:
        return "TIMEOUT", None
    solver = Cadical195(bootstrap_with=_WORKER_CLAUSES)
    timer = threading.Timer(rem, solver.interrupt)
    timer.start()
    res = solver.solve_limited(assumptions=assumps, expect_interrupt=True)
    timer.cancel()
    if res is True:
        model = set(solver.get_model())
        solver.delete()
        return "SAT", model
    solver.delete()
    if res is False:
        return "UNSAT", None
    return "TIMEOUT", None


def solve_instance(m: int, k: int = 4, timeout_s: float = 45.0, symbreak: bool = True, jobs: int = 1, cube_bits: int = 5):
    t0 = time.monotonic()
    cnf, vpool, b_var = encode_g2_kcore(m, k=k, symbreak=symbreak)
    t_enc = time.monotonic() - t0

    if jobs <= 1 or m < 3:
        solver = Cadical195(bootstrap_with=cnf.clauses)
        timer = threading.Timer(timeout_s, solver.interrupt) if timeout_s > 0 else None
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
                raise AssertionError(f"SAT model at m={m}, k={k} FAILED independent verifier!")
            solver.delete()
            return "SAT", t_enc, t_solve, len(cnf.clauses), vpool.top, (M_bits, edges, active)
        solver.delete()
        if res is False:
            return "UNSAT", t_enc, t_solve, len(cnf.clauses), vpool.top, None
        return "TIMEOUT", t_enc, t_solve, len(cnf.clauses), vpool.top, None

    # Parallel cube-and-conquer across matrix bits
    cand_bits = [(E, s) for s in range(1, m) for E in (1, 0, 2, 3)]
    split_vars = [b_var(E, s) for E, s in cand_bits[:cube_bits]]
    cubes: list[list[int]] = []
    for mask in range(1 << len(split_vars)):
        cubes.append([v if ((mask >> i) & 1) else -v for i, v in enumerate(split_vars)])

    t1 = time.monotonic()
    deadline = t1 + timeout_s if timeout_s > 0 else (t1 + 3600.0)
    sat_model = None
    any_timeout = False
    ctx = mp.get_context("fork")
    with ctx.Pool(processes=jobs, initializer=_init_cube_worker, initargs=(cnf.clauses, deadline)) as pool:
        for status, model in pool.imap_unordered(_solve_cube, cubes):
            if status == "SAT":
                sat_model = model
                pool.terminate()
                break
            elif status == "TIMEOUT":
                any_timeout = True
    t_solve = time.monotonic() - t1

    if sat_model is not None:
        M_bits = {(E, s): (b_var(E, s) in sat_model) for E in range(4) for s in range(m)}
        ok, edges, active = verify_model_pure_python(m, k, M_bits)
        if not ok:
            raise AssertionError(f"SAT model at m={m}, k={k} FAILED independent verifier!")
        return "SAT", t_enc, t_solve, len(cnf.clauses), vpool.top, (M_bits, edges, active)
    if any_timeout:
        return "TIMEOUT", t_enc, t_solve, len(cnf.clauses), vpool.top, None
    return "UNSAT", t_enc, t_solve, len(cnf.clauses), vpool.top, None


def self_test() -> None:
    tests = [
        (3, 3, True, 1, "UNSAT"),
        (4, 3, True, 1, "SAT"),
        (4, 3, False, 1, "SAT"),
        (4, 3, True, 4, "SAT"),
        (8, 3, True, 1, "SAT"),
        (8, 4, True, 4, "UNSAT"),
        (4, 4, True, 1, "UNSAT"),
        (5, 4, True, 1, "UNSAT"),
    ]
    for m, k, sb, j, exp in tests:
        status, t_enc, t_solve, nc, nv, extra = solve_instance(m, k=k, timeout_s=30.0, symbreak=sb, jobs=j, cube_bits=4)
        info = f"nodes={len(extra[2])} edges={extra[1]}" if extra else ""
        print(f"[self-test] m={m} k={k} sym={sb} jobs={j}: {status} (vars={nv}, clauses={nc}, enc={t_enc:.3f}s, solve={t_solve:.3f}s) {info}")
        assert status == exp, f"Expected {exp}, got {status}"
    print("All Stage 0A self-tests PASSED.")


def main() -> None:
    ap = argparse.ArgumentParser(description="Stage 0A exact SAT search for k-cores in G_2(M)")
    ap.add_argument("--self-test", action="store_true", help="Run correctness self-tests")
    ap.add_argument("--k", type=int, default=4, help="Core degree to search for (default: 4)")
    ap.add_argument("--m-min", type=int, default=6, help="Minimum word length")
    ap.add_argument("--m-max", type=int, default=14, help="Maximum word length")
    ap.add_argument("--timeout", type=float, default=45.0, help="Per-m SAT timeout in seconds")
    ap.add_argument("--jobs", type=int, default=1, help="Parallel cube-and-conquer workers")
    ap.add_argument("--cube-bits", type=int, default=5, help="Number of cube split bits when jobs > 1")
    ap.add_argument("--no-symbreak", action="store_true", help="Disable {I,T,V,TV} symmetry breaking")
    args = ap.parse_args()

    if args.self_test:
        self_test()
        return

    print(
        f"Stage 0A exact CaDiCaL search: k={args.k}, m={args.m_min}..{args.m_max}, "
        f"timeout={args.timeout}s/m, jobs={args.jobs}, cube_bits={args.cube_bits}, symbreak={not args.no_symbreak}",
        flush=True,
    )
    for m in range(args.m_min, args.m_max + 1):
        status, t_enc, t_solve, nc, nv, extra = solve_instance(
            m,
            k=args.k,
            timeout_s=args.timeout,
            symbreak=not args.no_symbreak,
            jobs=args.jobs,
            cube_bits=args.cube_bits,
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
