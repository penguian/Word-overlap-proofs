#!/usr/bin/env python3
"""
Enumerate diverse tight degree-3 extremal witnesses inside 3-cores of G_2(M)
for `M2` (`max_minDist`) and `M3` (`interior_min_mult`) across m = 5..9.

For each distinct matrix M realized inside a 3-core S where an extremal
vertex C* has deg_S(C*) == 3, inspects:
  - exact G_2(M) witness shifts (Entry, s) for the 3 edges incident to C*,
  - per-entry neighbour counts (XX, XY, YX, YY),
  - whether the 3 neighbours of C* in S form a triangle K_3 (simpliciality).
"""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from pysat.solvers import Cadical195

from stage0a_g2_sat import (
    add_min_deg_guard,
    aligned_slots,
    analyze_matrix_pure_python,
    encode_g2_base,
)
from stage0_peeling_sat import (
    add_comp_dist_vars,
    add_comp_size_vars,
    add_min_rank_opt,
)


def encode_tight_peel(m: int, mode: str):
    """Encode: exists realizable M and 3-core S such that an extremal vertex C* has |N_S(C*)| >= 3 (in fact == 3)."""
    base = encode_g2_base(m, min_size=4, symbreak=True)
    cnf = base["cnf"]
    vpool = base["vpool"]
    inS = base["inS"]
    N = base["N"]

    # Every vertex in S has degree >= 3 in S (S is a 3-core)
    add_min_deg_guard(base, inS, k=3, tag=f"{mode}_c3")

    if mode == "M2_tight":
        D_max, ge_dist = add_comp_dist_vars(base)

        def opt(r: int) -> int:
            return vpool.id(("opt", r))

        if D_max >= 1:
            add_min_rank_opt(
                cnf, vpool, N, inS,
                ge_rank_fn=lambda r, t: -ge_dist[r][D_max - t + 1],
                R_max=D_max,
                opt_fn=opt,
                tag="m2t",
            )
    elif mode == "M3_tight":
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
            tag="m3t_t",
        )

        def opt(r: int) -> int:
            return vpool.id(("opt", r))

        add_min_rank_opt(
            cnf, vpool, N, opt_tier,
            ge_rank_fn=lambda r, t: ge_size[r][t - 1],
            R_max=N - 1,
            opt_fn=opt,
            tag="m3t_s",
        )
    else:
        raise ValueError(mode)

    return base


def inspect_witness(m: int, mode: str, M_bits: dict[tuple[int, int], bool]):
    realizable, comps, members, adj = analyze_matrix_pure_python(m, M_bits)
    assert realizable
    # Peel to exact maximal 3-core
    S = set(adj.keys())
    changed = True
    while changed:
        changed = False
        for v in list(S):
            if sum(1 for u in adj[v] if u in S) < 3:
                S.remove(v)
                changed = True
    if not S:
        return None

    def min_dist(c: int) -> int:
        return min(min(u % m, m - 1 - (u % m)) for u in members[c])

    def is_bdry(c: int) -> bool:
        return any((u % m) in (0, m - 1) for u in members[c])

    if mode == "M2_tight":
        best_d = max(min_dist(c) for c in S)
        pool = [c for c in sorted(S) if min_dist(c) == best_d]
    else:
        has_int = any(not is_bdry(c) for c in S)
        sub = [c for c in sorted(S) if (not is_bdry(c)) == has_int]
        best_m = min(len(members[c]) for c in sub)
        pool = [c for c in sub if len(members[c]) == best_m]

    # Pick extremal vertex with smallest degree >= 3 (typically 3)
    c_star = min(pool, key=lambda c: sum(1 for u in adj[c] if u in S))
    nbrs = sorted(u for u in adj[c_star] if u in S)
    simplicial = len(nbrs) == 3 and all(nbrs[j] in adj[nbrs[i]] for i in range(3) for j in range(i + 1, 3))

    # Map each G2 edge {c_star, nb} to its (Entry, shift) witnesses
    names = ["XX", "XY", "YX", "YY"]
    edge_shifts = {nb: [] for nb in nbrs}
    entry_nbrs = {E: set() for E in range(4)}
    for E in range(4):
        for s in range(m):
            if not M_bits[(E, s)]:
                dis = set()
                for j in range(m - s):
                    u, v = aligned_slots(E, s, j, m)
                    cu, cv = comps[u], comps[v]
                    if cu != cv:
                        dis.add((min(cu, cv), max(cu, cv)))
                if len(dis) == 1:
                    a, b = next(iter(dis))
                    if c_star in (a, b):
                        other = b if a == c_star else a
                        if other in edge_shifts:
                            edge_shifts[other].append(f"{names[E]}[{s}]")
                            entry_nbrs[E].add(other)

    per_entry = tuple(len(entry_nbrs[E]) for E in range(4))
    all_shifts = tuple((nb, tuple(edge_shifts[nb])) for nb in nbrs)
    return {
        "core_size": len(S),
        "c_star": c_star,
        "mult": len(members[c_star]),
        "min_dist": min_dist(c_star),
        "deg": len(nbrs),
        "simplicial": simplicial,
        "per_entry": per_entry,
        "shifts": all_shifts,
        "mat": " ".join(f"{names[E]}={''.join('1' if M_bits[(E, s)] else '0' for s in range(m))}" for E in range(4)),
    }


def analyze_one(task):
    m, mode, max_samples = task
    base = encode_tight_peel(m, mode)
    solver = Cadical195(bootstrap_with=base["cnf"].clauses)
    samples = []
    while len(samples) < max_samples and solver.solve():
        model = set(solver.get_model())
        M_bits = {(E, s): (base["b_var"](E, s) in model) for E in range(4) for s in range(m)}
        info = inspect_witness(m, mode, M_bits)
        if info is not None:
            samples.append(info)
        solver.add_clause([
            -base["b_var"](E, s) if M_bits[(E, s)] else base["b_var"](E, s)
            for E in range(4) for s in range(m)
        ])
    solver.delete()
    return m, mode, samples


def main() -> None:
    ap = argparse.ArgumentParser(description="Analyze tight degree-3 M2 and M3 witnesses")
    ap.add_argument("--m-min", type=int, default=5)
    ap.add_argument("--m-max", type=int, default=9)
    ap.add_argument("--max-samples", type=int, default=12)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()

    tasks = [(m, mode, args.max_samples) for m in range(args.m_min, args.m_max + 1) for mode in ("M2_tight", "M3_tight")]
    res = {}
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for fut in as_completed([ex.submit(analyze_one, t) for t in tasks]):
            m, mode, samples = fut.result()
            res[(m, mode)] = samples

    for mode in ("M2_tight", "M3_tight"):
        print(f"=== {mode} ===")
        for m in range(args.m_min, args.m_max + 1):
            ss = res[(m, mode)]
            if not ss:
                print(f"m={m}: 0 tight 3-core witnesses")
                continue
            max_deg = max(s["deg"] for s in ss)
            simp_cnt = sum(1 for s in ss if s["simplicial"])
            max_per_entry = max(max(s["per_entry"]) for s in ss)
            core_sizes = sorted({s["core_size"] for s in ss})
            print(
                f"m={m}: samples={len(ss):2d}, core_sizes={core_sizes}, "
                f"deg_range={min(s['deg'] for s in ss)}..{max_deg}, "
                f"simplicial={simp_cnt}/{len(ss)}, max_nbrs_single_entry={max_per_entry}"
            )
            non_simp = [s for s in ss if not s["simplicial"]]
            ex_list = non_simp[:2] if non_simp else ss[:2]
            for s in ex_list:
                print(
                    f"   deg={s['deg']} mult={s['mult']} d*={s['min_dist']} simp={s['simplicial']} "
                    f"per_entry={s['per_entry']} shifts={s['shifts']} | {s['mat']}"
                )


if __name__ == "__main__":
    main()
