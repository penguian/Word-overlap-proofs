#!/usr/bin/env python3
"""
Step 1 of `docs/CLOSURE_PLAN.md`: Decisive SAT probes before formalizing `g2_three_degenerate`
and `pair_saturation_q4`.

Runs three suites in parallel via PySAT/CaDiCaL:
  1. Probe 1A: Semantic (arbitrary equivalence relation) 1-word `minDist_w` bound
     for m = 3..15 (plus RGS equality =2 template census at m = 6, 7).
  2. Probe 1B: Extended 2-word per-entry conservation laws (`XX>=3`, `XY>=3`,
     `XX+YY>=3`, `XY+YX>=3`, `all4_distinct`) at m = 10..11.
  3. Probe 1C: Universal 1-step reverse-`M2` 4-colour extendability (`U_any` and
     `U_root`) for m = 5..11.
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

from stage0a_g2_sat import aligned_slots, encode_g2_base
from stage0_peeling_sat import add_comp_dist_vars
from stage2_unsat_cores import add_per_entry_g2_to_vstar, verify_conservation_model


def run_probe_1a(m: int, timeout_s: float = 60.0):
    t0 = time.monotonic()
    vp = IDPool()
    cnf = CNF()

    def rep(i: int, r: int) -> int:
        return vp.id(("rep", i, r))

    def same(i: int, j: int) -> int:
        return vp.id(("same", min(i, j), max(i, j)))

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

    D = (m - 1) // 2

    def le_d(r: int, d: int) -> int:
        return vp.id(("led", r, d))

    for r in range(m):
        for d in range(D + 1):
            lits = [rep(i, r) for i in range(r, m) if min(i, m - 1 - i) <= d]
            ld = le_d(r, d)
            for lt in lits:
                cnf.append([-lt, ld])
            cnf.append([-ld] + lits)

    pickV = [vp.id(("pv", r)) for r in range(m)]
    cnf.append(pickV)
    for r in range(m):
        cnf.append([-pickV[r], rep(r, r)])
        for r2 in range(r + 1, m):
            cnf.append([-pickV[r], -pickV[r2]])

    nbr = [vp.id(("nbr", r)) for r in range(m)]
    for r in range(m):
        cnf.append([-nbr[r], rep(r, r)])
        cnf.append([-nbr[r], -pickV[r]])
        for d in range(D):
            for rv in range(m):
                if rv != r:
                    cnf.append([-nbr[r], -pickV[rv], -le_d(rv, d), le_d(r, d)])
        sws = []
        for s in range(1, m):
            sw = vp.id(("sw", r, s))
            sws.append(sw)
            cnf.append([-sw] + [-same(s + j, j) for j in range(m - s)])
            for j in range(m - s):
                for p in (s + j, j):
                    inE = vp.id(("inE", r, s, p))
                    for q in range(p + 1):
                        if q != r:
                            cnf.append([-inE, -rep(p, q), pickV[q]])
                cnf.append([-sw, same(s + j, j), vp.id(("inE", r, s, s + j))])
                cnf.append([-sw, same(s + j, j), vp.id(("inE", r, s, j))])
        cnf.append([-nbr[r]] + sws)

    cnf.extend(CardEnc.atleast(nbr, bound=3, vpool=vp, encoding=EncType.seqcounter))
    slv = Cadical195(bootstrap_with=cnf.clauses)
    timer = threading.Timer(timeout_s, slv.interrupt)
    timer.start()
    res = slv.solve_limited(expect_interrupt=True)
    timer.cancel()
    dt = time.monotonic() - t0
    info = ""
    if res is True:
        mdl = set(slv.get_model())
        w = [[r for r in range(i + 1) if rep(i, r) in mdl][0] for i in range(m)]
        rv = [r for r in range(m) if pickV[r] in mdl][0]
        nbs = [r for r in range(m) if nbr[r] in mdl]
        info = f"w={w} v*={rv} nbrs={nbs}"
    slv.delete()
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return m, st, dt, info


def semantic_1word_census(m: int):
    """Enumerate all RGS words of length m achieving semantic 1-word M2 degree == 2."""
    cur = [0] * m
    total_rgs = 0
    hit_words = 0
    pattern_counts: Counter[tuple[int, tuple[int, ...], tuple[int, ...]]] = Counter()
    examples = []

    def gen(pos: int, k: int) -> None:
        nonlocal total_rgs, hit_words
        if pos == m:
            total_rgs += 1
            md = [m] * k
            for i, c in enumerate(cur):
                d = min(i, m - 1 - i)
                if d < md[c]:
                    md[c] = d
            adj_shifts: dict[tuple[int, int], list[int]] = {}
            for s in range(1, m):
                dis = set()
                for j in range(m - s):
                    a, b = cur[s + j], cur[j]
                    if a != b:
                        dis.add((min(a, b), max(a, b)))
                        if len(dis) > 1:
                            break
                if len(dis) == 1:
                    adj_shifts.setdefault(next(iter(dis)), []).append(s)
            adj = [set() for _ in range(k)]
            for a, b in adj_shifts:
                adj[a].add(b)
                adj[b].add(a)
            word_hit = False
            for c in range(k):
                nbs = sorted(u for u in adj[c] if md[u] <= md[c])
                if len(nbs) >= 2:
                    word_hit = True
                    n_mds = tuple(sorted(md[u] for u in nbs))
                    min_sh = tuple(sorted(min(adj_shifts[(min(c, u), max(c, u))]) for u in nbs))
                    pattern_counts[(md[c], n_mds, min_sh)] += 1
                    if len(examples) < 3:
                        examples.append((tuple(cur), c, md[c], nbs, min_sh))
            if word_hit:
                hit_words += 1
            return
        for c in range(k + 1):
            cur[pos] = c
            gen(pos + 1, max(k, c + 1))

    gen(0, 0)
    return total_rgs, hit_words, pattern_counts.most_common(5), examples


def run_probe_1b(task):
    m, query, timeout_s = task
    t0 = time.monotonic()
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

    if query == "XX>=3":
        cnf.extend(CardEnc.atleast([nbrE[(0, r)] for r in range(N)], bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XY>=3":
        cnf.extend(CardEnc.atleast([nbrE[(1, r)] for r in range(N)], bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XX+YY>=3":
        cnf.extend(CardEnc.atleast([union_var((0, 3), r) for r in range(N)], bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "XY+YX>=3":
        cnf.extend(CardEnc.atleast([union_var((1, 2), r) for r in range(N)], bound=3, vpool=vpool, encoding=EncType.seqcounter))
    elif query == "all4_distinct":
        slots = [[vpool.id(("a4", E, r)) for r in range(N)] for E in range(4)]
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
        M_bits = {(E, s): (base["b_var"](E, s) in mdl) for E in range(4) for s in range(m)}
        ok, info = verify_conservation_model(m, query, M_bits)
        assert ok, f"Verifier failed for ({query}, m={m}): {info}"
    slv.delete()
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return m, query, st, dt, info


def run_probe_1c(task):
    m, mode, timeout_s = task
    t0 = time.monotonic()
    base = encode_g2_base(m, min_size=1, symbreak=True)
    cnf = base["cnf"]
    vp = base["vpool"]
    N = base["N"]
    b_var = base["b_var"]
    rep = base["rep"]
    same = base["same"]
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
                if mode == "U_root":
                    if r > rv:
                        for d in range(D_max + 1):
                            cond = [-pickV[rv], -inP[r]]
                            if d > 0:
                                cond.append(-ge_dist[rv][d])
                            if d < D_max:
                                cond.append(ge_dist[rv][d + 1])
                            if d == 0:
                                cnf.append(cond)
                            else:
                                cnf.append(cond + [-ge_dist[r][d]])
                    else:
                        gt_lits = []
                        for d in range(1, D_max + 1):
                            gtd = vp.id(("gtd", r, rv, d))
                            cnf.append([-gtd, ge_dist[r][d]])
                            cnf.append([-gtd, -ge_dist[rv][d]])
                            gt_lits.append(gtd)
                        cnf.append([-pickV[rv], -rep(r, r), inP[r]] + gt_lits)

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

    shifts = [(1, 0)] + [(E, s) for E in range(4) for s in range(1, m)]
    for ti, (E, s) in enumerate(shifts):
        pairs = [aligned_slots(E, s, j, m) for j in range(m - s)]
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
        guard = [-suppP] if (E == 1 and s == 0) else [b_var(E, s), -suppP]
        cnf.append(guard + diff_lits)

    sInPV = [vp.id(("sPV", u)) for u in range(N)]
    for u in range(N):
        cnf.append([-sInP[u], sInPV[u]])
        cnf.append([-sIsV[u], sInPV[u]])
        cnf.append([-sInPV[u], sInP[u], sIsV[u]])

    for cv in range(4):
        blk_shifts = []
        for ti, (E, s) in enumerate(shifts):
            pairs = [aligned_slots(E, s, j, m) for j in range(m - s)]
            slots_t = sorted({x for p in pairs for x in p})
            bs = vp.id(("blk", cv, ti))
            blk_shifts.append(bs)
            if not (E == 1 and s == 0):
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
        M_bits = {(E, s): (b_var(E, s) in mdl) for E in range(4) for s in range(m)}
        vstar = [r for r in range(N) if pickV[r] in mdl][0]
        P = [r for r in range(N) if inP[r] in mdl]
        pcols = {r: [c for c in range(4) if col(r, c) in mdl][0] for r in P}
        mat = ["".join("1" if M_bits[(E, s)] else "0" for s in range(m)) for E in range(4)]
        info = f"v*={vstar} P={P} pcols={pcols} M={mat}"
    slv.delete()
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return m, mode, st, dt, info


def main() -> None:
    print("=== Probe 1A: Semantic 1-word minDist_w >= 3 SAT (m = 3..15) ===", flush=True)
    with ProcessPoolExecutor(max_workers=6) as ex:
        res_1a = list(ex.map(run_probe_1a, range(3, 16)))
    for m, st, dt, info in res_1a:
        print(f"  m={m:2d}: {st:7s} ({dt:5.2f}s) {info}")

    print("\n=== Probe 1A Census: RGS words reaching semantic degree == 2 ===", flush=True)
    for m in (6, 7):
        tot, hits, top, exs = semantic_1word_census(m)
        print(f"  m={m}: {hits}/{tot} RGS words reach deg=2; top (d*, nbr_mds, shifts)={top}")
        for ex in exs:
            print(f"    ex w={ex[0]} c={ex[1]}(d*={ex[2]}) nbrs={ex[3]} min_shifts={ex[4]}")

    print("\n=== Probe 1B: Extended 2-word conservation laws (m = 10..11, Cadical195) ===", flush=True)
    queries_1b = ["XX>=3", "XY>=3", "XX+YY>=3", "XY+YX>=3", "all4_distinct"]
    tasks_1b = [(m, q, 90.0) for m in (10, 11) for q in queries_1b]
    res_1b = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_probe_1b, t) for t in tasks_1b]):
            m, q, st, dt, info = fut.result()
            res_1b[(m, q)] = (st, dt, info)
    hdr = "  m | " + " | ".join(f"{q:^14s}" for q in queries_1b)
    print(hdr)
    print("-" * len(hdr))
    for m in (10, 11):
        cells = [f"{res_1b[(m, q)][0]:7s} {res_1b[(m, q)][1]:5.2f}s" for q in queries_1b]
        print(f"{m:3d} | " + " | ".join(cells))
        for q in queries_1b:
            if res_1b[(m, q)][0] == "SAT":
                print(f"    SAT WITNESS ({m}, {q}): {res_1b[(m, q)][2]}")

    print("\n=== Probe 1C: Universal 1-step reverse-M2 4-colour extendability (m = 5..11) ===", flush=True)
    tasks_1c = [(m, mode, 90.0) for m in range(5, 12) for mode in ("U_any", "U_root")]
    res_1c = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_probe_1c, t) for t in tasks_1c]):
            m, mode, st, dt, info = fut.result()
            res_1c[(m, mode)] = (st, dt, info)
    print("  m |    U_any (all ties)    |   U_root (r < v* ties)")
    print("-" * 55)
    for m in range(5, 12):
        s1, d1, i1 = res_1c[(m, "U_any")]
        s2, d2, i2 = res_1c[(m, "U_root")]
        print(f"{m:3d} | {s1:7s} ({d1:6.2f}s)      | {s2:7s} ({d2:6.2f}s)")
        if i1:
            print(f"    U_any SAT witness m={m}: {i1}")
        if i2:
            print(f"    U_root SAT witness m={m}: {i2}")


if __name__ == "__main__":
    main()
