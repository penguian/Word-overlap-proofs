#!/usr/bin/env python3
"""
Boundary-shell horizon SAT probe for pure wildcard-completion words over {0..q-1, *, ?}.

Tests the exact minDist < d* boundary condition (`du < d* -> W[u] != ?`) under:
  - 1H: singleton `*`, and every position with posDist_own(u) > d* must be `?`.
  - 2H_strict: `*` connected by overlap shifts (no `?` in overlap windows),
    and every non-`?` position reaches the shell {dist <= d*} via overlap edges.
  - 2H_relaxed: same as 2H_strict, except overlap shifts may contain `(?, ?)` pairs.
  - 2H_unconn: same as 2H_relaxed, dropping the `*`-connectivity constraint.

Sanity-checks non-vacuity with block_k=3 (q=4, 2H_relaxed), pushes 1H and 2H_relaxed
(q=4, block_k=4) up to (11,11) and (12,5), tests 2H_unconn ablation, and tests
palette independence at q=5 (block_k=4, 2H_relaxed).
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

from sat_timeout import solve_cadical_with_timeout
from stage4_unequal_len_sat_probes import (
    analyze_unequal_matrix_pure_python,
    unequal_aligned_pos,
    unequal_all_shifts,
    unequal_pos_dist_own,
    unequal_width,
)


def verify_horizon_model(
    mX: int,
    mY: int,
    mode: str,
    q: int,
    block_k: int,
    vals: list[int],
) -> str:
    N = mX + mY
    TARGET = q
    HOLE = q + 1
    SYMS = "0123456789"[:q] + "*?"

    stars = [u for u in range(N) if vals[u] == TARGET]
    assert stars, "No TARGET position!"
    dstar = min(unequal_pos_dist_own(u, mX, mY) for u in stars)

    # Exact boundary constraint: dist < d* cannot be HOLE
    for u in range(N):
        if unequal_pos_dist_own(u, mX, mY) < dstar:
            assert vals[u] != HOLE, f"HOLE inside dist < d* at u={u}"

    if mode == "1H":
        assert len(stars) == 1, f"1H must have 1 TARGET, got {len(stars)}"
        for u in range(N):
            if unequal_pos_dist_own(u, mX, mY) > dstar:
                assert vals[u] == HOLE, f"1H has non-? at dist > d* (u={u})"

    shifts = unequal_all_shifts(mX, mY, include_yx0=False)
    ename = ("XX", "XY", "YX", "YY")

    adj = {u: set() for u in range(N)}
    if mode in ("2H_strict", "2H_relaxed", "2H_unconn"):
        allow_qq = mode in ("2H_relaxed", "2H_unconn")
        for E, s in shifts:
            if mX == mY and E == 1 and s == 0:
                continue
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            ok = True
            for u, v in pairs:
                if not allow_qq and (vals[u] == HOLE or vals[v] == HOLE):
                    ok = False
                    break
                if vals[u] != vals[v]:
                    ok = False
                    break
            if ok:
                for u, v in pairs:
                    if u != v:
                        adj[u].add(v)
                        adj[v].add(u)

        if mode in ("2H_strict", "2H_relaxed"):
            seen_s = {stars[0]}
            st = [stars[0]]
            while st:
                cur = st.pop()
                for nb in adj[cur]:
                    if vals[nb] == TARGET and nb not in seen_s:
                        seen_s.add(nb)
                        st.append(nb)
            assert len(seen_s) == len(stars), "TARGET positions not connected by overlap shifts!"

        shell = {u for u in range(N) if vals[u] != HOLE and unequal_pos_dist_own(u, mX, mY) <= dstar}
        vis = set(shell)
        st = list(shell)
        while st:
            cur = st.pop()
            for nb in adj[cur]:
                if vals[nb] != HOLE and nb not in vis:
                    vis.add(nb)
                    st.append(nb)
        for u in range(N):
            if vals[u] != HOLE:
                assert u in vis, (
                    f"Position u={u} (val={SYMS[vals[u]]}, dist={unequal_pos_dist_own(u, mX, mY)}) "
                    f"unanchored to dist<={dstar}!"
                )

    blk = {}
    for c in range(q):
        hits = []
        for E, s in shifts:
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            ok = True
            has_sc = False
            for u, v in pairs:
                au, av = vals[u], vals[v]
                if au == HOLE or av == HOLE:
                    ok = False
                    break
                if (au == TARGET and av == c) or (av == TARGET and au == c):
                    has_sc = True
                elif au != av:
                    ok = False
                    break
            if ok and has_sc:
                hits.append(f"{ename[E]}({s})")
        if hits:
            blk[c] = hits[0]

    assert len(blk) >= block_k, f"Only {len(blk)} blocked colours < block_k={block_k}"

    wx = "".join(SYMS[vals[i]] for i in range(mX))
    wy = "".join(SYMS[vals[mX + j]] for j in range(mY))

    # Diagnostic against true U_any: unify fm-connected HOLE/TARGET/colour positions, keep remaining ? distinct
    diag = ""
    fm_comp = [-1] * N
    cid = 0
    for u in range(N):
        if fm_comp[u] == -1:
            st = [u]
            fm_comp[u] = cid
            while st:
                cur = st.pop()
                for nb in adj[cur]:
                    if fm_comp[nb] == -1:
                        fm_comp[nb] = cid
                        st.append(nb)
            cid += 1

    word = [
        vals[u] if vals[u] < q else (99 if vals[u] == TARGET else 100 + fm_comp[u])
        for u in range(N)
    ]
    X_w, Y_w = tuple(word[:mX]), tuple(word[mX:])
    if mX == mY and X_w == Y_w:
        diag = " [X==Y]"
    else:
        words = (X_w, Y_w)
        lens = (mX, mY)
        M_bits = {}
        for E in range(4):
            a = 0 if E in (0, 1) else 1
            b = 0 if E in (0, 2) else 1
            mA, mB = lens[a], lens[b]
            for s in range(mA):
                wd = min(mA - s, mB)
                M_bits[(E, s)] = all(words[a][s + j] == words[b][j] for j in range(wd))
        real, comps, members, _, mds, _, _ = analyze_unequal_matrix_pure_python(mX, mY, M_bits)
        assert real
        star_cls = {comps[u] for u in stars}
        if len(star_cls) > 1:
            diag = f" [* in {len(star_cls)} classes]"
        else:
            vstar = next(iter(star_cls))
            non_star = [SYMS[vals[u]] for u in members[vstar] if vals[u] != TARGET]
            if non_star:
                diag = f" [* merged w/ {non_star}]"
            else:
                clashes = []
                for _, us in members.items():
                    cset = {vals[u] for u in us if vals[u] < q}
                    if len(cset) > 1:
                        clashes.append(sorted(cset))
                if clashes:
                    diag = f" [1-bit merges cols {clashes[0]}]"
                else:
                    diag = f" [REAL U_ANY WITNESS! v*={vstar}, d*={mds[vstar]}]"

    blk_str = ",".join(f"{c}:{blk[c]}" for c in sorted(blk))
    return f"W=({wx}, {wy}) d*={dstar} blk=[{blk_str}]{diag}"


def run_horizon_probe(task):
    mX, mY, mode, q, block_k, timeout_s = task
    t0 = time.monotonic()
    N = mX + mY
    TARGET = q
    HOLE = q + 1
    num_syms = q + 2

    vp = IDPool()
    cnf = CNF()

    def val(u: int, a: int) -> int:
        return vp.id(("val", u, a))

    for u in range(N):
        cnf.append([val(u, a) for a in range(num_syms)])
        for a1 in range(num_syms):
            for a2 in range(a1 + 1, num_syms):
                cnf.append([-val(u, a1), -val(u, a2)])

    if mode == "1H":
        cnf.extend(
            CardEnc.equals(
                [val(u, TARGET) for u in range(N)],
                bound=1,
                vpool=vp,
                encoding=EncType.seqcounter,
            )
        )
    else:
        cnf.append([val(u, TARGET) for u in range(N)])

    # star_le[d] <-> (d* <= d), where d* = min{dist(u) : W[u] = *}
    D_max = (max(mX, mY) - 1) // 2
    star_le = {}
    for d in range(D_max + 1):
        sl = vp.id(("sle", d))
        star_le[d] = sl
        us = [val(u, TARGET) for u in range(N) if unequal_pos_dist_own(u, mX, mY) <= d]
        for vu in us:
            cnf.append([-vu, sl])
        cnf.append([-sl] + us)

    # Exact boundary condition: dist(u) < d*  <->  -star_le[dist(u)]  ->  W[u] != ?
    for u in range(N):
        du = unequal_pos_dist_own(u, mX, mY)
        cnf.append([star_le[du], -val(u, HOLE)])

    if mode == "1H":
        for u in range(N):
            du = unequal_pos_dist_own(u, mX, mY)
            if du > 0:
                # dist(u) > d*  <->  star_le[du - 1]  ->  W[u] = ?
                cnf.append([-star_le[du - 1], val(u, HOLE)])

    shifts = unequal_all_shifts(mX, mY, include_yx0=False)

    # *-completion shifts blocking >= block_k out of q colours
    blk = [vp.id(("blk", c)) for c in range(q)]
    for c in range(q):
        wits = []
        for ti, (E, s) in enumerate(shifts):
            w = vp.id(("bw", c, ti))
            wits.append(w)
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            sc_lits = []
            for j, (u, v) in enumerate(pairs):
                cnf.append([-w, -val(u, HOLE)])
                cnf.append([-w, -val(v, HOLE)])
                for a in range(q + 1):
                    for b in range(q + 1):
                        if a != b and {a, b} != {TARGET, c}:
                            cnf.append([-w, -val(u, a), -val(v, b)])
                sc = vp.id(("sc", c, ti, j))
                sc_lits.append(sc)
                cnf.append([-sc, val(u, TARGET), val(v, TARGET)])
                cnf.append([-sc, val(u, c), val(v, c)])
                cnf.append([-sc, -val(u, TARGET), -val(v, TARGET)])
                cnf.append([-sc, -val(u, c), -val(v, c)])
            cnf.append([-w] + sc_lits)
        cnf.append([-blk[c]] + wits)

    if block_k == q:
        for c in range(q):
            cnf.append([blk[c]])
    else:
        cnf.extend(CardEnc.atleast(blk, bound=block_k, vpool=vp, encoding=EncType.seqcounter))

    if mode in ("2H_strict", "2H_relaxed", "2H_unconn"):
        allow_qq = mode in ("2H_relaxed", "2H_unconn")
        fm = []
        for ti, (E, s) in enumerate(shifts):
            f = vp.id(("fm", ti))
            fm.append(f)
            if mX == mY and E == 1 and s == 0:
                cnf.append([-f])
                continue
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            for u, v in pairs:
                if not allow_qq:
                    cnf.append([-f, -val(u, HOLE)])
                    cnf.append([-f, -val(v, HOLE)])
                max_a = num_syms if allow_qq else (q + 1)
                for a in range(max_a):
                    cnf.append([-f, -val(u, a), val(v, a)])
                    cnf.append([-f, val(u, a), -val(v, a)])

        fm_edge = {}
        for u in range(N):
            for w in range(u + 1, N):
                fe = vp.id(("fe", u, w))
                fm_edge[(u, w)] = fe
                trig = []
                for ti, (E, s) in enumerate(shifts):
                    pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
                    if any((a == u and b == w) or (a == w and b == u) for a, b in pairs):
                        trig.append(fm[ti])
                cnf.append([-fe] + trig)

        L_max = N - 1

        if mode in ("2H_strict", "2H_relaxed"):
            # 1) TARGET component connectivity via overlap edges
            root = [vp.id(("rt", u)) for u in range(N)]
            for u in range(N):
                cnf.append([-root[u], val(u, TARGET)])
                for w in range(u):
                    cnf.append([-root[u], -val(w, TARGET)])
            cnf.append(root)

            def slvl(u: int, t: int) -> int:
                return vp.id(("slvl", u, t))

            for u in range(N):
                for t in range(1, L_max + 1):
                    cnf.append([-slvl(u, t), val(u, TARGET)])
                for t in range(2, L_max + 1):
                    cnf.append([-slvl(u, t), slvl(u, t - 1)])
                cnf.append([-root[u], -slvl(u, 1)])
                if u > 0:
                    pls = []
                    for w in range(N):
                        if w == u:
                            continue
                        fe = fm_edge[(min(u, w), max(u, w))]
                        pw = vp.id(("sp", u, w))
                        pls.append(pw)
                        cnf.append([-pw, fe])
                        cnf.append([-pw, val(w, TARGET)])
                        cnf.append([-pw, -root[u]])
                        cnf.append([-pw, slvl(u, 1)])
                        for t in range(1, L_max):
                            cnf.append([-pw, -slvl(w, t), slvl(u, t + 1)])
                        cnf.append([-pw, -slvl(w, L_max)])
                    cnf.append([-val(u, TARGET), root[u]] + pls)

        # 2) Boundary shell reachability: every non-? position reaches shell {dist <= d* and non-?} via fm_edge
        anchor = [vp.id(("anc", u)) for u in range(N)]
        for u in range(N):
            du = unequal_pos_dist_own(u, mX, mY)
            cnf.append([-anchor[u], -val(u, HOLE)])
            if du == 0:
                cnf.append([val(u, HOLE), anchor[u]])
            else:
                cnf.append([-anchor[u], -star_le[du - 1]])
                cnf.append([star_le[du - 1], val(u, HOLE), anchor[u]])

        def vlvl(u: int, t: int) -> int:
            return vp.id(("vlvl", u, t))

        for u in range(N):
            for t in range(1, L_max + 1):
                cnf.append([-vlvl(u, t), -val(u, HOLE)])
            for t in range(2, L_max + 1):
                cnf.append([-vlvl(u, t), vlvl(u, t - 1)])
            cnf.append([-anchor[u], -vlvl(u, 1)])
            pls = []
            for w in range(N):
                if w == u:
                    continue
                fe = fm_edge[(min(u, w), max(u, w))]
                pw = vp.id(("vp", u, w))
                pls.append(pw)
                cnf.append([-pw, fe])
                cnf.append([-pw, -val(w, HOLE)])
                cnf.append([-pw, -anchor[u]])
                cnf.append([-pw, vlvl(u, 1)])
                for t in range(1, L_max):
                    cnf.append([-pw, -vlvl(w, t), vlvl(u, t + 1)])
                cnf.append([-pw, -vlvl(w, L_max)])
            cnf.append([val(u, HOLE), anchor[u]] + pls)

    res, raw_mdl = solve_cadical_with_timeout(cnf.clauses, timeout_s=timeout_s)
    dt = time.monotonic() - t0
    info = ""
    if res is True and raw_mdl is not None:
        mdl = set(raw_mdl)
        vals = [[a for a in range(num_syms) if val(u, a) in mdl][0] for u in range(N)]
        info = verify_horizon_model(mX, mY, mode, q, block_k, vals)
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return (mX, mY, mode, q, block_k, st, dt, info)


def run_batch(ex: ThreadPoolExecutor, tasks: list[tuple]) -> dict:
    res = {}
    for fut in as_completed([ex.submit(run_horizon_probe, t) for t in tasks]):
        mX, mY, md, q, bk, st, dt, info = fut.result()
        res[(mX, mY, md, q, bk)] = (st, dt, info)
    return res


def main() -> None:
    shapes_sanity = [(4, 4), (5, 3), (6, 4), (8, 8), (9, 5)]
    shapes_push = [
        (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11),
        (5, 3), (6, 3), (6, 4), (7, 3), (7, 4), (7, 5), (8, 3), (8, 4), (8, 5),
        (9, 4), (9, 5), (10, 4), (10, 5), (10, 6), (11, 4), (11, 5), (12, 4), (12, 5),
    ]
    shapes_unconn = [
        (4, 4), (5, 5), (6, 6), (7, 7), (8, 8),
        (5, 3), (6, 4), (7, 4), (7, 5), (8, 4), (8, 5), (9, 5),
    ]
    shapes_q5 = [
        (5, 5), (6, 6), (7, 7), (8, 8),
        (6, 4), (7, 4), (7, 5), (8, 4), (8, 5), (9, 5),
    ]

    with ThreadPoolExecutor(max_workers=6) as ex:
        # Sanity check: block_k = 3, q = 4, 2H_relaxed
        r0 = run_batch(ex, [(mX, mY, "2H_relaxed", 4, 3, 30.0) for mX, mY in shapes_sanity])
        print("=== Sanity Check: 2H_relaxed (q=4, block_k=3) ===")
        for mX, mY in shapes_sanity:
            st, dt, info = r0[(mX, mY, "2H_relaxed", 4, 3)]
            print(f" ({mX:2d},{mY:2d}) | {st:7s} {dt:5.2f}s | {info}", flush=True)

        # Suite 1: Fixed 1H & 2H_relaxed (q=4, block_k=4) pushed to (11,11) & (12,5)
        r1 = run_batch(
            ex,
            [(mX, mY, md, 4, 4, 45.0) for mX, mY in shapes_push for md in ("1H", "2H_relaxed")],
        )
        print("\n=== Suite 1: Fixed du < d* Horizon (q=4, block_k=4) ===")
        print(" (mX,mY) |   1H (single *) |  2H_relaxed")
        print("-" * 46)
        for mX, mY in shapes_push:
            s1, d1, i1 = r1[(mX, mY, "1H", 4, 4)]
            s2, d2, i2 = r1[(mX, mY, "2H_relaxed", 4, 4)]
            print(f" ({mX:2d},{mY:2d}) | {s1:7s} {d1:5.2f}s | {s2:7s} {d2:5.2f}s")
            if s1 == "SAT":
                print(f"    [1H] {i1}")
            if s2 == "SAT":
                print(f"    [2H_relaxed] {i2}")

        # Suite 2: 2H_unconn ablation (q=4, block_k=4)
        r2 = run_batch(ex, [(mX, mY, "2H_unconn", 4, 4, 30.0) for mX, mY in shapes_unconn])
        print("\n=== Suite 2: Ablation 2H_unconn (drop *-connectivity, q=4, block_k=4) ===")
        for mX, mY in shapes_unconn:
            st, dt, info = r2[(mX, mY, "2H_unconn", 4, 4)]
            print(f" ({mX:2d},{mY:2d}) | {st:7s} {dt:5.2f}s" + (f" | {info}" if st == "SAT" else ""))

        # Suite 3: Palette independence (q=5, block_k=4, 2H_relaxed)
        r3 = run_batch(ex, [(mX, mY, "2H_relaxed", 5, 4, 35.0) for mX, mY in shapes_q5])
        print("\n=== Suite 3: Palette Independence (q=5, block_k=4, 2H_relaxed) ===")
        for mX, mY in shapes_q5:
            st, dt, info = r3[(mX, mY, "2H_relaxed", 5, 4)]
            print(f" ({mX:2d},{mY:2d}) | {st:7s} {dt:5.2f}s" + (f" | {info}" if st == "SAT" else ""))


if __name__ == "__main__":
    main()
