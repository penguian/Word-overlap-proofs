#!/usr/bin/env python3
"""
Microscope on why unified `U_any` (`eff_total <= 3`) stays UNSAT across both
square and unequal-length word pairs:

  - Experiment A (Pure Wildcard-Completion Hierarchy, Levels 0, 1, 2):
    Searches over partially coloured words W over {0, 1, 2, 3, *, ?} where
    every position with posDist_own < minDist(*) is coloured (no `?`), and
    four shifts block all 4 colours at `*` by becoming overlaps under `* -> c`:
      * Level 0: unconstrained `*` (any >= 1 positions)
      * Level 1: singleton `*` (exactly 1 position)
      * Level 2: all `*` positions form one connected component under overlap shifts
  - Experiment B (Row/Column & v*-Location Anatomy under U_any, q = 4):
    Tests `eff_all4_distinct` on square, plus `XX+XY>=3`, `YX+YY>=3`, `XX+YX>=3`,
    `XY+YY>=3`, and whether `eff_total>=3` can occur when `v*` sits purely in X,
    purely in Y, or across both X and Y.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

from sat_timeout import solve_cadical_with_timeout
from stage4_unequal_len_sat_probes import (
    add_unequal_comp_dist_vars,
    analyze_unequal_matrix_pure_python,
    encode_unequal_g2_base,
    extract_mbits,
    unequal_aligned_pos,
    unequal_all_shifts,
    unequal_pos_dist_own,
    unequal_width,
)
from stage5_unequal_len_deep_probes import verify_unequal_uany_model


TARGET = 4
HOLE = 5
SYMS = "0123*?"


# -------------------- Experiment A: Wildcard-Completion Hierarchy --------------------
def _verify_wildcard_model(mX: int, mY: int, level: int, vals: list[int]) -> tuple[str, str]:
    N = mX + mY
    stars = [u for u in range(N) if vals[u] == TARGET]
    assert stars, "No TARGET position!"
    dstar = min(unequal_pos_dist_own(u, mX, mY) for u in stars)
    for u in range(N):
        if unequal_pos_dist_own(u, mX, mY) < dstar:
            assert vals[u] != HOLE, f"HOLE at dist < d* (u={u})"
    if level == 1:
        assert len(stars) == 1, f"Level 1 has {len(stars)} stars!"

    shifts = unequal_all_shifts(mX, mY, include_yx0=False)
    ename = ("XX", "XY", "YX", "YY")

    if level == 2 and len(stars) > 1:
        star_adj = {u: set() for u in stars}
        for E, s in shifts:
            w = unequal_width(E, s, mX, mY)
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(w)]
            if all(vals[u] != HOLE and vals[v] != HOLE and vals[u] == vals[v] for u, v in pairs):
                for u, v in pairs:
                    if vals[u] == TARGET and u != v:
                        star_adj[u].add(v)
                        star_adj[v].add(u)
        seen = {stars[0]}
        stack = [stars[0]]
        while stack:
            cur = stack.pop()
            for nb in star_adj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        assert len(seen) == len(stars), f"Level 2 stars disconnected: {seen} vs {stars}"

    blk = {}
    for c in range(4):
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
                if au == TARGET and av == c or av == TARGET and au == c:
                    has_sc = True
                elif au != av:
                    ok = False
                    break
            if ok and has_sc:
                hits.append(f"{ename[E]}({s})")
        assert hits, f"Colour {c} not blocked!"
        blk[c] = hits[0]

    wx = "".join(SYMS[vals[i]] for i in range(mX))
    wy = "".join(SYMS[vals[mX + j]] for j in range(mY))

    # Bonus diagnostic: check if assigning distinct fresh symbols to `?` and TARGET
    # makes a realizable U_any counterexample or why it fails U_any!
    diag = ""
    if level in (1, 2):
        word = [vals[u] if vals[u] < 4 else (99 if vals[u] == TARGET else 100 + u) for u in range(N)]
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
            star_classes = {comps[u] for u in stars}
            if len(star_classes) > 1:
                diag = f" [stars in {len(star_classes)} diff classes]"
            else:
                vstar = next(iter(star_classes))
                # Check if any non-star position landed inside vstar!
                non_star_in_v = [SYMS[vals[u]] for u in members[vstar] if vals[u] != TARGET]
                if non_star_in_v:
                    diag = f" [* merged with {non_star_in_v}]"
                else:
                    # Check if two different-valued non-star positions landed in the same class!
                    clashes = []
                    for cl, us in members.items():
                        cset = {vals[u] for u in us if vals[u] < 4}
                        if len(cset) > 1:
                            clashes.append((cl, sorted(cset)))
                    if clashes:
                        diag = f" [1-bit merges diff colours {clashes[0]}]"
                    else:
                        diag = f" [GENUINE U_any COUNTEREXAMPLE?! v*={vstar}, d*={mds[vstar]}]"

    return f"W=({wx}, {wy}) d*={dstar} blk=[{','.join(f'{c}:{blk[c]}' for c in range(4))}]", diag


def run_wildcard_probe(task):
    mX, mY, level, timeout_s = task
    t0 = time.monotonic()
    N = mX + mY
    vp = IDPool()
    cnf = CNF()

    def val(u: int, a: int) -> int:
        return vp.id(("val", u, a))

    for u in range(N):
        cnf.append([val(u, a) for a in range(6)])
        for a1 in range(6):
            for a2 in range(a1 + 1, 6):
                cnf.append([-val(u, a1), -val(u, a2)])

    # At least one TARGET; for Level 1, exactly one TARGET
    if level == 1:
        cnf.extend(CardEnc.equals([val(u, TARGET) for u in range(N)], bound=1, vpool=vp, encoding=EncType.seqcounter))
    else:
        cnf.append([val(u, TARGET) for u in range(N)])

    # d* = min { posDist_own(u) : val(u, TARGET) }
    D_max = (mX - 1) // 2
    # star_le[d] <-> exists u with dist(u) <= d and val(u, TARGET)
    star_le = {}
    for d in range(D_max + 1):
        sl = vp.id(("sle", d))
        star_le[d] = sl
        us = [val(u, TARGET) for u in range(N) if unequal_pos_dist_own(u, mX, mY) <= d]
        for vu in us:
            cnf.append([-vu, sl])
        cnf.append([-sl] + us)

    # Every u with dist(u) < d* (i.e. not star_le[dist(u)]) cannot be HOLE
    for u in range(N):
        du = unequal_pos_dist_own(u, mX, mY)
        if du > 0:
            cnf.append([star_le[du - 1], -val(u, HOLE)])

    shifts = unequal_all_shifts(mX, mY, include_yx0=False)
    if mX == mY:
        # In square case, X and Y cannot be identically equal, which is automatically prevented
        # if X != Y; ensure (1, 0) isn't trivially all-match on non-? if X==Y? Wait: X != Y in M
        # means at least one j in 0..m-1 has (W_X[j], W_Y[j]) not identical, or in level 2 let's
        # check whether (1, 0) overlap makes X=Y identically! Better forbid (1, 0) overlap on level 2 when mX==mY!
        pass

    # For each c in 0..3, some shift (E, s) becomes an overlap under TARGET -> c with >=1 (TARGET, c)/(c, TARGET)
    for c in range(4):
        wits = []
        for ti, (E, s) in enumerate(shifts):
            w = vp.id(("bw", c, ti))
            wits.append(w)
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            sc_lits = []
            for j, (u, v) in enumerate(pairs):
                cnf.append([-w, -val(u, HOLE)])
                cnf.append([-w, -val(v, HOLE)])
                # Allowed pairs (au, av) under * -> c: equal pairs, (*, c), (c, *)
                for a in range(5):
                    for b in range(5):
                        if a == b:
                            continue
                        if {a, b} == {TARGET, c}:
                            continue
                        cnf.append([-w, -val(u, a), -val(v, b)])
                sc = vp.id(("sc", c, ti, j))
                sc_lits.append(sc)
                # sc -> (u=*, v=c) \/ (u=c, v=*)
                # Encode sc -> (u=* \/ v=*) AND sc -> (u=c \/ v=c) AND sc -> (u!=v) (via above: a!=b, {a,b}!={*,c})
                cnf.append([-sc, val(u, TARGET), val(v, TARGET)])
                cnf.append([-sc, val(u, c), val(v, c)])
                cnf.append([-sc, -val(u, TARGET), -val(v, TARGET)])
                cnf.append([-sc, -val(u, c), -val(v, c)])
            cnf.append([-w] + sc_lits)
        cnf.append(wits)

    # Level 2: all TARGET positions form a single connected component under overlap shifts
    if level == 2:
        fm = []
        for ti, (E, s) in enumerate(shifts):
            f = vp.id(("fm", ti))
            fm.append(f)
            if mX == mY and E == 1 and s == 0:
                cnf.append([-f])
                continue
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            for u, v in pairs:
                cnf.append([-f, -val(u, HOLE)])
                cnf.append([-f, -val(v, HOLE)])
                for a in range(5):
                    cnf.append([-f, -val(u, a), val(v, a)])
                    cnf.append([-f, val(u, a), -val(v, a)])

        # Smallest-index TARGET is root
        root = [vp.id(("rt", u)) for u in range(N)]
        for u in range(N):
            cnf.append([-root[u], val(u, TARGET)])
            for w in range(u):
                cnf.append([-root[u], -val(w, TARGET)])
        # At least one root (in fact unique smallest TARGET)
        cnf.append(root)

        # Pairwise star-edge between u != w via some overlap shift
        star_edge = {}
        for u in range(N):
            for w in range(u + 1, N):
                se = vp.id(("se", u, w))
                star_edge[(u, w)] = se
                cnf.append([-se, val(u, TARGET)])
                cnf.append([-se, val(w, TARGET)])
                trig = []
                for ti, (E, s) in enumerate(shifts):
                    pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
                    if any((a == u and b == w) or (a == w and b == u) for a, b in pairs):
                        trig.append(fm[ti])
                cnf.append([-se] + trig)

        L_max = N - 1

        def lvl(u: int, t: int) -> int:
            return vp.id(("slvl", u, t))

        for u in range(N):
            for t in range(1, L_max + 1):
                cnf.append([-lvl(u, t), val(u, TARGET)])
            for t in range(2, L_max + 1):
                cnf.append([-lvl(u, t), lvl(u, t - 1)])
            cnf.append([-root[u], -lvl(u, 1)])
            if u > 0:
                pls = []
                for w in range(N):
                    if w == u:
                        continue
                    se = star_edge[(min(u, w), max(u, w))]
                    pw = vp.id(("sp", u, w))
                    pls.append(pw)
                    cnf.append([-pw, se])
                    cnf.append([-pw, -root[u]])
                    cnf.append([-pw, lvl(u, 1)])
                    for t in range(1, L_max):
                        cnf.append([-pw, -lvl(w, t), lvl(u, t + 1)])
                    cnf.append([-pw, -lvl(w, L_max)])
                cnf.append([-val(u, TARGET), root[u]] + pls)

    res, raw_mdl = solve_cadical_with_timeout(cnf.clauses, timeout_s=timeout_s)
    dt = time.monotonic() - t0
    info, diag = "", ""
    if res is True and raw_mdl is not None:
        mdl = set(raw_mdl)
        vals = [[a for a in range(6) if val(u, a) in mdl][0] for u in range(N)]
        info, diag = _verify_wildcard_model(mX, mY, level, vals)
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return ("WILD", mX, mY, level, st, dt, info + diag)


# -------------------- Experiment B: Row/Col & Location Anatomy (q = 4) --------------------
def run_uany_anatomy(task):
    mX, mY, query, timeout_s = task
    t0 = time.monotonic()
    q = 4
    base = encode_unequal_g2_base(mX, mY, min_size=1)
    cnf, vp, N = base["cnf"], base["vpool"], base["N"]
    b_var, rep, same = base["b_var"], base["rep"], base["same"]
    if mX == mY:
        cnf.append([-b_var(1, 0)])
    D_max, ge_dist = add_unequal_comp_dist_vars(base)

    pickV = [vp.id(("pv", r)) for r in range(N)]
    cnf.append(pickV)
    for r in range(N):
        cnf.append([-pickV[r], rep(r, r)])
        for r2 in range(r + 1, N):
            cnf.append([-pickV[r], -pickV[r2]])

    # Optional location restriction on v* (`inX`, `inY`)
    inX = [vp.id(("inX", r)) for r in range(N)]
    inY = [vp.id(("inY", r)) for r in range(N)]
    for r in range(N):
        ux = [rep(i, r) for i in range(mX) if i >= r]
        uy = [rep(mX + j, r) for j in range(mY) if mX + j >= r]
        for lit in ux:
            cnf.append([-lit, inX[r]])
        cnf.append([-inX[r]] + ux)
        for lit in uy:
            cnf.append([-lit, inY[r]])
        cnf.append([-inY[r]] + uy)

    if query.startswith("Xonly_"):
        for r in range(N):
            cnf.append([-pickV[r], inX[r]])
            cnf.append([-pickV[r], -inY[r]])
    elif query.startswith("Yonly_"):
        for r in range(N):
            cnf.append([-pickV[r], -inX[r]])
            cnf.append([-pickV[r], inY[r]])
    elif query.startswith("both_"):
        for r in range(N):
            cnf.append([-pickV[r], inX[r]])
            cnf.append([-pickV[r], inY[r]])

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
        cnf.append([col(u, c) for c in range(q)])
        for c1 in range(q):
            for c2 in range(c1 + 1, q):
                cnf.append([-col(u, c1), -col(u, c2)])
    for u in range(N):
        for v in range(u + 1, N):
            for c in range(q):
                cnf.append([-same(u, v), -col(u, c), col(v, c)])
                cnf.append([-same(u, v), col(u, c), -col(v, c)])
    cnf.append([col(0, 0)])

    sInP = [vp.id(("sP", u)) for u in range(N)]
    sIsV = [vp.id(("sV", u)) for u in range(N)]
    sInPV = [vp.id(("sPV", u)) for u in range(N)]
    for u in range(N):
        for r in range(u + 1):
            cnf.append([-rep(u, r), -inP[r], sInP[u]])
            cnf.append([-rep(u, r), inP[r], -sInP[u]])
            cnf.append([-rep(u, r), -pickV[r], sIsV[u]])
            cnf.append([-rep(u, r), pickV[r], -sIsV[u]])
        cnf.append([-sInP[u], sInPV[u]])
        cnf.append([-sIsV[u], sInPV[u]])
        cnf.append([-sInPV[u], sInP[u], sIsV[u]])

    all_shifts = unequal_all_shifts(mX, mY, include_yx0=False)
    for ti, (E, s) in enumerate(all_shifts):
        pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
        pos_t = sorted({x for p in pairs for x in p})
        suppP = vp.id(("suppP", ti))
        cnf.append([-sInP[u] for u in pos_t] + [suppP])
        for u in pos_t:
            cnf.append([-suppP, sInP[u]])
        dfs = []
        for j, (u, v) in enumerate(pairs):
            df = vp.id(("dfP", ti, j))
            for c in range(q):
                cnf.append([-df, -col(u, c), -col(v, c)])
            dfs.append(df)
        cnf.append([b_var(E, s), -suppP] + dfs)

    shifts_by_E = {
        0: [(0, s) for s in range(1, mX)],
        1: [(1, s) for s in range(0, mX)],
        2: [(2, s) for s in range(0, mY)],
        3: [(3, s) for s in range(1, mY)],
    }

    blkE = {(E, c): vp.id(("blkE", E, c)) for E in range(4) for c in range(q)}
    for E in range(4):
        for cv in range(q):
            bss = []
            for si, (ent, s) in enumerate(shifts_by_E[E]):
                pairs = [unequal_aligned_pos(ent, s, j, mX, mY) for j in range(unequal_width(ent, s, mX, mY))]
                pos_t = sorted({x for p in pairs for x in p})
                bs = vp.id(("bs", E, cv, si))
                bss.append(bs)
                b_ref = b_var(1, 0) if (ent == 2 and s == 0) else b_var(ent, s)
                cnf.append([-bs, -b_ref])
                for u in pos_t:
                    cnf.append([-bs, sInPV[u]])
                for u, v in pairs:
                    cnf.append([-bs, -sIsV[u], -sInP[v], col(v, cv)])
                    cnf.append([-bs, -sInP[u], -sIsV[v], col(u, cv)])
                    for k in range(q):
                        cnf.append([-bs, -sInP[u], -sInP[v], -col(u, k), col(v, k)])
            cnf.append([-blkE[(E, cv)]] + bss)

    def union_col(entries: tuple[int, ...], cv: int) -> int:
        uv = vp.id(("ucol", entries, cv))
        for E in entries:
            cnf.append([-blkE[(E, cv)], uv])
        cnf.append([-uv] + [blkE[(E, cv)] for E in entries])
        return uv

    if query == "eff_all4_distinct":
        entry_vars = [[vp.id(("ea4", E, cv)) for cv in range(q)] for E in range(4)]
        for E in range(4):
            cnf.append(entry_vars[E])
            for c1 in range(q):
                cnf.append([-entry_vars[E][c1], blkE[(E, c1)]])
                for c2 in range(c1 + 1, q):
                    cnf.append([-entry_vars[E][c1], -entry_vars[E][c2]])
        for cv in range(q):
            for E1 in range(4):
                for E2 in range(E1 + 1, 4):
                    cnf.append([-entry_vars[E1][cv], -entry_vars[E2][cv]])
    elif query == "row1>=3":
        cnf.extend(CardEnc.atleast([union_col((0, 1), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "row2>=3":
        cnf.extend(CardEnc.atleast([union_col((2, 3), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "col1>=3":
        cnf.extend(CardEnc.atleast([union_col((0, 2), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query == "col2>=3":
        cnf.extend(CardEnc.atleast([union_col((1, 3), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    elif query.endswith("_tot>=3"):
        cnf.extend(CardEnc.atleast([union_col((0, 1, 2, 3), cv) for cv in range(q)], bound=3, vpool=vp, encoding=EncType.seqcounter))
    else:
        raise ValueError(query)

    res, raw_mdl = solve_cadical_with_timeout(cnf.clauses, timeout_s=timeout_s)
    dt = time.monotonic() - t0
    info = ""
    if res is True and raw_mdl is not None:
        mdl = set(raw_mdl)
        M_bits = extract_mbits(base, mdl)
        vstar = [r for r in range(N) if pickV[r] in mdl][0]
        P = {r for r in range(N) if inP[r] in mdl}
        pcols = {r: [c for c in range(q) if col(r, c) in mdl][0] for r in P}
        # Map query to verify_unequal_uany_model's check
        real, comps, members, _, mds, _, _ = analyze_unequal_matrix_pure_python(mX, mY, M_bits)
        assert real
        in_x = any(u < mX for u in members[vstar])
        in_y = any(u >= mX for u in members[vstar])
        if query.startswith("Xonly_"):
            assert in_x and not in_y
        elif query.startswith("Yonly_"):
            assert in_y and not in_x
        elif query.startswith("both_"):
            assert in_x and in_y
        if query == "eff_all4_distinct":
            info = verify_unequal_uany_model(mX, mY, q, "eff_all4_distinct", M_bits, vstar, P, pcols)
        else:
            info = _verify_custom(mX, mY, q, query, M_bits, vstar, P, pcols)
    return (mX, mY, query, "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


def _verify_custom(mX, mY, q, query, M_bits, vstar, P, pcols) -> str:
    # Reuse verify_unequal_uany_model up to assertion by calling it with a tautological check after our own
    real, comps, members, _, mds, _, (qx, qy) = analyze_unequal_matrix_pure_python(mX, mY, M_bits)
    assert real
    dv = mds[vstar]
    all_shifts = unequal_all_shifts(mX, mY, include_yx0=False)
    for E, s in all_shifts:
        if not M_bits[(E, s)]:
            pairs = [unequal_aligned_pos(E, s, j, mX, mY) for j in range(unequal_width(E, s, mX, mY))]
            if all(comps[u] in P and comps[v] in P for u, v in pairs):
                assert any(pcols[comps[u]] != pcols[comps[v]] for u, v in pairs)
    shifts_by_E = {
        0: [(0, s) for s in range(1, mX)],
        1: [(1, s) for s in range(0, mX)],
        2: [(2, s) for s in range(0, mY)],
        3: [(3, s) for s in range(1, mY)],
    }
    ename = ("XX", "XY", "YX", "YY")
    byE = {E: {} for E in range(4)}
    for E in range(4):
        for ent, s in shifts_by_E[E]:
            if not M_bits[(ent, s)]:
                pairs = [unequal_aligned_pos(ent, s, j, mX, mY) for j in range(unequal_width(ent, s, mX, mY))]
                if not all((comps[u] in P or comps[u] == vstar) and (comps[v] in P or comps[v] == vstar) for u, v in pairs):
                    continue
                for cv in range(q):
                    ext = dict(pcols)
                    ext[vstar] = cv
                    if all(ext[comps[u]] == ext[comps[v]] for u, v in pairs):
                        byE[E].setdefault(cv, []).append(f"{ename[ent]}({s})")
    cs = [set(byE[E].keys()) for E in range(4)]
    if query == "row1>=3":
        assert len(cs[0] | cs[1]) >= 3
    elif query == "row2>=3":
        assert len(cs[2] | cs[3]) >= 3
    elif query == "col1>=3":
        assert len(cs[0] | cs[2]) >= 3
    elif query == "col2>=3":
        assert len(cs[1] | cs[3]) >= 3
    elif query.endswith("_tot>=3"):
        assert len(cs[0] | cs[1] | cs[2] | cs[3]) >= 3
    in_X = any(u < mX for u in members[vstar])
    in_Y = any(u >= mX for u in members[vstar])
    loc = "XY" if (in_X and in_Y) else ("X-only" if in_X else "Y-only")
    classes = sorted(set(comps))
    alpha = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    cmap = {c: (alpha[i] if i < len(alpha) else f"[{c}]") for i, c in enumerate(classes)}
    blk = {cv: [s for E in range(4) for s in byE[E].get(cv, [])] for cv in sorted(cs[0] | cs[1] | cs[2] | cs[3])}
    return f"X={qx} Y={qy} v*={cmap[vstar]}(d*={dv},{loc}) blk={blk}"


def main() -> None:
    print("=== Experiment A: Pure Wildcard-Completion Hierarchy (Levels 0, 1, 2) ===", flush=True)
    wild_shapes = [
        (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10),
        (5, 3), (6, 3), (6, 4), (7, 3), (7, 4), (7, 5), (8, 3), (8, 4), (8, 5), (9, 4), (9, 5), (10, 4), (10, 5),
    ]
    w_tasks = [(mX, mY, lvl, 30.0) for mX, mY in wild_shapes for lvl in (0, 1, 2)]
    w_res = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_wildcard_probe, t) for t in w_tasks]):
            _, mX, mY, lvl, st, dt, info = fut.result()
            w_res[(mX, mY, lvl)] = (st, dt, info)

    print(" (mX,mY) |  L0 (any *)   |  L1 (single *) | L2 (overlap conn *)")
    print("-" * 74)
    for mX, mY in wild_shapes:
        c0 = f"{w_res[(mX,mY,0)][0]:7s} {w_res[(mX,mY,0)][1]:4.1f}s"
        c1 = f"{w_res[(mX,mY,1)][0]:7s} {w_res[(mX,mY,1)][1]:4.1f}s"
        c2 = f"{w_res[(mX,mY,2)][0]:7s} {w_res[(mX,mY,2)][1]:4.1f}s"
        print(f" ({mX:2d},{mY:2d}) | {c0:13s} | {c1:14s} | {c2}")
        for lvl in (0, 1, 2):
            if w_res[(mX, mY, lvl)][0] == "SAT":
                print(f"    [L{lvl}] {w_res[(mX, mY, lvl)][2]}")

    print("\n=== Experiment B: Row/Column & v*-Location Anatomy under U_any (q = 4) ===", flush=True)
    sq_shapes = [(5, 5), (6, 6), (7, 7), (8, 8)]
    sq_queries = ["eff_all4_distinct", "row1>=3", "col1>=3", "Xonly_tot>=3", "both_tot>=3"]
    rc_shapes = [(6, 3), (7, 3), (7, 4), (8, 4), (8, 5), (9, 4), (9, 5)]
    rc_queries = ["row1>=3", "row2>=3", "col1>=3", "col2>=3", "Xonly_tot>=3", "Yonly_tot>=3", "both_tot>=3"]

    b_tasks = (
        [(mX, mY, qy, 35.0) for mX, mY in sq_shapes for qy in sq_queries]
        + [(mX, mY, qy, 35.0) for mX, mY in rc_shapes for qy in rc_queries]
    )
    b_res = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        for fut in as_completed([ex.submit(run_uany_anatomy, t) for t in b_tasks]):
            mX, mY, qy, st, dt, info = fut.result()
            b_res[(mX, mY, qy)] = (st, dt, info)

    print("\nSquare Anatomy (q = 4):")
    for mX, mY in sq_shapes:
        cells = " | ".join(f"{qy}:{b_res[(mX,mY,qy)][0]}({b_res[(mX,mY,qy)][1]:.1f}s)" for qy in sq_queries)
        print(f"  ({mX},{mY}) | {cells}")
        for qy in sq_queries:
            if b_res[(mX, mY, qy)][0] == "SAT":
                print(f"    [{qy}] {b_res[(mX, mY, qy)][2]}")

    print("\nRectangular Anatomy (q = 4):")
    for mX, mY in rc_shapes:
        cells = " | ".join(f"{qy}:{b_res[(mX,mY,qy)][0]}({b_res[(mX,mY,qy)][1]:.1f}s)" for qy in rc_queries)
        print(f"  ({mX},{mY}) | {cells}")
        for qy in rc_queries:
            if b_res[(mX, mY, qy)][0] == "SAT":
                print(f"    [{qy}] {b_res[(mX, mY, qy)][2]}")


if __name__ == "__main__":
    main()
