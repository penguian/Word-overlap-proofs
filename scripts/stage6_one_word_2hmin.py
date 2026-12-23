#!/usr/bin/env python3
"""
Verification suite for 1-word 2H_min (XX <= 1, WITHOUT requiring *-connectivity).

Probes:
  1. 1w_2hmin_full (m=3..18): with ?, boundary shell only (no *-connectivity), XX >= 2.
  2. 1w_noq_vis (m=3..22): ?-free, boundary shell only (no *-connectivity), XX >= 2.
  3. short_border_periodic (m=4..20): ?-free, m >= 2*p0, p0 = min F(X),
     L U R = Z / p0 Z, XX >= 2 with at least one short border shift (w = m - s < p0).
  4a. secondary_rescue_multicol (m=4..18): ?-free, m >= 2*p0, p0 = min F(X),
      shell reachability holds, L U R != Z / p0 Z, >= 2 colours present in X.
  4b. secondary_rescue_xx2 (m=4..18): same as 4a, requiring XX >= 2.
  5. half_a_transfer (m=7..16): X has >= 1 ?, first ? at jL >= 3, X[0..jL-1] == X[m-jL..m-1],
     d* <= (jL - 3)//2, shell reachability holds in X, does U = X[0..jL-1] fail shell reachability in U?
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

from sat_timeout import solve_cadical_with_timeout


def solve_with_timeout(cnf: CNF, timeout_s: float):
    res, raw_mdl = solve_cadical_with_timeout(cnf.clauses, timeout_s=timeout_s)
    mdl = set(raw_mdl) if res is True and raw_mdl is not None else None
    return res, mdl


def add_exact_fm_1w(vp: IDPool, cnf: CNF, val, m: int, num_syms: int) -> dict[int, int]:
    """Bidirectional fm[s] <-> exact self-overlap X[0..m-s-1] == X[s..m-1]."""
    fm = {}
    for s in range(1, m):
        f = vp.id(("fm", s))
        fm[s] = f
        eqs = []
        for j in range(m - s):
            ej = vp.id(("eq", s, j))
            eqs.append(ej)
            for a in range(num_syms):
                cnf.append([-ej, -val(j, a), val(j + s, a)])
                cnf.append([-ej, val(j, a), -val(j + s, a)])
                cnf.append([ej, -val(j, a), -val(j + s, a)])
            cnf.append([-f, ej])
        cnf.append([f] + [-e for e in eqs])
    return fm


def verify_1w_shell(m: int, vals: list[int], q: int, allow_qmark: bool, check_xx2: bool) -> str:
    TARGET, HOLE = q, q + 1
    SYMS = "0123456789"[:q] + "*?"

    def dist(u: int) -> int:
        return min(u, m - 1 - u)

    stars = [u for u, v in enumerate(vals) if v == TARGET]
    assert stars
    dstar = min(dist(u) for u in stars)

    # Self-overlap graph
    F = [s for s in range(1, m) if all(vals[j] == vals[j + s] for j in range(m - s))]
    adj = {u: set() for u in range(m)}
    for s in F:
        for j in range(m - s):
            adj[j].add(j + s)
            adj[j + s].add(j)

    # Check boundary shell reachability
    shell = {u for u in range(m) if vals[u] != HOLE and dist(u) <= dstar}
    vis = set(shell)
    st = list(shell)
    while st:
        cur = st.pop()
        for nb in adj[cur]:
            if vals[nb] != HOLE and nb not in vis:
                vis.add(nb)
                st.append(nb)
    for u in range(m):
        if vals[u] != HOLE:
            assert u in vis, f"Position {u} unanchored!"

    blk = {}
    if check_xx2:
        for c in range(q):
            for s in range(1, m):
                ok = True
                has_sc = False
                for j in range(m - s):
                    a, b = vals[j], vals[j + s]
                    if a == HOLE or b == HOLE:
                        ok = False
                        break
                    if (a == TARGET and b == c) or (b == TARGET and a == c):
                        has_sc = True
                    elif a != b:
                        ok = False
                        break
                if ok and has_sc:
                    blk[c] = s
                    break
        assert len(blk) >= 2

    w = "".join(SYMS[v] for v in vals)
    return f"W={w} d*={dstar} F={F}" + (f" blk={blk}" if check_xx2 else "")


def run_probe_1_or_2(task):
    m, allow_qmark, timeout_s = task
    t0 = time.monotonic()
    q = 3
    TARGET = q
    HOLE = q + 1
    num_syms = q + 2 if allow_qmark else q + 1

    vp = IDPool()
    cnf = CNF()

    def val(u: int, a: int) -> int:
        return vp.id(("val", u, a))

    for u in range(m):
        cnf.append([val(u, a) for a in range(num_syms)])
        for a1 in range(num_syms):
            for a2 in range(a1 + 1, num_syms):
                cnf.append([-val(u, a1), -val(u, a2)])
    cnf.append([val(u, TARGET) for u in range(m)])

    def dist(u: int) -> int:
        return min(u, m - 1 - u)

    D_max = (m - 1) // 2
    star_le = {}
    for d in range(D_max + 1):
        sl = vp.id(("sle", d))
        star_le[d] = sl
        us = [val(u, TARGET) for u in range(m) if dist(u) <= d]
        for vu in us:
            cnf.append([-vu, sl])
        cnf.append([-sl] + us)

    fm = add_exact_fm_1w(vp, cnf, val, m, num_syms)

    L_max = m - 1
    anchor = [vp.id(("anc", u)) for u in range(m)]
    for u in range(m):
        du = dist(u)
        if allow_qmark:
            cnf.append([-anchor[u], -val(u, HOLE)])
            if du == 0:
                cnf.append([val(u, HOLE), anchor[u]])
            else:
                cnf.append([-anchor[u], -star_le[du - 1]])
                cnf.append([star_le[du - 1], val(u, HOLE), anchor[u]])
        else:
            if du == 0:
                cnf.append([anchor[u]])
            else:
                cnf.append([-anchor[u], -star_le[du - 1]])
                cnf.append([star_le[du - 1], anchor[u]])

    def vlvl(u: int, t: int) -> int:
        return vp.id(("vlvl", u, t))

    for u in range(m):
        if allow_qmark:
            for t in range(1, L_max + 1):
                cnf.append([-vlvl(u, t), -val(u, HOLE)])
        for t in range(2, L_max + 1):
            cnf.append([-vlvl(u, t), vlvl(u, t - 1)])
        cnf.append([-anchor[u], -vlvl(u, 1)])
        pls = []
        for w in range(m):
            if w == u:
                continue
            pw = vp.id(("vp", u, w))
            pls.append(pw)
            cnf.append([-pw, fm[abs(u - w)]])
            if allow_qmark:
                cnf.append([-pw, -val(w, HOLE)])
            cnf.append([-pw, -anchor[u]])
            cnf.append([-pw, vlvl(u, 1)])
            for t in range(1, L_max):
                cnf.append([-pw, -vlvl(w, t), vlvl(u, t + 1)])
            cnf.append([-pw, -vlvl(w, L_max)])
        if allow_qmark:
            cnf.append([val(u, HOLE), anchor[u]] + pls)
        else:
            cnf.append([anchor[u]] + pls)

    blk = [vp.id(("blk", c)) for c in range(q)]
    for c in range(q):
        wits = []
        for s in range(1, m):
            w = vp.id(("bw", c, s))
            wits.append(w)
            sc_lits = []
            for j in range(m - s):
                u, v = j, j + s
                if allow_qmark:
                    cnf.append([-w, -val(u, HOLE)])
                    cnf.append([-w, -val(v, HOLE)])
                for a in range(q + 1):
                    for b in range(q + 1):
                        if a != b and {a, b} != {TARGET, c}:
                            cnf.append([-w, -val(u, a), -val(v, b)])
                sc = vp.id(("sc", c, s, j))
                sc_lits.append(sc)
                cnf.append([-sc, val(u, TARGET), val(v, TARGET)])
                cnf.append([-sc, val(u, c), val(v, c)])
                cnf.append([-sc, -val(u, TARGET), -val(v, TARGET)])
                cnf.append([-sc, -val(u, c), -val(v, c)])
            cnf.append([-w] + sc_lits)
        cnf.append([-blk[c]] + wits)
    cnf.extend(CardEnc.atleast(blk, bound=2, vpool=vp, encoding=EncType.seqcounter))

    res, mdl = solve_with_timeout(cnf, timeout_s)
    dt = time.monotonic() - t0
    kind = "1w_2hmin_full" if allow_qmark else "1w_noq_vis"
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    info = ""
    if res is True:
        vals = [[a for a in range(num_syms) if val(u, a) in mdl][0] for u in range(m)]
        info = verify_1w_shell(m, vals, q, allow_qmark, True)
    return (kind, m, st, dt, info)


def run_probe_3_short_border(task):
    """Probe 3: ?-free, m >= 2*p0, L U R = Z / p0 Z, XX >= 2 with >= 1 short border w = m - s < p0."""
    m, timeout_s = task
    t0 = time.monotonic()
    q = 3
    TARGET = q
    num_syms = q + 1

    vp = IDPool()
    cnf = CNF()

    def val(u: int, a: int) -> int:
        return vp.id(("val", u, a))

    for u in range(m):
        cnf.append([val(u, a) for a in range(num_syms)])
        for a1 in range(num_syms):
            for a2 in range(a1 + 1, num_syms):
                cnf.append([-val(u, a1), -val(u, a2)])
    cnf.append([val(u, TARGET) for u in range(m)])

    def dist(u: int) -> int:
        return min(u, m - 1 - u)
    D_max = (m - 1) // 2
    star_le = {}
    for d in range(D_max + 1):
        sl = vp.id(("sle", d))
        star_le[d] = sl
        us = [val(u, TARGET) for u in range(m) if dist(u) <= d]
        for vu in us:
            cnf.append([-vu, sl])
        cnf.append([-sl] + us)

    fm = add_exact_fm_1w(vp, cnf, val, m, num_syms)

    # Minimal period p0 <= m // 2
    minp = {}
    for p in range(1, m // 2 + 1):
        mp = vp.id(("minp", p))
        minp[p] = mp
        cnf.append([-mp, fm[p]])
        for p2 in range(1, p):
            cnf.append([-mp, -fm[p2]])
    cnf.append(list(minp.values()))

    # anchor[u] <-> dist(u) <= d*
    anchor = [vp.id(("anc", u)) for u in range(m)]
    for u in range(m):
        du = dist(u)
        if du == 0:
            cnf.append([anchor[u]])
        else:
            cnf.append([-anchor[u], -star_le[du - 1]])
            cnf.append([star_le[du - 1], anchor[u]])

    # Require L U R = Z / p0 Z
    for p in range(1, m // 2 + 1):
        for r in range(p):
            cnf.append([-minp[p]] + [anchor[u] for u in range(m) if u % p == r])

    # short_s[s] <-> (m - s < p0)
    short_s = {}
    for s in range(1, m):
        wlen = m - s
        sh = vp.id(("shs", s))
        short_s[s] = sh
        ps = [minp[p] for p in range(1, m // 2 + 1) if wlen < p]
        cnf.append([-sh] + ps)
        for mp in ps:
            cnf.append([-mp, sh])

    blk = [vp.id(("blk", c)) for c in range(q)]
    sh_hits = []
    for c in range(q):
        wits = []
        for s in range(1, m):
            w = vp.id(("bw", c, s))
            wits.append(w)
            sc_lits = []
            for j in range(m - s):
                u, v = j, j + s
                for a in range(num_syms):
                    for b in range(num_syms):
                        if a != b and {a, b} != {TARGET, c}:
                            cnf.append([-w, -val(u, a), -val(v, b)])
                sc = vp.id(("sc", c, s, j))
                sc_lits.append(sc)
                cnf.append([-sc, val(u, TARGET), val(v, TARGET)])
                cnf.append([-sc, val(u, c), val(v, c)])
                cnf.append([-sc, -val(u, TARGET), -val(v, TARGET)])
                cnf.append([-sc, -val(u, c), -val(v, c)])
            cnf.append([-w] + sc_lits)

            shh = vp.id(("shh", c, s))
            sh_hits.append(shh)
            cnf.append([-shh, blk[c]])
            cnf.append([-shh, w])
            cnf.append([-shh, short_s[s]])
        cnf.append([-blk[c]] + wits)
    cnf.extend(CardEnc.atleast(blk, bound=2, vpool=vp, encoding=EncType.seqcounter))
    cnf.append(sh_hits)

    res, mdl = solve_with_timeout(cnf, timeout_s)
    dt = time.monotonic() - t0
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    info = ""
    if res is True:
        vals = [[a for a in range(num_syms) if val(u, a) in mdl][0] for u in range(m)]
        info = verify_1w_shell(m, vals, q, False, True)
    return ("short_border_periodic", m, st, dt, info)


def run_probe_4_secondary_rescue(task):
    """Probe 4a / 4b: ?-free, m >= 2*p0, shell reachability holds, L U R != Z / p0 Z."""
    m, req_xx2, timeout_s = task
    t0 = time.monotonic()
    q = 3
    TARGET = q
    num_syms = q + 1

    vp = IDPool()
    cnf = CNF()

    def val(u: int, a: int) -> int:
        return vp.id(("val", u, a))

    for u in range(m):
        cnf.append([val(u, a) for a in range(num_syms)])
        for a1 in range(num_syms):
            for a2 in range(a1 + 1, num_syms):
                cnf.append([-val(u, a1), -val(u, a2)])
    cnf.append([val(u, TARGET) for u in range(m)])

    def dist(u: int) -> int:
        return min(u, m - 1 - u)
    D_max = (m - 1) // 2
    star_le = {}
    for d in range(D_max + 1):
        sl = vp.id(("sle", d))
        star_le[d] = sl
        us = [val(u, TARGET) for u in range(m) if dist(u) <= d]
        for vu in us:
            cnf.append([-vu, sl])
        cnf.append([-sl] + us)

    fm = add_exact_fm_1w(vp, cnf, val, m, num_syms)

    minp = {}
    for p in range(1, m // 2 + 1):
        mp = vp.id(("minp", p))
        minp[p] = mp
        cnf.append([-mp, fm[p]])
        for p2 in range(1, p):
            cnf.append([-mp, -fm[p2]])
    cnf.append(list(minp.values()))

    L_max = m - 1
    anchor = [vp.id(("anc", u)) for u in range(m)]
    for u in range(m):
        du = dist(u)
        if du == 0:
            cnf.append([anchor[u]])
        else:
            cnf.append([-anchor[u], -star_le[du - 1]])
            cnf.append([star_le[du - 1], anchor[u]])

    def vlvl(u: int, t: int) -> int:
        return vp.id(("vlvl", u, t))

    for u in range(m):
        for t in range(2, L_max + 1):
            cnf.append([-vlvl(u, t), vlvl(u, t - 1)])
        cnf.append([-anchor[u], -vlvl(u, 1)])
        pls = []
        for w in range(m):
            if w == u:
                continue
            pw = vp.id(("vp", u, w))
            pls.append(pw)
            cnf.append([-pw, fm[abs(u - w)]])
            cnf.append([-pw, -anchor[u]])
            cnf.append([-pw, vlvl(u, 1)])
            for t in range(1, L_max):
                cnf.append([-pw, -vlvl(w, t), vlvl(u, t + 1)])
            cnf.append([-pw, -vlvl(w, L_max)])
        cnf.append([anchor[u]] + pls)

    # Require uncovered residue class mod p0
    uncov = []
    for p in range(1, m // 2 + 1):
        for r in range(p):
            uc = vp.id(("uc", p, r))
            uncov.append(uc)
            cnf.append([-uc, minp[p]])
            for u in range(m):
                if u % p == r:
                    cnf.append([-uc, -anchor[u]])
    cnf.append(uncov)

    if req_xx2:
        blk = [vp.id(("blk", c)) for c in range(q)]
        for c in range(q):
            wits = []
            for s in range(1, m):
                w = vp.id(("bw", c, s))
                wits.append(w)
                sc_lits = []
                for j in range(m - s):
                    u, v = j, j + s
                    for a in range(num_syms):
                        for b in range(num_syms):
                            if a != b and {a, b} != {TARGET, c}:
                                cnf.append([-w, -val(u, a), -val(v, b)])
                    sc = vp.id(("sc", c, s, j))
                    sc_lits.append(sc)
                    cnf.append([-sc, val(u, TARGET), val(v, TARGET)])
                    cnf.append([-sc, val(u, c), val(v, c)])
                    cnf.append([-sc, -val(u, TARGET), -val(v, TARGET)])
                    cnf.append([-sc, -val(u, c), -val(v, c)])
                cnf.append([-w] + sc_lits)
            cnf.append([-blk[c]] + wits)
        cnf.extend(CardEnc.atleast(blk, bound=2, vpool=vp, encoding=EncType.seqcounter))
    else:
        # Require >= 2 distinct colours in {0..q-1}
        col_used = [vp.id(("cu", c)) for c in range(q)]
        for c in range(q):
            cnf.append([-col_used[c]] + [val(u, c) for u in range(m)])
        cnf.extend(CardEnc.atleast(col_used, bound=2, vpool=vp, encoding=EncType.seqcounter))

    res, mdl = solve_with_timeout(cnf, timeout_s)
    dt = time.monotonic() - t0
    kind = "secondary_rescue_xx2" if req_xx2 else "secondary_rescue_multicol"
    st = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    info = ""
    if res is True:
        vals = [[a for a in range(num_syms) if val(u, a) in mdl][0] for u in range(m)]
        p0 = [p for p in range(1, m // 2 + 1) if minp[p] in mdl][0]
        base = verify_1w_shell(m, vals, q, False, req_xx2)
        ds = min(dist(u) for u, v in enumerate(vals) if v == TARGET)
        cov = sorted({u % p0 for u in range(m) if dist(u) <= ds})
        info = f"{base} p0={p0} shell_mod_p0={cov}"
    return (kind, m, st, dt, info)


def run_probe_5_half_a_transfer(task):
    m, timeout_s = task
    t0 = time.monotonic()
    q = 3
    TARGET, HOLE, ns = q, q + 1, q + 2

    def distX(u: int) -> int:
        return min(u, m - 1 - u)

    for jL in range(3, m - 2):
        vp = IDPool()
        cnf = CNF()

        def val(u: int, a: int) -> int:
            return vp.id(("val", u, a))

        for u in range(m):
            cnf.append([val(u, a) for a in range(ns)])
            for a1 in range(ns):
                for a2 in range(a1 + 1, ns):
                    cnf.append([-val(u, a1), -val(u, a2)])
        for u in range(jL):
            cnf.append([-val(u, HOLE)])
        cnf.append([val(jL, HOLE)])
        for u in range(jL):
            for a in range(ns):
                cnf.append([-val(u, a), val(m - jL + u, a)])
                cnf.append([val(u, a), -val(m - jL + u, a)])
        cnf.append([val(u, TARGET) for u in range(m)])

        def distU(u: int) -> int:
            return min(u, jL - 1 - u)

        D_max = (m - 1) // 2
        star_le = {}
        for d in range(D_max + 1):
            sl = vp.id(("sle", d))
            star_le[d] = sl
            us = [val(u, TARGET) for u in range(m) if distX(u) <= d]
            for vu in us:
                cnf.append([-vu, sl])
            cnf.append([-sl] + us)
        cnf.append([star_le[(jL - 3) // 2]])

        fmX = add_exact_fm_1w(vp, cnf, val, m, ns)

        L_max = m - 1
        ancX = [vp.id(("ancX", u)) for u in range(m)]
        for u in range(m):
            du = distX(u)
            cnf.append([-ancX[u], -val(u, HOLE)])
            if du == 0:
                cnf.append([val(u, HOLE), ancX[u]])
            else:
                cnf.append([-ancX[u], -star_le[du - 1]])
                cnf.append([star_le[du - 1], val(u, HOLE), ancX[u]])

        def vlvl(u: int, t: int) -> int:
            return vp.id(("vlvl", u, t))

        for u in range(m):
            for t in range(1, L_max + 1):
                cnf.append([-vlvl(u, t), -val(u, HOLE)])
            for t in range(2, L_max + 1):
                cnf.append([-vlvl(u, t), vlvl(u, t - 1)])
            cnf.append([-ancX[u], -vlvl(u, 1)])
            pls = []
            for w in range(m):
                if w == u:
                    continue
                pw = vp.id(("vp", u, w))
                pls.append(pw)
                cnf.append([-pw, fmX[abs(u - w)]])
                cnf.append([-pw, -val(w, HOLE)])
                cnf.append([-pw, -ancX[u]])
                cnf.append([-pw, vlvl(u, 1)])
                for t in range(1, L_max):
                    cnf.append([-pw, -vlvl(w, t), vlvl(u, t + 1)])
                cnf.append([-pw, -vlvl(w, L_max)])
            cnf.append([val(u, HOLE), ancX[u]] + pls)

        fmU = {}
        for s in range(1, jL):
            f = vp.id(("fmU", s))
            fmU[s] = f
            eqs = []
            for j in range(jL - s):
                ej = vp.id(("eqU", s, j))
                eqs.append(ej)
                for a in range(q + 1):
                    cnf.append([-ej, -val(j, a), val(j + s, a)])
                    cnf.append([-ej, val(j, a), -val(j + s, a)])
                    cnf.append([ej, -val(j, a), -val(j + s, a)])
                cnf.append([-f, ej])
            cnf.append([f] + [-e for e in eqs])

        inB = [vp.id(("inB", u)) for u in range(jL)]
        cnf.append(inB)
        for u in range(jL):
            du = distU(u)
            if du == 0:
                cnf.append([-inB[u]])
            else:
                cnf.append([star_le[du - 1], -inB[u]])
            for w in range(jL):
                if w == u:
                    continue
                cnf.append([-inB[u], -fmU[abs(u - w)], inB[w]])

        res, mdl = solve_with_timeout(cnf, timeout_s)
        if res is None:
            return ("half_a_transfer", m, "TIMEOUT", time.monotonic() - t0, f"jL={jL}")
        if res is True:
            vals = [[a for a in range(ns) if val(u, a) in mdl][0] for u in range(m)]
            base = verify_1w_shell(m, vals, q, True, False)
            B = [u for u in range(jL) if inB[u] in mdl]
            return ("half_a_transfer", m, "SAT", time.monotonic() - t0, f"jL={jL} {base} B={B}")

    return ("half_a_transfer", m, "UNSAT", time.monotonic() - t0, "")


def main() -> None:
    tasks = []
    for m in range(3, 19):
        tasks.append((run_probe_1_or_2, (m, True, 30.0)))
    for m in range(3, 23):
        tasks.append((run_probe_1_or_2, (m, False, 30.0)))
    for m in range(4, 21):
        tasks.append((run_probe_3_short_border, (m, 30.0)))
    for m in range(4, 19):
        tasks.append((run_probe_4_secondary_rescue, (m, False, 30.0)))
        tasks.append((run_probe_4_secondary_rescue, (m, True, 30.0)))
    for m in range(7, 17):
        tasks.append((run_probe_5_half_a_transfer, (m, 30.0)))

    results = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(fn, arg) for fn, arg in tasks]
        for fut in as_completed(futs):
            kind, m, st, dt, info = fut.result()
            results.setdefault(kind, {})[m] = (st, dt, info)

    order = [
        "1w_2hmin_full",
        "1w_noq_vis",
        "short_border_periodic",
        "secondary_rescue_multicol",
        "secondary_rescue_xx2",
        "half_a_transfer",
    ]
    for kind in order:
        print(f"\n=== {kind} ===")
        for m in sorted(results[kind]):
            st, dt, info = results[kind][m]
            print(f"  m={m:2d} | {st:7s} {dt:5.2f}s" + (f" | {info}" if info else ""))


if __name__ == "__main__":
    main()
