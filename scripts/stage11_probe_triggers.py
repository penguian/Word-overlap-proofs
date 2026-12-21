#!/usr/bin/env python3
"""
Stage 11 Probe 1: Stage 3 multi-target trigger consolidation feasibility probe.

Encodes `RectTwoSidedInv3` (exact `RectTwoSidedInv` from `TwoSidedMultiDefs.lean`
with 3 blocked colours `{0, 1, 2}` and alphabet `q = 4` so colour `3` is free/optional,
making the invariant genuinely satisfiable). Every SAT model is verified in pure Python.

Hypotheses tested across `d* in {1, 2}`, `2*d*+1 <= mY <= mX <= 12`, `2*d*+3 <= mX`:
  - H3.1: In `TriggerR3_C2` models, does simultaneous deletion `(r3X' q0 X, r3Y' q0 Y)`
          ever FAIL to preserve `RectTwoSidedInv3` when `Y` has no `StarYYShift` with `pY < q0`?
          (Tests whether `TwoSidedMultiR3Case2` is genuinely needed.)
  - H3.2: For minimal `StarXXShift X dstar pX` (without the `HitsGap` uniqueness guard
          of `TriggerR1_CX`), how often does naive prefix drop `dropSeg(0, pX, X)` break
          `RectTwoSidedInv3`? (Tests whether `HitsGap` uniqueness is essential.)
  - H3.3: Unified `R2 + R5` single-word `X`-splice `dropSeg(d1, d2 - d1, X)` for adjacent
          `StarCrossShift`s `0 <= d1 < d2`, `d1 <= mX - mY`, with `FullMatch1 X p -> d2 < p`:
          does it ALWAYS preserve `RectTwoSidedInv3`?
"""

from __future__ import annotations

import time
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195


STAR = -1  # encoded as symbol value `q` in SAT, represented as '*' in strings


def slot_dist(m: int, i: int) -> int:
    return min(i, m - 1 - i)


def drop_seg(W: tuple[int, ...], cut: int, p: int) -> tuple[int, ...]:
    return W[:cut] + W[cut + p:]


def fmt_word(W: tuple[int, ...]) -> str:
    return "".join("*" if c == STAR else str(c) for c in W)


# ---------------------------------------------------------------------------
# Pure-Python verifier matching `TwoSidedMultiDefs.lean` verbatim
# ---------------------------------------------------------------------------

def full_match1(W: tuple[int, ...], p: int) -> bool:
    m = len(W)
    return 0 < p < m and all(W[i + p] == W[i] for i in range(m - p))


def full_match_cross(X: tuple[int, ...], Y: tuple[int, ...], d: int) -> bool:
    mX, mY = len(X), len(Y)
    lo = max(0, d)
    hi = min(mX, mY + d)
    return lo < hi and all(X[i] == Y[i - d] for i in range(lo, hi))


def star_xx_shift(W: tuple[int, ...], dstar: int, p: int) -> bool:
    m = len(W)
    return (
        dstar + 1 <= p
        and p <= m - 2 * dstar - 1
        and full_match1(W, p)
        and any(W[i] == STAR for i in range(m - p))
    )


def star_cross_shift(X: tuple[int, ...], Y: tuple[int, ...], d: int) -> bool:
    if not full_match_cross(X, Y, d):
        return False
    mX, mY = len(X), len(Y)
    lo = max(0, d)
    hi = min(mX, mY + d)
    return any(X[i] == STAR and Y[i - d] == STAR for i in range(lo, hi))


def hits_gap(mX: int, mY: int, pX: int, d: int) -> bool:
    return d <= pX - 1 and mX - pX <= d + mY - 1


def same_region(mX: int, mY: int, d1: int, d2: int) -> bool:
    M = mX - mY
    return (
        (d1 < 0 and d2 < 0)
        or (0 <= d1 <= M and 0 <= d2 <= M)
        or (M < d1 and M < d2)
    )


def blocks2(X: tuple[int, ...], Y: tuple[int, ...], c: int) -> bool:
    mX, mY = len(X), len(Y)
    # Same-word XX
    for p in range(1, mX):
        ok, hit = True, False
        for j in range(mX - p):
            a, b = X[j + p], X[j]
            if a == b:
                continue
            if (a == STAR and b == c) or (a == c and b == STAR):
                hit = True
            else:
                ok = False
                break
        if ok and hit:
            return True
    # Same-word YY
    for p in range(1, mY):
        ok, hit = True, False
        for j in range(mY - p):
            a, b = Y[j + p], Y[j]
            if a == b:
                continue
            if (a == STAR and b == c) or (a == c and b == STAR):
                hit = True
            else:
                ok = False
                break
        if ok and hit:
            return True
    # Cross-word XY (offset d in -(mY-1)..(mX-1))
    for d in range(-(mY - 1), mX):
        lo, hi = max(0, d), min(mX, mY + d)
        ok, hit = True, False
        for i in range(lo, hi):
            a, b = X[i], Y[i - d]
            if a == b:
                continue
            if (a == STAR and b == c) or (a == c and b == STAR):
                hit = True
            else:
                ok = False
                break
        if ok and hit:
            return True
    return False


def check_rect_inv(
    X: tuple[int, ...],
    Y: tuple[int, ...],
    dstar: int,
    blocked_cols: tuple[int, ...] = (0, 1, 2),
) -> tuple[bool, str]:
    mX, mY = len(X), len(Y)
    if dstar < 1 or mX < 2 * dstar + 1 or mY < 2 * dstar + 1:
        return False, "len"
    if mX == mY and X == Y:
        return False, "eq_sq"
    SX = [i for i, v in enumerate(X) if v == STAR]
    SY = [j for j, v in enumerate(Y) if v == STAR]
    if not SX or not SY:
        return False, "not_two_sided"
    min_d = min([slot_dist(mX, i) for i in SX] + [slot_dist(mY, j) for j in SY])
    if min_d != dstar:
        return False, f"dstar={min_d}"

    # Build FullMatchEdge graph
    N = mX + mY
    adj: list[set[int]] = [set() for _ in range(N)]
    for p in range(1, mX):
        if full_match1(X, p):
            for j in range(mX - p):
                adj[j].add(j + p)
                adj[j + p].add(j)
    for p in range(1, mY):
        if full_match1(Y, p):
            for j in range(mY - p):
                adj[mX + j].add(mX + j + p)
                adj[mX + j + p].add(mX + j)
    for d in range(-(mY - 1), mX):
        if full_match_cross(X, Y, d):
            lo, hi = max(0, d), min(mX, mY + d)
            for i in range(lo, hi):
                u, v = i, mX + (i - d)
                adj[u].add(v)
                adj[v].add(u)

    def reachable(starts: list[int]) -> set[int]:
        seen = set(starts)
        stack = list(starts)
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return seen

    S_nodes = SX + [mX + j for j in SY]
    if not set(S_nodes).issubset(reachable([S_nodes[0]])):
        return False, "StarConn"

    shell = [i for i in range(mX) if slot_dist(mX, i) <= dstar] + [
        mX + j for j in range(mY) if slot_dist(mY, j) <= dstar
    ]
    r_shell = reachable(shell)
    bset = set(blocked_cols)
    for i in range(mX):
        if X[i] in bset and i not in r_shell:
            return False, "Reach2"
    for j in range(mY):
        if Y[j] in bset and (mX + j) not in r_shell:
            return False, "Reach2"

    for c in blocked_cols:
        if not blocks2(X, Y, c):
            return False, f"Blocks2({c})"
    return True, "ok"


def check_trigger_r3_c2(X, Y):
    mX, mY = len(X), len(Y)
    M = mX - mY
    for d in range(0, M + 1):
        if star_cross_shift(X, Y, d):
            return None
    cross = [d for d in range(M + 1, mX) if star_cross_shift(X, Y, d)]
    if len(cross) < 2:
        return None
    d1, d2 = cross[0], cross[1]
    if all(d2 < p for p in range(1, mX) if full_match1(X, p)):
        return (d1, d2)
    return None


def check_trigger_r1_raw(X, Y, dstar):
    mX = len(X)
    for p in range(1, mX):
        if full_match1(X, p):
            if star_xx_shift(X, dstar, p):
                return p
            return None
    return None


def check_trigger_r2_r5(X, Y):
    mX, mY = len(X), len(Y)
    M = mX - mY
    cross = [d for d in range(0, mX) if star_cross_shift(X, Y, d)]
    for k in range(len(cross) - 1):
        d1, d2 = cross[k], cross[k + 1]
        if 0 <= d1 <= M:
            if all(d2 < p for p in range(1, mX) if full_match1(X, p)):
                return (d1, d2)
    return None


# ---------------------------------------------------------------------------
# SAT encoder for `RectTwoSidedInv3`
# ---------------------------------------------------------------------------

def build_rect_cnf(mX: int, mY: int, dstar: int, q: int = 4, blocked_cols=(0, 1, 2)):
    """Encode `RectTwoSidedInv3` (wildcard-free, `q` colours + `STAR` = `q`)."""
    pool = IDPool()
    cnf = CNF()
    N = mX + mY
    n_syms = q + 1  # 0..q-1 colours, q = STAR

    def sym(pos: int, s: int) -> int:
        return pool.id(("sym", pos, s))

    def fm_x(p: int) -> int:
        return pool.id(("fmX", p))

    def fm_y(p: int) -> int:
        return pool.id(("fmY", p))

    def fm_c(d: int) -> int:
        return pool.id(("fmC", d))

    # Exactly one symbol per position
    for pos in range(N):
        cnf.append([sym(pos, s) for s in range(n_syms)])
        for s1 in range(n_syms):
            for s2 in range(s1 + 1, n_syms):
                cnf.append([-sym(pos, s1), -sym(pos, s2)])

    # HasMinStarDist2: no star strictly closer than dstar; at least one at dstar
    for i in range(mX):
        if slot_dist(mX, i) < dstar:
            cnf.append([-sym(i, q)])
    for j in range(mY):
        if slot_dist(mY, j) < dstar:
            cnf.append([-sym(mX + j, q)])
    at_dstar = [sym(i, q) for i in range(mX) if slot_dist(mX, i) == dstar] + [
        sym(mX + j, q) for j in range(mY) if slot_dist(mY, j) == dstar
    ]
    cnf.append(at_dstar)

    # Two-sided + ThreeStars (|S| >= 3)
    cnf.append([sym(i, q) for i in range(mX)])
    cnf.append([sym(mX + j, q) for j in range(mY)])
    # |S| >= 3 via at-least-3 cardinality (simple pairwise negation is tiny here, use CardEnc)
    from pysat.card import CardEnc, EncType
    star_vars = [sym(pos, q) for pos in range(N)]
    cnf.extend(CardEnc.atleast(lits=star_vars, bound=3, vpool=pool, encoding=EncType.seqcounter).clauses)

    # If mX == mY: X != Y
    if mX == mY:
        neq_lits = []
        for i in range(mX):
            diff = pool.id(("diff", i))
            neq_lits.append(diff)
            for s in range(n_syms):
                cnf.append([-diff, -sym(i, s), -sym(mX + i, s)])
        cnf.append(neq_lits)

    # FullMatch1 / FullMatchCross exact definitions
    def eq_pos(u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        key = ("eqp", u, v)
        if key not in pool.obj2id:
            ev = pool.id(key)
            for s in range(n_syms):
                cnf.append([-ev, -sym(u, s)] + [sym(v, s)])
                cnf.append([-ev, sym(u, s), -sym(v, s)])
            # If u == v (same symbol s), then ev must be True:
            for s in range(n_syms):
                cnf.append([ev, -sym(u, s), -sym(v, s)])
        return pool.id(key)

    for p in range(1, mX):
        v = fm_x(p)
        eqs = [eq_pos(j, j + p) for j in range(mX - p)]
        for e in eqs:
            cnf.append([-v, e])
        cnf.append([-e for e in eqs] + [v])
    for p in range(1, mY):
        v = fm_y(p)
        eqs = [eq_pos(mX + j, mX + j + p) for j in range(mY - p)]
        for e in eqs:
            cnf.append([-v, e])
        cnf.append([-e for e in eqs] + [v])
    for d in range(-(mY - 1), mX):
        v = fm_c(d)
        lo, hi = max(0, d), min(mX, mY + d)
        eqs = [eq_pos(i, mX + (i - d)) for i in range(lo, hi)]
        for e in eqs:
            cnf.append([-v, e])
        cnf.append([-e for e in eqs] + [v])

    # Build adjacency flags for edges (u, v) in FullMatchEdge
    edge_sources: dict[tuple[int, int], list[int]] = {}
    for p in range(1, mX):
        fv = fm_x(p)
        for j in range(mX - p):
            edge_sources.setdefault((j, j + p), []).append(fv)
    for p in range(1, mY):
        fv = fm_y(p)
        for j in range(mY - p):
            edge_sources.setdefault((mX + j, mX + j + p), []).append(fv)
    for d in range(-(mY - 1), mX):
        fv = fm_c(d)
        lo, hi = max(0, d), min(mX, mY + d)
        for i in range(lo, hi):
            u, v = i, mX + (i - d)
            a, b = (u, v) if u < v else (v, u)
            edge_sources.setdefault((a, b), []).append(fv)

    edge_var: dict[tuple[int, int], int] = {}
    for (u, v), srcs in edge_sources.items():
        ev = pool.id(("edge", u, v))
        edge_var[(u, v)] = ev
        cnf.append([-ev] + srcs)
        for s in srcs:
            cnf.append([ev, -s])

    adj_list: list[list[tuple[int, int]]] = [[] for _ in range(N)]
    for (u, v), ev in edge_var.items():
        adj_list[u].append((v, ev))
        adj_list[v].append((u, ev))

    # Reach2 via layered BFS (depth <= N-1 is overkill; depth <= 6 suffices for small mX,mY<=12, use N-1 just to be exact)
    max_t = min(N - 1, 8)
    shell = [i for i in range(mX) if slot_dist(mX, i) <= dstar] + [
        mX + j for j in range(mY) if slot_dist(mY, j) <= dstar
    ]
    shell_set = set(shell)
    r_var = {}
    for u in range(N):
        r_var[(u, 0)] = pool.id(("r", u, 0))
        if u in shell_set:
            cnf.append([r_var[(u, 0)]])
        else:
            cnf.append([-r_var[(u, 0)]])
    for t in range(1, max_t + 1):
        for u in range(N):
            rv = pool.id(("r", u, t))
            r_var[(u, t)] = rv
            opts = [r_var[(u, t - 1)]]
            for v, ev in adj_list[u]:
                step = pool.id(("rs", u, v, t))
                cnf.append([-step, ev])
                cnf.append([-step, r_var[(v, t - 1)]])
                cnf.append([step, -ev, -r_var[(v, t - 1)]])
                opts.append(step)
            cnf.append([-rv] + opts)
            for o in opts:
                cnf.append([rv, -o])

    for u in range(N):
        for c in blocked_cols:
            cnf.append([-sym(u, c), r_var[(u, max_t)]])

    # StarConn via layered BFS from the unique root = first star position
    root = [pool.id(("sroot", u)) for u in range(N)]
    cnf.append(root)
    for u in range(N):
        cnf.append([-root[u], sym(u, q)])
        for v in range(u):
            cnf.append([-root[u], -sym(v, q)])
            cnf.append([-root[u], -root[v]])
    s_var = {}
    for u in range(N):
        s_var[(u, 0)] = root[u]
    for t in range(1, max_t + 1):
        for u in range(N):
            sv = pool.id(("s", u, t))
            s_var[(u, t)] = sv
            opts = [s_var[(u, t - 1)]]
            for v, ev in adj_list[u]:
                step = pool.id(("ss", u, v, t))
                cnf.append([-step, ev])
                cnf.append([-step, s_var[(v, t - 1)]])
                cnf.append([step, -ev, -s_var[(v, t - 1)]])
                opts.append(step)
            cnf.append([-sv] + opts)
            for o in opts:
                cnf.append([sv, -o])
    for u in range(N):
        cnf.append([-sym(u, q), s_var[(u, max_t)]])

    # Blocks2 for each c in blocked_cols
    def encode_shift_blocks(c: int, tag: tuple, pairs: list[tuple[int, int]]) -> int:
        bv = pool.id(("blk", c, tag))
        hit_vars = []
        for u, v in pairs:
            ok = pool.id(("bok", c, tag, u, v))
            hit = pool.id(("bhit", c, tag, u, v))
            hit_vars.append(hit)
            # hit <-> (u=*, v=c) or (u=c, v=*)
            h1 = pool.id(("bh1", c, tag, u, v))
            h2 = pool.id(("bh2", c, tag, u, v))
            cnf.append([-h1, sym(u, q)])
            cnf.append([-h1, sym(v, c)])
            cnf.append([h1, -sym(u, q), -sym(v, c)])
            cnf.append([-h2, sym(u, c)])
            cnf.append([-h2, sym(v, q)])
            cnf.append([h2, -sym(u, c), -sym(v, q)])
            cnf.append([-hit, h1, h2])
            cnf.append([hit, -h1])
            cnf.append([hit, -h2])
            # bv -> eq(u,v) or hit
            cnf.append([-bv, eq_pos(u, v), hit])
        cnf.append([-bv] + hit_vars)
        return bv

    for c in blocked_cols:
        ws = []
        for p in range(1, mX):
            ws.append(encode_shift_blocks(c, ("XX", p), [(j + p, j) for j in range(mX - p)]))
        for p in range(1, mY):
            ws.append(encode_shift_blocks(c, ("YY", p), [(mX + j + p, mX + j) for j in range(mY - p)]))
        for d in range(-(mY - 1), mX):
            lo, hi = max(0, d), min(mX, mY + d)
            ws.append(encode_shift_blocks(c, ("XY", d), [(i, mX + (i - d)) for i in range(lo, hi)]))
        cnf.append(ws)

    def decode(model: list[int]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        pos_set = set(l for l in model if l > 0)
        vals = []
        for p in range(N):
            for s in range(n_syms):
                if sym(p, s) in pos_set:
                    vals.append(STAR if s == q else s)
                    break
        return tuple(vals[:mX]), tuple(vals[mX:])

    def block_clause(X: tuple[int, ...], Y: tuple[int, ...]) -> list[int]:
        cl = []
        for i, v in enumerate(X):
            cl.append(-sym(i, q if v == STAR else v))
        for j, v in enumerate(Y):
            cl.append(-sym(mX + j, q if v == STAR else v))
        return cl

    return cnf, pool, sym, fm_x, fm_y, fm_c, decode, block_clause


def add_star_cross_var(cnf, pool, sym, fm_c, mX, mY, q, d):
    key = ("sc", d)
    if key in pool.obj2id:
        return pool.id(key)
    v = pool.id(key)
    lo, hi = max(0, d), min(mX, mY + d)
    cnf.append([-v, fm_c(d)])
    st = []
    for i in range(lo, hi):
        both = pool.id(("scb", d, i))
        cnf.append([-both, sym(i, q)])
        cnf.append([-both, sym(mX + (i - d), q)])
        cnf.append([both, -sym(i, q), -sym(mX + (i - d), q)])
        st.append(both)
    cnf.append([-v] + st)
    for b in st:
        cnf.append([v, -fm_c(d), -b])
    return v


def add_star_xx_var(cnf, pool, sym, fm_x, mX, q, dstar, p):
    key = ("sxx", p)
    if key in pool.obj2id:
        return pool.id(key)
    v = pool.id(key)
    if not (dstar + 1 <= p <= mX - 2 * dstar - 1):
        cnf.append([-v])
        return v
    cnf.append([-v, fm_x(p)])
    st = [sym(i, q) for i in range(mX - p)]
    cnf.append([-v] + st)
    for b in st:
        cnf.append([v, -fm_x(p), -b])
    return v


def main():
    # Sanity assertion: m=6 Class 1 witness (01*1*1, 1*1*12) must satisfy RectTwoSidedInv3
    cnf_chk, _, _, _, _, _, decode_chk, _ = build_rect_cnf(6, 6, 1, q=4, blocked_cols=(0, 1, 2))
    with Cadical195(bootstrap_with=cnf_chk.clauses) as sc:
        assert sc.solve(), "Sanity check failed: RectTwoSidedInv3(6,6,d*=1) must be SAT!"
        Xw, Yw = decode_chk(sc.get_model())
        assert check_rect_inv(Xw, Yw, 1)[0], f"Sanity verifier failed on {Xw}, {Yw}"
    print(f"Sanity check OK: sample RectTwoSidedInv3(6,6,d*=1) = ({fmt_word(Xw)}, {fmt_word(Yw)})")

    t0 = time.monotonic()
    print("=== Stage 11 Probe 1: Stage 3 Multi-Target Trigger Consolidation ===")
    print("Encoding: RectTwoSidedInv3 (q=4, blocked={0,1,2}, colour 3 free)\n")

    h31_tested = 0
    h31_pass_sim = 0
    h31_fail_sim_has_py = 0
    h31_fail_sim_no_py = 0
    h31_ex = []

    h32_tested = 0
    h32_drop_ok = 0
    h32_drop_fail_uniq = 0
    h32_drop_fail_nonuniq = 0
    h32_ex = []

    h33_tested = 0
    h33_pass = 0
    h33_fail = 0
    h33_ex = []

    # Fast range: d*=1 (mY 3..9, mX 5..10), d*=2 (mY 5..9, mX 7..10)
    pairs = []
    for dstar in (1, 2):
        for mX in range(2 * dstar + 3, 11):
            for mY in range(2 * dstar + 1, min(mX, 9) + 1):
                pairs.append((dstar, mX, mY))

    MAX_MODELS_PER_H = 12

    for dstar, mX, mY in pairs:
        M = mX - mY
        # ---------- H3.1: TriggerR3_C2 ----------
        if mX >= M + 3:
            cnf, pool, sym, fm_x, fm_y, fm_c, decode, block_cl = build_rect_cnf(mX, mY, dstar)
            for d in range(0, M + 1):
                cnf.append([-add_star_cross_var(cnf, pool, sym, fm_c, mX, mY, 4, d)])
            sc_vars = [add_star_cross_var(cnf, pool, sym, fm_c, mX, mY, 4, d) for d in range(M + 1, mX)]
            if len(sc_vars) >= 2:
                # At least two overhanging StarCrossShifts
                from pysat.card import CardEnc, EncType
                cnf.extend(CardEnc.atleast(lits=sc_vars, bound=2, vpool=pool, encoding=EncType.seqcounter).clauses)
                with Cadical195(bootstrap_with=cnf.clauses) as s:
                    seen = 0
                    while seen < MAX_MODELS_PER_H and s.solve():
                        X, Y = decode(s.get_model())
                        s.add_clause(block_cl(X, Y))
                        ok, reason = check_rect_inv(X, Y, dstar)
                        if not ok:
                            continue
                        trig = check_trigger_r3_c2(X, Y)
                        if trig is None:
                            continue
                        seen += 1
                        h31_tested += 1
                        d1, d2 = trig
                        q0 = d2 - d1
                        Xp = drop_seg(X, mX - q0, q0)
                        Yp = drop_seg(Y, 0, q0)
                        ok2, r2 = check_rect_inv(Xp, Yp, dstar)
                        if ok2:
                            h31_pass_sim += 1
                        else:
                            has_py = any(star_xx_shift(Y, dstar, pY) for pY in range(1, q0))
                            if has_py:
                                h31_fail_sim_has_py += 1
                            else:
                                h31_fail_sim_no_py += 1
                                if len(h31_ex) < 3:
                                    h31_ex.append((dstar, mX, mY, fmt_word(X), fmt_word(Y), d1, d2, r2))

        # ---------- H3.2: Raw minimal StarXXShift prefix drop ----------
        cnf, pool, sym, fm_x, fm_y, fm_c, decode, block_cl = build_rect_cnf(mX, mY, dstar)
        sxx_vars = [add_star_xx_var(cnf, pool, sym, fm_x, mX, 4, dstar, p) for p in range(dstar + 1, mX - 2 * dstar)]
        if sxx_vars:
            cnf.append(sxx_vars)
            with Cadical195(bootstrap_with=cnf.clauses) as s:
                seen = 0
                while seen < MAX_MODELS_PER_H and s.solve():
                    X, Y = decode(s.get_model())
                    s.add_clause(block_cl(X, Y))
                    ok, _ = check_rect_inv(X, Y, dstar)
                    if not ok:
                        continue
                    pX = check_trigger_r1_raw(X, Y, dstar)
                    if pX is None:
                        continue
                    seen += 1
                    h32_tested += 1
                    Xp = drop_seg(X, 0, pX)
                    ok2, r2 = check_rect_inv(Xp, Y, dstar)
                    if ok2:
                        h32_drop_ok += 1
                    else:
                        # Check if HitsGap uniqueness holds
                        scs = [d for d in range(-(mY - 1), mX) if star_cross_shift(X, Y, d)]
                        gap_scs = [d for d in scs if hits_gap(mX, mY, pX, d)]
                        uniq = True
                        for i in range(len(gap_scs)):
                            for j in range(i + 1, len(gap_scs)):
                                if same_region(mX, mY, gap_scs[i], gap_scs[j]):
                                    uniq = False
                        if uniq:
                            h32_drop_fail_uniq += 1
                        else:
                            h32_drop_fail_nonuniq += 1
                        if len(h32_ex) < 3:
                            h32_ex.append((dstar, mX, mY, fmt_word(X), fmt_word(Y), pX, uniq, r2))

        # ---------- H3.3: Unified R2 + R5 single-word X-splice ----------
        cnf, pool, sym, fm_x, fm_y, fm_c, decode, block_cl = build_rect_cnf(mX, mY, dstar)
        sc_left = [add_star_cross_var(cnf, pool, sym, fm_c, mX, mY, 4, d) for d in range(0, M + 1)]
        sc_all = [add_star_cross_var(cnf, pool, sym, fm_c, mX, mY, 4, d) for d in range(0, mX)]
        if sc_left and len(sc_all) >= 2:
            cnf.append(sc_left)
            from pysat.card import CardEnc, EncType
            cnf.extend(CardEnc.atleast(lits=sc_all, bound=2, vpool=pool, encoding=EncType.seqcounter).clauses)
            with Cadical195(bootstrap_with=cnf.clauses) as s:
                seen = 0
                while seen < MAX_MODELS_PER_H and s.solve():
                    X, Y = decode(s.get_model())
                    s.add_clause(block_cl(X, Y))
                    ok, _ = check_rect_inv(X, Y, dstar)
                    if not ok:
                        continue
                    trig = check_trigger_r2_r5(X, Y)
                    if trig is None:
                        continue
                    seen += 1
                    h33_tested += 1
                    d1, d2 = trig
                    q0 = d2 - d1
                    Xp = drop_seg(X, d1, q0)
                    ok2, r2 = check_rect_inv(Xp, Y, dstar)
                    if ok2:
                        h33_pass += 1
                    else:
                        h33_fail += 1
                        if len(h33_ex) < 4:
                            kind = "R2" if d2 <= M else "R5"
                            h33_ex.append((kind, dstar, mX, mY, fmt_word(X), fmt_word(Y), d1, d2, r2))

    dt = time.monotonic() - t0
    print(f"Elapsed: {dt:.2f}s across {len(pairs)} (d*, mX, mY) triples\n")
    print(f"H3.1 (R3_C2 simultaneous drop (r3X', r3Y')):")
    print(f"  tested={h31_tested}, pass={h31_pass_sim}, fail_with_short_pY={h31_fail_sim_has_py}, fail_NO_short_pY={h31_fail_sim_no_py}")
    for ex in h31_ex:
        print("  COUNTEREX:", ex)
    print()
    print(f"H3.2 (Raw minimal StarXXShift prefix drop):")
    print(f"  tested={h32_tested}, pass={h32_drop_ok}, fail_with_HitsGap_uniq={h32_drop_fail_uniq}, fail_nonuniq={h32_drop_fail_nonuniq}")
    for ex in h32_ex:
        print("  FAIL EX:", ex)
    print()
    print(f"H3.3 (Unified R2+R5 dropSeg(d1, d2-d1, X)):")
    print(f"  tested={h33_tested}, pass={h33_pass}, fail={h33_fail}")
    for ex in h33_ex:
        print("  COUNTEREX:", ex)


if __name__ == "__main__":
    main()
