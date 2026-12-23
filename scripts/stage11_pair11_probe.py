#!/usr/bin/env python3
"""
Stage 11 Probe 2: Stage 4 `1+1` base case simplification feasibility probe.

Encodes `Pair11Norm` from `WordOverlapProofs/Pair/TwoSidedPair11.lean`:
  - `1 <= d*`, `2*d*+1 <= mX, mY`, `2*d*+3 <= max(mX, mY)`
  - `0 <= delta0 <= mX - 2*d* - 1`, and if `delta0 == 0` then `mY < mX`
  - `Y[d*] == '*'` (unique), `X[d* + delta0] == '*'` (unique)
  - `CrossOverlap X Y delta0`
  - `ShellReach2` on blocked colours, `Blocks` on blocked colours

Hypotheses tested:
  - H4.1: Target-free tail-period deletion on satisfiable `Pair11Norm3` (3 blocked
          colours `{0,1,2}`, `q=4` so colour `3` is free) with `max(mX, mY) >= 2*d*+5`:
          checks global `SelfOverlap` movability AND whether every long `Pair11Norm3`
          pair admits a preserving target-free tail deletion on `X`, `Y`, or both.
  - H4.2: Hypothesis slack audit on 4-blocked `Pair11Norm` (`q in {4, 5}`):
          checks whether UNSAT still holds when dropping `ShellReach2` completely,
          dropping `ShellReach2` on colour 3 only, or dropping `hfc0` (when `delta0 > 0`).
"""

from __future__ import annotations

import time

from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

TARGET = -1


def pos_dist(m: int, i: int) -> int:
    return min(i, m - 1 - i)


def delete_factor(W: tuple[int, ...], cut: int, p: int) -> tuple[int, ...]:
    return W[:cut] + W[cut + p:]


def fmt_word(W: tuple[int, ...]) -> str:
    return "".join("*" if c == TARGET else str(c) for c in W)


def self_overlap(W: tuple[int, ...], p: int) -> bool:
    m = len(W)
    return 0 < p < m and all(W[i + p] == W[i] for i in range(m - p))


def cross_overlap(X: tuple[int, ...], Y: tuple[int, ...], d: int) -> bool:
    mX, mY = len(X), len(Y)
    if mX == mY and d == 0:
        return False
    lo, hi = max(0, d), min(mX, mY + d)
    return lo < hi and all(X[i] == Y[i - d] for i in range(lo, hi))


def blocks(X: tuple[int, ...], Y: tuple[int, ...], c: int) -> bool:
    mX, mY = len(X), len(Y)
    for p in range(1, mX):
        ok, hit = True, False
        for j in range(mX - p):
            a, b = X[j + p], X[j]
            if a == b:
                continue
            if (a == TARGET and b == c) or (a == c and b == TARGET):
                hit = True
            else:
                ok = False
                break
        if ok and hit:
            return True
    for p in range(1, mY):
        ok, hit = True, False
        for j in range(mY - p):
            a, b = Y[j + p], Y[j]
            if a == b:
                continue
            if (a == TARGET and b == c) or (a == c and b == TARGET):
                hit = True
            else:
                ok = False
                break
        if ok and hit:
            return True
    for d in range(-(mY - 1), mX):
        lo, hi = max(0, d), min(mX, mY + d)
        ok, hit = True, False
        for i in range(lo, hi):
            a, b = X[i], Y[i - d]
            if a == b:
                continue
            if (a == TARGET and b == c) or (a == c and b == TARGET):
                hit = True
            else:
                ok = False
                break
        if ok and hit:
            return True
    return False


def check_pair11(
    X: tuple[int, ...],
    Y: tuple[int, ...],
    dstar: int,
    delta0: int,
    blocked_cols=(0, 1, 2),
    require_reach_cols=None,
    require_hfc0: bool = True,
) -> tuple[bool, str]:
    mX, mY = len(X), len(Y)
    if require_reach_cols is None:
        require_reach_cols = blocked_cols
    if dstar < 1 or mX < 2 * dstar + 1 or mY < 2 * dstar + 1:
        return False, "len"
    if not (mX >= 2 * dstar + 3 or mY >= 2 * dstar + 3):
        return False, "small"
    if delta0 < 0 or delta0 > mX - 2 * dstar - 1:
        return False, "delta"
    if delta0 == 0 and not (mY < mX):
        return False, "delta0_eq"
    if [i for i, v in enumerate(X) if v == TARGET] != [dstar + delta0]:
        return False, "targetX"
    if [j for j, v in enumerate(Y) if v == TARGET] != [dstar]:
        return False, "targetY"
    if require_hfc0 and not cross_overlap(X, Y, delta0):
        return False, "hfc0"
    if require_reach_cols:
        N = mX + mY
        adj: list[set[int]] = [set() for _ in range(N)]
        for p in range(1, mX):
            if self_overlap(X, p):
                for j in range(mX - p):
                    adj[j].add(j + p)
                    adj[j + p].add(j)
        for p in range(1, mY):
            if self_overlap(Y, p):
                for j in range(mY - p):
                    adj[mX + j].add(mX + j + p)
                    adj[mX + j + p].add(mX + j)
        for d in range(-(mY - 1), mX):
            if cross_overlap(X, Y, d):
                lo, hi = max(0, d), min(mX, mY + d)
                for i in range(lo, hi):
                    adj[i].add(mX + i - d)
                    adj[mX + i - d].add(i)
        shell = [i for i in range(mX) if pos_dist(mX, i) <= dstar] + [
            mX + j for j in range(mY) if pos_dist(mY, j) <= dstar
        ]
        seen = set(shell)
        stack = list(shell)
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        rset = set(require_reach_cols)
        for i in range(mX):
            if X[i] in rset and i not in seen:
                return False, "ShellReach2"
        for j in range(mY):
            if Y[j] in rset and (mX + j) not in seen:
                return False, "ShellReach2"
    for c in blocked_cols:
        if not blocks(X, Y, c):
            return False, f"Blocks({c})"
    return True, "ok"


def build_pair11_cnf(
    mX: int,
    mY: int,
    dstar: int,
    delta0: int,
    q: int,
    blocked_cols: tuple[int, ...],
    reach_cols: tuple[int, ...],
    require_hfc0: bool = True,
    exact_reach: bool = False,
):
    pool = IDPool()
    cnf = CNF()
    N = mX + mY
    n_syms = q + 1  # q = TARGET

    def sym(pos: int, s: int) -> int:
        return pool.id(("sym", pos, s))

    for pos in range(N):
        cnf.append([sym(pos, s) for s in range(n_syms)])
        for s1 in range(n_syms):
            for s2 in range(s1 + 1, n_syms):
                cnf.append([-sym(pos, s1), -sym(pos, s2)])

    # Fix unique targets: X[dstar + delta0] = *, Y[dstar] = *
    sx = dstar + delta0
    sy = mX + dstar
    for pos in range(N):
        if pos == sx or pos == sy:
            cnf.append([sym(pos, q)])
        else:
            cnf.append([-sym(pos, q)])

    def eq_pos(u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        key = ("eqp", u, v)
        if key not in pool.obj2id:
            ev = pool.id(key)
            for s in range(n_syms):
                cnf.append([-ev, -sym(u, s), sym(v, s)])
                cnf.append([-ev, sym(u, s), -sym(v, s)])
            for s in range(n_syms):
                cnf.append([ev, -sym(u, s), -sym(v, s)])
        return pool.id(key)

    # CrossOverlap X Y delta0
    if require_hfc0:
        lo, hi = max(0, delta0), min(mX, mY + delta0)
        for i in range(lo, hi):
            cnf.append([eq_pos(i, mX + (i - delta0))])

    # ShellReach2 if requested
    if reach_cols:
        fm_x = {}
        fm_y = {}
        fm_c = {}
        for p in range(1, mX):
            v = pool.id(("fmX", p))
            fm_x[p] = v
            eqs = [eq_pos(j, j + p) for j in range(mX - p)]
            for e in eqs:
                cnf.append([-v, e])
            cnf.append([-e for e in eqs] + [v])
        for p in range(1, mY):
            v = pool.id(("fmY", p))
            fm_y[p] = v
            eqs = [eq_pos(mX + j, mX + j + p) for j in range(mY - p)]
            for e in eqs:
                cnf.append([-v, e])
            cnf.append([-e for e in eqs] + [v])
        for d in range(-(mY - 1), mX):
            v = pool.id(("fmC", d))
            fm_c[d] = v
            if mX == mY and d == 0:
                cnf.append([-v])
                continue
            lo, hi = max(0, d), min(mX, mY + d)
            eqs = [eq_pos(i, mX + (i - d)) for i in range(lo, hi)]
            for e in eqs:
                cnf.append([-v, e])
            cnf.append([-e for e in eqs] + [v])

        edge_sources: dict[tuple[int, int], list[int]] = {}
        for p in range(1, mX):
            fv = fm_x[p]
            for j in range(mX - p):
                edge_sources.setdefault((j, j + p), []).append(fv)
        for p in range(1, mY):
            fv = fm_y[p]
            for j in range(mY - p):
                edge_sources.setdefault((mX + j, mX + j + p), []).append(fv)
        for d in range(-(mY - 1), mX):
            if mX == mY and d == 0:
                continue
            fv = fm_c[d]
            lo, hi = max(0, d), min(mX, mY + d)
            for i in range(lo, hi):
                a, b = i, mX + (i - d)
                if a > b:
                    a, b = b, a
                edge_sources.setdefault((a, b), []).append(fv)

        adj_list: list[list[tuple[int, int]]] = [[] for _ in range(N)]
        for (u, v), srcs in edge_sources.items():
            ev = pool.id(("edge", u, v))
            cnf.append([-ev] + srcs)
            for s in srcs:
                cnf.append([ev, -s])
            adj_list[u].append((v, ev))
            adj_list[v].append((u, ev))

        max_t = N - 1 if exact_reach else min(N - 1, 7)
        shell_set = set(
            [i for i in range(mX) if pos_dist(mX, i) <= dstar]
            + [mX + j for j in range(mY) if pos_dist(mY, j) <= dstar]
        )
        r_var = {}
        for u in range(N):
            r_var[(u, 0)] = pool.id(("r", u, 0))
            cnf.append([r_var[(u, 0)]] if u in shell_set else [-r_var[(u, 0)]])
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
            for c in reach_cols:
                cnf.append([-sym(u, c), r_var[(u, max_t)]])

    # Blocks for blocked_cols
    def encode_shift_blocks(c: int, tag: tuple, pairs: list[tuple[int, int]]) -> int:
        bv = pool.id(("blk", c, tag))
        hit_vars = []
        for u, v in pairs:
            hit = pool.id(("bhit", c, tag, u, v))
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
            hit_vars.append(hit)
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
        pos_set = {lit for lit in model if lit > 0}
        vals = []
        for p in range(N):
            for s in range(n_syms):
                if sym(p, s) in pos_set:
                    vals.append(TARGET if s == q else s)
                    break
        return tuple(vals[:mX]), tuple(vals[mX:])

    def block_clause(X: tuple[int, ...], Y: tuple[int, ...]) -> list[int]:
        return [-sym(i, q if v == TARGET else v) for i, v in enumerate(X)] + [
            -sym(mX + j, q if v == TARGET else v) for j, v in enumerate(Y)
        ]

    return cnf, decode, block_clause


def find_tail_contraction(X, Y, dstar, delta0, blocked_cols=(0, 1, 2)):
    """Check if any target-free tail factor excision preserves Pair11Norm3."""
    mX, mY = len(X), len(Y)
    sx = dstar + delta0
    sy = dstar
    # 1. Delete strictly right of sx in X (if X stays >= 2*dstar+1)
    if mX > 2 * dstar + 1:
        for p in range(1, mX - sx - dstar):
            for cut in range(sx + 1, mX - p + 1):
                Xp = delete_factor(X, cut, p)
                if check_pair11(Xp, Y, dstar, delta0, blocked_cols)[0]:
                    return ("X", cut, p)
    # 2. Delete strictly right of sy in Y
    if mY > 2 * dstar + 1:
        for p in range(1, mY - sy - dstar):
            for cut in range(sy + 1, mY - p + 1):
                Yp = delete_factor(Y, cut, p)
                if check_pair11(X, Yp, dstar, delta0, blocked_cols)[0]:
                    return ("Y", cut, p)
    # 3. Simultaneous right-tail delete of same p
    if mX > 2 * dstar + 1 and mY > 2 * dstar + 1:
        for p in range(1, min(mX - sx - dstar, mY - sy - dstar)):
            for cutX in range(sx + 1, mX - p + 1):
                Xp = delete_factor(X, cutX, p)
                for cutY in range(sy + 1, mY - p + 1):
                    Yp = delete_factor(Y, cutY, p)
                    if check_pair11(Xp, Yp, dstar, delta0, blocked_cols)[0]:
                        return ("XY", (cutX, cutY), p)
    return None


def main():
    # Sanity assertion: m=7 Class 2 witness (00*0010, 0200*00) has (d*=2, mX=7, mY=7, delta0=2)
    cnf_chk, dec_chk, _ = build_pair11_cnf(7, 7, 2, 2, q=4, blocked_cols=(0, 1, 2), reach_cols=(0, 1, 2))
    with Cadical195(bootstrap_with=cnf_chk.clauses) as sc:
        assert sc.solve(), "Sanity check failed: Pair11Norm3(7,7,d*=2,delta0=2) must be SAT!"
        Xw, Yw = dec_chk(sc.get_model())
        assert check_pair11(Xw, Yw, 2, 2, (0, 1, 2))[0], f"Sanity verifier failed on {Xw}, {Yw}"
    print(f"Sanity check OK: sample Pair11Norm3(7,7,d*=2,d0=2) = ({fmt_word(Xw)}, {fmt_word(Yw)})")

    t0 = time.monotonic()
    print("=== Stage 11 Probe 2: Stage 4 `1+1` Base Case Simplification ===\n")

    # ---------- H4.1: Target-free tail contraction on Pair11Norm3 ----------
    print("--- H4.1: Target-free tail contraction on Pair11Norm3 (q=4, blocked={0,1,2}) ---")
    h41_total = 0
    h41_has_global_fm = 0
    h41_contractible = 0
    h41_irred = 0
    h41_ex = []
    for dstar in (1, 2):
        for mX in range(2 * dstar + 3, 2 * dstar + 7):
            for mY in range(2 * dstar + 1, min(mX, 2 * dstar + 6) + 1):
                if max(mX, mY) < 2 * dstar + 5:
                    continue
                for delta0 in range(0, mX - 2 * dstar):
                    if delta0 == 0 and not (mY < mX):
                        continue
                    cnf, decode, block_cl = build_pair11_cnf(
                        mX, mY, dstar, delta0, q=4, blocked_cols=(0, 1, 2), reach_cols=(0, 1, 2)
                    )
                    with Cadical195(bootstrap_with=cnf.clauses) as s:
                        seen = 0
                        while seen < 6 and s.solve():
                            X, Y = decode(s.get_model())
                            s.add_clause(block_cl(X, Y))
                            if not check_pair11(X, Y, dstar, delta0, (0, 1, 2))[0]:
                                continue
                            seen += 1
                            h41_total += 1
                            # Check two-sided global SelfOverlap moving target symbol '*'
                            sx = dstar + delta0
                            sy = dstar
                            if any(self_overlap(X, p) and (sx + p < mX or p <= sx) for p in range(1, mX)) or any(
                                self_overlap(Y, p) and (sy + p < mY or p <= sy) for p in range(1, mY)
                            ):
                                h41_has_global_fm += 1
                            tc = find_tail_contraction(X, Y, dstar, delta0, (0, 1, 2))
                            if tc is not None:
                                h41_contractible += 1
                            else:
                                h41_irred += 1
                                if len(h41_ex) < 3:
                                    h41_ex.append((dstar, mX, mY, delta0, fmt_word(X), fmt_word(Y)))

    print(f"  tested={h41_total}, global_so_hits_target={h41_has_global_fm}, tail_contractible={h41_contractible}, irreducible={h41_irred}")
    for ex in h41_ex:
        print("  IRRED EX:", ex)
    print()

    # ---------- H4.2: Hypothesis slack audit on 4-blocked Pair11Norm ----------
    print("--- H4.2: Hypothesis slack audit on 4-blocked Pair11Norm ---")
    modes = [
        ("NO_REACH (all 4 cols)", (), True, 4),
        ("REACH_{0,1,2} only (q=4)", (0, 1, 2), True, 4),
        ("REACH_{0,1} only (q=4)", (0, 1), True, 4),
        ("NO_HFC0 (with full REACH, q=4)", (0, 1, 2, 3), False, 4),
        ("NO_REACH (q=5, 4 blocked)", (), True, 5),
        ("NO_REACH_NO_HFC0 (q=4)", (), False, 4),
    ]
    for label, rcols, hfc0, q in modes:
        sat_cnt = 0
        unsat_cnt = 0
        first_sat = None
        for dstar in (1, 2):
            for mX in range(2 * dstar + 1, 2 * dstar + 6):
                for mY in range(2 * dstar + 1, 2 * dstar + 6):
                    if max(mX, mY) < 2 * dstar + 3:
                        continue
                    for delta0 in range(0, mX - 2 * dstar):
                        if delta0 == 0 and not (mY < mX):
                            continue
                        if not hfc0 and delta0 == 0:
                            continue
                        cnf, decode, _ = build_pair11_cnf(
                            mX, mY, dstar, delta0, q=q,
                            blocked_cols=(0, 1, 2, 3), reach_cols=rcols,
                            require_hfc0=hfc0, exact_reach=True,
                        )
                        with Cadical195(bootstrap_with=cnf.clauses) as s:
                            if s.solve():
                                X, Y = decode(s.get_model())
                                ok, r = check_pair11(X, Y, dstar, delta0, (0, 1, 2, 3), rcols, hfc0)
                                if not ok:
                                    raise AssertionError(f"Model failed verifier: {label} {r}")
                                sat_cnt += 1
                                if first_sat is None:
                                    first_sat = (dstar, mX, mY, delta0, fmt_word(X), fmt_word(Y))
                            else:
                                unsat_cnt += 1
        print(f"  {label:32s}: SAT={sat_cnt:3d}, UNSAT={unsat_cnt:3d}" + (f"  first_SAT={first_sat}" if first_sat else ""))

    dt = time.monotonic() - t0
    print(f"\nElapsed: {dt:.2f}s")


if __name__ == "__main__":
    main()
