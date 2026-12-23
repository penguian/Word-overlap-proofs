#!/usr/bin/env python3
"""
Stage 11 Probe: H3.2 Closure Ablation for `¬ Blocks (dropPrefix pX X) Y 0`.

Tests whether `¬ Blocks (dropPrefix pX X) Y 0` (where `dropPrefix pX X = delete_factor(X, mX - pX, pX)
== delete_factor(X, 0, pX)` under `SelfOverlap X pX`) is already absurd under an ablated
subset of `TwoSidedInv`, across three scenarios from `MultiTargetSelfPeriod.lean`:

  (A) General `r1_e1e2_blocks_absurd`:
      `HasMinTargetDist dstar`, `mY ≤ mX`, minimal `TargetSelfOverlap X dstar pX`
      (`mX - pX < pX`, `2*dstar+1 ≤ mX - pX`), `hgap_uniq`, minimal
      `TargetSelfOverlap Y dstar q0`, `mX - pX < mY - q0`.
  (B) Caller 1 (`r1_hno_k_c3_contract` / `r1_crossBlocks_neg_contract`):
      (A) + `mX - pX < q0`, `CrossBlocks X Y 0 delta` (`delta < 0`) with gap witness
      and `honly` (`mX - pX ≤ x' < pX`), and `CrossOverlap X Y dL` (`dL < delta`).
  (C) Callers 2 & 3 (`r1_both_gap_dv_lt_s_contract` / `r1_both_gap_rem_lt_mus_contract`):
      (A) + `SelfBlocks X 0 s` with both-gap witness (`mX - pX ≤ u`, `u + s < pX`,
      `X[u] = *`, `X[u + s] = 0`, and `hboth` restricting witnesses to the gap),
      `d_u < 0 < mX - mY < d_v`, `TargetCrossOverlap` + `HitsGap` for both `d_u, d_v`,
      `0 ≤ u - d_u < mY`, `0 ≤ u + s - d_v < mY`, `pX ≤ d_v - d_u`, `mY ≤ u + s - d_u`.

Uses EXACT cutset-based CEGAR for `hreach` (`ShellReach2`) and `hsconn` (`TargetConn`) —
no BFS depth cap — so every UNSAT is mathematically exact for the tested `(mX, mY, pX, q0)`
and every SAT model is independently verified in pure Python.

Ablation levels:
  - Level 0: no `hreach`, no `hsconn`, blocked = {0}
  - Level 1: `hreach` on {0}, no `hsconn`, blocked = {0}
  - Level 2: `hreach` on {0} + `hsconn`, blocked = {0}
  - Level 3: `hreach` on {0, 1} + `hsconn`, blocked = {0, 1}  (q in {3, 4})
  - Level 4: `hreach` on {0, 1, 2} + `hsconn`, blocked = {0, 1, 2}  (q = 4)
"""

from __future__ import annotations

import argparse
import sys
import time
from dataclasses import dataclass
from pathlib import Path

from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from sat_timeout import CancellableCegarWorker  # noqa: E402
from stage11_multi_target_triggers import (  # noqa: E402
    TARGET,
    blocks,
    delete_factor,
    fmt_word,
    hits_gap,
    pos_dist,
    same_region,
    self_overlap,
    target_self_overlap,
)


# ---------------------------------------------------------------------------
# Exact pure-Python verifiers matching MultiTargetDefs.lean & MaskedWordDefs.lean
# ---------------------------------------------------------------------------

def cross_overlap_exact(X: tuple[int, ...], Y: tuple[int, ...], d: int) -> bool:
    mX, mY = len(X), len(Y)
    if mX == mY and d == 0:
        return False
    lo = max(0, d)
    hi = min(mX, mY + d)
    return lo < hi and all(X[i] == Y[i - d] for i in range(lo, hi))


def target_cross_overlap_exact(X: tuple[int, ...], Y: tuple[int, ...], d: int) -> bool:
    if not cross_overlap_exact(X, Y, d):
        return False
    mX, mY = len(X), len(Y)
    lo = max(0, d)
    hi = min(mX, mY + d)
    return any(X[i] == TARGET and Y[i - d] == TARGET for i in range(lo, hi))


def self_blocks(W: tuple[int, ...], c: int, s: int) -> bool:
    m = len(W)
    if not (0 < s < m):
        return False
    hit = False
    for j in range(m - s):
        a, b = W[j], W[j + s]
        if a == b:
            continue
        if (a == TARGET and b == c) or (a == c and b == TARGET):
            hit = True
        else:
            return False
    return hit


def cross_blocks(X: tuple[int, ...], Y: tuple[int, ...], c: int, d: int) -> bool:
    mX, mY = len(X), len(Y)
    lo, hi = max(0, d), min(mX, mY + d)
    if lo >= hi:
        return False
    hit = False
    for i in range(lo, hi):
        a, b = X[i], Y[i - d]
        if a == b:
            continue
        if (a == TARGET and b == c) or (a == c and b == TARGET):
            hit = True
        else:
            return False
    return hit


def build_adj(X: tuple[int, ...], Y: tuple[int, ...]) -> list[set[int]]:
    mX, mY = len(X), len(Y)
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
        if cross_overlap_exact(X, Y, d):
            lo, hi = max(0, d), min(mX, mY + d)
            for i in range(lo, hi):
                u, v = i, mX + (i - d)
                adj[u].add(v)
                adj[v].add(u)
    return adj


def comp_of(adj: list[set[int]], start: int) -> set[int]:
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def reachable_set(adj: list[set[int]], starts: list[int]) -> set[int]:
    seen = set(starts)
    stack = list(starts)
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def verify_base_inv(
    X: tuple[int, ...],
    Y: tuple[int, ...],
    dstar: int,
    blocked_cols: tuple[int, ...],
    reach_cols: tuple[int, ...],
    use_sconn: bool,
) -> tuple[bool, str]:
    mX, mY = len(X), len(Y)
    if dstar < 1 or mX < 2 * dstar + 1 or mY < 2 * dstar + 1 or mY > mX:
        return False, "dims"
    if mX == mY and X == Y:
        return False, "eq_sq"
    SX = [i for i, v in enumerate(X) if v == TARGET]
    SY = [j for j, v in enumerate(Y) if v == TARGET]
    if not SX or not SY:
        return False, "not_two_sided"
    min_d = min([pos_dist(mX, i) for i in SX] + [pos_dist(mY, j) for j in SY])
    if min_d != dstar:
        return False, f"dstar={min_d}"
    for c in blocked_cols:
        if not blocks(X, Y, c):
            return False, f"Blocks({c})"
    if reach_cols or use_sconn:
        adj = build_adj(X, Y)
        if use_sconn:
            target_nodes = SX + [mX + j for j in SY]
            if not set(target_nodes).issubset(comp_of(adj, target_nodes[0])):
                return False, "TargetConn"
        if reach_cols:
            shell = [i for i in range(mX) if pos_dist(mX, i) <= dstar] + [
                mX + j for j in range(mY) if pos_dist(mY, j) <= dstar
            ]
            rs = reachable_set(adj, shell)
            rset = set(reach_cols)
            for i in range(mX):
                if X[i] in rset and i not in rs:
                    return False, "ShellReach2"
            for j in range(mY):
                if Y[j] in rset and (mX + j) not in rs:
                    return False, "ShellReach2"
    return True, "ok"


def verify_scenario_A(X, Y, dstar, pX, q0) -> tuple[bool, str]:
    mX, mY = len(X), len(Y)
    rem = mX - pX
    if not (mY <= mX and 2 * dstar + 1 <= rem and rem < pX and rem < mY - q0):
        return False, "A_bounds"
    if not target_self_overlap(X, dstar, pX):
        return False, "A_sxx"
    if any(self_overlap(X, p) for p in range(1, pX)):
        return False, "A_pX_min"
    if not target_self_overlap(Y, dstar, q0):
        return False, "A_syy"
    if any(self_overlap(Y, p) for p in range(1, q0)):
        return False, "A_q0_min"
    gap_scs = [
        d for d in range(-(mY - 1), mX)
        if hits_gap(mX, mY, pX, d) and target_cross_overlap_exact(X, Y, d)
    ]
    for i in range(len(gap_scs)):
        for j in range(i + 1, len(gap_scs)):
            if same_region(mX, mY, gap_scs[i], gap_scs[j]):
                return False, f"A_gap_uniq({gap_scs[i]},{gap_scs[j]})"
    return True, "ok"


def find_scenario_B_witness(X, Y, pX, q0) -> dict | None:
    mX, mY = len(X), len(Y)
    rem = mX - pX
    if not (rem < q0):
        return None
    for delta in range(-(mY - 1), 0):
        if not cross_blocks(X, Y, 0, delta):
            continue
        lo, hi = max(0, delta), min(mX, mY + delta)
        wits = []
        ok_only = True
        for x in range(lo, hi):
            y = x - delta
            a, b = X[x], Y[y]
            if (a == TARGET and b == 0) or (a == 0 and b == TARGET):
                wits.append((x, y))
                if not (rem <= x < pX):
                    ok_only = False
                    break
        if not ok_only or not wits:
            continue
        dLs = [dL for dL in range(-(mY - 1), delta) if cross_overlap_exact(X, Y, dL)]
        if dLs:
            # Also check stronger r1_hno_k_c3_contract conditions
            x0, j_lo = wits[0]
            bound = -delta
            dL = dLs[-1]
            step = delta - dL
            j_hi = j_lo + step
            hno_k_ok = (
                bound >= 1
                and step > 0
                and j_hi < mY
                and rem <= j_lo
                and j_lo + rem <= mY
                and all(X[x] == Y[x + bound] for x in range(x0))
                and all(
                    Y[k] == Y[k + step]
                    or (Y[k] == TARGET and Y[k + step] == 0)
                    or (Y[k] == 0 and Y[k + step] == TARGET)
                    for k in range(bound, mY - step)
                )
            )
            return {
                "delta": delta,
                "dL": dL,
                "step": step,
                "wits": wits,
                "hno_k_c3_exact": hno_k_ok,
            }
    return None


def find_scenario_C_witness(X, Y, pX) -> dict | None:
    mX, mY = len(X), len(Y)
    rem = mX - pX
    M = mX - mY
    scs_neg = [d for d in range(-(mY - 1), 0) if hits_gap(mX, mY, pX, d) and target_cross_overlap_exact(X, Y, d)]
    scs_pos = [d for d in range(M + 1, mX) if hits_gap(mX, mY, pX, d) and target_cross_overlap_exact(X, Y, d)]
    if not scs_neg or not scs_pos:
        return None
    for s in range(1, mX):
        if not self_blocks(X, 0, s):
            continue
        ok_both = True
        wits = []
        for u in range(mX - s):
            a, b = X[u], X[u + s]
            if (a == TARGET and b == 0) or (a == 0 and b == TARGET):
                if not (rem <= u and u + s < pX):
                    ok_both = False
                    break
                if a == TARGET and b == 0:
                    wits.append(u)
        if not ok_both or not wits:
            continue
        for u in wits:
            for d_u in scs_neg:
                j_u = u - d_u
                if not (0 <= j_u < mY):
                    continue
                if not (mY <= u + s - d_u):
                    continue
                for d_v in scs_pos:
                    j_v = (u + s) - d_v
                    if not (0 <= j_v < mY):
                        continue
                    if not (pX <= d_v - d_u):
                        continue
                    dv_lt_s = d_v < s
                    rem_lt_mus = mX < mY + d_u + s
                    hmid_only = all(
                        u < d and d + mY <= u + s
                        for d in range(0, M + 1)
                        if cross_overlap_exact(X, Y, d)
                    )
                    return {
                        "s": s,
                        "u": u,
                        "d_u": d_u,
                        "d_v": d_v,
                        "j_u": j_u,
                        "j_v": j_v,
                        "dv_lt_s": dv_lt_s,
                        "rem_lt_mus": rem_lt_mus,
                        "hmid_only": hmid_only,
                    }
    return None


# ---------------------------------------------------------------------------
# SAT Encoder with EXACT cutset CEGAR for ShellReach2 and TargetConn
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LevelCfg:
    level: int
    blocked_cols: tuple[int, ...]
    reach_cols: tuple[int, ...]
    use_sconn: bool
    qs: tuple[int, ...]


LEVELS = [
    LevelCfg(0, (0,), (), False, (4,)),
    LevelCfg(1, (0,), (0,), False, (4,)),
    LevelCfg(2, (0,), (0,), True, (4,)),
    LevelCfg(3, (0, 1), (0, 1), True, (3, 4)),
    LevelCfg(4, (0, 1, 2), (0, 1, 2), True, (4,)),
]


class MaskedPairEncoder:
    def __init__(self, mX: int, mY: int, dstar: int, pX: int, q0: int, q: int, cfg: LevelCfg):
        self.mX, self.mY, self.dstar, self.pX, self.q0, self.q, self.cfg = mX, mY, dstar, pX, q0, q, cfg
        self.rem = mX - pX
        self.N = mX + mY
        self.n_syms = q + 1  # 0..q-1 colours, q = TARGET
        self.pool = IDPool()
        self.cnf = CNF()

        # Precompute mapping from edge endpoint pairs to fm vars for cutset clauses
        self.fm_x_vars: dict[int, int] = {}
        self.fm_y_vars: dict[int, int] = {}
        self.fm_c_vars: dict[int, int] = {}
        self.fm_edges: list[tuple[int, list[tuple[int, int]]]] = []

        self._build_base()

    def sym(self, pos: int, s: int) -> int:
        return self.pool.id(("sym", pos, s))

    def eq_pos(self, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        key = ("eqp", u, v)
        if key not in self.pool.obj2id:
            ev = self.pool.id(key)
            for s in range(self.n_syms):
                self.cnf.append([-ev, -self.sym(u, s), self.sym(v, s)])
                self.cnf.append([-ev, self.sym(u, s), -self.sym(v, s)])
                self.cnf.append([ev, -self.sym(u, s), -self.sym(v, s)])
        return self.pool.id(key)

    def hit_var(self, c: int, u: int, v: int) -> int:
        key = ("hit", c, u, v)
        if key not in self.pool.obj2id:
            hv = self.pool.id(key)
            h1 = self.pool.id(("h1", c, u, v))
            h2 = self.pool.id(("h2", c, u, v))
            q = self.q
            self.cnf.append([-h1, self.sym(u, q)])
            self.cnf.append([-h1, self.sym(v, c)])
            self.cnf.append([h1, -self.sym(u, q), -self.sym(v, c)])
            self.cnf.append([-h2, self.sym(u, c)])
            self.cnf.append([-h2, self.sym(v, q)])
            self.cnf.append([h2, -self.sym(u, c), -self.sym(v, q)])
            self.cnf.append([-hv, h1, h2])
            self.cnf.append([hv, -h1])
            self.cnf.append([hv, -h2])
        return self.pool.id(key)

    def target_cross_var(self, d: int) -> int:
        key = ("sc", d)
        if key in self.pool.obj2id:
            return self.pool.id(key)
        v = self.pool.id(key)
        if self.mX == self.mY and d == 0:
            self.cnf.append([-v])
            return v
        fv = self.fm_c_vars[d]
        lo, hi = max(0, d), min(self.mX, self.mY + d)
        self.cnf.append([-v, fv])
        st = []
        for i in range(lo, hi):
            both = self.pool.id(("scb", d, i))
            self.cnf.append([-both, self.sym(i, self.q)])
            self.cnf.append([-both, self.sym(self.mX + (i - d), self.q)])
            self.cnf.append([both, -self.sym(i, self.q), -self.sym(self.mX + (i - d), self.q)])
            st.append(both)
        self.cnf.append([-v] + st)
        for b in st:
            self.cnf.append([v, -fv, -b])
        return v

    def encode_shift_blocks_pos(self, c: int, tag: tuple, pairs: list[tuple[int, int]]) -> int:
        bv = self.pool.id(("blkp", c, tag))
        hit_vars = []
        for u, v in pairs:
            hv = self.hit_var(c, u, v)
            hit_vars.append(hv)
            self.cnf.append([-bv, self.eq_pos(u, v), hv])
        self.cnf.append([-bv] + hit_vars)
        return bv

    def forbid_shift_blocks(self, c: int, tag: tuple, pairs: list[tuple[int, int]]) -> None:
        all_no_hit = self.pool.id(("anh", c, tag))
        bads = []
        q = self.q
        for u, v in pairs:
            # all_no_hit -> not hit(c, u, v)
            self.cnf.append([-all_no_hit, -self.sym(u, q), -self.sym(v, c)])
            self.cnf.append([-all_no_hit, -self.sym(u, c), -self.sym(v, q)])
            # bad -> not eq(u, v) and not hit(c, u, v)
            bad = self.pool.id(("bad", c, tag, u, v))
            self.cnf.append([-bad, -self.eq_pos(u, v)])
            self.cnf.append([-bad, -self.sym(u, q), -self.sym(v, c)])
            self.cnf.append([-bad, -self.sym(u, c), -self.sym(v, q)])
            bads.append(bad)
        self.cnf.append([all_no_hit] + bads)

    def _build_base(self) -> None:
        mX, mY, dstar, pX, q0, q = self.mX, self.mY, self.dstar, self.pX, self.q0, self.q
        N, n_syms = self.N, self.n_syms
        cnf, pool = self.cnf, self.pool

        # Exactly one symbol per position
        for pos in range(N):
            cnf.append([self.sym(pos, s) for s in range(n_syms)])
            for s1 in range(n_syms):
                for s2 in range(s1 + 1, n_syms):
                    cnf.append([-self.sym(pos, s1), -self.sym(pos, s2)])

        # HasMinTargetDist
        for i in range(mX):
            if pos_dist(mX, i) < dstar:
                cnf.append([-self.sym(i, q)])
        for j in range(mY):
            if pos_dist(mY, j) < dstar:
                cnf.append([-self.sym(mX + j, q)])
        at_dstar = [self.sym(i, q) for i in range(mX) if pos_dist(mX, i) == dstar] + [
            self.sym(mX + j, q) for j in range(mY) if pos_dist(mY, j) == dstar
        ]
        cnf.append(at_dstar)

        # Two-sided (TargetSelfOverlap + htargetY already implies |S| >= 3)
        cnf.append([self.sym(i, q) for i in range(mX)])
        cnf.append([self.sym(mX + j, q) for j in range(mY)])

        # Equal-length inequality
        if mX == mY:
            neq_lits = []
            for i in range(mX):
                diff = pool.id(("diff", i))
                neq_lits.append(diff)
                for s in range(n_syms):
                    cnf.append([-diff, -self.sym(i, s), -self.sym(mX + i, s)])
            cnf.append(neq_lits)

        # SelfOverlap X, SelfOverlap Y, CrossOverlap
        for p in range(1, mX):
            v = pool.id(("fmX", p))
            self.fm_x_vars[p] = v
            eqs = [self.eq_pos(j, j + p) for j in range(mX - p)]
            for e in eqs:
                cnf.append([-v, e])
            cnf.append([-e for e in eqs] + [v])
            self.fm_edges.append((v, [(j, j + p) for j in range(mX - p)]))

        for p in range(1, mY):
            v = pool.id(("fmY", p))
            self.fm_y_vars[p] = v
            eqs = [self.eq_pos(mX + j, mX + j + p) for j in range(mY - p)]
            for e in eqs:
                cnf.append([-v, e])
            cnf.append([-e for e in eqs] + [v])
            self.fm_edges.append((v, [(mX + j, mX + j + p) for j in range(mY - p)]))

        for d in range(-(mY - 1), mX):
            v = pool.id(("fmC", d))
            self.fm_c_vars[d] = v
            if mX == mY and d == 0:
                cnf.append([-v])
                continue
            lo, hi = max(0, d), min(mX, mY + d)
            eqs = [self.eq_pos(i, mX + (i - d)) for i in range(lo, hi)]
            for e in eqs:
                cnf.append([-v, e])
            cnf.append([-e for e in eqs] + [v])
            self.fm_edges.append((v, [(i, mX + (i - d)) for i in range(lo, hi)]))

        # Blocks for blocked colours
        for c in self.cfg.blocked_cols:
            ws = []
            for p in range(1, mX):
                ws.append(self.encode_shift_blocks_pos(c, ("XX", p), [(j + p, j) for j in range(mX - p)]))
            for p in range(1, mY):
                ws.append(self.encode_shift_blocks_pos(c, ("YY", p), [(mX + j + p, mX + j) for j in range(mY - p)]))
            for d in range(-(mY - 1), mX):
                lo, hi = max(0, d), min(mX, mY + d)
                ws.append(self.encode_shift_blocks_pos(c, ("XY", d), [(i, mX + (i - d)) for i in range(lo, hi)]))
            cnf.append(ws)

        # Scenario (A) constraints (always included)
        # Minimal TargetSelfOverlap X dstar pX
        cnf.append([self.fm_x_vars[pX]])
        cnf.append([self.sym(i, q) for i in range(mX - pX)])
        for p in range(1, pX):
            cnf.append([-self.fm_x_vars[p]])

        # Minimal TargetSelfOverlap Y dstar q0
        cnf.append([self.fm_y_vars[q0]])
        cnf.append([self.sym(mX + j, q) for j in range(mY - q0)])
        for p in range(1, q0):
            cnf.append([-self.fm_y_vars[p]])

        # hgap_uniq
        gap_ds = [d for d in range(-(mY - 1), mX) if hits_gap(mX, mY, pX, d)]
        sc_vars = {d: self.target_cross_var(d) for d in gap_ds}
        for i in range(len(gap_ds)):
            for j in range(i + 1, len(gap_ds)):
                d1, d2 = gap_ds[i], gap_ds[j]
                if same_region(mX, mY, d1, d2):
                    cnf.append([-sc_vars[d1], -sc_vars[d2]])

        # Static 1-step pruning for ShellReach2 (helps CEGAR converge super fast)
        shell_set = {
            i for i in range(mX) if pos_dist(mX, i) <= dstar
        } | {
            mX + j for j in range(mY) if pos_dist(mY, j) <= dstar
        }
        if self.cfg.reach_cols:
            inc_fms: list[list[int]] = [[] for _ in range(N)]
            for fv, pairs in self.fm_edges:
                for a, b in pairs:
                    inc_fms[a].append(fv)
                    inc_fms[b].append(fv)
            for u in range(N):
                if u not in shell_set:
                    fms_u = list(dict.fromkeys(inc_fms[u]))
                    for c in self.cfg.reach_cols:
                        cnf.append([-self.sym(u, c)] + fms_u)

    def add_scenario_B(self) -> None:
        """Add Scenario (B): CrossBlocks X Y 0 delta (delta < 0, honly in gap) + CrossOverlap dL < delta."""
        mX, mY, pX, rem, q = self.mX, self.mY, self.pX, self.rem, self.q
        opts = []
        # Need at least one dL < delta, so delta >= -(mY - 2)
        for delta in range(-(mY - 2), 0):
            lo, hi = max(0, delta), min(mX, mY + delta)
            gap_pairs = [(i, mX + (i - delta)) for i in range(lo, hi) if rem <= i < pX]
            if not gap_pairs:
                continue
            bv = self.pool.id(("scenB", delta))
            all_pairs = [(i, mX + (i - delta)) for i in range(lo, hi)]
            # bv -> CrossBlocks X Y 0 delta
            for u, v in all_pairs:
                self.cnf.append([-bv, self.eq_pos(u, v), self.hit_var(0, u, v)])
            # bv -> witness in gap
            self.cnf.append([-bv] + [self.hit_var(0, u, v) for u, v in gap_pairs])
            # bv -> honly (no witness outside gap)
            for i in range(lo, hi):
                if not (rem <= i < pX):
                    u, v = i, mX + (i - delta)
                    self.cnf.append([-bv, -self.sym(u, q), -self.sym(v, 0)])
                    self.cnf.append([-bv, -self.sym(u, 0), -self.sym(v, q)])
            # bv -> exists dL < delta, CrossOverlap X Y dL
            dL_vars = [self.fm_c_vars[dL] for dL in range(-(mY - 1), delta)]
            self.cnf.append([-bv] + dL_vars)
            opts.append(bv)
        self.cnf.append(opts)

    def add_scenario_C(self) -> None:
        """Add Scenario (C): SelfBlocks X 0 s (both-gap witness + hboth) + d_u < 0 < M < d_v hitting gap."""
        mX, mY, pX, rem, q = self.mX, self.mY, self.pX, self.rem, self.q
        M = mX - mY
        # Candidate (s, u) with rem <= u, u + s < pX
        su_opts = []
        scs_neg = [d for d in range(-(mY - 1), 0) if hits_gap(mX, mY, pX, d)]
        scs_pos = [d for d in range(M + 1, mX) if hits_gap(mX, mY, pX, d)]
        if not scs_neg or not scs_pos:
            self.cnf.append([])
            return
        for s in range(1, pX - rem):
            # Possible u with rem <= u and u + s < pX
            for u in range(rem, pX - s):
                # Check if there exist valid (d_u, d_v) for this (s, u)
                valid_du = [
                    d_u for d_u in scs_neg
                    if 0 <= u - d_u < mY and mY <= u + s - d_u
                ]
                valid_dv = [
                    d_v for d_v in scs_pos
                    if 0 <= (u + s) - d_v < mY
                ]
                du_dv_pairs = [
                    (d_u, d_v) for d_u in valid_du for d_v in valid_dv
                    if pX <= d_v - d_u
                ]
                if not du_dv_pairs:
                    continue
                sv = self.pool.id(("scenC_su", s, u))
                # SelfBlocks X 0 s
                for j in range(mX - s):
                    self.cnf.append([-sv, self.eq_pos(j, j + s), self.hit_var(0, j, j + s)])
                # X[u] = *, X[u+s] = 0
                self.cnf.append([-sv, self.sym(u, q)])
                self.cnf.append([-sv, self.sym(u + s, 0)])
                # hboth: no witness outside [rem, pX)
                for j in range(mX - s):
                    if not (rem <= j and j + s < pX):
                        self.cnf.append([-sv, -self.sym(j, q), -self.sym(j + s, 0)])
                        self.cnf.append([-sv, -self.sym(j, 0), -self.sym(j + s, q)])
                # At least one valid (d_u, d_v) pair has both TargetCrossOverlap
                pv_list = []
                for d_u, d_v in du_dv_pairs:
                    pv = self.pool.id(("scenC_dd", s, u, d_u, d_v))
                    self.cnf.append([-pv, self.target_cross_var(d_u)])
                    self.cnf.append([-pv, self.target_cross_var(d_v)])
                    pv_list.append(pv)
                self.cnf.append([-sv] + pv_list)
                su_opts.append(sv)
        if not su_opts:
            self.cnf.append([])
        else:
            self.cnf.append(su_opts)

    def forbid_blocks_r1x(self) -> None:
        rem, mY = self.rem, self.mY
        mX = self.mX
        # dropPrefix pX X = X[0..rem-1]
        for p in range(1, rem):
            self.forbid_shift_blocks(0, ("r1XX", p), [(j + p, j) for j in range(rem - p)])
        for p in range(1, mY):
            self.forbid_shift_blocks(0, ("r1YY", p), [(mX + j + p, mX + j) for j in range(mY - p)])
        for d in range(-(mY - 1), rem):
            lo, hi = max(0, d), min(rem, mY + d)
            self.forbid_shift_blocks(0, ("r1XY", d), [(i, mX + (i - d)) for i in range(lo, hi)])

    def decode(self, model: list[int]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        pos_set = {lit for lit in model if lit > 0}
        vals = []
        for p in range(self.N):
            for s in range(self.n_syms):
                if self.sym(p, s) in pos_set:
                    vals.append(TARGET if s == self.q else s)
                    break
        return tuple(vals[:self.mX]), tuple(vals[self.mX:])

    def cut_fms(self, comp: set[int]) -> list[int]:
        out = []
        for fv, pairs in self.fm_edges:
            for a, b in pairs:
                if (a in comp) != (b in comp):
                    out.append(fv)
                    break
        return out

    def solve_exact(self, deadline: float | None = None) -> tuple[str, tuple[tuple[int, ...], tuple[int, ...]] | None, int]:
        """Return ('SAT', (X, Y), cuts), ('UNSAT', None, cuts), or ('TIMEOUT', None, cuts)."""
        if any(len(cl) == 0 for cl in self.cnf.clauses):
            return "UNSAT", None, 0
        mX, mY, dstar = self.mX, self.mY, self.dstar
        shell = [i for i in range(mX) if pos_dist(mX, i) <= dstar] + [
            mX + j for j in range(mY) if pos_dist(mY, j) <= dstar
        ]
        shell_set = set(shell)
        rset = set(self.cfg.reach_cols)
        use_sconn = self.cfg.use_sconn

        cuts = 0
        with Cadical195(bootstrap_with=self.cnf.clauses) as solver:
            while True:
                if deadline is not None and time.monotonic() > deadline:
                    return "TIMEOUT", None, cuts
                if not solver.solve():
                    return "UNSAT", None, cuts
                model = solver.get_model()
                X, Y = self.decode(model)
                if not rset and not use_sconn:
                    return "SAT", (X, Y), cuts

                adj = build_adj(X, Y)
                added = False

                # Check TargetConn
                if use_sconn:
                    targets = [i for i, v in enumerate(X) if v == TARGET] + [
                        mX + j for j, v in enumerate(Y) if v == TARGET
                    ]
                    c0 = comp_of(adj, targets[0])
                    bad_t = [u for u in targets if u not in c0]
                    if bad_t:
                        # Add cutset clause for component of targets[0] vs first disconnected target
                        fms_cut = self.cut_fms(c0)
                        solver.add_clause([-self.sym(targets[0], self.q), -self.sym(bad_t[0], self.q)] + fms_cut)
                        cuts += 1
                        added = True

                # Check ShellReach2
                if rset:
                    rs = reachable_set(adj, shell)
                    seen_bad_comps: list[set[int]] = []
                    for u in range(self.N):
                        val = X[u] if u < mX else Y[u - mX]
                        if val in rset and u not in rs:
                            # Skip if we already cut this component
                            if any(u in sc for sc in seen_bad_comps):
                                continue
                            cu = comp_of(adj, u)
                            assert not (cu & shell_set)
                            seen_bad_comps.append(cu)
                            fms_cut = self.cut_fms(cu)
                            solver.add_clause([-self.sym(u, val)] + fms_cut)
                            cuts += 1
                            added = True

                if not added:
                    return "SAT", (X, Y), cuts


def _run_cegar_task(
    scenario: str,
    cfg: LevelCfg,
    q: int,
    dstar: int,
    mX: int,
    mY: int,
    pX: int,
    q0: int,
    forbid_r1x: bool,
    *,
    deadline: float | None = None,
) -> tuple[str, tuple[tuple[int, ...], tuple[int, ...]] | None, int]:
    """Module-level picklable CEGAR entry point executed inside CancellableCegarWorker."""
    enc = MaskedPairEncoder(mX, mY, dstar, pX, q0, q, cfg)
    if scenario == "B":
        enc.add_scenario_B()
    elif scenario == "C":
        enc.add_scenario_C()
    if forbid_r1x:
        enc.forbid_blocks_r1x()
    return enc.solve_exact(deadline=deadline)


def iter_params(scenario: str, dstar: int, mX_max: int):
    for mX in range(4 * dstar + 3, mX_max + 1):
        for mY in range(3 * dstar + 3, mX + 1):
            for pX in range(dstar + 1, mX - 2 * dstar):
                rem = mX - pX
                if not (2 * dstar + 1 <= rem and rem < pX):
                    continue
                for q0 in range(dstar + 1, mY - 2 * dstar):
                    if not (rem < mY - q0):
                        continue
                    if scenario == "B" and not (rem < q0):
                        continue
                    if scenario == "C":
                        # Need at least one s >= 1 with rem + s < pX
                        if pX - rem < 2:
                            continue
                        # Quick necessary bound: exists d_u < 0 < mX - mY < d_v with pX <= d_v - d_u
                        # max d_v <= pX - 1, min d_u >= -(mY - 1) -> d_v - d_u <= pX + mY - 2 (always >= pX)
                    yield (mX, mY, pX, q0)


def run_cell(
    scenario: str,
    cfg: LevelCfg,
    q: int,
    dstar: int,
    mX_max: int,
    budget_s: float,
) -> dict:
    t0 = time.monotonic()
    deadline = t0 + budget_s
    base_sat = 0
    base_unsat = 0
    base_to = 0
    forced_sat = 0
    forced_unsat = 0
    forced_to = 0
    total_cuts_base = 0
    total_cuts_forced = 0
    sample_base = None
    sample_forced = None
    pairs_done = 0
    truncated = False

    with CancellableCegarWorker() as worker:
        for (mX, mY, pX, q0) in iter_params(scenario, dstar, mX_max):
            if time.monotonic() > deadline:
                truncated = True
                break
            pairs_done += 1

            # 1. Baseline (without forcing ¬ Blocks)
            st_b, mod_b, cuts_b = worker.run_task(
                _run_cegar_task,
                (scenario, cfg, q, dstar, mX, mY, pX, q0, False),
                deadline,
            )
            total_cuts_base += cuts_b
            if st_b == "SAT":
                base_sat += 1
                X, Y = mod_b
                ok_inv, r_inv = verify_base_inv(X, Y, dstar, cfg.blocked_cols, cfg.reach_cols, cfg.use_sconn)
                ok_a, r_a = verify_scenario_A(X, Y, dstar, pX, q0)
                assert ok_inv, f"Base inv verify failed ({scenario} L{cfg.level} q={q}): {r_inv} X={fmt_word(X)} Y={fmt_word(Y)}"
                assert ok_a, f"Scen A verify failed ({scenario} L{cfg.level} q={q}): {r_a} X={fmt_word(X)} Y={fmt_word(Y)}"
                if scenario == "B":
                    assert find_scenario_B_witness(X, Y, pX, q0) is not None, f"Scen B verify failed: X={fmt_word(X)} Y={fmt_word(Y)}"
                elif scenario == "C":
                    assert find_scenario_C_witness(X, Y, pX) is not None, f"Scen C verify failed: X={fmt_word(X)} Y={fmt_word(Y)}"
                if sample_base is None:
                    sample_base = (mX, mY, pX, q0, fmt_word(X), fmt_word(Y))
            elif st_b == "UNSAT":
                base_unsat += 1
            else:
                base_to += 1
                truncated = True

            # 2. Forced ¬ Blocks (dropPrefix pX X) Y 0
            # Optimization: if baseline was UNSAT, forced is trivially UNSAT too.
            if st_b == "UNSAT":
                forced_unsat += 1
                continue
            if st_b == "TIMEOUT":
                forced_to += 1
                continue

            st_f, mod_f, cuts_f = worker.run_task(
                _run_cegar_task,
                (scenario, cfg, q, dstar, mX, mY, pX, q0, True),
                deadline,
            )
            total_cuts_forced += cuts_f
            if st_f == "SAT":
                forced_sat += 1
                X, Y = mod_f
                ok_inv, r_inv = verify_base_inv(X, Y, dstar, cfg.blocked_cols, cfg.reach_cols, cfg.use_sconn)
                ok_a, r_a = verify_scenario_A(X, Y, dstar, pX, q0)
                assert ok_inv, f"Forced inv verify failed: {r_inv}"
                assert ok_a, f"Forced scen A verify failed: {r_a}"
                Xp = delete_factor(X, mX - pX, pX)
                assert Xp == delete_factor(X, 0, pX)
                assert not blocks(Xp, Y, 0), f"Forced ¬Blocks verify failed! X={fmt_word(X)} Y={fmt_word(Y)} pX={pX}"
                extra = None
                if scenario == "B":
                    extra = find_scenario_B_witness(X, Y, pX, q0)
                    assert extra is not None
                elif scenario == "C":
                    extra = find_scenario_C_witness(X, Y, pX)
                    assert extra is not None
                if sample_forced is None:
                    sample_forced = (mX, mY, pX, q0, fmt_word(X), fmt_word(Y), extra)
            elif st_f == "UNSAT":
                forced_unsat += 1
            else:
                forced_to += 1
                truncated = True

    dt = time.monotonic() - t0
    return {
        "scenario": scenario,
        "level": cfg.level,
        "q": q,
        "dstar": dstar,
        "mX_max": mX_max,
        "pairs_done": pairs_done,
        "truncated": truncated,
        "base_sat": base_sat,
        "base_unsat": base_unsat,
        "base_to": base_to,
        "forced_sat": forced_sat,
        "forced_unsat": forced_unsat,
        "forced_to": forced_to,
        "cuts_b": total_cuts_base,
        "cuts_f": total_cuts_forced,
        "dt": dt,
        "sample_base": sample_base,
        "sample_forced": sample_forced,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scenarios", default="A,B,C")
    ap.add_argument("--levels", default="0,1,2,3,4")
    ap.add_argument("--dstar", type=int, default=1)
    ap.add_argument("--mX-max", type=int, default=14)
    ap.add_argument("--mX-max-l4", type=int, default=14)
    ap.add_argument("--budget", type=float, default=6.0, help="Seconds per (scenario, level, q) cell")
    args = ap.parse_args()

    scenarios = [s.strip() for s in args.scenarios.split(",") if s.strip()]
    level_ids = {int(x) for x in args.levels.split(",") if x.strip()}
    cfgs = [c for c in LEVELS if c.level in level_ids]

    print(f"=== Stage 11 H3.2 Closure Ablation (dstar={args.dstar}, mX_max={args.mX_max}, L4 mX_max={args.mX_max_l4}) ===")
    print("Exact CEGAR cutsets for ShellReach2/TargetConn (no BFS depth cap); all SAT models verified in pure Python.\n")
    hdr = f"{'Scen':>4} {'Lvl':>3} {'q':>2} {'mX<=':>4} {'pairs':>5} | {'base_SAT':>8} {'base_UNS':>8} {'b_TO':>4} | {'frc_SAT':>7} {'frc_UNS':>7} {'f_TO':>4} | {'time':>6} {'cuts(b/f)':>10}"
    print(hdr)
    print("-" * len(hdr))

    results = []
    t_all = time.monotonic()
    for sc in scenarios:
        for cfg in cfgs:
            mX_max = args.mX_max_l4 if cfg.level == 4 else args.mX_max
            for q in cfg.qs:
                r = run_cell(sc, cfg, q, args.dstar, mX_max, args.budget)
                results.append(r)
                print(
                    f"{r['scenario']:>4} {r['level']:>3} {r['q']:>2} {r['mX_max']:>4} {r['pairs_done']:>5} | "
                    f"{r['base_sat']:>8} {r['base_unsat']:>8} {r['base_to']:>4} | "
                    f"{r['forced_sat']:>7} {r['forced_unsat']:>7} {r['forced_to']:>4} | "
                    f"{r['dt']:>5.2f}s {r['cuts_b']:>4}/{r['cuts_f']:<5}",
                    flush=True,
                )

    print(f"\nTotal elapsed: {time.monotonic() - t_all:.2f}s\n")
    print("=== Explicit Counterexamples (SAT with ¬ Blocks (dropPrefix pX X) Y 0) ===")
    for r in results:
        if r["sample_forced"] is not None:
            mX, mY, pX, q0, Xs, Ys, extra = r["sample_forced"]
            print(
                f"[{r['scenario']} L{r['level']} q={r['q']}] d*={r['dstar']} mX={mX} mY={mY} pX={pX} q0={q0} "
                f"X={Xs} Y={Ys} dropPrefix={Xs[:mX-pX]}"
                + (f" witness={extra}" if extra is not None else "")
            )
        elif r["truncated"] or r["base_to"] > 0 or r["forced_to"] > 0:
            print(
                f"[{r['scenario']} L{r['level']} q={r['q']}] INCOMPLETE "
                f"(timed out; pairs_done={r['pairs_done']}, b_TO={r['base_to']}, f_TO={r['forced_to']})"
            )
        elif r["base_sat"] > 0 and r["forced_sat"] == 0:
            print(
                f"[{r['scenario']} L{r['level']} q={r['q']}] NON-VACUOUS UNSAT! "
                f"(base_sat={r['base_sat']} across {r['pairs_done']} param tuples; sample base={r['sample_base']})"
            )
        elif r["base_sat"] == 0:
            print(
                f"[{r['scenario']} L{r['level']} q={r['q']}] VACUOUS (base_sat=0 across {r['pairs_done']} param tuples)"
            )


if __name__ == "__main__":
    main()
