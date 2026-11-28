#!/usr/bin/env python3
"""
Stage 7 SAT exploration for Square Regime 2 (`m >= 2*d* + 3`, `d* >= 1`) and `2H_single`:

  - Suite 1: Direct validation of Lean's `SquareRegime2BoundAt m dstar` (`q = 4, 5, 6`,
             `m = 5..10`, `block_k = 4`, `HasMinStarDist2 + StarConn + Reach2(c0..c3) +
             ColorConn(c >= 4)`).
  - Suite 2: `2H_single` (`|S| = 1`, unique `*` at `X[d*]`):
      * 2a: Pure `UVZ` test (`X = U * V`, `Y = V Z`, NO `Reach2` at all, `block_k = 4`
            for `m = 5..14` at `q = 4`, `q = 5` with `ColorConn(4)`, and raw `q = 5`).
      * 2b: Representative `block_k = 3` witnesses for `m = 5..9`.
  - Suite 3: Square Regime 2 quadrant ceilings under `SquareRegime2BoundAt` (`q = 4`,
             `m = 5..11`): `XX >= 3`, `XX + YY >= 3`, `XY + YX >= 3`, `2H_single + XX >= 2`,
             and `F_cross_only` (`F cap {XX, YY} = empty`, `block_k = 3`).
  - Suite 4: `F`-structure & `ColorConn` necessity diagnostics (`m = 5..10`):
      * Can `F = empty` with `block_k = 3` in `SquareRegime2BoundAt` (`q = 4, 5`)?
      * Witnesses for `|S| >= 2` with `F cap {XX, YY} = empty` and `block_k = 3`.
      * Relaxing `ColorConn(4)` (`q = 5`, `block_k = 4`, `Reach2` only on `{0..3}`) on `m = 5..8`.
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor, as_completed
import threading
import time
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

from stage4_rect_sat_probes import rect_aligned_slots, rect_slot_dist_own, rect_width


def square_shifts(include_xy0_for_fm: bool = True) -> None:
    raise NotImplementedError


def get_square_shifts(m: int, for_fm: bool) -> list[tuple[int, int]]:
    """Shifts `(E, s)` for square `m x m` (`0=XX, 1=XY, 2=YX, 3=YY`).
    Excludes `XX(0), YY(0), YX(0)`. Excludes `XY(0)` when `for_fm=True`."""
    shifts: list[tuple[int, int]] = []
    if not for_fm:
        shifts.append((1, 0))
    for s in range(1, m):
        shifts.append((0, s))
        shifts.append((1, s))
        shifts.append((2, s))
        shifts.append((3, s))
    return shifts


def get_shift_pairs(m: int, E: int, s: int) -> list[tuple[int, int]]:
    w = rect_width(E, s, m, m)
    return [rect_aligned_slots(E, s, j, m, m) for j in range(w)]


def verify_square_model(
    m: int,
    dstar: int,
    q: int,
    vals: list[int],
    *,
    require_star_conn: bool,
    require_reach2_cols: set[int],
    require_color_conn_cols: set[int],
    min_block_k: int,
    single_star: bool = False,
    require_uvz: bool = False,
) -> tuple[str, dict]:
    N = 2 * m
    STAR = q
    SYMS = "0123456789"[:q] + "*"
    ename = ("XX", "XY", "YX", "YY")

    stars = [u for u in range(N) if vals[u] == STAR]
    assert stars, "No STAR slot!"
    actual_dstar = min(rect_slot_dist_own(u, m, m) for u in stars)
    assert actual_dstar == dstar, f"d* mismatch: got {actual_dstar}, expected {dstar}"
    if single_star:
        assert len(stars) == 1 and stars[0] == dstar, f"Expected single star at {dstar}, got {stars}"

    fm_shifts: list[str] = []
    adj: dict[int, set[int]] = {u: set() for u in range(N)}
    for E, s in get_square_shifts(m, for_fm=True):
        pairs = get_shift_pairs(m, E, s)
        if all(vals[u] == vals[v] for u, v in pairs):
            fm_shifts.append(f"{ename[E]}({s})")
            for u, v in pairs:
                if u != v:
                    adj[u].add(v)
                    adj[v].add(u)

    if require_uvz:
        assert f"XY({dstar + 1})" in fm_shifts, f"Missing XY({dstar + 1}) in F={fm_shifts}"

    if require_star_conn:
        seen_s = {stars[0]}
        st = [stars[0]]
        while st:
            cur = st.pop()
            for nb in adj[cur]:
                if vals[nb] == STAR and nb not in seen_s:
                    seen_s.add(nb)
                    st.append(nb)
        assert len(seen_s) == len(stars), f"Stars disconnected in G_F: {seen_s} vs {stars}"

    for c in sorted(require_color_conn_cols):
        cs = [u for u in range(N) if vals[u] == c]
        if len(cs) > 1:
            seen_c = {cs[0]}
            st = [cs[0]]
            while st:
                cur = st.pop()
                for nb in adj[cur]:
                    if vals[nb] == c and nb not in seen_c:
                        seen_c.add(nb)
                        st.append(nb)
            assert len(seen_c) == len(cs), f"Color {c} disconnected in G_F: {seen_c} vs {cs}"

    if require_reach2_cols:
        shell = {u for u in range(N) if rect_slot_dist_own(u, m, m) <= dstar}
        vis = set(shell)
        st = list(shell)
        while st:
            cur = st.pop()
            for nb in adj[cur]:
                if nb not in vis:
                    vis.add(nb)
                    st.append(nb)
        for u in range(N):
            if vals[u] in require_reach2_cols:
                assert u in vis, f"Slot u={u} (col={vals[u]}) cannot reach shell d*={dstar}!"

    blk_by_E: dict[int, set[int]] = {E: set() for E in range(4)}
    blk_hits: dict[int, list[str]] = {}
    for c in range(q):
        hits = []
        for E, s in get_square_shifts(m, for_fm=False):
            pairs = get_shift_pairs(m, E, s)
            ok = True
            has_sc = False
            for u, v in pairs:
                au, av = vals[u], vals[v]
                if (au == STAR and av == c) or (av == STAR and au == c):
                    has_sc = True
                elif au != av:
                    ok = False
                    break
            if ok and has_sc:
                hits.append(f"{ename[E]}({s})")
                blk_by_E[E].add(c)
        if hits:
            blk_hits[c] = hits

    assert len(blk_hits) >= min_block_k, f"Only {len(blk_hits)} blocked cols < {min_block_k}"

    wx = "".join(SYMS[vals[i]] for i in range(m))
    wy = "".join(SYMS[vals[m + j]] for j in range(m))
    blk_str = ",".join(f"{c}:{blk_hits[c][0]}" for c in sorted(blk_hits))
    desc = f"W=({wx}, {wy}) d*={dstar} |S|={len(stars)} F={fm_shifts} blk=[{blk_str}]"
    info = {
        "fm_shifts": fm_shifts,
        "blk_by_E": blk_by_E,
        "blk_hits": blk_hits,
        "stars": stars,
    }
    return desc, info


def encode_square_base(
    m: int,
    dstar: int,
    q: int,
    *,
    single_star: bool = False,
    require_uvz: bool = False,
    require_star_conn: bool = True,
    reach2_cols: set[int] = frozenset({0, 1, 2, 3}),
    color_conn_cols: set[int] = frozenset(),
) -> dict:
    N = 2 * m
    STAR = q
    vp = IDPool()
    cnf = CNF()

    x = [[vp.id(("x", u, a)) for a in range(q + 1)] for u in range(N)]
    for u in range(N):
        cnf.append(x[u])
        for a in range(q + 1):
            for b in range(a + 1, q + 1):
                cnf.append([-x[u][a], -x[u][b]])

    # Exact HasMinStarDist2
    if single_star:
        cnf.append([x[dstar][STAR]])
        for u in range(N):
            if u != dstar:
                cnf.append([-x[u][STAR]])
    else:
        dstar_slots = []
        for u in range(N):
            sd = rect_slot_dist_own(u, m, m)
            if sd < dstar:
                cnf.append([-x[u][STAR]])
            elif sd == dstar:
                dstar_slots.append(x[u][STAR])
        assert dstar_slots
        cnf.append(dstar_slots)

    # Pair equality variables eq[u][v] (only needed for pairs aligned by some fm-shift)
    fm_shifts = get_square_shifts(m, for_fm=True)
    pair_to_shifts: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for E, s in fm_shifts:
        for u, v in get_shift_pairs(m, E, s):
            if u != v:
                a, b = (u, v) if u < v else (v, u)
                pair_to_shifts.setdefault((a, b), []).append((E, s))

    eq = {}
    for a, b in pair_to_shifts:
        ev = vp.id(("eq", a, b))
        eq[(a, b)] = ev
        for sym in range(q + 1):
            cnf.append([-ev, -x[a][sym], x[b][sym]])
            cnf.append([-ev, x[a][sym], -x[b][sym]])
            cnf.append([-x[a][sym], -x[b][sym], ev])

    fm: dict[tuple[int, int], int] = {}
    for E, s in fm_shifts:
        fv = vp.id(("fm", E, s))
        fm[(E, s)] = fv
        lits = []
        seen_p = set()
        for u, v in get_shift_pairs(m, E, s):
            if u != v:
                p = (u, v) if u < v else (v, u)
                if p not in seen_p:
                    seen_p.add(p)
                    ev = eq[p]
                    cnf.append([-fv, ev])
                    lits.append(-ev)
        cnf.append(lits + [fv])

    if require_uvz:
        cnf.append([fm[(1, dstar + 1)]])

    need_graph = require_star_conn or bool(reach2_cols) or bool(color_conn_cols)
    adj_pairs: dict[int, list[tuple[int, int]]] = {u: [] for u in range(N)}
    if need_graph:
        edge: dict[tuple[int, int], int] = {}
        for (a, b), shs in pair_to_shifts.items():
            ed = vp.id(("edge", a, b))
            edge[(a, b)] = ed
            sh_vars = [fm[sh] for sh in shs]
            cnf.append([-ed] + sh_vars)
            for fv in sh_vars:
                cnf.append([-fv, ed])
            adj_pairs[a].append((b, ed))
            adj_pairs[b].append((a, ed))

    def add_component_conn(tag: str, pred_vars: list[int]) -> None:
        is_root = [vp.id(("root", tag, u)) for u in range(N)]
        for u in range(N):
            cnf.append([-is_root[u], pred_vars[u]])
            for v in range(u):
                cnf.append([-is_root[u], -pred_vars[v]])
            cnf.append([-pred_vars[u]] + [pred_vars[v] for v in range(u)] + [is_root[u]])
        T = N - 1
        reach = [[vp.id(("conn", tag, t, u)) for u in range(N)] for t in range(T + 1)]
        for u in range(N):
            cnf.append([-reach[0][u], is_root[u]])
            cnf.append([-is_root[u], reach[0][u]])
        for t in range(T):
            for u in range(N):
                cnf.append([-reach[t][u], reach[t + 1][u]])
                step_vars = []
                for v, ed in adj_pairs[u]:
                    sv = vp.id(("cstep", tag, t, u, v))
                    cnf.append([-sv, ed])
                    cnf.append([-sv, reach[t][v]])
                    cnf.append([-ed, -reach[t][v], sv])
                    cnf.append([-sv, reach[t + 1][u]])
                    step_vars.append(sv)
                cnf.append([-reach[t + 1][u], reach[t][u]] + step_vars)
        for u in range(N):
            cnf.append([-pred_vars[u], reach[T][u]])

    if require_star_conn and not single_star:
        add_component_conn("star", [x[u][STAR] for u in range(N)])

    for c in sorted(color_conn_cols):
        add_component_conn(f"col{c}", [x[u][c] for u in range(N)])

    if reach2_cols:
        T = N - 1
        shell = [rect_slot_dist_own(u, m, m) <= dstar for u in range(N)]
        vis = [[vp.id(("vis", t, u)) for u in range(N)] for t in range(T + 1)]
        for u in range(N):
            if shell[u]:
                cnf.append([vis[0][u]])
            else:
                cnf.append([-vis[0][u]])
        for t in range(T):
            for u in range(N):
                if shell[u]:
                    cnf.append([vis[t + 1][u]])
                else:
                    cnf.append([-vis[t][u], vis[t + 1][u]])
                    step_vars = []
                    for v, ed in adj_pairs[u]:
                        sv = vp.id(("vstep", t, u, v))
                        cnf.append([-sv, ed])
                        cnf.append([-sv, vis[t][v]])
                        cnf.append([-ed, -vis[t][v], sv])
                        cnf.append([-sv, vis[t + 1][u]])
                        step_vars.append(sv)
                    cnf.append([-vis[t + 1][u], vis[t][u]] + step_vars)
        for u in range(N):
            if not shell[u]:
                for c in reach2_cols:
                    cnf.append([-x[u][c], vis[T][u]])

    # Blocking shift variables blk[(E, s, c)] for E in 0..3, c in 0..q-1
    blk: dict[tuple[int, int, int], int] = {}
    all_shifts = get_square_shifts(m, for_fm=False)
    for c in range(q):
        for E, s in all_shifts:
            bv = vp.id(("blk", E, s, c))
            blk[(E, s, c)] = bv
            pairs = get_shift_pairs(m, E, s)
            ok_pair_vars = []
            sc_pair_vars = []
            for idx, (u, v) in enumerate(pairs):
                # Pair (u, v) agrees modulo * <-> c
                okv = vp.id(("bok", E, s, c, idx))
                ok_pair_vars.append(okv)
                cnf.append([-okv] + [
                    vp.id(("bokcase", E, s, c, idx, tag)) for tag in range(q + 3)
                ])
                # Cleaner direct encoding via x[u], x[v]:
                # Exact disallowed pairs when bv is true: (u != v) unless {u, v} == {STAR, c}
                for a in range(q + 1):
                    for b in range(q + 1):
                        if a != b and not ((a == STAR and b == c) or (a == c and b == STAR)):
                            cnf.append([-bv, -x[u][a], -x[v][b]])
                sc = vp.id(("bsc", E, s, c, idx))
                sc1 = vp.id(("bsc1", E, s, c, idx))
                sc2 = vp.id(("bsc2", E, s, c, idx))
                cnf.append([-sc1, x[u][STAR]])
                cnf.append([-sc1, x[v][c]])
                cnf.append([-x[u][STAR], -x[v][c], sc1])
                cnf.append([-sc2, x[u][c]])
                cnf.append([-sc2, x[v][STAR]])
                cnf.append([-x[u][c], -x[v][STAR], sc2])
                cnf.append([-sc, sc1, sc2])
                cnf.append([-sc1, sc])
                cnf.append([-sc2, sc])
                sc_pair_vars.append(sc)
            # Remove unused okv clauses (bv does not need reverse iff unless negated, so only assert bv -> ...):
            cnf.clauses.pop()
            # Assert bv -> at least one sc_pair
            cnf.append([-bv] + sc_pair_vars)

    # Actually let's rewrite the blk encoding cleanly with zero dead okv vars!
    # Rebuilding blk cleanly in a dedicated helper below; overwrite base cleanly.
    return {}


def build_square_cnf(
    m: int,
    dstar: int,
    q: int,
    *,
    single_star: bool = False,
    require_uvz: bool = False,
    require_star_conn: bool = True,
    reach2_cols: set[int] = frozenset({0, 1, 2, 3}),
    color_conn_cols: set[int] = frozenset(),
) -> dict:
    N = 2 * m
    STAR = q
    vp = IDPool()
    cnf = CNF()

    x = [[vp.id(("x", u, a)) for a in range(q + 1)] for u in range(N)]
    for u in range(N):
        cnf.append(x[u])
        for a in range(q + 1):
            for b in range(a + 1, q + 1):
                cnf.append([-x[u][a], -x[u][b]])

    if single_star:
        cnf.append([x[dstar][STAR]])
        for u in range(N):
            if u != dstar:
                cnf.append([-x[u][STAR]])
    else:
        dstar_slots = []
        for u in range(N):
            sd = rect_slot_dist_own(u, m, m)
            if sd < dstar:
                cnf.append([-x[u][STAR]])
            elif sd == dstar:
                dstar_slots.append(x[u][STAR])
        assert dstar_slots
        cnf.append(dstar_slots)

    fm_shifts = get_square_shifts(m, for_fm=True)
    pair_to_shifts: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for E, s in fm_shifts:
        for u, v in get_shift_pairs(m, E, s):
            if u != v:
                a, b = (u, v) if u < v else (v, u)
                pair_to_shifts.setdefault((a, b), []).append((E, s))

    eq = {}
    for a, b in pair_to_shifts:
        ev = vp.id(("eq", a, b))
        eq[(a, b)] = ev
        for sym in range(q + 1):
            cnf.append([-ev, -x[a][sym], x[b][sym]])
            cnf.append([-ev, x[a][sym], -x[b][sym]])
            cnf.append([-x[a][sym], -x[b][sym], ev])

    fm: dict[tuple[int, int], int] = {}
    for E, s in fm_shifts:
        fv = vp.id(("fm", E, s))
        fm[(E, s)] = fv
        lits = []
        seen_p = set()
        for u, v in get_shift_pairs(m, E, s):
            if u != v:
                p = (u, v) if u < v else (v, u)
                if p not in seen_p:
                    seen_p.add(p)
                    ev = eq[p]
                    cnf.append([-fv, ev])
                    lits.append(-ev)
        cnf.append(lits + [fv])

    if require_uvz:
        cnf.append([fm[(1, dstar + 1)]])

    need_graph = require_star_conn or bool(reach2_cols) or bool(color_conn_cols)
    adj_pairs: dict[int, list[tuple[int, int]]] = {u: [] for u in range(N)}
    if need_graph:
        edge: dict[tuple[int, int], int] = {}
        for (a, b), shs in pair_to_shifts.items():
            ed = vp.id(("edge", a, b))
            edge[(a, b)] = ed
            sh_vars = [fm[sh] for sh in shs]
            cnf.append([-ed] + sh_vars)
            for fv in sh_vars:
                cnf.append([-fv, ed])
            adj_pairs[a].append((b, ed))
            adj_pairs[b].append((a, ed))

    def add_component_conn(tag: str, pred_vars: list[int]) -> None:
        is_root = [vp.id(("root", tag, u)) for u in range(N)]
        for u in range(N):
            cnf.append([-is_root[u], pred_vars[u]])
            for v in range(u):
                cnf.append([-is_root[u], -pred_vars[v]])
            cnf.append([-pred_vars[u]] + [pred_vars[v] for v in range(u)] + [is_root[u]])
        T = N - 1
        reach = [[vp.id(("conn", tag, t, u)) for u in range(N)] for t in range(T + 1)]
        for u in range(N):
            cnf.append([-reach[0][u], is_root[u]])
            cnf.append([-is_root[u], reach[0][u]])
        for t in range(T):
            for u in range(N):
                cnf.append([-reach[t][u], reach[t + 1][u]])
                step_vars = []
                for v, ed in adj_pairs[u]:
                    sv = vp.id(("cstep", tag, t, u, v))
                    cnf.append([-sv, ed])
                    cnf.append([-sv, reach[t][v]])
                    cnf.append([-ed, -reach[t][v], sv])
                    cnf.append([-sv, reach[t + 1][u]])
                    step_vars.append(sv)
                cnf.append([-reach[t + 1][u], reach[t][u]] + step_vars)
        for u in range(N):
            cnf.append([-pred_vars[u], reach[T][u]])

    if require_star_conn and not single_star:
        add_component_conn("star", [x[u][STAR] for u in range(N)])

    for c in sorted(color_conn_cols):
        add_component_conn(f"col{c}", [x[u][c] for u in range(N)])

    if reach2_cols:
        T = N - 1
        shell = [rect_slot_dist_own(u, m, m) <= dstar for u in range(N)]
        vis = [[vp.id(("vis", t, u)) for u in range(N)] for t in range(T + 1)]
        for u in range(N):
            if shell[u]:
                cnf.append([vis[0][u]])
            else:
                cnf.append([-vis[0][u]])
        for t in range(T):
            for u in range(N):
                if shell[u]:
                    cnf.append([vis[t + 1][u]])
                else:
                    cnf.append([-vis[t][u], vis[t + 1][u]])
                    step_vars = []
                    for v, ed in adj_pairs[u]:
                        sv = vp.id(("vstep", t, u, v))
                        cnf.append([-sv, ed])
                        cnf.append([-sv, vis[t][v]])
                        cnf.append([-ed, -vis[t][v], sv])
                        cnf.append([-sv, vis[t + 1][u]])
                        step_vars.append(sv)
                    cnf.append([-vis[t + 1][u], vis[t][u]] + step_vars)
        for u in range(N):
            if not shell[u]:
                for c in reach2_cols:
                    cnf.append([-x[u][c], vis[T][u]])

    blk: dict[tuple[int, int, int], int] = {}
    all_shifts = get_square_shifts(m, for_fm=False)
    for c in range(q):
        for E, s in all_shifts:
            bv = vp.id(("blk", E, s, c))
            blk[(E, s, c)] = bv
            pairs = get_shift_pairs(m, E, s)
            sc_pair_vars = []
            for idx, (u, v) in enumerate(pairs):
                for a in range(q + 1):
                    for b in range(q + 1):
                        if a != b and not ((a == STAR and b == c) or (a == c and b == STAR)):
                            cnf.append([-bv, -x[u][a], -x[v][b]])
                sc = vp.id(("bsc", E, s, c, idx))
                sc1 = vp.id(("bsc1", E, s, c, idx))
                sc2 = vp.id(("bsc2", E, s, c, idx))
                cnf.append([-sc1, x[u][STAR]])
                cnf.append([-sc1, x[v][c]])
                cnf.append([-x[u][STAR], -x[v][c], sc1])
                cnf.append([-sc2, x[u][c]])
                cnf.append([-sc2, x[v][STAR]])
                cnf.append([-x[u][c], -x[v][STAR], sc2])
                cnf.append([-sc, sc1, sc2])
                cnf.append([-sc1, sc])
                cnf.append([-sc2, sc])
                sc_pair_vars.append(sc)
            cnf.append([-bv] + sc_pair_vars)

    blk_col = {}
    blk_E_col = {}
    for c in range(q):
        v_c = vp.id(("blk_col", c))
        blk_col[c] = v_c
        bvs = [blk[(E, s, c)] for E, s in all_shifts]
        cnf.append([-v_c] + bvs)
        for bv in bvs:
            cnf.append([-bv, v_c])
        for E in range(4):
            v_ec = vp.id(("blk_ec", E, c))
            blk_E_col[(E, c)] = v_ec
            ebvs = [blk[(E2, s, c)] for E2, s in all_shifts if E2 == E]
            cnf.append([-v_ec] + ebvs)
            for bv in ebvs:
                cnf.append([-bv, v_ec])

    return {
        "cnf": cnf,
        "vp": vp,
        "x": x,
        "fm": fm,
        "blk": blk,
        "blk_col": blk_col,
        "blk_E_col": blk_E_col,
        "all_shifts": all_shifts,
        "fm_shifts": fm_shifts,
    }


def solve_cnf_timed(cnf: CNF, timeout_s: float) -> tuple[str, list[int] | None, float]:
    t0 = time.monotonic()
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        timer = threading.Timer(timeout_s, solver.interrupt)
        timer.start()
        try:
            res = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        dt = time.monotonic() - t0
        if res is True:
            return "SAT", solver.get_model(), dt
        if res is False:
            return "UNSAT", None, dt
        return "TIMEOUT", None, dt


def extract_vals(model: list[int], x: list[list[int]], q: int) -> list[int]:
    pos = {lit for lit in model if lit > 0}
    vals = []
    for u in range(len(x)):
        found = [a for a in range(q + 1) if x[u][a] in pos]
        assert len(found) == 1
        vals.append(found[0])
    return vals


def run_task(task: tuple) -> dict:
    (
        suite,
        label,
        m,
        dstar,
        q,
        single_star,
        require_uvz,
        require_star_conn,
        reach2_cols,
        color_conn_cols,
        query_kind,
        timeout_s,
    ) = task
    base = build_square_cnf(
        m,
        dstar,
        q,
        single_star=single_star,
        require_uvz=require_uvz,
        require_star_conn=require_star_conn,
        reach2_cols=reach2_cols,
        color_conn_cols=color_conn_cols,
    )
    cnf, vp = base["cnf"], base["vp"]
    blk_col, blk_E_col, fm = base["blk_col"], base["blk_E_col"], base["fm"]

    min_block_k = 0
    if query_kind == "blk4":
        min_block_k = 4
        for c in range(4):
            cnf.append([blk_col[c]])
    elif query_kind == "blk3":
        min_block_k = 3
        for c in range(3):
            cnf.append([blk_col[c]])
    elif query_kind == "XX>=3":
        cnf.extend(CardEnc.atleast([blk_E_col[(0, c)] for c in range(q)], 3, vpool=vp, encoding=EncType.seqcounter).clauses)
    elif query_kind == "XX>=2":
        cnf.extend(CardEnc.atleast([blk_E_col[(0, c)] for c in range(q)], 2, vpool=vp, encoding=EncType.seqcounter).clauses)
    elif query_kind == "XX+YY>=3":
        any_diag = []
        for c in range(q):
            vd = vp.id(("diag", c))
            cnf.append([-vd, blk_E_col[(0, c)], blk_E_col[(3, c)]])
            cnf.append([-blk_E_col[(0, c)], vd])
            cnf.append([-blk_E_col[(3, c)], vd])
            any_diag.append(vd)
        cnf.extend(CardEnc.atleast(any_diag, 3, vpool=vp, encoding=EncType.seqcounter).clauses)
    elif query_kind == "XY+YX>=3":
        any_cross = []
        for c in range(q):
            vc = vp.id(("cross", c))
            cnf.append([-vc, blk_E_col[(1, c)], blk_E_col[(2, c)]])
            cnf.append([-blk_E_col[(1, c)], vc])
            cnf.append([-blk_E_col[(2, c)], vc])
            any_cross.append(vc)
        cnf.extend(CardEnc.atleast(any_cross, 3, vpool=vp, encoding=EncType.seqcounter).clauses)
    elif query_kind == "F_cross_only_blk3":
        min_block_k = 3
        for c in range(3):
            cnf.append([blk_col[c]])
        for (E, s), fv in fm.items():
            if E in (0, 3):
                cnf.append([-fv])
    elif query_kind == "F_empty_blk3":
        min_block_k = 3
        for c in range(3):
            cnf.append([blk_col[c]])
        for fv in fm.values():
            cnf.append([-fv])
    elif query_kind == "multi_star_F_cross_only_blk3":
        min_block_k = 3
        for c in range(3):
            cnf.append([blk_col[c]])
        for (E, s), fv in fm.items():
            if E in (0, 3):
                cnf.append([-fv])
        STAR = q
        cnf.extend(CardEnc.atleast([base["x"][u][STAR] for u in range(2 * m)], 2, vpool=vp, encoding=EncType.seqcounter).clauses)
    else:
        raise ValueError(query_kind)

    status, model, dt = solve_cnf_timed(cnf, timeout_s)
    desc = ""
    if status == "SAT":
        vals = extract_vals(model, base["x"], q)
        desc, _ = verify_square_model(
            m,
            dstar,
            q,
            vals,
            require_star_conn=require_star_conn,
            require_reach2_cols=reach2_cols,
            require_color_conn_cols=color_conn_cols,
            min_block_k=min_block_k,
            single_star=single_star,
            require_uvz=require_uvz,
        )
    return {
        "suite": suite,
        "label": label,
        "m": m,
        "dstar": dstar,
        "q": q,
        "status": status,
        "dt": dt,
        "desc": desc,
    }


def main() -> None:
    t_all = time.monotonic()
    tasks = []

    # Suite 1: Direct validation of SquareRegime2BoundAt m dstar
    for m in range(5, 11):
        for dstar in range(1, m):
            if 2 * dstar + 3 > m:
                continue
            qs = (4, 5, 6) if m <= 9 else (4, 5)
            for q in qs:
                cc = frozenset(range(4, q))
                tasks.append((
                    "Suite1_SquareRegime2BoundAt",
                    f"q={q}",
                    m,
                    dstar,
                    q,
                    False,
                    False,
                    True,
                    frozenset({0, 1, 2, 3}),
                    cc,
                    "blk4",
                    45.0,
                ))

    # Suite 2a: 2H_single UVZ (X = U*V, Y = VZ, no Reach2)
    for m in range(5, 15):
        for dstar in range(1, m):
            if 2 * dstar + 3 > m:
                continue
            tasks.append(("Suite2a_UVZ", "UVZ_q4", m, dstar, 4, True, True, False, frozenset(), frozenset(), "blk4", 20.0))
            tasks.append(("Suite2a_UVZ", "UVZ_q5_colconn", m, dstar, 5, True, True, False, frozenset(), frozenset({4}), "blk4", 20.0))
            if m <= 10:
                tasks.append(("Suite2a_UVZ", "UVZ_q5_raw", m, dstar, 5, True, True, False, frozenset(), frozenset(), "blk4", 20.0))

    # Suite 2b: 2H_single representative blk=3 witnesses
    for m in range(5, 10):
        for dstar in range(1, m):
            if 2 * dstar + 3 > m:
                continue
            tasks.append(("Suite2b_2H_single_blk3", "q4_uvz_blk3", m, dstar, 4, True, True, False, frozenset(), frozenset(), "blk3", 10.0))

    # Suite 3: Square Regime 2 quadrant ceilings
    for m in range(5, 12):
        for dstar in range(1, m):
            if 2 * dstar + 3 > m:
                continue
            for qk in ("XX>=3", "XX+YY>=3", "XY+YX>=3"):
                tasks.append(("Suite3_Quadrants", qk, m, dstar, 4, False, False, True, frozenset({0, 1, 2, 3}), frozenset(), qk, 30.0))
            tasks.append(("Suite3_Quadrants", "2H_single_XX>=2", m, dstar, 4, True, False, False, frozenset({0, 1, 2, 3}), frozenset(), "XX>=2", 30.0))
            if m <= 10:
                tasks.append(("Suite3_Quadrants", "F_cross_only_blk3", m, dstar, 4, False, False, True, frozenset({0, 1, 2, 3}), frozenset(), "F_cross_only_blk3", 30.0))

    # Suite 4: F-structure & ColorConn necessity
    for m in range(5, 11):
        for dstar in range(1, m):
            if 2 * dstar + 3 > m:
                continue
            tasks.append(("Suite4_Struct", "F_empty_q4_blk3", m, dstar, 4, False, False, True, frozenset({0, 1, 2, 3}), frozenset(), "F_empty_blk3", 20.0))
            tasks.append(("Suite4_Struct", "F_empty_q5_blk3", m, dstar, 5, False, False, True, frozenset({0, 1, 2, 3}), frozenset({4}), "F_empty_blk3", 20.0))
            tasks.append(("Suite4_Struct", "multi_star_F_cross_only", m, dstar, 4, False, False, True, frozenset({0, 1, 2, 3}), frozenset(), "multi_star_F_cross_only_blk3", 20.0))
            if m <= 8:
                tasks.append(("Suite4_Struct", "q5_no_ColorConn", m, dstar, 5, False, False, True, frozenset({0, 1, 2, 3}), frozenset(), "blk4", 20.0))

    print(f"Dispatching {len(tasks)} Stage 7 SAT tasks...", flush=True)
    results = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(run_task, t) for t in tasks]
        for fut in as_completed(futs):
            results.append(fut.result())

    by_suite: dict[str, list[dict]] = {}
    for r in results:
        by_suite.setdefault(r["suite"], []).append(r)

    for suite in sorted(by_suite):
        print(f"\n=== {suite} ===", flush=True)
        rows = sorted(by_suite[suite], key=lambda r: (r["label"], r["m"], r["dstar"]))
        for r in rows:
            extra = f" -> {r['desc']}" if r["desc"] and (r["suite"] != "Suite2b_2H_single_blk3" or r["dstar"] == 1 or r["m"] <= 8) else (f" -> {r['desc']}" if r["desc"] else "")
            print(f"  {r['label']:26s} m={r['m']:2d} d*={r['dstar']} : {r['status']:7s} ({r['dt']:.2f}s){extra}", flush=True)

    print(f"\nTotal Stage 7 runtime: {time.monotonic() - t_all:.2f}s", flush=True)


if __name__ == "__main__":
    main()
