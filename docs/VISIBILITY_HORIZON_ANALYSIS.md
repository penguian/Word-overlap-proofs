# Visibility-Horizon Analysis for `U_any`

> Historical pre-completion research note (Phase 1–3). For the current unified terminology and simplified Lean 4 architecture (`31` files, `21,453` lines), see [TERMINOLOGY.md](./TERMINOLOGY.md) and [CODEBASE_WALKTHROUGH.md](./CODEBASE_WALKTHROUGH.md).

This note documents the pure-word reduction of the `U_any` neighbourhood bound (`<= 3` blocked colours from the pre-coloured shell) via the visibility-horizon model, together with verified SAT evidence and proofs for the single-wildcard regime (`1H`) and the centred regime (`C_center`).

---

## 1. Problem Formulation and Hierarchy

Consider two partial words `X` (length `m_X`) and `Y` (length `m_Y`) concatenated as `W = X · Y` over the alphabet `{0, ..., q-1, *, ?}` (`N = m_X + m_Y` slots). Let:
- `slotDist_own(u)` be `min(i, m_X - 1 - i)` when `u = i` lies in `X`, and `min(j, m_Y - 1 - j)` when `u = m_X + j` lies in `Y`.
- *Star set* `S = {u in [0..N-1] : W[u] = *}`, assumed non-empty, with *star horizon* `d* = min_{u in S} slotDist_own(u)`.
- *Shell* `Shell(W) = {u : W[u] != ? and slotDist_own(u) <= d*}`.
- *Exact full-match shifts* `F(W)`: all shifts `(E, s)` in `{XX, XY, YX, YY}` (excluding `XX(0)`, `YY(0)`, `YX(0)`, and also excluding `XY(0)` when `m_X = m_Y`) such that every aligned pair `(u, v)` in the overlap window satisfies `W[u] == W[v]` (allowing `(*, *)` and `(?, ?)` pairs). Write `G_F` for the undirected graph on `[0..N-1]` whose edges are the aligned pairs `(u, v)` (`u != v`) of shifts in `F(W)`.
- *Blocking shift* for colour `c in {0, ..., q-1}`: a shift `(E, s)` whose overlap window contains no `?`, contains at least one pair in `{(*, c), (c, *)}`, and has `W[u] == W[v]` on all remaining pairs.

Any counterexample to `U_any` (degree `<= 3` of a minimum-distance class `v*` into `P = {v : compDist(v) < d*}`) induces a partial word `W` satisfying all `2H_relaxed` axioms:
1. Every slot `u` with `slotDist_own(u) < d*` has `W[u] != ?`.
2. `S` is connected in `G_F`.
3. Every non-`?` slot `u` reaches `Shell(W)` through non-`?` vertices in `G_F`.
4. All `q = 4` (or `>= 4`) colours have at least one blocking shift (`block_k = 4`).

Note that `2H_relaxed` is a strict relaxation of `U_any`: it drops overlap-matrix `0`-bit consistency, drops equivalence-class closure on `{0, ..., q-1}`, and allows `(?, ?)` pairs inside full-match shifts.

### Simplification to `2H_min`

SAT ablations show that Axiom 1 (`slotDist_own(u) < d* -> W[u] != ?`) is redundant once Axioms 2–4 hold: removing it (`drop_bound`) remains `UNSAT` across all `15` tested shapes (`(5, 5)` through `(10, 10)`, and `(6, 3)` through `(12, 5)`). We denote the reduced two-axiom system — (2) `S` connected in `G_F` and (3) every non-`?` slot reaches `Shell(W)` in `G_F` — by `2H_min`.

---

## 2. Verified SAT Evidence and Structural Ablations

All SAT results below come from `scripts/stage6_visibility_horizon.py` and targeted structural probes (using CaDiCaL 1.9.5), with every `SAT` witness checked in pure Python.

1. Sanity check (`2H_relaxed`, `q = 4`, `block_k = 3`):
   All `5` tested shapes returned `SAT` in `0.02s–0.11s` and passed the pure-Python `U_any` check (`[REAL U_ANY WITNESS!]`, single `*` equivalence class `v*`, no colour clashes):
   - `(4, 4)`: `W = (0*03, 20*0)`, `d* = 1`, `blk = [0:YX(2), 2:YY(2), 3:XX(2)]`
   - `(5, 3)`: `W = (21?10, 1*1)`, `d* = 1`, `blk = [0:XY(3), 1:YY(1), 2:YX(1)]`
   - `(6, 4)`: `W = (0*00*0, 2010)`, `d* = 1`, `blk = [0:XX(1), 1:YX(1), 2:XY(4)]`
   - `(8, 8)`: `W = (000*0000, 00300001)`, `d* = 3`, `blk = [0:XX(1), 1:YX(4), 3:XY(1)]`
   - `(9, 5)`: `W = (001???103, 10*01)`, `d* = 2`, `blk = [0:YX(2), 1:YY(2), 3:XY(6)]`

2. Main push (`1H` and `2H_relaxed`, `q = 4`, `block_k = 4`):
   All `26` tested shapes returned `UNSAT` with zero timeouts:
   - Squares `(4, 4)` through `(11, 11)`: `1H` `UNSAT` in `0.02s–0.53s`; `2H_relaxed` `UNSAT` in `0.05s` (`(4, 4)`), `0.15s` (`(5, 5)`), `0.43s` (`(6, 6)`), `1.16s` (`(7, 7)`), `2.83s` (`(8, 8)`), `7.05s` (`(9, 9)`), `14.72s` (`(10, 10)`), and `29.95s` (`(11, 11)`).
   - Unequal shapes `(5, 3)`, `(6, 3)`, `(6, 4)`, `(7, 3)`, `(7, 4)`, `(7, 5)`, `(8, 3)`, `(8, 4)`, `(8, 5)`, `(9, 4)`, `(9, 5)`, `(10, 4)`, `(10, 5)`, `(10, 6)`, `(11, 4)`, `(11, 5)`, `(12, 4)`, `(12, 5)`: `1H` `UNSAT` in `0.01s–0.08s`; `2H_relaxed` `UNSAT` in `0.02s–3.67s`.

3. Palette independence (`2H_relaxed`, `q = 5`, `block_k = 4`):
   All `10` tested shapes (`(5, 5)` through `(8, 8)` and `(6, 4)` through `(9, 5)`) returned `UNSAT` in `0.36s–8.44s`. Forcing `4` blocked colours remains impossible even when a fifth colour is available to evade shifts.

4. Connectivity ablation (`2H_unconn`, dropping Axiom 2, `q = 4`, `block_k = 4`):
   Dropping `*`-connectivity flips even squares `(6, 6)` and `(8, 8)` to `SAT`, while `(5, 5)`, `(7, 7)`, and `(5, 3)` through `(9, 5)` remain `UNSAT`:
   - `(6, 6)` (`0.16s`): `W = (31*312, 013*13)`, `d* = 2`, `blk = [0:YY(3), 1:YX(2), 2:XX(3), 3:YX(3)]`, `*` in `2` classes.
   - `(8, 8)` (`0.11s`): `W = (022*0223, 1220*220)`, `d* = 3`, `blk = [0:YX(4), 1:YY(4), 2:YX(3), 3:XX(4)]`, `*` in `2` classes.
   These belong to an infinite family on every even square `(2k, 2k)` (`k = d* + 1 >= 3`):
   `X = 0 · 2^(k-2) · * · 0 · 2^(k-2) · 3`, `Y = 1 · 2^(k-2) · 0 · * · 2^(k-2) · 0`,
   with blocking shifts `XX(k), YY(k), YX(k), YX(k-1)`. Requiring `*`-connectivity leaves `YX(1)` as the unique candidate full-match shift linking `X[k - 1]` and `Y[k]`; adding `YX(1)` creates the collision chain `c_0 = X[0] = Y[k-1] = X[k-2] -> ... -> X[1] = c_2`.
   Even in the non-centred regime `max(m_X, m_Y) > 2 d* + 2`, `*`-connectivity remains necessary because doubling `(6, 6)` produces the `(12, 12)` `2H_unconn` witness
   `W = (31*312 31*312, 013*13 013*13)` (`d* = 2`, `F = {XX(6), YY(6)}`, `blk = [YY(9), YX(8), XX(9), YX(9)]`).

5. Minimality ablations on `2H_min` (all `q = 4`, `block_k = 4`):
   - `vis_X_only` (visibility enforced only on `X`): flips `SAT` on squares from `(5, 5)` (`(0???1, *323*)`, `d* = 0`), `(6, 6)`, `(7, 7)`, `(8, 8)` and on `(9, 5)` (`(2?02?02?0, *131*)`).
   - `vis_partners_only` (no `?`, visibility enforced only on `*`-partner slots): flips `SAT` on `(8, 4)` (`(122021*2, 0213)`, `d* = 1`, `F = []`) and `(9, 5)` (`(2301331*3, 13310)`, `d* = 1`, `F = []`).
   - `L2_noq_min_center` (no `?`, `min(m_X, m_Y) <= 2 d* + 2` instead of visibility): flips `SAT` on every unequal shape tested (`(6, 3), (7, 3), (8, 4), (9, 5)`).
   - Shell-Colour-only (no `?`, `S` connected, every colour appears in `Shell(W)`, no `G_F` reachability): flips `SAT` on `(8, 8)` (`(03031001, 0*100102)`), `(8, 4)` (`(0*203002, 1203)`), and `(9, 5)` (`(3003103*0, 10320)`).

6. Two-word quadrant ceilings under `2H_relaxed` (`11` shapes: `(5, 5)..(8, 8)` and `(6, 3)..(10, 5)`):
   - `XX >= 3` and `YX >= 3`: both `UNSAT` across all `11` shapes (`XX >= 3` later flips `SAT` at `(13, 7)`, detailed in Section 6).
   - `XX >= 2`: `SAT` on all `11` shapes from `(5, 5)` (`(*2?02, 02?*2)` — `Y` anchors `X[1]` and `X[3]` via cross-shifts).
   - `XX + YY >= 3`: `SAT` on `(6, 6)` (`(1*0110, 201*01)`) and `(8, 8)`, `UNSAT` on odd squares and all tested unequal shapes.
   - `XY >= 3`: `SAT` on `(7, 3)` (`(121*110, 1*1)`), `(8, 3)`, `(9, 5)`, and `(10, 5)`.

---

## 3. Complete Proof of `1H` (Single `*`, Arbitrary `m_X, m_Y`)

Theorem (`1H` ceiling). Let `W = (X, Y)` satisfy `1H`: `|S| = 1`, and every slot `u` with `slotDist_own(u) > d*` has `W[u] = ?`. Then at most `3` colours admit a blocking shift.

Proof. By swapping `(X, Y)` and simultaneously reversing both words if needed, place the unique `*` at `X[d*]` with `0 <= d* <= (m_X - 1) / 2`. Note `YY = 0` because `Y` contains no `*`. Parameterize `XY` and `YX` shifts jointly by signed offsets `delta in [d* - m_Y + 1, d*]`, where `S(delta)` asserts `X[x] = Y[x - delta]` on `[max(0, delta), min(m_X, m_Y + delta) - 1]` and aligns `X[d*]` with `Y[k] = c` at `k = d* - delta`.

### Step 1: Boundary Reduction to `d* >= 1` and `m_X, m_Y <= 2 d* + 2`

1. Case `d* = 0`: Here `m_X in {1, 2}` and `X[0] = *`.
   - If `m_Y <= 2`, there are at most `3` shifts touching `X[0]` altogether (`XX(1)` if `m_X = 2`, plus `delta in {0, -1}`).
   - If `m_Y >= 3`, then `Y[1 .. m_Y - 2]` consists of `?` slots (`dist_Y >= 1 > d*`), leaving at most `3` shifts avoiding `?` in `Y`: `XX(1)` (`m_X = 2`), `S(0)` (width `1`), and `S(1 - m_Y)` (width `1`).
2. Case `d* >= 1` and `m_X > 2 d* + 2`: Then `X[d* + 1] = ?`. Every blocking shift touching `X[d*]` must have its overlap window end at `X[d*]` on the right (`X[0 .. d*]` only), leaving at most `1` shift per quadrant (`XX(m_X - 1 - d*)`, `S(d* + 1 - m_Y)`, and `S(d*)` when `m_Y <= d* + 1`), so total `<= 3`.
3. Case `d* >= 1`, `m_X <= 2 d* + 2`, and `m_Y > 2 d* + 2`: Then `Y[d* + 1] = ?`, so no cross-shift window can touch both `Y[d*]` and `Y[m_Y - 1 - d*]`. Since a cross-shift window has width at most `m_X`, any blocking shift covers at most `d* + 1` slots of `Y`, leaving at most one `S(delta)` at the right end of `Y` (`delta = d* + 1 - m_Y`) and at most one `S(delta)` at the left end of `Y` (`delta = d*`, possible only when `m_X = 2 d* + 1` because `m_X = 2 d* + 2` would cover `Y[d* + 1] = ?`). Thus `XY + YX <= 2` (`XY + YX <= 1` when `m_X = 2 d* + 2`). We also have `XX <= 1` by Step 2 below, so total `<= 3`.

### Step 2: Per-Quadrant and 3-Cross-Shift Commutators (`m_X, m_Y <= 2 d* + 2`, `d* >= 1`)

Here neither `X` nor `Y` contains `?`, and `d* <= m_X - 1 - d* <= d* + 1`.

- `XX <= 1`: Suppose two shifts `XX(s_1)` and `XX(s_2)` (`1 <= s_1 < s_2 <= m_X - 1 - d*`) block colours `c_1` and `c_2`. Since `s_1 <= d*` and `d* < d* + s_2 - s_1 <= m_X - 1 - s_1 < m_X`, the slot `x = d* + s_2 - s_1` is valid and distinct from `X[d*]`. Aligning `X[d* - s_1]` with `X[x]` under `XX(s_2)` and `X[x]` with `X[d* + s_2]` under `XX(s_1)` yields `c_1 = X[d* - s_1] = X[x] = X[d* + s_2] = c_2`.
- 3-cross-shift commutator: Suppose three cross-shifts `delta_1 < delta_2 < delta_3` (corresponding to `k_1 > k_2 > k_3` with gaps `p = delta_2 - delta_1 = k_1 - k_2 >= 1` and `q = delta_3 - delta_2 = k_2 - k_3 >= 1`) block `c_1, c_2, c_3`. Assume `p <= m_X - 1 - d*` and `q <= d*`. Then `X[d* - q]` (`0 <= d* - q < d*`) aligns with `Y[k_3] = c_3` under `S(delta_2)` and with `Y[k_1 - q] = Y[k_3 + p]` under `S(delta_1)`, so `c_3 = Y[k_3 + p]`. If `p = q`, then `k_3 + p = k_2`, giving `c_3 = c_2`. If `p != q`, then `X[d* + p]` (`d* < d* + p <= m_X - 1`) aligns with `Y[k_3 + p]` under `S(delta_3)` (`(k_3 + p) + delta_3 = d* + p`) and with `Y[k_2 + p] = Y[k_1] = c_1` under `S(delta_2)`, giving `c_3 = X[d* - q] = Y[k_3 + p] = X[d* + p] = c_1`.

Consequently, any `4`-colour configuration must be either `4` cross-shifts (Case I) or `1` `XX(t)` shift plus `3` cross-shifts (Case II).

### Step 3: Case I (Four Cross-Shifts `delta_1 < delta_2 < delta_3 < delta_4`)

Let `g_1 = delta_2 - delta_1 = k_1 - k_2`, `g_2 = delta_3 - delta_2 = k_2 - k_3`, `g_3 = delta_4 - delta_3 = k_3 - k_4`, with `g_1 + g_2 + g_3 = k_1 - k_4 <= m_Y - 1 <= 2 d* + 1`.
- If `g_2 <= d*`, then `g_1 + g_3 <= 2 d*` and `m_X - 1 - d* >= d*`, so either `g_1 <= m_X - 1 - d*` (triggering Step 2 on `(delta_1, delta_2, delta_3)`) or `g_1 >= d* + 1`, which forces `g_3 <= d*` and triggers Step 2 on `(delta_2, delta_3, delta_4)`.
- Assume `g_2 >= d* + 1`, so `g_1 + g_3 <= d*`. Consider the interval `O = Y[y_L .. y_R]` where `y_L = k_2 - d*` and `y_R = k_3 + m_X - 1 - d*`.
  1. Indices are valid and hole-free: since `k_2 - k_3 = g_2 >= d* + 1`, we have `y_L = k_2 - d* >= k_3 + 1 > k_4`. Likewise `k_1 - y_R = (g_1 + g_2) - (m_X - 1 - d*) >= g_1 + (d* + 1) - (d* + 1) = g_1 >= 1`, so `y_R <= k_1 - g_1 < k_1 <= m_Y - 1`, and symmetrically `y_L >= k_4 + g_3 + 1 > 0`. Moreover `|O| = y_R - y_L + 1 = m_X - g_2 >= (2 d* + 1) - g_2 >= g_1 + g_3 >= 2`, and `k_2 - y_R = g_2 - (m_X - 1 - d*) >= 0` gives `y_R <= k_2 < k_1`. Thus `0 < k_4 < k_3 < y_L <= y_R <= k_2 < k_1 <= m_Y - 1`.
  2. Periods `g_1` and `g_3` hold on `O`:
     - For any `y` with `y, y + g_1 in [y_L, y_R]`, we have `x = y + delta_2 = y - k_2 + d* in [0, m_X - 1 - g_2 - g_1]`. Since `m_X <= 2 d* + 2`, `g_2 >= d* + 1`, and `g_1 >= 1`, we obtain `x <= (2 d* + 1) - (d* + 1) - 1 = d* - 1`, avoiding `X[d*]`. Hence `(S(delta_2), S(delta_1))` gives `Y[y] = X[x] = Y[x - delta_1] = Y[y + g_1]`.
     - For any `y` with `y, y + g_3 in [y_L, y_R]`, `(y + g_3) >= y_L + g_3 > k_3` gives `x' = y + g_3 + delta_4 = (y + g_3) - k_4 + d* = y - k_3 + d* >= d* + 1`, and `y <= y_R = k_3 + m_X - 1 - d*` gives `x' <= m_X - 1`, avoiding `X[d*]`. Hence `(S(delta_3), S(delta_4))` gives `Y[y] = X[x'] = Y[x' - delta_4] = Y[y + g_3]`.
  3. Classical zero-hole Fine–Wilf on `O`: since `|O| = m_X - g_2 >= g_1 + g_3 > g_1 + g_3 - gcd(g_1, g_3)`, the word `O` has period `g = gcd(g_1, g_3)`.
  4. Colour collision: starting from `c_3 = Y[k_3]`, note `k_3 + delta_4 = d* + g_3 <= m_X - 1`, so `(S(delta_4), S(delta_3))` steps by `+g_3` through `X[d* + g_3]` to `Y[k_3 + g_3]`, and repeating inside `[k_3, y_R]` pushes `c_3` into `O` at residue `k_3 (mod g_3)` (guaranteed to hit `O` because `k_3 < y_L` and `|O| >= g_1 + g_3 > g_3`). Meanwhile `c_1 = Y[k_1]` aligns via `S(delta_2)` with `X[d* + g_1]` (`d* + g_1 <= m_X - 1`), which aligns via `S(delta_3)` with `Y[k_3 + g_1]` (`k_3 + g_1 < k_3 + g_1 + g_3 <= y_R`), pushing `c_1` into `O` at residue `k_3 + g_1 (mod g_3)`. Because `g = gcd(g_1, g_3)` divides both `g_1` and `g_3`, both residues land in the same congruence class modulo `g` inside `O`, forcing `c_1 = c_3`.

### Step 4: Case II (`XX(t)` with `1 <= t <= m_X - 1 - d*` and Three Cross-Shifts `delta_1 < delta_2 < delta_3`)

By Step 2, either `p >= m_X - d*` (so `q <= d*`) or `q >= d* + 1` (so `p <= d*`).

1. Subcase `p >= m_X - d*` and `q <= d*`:
   Here `k_1 - k_3 = p + q >= m_X - d* + 1`, so `k_3 + t <= k_3 + m_X - 1 - d* < k_1 <= m_Y - 1`. Under `S(delta_3)`, `c_0 = X[d* + t] = Y[k_3 + t]`. Under `S(delta_2)`, `Y[k_3 + t]` aligns with `X[d* + t - q]` (`0 <= d* + t - q < m_X`). If `t = q`, then `k_3 + t = k_2`, giving `c_0 = c_2`. Otherwise `XX(t)` maps `X[d* + t - q]` to `X[d* - q]`, which aligns under `S(delta_2)` with `Y[k_2 - q] = Y[k_3] = c_3`. Hence `c_0 = c_3`.
2. Subcase `q >= d* + 1`, `p <= d*`, and `t <= d*`:
   Symmetrically, `k_1 - k_3 = p + q >= d* + 2`, so `k_1 - t >= k_1 - d* > k_3 >= 0`. Under `S(delta_1)`, `c_0 = X[d* - t] = Y[k_1 - t]`. Under `S(delta_2)`, `Y[k_1 - t]` aligns with `X[d* - t + p]`. If `t = p`, then `k_1 - t = k_2`, giving `c_0 = c_2`. Otherwise `XX(t)` maps `X[d* - t + p]` to `X[d* + p]` (`<= m_X - 1`), which aligns under `S(delta_2)` with `Y[k_2 + p] = Y[k_1] = c_1`. Hence `c_0 = c_1`.
3. Subcase `q >= d* + 1`, `p <= d*`, and `t = d* + 1` (forces `m_X = 2 d* + 2`):
   Here `X[d* + t] = X[2 d* + 1]` and the prefix `X[0 .. d* - 1]` (length `d*`) is hole-free.
   - If `q = t`, then `k_3 + q = k_2`, and under `S(delta_3)` we get `c_0 = X[d* + t] = Y[k_3 + t] = Y[k_2] = c_2`.
   - Assume `q != t`. Since `q >= d* + 1 = t`, we have `r = q - t >= 1`, and `p + q <= m_Y - 1 <= 2 d* + 1` yields `p + r = p + q - (d* + 1) <= d*`.
   - On `X[0 .. d* - 1]`, `(S(delta_2), S(delta_1))` induces period `p` (`X[x] = Y[x - delta_1] = X[x + p]` for `x in [0, d* - 1 - p]`), with `X[d* - p] = Y[k_2] = c_2`.
   - Composing `XX(t)` (`+t`) with `(S(delta_3), S(delta_2))` (`-q`) induces period `r` on `X[0 .. d* - 1]`: for `x in [r, d* - 1]`, `X[x] = X[x + t]` (via `XX(t)`, since `x + t in [d* + 1 + r, 2 d*]`), `X[x + t] = Y[x + t - delta_3]` (via `S(delta_3)`), and `Y[x + t - delta_3] = X[x + t - q] = X[x - r]` (via `S(delta_2)`, since `x - r >= 0`). Moreover, `c_0 = X[d* + t] = Y[k_3 + t]` (via `S(delta_3)`) aligns under `S(delta_2)` with `X[d* + t - q] = X[d* - r]`.
   - Since `d* >= p + r > p + r - gcd(p, r)`, classical zero-hole Fine–Wilf on `X[0 .. d* - 1]` forces period `gcd(p, r)`. Because `d* - p ≡ d* - r (mod gcd(p, r))`, we conclude `c_2 = X[d* - p] = X[d* - r] = c_0`. QED.

---

## 4. Complete Proof of `C_center` (`m_X, m_Y <= 2 d* + 2`)

Theorem (`C_center` ceiling). Let `W = (X, Y)` satisfy `2H_min` with `max(m_X, m_Y) <= 2 d* + 2`. Then at most `3` colours admit a blocking shift.

Proof. If `d* = 0`, then `m_X, m_Y <= 2`, leaving at most `4` candidate shifts in `{XX(1), YY(1), XY(0), XY(1), YX(1)}` (`XY(0)` excluded when `m_X = m_Y`); direct inspection of length `<= 2` words shows at most `3` blocking colours (exhaustive `2H_relaxed` check confirms `(4, 4)` and all `m_X, m_Y <= 2` cases). Assume `d* >= 1`.

1. Because `m_X <= 2 d* + 2` and every `u in S` has `slotDist_own(u) >= d*`, we have `S cap X subseteq {X[d*], X[d* + 1]}` (equality only if `m_X = 2 d* + 2`), and symmetrically `S cap Y subseteq {Y[d*], Y[d* + 1]}`.
2. No exact full-match shift in `F(W)` can align `X[d*]` with `X[d* + 1]` (or `Y[d*]` with `Y[d* + 1]`): any shift chain connecting two adjacent indices `i` and `i + 1` in `X` (`m_X = 2 d* + 2`, `d* >= 1`) must include `XX(1)` or a composition of `S(delta)` and `S(delta + 1)` spanning `X[d*] = *` across `X`, which propagates `*` to a boundary slot at `dist < d*`, contradicting the definition of `d*`. (Explicitly: the only shift aligning `{X[d*], X[d* + 1]}` inside `X` is `XX(1)`, and any cross-shift pair `(S(delta), S(delta + 1))` requires `delta = d* - k` and `delta + 1 = d* + 1 - k'`; since `S` has no slot in `[0, d* - 1]` of `X` or `Y`, `k = k' = d* + 1` cannot fit adjacent `*`s unless one `*` moves to `dist < d*`.)
3. Since `S` is connected in `G_F`, it follows that `|S cap X| <= 1` and `|S cap Y| <= 1`, so `|S| in {1, 2}`.
4. If `|S| = 1`, `W` contains no `?` (since `max(m_X, m_Y) <= 2 d* + 2` puts every slot at `dist <= d*`), so `1H` applies and caps blocked colours at `<= 3`.
5. If `|S| = 2`, `S` consists of one `*` in `X` and one `*` in `Y`, connected by a cross-shift `S(delta_0) in F(W)`. Up to swapping `X, Y` and simultaneously reversing both words, both words agree on a length-`(2 d* + 1)` core `U` with unique `*` at `U[d*]`:
   - Type A (`m_X = 2 d* + 2, m_Y = 2 d* + 1`): `X = U · a`, `Y = U` (connected by `XY(0)` or `YX(1)` after reversal). Any blocking shift either aligns the extra boundary slot `a` with `U[d*] = *` (shift width `d* + 1`, blocking only colour `a`) or restricts to a shift `U[j] = U[j + t]` (`1 <= t <= d*`) of `U` onto itself. By the `1H` single-word commutator (`XX <= 1`) applied to `U`, all shifts of the second kind share a single colour `c_U`, so blocked colours `subseteq {a, c_U}` (`<= 2`).
   - Type B (`m_X = m_Y = 2 d* + 2`): `X = U · a`, `Y = b · U` (connected by `YX(1)`, since `XY(0)` is excluded when `m_X = m_Y`). Every blocking shift either aligns `X[2 d* + 1] = a` with `*` (`<= 1` colour `a`), aligns `Y[0] = b` with `*` (`<= 1` colour `b`), or restricts to a shift `U[j] = U[j + t]` (`1 <= t <= d*`) of `U` onto itself (all sharing one colour `c_U` by the `XX <= 1` commutator on `U`). Hence blocked colours `subseteq {a, b, c_U}` (`<= 3`). QED.

---

## 5. One-Word `2H_min` (`XX <= 1`)

We examine the single-word visibility-horizon theorem without even requiring `*`-connectivity: if `X` is a length-`m` word over `{0, ..., q-1, *, ?}` with `S != empty`, `d* = min_{u in S} min(u, m - 1 - u)`, and every non-`?` slot reaching `Shell(X) = {u : X[u] != ? and min(u, m - 1 - u) <= d*}` in `G_F(X)`, then at most `1` colour admits a blocking shift (`XX <= 1`).

### Verified SAT Evidence (`scripts/stage6_one_word_2hmin.py`)

All `6` probes in `scripts/stage6_one_word_2hmin.py` exited with code `0` and zero timeouts (`q = 3`):

1. `1w_2hmin_full` (`m = 3..18`, with `?`, no `*`-connectivity, `XX >= 2`): `UNSAT` for every `m` (`0.01s–0.30s`).
2. `1w_noq_vis` (`m = 3..22`, `?`-free, no `*`-connectivity, `XX >= 2`): `UNSAT` for every `m` (`0.00s–0.45s`).
3. `short_border_periodic` (`m = 4..20`, `?`-free, `m >= 2 p_0`, `p_0 = min F(X)`, `L union R = Z / p_0 Z`, `XX >= 2` with at least one short border `w = m - s < p_0`): `UNSAT` for every `m` (`0.00s–0.06s`).
4. `secondary_rescue_multicol` (`m = 4..18`, `?`-free, `m >= 2 p_0`, `p_0 = min F(X)`, visibility holds, `L union R != Z / p_0 Z`, `>= 2` colours in `X`): `UNSAT` for `m = 4..13` and `m = 17`, and `SAT` at `m = 14, 15, 16, 18`:
   - `m = 14`: `W = 1*21*211*21*21`, `d* = 1`, `F = [7, 10, 13]`, `p_0 = 7`, `shell mod p_0 = [0, 1, 5, 6]`
   - `m = 15`: `W = 02*002*02*002*0`, `d* = 1`, `F = [7, 11, 14]`, `p_0 = 7`, `shell mod p_0 = [0, 1, 6]`
   - `m = 16`: `W = 21*21*2121*21*21`, `d* = 2`, `F = [8, 11, 14]`, `p_0 = 8`, `shell mod p_0 = [0, 1, 2, 5, 6, 7]`
   - `m = 18`: `W = 12*1212*12*1212*12`, `d* = 2`, `F = [8, 13, 16]`, `p_0 = 8`, `shell mod p_0 = [0, 1, 2, 7]`
5. `secondary_rescue_xx2` (`m = 4..18`, same conditions as above plus `XX >= 2`): `UNSAT` for every `m` (`0.00s–0.09s`).
6. `half_a_transfer` (`m = 7..16`, `X` has `?`, first `?` at `j_L >= 3`, `X[0..j_L-1] == X[m-j_L..m-1]`, `j_L > 2 d* + 2`, visibility in `X`): `UNSAT` for every `m` (`0.00s–0.09s`), meaning the `?`-free border `U = X[0..j_L-1]` never fails visibility inside `U`.

### Complete Proof of One-Word `2H_min` (`XX <= 1`) by Border Contraction

Theorem (One-word `2H_min` ceiling). Suppose `X` is a word of length `m >= 1` over `{0, ..., q-1, *, ?}` with non-empty `*`-set `S` and `d* = min_{u in S} min(u, m - 1 - u)`, such that every non-`?` slot reaches `Shell(X) = {u : X[u] != ? and min(u, m - 1 - u) <= d*}` in `G_{F(X)}`. Then at most `1` colour admits a blocking shift (`XX <= 1`).

Proof. Suppose for contradiction that there exists a counterexample `X` of minimum length `m` admitting two shifts `1 <= s_1 < s_2 <= m - 1` blocking distinct colours `c_1 != c_2`. Since no blocking shift can avoid `S` (and `S` is disjoint from `[0, d* - 1]` and `[m - d*, m - 1]`), every blocking shift has overlap width at least `d* + 1`, so `s_2 <= m - 1 - d*`.

1. Universal `s_1`-Push Lemma (`m >= 2 d* + 3`):
   We claim `s_1 >= d* + 1`, whence `w_2 = m - s_2 >= d* + 1`, `w_1 = m - s_1 >= d* + 2`, and `m = w_1 + s_1 >= 2 d* + 3`.
   Indeed, suppose `s_1 <= d*`. Take a witness pair `(u, u + s_2)` in `XX(s_2)` matching `(*, c_2)` or `(c_2, *)`.
   - If `X[u] = *`, then `u >= d* >= s_1`, so `u' = u + s_2 - s_1` lies in both `XX(s_1)`'s window `[s_1, m - 1]` and `XX(s_2)`'s window `[s_2, m - 1]`. Under `XX(s_2)`, `(u, u + s_2)` gives `X[u + s_2] = c_2`, so under `XX(s_1)`, `(u', u + s_2)` forces `X[u'] = c_2` (`X[u'] != *` since `c_1 != c_2`). Under `XX(s_2)`, `(u - s_1, u')` gives `X[u - s_1] in {*, c_2}`, while under `XX(s_1)`, `(u - s_1, u)` gives `X[u - s_1] in {*, c_1}`. Hence `X[u - s_1] = *`, still satisfying `(u - s_1) + s_2 < m`. Iterating `u -> u - s_1` cannot step over `[0, d* - 1]` because `s_1 <= d*`, yielding a `*` strictly closer to `0` than `d*`, contradiction.
   - If `X[u + s_2] = *`, then `u + s_2 <= m - 1 - d* <= m - 1 - s_1`, and the symmetric iteration `v -> v + s_1` reaches `[m - d*, m - 1]`, again contradicting `d*`.

2. Minimal period `p_0 = min F(X)` and border length `m' = m - p_0`:
   Because `XX(s_1)` is `?`-free and `w_1 = m - s_1 >= d* + 2`, we have `X[d* + 1] != ?`, while `min(d* + 1, m - 2 - d*) = d* + 1 > d*` (as `m >= 2 d* + 3`). By visibility, `d* + 1` has degree at least `1` in `G_{F(X)}`, so `F(X)` is non-empty. Let `p_0 = min F(X)`.
   - Lower bound `p_0 >= d* + 1`: if `p_0 <= d*`, any `u in S` with `min(u, m - 1 - u) = d*` satisfies `u - p_0 >= 0` (when `u = d*`) or `u + p_0 <= m - 1` (when `u = m - 1 - d*`), shifting `*` into `dist < d*`, contradiction.
   - Upper bound `p_0 <= m - d* - 2`: if `p_0 = d* + 1`, this holds since `m >= 2 d* + 3`. If `p_0 >= d* + 2`, any edge in `F(X)` incident to `d* + 1` must move rightward (`(d* + 1) - p < 0`), so `(d* + 1) + p_0 <= m - 1`, i.e., `p_0 <= m - d* - 2`.
   Let `B = X[0 .. m' - 1] = X[p_0 .. m - 1]` be the border of length `m' = m - p_0`. Then `d* + 2 <= m' < m`. Moreover, if `m < 2 p_0` (`m' < p_0`), every slot `v in [m', p_0 - 1]` has `dist_X(v) >= m' >= d* + 2 > d*` and degree `0` in `G_{F(X)}`, so visibility forces `X[v] = ?` for all `v in [m', p_0 - 1]`.

3. `B` inherits `d*_B = d*` and visibility (`Shell(B)` reachability in `G_{F(B)}`):
   - Preservation of `d*`: For every `v in [0, m' - 1]` with `B[v] = *`, `B[v] = X[v] = *` gives `v >= d*`, while `B[v] = X[v + p_0] = *` gives `v + p_0 <= m - 1 - d*`, hence `v <= m' - 1 - d*`. Thus `dist_B(v) = min(v, m' - 1 - v) >= d*`. Conversely, take `u in S` with `dist_X(u) = d*` (`u in {d*, m - 1 - d*}`): if `u = d*`, then `d* < d* + 2 <= m'` gives `B[d*] = X[d*] = *` with `dist_B(d*) = d*`; if `u = m - 1 - d*`, then `p_0 <= m - d* - 2 < u` puts `v = u - p_0 = m' - 1 - d* >= 1` inside `B` with `B[v] = X[u] = *` and `dist_B(v) = d*`. Hence `d*_B = d*`.
   - Transfer of `G_{F(X)}`-paths to `G_{F(B)}`: define `pi(v) = v` for `v < m'` and `pi(v) = v - p_0` for `v >= m'` (covering every non-`?` slot of `X`, with `B[pi(v)] = X[v]`). Every slot in `Shell(X)` satisfies `pi(v) in Shell(B)`. Now consider any exact edge `(u, u + p)` with `p in F(X)` and non-`?` endpoints:
     - Case `p = p_0`: either `pi(u) = pi(u + p_0)` (when `u + p_0 >= m'`, a self-loop), or `u + p_0 < m'` (so `m' >= p_0 + 1` and `p_0 in F(B)`, giving edge `(pi(u), pi(u + p_0))` in `G_{F(B)}`).
     - Case `p_0 < p <= m'`: then `p_0 + p <= p_0 + m' = m`, so classical zero-hole Fine–Wilf (since `F(X)` exact-matches on `{0, ..., q-1, *, ?}`) implies `X` has period `gcd(p_0, p)` across `[0, m - 1]`, contradicting minimality of `p_0` unless `p_0` divides `p`. Because `m' >= p >= 2 p_0`, we have `p_0 in F(B)` and `p_0 | p`, so stepping by `p_0` in `G_{F(B)}` connects `pi(u)` to `pi(u + p)`.
     - Case `p > m'`: here `p - p_0 < m'`, and `X[j] = X[j + p] = X[j + p - p_0]` for all `j in [0, m - 1 - p] = [0, m' - 1 - (p - p_0)]`, so `p - p_0 in F(B)` directly links `pi(u) = u` and `pi(u + p) = u + p - p_0`.
   Thus every non-`?` slot of `B` reaches `Shell(B)` in `G_{F(B)}`.

4. `B` inherits two blocking shifts for `c_1 != c_2`:
   Let `XX(s)` block colour `c in {c_1, c_2}` in `X` (`s != p_0`, because `p_0 in F(X)` has no `(*, c)` pair).
   - If `s > p_0` (`w = m - s < m'`): every aligned pair `(j, j + s)` (`0 <= j < m - s`) in `X` equals `(j, j + (s - p_0))` in `B` (since `B[j] = X[j]` and `B[j + s - p_0] = X[j + s]`), so `XX(s - p_0)` blocks `c` in `B`.
   - If `s < p_0` (`w = m - s > m'`): since `XX(s)` is `?`-free, the `?`-gap `[m', p_0 - 1]` cannot exist, forcing `m >= 2 p_0` (`m' >= p_0`) and making `X` (and `B`) completely `?`-free. Take any witness pair `(u, u + s)` matching `(*, c)` or `(c, *)` under `XX(s)` in `X`. Let `r = u mod p_0 in [0, p_0 - 1]`. Because `p_0 in F(X)`, `X[u] = X[r]` and `X[u + s] = X[r + s]` whenever `r + s < m` (note `r + s < 2 p_0 <= m`).
     - If `r + s < m'`, then `(r, r + s)` lies inside `B`, so `XX(s)` blocks `c` in `B`.
     - If `r + s >= m' >= p_0`, set `r' = r + s - p_0`. Then `0 <= r' < r < p_0 <= m'`, so `(r', r)` is a valid pair of shift `p_0 - s` inside `B` matching `(X[u + s], X[u])`, i.e., `(*, c)` or `(c, *)`. Moreover, for every `0 <= j < m' - (p_0 - s)`, we have `j + p_0 <= m' + s - 1 < m' + p_0 = m`, so `B[j] = X[j + p_0]` and `B[j + p_0 - s] = X[j + p_0 - s]`. Every aligned pair `(j, j + p_0 - s)` of `B` therefore equals the `XX(s)` pair `(j + p_0 - s, j + p_0)` in `X`, so `XX(p_0 - s)` blocks `c` in `B`.

Therefore `B` is a shorter valid instance of length `m' < m` admitting blocking shifts for both `c_1` and `c_2`, contradicting the minimality of `m`. QED.

---

## 6. Two-Word Regime 2 (`max(m_X, m_Y) > 2 d* + 2`)

With `1H` (single `*`) and `C_center` (`max(m_X, m_Y) <= 2 d* + 2`) proved in full, every open case of `2H_min` (and `2H_relaxed`) lies in `d* >= 0`, `|S| >= 2`, and `max(m_X, m_Y) > 2 d* + 2`. Below are the exact proved base theorem (`d* = 0`), the refutation of the `XX <= 2` quadrant ceiling at `(13, 7)`, the Universal Push Lemmas, and the structural picture from `scripts/stage6_two_word_regime2.py`.

### Proved `d* = 0` Theorem (All `m_X, m_Y`)

Theorem (`d* = 0` ceiling). Let `W = (X, Y)` satisfy `2H_min` with `d* = 0`. Then at most `3` distinct colours appear in `(X, Y)` altogether (hence at most `3` colours admit a blocking shift), even without requiring `*`-connectivity.

Proof. Since `d* = 0`, `Shell(W) = {u : W[u] != ? and slotDist_own(u) = 0} subseteq {X[0], X[m_X - 1], Y[0], Y[m_Y - 1]}` has at most `4` slots, and by definition of `d* = 0` at least one slot in `{X[0], X[m_X - 1], Y[0], Y[m_Y - 1]}` holds `*`. Hence `Shell(W)` contains at most `3` distinct colours from `{0, ..., q-1}`. Because every exact full-match edge in `G_F` forces its two endpoints to carry the same symbol and every non-`?` slot reaches `Shell(W)` through `G_F`, every colour appearing anywhere in `W` must already appear in `Shell(W)`. Thus `W` uses at most `3` colours in total. QED.

### Refutation of `XX <= 2` at `(13, 7)` and Extended `2H_relaxed` Bounds

While `XX >= 3` stayed `UNSAT` through `(10, 5)` and `(12, 10)`, Suite B of `scripts/stage6_two_word_regime2.py` verifies a genuine `U_any` realization of `eff_XX = 3` at `(13, 7)`:
- Witness: `W = (0*02030*020*0, 030*020)` (`m_X = 13`, `m_Y = 7`, `d* = 1`, `v*` class members `[1, 7, 11, 16]`).
- Exact full-match shifts: `F = ['XX(10)', 'XX(12)', 'XY(4)', 'XY(12)', 'YX(2)', 'YX(6)', 'YY(6)']`, with non-`v*` component colour sets `[[0], [2], [3]]` (zero colour clashes).
- Blocking `XX` shifts: `XX(11)` blocks `0`, `XX(8)` blocks `2`, and `XX(6)` blocks `3`.

Thus no proof of `2H_min` can go through `XX <= 2` uniformly. Nevertheless, the total blocked-colour ceiling `total <= 3` holds across all larger pushes tested in Suites C–D of `scripts/stage6_two_word_regime2.py`:
- Extended `2H_relaxed` (`q = 4`, `block_k = 4`, `60s` cap): `UNSAT` on `(13, 6)`, `(13, 7)`, `(14, 7)`, `(14, 8)`, and `(15, 7)`.
- Fixed-`d*` `2H_min` (`q = 4`, `block_k = 4`, `45s` cap): `UNSAT` on `(15, 8)` (`d* = 1`), `(16, 8)` (`d* = 2`), and `(17, 9)` (`d* = 2`).
- `XX >= 4` under fixed-`d*` `2H_min`: `UNSAT` on `(19, 9)` (`d* = 1`), `(21, 11)` (`d* = 2`), and `(23, 11)` (`d* = 2`). Independently (dropping `Y` and visibility), minimal single-word `XX >= 4` instances occur at `m = 16` (`d* = 0`), `m = 19` (`d* = 1`: `2*212321202123212*2`), and `m = 25` (`d* = 2`: `03*02303*01303*02303*0*30`), yet none of those `d* = 1, 2` patterns can be anchored by any `Y` (`m_Y = 5..21`) inside `2H_relaxed`.

### Three Universal Push Lemmas (Exact Sharp Thresholds and Counterexamples)

Whenever blocking shifts pack tightly within distance `d*`, local Euclidean stepping pushes `*` into `dist < d*` without needing `F`, visibility, or `?`-freedom outside the blocking windows. All three sharp push theorems (plus the completed `OneWord2HMin`, `d* = 0`, `1H`, and `C_center` theorems) are formalized in zero-dependency Lean 4 across [VisibilityDefs.lean](../WordOverlapProofs/Pair/VisibilityDefs.lean), [OneWord2HMin.lean](../WordOverlapProofs/Pair/OneWord2HMin.lean), [VisibilityHorizon.lean](../WordOverlapProofs/Pair/VisibilityHorizon.lean), and [UniversalPush.lean](../WordOverlapProofs/Pair/UniversalPush.lean):

1. Same-word Push Lemma (`xx_push_lemma`, proved in Section 5): Two `XX` shifts `s_1 < s_2` blocking distinct colours satisfy `s_1 >= d* + 1` (and symmetrically `YY` shifts `r_1 < r_2` satisfy `r_1 >= d* + 1`).
2. `3`-Cross Push Lemma (`three_cross_push_staggered`, `three_cross_push_square`): Three cross-shifts `S(delta_1), S(delta_2), S(delta_3)` (`delta_1 < delta_2 < delta_3`, gaps `p = delta_2 - delta_1 <= d*`, `r = delta_3 - delta_2 <= d*`) blocking `3` distinct colours are impossible whenever `m_X = m_Y`, and in rectangular aspect ratios whenever the middle shift `S(delta_2)` is staggered across a word boundary (`delta_2 >= 0` with `m_X <= m_Y + delta_2`, or `delta_2 <= 0` with `m_Y + delta_2 <= m_X`). When `S(delta_2)` is strictly contained inside the longer word (`m_X > m_Y` with `Y` strictly inside `X`), an unguarded `3_cross_push` fails at `(15, 7)` via `(012**20120**010, 120*201)` (`d* = 3`, `deltas = (1, 4, 7)`, `p = r = 3`, with `*` at `(3, 4, 10, 11)` and `Y3`) and at `(25, 9)` via `(?121**2101210**101???????, 1210*2101)` (`d* = 4`, `deltas = (1, 5, 9)`), while remaining `UNSAT` across all `21` shapes in Suite A of `scripts/stage6_two_word_regime2.py` (`(4, 4)` through `(13, 11)`).
3. `XX + 2`-Cross Push Lemma (`xx_2cross_push`): A tuple `(XX(t), S(delta_1), S(delta_2))` (`1 <= t <= d*`, `1 <= p = delta_2 - delta_1 <= d*`) blocking `3` distinct colours is impossible whenever `t <= m_Y`. When `m_Y < t`, an unguarded `xx_2cross_push` fails sharply at `(9, 3)` via `(0112*1120, 211)` (`d* = 4`, `t = 4`, `deltas = (3, 4)` so `m_Y = 3 < 4 = t`), while remaining `UNSAT` on `(20, 4)..(20, 7)` (`d* = 4`) and across all `21` shapes in Suite A (where `m_Y >= t` holds).
4. `XX + YY + Cross` Push Lemma (`xx_yy_cross_push`): A tuple `(XX(t), YY(r), S(delta))` (`1 <= t, r <= d*`) blocking `3` distinct colours is impossible whenever the cross-overlap width satisfies `w(delta) = crossWidth m_X m_Y delta >= t + r`. When `w(delta) < t + r`, it fails sharply at `(11, 9)` via `(220122*1220, 0120*2012)` (`d* = 4`, `XX(4)`, `YY(3)`, `YX(4)` with `w = 5 < 7 = t + r`) and at `(30, 30)` via `(120112*..., 112011*...)` (`d* = 5`, `t = 4`, `r = 5`, `delta = 23` with `w = 7 < 9`, even for `q = 4`), while turning `UNSAT` sharply once `w >= t + r` (verified even at `w = t + r = 7` on `(20, 20)` and `w = t + r = 8` on `(30, 30)`).

Analytically, the middle shift of any tightly spaced triple `(delta_1, delta_2, delta_3)` enjoys a forced overlap guarantee: since `S(delta_1)` and `S(delta_3)` each cover at least `d* + 1` slots to hit `S`, `delta_1 >= -(m_Y - 1 - d*)` and `delta_3 <= m_X - 1 - d*`, so `m_X - delta_2 >= d* + q + 1` and `m_Y + delta_2 >= d* + p + 1`. Whenever `m_X, m_Y >= 2 d* + 1` and `p, q <= d*`, the middle overlap satisfies `w(delta_2) = min(m_X, m_Y, m_X - delta_2, m_Y + delta_2) >= p + q + 1`. Minimal UNSAT cores from CaDiCaL (e.g., `(8, 8), d* = 3, deltas = (-2, 0, 3)` and `(8, 8), d* = 3, XX(2), deltas = (-1, 2)`) confirm that `10`-pair Euclidean chains exploit this overlap to walk a `*` slot into `dist < d*`.

### Obstructions to Naive Two-Word Contraction

Two structural phenomena distinguish two-word Regime 2 from the one-word proof in Section 5:
- Single-`*` distinction (`2H_single` vs `1H`): Unlike `1H`, `|S| = 1` in `2H_min` does not automatically fill outer positions with `?`. For example, `(8, 8)` admits a `3`-blocking `2H_single` witness `(31121112, 21112*11)` (`d* = 2`, `F = ['XY(3)']`), where `X[d* + 1]` is anchored across words rather than forced to `?`.
- Cross-only `F` and truncated cross-shifts: Even when `max(m_X, m_Y) > 2 d* + 2`, `F` can consist solely of cross-word shifts (`F cap {XX, YY} = empty`), as in `(7, 7)` `block_k = 3` (`(3212*21, 12*2122)`, `d* = 2`, `F = ['XY(2)']`), or embed `Y` into `X` via `XY(s)` (`(10, 5): (0313*31133, 13*31)`), leaving `X` without an internal `XX(p_0)` period to contract by `m_X - p_0`. Furthermore, when `XX(p_0) in F` does exist, contracting `X` to `X[0 .. m_X - p_0 - 1]` preserves `XY(s)` shifts cleanly only when `m_X - p_0` avoids truncating cross-windows that host `*`-`c` witnesses.
