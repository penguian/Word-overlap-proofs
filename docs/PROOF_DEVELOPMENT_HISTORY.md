# Proof Development History (26 November – 22 December 2026)

> Consolidated historical narrative replacing the six Phase 1–3 research notes (`SALVAGE_NOTES.md`, `FINE_WILF_COMPARISON.md`, `G2_THREE_DEGENERATE_ANALYSIS.md`, `PAIR_SATURATION_STRATEGY.md`, `CLOSURE_PLAN.md`, and `VISIBILITY_HORIZON_ANALYSIS.md`). It intentionally preserves the original development terminology, predicate names, Lean module names, and script names used through commit `ac335e9` on `main` (34 Lean files, 68,947 lines). For the unified vocabulary and simplified 31-file (21,453-line) codebase on `1-simplify-the-lean-proof`, see [TERMINOLOGY.md](./TERMINOLOGY.md), [CODEBASE_WALKTHROUGH.md](./CODEBASE_WALKTHROUGH.md), and [scripts/README.md](../scripts/README.md).

This narrative traces how the proofs of `g2_three_degenerate` and `pair_saturation_q4` (OEIS A152139 and A152959) emerged between the initial repository commit (`181a3b3`, 26 November 2026) and the completed, cleaned `main` branch (`ac335e9`, 22 December 2026). Every section records how informal reasoning, bounded Python/C computation, and Lean 4 core formalization interacted to shape the proof strategy.

---

## 1. Three-Way Methodological Interplay

The proof did not come from a single linear derivation, nor from embedding SAT certificates inside a theorem prover. Instead, three distinct tools divided the work across every stage.

| Tool | Role during development | Strengths | Failure mode caught by the other two |
| --- | --- | --- | --- |
| Informal reasoning | Formulated conjectures, quotient templates, Euclidean stepping proofs (`1H`, `C_center`, `OneWord2HMin`), and contraction triggers | Supplied global structure and arbitrary-length induction ideas | Missed subtle boundary guards, hidden periods, and off-by-one overlap conditions |
| Python, PySAT, and C11 | Enumerated canonical RGS pairs, ran exact SAT screens (`Cadical195`, `Glucose42`), extracted minimal UNSAT cores, and ran ablations | Falsified broken invariants in seconds and exposed exact minimal counterexamples | Could prove only finite length bounds; outputs never entered the Lean kernel |
| Lean 4 core | Verified every accepted lemma unconditionally with zero Mathlib, zero `sorry`, and only `[propext, Classical.choice, Quot.sound]` | Enforced total precision on every index bound, equality case, and side condition | Required complete case decomposition before accepting any reduction |

That feedback loop turned every failure into a concrete hypothesis. Informal reasoning proposed a lemma. Python or C tried to break it at small lengths. When SAT found a model, the counterexample revealed a missing side condition (such as `*`-connectivity, `Reach2`, or overlap-width thresholds). Only after SAT failed to break the revised lemma did formalization proceed in Lean 4.

---

## 2. Stage 0: Salvage, Foundations, and Route A Boundaries (26 November 2026, `181a3b3`–`672eaf9`)

The project began by auditing an earlier LLM session (`Gemini_AI-Agents-in-OEIS-Conjectures_20261126-2232.md`) and separating verified combinatorics on words from hallucinated claims.

### 2.1 Verified Background and Six Corrections

Live OEIS records confirmed the A152139 and A152959 terms (`1, 6, 20, 55, 141, 324, 657, 1329, 2515, 4592, 7897, 13221`) and Paul Leopardi's verification milestones (`m ≤ 10` for all $q \le 2m$, `m = 11` for $q \le 5$, `b(12, 2..4)`, `b(13, 2..3)`, and `b(14, 2..3)`). The cited literature was real: Guibas and Odlyzko (1981), Rahmann and Rivals (2001/2003), Rivals, Sweering, and Wang (ICALP 2023), and Rivals and Wang (CPM 2024, arXiv:2405.09393; Sweering is not a co-author on arXiv:2405.09393). It also included Leopardi (MCQMC 2008 and ACCMCC 2010) and Adamczewski (August 2026, *OEIS Open*). In *OEIS Open*, general language models scored 147/492 (30%) on Lean-formalized open OEIS conjectures, ahead of AlphaProof Nexus at 44/492 (9%).

Six specific errors from the initial transcript required immediate correction in code and Lean:

1. Single-word binary saturation (`FineWilf.lean`, `SingleWord.lean`): the earlier session claimed `q ≥ 2 → q = 2` for single-word autocorrelations followed by greedy `2`-colouring of `ACEquiv v` without Fine–Wilf or Guibas–Odlyzko. It also emitted a broken `SingleWordAutocorr.lean` importing `Relation.ReflTransGen` from Mathlib4, failing `by decide` on function equality, and encoding `"abracababra"` instead of `"abracadabra"`. In Lean 4 core, we proved `fine_wilf` and the full Guibas–Odlyzko theorem (`autocorr_q2_saturation`, `realizableAC_iff_binary`) with zero external dependencies, verifying the 5-letter `"abracadabra"` witness via `by decide`.
2. Symmetry invariance for $M^T$ (`Pair/Defs.lean`): swapping $x_i \leftrightarrow y_i$ gives $M^V$, not $M^T$, whenever $XX \ne YY$. Simultaneous word reversal $(X^R, Y^R)$ yields $M(X^R, Y^R) = M(X, Y)^T$ (`corrMatrixOf_reverse`), proving `realizable_of_sameCorrClass` across the full four-element Rahmann–Rivals class $[M] = \{M, M^T, M^V, M^{TV}\}$.
3. Extremal $q = 4$ witnesses (`Pair/Witnesses.lean`): at $m = 4$, `(abcb, bcbd)` was genuine. At $m = 6$, Class 1 `(abcbcb, bcbcbd)` was genuine, while every proposed Class 2 candidate was $3$-colourable; exhaustive enumeration found the real Class 2 witness `(abbcbb, bbcbbd)`. At $m = 7$, all five proposed pairs were $3$-colourable; exhaustive C search found `(abaabac, dabaaba)` and `(aabaaca, adaabaa)` (where both $XY$ and $YX$ are nonzero). Lean checks all five witnesses via `by decide`.
4. Refutation of naive global symbol merging (`Pair/Witnesses.lean`): the proposed Sidon-spaced $K_5$ construction fails because intermediate shifts align distinct letters against the background, creating multi-pair clauses (`|D(E, s)| >= 2`). Hill-climbing search already found $G(X, Y) \cong K_5$ at $m = 9$ via `X = (0, 3, 0, 1, 2, 4, 3, 0, 1)` and `Y = (2, 4, 3, 0, 4, 3, 4, 2, 3)`. Every global merge breaks $M(X, Y)$, yet `(000101111, 000011101)` realizes $M$ over $q = 2$ (`check_m9_k5_blocks_all_merges`, `check_m9_k5_realizable_q2`).
5. Failure of `slotDist` counting for `g2_three_degenerate`: picking $C^*$ maximizing minimum endpoint distance $d^*$ does not force its $G_2(M)$-neighbours into the four slots at distance $d^*$. At $m = 6$ Class 2 `(abbcbb, bbcbbd)`, component $C_c = \{x_3, y_2\}$ sits at $d^* = 2$ while all three neighbours sit at $d = 0$.
6. Parallel enumeration script (`scripts/parallel_corr_search.py`): replacing $O(q^m)$ sequential shard skipping with prefix-sharded Restricted Growth Strings (RGS) modulo $\{I, T, V, TV\}$ verified OEIS A152959 for $m = 1 \dots 5$ and extracted $B(m, q) \setminus B(m, q - 1)$ witnesses.

### 2.2 Comparing `WordOverlapProofs/FineWilf.lean` with Mathlib4

Mathlib4 contains Štěpán Holub's 2025 `Mathlib/Data/List/PeriodicityLemma.lean` (~210 lines). Both proofs run the same Euclidean suffix-drop induction:

| Aspect | Mathlib4 (`List.HasPeriod.gcd`) | `WordOverlapProofs/FineWilf.lean` (`fine_wilf`) |
| --- | --- | --- |
| Word type | `List α` over arbitrary `α` | `Word m q := Fin m → Fin q` |
| Period predicate | `w <+: take p w ++ w` | `∀ j (hj : p + j < m), w ⟨p + j, hj⟩ = w ⟨j, _⟩` |
| Zero periods | Handled inside `HasPeriod.gcd` | Requires `0 < p` and `0 < q` |
| Recursion | `termination_by (q, p)` with `grind` | `Nat.strongRecOn` on `p + q` with `fine_wilf_step` |
| Dependencies | Mathlib lattice/group imports, `lia`, `aesop`, `grind` | Lean 4 core + `omega` (~176–185 lines) |

Staying dependency-free kept `lake build` fast with zero Mathlib cache downloads, and the `Fin m → Fin q` formulation plugged directly into `overlapMatch`, `SingleWord.lean`, and `WordOverlapProofs/Pair/`.

### 2.3 Route A (Inductive Word Construction) and Where It Stopped

In `WordOverlapProofs/Pair/Regimes.lean`, informal word lifting closed Regime A1 ($XY = YX = 0^m$) and generalized Regime A2 ($YX = 0^m$, $XX_{>0} = YY_{>0} = 0$) by realizing $W = Y[0 \dots m - s - 1]$ over $\{0, 1\}$ and padding $X' = 2^s W'$, $Y' = W' 3^s$. That covered four of the five $B(m, 4) \setminus B(m, 3)$ witnesses and the entire Zimin family $a Z_k d$.

Exhaustive classification of Rahmann–Rivals classes exposed Route A's hard ceiling:

| $m$ | Total classes | A1 | Generalized A2 | One-sided with $XX/YY$ `1`-bits | Both-sided ($XY, YX \ne 0^m$) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $2$ | $6$ | $3$ ($50.0\%$) | $1$ ($16.7\%$) | $1$ ($16.7\%$) | $1$ ($16.7\%$) |
| $3$ | $20$ | $6$ ($30.0\%$) | $3$ ($15.0\%$) | $4$ ($20.0\%$) | $7$ ($35.0\%$) |
| $4$ | $55$ | $10$ ($18.2\%$) | $6$ ($10.9\%$) | $16$ ($29.1\%$) | $23$ ($41.8\%$) |
| $5$ | $141$ | $21$ ($14.9\%$) | $10$ ($7.1\%$) | $37$ ($26.2\%$) | $73$ ($51.8\%$) |

By $m = 5$, A1 and A2 accounted for only $22.0\%$ of classes. Allowing a single positive `1`-bit in $XX$ or $YY$ failed at $m = 5$ (`00010`/`00101`), where an arbitrary binary $W'$ triggers a spurious `XX[3] = 1`. It also failed at $m = 6$ (`babcab`/`abcabc`), where `YY[3] = 1` and `XX[5] = 1` force a $K_3$ inside $W$ while the master word `babcabc` is unbordered. True both-sided coupling appeared at $m = 7$ Class 2 (`aabaaca`/`adaabaa`). Solving the general conjecture required moving to Route B: colouring the component mismatch system $\mathcal{H}(M)$ directly.

---

## 3. Stage 1: Exact SAT Peeling Screens, Sharpness, and Route B (27 November 2026, `afd7ad7`–`97ab629`)

With Route A capped, Python (`PySAT` with `Cadical195` and `Glucose42`) and high-throughput C11 programs screened which structural invariants held past the OEIS horizon ($m = 10$).

### 3.1 Sharpness: The Zimin 3-Tree Family

Using the development indexing $Z_1 = bcb$, $Z_k = Z_{k-1} c_k Z_{k-1}$ (length $|Z_k| = 2^{k+1} - 1$), pairing $X = a Z_k$ and $Y = Z_k d$ of length $m = 2^{k+1}$ (originally miswritten as $2^k$ in the historical notes) yielded a $3$-tree on $n = k + 3$ components with exactly $3n - 6$ edges and $\Delta(G_2(M)) = n - 1$:

- At $k = 1$ ($m = 4$): $4$ components and $6$ edges ($K_4$).
- At $k = 2$ ($m = 8$): $5$ components and $9$ edges ($K_5 - e$, degrees $4, 4, 4, 3, 3$).
- At $k = 3$ ($m = 16$): $6$ components and $12$ edges (degrees $5, 5, 4, 4, 3, 3$).

Peeling $c_k, \dots, c_1$ in reverse Zimin order showed degeneracy $3$, proving no proof can bound $\Delta(G_2(M))$ by a constant.

### 3.2 Refuted Peeling Orders and Computational Verification

Exact SAT queries eliminated four tempting Route B shortcuts:

- Boundary-distance slot counting: refuted at $m = 6$ Class 2 (`abbcbb`/`bbcbbd`) and every $a Z_k d$.
- At most one edge per matrix entry: refuted at $m = 5$ (`00100`/`02001`), where `{y_1}` gets two neighbours from `XY` alone.
- Raw minimum multiplicity (`M1`): refuted at $m = 8$ on Zimin $a Z_2 d$ (`0.09s` in `stage0_peeling_sat.py`).
- Interior minimum multiplicity (`M3`, `M3_strong`): refuted at $m = 13$ (`XX=1000000000001 XY=0010000010011 YX=0000000000001 YY=1000000000001`), where singletons at `minDist = 1` reach degree $4$ while the `minDist = 5` component has degree $3$.

Meanwhile, boundary-distance ordering (`M2_strong`: $|\{N \in N_{G_2}(C) : \operatorname{minDist}(N) \le \operatorname{minDist}(C)\}| \le 3$) survived every test across all $q$:

| Script | Method and scope | Key finding |
| --- | --- | --- |
| `stage0a_g2_sat.py` | Exact SAT + 8-worker cube-and-conquer, $m = 4 \dots 16$ | Zero $4$-cores (`UNSAT`; $m = 16$: `42,926` vars, `281,804` clauses, `163.95s`) |
| `stage0c_search.c` | 16-thread C search, $m = 11 \dots 20$ (`186.1M` pairs) | `max_degen = 3`, `max_4core = 0`, `non4col = 0`, all densest $3$-cores hit $e = 3n - 6$ |
| `stage0_peeling_sat.py` | Exact SAT peeling screen, $m = 5 \dots 13$ | Refuted `M1`, `M3`, `M3_strong`; `M2` and `M2_strong` `UNSAT` through $m = 13$ |
| `stage1_sat_m2_checks.py` | Subset-free `M2_strong` ($m \le 15$) and `M2_simplicial` ($m = 6..11$) | `M2_strong` `UNSAT` through $m = 15$ (`114.34s`); `M2_simplicial` `UNSAT` through $m = 11$ |
| `stage0_tight_peel_analysis.py` | Tight degree-$3$ witness census, $m = 5 \dots 9$ | All `20/20` tight $3$-core classes are simplicial ($K_3$ neighbourhood) |
| `stage1_single_word_g2.py` | Exhaustive single-word $G_2(v)$, $m = 2 \dots 16$ | Always a forest (`max_degen = 1`, `max_M2_deg = 1`, `greedy2_fails = 0`) |
| `stage1_m2_greedy_probe.c` | C probe, `4.33M` exhaustive ($m \le 6$) + `52.3M` heuristic ($m = 14..24$) | `max_M2 = 3`, `non_simp = 0`, `greedy_fail = (0, 0)` |
| `stage0_gap_search.c` | Chromatic gap search, $m = 2 \dots 16$ | Found $(1 \to 2)$ and $(2 \to 3)$ gaps; zero $(\le 3 \to 4)$ gaps |
| `stage0_diamond_sat.py` | Diamond-lock SAT, $m = 5 \dots 12$ | `D4_exists` `SAT` at $m = 8, 12$; `D4_lock` `UNSAT` for all $m \in [5, 12]$ |

The `stage0a_g2_sat.py` solve times scaled smoothly across lengths. Representative runs took `0.003s` at $m = 4$ (`1,130` vars, `4,622` clauses), `0.76s` at $m = 8$ (`6,630` vars), and `9.96s` at $m = 11$ (`15,448` vars). Larger runs took `35.85s` at $m = 14$ (`29,730` vars), `78.41s` at $m = 15$ (`35,928` vars), and `163.95s` at $m = 16$ (`42,926` vars).

---

## 4. Stage 2: The Rosetta Stone, Conservation Laws, and `U_any` (27 November 2026, `b88e18e`–`6c82db3`)

Stage 2 turned empirical observation into Lean foundations and discovered the key reduction behind the final proof.

### 4.1 Syntactic vs. Semantic Quotients

In `WordOverlapProofs/SingleWordG2.lean`, we formalized the $1$-word Rosetta Stone: `single_word_g2_m2_strong` and `single_word_g2_one_degenerate`. Yet `scripts/stage2_unsat_cores.py` ($m = 5 \dots 9$) immediately revealed why the $1$-word bound could not close pairs directly: `XX >= 2` was already `SAT` at $m = 6$.

In the witness (`XX=100000 XY=000100 YX=000101 YY=100010`), `XY`, `YX`, and `YY` fused positions into quotient words `ababac` and `bacaba`. Although $M_{XX}$ was unbordered, cross-overlaps created a *hidden period* $2$ on the prefix `ababa`, giving component $c$ two `XX`-neighbours at `minDist = 0`. That forced a distinction between the *syntactic quotient* `Comp1(autocorrOf w)` and the *semantic quotient* over a coupled pair.

### 4.2 Decisive Closure Probes (`stage3_closure_probes.py`)

Before formalizing further, `scripts/stage3_closure_probes.py` (originally documented in `CLOSURE_PLAN.md`) ran three `Cadical195` probe suites:

- Probe 1A (semantic $1$-word $\operatorname{minDist}_w$ bound, $m = 3 \dots 15$): `UNSAT` at every length (`0.00s`–`0.27s`), confirming no letter has $\ge 3$ $\operatorname{minDist}_w$-non-increasing $G_2$-neighbours (and confirming `k_out + k_in <= 2` across $m = 5 \dots 13$).
- Probe 1B (extended $2$-word conservation laws, $m = 10 \dots 11$): `XX>=3`, `XY>=3`, `XX+YY>=3`, `XY+YX>=3`, and `all4_distinct` all returned `UNSAT` (`0.68s`–`9.48s`).
- Probe 1C (universal $1$-step reverse-`M2` $4$-colour extendability, $m = 5 \dots 11$): crucially, testing whether every valid $4$-colouring of the preceding prefix $P$ extends to $v^*$ turned out to be a single existential SAT query (not a $\Sigma_2^P$ / 2QBF query). Both `U_any` (arbitrary tie-breaking, `0.07s`–`11.47s`) and `U_root` (`r < v*` tie-breaking, `0.04s`–`6.62s`) returned `UNSAT` across all $m \in [5, 11]$.

Lean 4 foundations were added in `Pair/HypergraphDefs.lean`, `Pair/MinDist.lean` (zero-distance four-slot pigeonhole and unbordered base case), and `SemanticSingleWordG2.lean` (`mergeLetter` periodicity and interior localization). However, trying to close `g2_three_degenerate` via bordered $d^* \ge 1$ conservation laws (`diag_g2_le_two`, `cross_g2_le_two`, `not_all4_distinct_g2`) proved too tightly coupled. A cleaner abstraction was waiting inside `U_any`.

---

## 5. Stage 3: The Visibility-Horizon Breakthrough and One-Sided Closure (28–29 November 2026, `f3283c7`–`b8e5f56`)

Stage 3 dropped matrix `0`-bit bookkeeping completely and focused on the local *visibility-horizon* problem induced by any failed step of `U_any`.

### 5.1 From `U_any` to the Two-Axiom System `2H_min`

Encode the target component $v^*$ as `*`, already-coloured components in $P$ as colours `0..q-1`, and uncoloured components outside $P \cup \{v^*\}$ as `?` (later refined to fresh colours when hole-free). Define `slotDist_own(u)`, *star set* `S`, *star horizon* `d*`, *shell* `Shell(W) = {u : W[u] != ? and slotDist_own(u) <= d*}`, exact *full-match shifts* `F(W)` forming graph `G_F`, and *blocking shifts* avoiding `?` and matching `(*, c)` or `(c, *)`.

Initially `2H_relaxed` kept four axioms: no `?` strictly inside `dist < d*`, `S` connected in `G_F`, every non-`?` slot reaches `Shell(W)` through non-`?` vertices in `G_F`, and four distinct blocked colours. Ablations in `scripts/stage6_visibility_horizon.py` revealed that Axiom 1 was redundant (`drop_bound` stayed `UNSAT` across all `15` tested shapes), giving the minimal two-axiom system `2H_min`.

Every other axiom proved essential under SAT ablation:

- Main push (`q = 4`, `block_k = 4`): all `26` shapes returned `UNSAT` for both `1H` and `2H_relaxed` (squares up to `(11, 11)` in `29.95s`, unequal pairs up to `(12, 5)` in `3.67s`).
- Palette independence (`q = 5`): all `10` shapes (`(5, 5)..(8, 8)` and `(6, 4)..(9, 5)`) stayed `UNSAT` (`0.36s`–`8.44s`).
- Connectivity ablation (`2H_unconn`): dropping `*`-connectivity flipped even squares `(6, 6)` (`31*312`/`013*13`) and `(8, 8)` (`022*0223`/`1220*220`) to `SAT`, revealing an infinite `(2k, 2k)` family and a `(12, 12)` doubled witness.
- Visibility ablations: `vis_X_only`, `vis_partners_only`, `L2_noq_min_center`, and Shell-Colour-only all flipped to `SAT` on small shapes (`(5, 5)`, `(8, 4)`, `(8, 8)`, `(9, 5)`).

### 5.2 Four Core Base Proofs and Universal Push Thresholds

Informal proofs came first, followed immediately by zero-dependency Lean 4 formalizations across `VisibilityDefs.lean`, `OneWord2HMin.lean`, `VisibilityHorizon.lean`, and `UniversalPush.lean`:

1. `d* = 0` ceiling: `Shell(W)` holds at most four endpoint slots, one occupied by `*`, so shell reachability leaves at most `3` colours in all of `W`.
2. `1H` ceiling (single `*`, arbitrary `m_X, m_Y`): boundary reduction cuts to `d* >= 1` and `m_X, m_Y <= 2d* + 2`. A `3`-cross-shift commutator forces either four cross-shifts or one `XX(t)` plus three cross-shifts, both closed by classical zero-hole Fine–Wilf on a hole-free interval.
3. `C_center` ceiling (`max(m_X, m_Y) <= 2d* + 2`): `S` has at most one `*` per word (`|S| in {1, 2}`). Either `1H` applies, or the unique `*` in each word aligns on a length-`(2d* + 1)` core `U`, leaving at most `3` colours (`a`, `b`, and one commutator colour `c_U`).
4. One-word `2H_min` (`XX <= 1`, without `*`-connectivity): verified `UNSAT` through `m = 22` in `stage6_one_word_2hmin.py`, then proved by minimal-length induction. The `s_1`-push lemma yields `m >= 2d* + 3` and forces a minimal period `p_0 = min F(X)` with `d* + 1 <= p_0 <= m - d* - 2`; contracting to border `B = X[0..m-p_0-1]` preserves `d*`, visibility (via Fine–Wilf), and both blocking shifts.

Next, `scripts/stage6_two_word_regime2.py` shattered a hoped-for shortcut: `XX >= 3` flipped `SAT` at `(13, 7)` via `(0*02030*020*0, 030*020)` (`d* = 1`, `XX(11)`, `XX(8)`, `XX(6)`). Yet `total <= 3` held through `(15, 7)`, `(16, 8)`, and `(17, 9)`, and SAT minimal UNSAT cores isolated the exact sharp thresholds of the Universal Push Lemmas in `UniversalPush.lean`:

- `xx_push_lemma`: two `XX` blocking shifts `s_1 < s_2` satisfy `s_1 >= d* + 1` (and symmetrically for `YY`).
- `three_cross_push_staggered` / `three_cross_push_square`: requires the middle shift to be staggered across a word boundary; unguarded, it fails at `(15, 7)` (two adjacent target symbols at positions `3,4` and `10,11` in `012**20120**010`, paired with `120*201`) and at `(25, 9)`.
- `xx_2cross_push`: requires `t <= m_Y`; fails sharply at `(9, 3)` (`(0112*1120, 211)`, `t = 4 > m_Y = 3`).
- `xx_yy_cross_push`: requires cross-overlap width `crossWidth >= t + r`; fails at `(11, 9)` (`w = 5 < 7`) and `(30, 30)` (`w = 7 < 9`).

Next, `VisibilityBridge.lean` linked `g2_three_degenerate` and `pair_saturation_q4` to the equal-length bound `SquareRegime2Bound`. Scripts `stage7_square_regime2.py` through `stage10_deep_analysis.py` then guided Lean closures of `NoCrossF.lean`, `SingleStar.lean`, `SingleStarClose.lean`, and `OneSidedReduce/Close/Main.lean` (closing `2H_single` and one-sided multi-star in `ef980f7` and `5504136`). Commit `b8e5f56` added the initial equal-length `TwoSidedPair11.lean` and the multi-star trigger lemma.

---

## 6. Stage 4: Rectangular Lifting of Multi-Star Contractions and `1+1` (3–7 December 2026, `ce82bc3`–`460bcfa`)

Formalizing the two-sided multi-star branch immediately exposed a fundamental induction-loading fact: contractions that delete a single-word period or factor (`R1_CX`, `R2_EmbSplice`, `R5_StraddlePref`) shrink only $X$, turning an equal-length (`Square`) pair `(m, m)` into an unequal-length (`Rect`) pair `(m_X, m_Y)`.

The proof therefore lifted to `RectTwoSidedInv` (`TwoSidedMultiDefs.lean`) and generalized the `1+1` base case from equal lengths to arbitrary lengths (`TwoSidedPair11Rect.lean`, which eventually reached `17,057` lines). Commits between 3 and 7 December closed the triggers one by one:

- `ff702e2` (4 Dec): finished `R2_EmbSplice` (`TwoSidedMultiR2.lean`), advancing `R1_CX`, `R5`, `R3`, and rectangular `1+1`.
- `962f0a0` (5 Dec): finished `R3_C2` Case 1 (`rect_r3_case1_contract` in `TwoSidedMultiR3.lean`).
- `a454cdf` (5 Dec): checkpointed `R5` cross-block reduction and `R1` Case 2 / Case 3 foundations.
- `3113477` (6 Dec): completed `R5_StraddlePref` (`TwoSidedMultiR5.lean`) and Phase 2 of `TwoSidedPair11Rect.lean`.
- `736bc35` (6 Dec): built the `R1` Case 3 dual local-window trap and supporting Fine–Wilf lemmas.
- `460bcfa` (7 Dec): completed `R3_C2` Case 2 (`TwoSidedMultiR3Case2.lean`) and the master strong-induction assembly (`TwoSidedMain.lean`), leaving only `R1_CX` Case 3 (`E1`/`E2`).

---

## 7. Stage 5: Resolving `R1_CX` and Completing the Proof (7–8 December 2026, `582a535`–`5fb9cb8`)

The final open subcase was `R1_CX` Case 3 (`E1`/`E2`) inside `TwoSidedMultiR1.lean`. Here, PySAT period-tuple checks up to $m_Y \le 250$ saved days of wasted Lean effort by falsifying three natural shortcuts:

- Fixed period tables failed at $m_Y = 111$.
- Critical Factorization shortcuts failed at $m_Y = 120$.
- Naive single-word $Y$-contraction failed under a middle cross-overlap.

That diagnostic clarity drove the simultaneous-splice design in `TwoSidedMultiR1Splice.lean` (`3,340` lines) alongside `TwoSidedMultiR1.lean` (`6,374` lines). On 8 December 2026, commit `5fb9cb8` discharged both `g2_three_degenerate` and `pair_saturation_q4` unconditionally in Lean 4 core — zero `sorry`, zero external dependencies, `80,850` total lines of Lean code.

---

## 8. Stage 6: Post-Completion Cleanup and the State of `main` (8–22 December 2026, `10af83f`–`ac335e9`)

With the proof kernel-verified, commits through 22 December cleaned the codebase, added verification infrastructure, and prepared the paper and repository:

- Lean pruning and decoupling (`10af83f`, `bc50e19`, `f0c93f5`): deleted the superseded equal-length `TwoSidedPair11.lean`, pruned 386 unused declarations (reducing Lean code from `80,850` to `68,947` lines), trimmed `Regimes.lean` to standalone `pair_saturation_unbordered`, moved `xy_zero_eq_false` to `Defs.lean`, and decoupled `MinDist.lean`.
- Documentation and CI (`4c8f6c5`–`75c763b`): added `CODEBASE_WALKTHROUGH.md`, Left to Solve benchmark status (`4d44fea`), MIT licence, `CITATION.cff`, `scripts/requirements.txt`, GitHub Actions Lean CI with elan/lake caching, and Zenodo / MathOverflow citations in `paper/word_overlap_pair_saturation.tex`.
- Paper clarity updates on `main` (`d1a5a6d`–`ac335e9`, 22 Dec 2026): added the greedy $4$-colouring corollary, polished Figures 1–2, standardized *masked word* and pairwise $G_2$ conflict edges in the paper, added conflict and configuration examples, and added Remark 3.1 explaining why arbitrary-length lifting is essential.

### Snapshot of the `main` Branch at `ac335e9` (34 Lean Files, 68,947 Lines)

| Layer / group | Modules on `main` (line counts) | Subtotal |
| --- | --- | ---: |
| Root & core | `WordOverlapProofs.lean` (33), `Basic` (165), `FineWilf` (185), `SingleWord` (792), `SingleWordG2` (1,253), `SemanticSingleWordG2` (200) | 2,628 |
| Pair definitions & entry | `Defs` (131), `HypergraphDefs` (176), `MinDist` (79), `Regimes` (93), `Witnesses` (106), `Hypergraph` (31) | 616 |
| Visibility & bridge | `CrossOverlap` (149), `VisibilityDefs` (242), `OneWord2HMin` (160), `UniversalPush` (339), `VisibilityHorizon` (1,987), `VisibilityBridge` (1,219), `NoCrossF` (2,142) | 6,238 |
| Single-star & one-sided | `SingleStar` (2,481), `SingleStarClose` (2,749), `OneSidedReduce` (2,053), `OneSidedClose` (3,119), `OneSidedMain` (2,759) | 13,161 |
| Two-sided multi-star | `TwoSidedMultiDefs` (2,259), `TwoSidedMulti` (3,359), `TwoSidedMultiR1` (6,374), `TwoSidedMultiR1Splice` (3,340), `TwoSidedMultiR2` (1,417), `TwoSidedMultiR3` (5,300), `TwoSidedMultiR3Case2` (4,138), `TwoSidedMultiR5` (2,867), `TwoSidedMain` (193) | 29,247 |
| Arbitrary-length `1+1` | `TwoSidedPair11Rect` (17,057) | 17,057 |
| Total on `main` | 34 Lean files, zero external dependencies, zero `sorry` | 68,947 |

### Subsequent Branch (`1-simplify-the-lean-proof`)

This history ends at `main` (`ac335e9`). The follow-up branch `1-simplify-the-lean-proof` used five `stage11_*.py` ablation probes to extract `BorderProj.lean`, `BlocksTransfer.lean` (`universal_blocks_transfer`), and `FactorExcision.lean`. That refactor cut the Lean library by 68.9%, from 34 files (68,947 lines) to 31 files (21,453 lines). It also standardized terminology across Lean, Python, docs, and the paper, and added `scripts/README.md` and `sat_timeout.py`.
