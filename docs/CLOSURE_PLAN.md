# Closure Plan for `g2_three_degenerate` and `pair_saturation_q4`

> Historical pre-completion research note (Phase 1–3). For the current unified terminology and simplified Lean 4 architecture (`31` files, `21,453` lines), see [TERMINOLOGY.md](./TERMINOLOGY.md) and [CODEBASE_WALKTHROUGH.md](./CODEBASE_WALKTHROUGH.md).

This plan sets out the three concrete steps from the Phase 2 synthesis in [PAIR_SATURATION_STRATEGY.md](./PAIR_SATURATION_STRATEGY.md) and [word_overlap_pair_saturation.tex](../paper/word_overlap_pair_saturation.tex) to discharge both open `sorry` targets in `WordOverlapProofs/Pair/Hypergraph.lean`.

## Preliminary Structural Findings

Two sanity findings constrain the proof architecture:

1. Semantic single-word bound requires $\operatorname{minDist}$ filtering: Across all words $w$ of length $m = 3 \dots 8$, the letter-level *semantic $G_2$-degree* bounded by $\operatorname{minDist}_w(N) \le \operatorname{minDist}_w(c)$ is at most $1$ for $m \le 5$ and at most $2$ for $m = 6, 7, 8$ (first hitting $2$ at $m = 6$ on `011021`). Without the $\operatorname{minDist}_w$ filter, however, unrestricted single-word $G_2$-degree already reaches $3$ at $m = 8$ on Zimin $Z_2 d = \mathtt{abacabad}$ (`01020103`), where boundary letter $d$ touches $a, b, c$. Moreover, without enforcing $1$-bit closure (`SameComp M`), an arbitrary word pair reaches four $\operatorname{minDist}$-non-increasing $G_2$-neighbours already at $m = 6$. Therefore the Step 2 proof must track joint $1$-bit closure alongside $\operatorname{minDist}_M$, while the $d^* = 0$ base case follows immediately because only four boundary slots have $\operatorname{slotDist} = 0$.
2. Universal $1$-step $4$-colour extendability passes $m = 2 \dots 5$: Exhaustive checking over all $222$ realizable classes ($m = 2 \dots 5$), every vertex $v^*$, every tie-breaking order among equal-$\operatorname{minDist}$ vertices, and every valid $4$-colouring of the preceding prefix $P$ found `0` extension failures.

## Step 1: Decisive SAT Probes (`scripts/stage3_closure_probes.py`) [Completed]

All three PySAT (`Cadical195`) probe suites ran cleanly to completion with zero timeouts:

* Probe 1A (Semantic 1-word `minDist_w` bound, $m = 3 \dots 15$): Returns `UNSAT` for every $m \in [3, 15]$ (`0.00s` at $m = 3 \dots 7$ up to `0.27s` at $m = 15$), confirming that no symbol in any word $w \in \operatorname{Word}(m, q)$ has $\ge 3$ letter-level $G_2$-neighbours with $\operatorname{minDist}_w(N) \le \operatorname{minDist}_w(c)$. In the RGS census, $4/203$ words reach semantic degree $2$ at $m = 6$ (all with $d^* = 1$, neighbour distances $(0, 0)$, shifts $(3, 4)$), and $17/877$ reach semantic degree $2$ at $m = 7$ ($16$ with $(1, (0, 0), (4, 5))$ and $1$ with $(2, (0, 1), (3, 4))$). Further $m = 5 \dots 13$ shell checks show `(out >= 2, in >= 1)` and `(out >= 1, in >= 2)` are both `UNSAT`, isolating $k_{\text{out}} + k_{\text{in}} \le 2$.
* Probe 1B (Extended 2-word conservation laws, $m = 10 \dots 11$): `XX>=3`, `XY>=3`, `XX+YY>=3`, `XY+YX>=3`, and `all4_distinct` all return `UNSAT` at both $m = 10$ (`0.68s`–`5.03s`) and $m = 11$ (`0.96s`–`9.48s`).
* Probe 1C (Universal $1$-step reverse-`M2` $4$-colour extendability, $m = 5 \dots 11$): Both `U_any` (arbitrary tie-breaking on equal `minDist`, `0.07s`–`11.47s`) and `U_root` ($r < v^*$ tie-breaking, `0.04s`–`6.62s`) return `UNSAT` across all $m \in [5, 11]$. Step 3 therefore adopts the direct quantifier-free $1$-step extension invariant.

## Step 2: Analytic Proof and Lean 4 Formalization of `g2_three_degenerate` [Foundations Completed; Bordered Cases Open]

Completed in pure Lean 4 (zero external dependencies, zero `sorry`):

1. `WordOverlapProofs/Pair/HypergraphDefs.lean`: Extracted core slot, $1$-bit component, hypergraph colouring (`realizable_iff_validColoring`), and `G2Edge` definitions cleanly.
2. `WordOverlapProofs/Pair/MinDist.lean`: Proved `minDistLeComp` total preorder, `exists_minDist_max_comp`, `g2_three_degenerate_of_m2_strong`, zero-distance four-slot pigeonhole (`pair_g2_m2_strong_zero_dist`), shift bound `g2Edge_shift_lt_sub_minDist`, unbordered base case `pair_g2_m2_strong_unbordered`, and interior mismatch localization (`g2Edge_interior_mismatch_of_pos_minDist`).
3. `WordOverlapProofs/SemanticSingleWordG2.lean`: Formalized `SemG2Edge`, `mergeLetter` periodicity (`hasPeriod_mergeLetter_of_semG2Edge`), zero-distance uniqueness (`sem_g2_m2_strong_zero_dist`), and interior shell restriction (`semG2Edge_interior_of_not_end`).

Remaining open work to close `g2_three_degenerate`:

1. Finish the shell/periodicity coupling step inside `WordOverlapProofs/SemanticSingleWordG2.lean` proving `k_out + k_in <= 2` (`sem_g2_m2_strong`) from `semG2Edge_interior_of_not_end` and `FineWilf.lean`.
2. Add `WordOverlapProofs/Pair/ConservationLaws.lean` to prove the bordered $d^* \ge 1$ conservation bounds (`diag_g2_le_two`, `cross_g2_le_two`, `not_all4_distinct_g2`) and discharge `g2_three_degenerate` in `WordOverlapProofs/Pair/Hypergraph.lean`.

## Step 3: Analytic Proof and Lean 4 Formalization of `pair_saturation_q4`

1. Create `WordOverlapProofs/Pair/GreedyColoring.lean` formalizing partial valid $4$-colourings along reverse-`M2` order (non-decreasing `minDist`), proving the $1$-step extension lemma across both the $\le 2$ earlier $G_2$-neighbour case (two safe colours against finishing higher-arity clauses) and the tight $3$-neighbour case (ruling out monochromatic completions via $K_5 - e$ diamond-lock impossibility and `M2_simplicial` structure).
2. Induct over an enumeration of all components ordered by non-decreasing `minDist` to discharge `pair_saturation_q4` in `WordOverlapProofs/Pair/Hypergraph.lean` via `realizable_iff_validColoring`.
3. Verify `lake build` and `grep -rn "sorry" WordOverlapProofs/` return zero errors and zero `sorry` declarations across the entire Lean 4 codebase, then update `README.md`, strategy docs, and `paper/word_overlap_pair_saturation.tex`.
