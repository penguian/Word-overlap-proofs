# Lean 4 Codebase Walkthrough and Development Provenance

## 1. Overview and Reading Map

This guide documents the Lean 4 codebase, visual architecture, verification audit, and twelve-day development provenance for `Word-overlap-proofs` at commit `f0c93f5`. For formal mathematical definitions, Theorem 1.1, the five-step proof sketch, Phase 1–2 SAT/C tables, landmark SAT-proof comparison, proof complexity assessment, dated Left to Solve benchmark status (8 December 2026), glossary, symbol table, and verified bibliography, see [word_overlap_pair_saturation.tex](../paper/word_overlap_pair_saturation.tex) alongside [references.bib](../paper/references.bib) and [citation_evidence.md](../paper/citation_evidence.md). For build and quick-check commands, see [README.md](../README.md).

---

## 2. Visual Proof Architecture

Four dependency views show how realizable correlation matrices map through equality components, pattern-word visibility, and rectangular contractions to `Hypergraph.lean`.

### 2.1 Correlation Matrix to Component Hypergraph

```mermaid
flowchart LR
  XY["Word pair (X, Y) over Fin q"] -->|"1-bits fuse equal slots"| COMP["Equality components C_1, ..., C_k"]
  XY -->|"0-bits forbid monochromatic shifts"| ZERO["0-shift clauses (E, s)"]
  COMP --> H["Component hypergraph H(M)"]
  ZERO -->|"Disjunctive mismatch clauses"| H
  H -->|"Clauses with one disagreeing pair"| G2["2-edge subgraph G_2(M)"]
  COMP -->|"Min boundary distance of slots"| MD["Component distance compMinDist(M, C)"]
```

### 2.2 Pattern-Word Visibility Game

```mermaid
flowchart LR
  S["Star locus S (.star): target component C"] ---|"Smallest boundary distance dstar"| SH["Shell: slots at distance <= dstar"]
  S ---|"Connected via full matches (StarConn)"| S
  COL["Blocked colours c_0..c_3 (.col c)"] ---|"Blocked shifts (Blocks2)"| S
  COL ---|"Walkable to Shell (Reach2)"| SH
```

### 2.3 Two-Sided Multi-Star Contraction Triggers

```mermaid
flowchart LR
  P["Two-sided multi-star pair (|S| >= 3)"] -->|"Self-period in X + gap uniqueness (R1_CX)"| R1["Shrink X (or splice X and Y)"]
  P -->|"Two embedded cross shifts (R2_EmbSplice)"| R2["Splice middle out of X"]
  P -->|"Straddling prefix cross shifts (R5_StraddlePref)"| R5["Shrink prefix of X"]
  P -->|"Two overhanging cross shifts (R3_C2)"| R3["Shrink X and Y together"]
  P -->|"Self-period in Y (R4_SimSplice / R4_CY_Ov)"| R4["Shrink Y (or X and Y)"]
```

### 2.4 Top-Level Five-Step Reduction Pipeline

```mermaid
flowchart TD
  H["Realizable correlation matrix M over Fin q"] -->|"Equality components and hypergraph (HypergraphDefs)"| VB["Boundary-distance ordering (VisibilityBridge)"]
  VB -->|"Failed greedy extension (extend_validPartialColoring_of_regime2)"| SR2["Pattern-word visibility bound (SquareRegime2BoundAt)"]
  SR2 -->|"Boundary cases dstar = 0 or m <= 2*dstar + 2"| Easy["Direct shell closure (VisibilityHorizon, VisibilityBridge)"]
  SR2 -->|"Wide cross-match test (NoCrossF)"| CrossSplit{"Wide cross-word full match?"}
  CrossSplit -->|"None exists (no_wide_cross_F_at_most_three)"| NoCF["At most 3 blocked colours"]
  CrossSplit -->|"All stars in one word (one_sided_at_most_three)"| OS["One-sided closure (OneSidedMain)"]
  CrossSplit -->|"Stars in both X and Y"| TS{"Multi-star or 1+1?"}
  TS -->|"Multi-star: six-way trigger (rect_multi_star_trigger)"| R15["Rectangular contractions (R1 to R5)"]
  R15 -->|"Strong induction on mX + mY"| P11["Rectangular 1+1 impossibility (TwoSidedPair11Rect)"]
  P11 -->|"Combined contradiction (TwoSidedMain)"| Final["Unconditional main theorems (Hypergraph)"]
```

---

## 3. Lean 4 Codebase Walkthrough (34 Files, 68,947 Lines at `f0c93f5`)

Every module below compiles cleanly in Lean 4.36.0 core with zero external dependencies, zero `sorry`, zero custom `axiom`, zero `maxHeartbeats` overrides, and zero compiler warnings.

- [WordOverlapProofs.lean](../WordOverlapProofs.lean) (33 lines): root umbrella module re-exporting every layer of the library.

### 3.1 Layer 1: Core Word Primitives and Single-Word Theory (2,595 lines)

- [Basic.lean](../WordOverlapProofs/Basic.lean) (165 lines): defines `Word`, `BoolVec`, `instDecidableEqBoolVec`, `overlapMatch` (with full equivalence characterizations), `Word.castLE`, and `Word.reverse` with `overlapMatch_reverse`.
- [FineWilf.lean](../WordOverlapProofs/FineWilf.lean) (185 lines): proves Fine and Wilf's periodicity lemma (`fine_wilf`) from scratch in Lean core.
- [SingleWord.lean](../WordOverlapProofs/SingleWord.lean) (792 lines): formalizes single-word autocorrelations (`autocorrOf`, `RealizableAC`), equivalence closure (`ACEquiv`, `eq_of_acEquiv`), mismatch extraction (`exists_mismatch_of_false_bit`), and proves `autocorr_q2_saturation` and `realizableAC_iff_binary`.
- [SingleWordG2.lean](../WordOverlapProofs/SingleWordG2.lean) (1,253 lines): proves the single-word Rosetta Stone `single_word_g2_m2_strong` and its $1$-degeneracy corollary `single_word_g2_one_degenerate`.
- [SemanticSingleWordG2.lean](../WordOverlapProofs/SemanticSingleWordG2.lean) (200 lines): proves letter-level single-word properties (`slotDist1`, `minDistLeWord`, `SemG2Edge`, `hasPeriod_mergeLetter_of_semG2Edge`, `sem_g2_m2_strong_zero_dist`, `semG2Edge_interior_of_not_end`).

### 3.2 Layer 2: Pair Matrices, Hypergraphs, Sub-Regimes, and Witnesses (616 lines)

- [Defs.lean](../WordOverlapProofs/Pair/Defs.lean) (131 lines): defines `Entry`, `CorrMatrix`, `corrMatrixOf`, `Realizable`, `realizable_mono`, the Rahmann–Rivals symmetry group (`CorrMatrix.transpose`, `CorrMatrix.swapWords`, `CorrMatrix.transposeSwap`, `realizable_of_sameCorrClass`), and `xy_zero_eq_false`.
- [HypergraphDefs.lean](../WordOverlapProofs/Pair/HypergraphDefs.lean) (176 lines): defines `Slot`, `alignedSlots`, `OneBitStep`, `SameComp`, `Component`, `ValidHypergraphColoring`, `realizable_iff_validColoring`, and `G2Edge`.
- [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean) (79 lines): defines `slotDist2` and `minDistLeComp`, proves `g2_three_degenerate_of_m2_strong`, and is decoupled from `Regimes.lean`.
- [Regimes.lean](../WordOverlapProofs/Pair/Regimes.lean) (93 lines): standalone direct proof of the unbordered regime `pair_saturation_unbordered` (`XY = YX = 0^m`), kept outside the main proof chain.
- [Witnesses.lean](../WordOverlapProofs/Pair/Witnesses.lean) (106 lines): kernel-checked (`by decide`) extremal $q = 4$ forcing witnesses for $m = 4, 6, 7$, plus `check_m9_k5_blocks_all_merges` and `check_m9_k5_realizable_q2`.
- [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean) (31 lines): states and unconditionally proves both top-level theorems `g2_three_degenerate` and `pair_saturation_q4` via `TwoSidedMain`.

### 3.3 Layer 3: Visibility-Horizon Framework and Universal Push Lemmas (6,238 lines)

- [VisibilityDefs.lean](../WordOverlapProofs/Pair/VisibilityDefs.lean) (242 lines): defines `Sym`, `PWord`, `FullMatch1`, `FullMatchCross`, `Blocks1`, `BlocksCross`, `HasMinStarDist2`, `Blocks2`, `FullMatchEdge`, `Reach2`, `StarConn`, and `exists_min_nat`.
- [VisibilityHorizon.lean](../WordOverlapProofs/Pair/VisibilityHorizon.lean) (1,987 lines): proves visibility-horizon transfer lemmas, swap/reverse symmetries (`blocksCross_swap`, `blocks2_reverse`), `two_word_2hmin_dstar_zero`, `two_word_1h_at_most_three`, and `two_word_ccenter_at_most_three`.
- [VisibilityBridge.lean](../WordOverlapProofs/Pair/VisibilityBridge.lean) (1,219 lines): defines `SquareRegime2BoundAt`, `SquareRegime2Bound`, and `ValidPartialColoring`; closes $d^* = 0$ (`two_word_dstar_zero_of_blk_reach`) and $m \le 2d^* + 2$ (`square_visibility_at_most_three_of_regime2`); proves `pair_m2_strong_of_regime2`, `extend_validPartialColoring_of_regime2`, `pair_g2_three_degenerate_of_regime2`, and `pair_saturation_q4_of_regime2`.
- [OneWord2HMin.lean](../WordOverlapProofs/Pair/OneWord2HMin.lean) (160 lines): proves the Universal Same-Word `XX`-Push Lemma (`blocks1_le_sub_dstar`, `xx_push_lemma`, `blocks1_same_shift_eq_col`).
- [UniversalPush.lean](../WordOverlapProofs/Pair/UniversalPush.lean) (339 lines): proves `crossWidth`, `blocksCross_bound_hi`, `blocks1_exists_star`, `blocksCross_other_col`, and `three_cross_push_staggered`.
- [CrossOverlap.lean](../WordOverlapProofs/Pair/CrossOverlap.lean) (149 lines): proves `blocks1_ge_dstar_add_one_of_two`, `starConn_exists_star_cross`, and `fullMatch1_no_short_period_of_star`.
- [NoCrossF.lean](../WordOverlapProofs/Pair/NoCrossF.lean) (2,142 lines): proves `split_vis_at_most_three`, `no_wide_cross_F_at_most_three`, and `exists_wide_cross_F_of_regime2`.

### 3.4 Layer 4: One-Sided Square Regime 2 Closure (13,161 lines)

- [SingleStar.lean](../WordOverlapProofs/Pair/SingleStar.lean) (2,481 lines): defines `SingleStarInv` and `uvzV`, and normalizes single-star (`2H_single`, $|S| = 1$) pairs via `single_star_normalize`.
- [SingleStarClose.lean](../WordOverlapProofs/Pair/SingleStarClose.lean) (2,749 lines): eliminates single-star core subcases via `H_cycle_three_colors` and `cross_neg_window_at_most_two`, proving `single_star_inv_at_most_three` and `single_star_at_most_three`.
- [OneSidedReduce.lean](../WordOverlapProofs/Pair/OneSidedReduce.lean) (2,053 lines): contracts one-sided multi-star configurations via `one_sided_X_contract_to_single_star` and `rect_Y_contract_to_min` to reduced cores (`rect_state0_at_most_three`, `rect_state1_at_most_three`).
- [OneSidedClose.lean](../WordOverlapProofs/Pair/OneSidedClose.lean) (3,119 lines): closes the short-$Y$ core (`rect_shortY_at_most_three`).
- [OneSidedMain.lean](../WordOverlapProofs/Pair/OneSidedMain.lean) (2,759 lines): closes the remaining long-$Y$ case (`rect_longY_sub2_at_most_three`) and proves `one_sided_at_most_three`.

### 3.5 Layer 5: Two-Sided Rectangular Multi-Star Reduction and Main Assembly (29,247 lines)

- [TwoSidedMultiDefs.lean](../WordOverlapProofs/Pair/TwoSidedMultiDefs.lean) (2,259 lines): defines `RectTwoSidedInv` and its symmetries, closes equal-word landings (`one_word_four_blocks_false`, `rect_eq_words_false`), and proves the six-way trigger disjunction `rect_multi_star_trigger`.
- [TwoSidedMulti.lean](../WordOverlapProofs/Pair/TwoSidedMulti.lean) (3,359 lines): defines `SoftRectInv` and `softRectInv_to_inv_or_false`, and proves `rect_r4_sim_splice_contract` and `rect_r4_cy_ov_contract`.
- [TwoSidedMultiR2.lean](../WordOverlapProofs/Pair/TwoSidedMultiR2.lean) (1,417 lines): proves all embedded-splice contraction transfers and `rect_r2_emb_splice_contract`.
- [TwoSidedMultiR5.lean](../WordOverlapProofs/Pair/TwoSidedMultiR5.lean) (2,867 lines): proves straddling-prefix contraction transfers, blocking-shift reductions, and `rect_r5_straddle_pref_contract`.
- [TwoSidedMultiR3.lean](../WordOverlapProofs/Pair/TwoSidedMultiR3.lean) (5,300 lines): proves `r3_case_split`, simultaneous right-overhanging contraction transfers, and `rect_r3_case1_contract`.
- [TwoSidedMultiR3Case2.lean](../WordOverlapProofs/Pair/TwoSidedMultiR3Case2.lean) (4,138 lines): proves `rect_r4Y_contract_empty_gap`, `rect_r4Y_contract_of_no_mid`, and `rect_r3_c2_contract_of_r1`.
- [TwoSidedMultiR1Splice.lean](../WordOverlapProofs/Pair/TwoSidedMultiR1Splice.lean) (3,340 lines): closes the residual `R1_CX` sub-period cases via `rect_r4Y_contract_empty_gap`, `rect_r4Y_contract_of_no_mid`, and the simultaneous splice `(r1X', r4Y')`, exporting `rect_r1_e1e2_contract`.
- [TwoSidedMultiR1.lean](../WordOverlapProofs/Pair/TwoSidedMultiR1.lean) (6,374 lines): proves prefix truncation of $X$ (`r1X'`), closes both-gap and exit-locked witness subcases, dispatches sub-period cases to `rect_r1_e1e2_contract`, and exports `rect_r1_cx_contract`.
- [TwoSidedMain.lean](../WordOverlapProofs/Pair/TwoSidedMain.lean) (193 lines): defines `R1Contract` and `R3Contract`, instantiates both unconditionally, and proves `rect_two_sided_false`, `square_regime2_bound`, `g2_three_degenerate_proved`, and `pair_saturation_q4_proved`.

### 3.6 Layer 6: Two-Sided `1+1` Base Case (17,057 lines)

- [TwoSidedPair11Rect.lean](../WordOverlapProofs/Pair/TwoSidedPair11Rect.lean) (17,057 lines): formalizes rectangular `1+1` normalization (`Rect11Norm`, `RectBlocksDisp11`), closes both right and left symmetric window subcases (`VcoreRightTwoClose`, `VcoreLeftTwoClose`), and proves `rect_two_sided_11_false`.

---

## 4. Verification and Axiom Audit

At commit `f0c93f5`, the repository passes the following verification checks from the repository root:

- Clean full build: `lake build` compiles all 70 jobs with exit code 0 and zero compiler warnings on Lean 4.36.0 core with zero Mathlib or external dependencies.
- Completeness and purity: searching all 34 `.lean` files confirms zero occurrences of `sorry`, zero custom `axiom` declarations, and zero `maxHeartbeats` overrides outside comments.
- Kernel axiom audit: evaluating `#print axioms` on `WordOverlapProofs.Pair.g2_three_degenerate` and `WordOverlapProofs.Pair.pair_saturation_q4` (as well as `rect_two_sided_false` and `square_regime2_bound`) reports only the three standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Small trusted definition base: an independent mathematical referee needs to inspect only the problem definitions and top-level theorem statements in [Basic.lean](../WordOverlapProofs/Basic.lean) (165 lines), [Defs.lean](../WordOverlapProofs/Pair/Defs.lean) (131 lines), [HypergraphDefs.lean](../WordOverlapProofs/Pair/HypergraphDefs.lean) (176 lines), and [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean) (31 lines) — 503 lines in total.

---

## 5. Development History and SAT Diagnostic Workflow

### 5.1 Six-Phase Git History (`181a3b3` through `f0c93f5`)

1. Phase 1 — Foundations and early obstructions (26 Nov 2026, `181a3b3`–`672eaf9`): Set up Lean 4 core primitives, proved Fine–Wilf (`FineWilf.lean`) and single-word binary saturation (`SingleWord.lean`), formalized the component hypergraph bridge, verified the $m = 4, 6, 7$ forcing witnesses and $m = 9$ $K_5$ global-merge refutation, and proved early unbordered Route A regimes (`Regimes.lean`).
2. Phase 2 — SAT-guided peeling and the boundary-distance invariant (27 Nov 2026, `afd7ad7`–`6c82db3`): Bounded SAT and C searches ($m = 14\text{–}24$ greedy colouring and $m = 15\text{–}16$ cube-and-conquer $4$-core elimination) singled out component boundary distance (`compMinDist`), culminating in the single-word Rosetta Stone (`SingleWordG2.lean`).
3. Phase 3 — Visibility horizon and one-sided closure (28–29 Nov 2026, `db90191`–`b8e5f56`): Translated greedy $4$-colouring across all hyperedge arities into `SquareRegime2BoundAt` (`VisibilityDefs.lean`, `VisibilityBridge.lean`), closed the no-wide-cross-match (`NoCrossF.lean`), single-star (`SingleStar.lean`, `SingleStarClose.lean`), and one-sided multi-star (`OneSidedMain.lean`) branches, and laid down the square `1+1` base case (`TwoSidedPair11.lean`) and six-trigger multi-star decomposition.
4. Phase 4 — Rectangular lifting of multi-star contractions (3–7 Dec 2026, `ce82bc3`–`460bcfa`): Generalized equal-length pairs to rectangular pairs (`TwoSidedMultiDefs.lean`) and rectangular `1+1` (`TwoSidedPair11Rect.lean`), completing five of the six contractions (`R4`, `R2`, `R5`, `R3_C2`) plus the master strong-induction assembly (`TwoSidedMain.lean`), leaving only the trapped-orbit witness case in self-period contraction `R1_CX`.
5. Phase 5 — Resolving `R1_CX` and closing the main theorems (7–8 Dec 2026, `582a535`–`5fb9cb8`): Structured PySAT checks on period tuples up to $m_Y \le 250$ ruled out fixed period tables (counterexample at $m_Y = 111$), Critical Factorisation ($m_Y = 120$), and single-word $Y$-contraction under a middle cross-match, validated zero counterexamples for `(r1X', r4Y')`, and surfaced a five-colour counterexample in $q_0 < s < p_X$ revealing the missing cross-block alternative for the five-level reduction. Formalizing those mechanisms in `TwoSidedMultiR1Splice.lean` discharged `g2_three_degenerate` and `pair_saturation_q4` with zero `sorry`.
6. Phase 6 — Post-completion cleanup and decoupling (8 Dec 2026, `10af83f`–`f0c93f5`): Deleted superseded `TwoSidedPair11.lean`, pruned 386 unused declarations across pair modules (shrinking `TwoSidedMultiR1.lean` from 16,430 to 6,374 lines and total Lean code from 80,850 to 68,947 lines), trimmed `Regimes.lean` to standalone `pair_saturation_unbordered`, moved `xy_zero_eq_false` into `Defs.lean` to decouple `MinDist.lean`, and updated all stale file headers and docstrings.

### 5.2 SAT-Oracle Diagnostic Loop

```mermaid
flowchart LR
  C["Candidate Lemma or Subcase in Lean"] --> SAT["PySAT / CaDiCaL Bounded Check (m <= 16..34; tuples to m_Y <= 250)"]
  SAT -->|"Model found"| CE["Counterexample reveals missing hypothesis"]
  CE -->|"Refine invariant"| C
  SAT -->|"Zero models"| PROOF["Extract UNSAT mechanism and prove in Lean 4"]
```

No SAT solver output or certificate enters the Lean 4 proof kernel: once SAT falsification caught missing hypotheses (such as shell reachability, self-period bounds, or cross-block alternatives), every argument was formalized purely inside Lean 4 core.
