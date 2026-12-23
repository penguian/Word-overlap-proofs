# Lean 4 Codebase Walkthrough and Development Provenance

## 1. Overview and Reading Map

This guide documents the Lean 4 codebase, visual architecture, verification audit, and development provenance for `Word-overlap-proofs`. For the unified vocabulary mapping literature terms to Lean 4 identifiers, see [TERMINOLOGY.md](./TERMINOLOGY.md). For formal mathematical definitions, Theorem 1.1, the five-step proof sketch, Phase 1–2 SAT/C tables, landmark SAT-proof comparison, proof complexity assessment, dated Left to Solve benchmark status (8 December 2026), glossary, symbol table, and verified bibliography, see [word_overlap_pair_saturation.tex](../paper/word_overlap_pair_saturation.tex) alongside [references.bib](../paper/references.bib) and [citation_evidence.md](../paper/citation_evidence.md). For build and quick-check commands, see [README.md](../README.md). For a complete index of the 28 Python scripts and 3 C11 probes that complement the Lean 4 library, see [scripts/README.md](../scripts/README.md). For the full pre-simplification narrative in original terminology through `main` (`ac335e9`), see [PROOF_DEVELOPMENT_HISTORY.md](./PROOF_DEVELOPMENT_HISTORY.md).

---

## 2. Visual Proof Architecture

Four dependency views show how realizable correlation matrices map through equality components, masked-word boundary shells, and arbitrary-length contractions to `Hypergraph.lean`.

### 2.1 Correlation Matrix to Mismatch Constraint System

```mermaid
flowchart LR
  XY["Word pair (X, Y) over Fin q"] -->|"1-bits fuse equal positions"| COMP["Equality components C_1, ..., C_k"]
  XY -->|"0-bits forbid collapsed shifts"| ZERO["0-shift clauses (E, s)"]
  COMP --> H["Mismatch constraint system H(M)"]
  ZERO -->|"Disjunctive pair-clauses"| H
  H -->|"Singleton clauses |D(E, s)| = 1"| G2["Forced conflict graph G_2(M)"]
  COMP -->|"Min boundary distance of positions"| MD["minDist(C) (minDistLeComp)"]
```

### 2.2 Masked-Word Boundary-Shell Game

```mermaid
flowchart LR
  S["Target locus S (.target): target component C"] ---|"Smallest boundary distance dstar"| SH["Boundary shell B(d*): positions at distance <= dstar"]
  S ---|"Self/cross overlaps (TargetConn)"| S
  COL["Blocked colours c_0..c_3 (.col c)"] ---|"Blocking shifts (Blocks)"| S
  COL ---|"Walkable to boundary shell B(d*) (ShellReach2)"| SH
```

### 2.3 Five Two-Sided Multi-Target Contraction Triggers

```mermaid
flowchart LR
  P["Two-sided multi-target pair (|S| >= 3)"] -->|"Self-period in X (SelfPeriodPrefixTrigger)"| R1["Prefix contraction via universal_blocks_transfer"]
  P -->|"Embedded cross shifts (EmbeddedCrossTrigger)"| R2["Factor excision in X (FactorExcision)"]
  P -->|"Straddling cross shifts (StraddlingCrossTrigger)"| R5["Factor excision in X (FactorExcision)"]
  P -->|"Overhanging double shifts (DoubleShiftTrigger)"| R3["MultiTargetDoubleShift (case 1 or swapped prefix)"]
  P -->|"Simultaneous period (SimultaneousPeriodTrigger)"| R4["Shrink X and Y together (MultiTarget)"]
```

### 2.4 Top-Level Five-Step Reduction Pipeline

```mermaid
flowchart TD
  H["Realizable correlation matrix M over Fin q"] -->|"Equality components and H(M) (HypergraphDefs)"| SB["Boundary-distance ordering (ShellBridge)"]
  SB -->|"Failed greedy extension (pair_saturation_q4_of_bound)"| EB["Equal-length blocked-colour bound (EqLenBlockedBoundAt)"]
  EB -->|"Boundary cases dstar = 0 or m <= 2*dstar + 2"| Easy["Direct shell closure (ShellClosure, ShellBridge)"]
  EB -->|"Wide cross-overlap test (NoWideCross)"| CrossSplit{"Wide cross-overlap exists?"}
  CrossSplit -->|"None exists (exists_wide_cross_of_bound)"| NoCF["At most 3 blocked colours"]
  CrossSplit -->|"All targets in one word (one_sided_at_most_three)"| OS["One-sided closure (OneSidedMain)"]
  CrossSplit -->|"Targets in both X and Y"| TS{"Multi-target or 1+1?"}
  TS -->|"Multi-target: five-way trigger (multi_target_trigger)"| R15["Arbitrary-length contractions (TwoSidedInv)"]
  R15 -->|"Strong induction on mX + mY"| P11["Arbitrary-length 1+1 impossibility (TwoSidedPair11)"]
  P11 -->|"Combined contradiction (TwoSidedMain)"| Final["Unconditional main theorems (Hypergraph)"]
```

---

## 3. Lean 4 Codebase Walkthrough (31 Files, 21,453 Lines)

Every module below compiles cleanly in Lean 4.36.0 core with zero external dependencies, zero `sorry`, zero custom `axiom`, zero `maxHeartbeats` overrides, zero compiler warnings, standardized Purpose / Main exports / Key idea headers, 100% public docstring coverage (317/317), and zero theorems of 120 or more lines.

- [WordOverlapProofs.lean](../WordOverlapProofs.lean) (30 lines): root umbrella module re-exporting every layer of the library.

### 3.1 Layer 1: Core Word Primitives and Single-Word Theory (1,728 lines)

- [Basic.lean](../WordOverlapProofs/Basic.lean) (175 lines): defines `Word`, `BoolVec`, `instDecidableEqBoolVec`, `overlapMatch` (with equivalence characterizations), `Word.castLE`, and `Word.reverse` with `overlapMatch_reverse`.
- [FineWilf.lean](../WordOverlapProofs/FineWilf.lean) (184 lines): defines `HasPeriod` and proves Fine and Wilf's periodicity lemma (`fine_wilf`) from scratch in Lean core.
- [SingleWord.lean](../WordOverlapProofs/SingleWord.lean) (547 lines): formalizes single-word autocorrelations (`autocorrOf`, `RealizableAC`), equivalence closure (`ACShiftStep`, `ACEquiv`, `eq_of_acEquiv`), mismatch extraction (`exists_mismatch_of_false_bit`), and proves `autocorr_q2_saturation` and `realizableAC_iff_binary`.
- [SingleWordG2.lean](../WordOverlapProofs/SingleWordG2.lean) (822 lines): defines `acSetoid`, `Comp1`, `compOf1`, `posDist`, `minDistLeComp1`, and `G2Edge1`, proving `single_word_g2_m2_strong` and its $1$-degeneracy corollary `single_word_g2_one_degenerate`.

### 3.2 Layer 2: Pair Matrices, Mismatch Constraint System, Sub-Regimes, and Witnesses (696 lines)

- [Defs.lean](../WordOverlapProofs/Pair/Defs.lean) (144 lines): defines `Entry`, `CorrMatrix`, `corrMatrixOf`, `Realizable`, `realizable_mono`, the Klein four-group symmetries (`CorrMatrix.transpose`, `CorrMatrix.swapWords`, `CorrMatrix.transposeSwap`, `realizable_of_sameCorrClass`), and `xy_zero_eq_false`.
- [HypergraphDefs.lean](../WordOverlapProofs/Pair/HypergraphDefs.lean) (189 lines): defines `Pos`, `alignedPos`, `OneBitStep`, `SameComp`, `compSetoid`, `Component`, `compOf`, `evalPos`, `ValidHypergraphColoring`, `realizable_iff_validColoring`, and `G2Edge`.
- [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean) (86 lines): defines `posDist2` and `minDistLeComp`, and proves `g2_three_degenerate_of_m2_strong`.
- [Regimes.lean](../WordOverlapProofs/Pair/Regimes.lean) (100 lines): standalone direct proof of the unbordered regime `pair_saturation_unbordered` (`XY = YX = 0^m`), kept outside the main proof chain.
- [Witnesses.lean](../WordOverlapProofs/Pair/Witnesses.lean) (144 lines): kernel-checked (`by decide`) extremal $q = 4$ forcing witnesses for $m = 4, 6, 7$, plus `mergeSymbols`, `check_m9_k5_blocks_all_merges`, and `check_m9_k5_realizable_q2`.
- [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean) (33 lines): states and unconditionally proves both top-level theorems `g2_three_degenerate` and `pair_saturation_q4` via `TwoSidedMain`.

### 3.3 Layer 3: Masked Words, Boundary Shells, Blocking Transfer, and Bridge (5,184 lines)

- [MaskedWordDefs.lean](../WordOverlapProofs/Pair/MaskedWordDefs.lean) (591 lines): defines `MaskedSym` (`.target`, `.hole`, `.col`), `MaskedWord` (with `takePrefix`, `dropPrefix`, `eq_of_val_eq`), `Distinct4`, `Blocked4`, `SelfOverlap`, `CrossOverlap`, `SelfBlocks`, `CrossBlocks`, `Blocks`, `PairPos`, `pairPosDist`, `HasMinTargetDist`, `OverlapEdge`, `ShellReach1`, `ShellReach2`, and `TargetConn`.
- [SelfPush.lean](../WordOverlapProofs/Pair/SelfPush.lean) (117 lines): proves the same-word `XX`-push lemmas (`selfBlocks_le_sub_dstar`, `xx_push_lemma`, `selfBlocks_same_shift_eq_col`).
- [ShellClosure.lean](../WordOverlapProofs/Pair/ShellClosure.lean) (1,286 lines): proves overlap-edge equalities, swap/reverse symmetries, `two_word_dstar_zero_of_blk_reach`, `two_word_singleTarget_at_most_three`, and `two_word_shortShell_at_most_three`.
- [BorderProj.lean](../WordOverlapProofs/Pair/BorderProj.lean) (454 lines): defines `SameSymPath`, `TargetConn1`, and `ColorConn1`, proving prefix border-projection transfers for `SameSymPath` and `ShellReach1`.
- [BlocksTransfer.lean](../WordOverlapProofs/Pair/BlocksTransfer.lean) (660 lines): defines `leftSpan` and `rightSpan`, proving `blocks_diag_to_selfBlocks`, `selfBlocks_prefix_transfer`, and the universal 1-colour blocking transfer theorem `universal_blocks_transfer`.
- [UniversalPush.lean](../WordOverlapProofs/Pair/UniversalPush.lean) (250 lines): defines `overlapWidth` and proves `selfBlocks_exists_star` and `three_cross_push_staggered`.
- [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean) (1,017 lines): defines `ColorConn`, `EqLenBlockedBoundAt`, and `EqLenBlockedBound`, exporting `pair_g2_three_degenerate_of_bound` and `pair_saturation_q4_of_bound` (backed by `private` helpers `compMinDist`, `ValidPartialColoring`, `pair_minDist_deg_le_three_of_bound`, and `extend_validPartialColoring_of_bound`).
- [NoWideCross.lean](../WordOverlapProofs/Pair/NoWideCross.lean) (718 lines): proves the absence of four blocked colours without a wide cross-overlap, exporting `exists_wide_cross_of_bound`.
- [OverlapBounds.lean](../WordOverlapProofs/Pair/OverlapBounds.lean) (91 lines): proves `selfBlocks_ge_dstar_add_one_of_two`, `targetConn_exists_star_cross`, and `selfOverlap_no_short_period_of_star`.

### 3.4 Layer 4: Modular Cycle Helpers and One-Sided Closure (6,855 lines)

- [ModularCycle.lean](../WordOverlapProofs/Pair/ModularCycle.lean) (940 lines): provides four-colour pigeonhole lemmas, `pure_rotation_hits_break`, `period_on_fin_eq_mod`, `cycle_eq_three_colors`, `contractX_ss`, and `cross_neg_window_at_most_two`.
- [OneSidedReduce.lean](../WordOverlapProofs/Pair/OneSidedReduce.lean) (1,674 lines): defines `OneSidedInv` and contracts one-sided multi-target configurations via `one_sided_X_contract_to_single_star`, `Y_contract_to_min`, and `longY_noShortPeriod_reduce_to_eqLen`.
- [OneSidedClose.lean](../WordOverlapProofs/Pair/OneSidedClose.lean) (2,536 lines): defines `CloseXPair` and `PseudoXYPos`, subsuming the former `SingleStar.lean` normalization inside the short-$Y$ closure `shortY_at_most_three`.
- [OneSidedMain.lean](../WordOverlapProofs/Pair/OneSidedMain.lean) (1,705 lines): closes the remaining long-$Y$ cases and exports `one_sided_at_most_three`.

### 3.5 Layer 5: Arbitrary-Length Two-Sided Multi-Target Reduction and Main Assembly (4,271 lines)

- [MultiTargetDefs.lean](../WordOverlapProofs/Pair/MultiTargetDefs.lean) (1,083 lines): defines `TwoSidedInv` (with swap/reverse symmetries), `MultiTarget`, `TwoSided11Pair`, the five trigger predicates (`SelfPeriodPrefixTrigger`, `EmbeddedCrossTrigger`, `StraddlingCrossTrigger`, `DoubleShiftTrigger`, `SimultaneousPeriodTrigger`), `one_word_four_blocks_false`, and the five-way disjunction `multi_target_trigger`.
- [MultiTarget.lean](../WordOverlapProofs/Pair/MultiTarget.lean) (1,253 lines): defines `SoftCrossOverlap`, `SoftOverlapEdge`, `SoftShellReach2`, `SoftTargetConn`, `SoftOverlapPath`, and `SoftTwoSidedInv`, proving `eq_words_false`, `softTwoSidedInv_to_inv_or_false`, and `simultaneous_period_contract`.
- [FactorExcision.lean](../WordOverlapProofs/Pair/FactorExcision.lean) (641 lines): consolidates the former `SegmentTransfer`, `TwoSidedMultiR2`, and `TwoSidedMultiR5` modules, exporting `cross_right_rem_ge`, `no_cross_between_of_no_targetCross`, `embedded_cross_contract`, and `straddling_cross_contract`.
- [MultiTargetDoubleShift.lean](../WordOverlapProofs/Pair/MultiTargetDoubleShift.lean) (784 lines): defines `DoubleShiftCase1`, proves `double_shift_case_split` (routing case 2 to a swapped `SelfPeriodPrefixTrigger`), and exports `double_shift_case1_contract`.
- [MultiTargetSelfPeriod.lean](../WordOverlapProofs/Pair/MultiTargetSelfPeriod.lean) (361 lines): closes `SelfPeriodPrefixTrigger` directly via `universal_blocks_transfer`, exporting `self_period_prefix_contract`.
- [TwoSidedMain.lean](../WordOverlapProofs/Pair/TwoSidedMain.lean) (149 lines): runs strong induction on `mX + mY` to export `two_sided_false`, `eq_len_blocked_bound`, `g2_three_degenerate_proved`, and `pair_saturation_q4_proved`.

### 3.6 Layer 6: Arbitrary-Length Two-Sided `1+1` Base Case (2,689 lines)

- [TwoSidedPair11.lean](../WordOverlapProofs/Pair/TwoSidedPair11.lean) (2,689 lines): formalizes arbitrary-length `1+1` normalization and displacement blocking (via private helpers `Pair11Norm`, `BlocksDisp11`, `CoreWindow`, and `ThreePosDisp`) and exports `two_sided_11_false`.

---

## 4. Verification and Axiom Audit

The repository passes the following verification checks from the repository root:

- Clean full build: `lake build` compiles all 64 jobs with exit code 0 and zero compiler warnings on Lean 4.36.0 core with zero Mathlib or external dependencies.
- Completeness and purity: comment-stripped auditing across all 31 `.lean` files confirms zero occurrences of `sorry`, `admit`, custom `axiom`, `maxHeartbeats`, `native_decide`, or `unsafe`.
- Kernel axiom audit: evaluating `#print axioms` on `g2_three_degenerate`, `pair_saturation_q4`, `two_sided_false`, `eq_len_blocked_bound`, `SingleWord.autocorr_q2_saturation`, and `SingleWord.single_word_g2_one_degenerate` reports only `[propext, Classical.choice, Quot.sound]`.
- Small specification base: an independent referee needs to inspect only the problem definitions and top-level theorem statements in [Basic.lean](../WordOverlapProofs/Basic.lean) (175 lines), [Defs.lean](../WordOverlapProofs/Pair/Defs.lean) (144 lines), [HypergraphDefs.lean](../WordOverlapProofs/Pair/HypergraphDefs.lean) (189 lines), and [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean) (33 lines) — 541 lines in total.
- Readability checks: 317/317 public declarations carry docstrings, 542 internal helpers are `private`, and 0 theorems reach 120 lines (maximum 117 lines).

---

## 5. Development History and SAT Diagnostic Workflow

### 5.1 Development History

For the full chronological narrative from initial salvage through `main` (`ac335e9`) in the original development terminology, see [PROOF_DEVELOPMENT_HISTORY.md](./PROOF_DEVELOPMENT_HISTORY.md).

1. Phase 1 — Foundations and early obstructions (26 Nov 2026, `181a3b3`–`672eaf9`): Set up Lean 4 core primitives, proved Fine–Wilf (`FineWilf.lean`) and single-word binary saturation (`SingleWord.lean`), formalized the mismatch constraint system bridge, verified the $m = 4, 6, 7$ forcing witnesses and $m = 9$ $K_5$ global-merge refutation, and proved early unbordered regimes (`Regimes.lean`).
2. Phase 2 — SAT-guided peeling and the boundary-distance invariant (27 Nov 2026, `afd7ad7`–`6c82db3`): Bounded SAT and C searches ($m = 14\text{–}24$ greedy colouring and $m = 15\text{–}16$ cube-and-conquer $4$-core elimination) singled out component boundary distance, culminating in the single-word $1$-degeneracy theorem (`SingleWordG2.lean`).
3. Phase 3 — Early visibility model and one-sided closure (28–29 Nov 2026, `db90191`–`b8e5f56`): Translated greedy $4$-colouring across all clause sizes into the equal-length blocked-colour bound (`VisibilityDefs.lean`, `VisibilityBridge.lean`), closed the no-wide-cross (`NoCrossF.lean`), single-target (`SingleStar.lean`, `SingleStarClose.lean`), and one-sided multi-target (`OneSidedMain.lean`) branches, and laid down the equal-length `1+1` base case and six-trigger multi-target decomposition.
4. Phase 4 — Arbitrary-length lifting of multi-target contractions (3–7 Dec 2026, `ce82bc3`–`460bcfa`): Generalized equal-length pairs to arbitrary-length pairs (`TwoSidedMultiDefs.lean`) and arbitrary-length `1+1` (`TwoSidedPair11Rect.lean`), completing five of six contractions plus the master strong-induction assembly (`TwoSidedMain.lean`).
5. Phase 5 — Resolving `R1_CX` and closing the main theorems (7–8 Dec 2026, `582a535`–`5fb9cb8`): PySAT checks on period tuples up to $m_Y \le 250$ ruled out fixed period tables ($m_Y = 111$), Critical Factorization ($m_Y = 120$), and single-word $Y$-contraction under a middle cross-overlap, leading to the simultaneous splice in `TwoSidedMultiR1Splice.lean` that first discharged `g2_three_degenerate` and `pair_saturation_q4` with zero `sorry`.
6. Phase 6 — Post-completion cleanup and decoupling (8 Dec 2026, `10af83f`–`f0c93f5`): Deleted superseded equal-length `TwoSidedPair11.lean`, pruned 386 unused declarations (shrinking total Lean code from 80,850 to 68,947 lines), trimmed `Regimes.lean` to standalone `pair_saturation_unbordered`, and decoupled `MinDist.lean`.
7. Phase 7 — Proof simplification and universal blocking transfer (22–23 Dec 2026, `3d7e82d`–`9256096`): PySAT feasibility and ablation probes (`scripts/stage11_*.py`) guided extraction of `BorderProj.lean`, `BlocksTransfer.lean` (`universal_blocks_transfer`), and `FactorExcision.lean`. That eliminated `TwoSidedMultiR1Splice.lean` (collapsing 9,714 lines to 361 lines in `MultiTargetSelfPeriod.lean`), subsumed `SingleStar.lean` into `ShortYInv`, retired `TriggerR4_CY_Ov` and `SemanticSingleWordG2.lean`, and compressed the `1+1` base case from 17,057 to 2,689 lines (cutting total Lean code by 68.9% from 68,947 to 21,453 lines).
8. Phase 8 — Unified terminology standard and Lean readability refactor (23 Dec 2026, `9797014`–`e2cc7a5`): Created [TERMINOLOGY.md](./TERMINOLOGY.md), renamed 13 modules and all identifiers (including `Slot`→`Pos`, `alignedSlots`→`alignedPos`, `evalSlot`→`evalPos`, `slotPosDist`→`posDist2`), introduced `Distinct4`/`Blocked4` and `section`/`variable` blocks, split all 28 theorems of 120 or more lines into named `private theorem` helpers, and documented 317/317 public declarations.
9. Phase 9 — Paper polish, red-team audit, Python standardization, and historical consolidation (23 Dec 2026, `9ac6c13`–`adde5b2`): Overhauled draft paper readability (15 pages, 47 verified citations), closed red-team and PR #2 findings, added cancellable CaDiCaL timeouts (`scripts/sat_timeout.py`), standardized all 28 Python scripts (0 `ruff` warnings), added [scripts/README.md](../scripts/README.md), and consolidated the six Phase 1–3 research notes into [PROOF_DEVELOPMENT_HISTORY.md](./PROOF_DEVELOPMENT_HISTORY.md).

### 5.2 SAT-Oracle Diagnostic Loop

```mermaid
flowchart LR
  C["Candidate Lemma or Subcase in Lean"] --> SAT["PySAT / CaDiCaL Bounded Check (m <= 16..34; tuples to m_Y <= 250)"]
  SAT -->|"Model found"| CE["Counterexample reveals missing hypothesis"]
  CE -->|"Refine invariant"| C
  SAT -->|"Zero models"| PROOF["Extract UNSAT mechanism and prove in Lean 4"]
```

No SAT solver output or certificate enters the Lean 4 proof kernel: once SAT falsification caught missing hypotheses (such as shell reachability, self-period bounds, or cross-blocking alternatives), every argument was formalized purely inside Lean 4 core. See [scripts/README.md](../scripts/README.md) for the per-script index mapping each Python/C oracle to the Lean 4 modules it informed.
