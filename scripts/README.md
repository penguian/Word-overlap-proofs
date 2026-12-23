# Exploratory Python and C Scripts

This directory contains 28 Python scripts and 3 C11 programs used during discovery, hypothesis testing, and proof simplification for `Word-overlap-proofs`. None of these files are invoked by `lake build`, and no SAT solver output or script certificate enters the Lean 4 proof kernel.

## How These Scripts Complement the Lean 4 Proof

The scripts act strictly as bounded discovery and falsification oracles alongside the formal library under `WordOverlapProofs/`. They serve four roles:

1. Independent enumeration and witness checks: generate canonical Restricted Growth Strings (RGS) to verify OEIS A152139 / A152959 counts, confirm $q = 4$ forcing witnesses, and check the $m = 9$ $K_5$ global-merge refutation.
2. Exact SAT screening of peeling orders: encode $G_2(M)$ and equality components in CNF to test candidate degeneracy bounds, diamond-lock obstructions, and per-entry degree laws before formalization.
3. Masked-word boundary-shell falsification: test candidate invariants on equal-length and arbitrary-length masked-word pairs, surfacing counterexamples that reveal missing hypotheses such as shell reachability or target connectivity.
4. Proof-simplification ablation probes: test which hypotheses and contraction triggers are genuinely necessary (`stage11_*.py`), guiding the Phase 7 refactor that cut the Lean 4 library by 68.9%.

All 28 Python modules follow [TERMINOLOGY.md](../docs/TERMINOLOGY.md), using Python `snake_case` equivalents such as `aligned_pos`, `pos_dist`, `self_overlap`, `cross_overlap`, and `delete_factor`. For the diagnostic loop diagram and eight-phase history, see [CODEBASE_WALKTHROUGH.md](../docs/CODEBASE_WALKTHROUGH.md). For full empirical tables and methodological comparison, see Section 5 of [word_overlap_pair_saturation.tex](../paper/word_overlap_pair_saturation.tex).

## Environment and Timeout Helper

- Python environment: Python 3.10+ with `pip install -r scripts/requirements.txt` (`python-sat>=1.8`).
- C environment: a C11 compiler (such as `gcc`) with POSIX `pthreads` support.
- CaDiCaL timeout helper: in `python-sat` 1.9.dev25, `Cadical195.interrupt()` raises `NotImplementedError`. The shared module [sat_timeout.py](./sat_timeout.py) runs CaDiCaL inside cancellable child processes so wall-clock limits terminate stalled `solve()` calls cleanly.

`sat_timeout.py` exports two helpers used across the SAT probes: `solve_cadical_with_timeout` for one-shot solves and `CancellableCegarWorker` for reusable CEGAR worker loops under hard deadlines.

## Complete Script Index

### Shared Infrastructure and Enumeration (3 Python files)

| Script | Role | Lean 4 modules complemented |
|---|---|---|
| [sat_timeout.py](./sat_timeout.py) | Cancellable `Cadical195` timeout and CEGAR worker helpers | Infrastructure for the SAT probes below |
| [verify_oeis.py](./verify_oeis.py) | Cross-checks OEIS A152139 / A152959 counts, $q = 4$ forcing witnesses, and $m = 9$ $K_5$ merge refutation | [Defs.lean](../WordOverlapProofs/Pair/Defs.lean), [HypergraphDefs.lean](../WordOverlapProofs/Pair/HypergraphDefs.lean), [Witnesses.lean](../WordOverlapProofs/Pair/Witnesses.lean) |
| [parallel_corr_search.py](./parallel_corr_search.py) | Parallel RGS correlation-class search checking OEIS counts and $G_2(M)$ degeneracy | [Defs.lean](../WordOverlapProofs/Pair/Defs.lean), [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean), [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean) |

### Phase 1–2 $G_2(M)$ and Boundary-Distance SAT Probes (9 Python files)

| Script | Role | Lean 4 modules complemented |
|---|---|---|
| [stage0a_g2_sat.py](./stage0a_g2_sat.py) | Shared base CNF encoder (`aligned_pos`) and exact SAT / cube-and-conquer search for $k$-cores in $G_2(M)$ | [HypergraphDefs.lean](../WordOverlapProofs/Pair/HypergraphDefs.lean), [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean) |
| [stage0_diamond_sat.py](./stage0_diamond_sat.py) | Exact SAT check for `D4_lock` obstructions ($K_4 - e$ for $q = 3$, $K_5 - e$ for $q = 4$) | [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean), [Witnesses.lean](../WordOverlapProofs/Pair/Witnesses.lean) |
| [stage0_peeling_sat.py](./stage0_peeling_sat.py) | Screens candidate peeling orders (`M1`, `M2`, `M2_strong`, `M3`) and structural bounds | [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean), [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean) |
| [stage0_tight_peel_analysis.py](./stage0_tight_peel_analysis.py) | Enumerates tight degree-3 extremal witnesses inside $3$-cores of $G_2(M)$ | [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean), [Witnesses.lean](../WordOverlapProofs/Pair/Witnesses.lean) |
| [stage1_single_word_g2.py](./stage1_single_word_g2.py) | Exhaustive single-word $G_2(v)$ and $\mathcal{H}(v)$ check for $m = 2 \dots 16$ | [SingleWord.lean](../WordOverlapProofs/SingleWord.lean), [SingleWordG2.lean](../WordOverlapProofs/SingleWordG2.lean) |
| [stage1_sat_m2_checks.py](./stage1_sat_m2_checks.py) | Exact SAT checks for `M2_simplicial`, `M2_strong`, and subset-free local equivalence | [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean), [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean) |
| [stage2_unsat_cores.py](./stage2_unsat_cores.py) | Per-entry degree-bound sweep and minimal UNSAT-core analysis with `Glucose42` | [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean), [SelfPush.lean](../WordOverlapProofs/Pair/SelfPush.lean) |
| [stage3_closure_probes.py](./stage3_closure_probes.py) | Decisive SAT probes testing two-word conservation laws before formalizing `g2_three_degenerate` | [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean), [ShellClosure.lean](../WordOverlapProofs/Pair/ShellClosure.lean) |
| [stage4_unified_uany_conservation.py](./stage4_unified_uany_conservation.py) | Unified `U_any` and `M2_strong` conservation probes across $0$-shift disjunctive pair-clauses | [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean), [UniversalPush.lean](../WordOverlapProofs/Pair/UniversalPush.lean) |

### Phase 3–6 Masked-Word and Arbitrary-Length Probes (11 Python files)

| Script | Role | Lean 4 modules complemented |
|---|---|---|
| [stage4_unequal_len_sat_probes.py](./stage4_unequal_len_sat_probes.py) | Base encoder and SAT probes for unequal-length word pairs ($m_X > m_Y \ge 1$) | [MaskedWordDefs.lean](../WordOverlapProofs/Pair/MaskedWordDefs.lean), [MultiTargetDefs.lean](../WordOverlapProofs/Pair/MultiTargetDefs.lean) |
| [stage5_peeling_analysis.py](./stage5_peeling_analysis.py) | Minimum-period peeling and single-letter truncation checks on unbordered diagonals | [Regimes.lean](../WordOverlapProofs/Pair/Regimes.lean), [OneSidedReduce.lean](../WordOverlapProofs/Pair/OneSidedReduce.lean) |
| [stage5_unequal_len_deep_probes.py](./stage5_unequal_len_deep_probes.py) | Deep unequal-length probes for $K_{3,3}$-like patterns and `U_any` conservation | [MultiTargetDefs.lean](../WordOverlapProofs/Pair/MultiTargetDefs.lean), [TwoSidedPair11.lean](../WordOverlapProofs/Pair/TwoSidedPair11.lean) |
| [stage6_boundary_shell_horizon.py](./stage6_boundary_shell_horizon.py) | Tests wildcard-completion horizon bounds over masked words with holes `?` | [MaskedWordDefs.lean](../WordOverlapProofs/Pair/MaskedWordDefs.lean), [ShellClosure.lean](../WordOverlapProofs/Pair/ShellClosure.lean) |
| [stage6_one_word_2hmin.py](./stage6_one_word_2hmin.py) | Verification suite for one-word boundary-shell bounds without target connectivity | [NoWideCross.lean](../WordOverlapProofs/Pair/NoWideCross.lean), [OneSidedMain.lean](../WordOverlapProofs/Pair/OneSidedMain.lean) |
| [stage6_two_word_regime2.py](./stage6_two_word_regime2.py) | Two-word probes for $\max(m_X, m_Y) > 2d^* + 2$, testing universal push lemmas and counterexamples | [SelfPush.lean](../WordOverlapProofs/Pair/SelfPush.lean), [UniversalPush.lean](../WordOverlapProofs/Pair/UniversalPush.lean) |
| [stage6_uany_microscope.py](./stage6_uany_microscope.py) | Diagnostic microscope examining why unified blocked-colour bounds stay UNSAT | [ShellClosure.lean](../WordOverlapProofs/Pair/ShellClosure.lean), [UniversalPush.lean](../WordOverlapProofs/Pair/UniversalPush.lean) |
| [stage7_eq_len_regime2.py](./stage7_eq_len_regime2.py) | Equal-length masked-word probes for $m \ge 2d^* + 3$, $d^* \ge 1$ | [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean), [NoWideCross.lean](../WordOverlapProofs/Pair/NoWideCross.lean) |
| [stage8_eq_len_quadrants.py](./stage8_eq_len_quadrants.py) | Tests equal-length per-entry ceiling hypotheses across quadrants | [ShellClosure.lean](../WordOverlapProofs/Pair/ShellClosure.lean), [OneSidedClose.lean](../WordOverlapProofs/Pair/OneSidedClose.lean) |
| [stage9_contraction_probes.py](./stage9_contraction_probes.py) | Probes contraction triggers, trichotomy splits, and multi-period anatomy | [MultiTargetDefs.lean](../WordOverlapProofs/Pair/MultiTargetDefs.lean), [MultiTarget.lean](../WordOverlapProofs/Pair/MultiTarget.lean) |
| [stage10_deep_analysis.py](./stage10_deep_analysis.py) | Deep SAT analysis of residual equal-length cases before full closure | [OneSidedMain.lean](../WordOverlapProofs/Pair/OneSidedMain.lean), [TwoSidedMain.lean](../WordOverlapProofs/Pair/TwoSidedMain.lean) |

### Phase 7 Proof-Simplification and Ablation Probes (5 Python files)

| Script | Role | Lean 4 modules complemented |
|---|---|---|
| [stage11_multi_target_triggers.py](./stage11_multi_target_triggers.py) | Feasibility probe for consolidating the five multi-target contraction triggers | [MultiTargetDefs.lean](../WordOverlapProofs/Pair/MultiTargetDefs.lean), [FactorExcision.lean](../WordOverlapProofs/Pair/FactorExcision.lean) |
| [stage11_multi_target_adv.py](./stage11_multi_target_adv.py) | Adversarial checks on double-shift and gap-uniqueness guards | [MultiTargetDoubleShift.lean](../WordOverlapProofs/Pair/MultiTargetDoubleShift.lean), [MultiTargetSelfPeriod.lean](../WordOverlapProofs/Pair/MultiTargetSelfPeriod.lean) |
| [stage11_self_period_ablation.py](./stage11_self_period_ablation.py) | Exact CEGAR ablation probe for self-period prefix blocking transfer under hard deadlines | [BorderProj.lean](../WordOverlapProofs/Pair/BorderProj.lean), [BlocksTransfer.lean](../WordOverlapProofs/Pair/BlocksTransfer.lean), [MultiTargetSelfPeriod.lean](../WordOverlapProofs/Pair/MultiTargetSelfPeriod.lean) |
| [stage11_pair11_probe.py](./stage11_pair11_probe.py) | Hypothesis-slack audit and tail-contraction probe for the $1{+}1$ base case | [TwoSidedPair11.lean](../WordOverlapProofs/Pair/TwoSidedPair11.lean) |
| [stage11_pair11_simul_excision.py](./stage11_pair11_simul_excision.py) | Tests simultaneous target-free factor deletions on `Pair11Norm3` pairs | [TwoSidedPair11.lean](../WordOverlapProofs/Pair/TwoSidedPair11.lean), [FactorExcision.lean](../WordOverlapProofs/Pair/FactorExcision.lean) |

### High-Throughput C11 Probes (3 C files)

| Program | Role | Lean 4 modules complemented |
|---|---|---|
| [stage0_gap_search.c](./stage0_gap_search.c) | Exhaustive all-$q$ RGS check ($m \le 6$) and heuristic hunt ($m = 7 \dots 18$) for $\chi(G_2(M)) < \chi(\mathcal{H}(M))$ | [HypergraphDefs.lean](../WordOverlapProofs/Pair/HypergraphDefs.lean), [Hypergraph.lean](../WordOverlapProofs/Pair/Hypergraph.lean) |
| [stage0c_search.c](./stage0c_search.c) | 16-thread search for counterexamples and dense $3$-cores ($m = 11 \dots 20$) | [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean), [Witnesses.lean](../WordOverlapProofs/Pair/Witnesses.lean) |
| [stage1_m2_greedy_probe.c](./stage1_m2_greedy_probe.c) | High-throughput test of `M2_strong`, `M2_simplicial`, and greedy $4$-colouring ($m = 2 \dots 6$, $14 \dots 24$) | [MinDist.lean](../WordOverlapProofs/Pair/MinDist.lean), [ShellBridge.lean](../WordOverlapProofs/Pair/ShellBridge.lean) |

## Quick Verification Commands

Run representative checks from the repository root:

```bash
.venv/bin/python3 scripts/verify_oeis.py
.venv/bin/python3 scripts/parallel_corr_search.py --check-oeis
.venv/bin/python3 scripts/stage0a_g2_sat.py --self-test
.venv/bin/python3 scripts/stage1_single_word_g2.py
.venv/bin/python3 scripts/stage11_self_period_ablation.py --scenarios A --levels 0 --mX-max 9 --budget 2.0
gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage0c_search.c -o scripts/stage0c_search.out && ./scripts/stage0c_search.out --self-test
```

For syntax and lint checks across all Python files:

```bash
.venv/bin/python3 -m py_compile scripts/*.py
ruff check scripts/*.py
```
