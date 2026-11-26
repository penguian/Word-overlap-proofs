# Word-overlap-proofs

Lean 4 formalizations and computational cross-checks for word-overlap correlation classes, targeting:

* Single-word autocorrelations (Guibas and Odlyzko 1981; OEIS A005434), where alphabet saturation occurs at $q = 2$.
* Two-word $2 \times 2$ correlation matrix classes (Rahmann and Rivals 2003; OEIS A152139 and A152959), where Paul Leopardi conjectured alphabet saturation at $q = 4$: $b(m, q) = b(m, 4)$ for all $q > 4$ and all $m \ge 1$.

## Layout

* `WordOverlapProofs/Basic.lean`: Shared `Word`, `BoolVec`, `DecidableEq` instances, `overlapMatch` with `iff` characterizations, `Word.castLE`, and `Word.reverse` with `overlapMatch_reverse` (zero `sorry`).
* `WordOverlapProofs/FineWilf.lean`: Pure Lean 4 core proof of Fine and Wilf's Periodicity Theorem (`fine_wilf`) and modular period helpers (zero `sorry`).
* `WordOverlapProofs/SingleWord.lean`: Complete proof of single-word binary saturation (`autocorr_q2_saturation` and `realizableAC_iff_binary`), equivalence-relation soundness (`eq_of_acEquiv`), mismatch extraction (`exists_mismatch_of_false_bit`), and a decidable `"abracadabra"` check over `Fin 5` (zero `sorry`).
* `WordOverlapProofs/SingleWordG2.lean`: Pure Lean 4 proof of the single-word $G_2(v)$ Rosetta Stone (`single_word_g2_m2_strong`, at most one `minDist`-non-increasing neighbour per component) and its $1$-degeneracy corollary (`single_word_g2_one_degenerate`) (zero `sorry`).
* `WordOverlapProofs/SemanticSingleWordG2.lean`: Pure Lean 4 formalization of letter-level `SemG2Edge`, `mergeLetter` periodicity (`hasPeriod_mergeLetter_of_semG2Edge`), zero-distance uniqueness (`sem_g2_m2_strong_zero_dist`), and interior shell preservation (`semG2Edge_interior_of_not_end`) (zero `sorry`).
* `WordOverlapProofs/Pair/Defs.lean`: $2 \times 2$ correlation matrices (`CorrMatrix` with `@[ext]` and `DecidableEq`), `corrMatrixOf`, `Realizable`, the Rahmann–Rivals $\{I, T, V, TV\}$ symmetry group, alphabet monotonicity (`realizable_mono`), and symmetry invariance (`corrMatrixOf_reverse`, `realizable_of_sameCorrClass`) (zero `sorry`).
* `WordOverlapProofs/Pair/HypergraphDefs.lean`: Core definitions of the $1$-bit equality component hypergraph $\mathcal{H}(M)$ (`SameComp`, `Component`, `ValidHypergraphColoring`), proved bridge theorem `realizable_iff_validColoring`, and $2$-edge subgraph $G_2(M)$ (`G2Edge`, `g2Edge_symm`) (zero `sorry`).
* `WordOverlapProofs/Pair/MinDist.lean`: Slot boundary distance (`slotDist2`), total preorder `minDistLeComp`, `exists_minDist_max_comp`, reduction `g2_three_degenerate_of_m2_strong`, zero-distance base case (`pair_g2_m2_strong_zero_dist`), shift-bound lemma, and unbordered base case (`pair_g2_m2_strong_unbordered`) (zero `sorry`).
* `WordOverlapProofs/Pair/Hypergraph.lean`: Re-exports `HypergraphDefs` and `MinDist` alongside the two open `sorry` targets (`g2_three_degenerate`, `pair_saturation_q4`).
* `WordOverlapProofs/Pair/Regimes.lean`: Zero-`sorry` Lean 4 proofs of Route A saturation sub-regimes (`pair_saturation_unbordered` for $XY = YX = 0^m$ and `pair_saturation_unborderedDiag_oneSided` for one-sided unbordered-diagonal pairs at arbitrary shift $s \ge 1$).
* `WordOverlapProofs/Pair/Witnesses.lean`: Kernel-checked (`by decide`) extremal witnesses in $B(m, 4) \setminus B(m, 3)$ for $m = 4, 6, 7$, plus the $m = 9$ $K_5$ refutation of naive global symbol merging (`check_m9_k5_blocks_all_merges`, `check_m9_k5_realizable_q2`) (zero `sorry`).
* `scripts/verify_oeis.py`: Cross-checks OEIS A152959 counts for $m = 1 \dots 5$, confirms via exact hypergraph colouring that the $m = 4, 6, 7$ witnesses require $q = 4$, and verifies the $m = 9$ $K_5$ counterexample.
* `scripts/parallel_corr_search.py`: RGS-prefix-sharded multiprocessing search under $\{I, T, V, TV\}$, supporting `--check-oeis`, `--diff`, and `--check-g2`.
* `scripts/stage0a_g2_sat.py`: Exact PySAT/CaDiCaL search (with parallel cube-and-conquer) for $k$-cores in $G_2(M)$ over all realizable matrices (testing `g2_three_degenerate`).
* `scripts/stage0_peeling_sat.py`: SAT screening of candidate peeling invariants (`M1`–`M4`, `M2_strong`/`M3_strong`) and structural bounds ($e \ge 3n - 5$, $K_{3,3}$) for `g2_three_degenerate`.
* `scripts/stage0_tight_peel_analysis.py`: Enumerates tight degree-$3$ `M2` (`max_minDist`) and `M3` (`interior_min_mult`) $3$-core witnesses across $m = 5 \dots 9$, checking simpliciality and per-entry shift structure.
* `scripts/stage0_diamond_sat.py`: Exact SAT check for Step B2 diamond-lock obstructions ($K_4 - e$ for $q = 3$, $K_5 - e$ for $q = 4$) across $m = 5 \dots 12$.
* `scripts/stage0c_search.c`: Zero-dependency $16$-thread C11 heuristic search for $4$-cores in $G_2(M)$, dense $3$-cores, and non-$4$-colourable matrices $\mathcal{H}(M)$.
* `scripts/stage0_gap_search.c`: Exhaustive ($m \le 6$, all $q$) and $4$-thread heuristic ($m \ge 7$) comparison of $\chi(G_2(M))$ against $\chi(\mathcal{H}(M))$.
* `scripts/stage1_single_word_g2.py`: Exhaustive all-$q$ check ($m = 2 \dots 16$) of single-word $G_2(v)$ $1$-degeneracy, $1$-word `M2_strong`, and reverse-`M2` greedy $2$-colouring.
* `scripts/stage1_m2_greedy_probe.c`: Exhaustive ($m \le 6$) and $8$-thread heuristic ($m = 14 \dots 24$) C probe for `M2_strong`, `M2_simplicial`, and reverse-`M2` greedy $4$-colouring.
* `scripts/stage1_sat_m2_checks.py`: Exact SAT check for `M2_simplicial` ($m = 6 \dots 11$) and parallel cube-and-conquer `M2_strong` ($m = 14 \dots 15$).
* `scripts/stage2_unsat_cores.py`: Per-entry conservation-law SAT sweep ($m = 5 \dots 9$) and minimal UNSAT-core check (`all4_distinct`) for $2$-word `M2_strong`.
* `scripts/stage3_closure_probes.py`: Decisive SAT probes for Step 1 of `CLOSURE_PLAN.md`: semantic $1$-word $\operatorname{minDist}_w$ bound ($m = 3 \dots 15$) with $= 2$ RGS census, extended conservation laws ($m = 10 \dots 11$), and universal $1$-step reverse-`M2` $4$-colour extendability ($m = 5 \dots 11$).
* `docs/SALVAGE_NOTES.md`: Detailed audit of the salvaged conversation, mathematical corrections, and open benchmark roadmap.
* `docs/FINE_WILF_COMPARISON.md`: Comparison of `WordOverlapProofs/FineWilf.lean` with Mathlib4's `Mathlib/Data/List/PeriodicityLemma.lean`.
* `docs/G2_THREE_DEGENERATE_ANALYSIS.md`: Structural analysis of `g2_three_degenerate` (Zimin 3-tree sharpness, refuted proof strategies, and three-stage roadmap).
* `docs/PAIR_SATURATION_STRATEGY.md`: Updated proof strategy for `pair_saturation_q4` (Stage 0 SAT/CSP falsification, Route A inductive word construction, Route B hypergraph colouring, and Phase 2 synthesis).
* `docs/CLOSURE_PLAN.md`: Executable three-step closure plan targeting `g2_three_degenerate` and `pair_saturation_q4`.
* `paper/word_overlap_pair_saturation.tex`: A4 AMS article explaining the correspondence between word pairs, correlation matrices, equality components, hypergraphs, $2$-edge graphs, SAT encodings, a glossary, a table of symbols, and the step-by-step proof strategy.
* `paper/references.bib`: Registry-verified BibTeX database for combinatorics on words, graph theory, Lean 4, and SAT tooling.
* `paper/citation_evidence.md`: Semantic entailment ledger recording citation verification status for every reference in the article.

## Usage

Build the Lean 4 library (requires Lean `v4.36.0` via `elan`/`lake`, with zero external dependencies):

```bash
lake build
```

Run the Python verification and parallel search checks:

```bash
python3 scripts/verify_oeis.py
python3 scripts/parallel_corr_search.py --check-oeis
python3 scripts/parallel_corr_search.py -m 5 -q 4 --check-g2
.venv/bin/python scripts/stage0a_g2_sat.py --self-test
.venv/bin/python scripts/stage0_peeling_sat.py --m-min 5 --m-max 10
.venv/bin/python scripts/stage0_tight_peel_analysis.py --m-min 5 --m-max 9
.venv/bin/python scripts/stage0_diamond_sat.py --m-min 5 --m-max 8
gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage0c_search.c -o scripts/stage0c_search.out && ./scripts/stage0c_search.out --self-test
gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage0_gap_search.c -o scripts/stage0_gap_search.out && ./scripts/stage0_gap_search.out --exhaustive --m-min 2 --m-max 5
.venv/bin/python scripts/stage1_single_word_g2.py
gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage1_m2_greedy_probe.c -o scripts/stage1_m2_greedy_probe.out && ./scripts/stage1_m2_greedy_probe.out
.venv/bin/python scripts/stage1_sat_m2_checks.py
.venv/bin/python scripts/stage2_unsat_cores.py
.venv/bin/python scripts/stage3_closure_probes.py
```

Build the A4 AMS article PDF (`paper/word_overlap_pair_saturation.pdf`):

```bash
cd paper && pdflatex word_overlap_pair_saturation.tex && bibtex word_overlap_pair_saturation && pdflatex word_overlap_pair_saturation.tex && pdflatex word_overlap_pair_saturation.tex
```
