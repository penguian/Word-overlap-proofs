# Word-overlap-proofs

Machine-checked Lean 4.36.0 core formalization settling two open combinatorics-on-words theorems with zero external dependencies:

- `g2_three_degenerate` ([Hypergraph.lean](WordOverlapProofs/Pair/Hypergraph.lean)): For every finite alphabet size $q$, every length $m \ge 1$, and every $q$-realizable $2 \times 2$ pair correlation matrix $M$, the induced $2$-edge subgraph $G_2(M)$ on equality components is $3$-degenerate.
- `pair_saturation_q4` ([Hypergraph.lean](WordOverlapProofs/Pair/Hypergraph.lean)): Leopardi's $q = 4$ pair-correlation saturation conjecture (OEIS [A152139](https://oeis.org/A152139) / [A152959](https://oeis.org/A152959)) — every realizable $2 \times 2$ correlation matrix over any finite alphabet $[q]$ is already realizable over $[4]$, so $b(m, q) = b(m, 4)$ for all $q > 4$ and all $m \ge 1$.
- Constructive consequences ([VisibilityBridge.lean](WordOverlapProofs/Pair/VisibilityBridge.lean), [TwoSidedMain.lean](WordOverlapProofs/Pair/TwoSidedMain.lean)): the same boundary-distance visibility proof establishes the uniform elimination bound `pair_m2_strong_of_regime2` (`M2_strong`), proves the unequal-length rectangular pattern-word impossibility `rect_two_sided_false`, and yields a deterministic, backtrack-free $O(m^3)$ greedy $4$-colouring algorithm (`extend_validPartialColoring_of_regime2`) along non-decreasing `compMinDist`.

The repository compiles cleanly (`lake build`, 70 jobs) in Lean `v4.36.0` core across 34 Lean files (68,947 lines) with zero Mathlib dependencies, zero `sorry` placeholders, zero custom `axiom` declarations, zero `maxHeartbeats` overrides, zero compiler warnings, and a 503-line trusted definition base.

## Reading Map

- [word_overlap_pair_saturation.tex](paper/word_overlap_pair_saturation.tex): Mathematical working draft containing formal definitions, Theorem 1.1, the constructive greedy $4$-colouring corollary, the five-step proof sketch, computational SAT/C tables, comparison with landmark SAT proofs, proof complexity assessment, external benchmark status, open problems, glossary, symbol table, and verified bibliography ([references.bib](paper/references.bib), [citation_evidence.md](paper/citation_evidence.md)).
- [CODEBASE_WALKTHROUGH.md](docs/CODEBASE_WALKTHROUGH.md): Lean developer guide containing GitHub-rendered Mermaid architecture diagrams, clickable 34-file module index with exported declarations, verification audit, six-phase git history, and SAT-oracle diagnostic workflow.

## Lean 4 Library Architecture

| Layer | Purpose | Modules | Lines | Key exports |
| :--- | :--- | :--- | ---: | :--- |
| Root | Umbrella import module | [WordOverlapProofs.lean](WordOverlapProofs.lean) | 33 | Re-exports Layers 1–6 |
| Layer 1 | Core word primitives, Fine–Wilf, single-word saturation and $G_2(v)$ | 5 files under `WordOverlapProofs/` | 2,595 | `fine_wilf`, `autocorr_q2_saturation`, `single_word_g2_m2_strong` |
| Layer 2 | Pair matrices, hypergraph equivalence, boundary distance, witnesses, top-level theorems | 6 files in `WordOverlapProofs/Pair/` | 616 | `g2_three_degenerate`, `pair_saturation_q4`, `pair_saturation_unbordered` |
| Layer 3 | Pattern-word visibility horizon, universal push lemmas, no-wide-cross-match closure | 7 files in `WordOverlapProofs/Pair/` | 6,238 | `SquareRegime2BoundAt`, `pair_saturation_q4_of_regime2`, `no_wide_cross_F_at_most_three` |
| Layer 4 | Single-star and one-sided multi-star Regime 2 closure | 5 files in `WordOverlapProofs/Pair/` | 13,161 | `single_star_at_most_three`, `one_sided_at_most_three` |
| Layer 5 | Rectangular two-sided multi-star contractions (`R1`–`R5`), splice, and main wiring | 9 files in `WordOverlapProofs/Pair/` | 29,247 | `rect_r1_cx_contract`, `rect_r1_e1e2_contract`, `square_regime2_bound` |
| Layer 6 | Rectangular two-sided `1+1` base case | [TwoSidedPair11Rect.lean](WordOverlapProofs/Pair/TwoSidedPair11Rect.lean) | 17,057 | `rect_two_sided_11_false` |
| Total | Lean 4.36.0 core (zero external dependencies) | 34 files | 68,947 | 503-line trusted definition base |

## Documentation and Exploratory Scripts

- Active post-completion documents: [word_overlap_pair_saturation.tex](paper/word_overlap_pair_saturation.tex), [references.bib](paper/references.bib), [citation_evidence.md](paper/citation_evidence.md), and [CODEBASE_WALKTHROUGH.md](docs/CODEBASE_WALKTHROUGH.md).
- Historical Phase 1–3 research notes (pre-completion): [SALVAGE_NOTES.md](docs/SALVAGE_NOTES.md), [FINE_WILF_COMPARISON.md](docs/FINE_WILF_COMPARISON.md), [G2_THREE_DEGENERATE_ANALYSIS.md](docs/G2_THREE_DEGENERATE_ANALYSIS.md), [PAIR_SATURATION_STRATEGY.md](docs/PAIR_SATURATION_STRATEGY.md), [CLOSURE_PLAN.md](docs/CLOSURE_PLAN.md), and [VISIBILITY_HORIZON_ANALYSIS.md](docs/VISIBILITY_HORIZON_ANALYSIS.md).
- Exploratory enumeration and SAT/C scripts: [verify_oeis.py](scripts/verify_oeis.py), [parallel_corr_search.py](scripts/parallel_corr_search.py), and the staged `scripts/stage0*` through [stage10_deep_analysis.py](scripts/stage10_deep_analysis.py) probes (requiring Python 3 + `python-sat` and a C11 compiler for the C probes; unused by the Lean 4 proof kernel).

## Usage and Verification

Build the full Lean 4 proof library (requires Lean `v4.36.0` via `elan`/`lake`):

```bash
lake build
```

Verify axioms and proof purity from the repository root:

```bash
lake env lean --stdin <<'EOF'
import WordOverlapProofs
#print axioms WordOverlapProofs.Pair.g2_three_degenerate
#print axioms WordOverlapProofs.Pair.pair_saturation_q4
EOF

grep -rnE '\b(sorry|axiom|maxHeartbeats)\b' WordOverlapProofs/ WordOverlapProofs.lean
```

Build the working-draft paper PDF (`paper/word_overlap_pair_saturation.pdf`):

```bash
cd paper && pdflatex word_overlap_pair_saturation.tex && bibtex word_overlap_pair_saturation && pdflatex word_overlap_pair_saturation.tex && pdflatex word_overlap_pair_saturation.tex
```

Run representative computational checks from the repository root:

```bash
python3 scripts/verify_oeis.py
python3 scripts/parallel_corr_search.py --check-oeis
.venv/bin/python scripts/stage0a_g2_sat.py --self-test
.venv/bin/python scripts/stage1_sat_m2_checks.py
gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage0c_search.c -o scripts/stage0c_search.out && ./scripts/stage0c_search.out --self-test
```
