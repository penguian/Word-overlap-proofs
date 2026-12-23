# Word-overlap-proofs

Machine-checked Lean 4.36.0 core formalization settling two open combinatorics-on-words theorems with zero external dependencies:

- `g2_three_degenerate` ([Hypergraph.lean](WordOverlapProofs/Pair/Hypergraph.lean)): For every finite alphabet size $q$, every length $m \ge 1$, and every $q$-realizable $2 \times 2$ pair correlation matrix $M$, the forced conflict graph $G_2(M)$ on equality components is $3$-degenerate.
- `pair_saturation_q4` ([Hypergraph.lean](WordOverlapProofs/Pair/Hypergraph.lean)): Leopardi's $q = 4$ pair-correlation saturation conjecture (OEIS [A152139](https://oeis.org/A152139) / [A152959](https://oeis.org/A152959)) — every realizable $2 \times 2$ correlation matrix over any finite alphabet $[q]$ is already realizable over $[4]$, so $b(m, q) = b(m, 4)$ for all $q > 4$ and all $m \ge 1$.
- Constructive consequences ([ShellBridge.lean](WordOverlapProofs/Pair/ShellBridge.lean), [TwoSidedMain.lean](WordOverlapProofs/Pair/TwoSidedMain.lean)): the same boundary-shell proof establishes the unconditional bridges `pair_g2_three_degenerate_of_bound` and `pair_saturation_q4_of_bound` (via internal `ShellBridge.lean` helpers `pair_minDist_deg_le_three_of_bound` and `extend_validPartialColoring_of_bound`), proves the arbitrary-length masked-word impossibility `two_sided_false`, and yields a deterministic, backtrack-free $O(m^3)$ greedy $4$-colouring algorithm along non-decreasing component boundary distance (`minDistLeComp` / `compMinDist`).

The repository compiles cleanly (`lake build`, 64 jobs) in Lean `v4.36.0` core across 31 Lean files (21,453 lines) with zero Mathlib dependencies. It contains zero `sorry` placeholders, zero custom `axiom` declarations, zero `maxHeartbeats` overrides, and zero compiler warnings, backed by a 541-line specification base, 100% public docstring coverage (317/317), and zero theorems of 120 or more lines.

## Reading Map

- [word_overlap_pair_saturation.tex](paper/word_overlap_pair_saturation.tex): Mathematical working draft containing formal definitions, Theorem 1.1, the constructive greedy $4$-colouring corollary, the five-step proof sketch, computational SAT/C tables, comparison with landmark SAT proofs, proof complexity assessment, external benchmark status, open problems, glossary, symbol table, and verified bibliography ([references.bib](paper/references.bib), [citation_evidence.md](paper/citation_evidence.md)).
- [TERMINOLOGY.md](docs/TERMINOLOGY.md): Unified terminology standard mapping combinatorics-on-words and hypergraph vertex-colouring literature directly to active Lean 4 identifiers, Python `snake_case` script identifiers, module paths, and retired legacy labels.
- [CODEBASE_WALKTHROUGH.md](docs/CODEBASE_WALKTHROUGH.md): Lean developer guide containing GitHub-rendered Mermaid architecture diagrams, clickable 31-file module index with exported declarations, verification audit, nine-phase development history, and SAT-oracle diagnostic workflow.
- [PROOF_DEVELOPMENT_HISTORY.md](docs/PROOF_DEVELOPMENT_HISTORY.md): Consolidated historical narrative tracing the proof from initial salvage through `main` (`ac335e9`), preserving original development terminology.
- [scripts/README.md](scripts/README.md): Complete index of all 28 Python scripts and 3 C11 probes explaining how they complement the Lean 4 proof library as bounded discovery and falsification oracles.

## Lean 4 Library Architecture

| Layer | Purpose | Modules | Lines | Key exports |
| :--- | :--- | :--- | ---: | :--- |
| Root | Umbrella import module | [WordOverlapProofs.lean](WordOverlapProofs.lean) | 30 | Re-exports Layers 1–6 |
| Layer 1 | Core word primitives, Fine–Wilf, single-word saturation and $G_2(v)$ | 4 files under `WordOverlapProofs/` | 1,728 | `fine_wilf`, `autocorr_q2_saturation`, `single_word_g2_m2_strong` |
| Layer 2 | Pair matrices, mismatch constraint system, boundary distance, witnesses, top-level theorems | 6 files in `WordOverlapProofs/Pair/` | 696 | `g2_three_degenerate`, `pair_saturation_q4`, `pair_saturation_unbordered` |
| Layer 3 | Masked-word boundary shells, universal blocking transfer, shell bridge, no-wide-cross closure | 9 files in `WordOverlapProofs/Pair/` | 5,184 | `EqLenBlockedBoundAt`, `pair_saturation_q4_of_bound`, `universal_blocks_transfer`, `exists_wide_cross_of_bound` |
| Layer 4 | Modular cycle helpers and one-sided closure | 4 files in `WordOverlapProofs/Pair/` | 6,855 | `one_sided_at_most_three`, `shortY_at_most_three` |
| Layer 5 | Arbitrary-length two-sided multi-target contractions, factor excision, and main wiring | 6 files in `WordOverlapProofs/Pair/` | 4,271 | `self_period_prefix_contract`, `embedded_cross_contract`, `straddling_cross_contract`, `double_shift_case1_contract`, `simultaneous_period_contract`, `eq_len_blocked_bound` |
| Layer 6 | Arbitrary-length two-sided `1+1` base case | [TwoSidedPair11.lean](WordOverlapProofs/Pair/TwoSidedPair11.lean) | 2,689 | `two_sided_11_false` |
| Total | Lean 4.36.0 core (zero external dependencies) | 31 files | 21,453 | 541-line specification base |

## Documentation and Exploratory Scripts

- Active documents: [word_overlap_pair_saturation.tex](paper/word_overlap_pair_saturation.tex), [references.bib](paper/references.bib), [citation_evidence.md](paper/citation_evidence.md), [TERMINOLOGY.md](docs/TERMINOLOGY.md), and [CODEBASE_WALKTHROUGH.md](docs/CODEBASE_WALKTHROUGH.md).
- Historical development narrative (initial salvage through `main` at `ac335e9`, preserving original terminology): [PROOF_DEVELOPMENT_HISTORY.md](docs/PROOF_DEVELOPMENT_HISTORY.md).
- Exploratory enumeration and SAT/C scripts: indexed in [scripts/README.md](scripts/README.md) ([verify_oeis.py](scripts/verify_oeis.py), [parallel_corr_search.py](scripts/parallel_corr_search.py), `scripts/stage0*` through [stage10_deep_analysis.py](scripts/stage10_deep_analysis.py), and the simplification probes `scripts/stage11_*.py`, plus three C11 probes; requiring Python 3 + `python-sat` and a C11 compiler, unused by the Lean 4 proof kernel).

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
