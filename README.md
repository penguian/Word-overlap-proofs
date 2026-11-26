# Word-overlap-proofs

Lean 4 formalizations and computational cross-checks for word-overlap correlation classes, targeting:

* Single-word autocorrelations (Guibas and Odlyzko 1981; OEIS A005434), where alphabet saturation occurs at $q = 2$.
* Two-word $2 \times 2$ correlation matrix classes (Rahmann and Rivals 2003; OEIS A152139 and A152959), where Paul Leopardi conjectured alphabet saturation at $q = 4$: $b(m, q) = b(m, 4)$ for all $q > 4$ and all $m \ge 1$.

## Layout

* `WordOverlapProofs/SingleWord.lean`: Zero-dependency Lean 4 definitions for single-word autocorrelation, decidable `"abracadabra"` check over `Fin 5`, alphabet monotonicity (`realizableAC_mono_q`), equivalence-relation soundness (`eq_of_acEquiv`), mismatch extraction (`exists_mismatch_of_false_bit`), and the open Guibas–Odlyzko binary saturation target (`autocorr_q2_saturation`).
* `WordOverlapProofs/PairCorrelation.lean`: Zero-dependency Lean 4 definitions for $2 \times 2$ correlation matrices, the $\{I, T, V, TV\}$ symmetry group, kernel-checked (`by decide`) extremal witnesses in $B(m, 4) \setminus B(m, 3)$ for $m = 4, 6, 7$, the $1$-bit equality component hypergraph $\mathcal{H}(M)$ and $2$-edge subgraph $G_2(M)$, and open targets (`realizable_iff_validColoring`, `g2_three_degenerate`, `pair_saturation_q4`).
* `scripts/verify_oeis.py`: Python script verifying OEIS A152959 counts for $m = 1 \dots 5$ and confirming via exact hypergraph colouring that the $m = 4, 6, 7$ witnesses require $q = 4$.

## Usage

Build the Lean 4 library (requires Lean `v4.36.0` via `elan`/`lake`, with zero external dependencies):

```bash
lake build
```

Run the Python verification script:

```bash
python3 scripts/verify_oeis.py
```
