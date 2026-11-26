# Word-overlap-proofs

Lean 4 formalizations and computational cross-checks for word-overlap correlation classes, targeting:

* Single-word autocorrelations (Guibas and Odlyzko 1981; OEIS A005434), where alphabet saturation occurs at $q = 2$.
* Two-word $2 \times 2$ correlation matrix classes (Rahmann and Rivals 2003; OEIS A152139 and A152959), where Paul Leopardi conjectured alphabet saturation at $q = 4$: $b(m, q) = b(m, 4)$ for all $q > 4$ and all $m \ge 1$.

## Layout

* `WordOverlapProofs/Basic.lean`: Shared `Word`, `BoolVec`, `DecidableEq (BoolVec m)`, `overlapMatch` with `iff` characterizations, `Word.castLE`, and `Word.reverse` with `overlapMatch_reverse`.
* `WordOverlapProofs/SingleWord.lean`: Single-word autocorrelation (`autocorrOf`, `RealizableAC`, `realizableAC_mono`, `ACEquiv`, `eq_of_acEquiv`, `exists_mismatch_of_false_bit`), decidable `"abracadabra"` check over `Fin 5`, and the open Guibas–Odlyzko target (`autocorr_q2_saturation`).
* `WordOverlapProofs/Pair/Defs.lean`: $2 \times 2$ correlation matrices (`CorrMatrix` with `@[ext]` and `DecidableEq`), `corrMatrixOf`, `Realizable`, the Rahmann–Rivals $\{I, T, V, TV\}$ symmetry group, alphabet monotonicity (`realizable_mono`), and symmetry invariance (`corrMatrixOf_reverse`, `realizable_of_sameCorrClass`).
* `WordOverlapProofs/Pair/Hypergraph.lean`: The $1$-bit equality component hypergraph $\mathcal{H}(M)$ (`SameComp`, `Component`, `ValidHypergraphColoring`), its $2$-edge subgraph $G_2(M)$ (`G2Edge`, `g2Edge_symm`), and open proof targets (`realizable_iff_validColoring`, `g2_three_degenerate`, `pair_saturation_q4`).
* `WordOverlapProofs/Pair/Witnesses.lean`: Kernel-checked (`by decide`) extremal witnesses in $B(m, 4) \setminus B(m, 3)$ for $m = 4, 6, 7$.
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
