# Salvage Notes for Word-Overlap Conjectures

> Historical pre-completion research note (Phase 1–3). For the current unified terminology and simplified Lean 4 architecture (`31` files, `21,453` lines), see [TERMINOLOGY.md](./TERMINOLOGY.md) and [CODEBASE_WALKTHROUGH.md](./CODEBASE_WALKTHROUGH.md).

This note records what the original Gemini session in `Gemini_AI-Agents-in-OEIS-Conjectures_20261126-2232.md` got right, where it erred or hallucinated, and what this repository provides instead.

## Verified Background and Literature

* The OEIS entries A152139 and A152959, their computed terms (`1, 6, 20, 55, 141, 324, 657, 1329, 2515, 4592, 7897, 13221`), and Paul Leopardi's verification milestones (`m ≤ 10` for all $q \le 2m$, `m = 11` for $q \le 5$, `b(12, 2..4)`, `b(13, 2..3)`, and `b(14, 2..3)`) match the live OEIS records.
* Guibas and Odlyzko (1981), Rahmann and Rivals (2001/2003), Rivals, Sweering, and Wang (ICALP 2023), Rivals and Wang (CPM 2024, arXiv:2405.09393; Sweering is not a co-author on arXiv:2405.09393), Leopardi (MCQMC 2008, *Testing the Tests*), Leopardi (ACCMCC 2010), and Adamczewski (2026, *OEIS Open*) are all real.
* Note on *OEIS Open*: Adamczewski (August 2026) evaluated general language models on 492 Lean-formalized open OEIS conjectures from Tsoukalas et al., achieving 147/492 (30%), outperforming AlphaProof Nexus at 44/492 (9%).

## Corrections to Gemini's Claims and Code

1. Single-word binary saturation without Mathlib (`WordOverlapProofs/FineWilf.lean` and `WordOverlapProofs/SingleWord.lean`):
   * What Gemini claimed: You can prove $q \ge 2 \implies q = 2$ for single-word autocorrelations without Fine–Wilf or Guibas–Odlyzko simply by greedily 2-colouring the equivalence classes of `ACEquiv v`. Gemini also emitted a broken `SingleWordAutocorr.lean` file that imported `Relation.ReflTransGen` from Mathlib4 (contradicting its zero-dependency claim), failed `by decide` on function equality, and encoded `"abracababra"` instead of `"abracadabra"`.
   * What is actually true: Proving that the mismatch hypergraph is 2-colourable requires the structural characterization of period sets. In `FineWilf.lean` and `SingleWord.lean`, we prove Fine and Wilf's Periodicity Theorem and the full Guibas–Odlyzko binary saturation theorem (`autocorr_q2_saturation` and `realizableAC_iff_binary`) in pure Lean 4 core with zero external dependencies and zero `sorry`s, and check the 5-letter `"abracadabra"` witness via `by decide`.

2. Symmetry invariance for $M^T$ (`WordOverlapProofs/Pair/Defs.lean`):
   * What Gemini claimed: Swapping $x_i \leftrightarrow y_i$ proves $\mathcal{H}(M^T) \cong \mathcal{H}(M)$ because $XX$ and $YY$ are symmetric under swapping $X$ and $Y$. That fails whenever $XX \ne YY$ ($X \leftrightarrow Y$ gives $M^V$, not $M^T$).
   * What is actually true: Simultaneous string reversal $(X^R, Y^R)$ gives $M(X^R, Y^R) = M(X, Y)^T$ (`corrMatrixOf_reverse`), proving `realizable_of_sameCorrClass` across the entire four-element Rahmann–Rivals equivalence class $[M] = \{M, M^T, M^V, M^{TV}\}$.

3. Extremal $q = 4$ witnesses at $m = 4, 6, 7$ (`WordOverlapProofs/Pair/Witnesses.lean`):
   * At $m = 4$, Gemini's final witness `(abcb, bcbd)` with $M = \begin{bmatrix} 1000 & 0101 \\ 0000 & 1000 \end{bmatrix}$ is real.
   * At $m = 6$, Class 1 `(abcbcb, bcbcbd)` is real, whereas every candidate Gemini proposed for Class 2 (`abcbcb/bcbcda`, `abcbab/bcbabd`, `abcabc/bcabcd`, `babcbc/bcbcdb`) is realizable over $q = 3$. Exhaustive enumeration shows that Class 2 in $B(6, 4) \setminus B(6, 3)$ is realized by `(abbcbb, bbcbbd)` with $M = \begin{bmatrix} 100000 & 010011 \\ 000000 & 100000 \end{bmatrix}$.
   * At $m = 7$, all five pairs Gemini constructed are realizable over $q = 3$. Exhaustive search in C shows that the two actual classes in $B(7, 4) \setminus B(7, 3)$ are `(abaabac, dabaaba)` with $M = \begin{bmatrix} 1000000 & 0000000 \\ 0100101 & 1000000 \end{bmatrix}$ and `(aabaaca, adaabaa)` with $M = \begin{bmatrix} 1000001 & 0000001 \\ 0010011 & 1000001 \end{bmatrix}$ (where both $XY$ and $YX$ are nonzero). All five actual witnesses are verified in `Witnesses.lean` via `by decide`.

4. Refutation of naive global symbol merging (`WordOverlapProofs/Pair/Witnesses.lean`):
   * What Gemini claimed: Placing four isolated symbols at Sidon-spaced positions in a uniform background word produces $G(X, Y) \cong K_5$ at $m \approx 20\text{--}30$. That construction fails because any intermediate shift aligns the other non-background symbols against the background letter, creating multi-pair mismatches (`|D(E, s)| >= 2`).
   * What is actually true: Exhaustive checks at $m \le 5$ show $G(X, Y)$ has at most 8 edges, while hill-climbing search already produces $G(X, Y) \cong K_5$ at $m = 9$ via `X = (0, 3, 0, 1, 2, 4, 3, 0, 1)` and `Y = (2, 4, 3, 0, 4, 3, 4, 2, 3)`. Every global symbol merge breaks $M(X, Y)$, yet $M(X, Y)$ is realizable over $q = 2$ via `(000101111, 000011101)` (`check_m9_k5_blocks_all_merges` and `check_m9_k5_realizable_q2`).

5. Status of $G_2(M)$ 3-degeneracy (`WordOverlapProofs/Pair/Hypergraph.lean`):
   * What Gemini claimed: Choosing a component $C^*$ maximizing minimum endpoint distance $d^*$ proves that every neighbour of $C^*$ in $G_2(M)$ must occupy one of the four slots at distance $d^*$, proving $G_2(M)$ is 3-degenerate.
   * Why the proof fails: First, if $d^*$ is the *maximum* of $d(C)$ over $S$, then $d(N) < d^*$ is consistent with $d(N) \le d^*$ rather than a contradiction. Second, the claim is directly falsified at $m = 6$ Class 2 `(abbcbb, bbcbbd)`: the component $C_c = \{x_3, y_2\}$ has $d^* = 2$, while all three of its $G_2(M)$-neighbours sit at $d = 0$. Computational checks up to $m = 15$ have found no graph $G_2(M)$ of degeneracy $\ge 4$, so `g2_three_degenerate` remains a plausible open conjecture (`sorry`).

6. Parallel search script (`scripts/parallel_corr_search.py`):
   * Gemini's script enumerated all $q^m$ words and skipped shards sequentially in $O(N)$ per worker. Our replacement shards directly over Restricted Growth String prefixes, deduplicates under $\{I, T, V, TV\}$, verifies OEIS A152959 for $m = 1 \dots 5$, extracts $B(m, q) \setminus B(m, q - 1)$ witnesses, and measures maximum $G_2(M)$ degeneracy.

## Honest Research and Benchmark Roadmap

* Kernel-verified results already complete (zero `sorry`):
  * Pure Lean 4 core Fine–Wilf theorem (`fine_wilf`) and Guibas–Odlyzko binary saturation (`autocorr_q2_saturation`, `realizableAC_iff_binary`).
  * Equivalence between $q$-symbol realizability and hypergraph $k$-colourability (`realizable_iff_validColoring`), symmetry invariance (`realizable_of_sameCorrClass`), kernel-verified witnesses for $m = 4, 6, 7$, and the $m = 9$ refutation of naive global symbol merging (`check_m9_k5_blocks_all_merges`, `check_m9_k5_realizable_q2`).
* Open formal targets (`sorry`):
  * `g2_three_degenerate`: determine whether $G_2(M)$ is always 3-degenerate (and, if so, find a valid proof or counterexample).
  * `pair_saturation_q4`: Leopardi's full OEIS A152139 / A152959 conjecture ($q = 4$ saturation for all $m \ge 1$).
