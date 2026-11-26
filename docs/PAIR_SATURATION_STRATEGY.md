# Proof Strategy for `pair_saturation_q4`

With the zero-`sorry` Lean 4 foundation in place and the dead ends from the initial transcript ruled out, the proof strategy for `pair_saturation_q4` (`Realizable m q M → Realizable m 4 M`, OEIS A152139 and A152959) in `WordOverlapProofs/Pair/Hypergraph.lean` splits into settled reductions, a computational falsification probe, and two candidate proof architectures.

## Settled Foundations and Ruled-Out Paths

* Symmetry quotient elimination (`realizable_of_sameCorrClass`): All four orientations $\{M, M^T, M^V, M^{TV}\}$ have identical realizability over every alphabet size $q$, via word swap ($M^V$) and simultaneous reversal ($M^T$).
* Exact hypergraph reduction (`realizable_iff_validColoring`): Proving `pair_saturation_q4` is strictly equivalent to showing that the $1$-bit equality component system $\mathcal{H}(M)$ of every realizable matrix $M$ admits a valid $4$-colouring.
* Refutation of naive global symbol merging (`check_m9_k5_blocks_all_merges`): Merging two global letters one pair at a time already stalls at $m = 9$, where the pairwise blocking graph satisfies $G(X, Y) \cong K_5$ even though $M$ is $2$-colourable.
* Constructive single-word saturation without graph colouring (`autocorr_q2_saturation`): Using `fine_wilf` and binary gap-filling (`exists_binary_gap_filler`), `WordOverlapProofs/SingleWord.lean` proves $q = 2$ saturation directly by strong induction on word length $m$.

## Stage 0: Targeted SAT/CSP Falsification for $m = 11 \dots 16$

Exhaustive OEIS checks currently stop at $m = 10$ (all $q$) and $m = 11$ ($q \le 5$). Using `realizable_iff_validColoring`, encoding "quotient word pair $(\bar{X}, \bar{Y})$ whose $\mathcal{H}(M)$ has $\chi(\mathcal{H}(M)) \ge 5$" (and separately "$G_2(M)$ has a $4$-core") in Z3 or PySAT via a CEGAR loop can test lengths $m = 11 \dots 16$. This probe either discovers a counterexample past $m = 10$ or maps out the hardest $q = 4$ obstructions before attempting a universal proof.

## Route A: Inductive Word Construction

Rather than colouring an abstract hypergraph, this approach generalizes the zero-`sorry` inductive proof in `WordOverlapProofs/SingleWord.lean` to word pairs $(X, Y)$, yielding immediately provable sub-regimes:

1. Mutually unbordered regime ($XY = YX = 0^m$): Already solved mathematically. Apply `SingleWord.autocorr_q2_saturation` to $X$ over $\{0, 1\}$ and to $Y$ over the disjoint alphabet $\{2, 3\}$. Alphabet disjointness forces $XY = YX = 0^m$ and $X \ne Y$ automatically, giving a roughly $20$-line Lean 4 theorem on top of the current repository.
2. Isolated-endpoint $XY_1 = 1$ regime (covering $m = 4$, both $m = 6$ classes, $m = 7$ Class 1, and all Zimin pairs $a Z_k d$): When $XY_1 = 1$, $YX = 0^m$, and $x_0, y_{m-1}$ are singleton components, $(X, Y) = (a W, W d)$ where $W$ has length $m - 1$. Realizing the autocorrelation of $W$ over $\{0, 1\}$ via `SingleWord.autocorr_q2_saturation` and assigning fresh symbols `2` to $x_0$ and `3` to $y_{m-1}$ realizes $M$ over $q = 4$ directly, because $2, 3 \notin \{0, 1\}$ blocks spurious $XX$ and $YY$ shifts.
3. General coupled regime (smallest cross-overlap shift $s$ in $XY$ or $YX$):
   * Long cross-overlap ($s < m / 2$): $X$ and $Y$ share a factor of length $m - s > m / 2$, behaving like a single master word $Z$ of length $m + s$ with constrained prefix and suffix mismatches.
   * Short cross-overlap ($s \ge m / 2$): $X = A \cdot W$ and $Y = W \cdot B$ share a short *border* $W$ of length $L = m - s \le m / 2$ (and possibly a reverse border in $YX$). Recursively realize the border or borders, then generalize `exists_binary_gap_filler` to fill the uncoupled segments $A$ and $B$ over a $4$-letter alphabet without creating spurious $1$-bits.
   * Hard core ($XY \ne 0^m$ and $YX \ne 0^m$): Interlocking pairs where cyclic overlaps merge components across both ends, first seen at $m = 7$ Class 2 (`aabaaca` and `adaabaa`).

## Route B: Component-Hypergraph Colouring

1. Step B1 (`g2_three_degenerate` or $\chi(G_2(M)) \le 4$): Prove that $G_2(M)$ is $3$-degenerate (or at least $4$-colourable) via a coupled four-entry shift-incompatibility argument on the $1$-bit quotient pair $(\bar{X}, \bar{Y})$, as outlined in `docs/G2_THREE_DEGENERATE_ANALYSIS.md`.
2. Step B2 (higher-arity disjunctive clauses): Use the fact that each $0$-shift $(E, s)$ is a *disjunction of pair inequalities* $\bigvee_j (c(\bar{U}_{s+j}) \ne c(\bar{V}_j))$ rather than an arbitrary hyperedge, and show that a $4$-colouring of $G_2(M)$ can always be chosen or Kempe-adjusted to satisfy all multi-pair $0$-shifts.

## Practical Recommendation

Route A is currently much closer to yielding concrete Lean 4 progress than Route B. Route B requires two hard open graph and hypergraph theorems (`g2_three_degenerate` and higher-arity closure) before settling even a single new family, whereas Route A builds directly on `WordOverlapProofs/FineWilf.lean` and `WordOverlapProofs/SingleWord.lean`, closes the $XY = YX = 0^m$ case and isolated-endpoint $XY_1 = 1$ families in Lean 4 right away, and cleanly isolates the true frontier where both $XY \ne 0^m$ and $YX \ne 0^m$.
