# Proof Strategy for `pair_saturation_q4`

With the zero-`sorry` Lean 4 foundation in place, two sub-regimes of Route A formalized in `WordOverlapProofs/Pair/Regimes.lean`, and the dead ends from the initial transcript ruled out, the proof strategy for `pair_saturation_q4` (`Realizable m q M → Realizable m 4 M`, OEIS A152139 and A152959) in `WordOverlapProofs/Pair/Hypergraph.lean` splits into settled reductions, empirical Route A boundaries, a computational falsification probe, and two remaining architectures.

## Settled Foundations and Formalized Regimes

* Symmetry quotient elimination (`realizable_of_sameCorrClass`): All four orientations $\{M, M^T, M^V, M^{TV}\}$ have identical realizability over every alphabet size $q$, via word swap ($M^V$) and simultaneous reversal ($M^T$).
* Exact hypergraph reduction (`realizable_iff_validColoring`): Proving `pair_saturation_q4` is strictly equivalent to showing that the $1$-bit equality component system $\mathcal{H}(M)$ of every realizable matrix $M$ admits a valid $4$-colouring.
* Refutation of naive global symbol merging (`check_m9_k5_blocks_all_merges`): Merging two global letters one pair at a time already stalls at $m = 9$, where the pairwise blocking graph satisfies $G(X, Y) \cong K_5$ even though $M$ is $2$-colourable.
* Constructive single-word saturation without graph colouring (`autocorr_q2_saturation`): Using `fine_wilf` and binary gap-filling (`exists_binary_gap_filler`), `WordOverlapProofs/SingleWord.lean` proves $q = 2$ saturation directly by strong induction on word length $m$.
* Formalized Regime A1 and generalized Regime A2 (`pair_saturation_unbordered` and `pair_saturation_unborderedDiag_oneSided` in `WordOverlapProofs/Pair/Regimes.lean`, zero `sorry`): If all positive diagonal shifts vanish ($XX_{>0} = YY_{>0} = 0$) and at least one cross-correlation entry vanishes ($XY = 0^m$ or $YX = 0^m$), then $M$ is realizable over `Fin 4` for *every* smallest cross-overlap shift $s \ge 1$. This covers four of the five known $B(m, 4) \setminus B(m, 3)$ witnesses in `WordOverlapProofs/Pair/Witnesses.lean` (`m = 4`, both `m = 6` classes, and `m = 7` Class 1 via $M^T$) as well as the entire Zimin $3$-tree family $a Z_k d$.

## Stage 0: Computational Verification (0A and 0C Complete)

Exhaustive OEIS checks previously stopped at $m = 10$ (all $q$) and $m = 11$ ($q \le 5$). Two Stage 0 engines now push that computational evidence further:

* Stage 0A exact $4$-core SAT search (`scripts/stage0a_g2_sat.py`, PySAT `Cadical195` over all realizable matrices via `realizable_iff_validColoring` with $\{I, T, V, TV\}$ symmetry breaking): No realizable $2 \times 2$ correlation matrix over any alphabet size $q$ has a $4$-core in $G_2(M)$ for all $m \le 14$:

| $m$ | Result | Variables | Clauses | Solve time |
| ---: | --- | ---: | ---: | ---: |
| $4$ | `UNSAT` | $1{,}130$ | $4{,}622$ | $0.003\text{s}$ |
| $5$ | `UNSAT` | $1{,}978$ | $8{,}927$ | $0.014\text{s}$ |
| $6$ | `UNSAT` | $3{,}146$ | $15{,}304$ | $0.20\text{s}$ |
| $7$ | `UNSAT` | $4{,}680$ | $24{,}146$ | $0.39\text{s}$ |
| $8$ | `UNSAT` | $6{,}630$ | $35{,}872$ | $0.76\text{s}$ |
| $9$ | `UNSAT` | $9{,}042$ | $50{,}871$ | $2.38\text{s}$ |
| $10$ | `UNSAT` | $11{,}966$ | $69{,}566$ | $4.29\text{s}$ |
| $11$ | `UNSAT` | $15{,}448$ | $92{,}342$ | $9.96\text{s}$ |
| $12$ | `UNSAT` | $19{,}538$ | $119{,}626$ | $19.97\text{s}$ |
| $13$ | `UNSAT` | $24{,}282$ | $151{,}799$ | $23.00\text{s}$ |
| $14$ | `UNSAT` | $29{,}730$ | $189{,}292$ | $35.85\text{s}$ |

* Stage 0C $16$-thread heuristic search (`scripts/stage0c_search.c`, $5.0\text{s}$ per length across $m = 11 \dots 20$): Evaluated $186{,}096{,}064$ pairs (`42.0M` at $m = 11$ down to `9.8M` at $m = 20$), finding `max_degen = 3`, `max_4core = 0`, `non4col = 0`, and `e - (3n - 6) = 0` on every densest $3$-core. Both-sided $q = 4$ obstructions ($XY \ne 0^m$ and $YX \ne 0^m$ with $\chi(\mathcal{H}(M)) = 4$) appeared at every length up to $m = 20$ ($319/331$, or $96.4\%$, of found $q = 4$ obstructions at $m = 11$, and $100\%$ at $m = 17, 18, 20$).
* Remaining Stage 0B check: Exact $\Sigma_2^P$ / 2QBF verification for $\chi(\mathcal{H}(M)) \ge 5$ past $m = 10$ remains open, as does testing whether $\chi(\mathcal{H}(M)) > \chi(G_2(M))$ can occur on any realizable matrix.

## Route A: Inductive Word Construction and Its Boundaries

Generalized Regime A2 in `WordOverlapProofs/Pair/Regimes.lean` works by replacing the shared factor $W = Y[0 \dots m - s - 1]$ with any binary realization $W' \in \{0, 1\}^{m - s}$ of $\operatorname{autocorr}(W)$ and padding with $X' = 2^s W'$ and $Y' = W' 3^s$. Exhaustive classification of Rahmann–Rivals correlation classes at $m = 2 \dots 5$ shows how much of the problem this captures and where it stops:

| $m$ | Total classes | A1 ($XY = YX = 0^m$) | Generalized A2 ($YX = 0^m$, $XX_{>0} = YY_{>0} = 0$) | One-sided with $XX/YY$ `1`-bits | Both-sided ($XY \ne 0^m, YX \ne 0^m$) |
| --- | ---: | ---: | ---: | ---: | ---: |
| $2$ | $6$ | $3$ ($50.0\%$) | $1$ ($16.7\%$) | $1$ ($16.7\%$) | $1$ ($16.7\%$) |
| $3$ | $20$ | $6$ ($30.0\%$) | $3$ ($15.0\%$) | $4$ ($20.0\%$) | $7$ ($35.0\%$) |
| $4$ | $55$ | $10$ ($18.2\%$) | $6$ ($10.9\%$) | $16$ ($29.1\%$) | $23$ ($41.8\%$) |
| $5$ | $141$ | $21$ ($14.9\%$) | $10$ ($7.1\%$) | $37$ ($26.2\%$) | $73$ ($51.8\%$) |

By $m = 5$, A1 and generalized A2 account for $22.0\%$ of correlation classes, leaving $78.0\%$ outside black-box single-word lifting. Allowing even one positive `1`-bit in $XX$ or $YY$ hits two walls at $m = 5$ and $m = 6$:

* Obstruction 1 at $m = 5$ (an arbitrary binary $W'$ fails to extend): On $X = 00010$ and $Y = 00101$ (`XX = 10001`, `XY = 01001`, `YX = 00000`, `YY = 10000`), the factor $W = 0010$ shares $\operatorname{autocorr}(W) = 1001$ with $W' = 1011$, yet no $a, d \in \operatorname{Fin} 4$ can extend $W'$ because `XX[4] = 1` forces $a = W'[3] = 1$, creating a spurious `XX[3] = 1`.
* Obstruction 2 at $m = 6$ (no binary $W'$ can extend, even over $q = 4$): On $X = 101201$ (`babcab`) and $Y = 012012$ (`abcabc`) (`XX = 100001`, `XY = 010010`, `YX = 000000`, `YY = 100100`), `YY[3] = 1` and `XX[5] = 1` force a $K_3$ entirely inside $W = uvwuv$, so no realization of $M$ over any alphabet uses a binary $W$. Meanwhile the master word $Z = babcabc$ has $\operatorname{autocorr}(Z) = 1000000$, showing that single-word reduction on $Z$ is blind to internal subword overlaps.
* Both-sided frontier ($XY \ne 0^m$ and $YX \ne 0^m$): Interlocking pairs merge components across both ends, first appearing among $q = 4$ witnesses at $m = 7$ Class 2 (`aabaaca` and `adaabaa`). Advancing Route A across these remaining regimes requires genuine *pair-level* induction directly over `Fin 4` preserving all four matrix entries simultaneously.

## Route B: Component-Hypergraph Colouring

1. Step B1 (`g2_three_degenerate` or $\chi(G_2(M)) \le 4$): Prove that $G_2(M)$ is $3$-degenerate (or at least $4$-colourable) via a coupled four-entry shift-incompatibility argument on the $1$-bit quotient pair $(\bar{X}, \bar{Y})$, as outlined in `docs/G2_THREE_DEGENERATE_ANALYSIS.md`.
2. Step B2 (higher-arity disjunctive clauses): Use the fact that each $0$-shift $(E, s)$ is a *disjunction of pair inequalities* $\bigvee_j (c(\bar{U}_{s+j}) \ne c(\bar{V}_j))$ rather than an arbitrary hyperedge, and show that a $4$-colouring of $G_2(M)$ can always be chosen or Kempe-adjusted to satisfy all multi-pair $0$-shifts.

## Practical Recommendation

With the single-word-lifting payoff of Route A (`pair_saturation_unbordered` and `pair_saturation_unborderedDiag_oneSided`) formalized in `WordOverlapProofs/Pair/Regimes.lean`, the strategic balance has shifted back in favour of Route B:

* Route A's remaining $78\%$ at $m = 5$ and the dominant both-sided $q = 4$ frontier across $m = 11 \dots 20$ require genuine pair-level induction directly over `Fin 4`, because `SingleWord.autocorr_q2_saturation` fails on internal diagonal overlaps.
* Stage 0A and Stage 0C strongly de-risk Route B by verifying `g2_three_degenerate` exhaustively through $m = 14$ across all $q$ (never even realizing the planar $4$-regular octahedron $K_{2,2,2}$) and finding zero counterexamples across $186.1\text{M}$ heuristic evaluations up to $m = 20$.
* The highest-leverage next steps are to repurpose `scripts/stage0a_g2_sat.py` to screen candidate peeling measures for `g2_three_degenerate` (Step B1), and to test computationally whether higher-arity clauses ($|e| \ge 3$) ever force $\chi(\mathcal{H}(M)) > \chi(G_2(M))$ (Step B2).
