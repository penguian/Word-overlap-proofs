# Proof Strategy for `pair_saturation_q4`

With the zero-`sorry` Lean 4 foundation in place, two sub-regimes of Route A formalized in `WordOverlapProofs/Pair/Regimes.lean`, and the dead ends from the initial transcript ruled out, the proof strategy for `pair_saturation_q4` (`Realizable m q M → Realizable m 4 M`, OEIS A152139 and A152959) in `WordOverlapProofs/Pair/Hypergraph.lean` splits into settled reductions, empirical Route A boundaries, a computational falsification probe, and two remaining architectures.

## Settled Foundations and Formalized Regimes

* Symmetry quotient elimination (`realizable_of_sameCorrClass`): All four orientations $\{M, M^T, M^V, M^{TV}\}$ have identical realizability over every alphabet size $q$, via word swap ($M^V$) and simultaneous reversal ($M^T$).
* Exact hypergraph reduction (`realizable_iff_validColoring`): Proving `pair_saturation_q4` is strictly equivalent to showing that the $1$-bit equality component system $\mathcal{H}(M)$ of every realizable matrix $M$ admits a valid $4$-colouring.
* Refutation of naive global symbol merging (`check_m9_k5_blocks_all_merges`): Merging two global letters one pair at a time already stalls at $m = 9$, where the pairwise blocking graph satisfies $G(X, Y) \cong K_5$ even though $M$ is $2$-colourable.
* Constructive single-word saturation without graph colouring (`autocorr_q2_saturation`): Using `fine_wilf` and binary gap-filling (`exists_binary_gap_filler`), `WordOverlapProofs/SingleWord.lean` proves $q = 2$ saturation directly by strong induction on word length $m$.
* Formalized Regime A1 and generalized Regime A2 (`pair_saturation_unbordered` and `pair_saturation_unborderedDiag_oneSided` in `WordOverlapProofs/Pair/Regimes.lean`, zero `sorry`): If all positive diagonal shifts vanish ($XX_{>0} = YY_{>0} = 0$) and at least one cross-correlation entry vanishes ($XY = 0^m$ or $YX = 0^m$), then $M$ is realizable over `Fin 4` for *every* smallest cross-overlap shift $s \ge 1$. This covers four of the five known $B(m, 4) \setminus B(m, 3)$ witnesses in `WordOverlapProofs/Pair/Witnesses.lean` (`m = 4`, both `m = 6` classes, and `m = 7` Class 1 via $M^T$) as well as the entire Zimin $3$-tree family $a Z_k d$.

## Stage 0 and Phase 1: Computational Verification

Exhaustive OEIS checks previously stopped at $m = 10$ (all $q$) and $m = 11$ ($q \le 5$). Stage 0 and Phase 1 probes now establish a sharp structural picture across $m = 2 \dots 24$:

* Stage 0A exact $4$-core SAT search (`scripts/stage0a_g2_sat.py`, PySAT `Cadical195` over all realizable matrices via `realizable_iff_validColoring` with $\{I, T, V, TV\}$ symmetry breaking): No realizable $2 \times 2$ correlation matrix over any alphabet size $q$ has a $4$-core in $G_2(M)$ for all $m \le 16$ (`m = 4..14` single-process; `m = 15..16` with `jobs = 8, cube_bits = 5`):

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
| $15$ | `UNSAT` | $35{,}928$ | $232{,}482$ | $78.41\text{s}$ |
| $16$ | `UNSAT` | $42{,}926$ | $281{,}804$ | $163.95\text{s}$ |

* Stage 0C $16$-thread heuristic search (`scripts/stage0c_search.c`, $5.0\text{s}$ per length across $m = 11 \dots 20$): Evaluated $186{,}096{,}064$ pairs (`42.0M` at $m = 11$ down to `9.8M` at $m = 20$), finding `max_degen = 3`, `max_4core = 0`, `non4col = 0`, and `e - (3n - 6) = 0` on every densest $3$-core. Both-sided $q = 4$ obstructions ($XY \ne 0^m$ and $YX \ne 0^m$ with $\chi(\mathcal{H}(M)) = 4$) appeared at every length up to $m = 20$ ($319/331$, or $96.4\%$, of found $q = 4$ obstructions at $m = 11$, and $100\%$ at $m = 17, 18, 20$).
* SAT peeling-measure and structural screen (`scripts/stage0_peeling_sat.py`, $m = 5 \dots 13$, all $q$): Refuted `M1` (`min_mult`) at $m = 8$ (`0.09s`, `XY=01000101`) and both `M3` (`37.03s`) and `M3_strong` (`4.32s`) at $m = 13$ (`XX=1000000000001 XY=0010000010011 YX=0000000000001 YY=1000000000001`, $|S| = 5$), while `M4`, `S1_6` ($e \ge 13$), `S1_7` ($e \ge 16$), and `S2_K33` ($K_{3,3}$) held through $m = 10$. Both `M2` (`max_minDist`, `54.62s` at $m = 13$) and even `M2_strong` (`47.97s` at $m = 13$) returned `UNSAT` through $m = 13$.
* Phase 1 exact `M2_simplicial` and extended `M2_strong` SAT checks (`scripts/stage1_sat_m2_checks.py`): Expressing `M2_strong` in its equivalent subset-free form ($\forall C,\ |\{N \in N_{G_2}(C) : \operatorname{minDist}(N) \le \operatorname{minDist}(C)\}| \le 3$) and running $6$-worker cube-and-conquer (`Cadical195`) returned `UNSAT` at $m = 14$ (`68.39s`) and $m = 15$ (`114.34s`), extending exact `M2_strong` verification across all $q$ to every $m \le 15$. Separately, `M2_simplicial` (`Glucose42`) returned `UNSAT` across all $q$ for every $m \in [6, 11]$ (`0.15s` at $m = 6$ to `10.35s` at $m = 11$), proving that tight $3$-cores through $m = 11$ are chordal $3$-trees (`20/20` tight witnesses inspected for $m = 5 \dots 9$ in `scripts/stage0_tight_peel_analysis.py` are also simplicial).
* Phase 1 single-word $G_2(v)$ warm-up (`scripts/stage1_single_word_g2.py`, $m = 2 \dots 16$, all $q$ via `Fin 2`): Across every realizable single-word autocorrelation for $m = 2 \dots 16$ (`0.05s` total), `max_degen = 1` ($G_2(v)$ is always a forest), `max_M2_deg = 1` (1-word `M2_strong`), and `greedy2_fails = 0` (reverse-`M2` greedy $2$-colouring succeeds on $\mathcal{H}(v)$ without backtracking).
* Phase 1 reverse-`M2` greedy $4$-colouring and $m = 14 \dots 24$ C probe (`scripts/stage1_m2_greedy_probe.c`): Across $4{,}333{,}653$ exhaustive all-$q$ pairs ($m = 2 \dots 6$) and $52{,}277{,}248$ heuristic pairs ($m = 14 \dots 24$, $8$ threads, $3.0\text{s}$ per length), recorded `max_M2 = 3` (`0` violations), `non_simp = 0`, and `greedy_fail = (0, 0)` (zero failures of reverse-`M2` greedy $4$-colouring along increasing `minDist`).
* Hypergraph chromatic gap search (`scripts/stage0_gap_search.c`): Exhaustive all-$q$ RGS enumeration for $m = 2 \dots 6$ ($4{,}333{,}653$ valid RGS pairs) and $11{,}612{,}800$ heuristic evaluations for $m = 7 \dots 16$ found frequent `(1 -> 2)` and `(2 -> 3)` gaps (starting at $m = 2$ on `01`/`21`, where $G_2 = C_4$ forces $x_0 = y_0$ and $x_1 = y_1$ in every $2$-colouring, violating `XY[0] = 0`) and zero cases with $\chi(G_2(M)) \le 3 < 4 \le \chi(\mathcal{H}(M))$.
* Step B2 diamond-lock SAT check (`scripts/stage0_diamond_sat.py`, $m = 5 \dots 12$, all $q$): `D4_exists` ($K_5 - e$) returns `SAT` at $m = 8$ (Zimin $a Z_2 d$) and $m = 12$ (`X = abcbcbdbcbcb`, `Y = bcbcbdbcbcbe`), `D3_lock` returns `UNSAT` through $m = 11$ (timeout at $m = 12$), and `D4_lock` (a higher-arity $0$-shift trapped inside two $K_5 - e$ $4$-colour diamond locks) returns `UNSAT` for every $m \in [5, 12]$ (`51.74s` at $m = 12$).
* Remaining Stage 0B check: Exact $\Sigma_2^P$ / 2QBF verification for $\chi(\mathcal{H}(M)) \ge 5$ past $m = 10$ remains open.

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

1. Step B1 (`g2_three_degenerate` via subset-free `M2_strong`): Prove the local degree bound $|\{N \in N_{G_2}(C) : \operatorname{minDist}(N) \le \operatorname{minDist}(C)\}| \le 3$ for every component $C$ via almost-periodicity on $(\bar{X}, \bar{Y})$, preceded by the $1$-word $\le 1$ theorem in `WordOverlapProofs/SingleWord.lean` as a Rosetta Stone.
2. Step B2 (reverse-`M2` greedy $4$-colouring closure): Because reverse-`M2` greedy $4$-colouring succeeded on every pair tested ($4.33\text{M}$ exhaustive for $m \le 6$ and $52.3\text{M}$ heuristic for $m = 14 \dots 24$), prove that colouring components in order of increasing `minDist` always leaves at least one legal colour avoiding both already-coloured $G_2$-neighbours and newly completed monochromatic higher-arity $0$-shift clauses.

## Practical Recommendation

With Route A's single-word-lifting payoff formalized in `WordOverlapProofs/Pair/Regimes.lean` and Phase 1 narrowing Route B to its minimal core, the open problem reduces to a clear two-step analytic proof plan:

* Warm-up and UNSAT-core extraction: Formalize the $1$-word $\le 1$ bound for $G_2(v)$ in `WordOverlapProofs/SingleWord.lean` via `FineWilf.lean`, and extract minimal SAT resolution UNSAT cores for $2$-word `M2_strong` at $m = 6 \dots 8$.
* Lemma 1 (subset-free `M2_strong`, closing `g2_three_degenerate`): Prove $|\{N \in N_{G_2}(C) : \operatorname{minDist}(N) \le \operatorname{minDist}(C)\}| \le 3$ (verified exact through $m = 15$ across all $q$ and heuristically through $m = 24$, with all $3$-cores through $m = 11$ being simplicial chordal $3$-trees).
* Lemma 2 (reverse-`M2` greedy $4$-colouring closure, closing `pair_saturation_q4`): Prove that colouring along increasing `minDist` avoids collapsing higher-arity $0$-shift clauses (`0` failures across $56.6\text{M}$ pairs up to $m = 24$, zero `(<=3 -> 4)` chromatic gaps across $m \le 16$, and `D4_lock` `UNSAT` through $m = 12$).
