# Analysis of the Open Target `g2_three_degenerate`

Proving `g2_three_degenerate` in `WordOverlapProofs/Pair/Hypergraph.lean` remains an open research problem. Computational probing reveals both why the conjecture is sharp and why the two most natural proof attempts fail.

## Sharpness: The Zimin 3-Tree Family

Consider the *Zimin words* $Z_1 = bcb$, $Z_2 = bcbebcb$, $Z_3 = bcbebcbfbcbebcb$, and recursively $Z_k = Z_{k-1} c_k Z_{k-1}$, paired as $X = a Z_k$ and $Y = Z_k d$ of length $m = 2^k$:

* At $k = 1$ ($m = 4$): $G_2(M)$ has $4$ components and $6$ edges ($K_4$).
* At $k = 2$ ($m = 8$): $G_2(M)$ has $5$ components and $9$ edges ($K_5 - e$, where $a, c, d$ have degree $4$ and $b, e$ have degree $3$).
* At $k = 3$ ($m = 16$): $G_2(M)$ has $6$ components and $12$ edges ($a, d$ have degree $5$; $c, e$ have degree $4$; $b, f$ have degree $3$).

For general $k$, $a Z_k d$ realizes a $3$-tree on $n = k + 3$ components with exactly $3n - 6$ edges and maximum vertex degree $n - 1$, while maintaining degeneracy $3$ by peeling $c_k, c_{k-1}, \dots, c_1$ in reverse Zimin order. Consequently, no valid proof can bound the maximum degree $\Delta(G_2(M))$ by a constant.

## Refuted Proof Strategies

* Boundary-distance slot counting: Choosing a component $C^* \in S$ that maximizes the minimum endpoint distance $d(C)$ does not force neighbours of $C^*$ to appear at distance $d^*$. That claim fails at $m = 6$ Class 2 (`abbcbb` and `bbcbbd`), where $C_c = \{x_3, y_2\}$ has $d^* = 2$ while all three of its $G_2(M)$-neighbours sit at $d = 0$, and it fails on every $a Z_k d$ ($c_k$ has $d^* = 2^{k-1}$ while $a$ and $d$ sit at $d = 0$).
* At most one edge per matrix entry: Even if one only seeks a per-entry degree bound on a `minDist`-maximal vertex $C^*$, that fails at $m = 5$ on `X = 00100` and `Y = 02001`. There the component $\{y_1\}$ (`2`, `minDist = 1`) gains two distinct neighbours from `XY` alone (at shifts $1$ and $2$), while gaining $0$ from `XX` and `YX` and $1$ from `YY` (total degree $2$).
* Raw minimum multiplicity (`M1`): Choosing a component $C^* \in S$ of minimum multiplicity $|C|$ fails at $m = 8$ on Zimin $a Z_2 d$ (`XY=01000101`), where the boundary singletons $a$ and $d$ have $|C| = 1$ and degree $4$ in the $5$-vertex $3$-core $K_5 - \{b, e\}$.
* Interior minimum multiplicity (`M3` and `M3_strong`): Preferring non-boundary components over boundary components and then minimizing $|C|$ fails at $m = 13$ (`XX=1000000000001 XY=0010000010011 YX=0000000000001 YY=1000000000001`, $|S| = 5$), where the interior singletons $\{x_1\}$ and $\{y_{11}\}$ ($\operatorname{minDist} = 1$) reach degree $4$ while the unique `minDist`-maximal component $\{x_7, y_5\}$ ($\operatorname{minDist} = 5$) still has degree $3$.

## Stage 0 Computational Verification

Four Stage 0 checks now confirm `g2_three_degenerate` well past the OEIS A152959 all-$q$ horizon ($m = 10$) and isolate `M2_strong` as the sole surviving peeling invariant:

* Exact SAT $4$-core search (`scripts/stage0a_g2_sat.py` using PySAT `Cadical195` over all realizable matrices via `realizable_iff_validColoring` with $\{I, T, V, TV\}$ symmetry breaking): Returns `UNSAT` across all alphabet sizes $q$ for every $m \in [4, 16]$. Single-process runs prove $m = 4 \dots 14$ (`0.003s` at $m = 4$ up to `35.85s` at $m = 14$), and $8$-worker parallel cube-and-conquer (`--jobs 8 --cube-bits 5`) proves $m = 15$ (`35,928` variables, `232,482` clauses, `78.41s`) and $m = 16$ (`42,926` variables, `281,804` clauses, `163.95s`).
* Heuristic $16$-thread search (`scripts/stage0c_search.c`, $5.0\text{s}$ per length across $m = 11 \dots 20$): Evaluates $186{,}096{,}064$ word pairs (`42.0M` at $m = 11$ down to `9.8M` at $m = 20$) with `max_degen = 3` and `max_4core = 0` at every length. Every densest $3$-core hits $(n, e) \in \{(4, 6), (5, 9), (6, 12)\}$ with $e - (3n - 6) = 0$.
* SAT peeling-measure and structural screening (`scripts/stage0_peeling_sat.py`, $m = 5 \dots 13$ across all $q$): Refutes `M1` (`min_mult`) at $m = 8$ (`0.09s`) and both `M3` (`37.03s`) and `M3_strong` (`4.32s`) at $m = 13$, while `S1_6` ($e \ge 13$ on $6$ vertices), `S1_7` ($e \ge 16$ on $7$ vertices), `S2_K33` ($K_{3,3}$ subgraph), and `M4` hold through $m = 10$. Across all $m \le 13$ and all $q$, `M2` (`max_minDist`, `54.62s` at $m = 13$) and the strong form `M2_strong` (`47.97s` at $m = 13$) return `UNSAT`: every `minDist`-maximal component $C^*$ in every subset $S$ has $\deg_S(C^*) \le 3$, needing no tie-breaker.
* Tight degree-$3$ witness inspection (`scripts/stage0_tight_peel_analysis.py`, $m = 5 \dots 9$): Enumerates all `20` distinct tight $3$-core classes under $\{I, T, V, TV\}$ symmetry (`0` at $m = 5$, `2` at $m = 6$, `2` at $m = 7$, `7` at $m = 8$, `9` at $m = 9$). In `20/20` cases for both `M2` and `M3`, the extremal vertex $C^*$ has exact degree $3$ and is *simplicial* (its three neighbours in $S$ form a $K_3$ triangle).
* Structural implication: The planar *octahedron* $K_{2,2,2}$ has $(n, e) = (6, 12)$ and $e = 3n - 6$, yet is $4$-regular (a $4$-core of treewidth $4$). Its exact absence through $m = 16$, together with `20/20` simpliciality on tight $3$-cores and the survival of `M2_strong` through $m = 13$, points directly toward proving `M2_strong` itself.

## Three-Stage Roadmap to Settle `g2_three_degenerate`

1. Further stress-testing of `M2_strong`: Keep pushing `M2_strong` beyond $m = 13$ with cube-and-conquer if needed, and check whether tight `M2` vertices remain simplicial at $m = 10 \dots 12$.
2. Coupled four-entry quotient proof of `M2_strong`: By `realizable_iff_validColoring`, $G_2(M)$ depends only on the quotient word pair $(\bar{X}, \bar{Y})$ labelled by `compOf M p`. Show via a four-entry shift-incompatibility argument on `minDist`-maximal components that four distinct $G_2$-neighbours in $S$ force either a component merge or a fifth disagreeing component on one of the four shifts, settling `M2_strong` unconditionally.
3. Lean 4 formalization: Once a paper proof of `M2_strong` exists, formalizing it in `WordOverlapProofs/Pair/Hypergraph.lean` requires finite `minDist`-maximal selection over `S : List (Component M)`, quotient-word helper lemmas linking `G2Edge` directly to `compOf M` equality along shifts (reusing `WordOverlapProofs/FineWilf.lean` if periodicity enters), and the four-neighbour contradiction lemma. Proving `g2_three_degenerate` alone yields $\chi(G_2(M)) \le 4$; peeling-order $4$-colouring closure over higher-arity $0$-shift clauses ($|e| \ge 3$) still remains to settle `pair_saturation_q4`.
