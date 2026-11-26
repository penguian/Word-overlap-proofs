# Analysis of the Open Target `g2_three_degenerate`

Proving `g2_three_degenerate` in `WordOverlapProofs/Pair/Hypergraph.lean` remains an open research problem. Computational probing reveals both why the conjecture is sharp and why the two most natural proof attempts fail.

## Sharpness: The Zimin 3-Tree Family

Consider the *Zimin words* $Z_1 = bcb$, $Z_2 = bcbebcb$, $Z_3 = bcbebcbfbcbebcb$, and recursively $Z_k = Z_{k-1} c_k Z_{k-1}$, paired as $X = a Z_k$ and $Y = Z_k d$ of length $m = 2^k$:

* At $k = 1$ ($m = 4$): $G_2(M)$ has $4$ components and $6$ edges ($K_4$).
* At $k = 2$ ($m = 8$): $G_2(M)$ has $5$ components and $9$ edges ($K_5 - e$, where $a, c, d$ have degree $4$ and $b, e$ have degree $3$).
* At $k = 3$ ($m = 16$): $G_2(M)$ has $6$ components and $12$ edges ($a, d$ have degree $5$; $c, e$ have degree $4$; $b, f$ have degree $3$).

For general $k$, $a Z_k d$ realizes a $3$-tree on $n = k + 3$ components with exactly $3n - 6$ edges and maximum vertex degree $n - 1$, while maintaining degeneracy $3$ by peeling $c_k, c_{k-1}, \dots, c_1$ in reverse Zimin order. Consequently, no valid proof can bound the maximum degree $\Delta(G_2(M))$ by a constant.

## Two Refuted Proof Strategies

* Boundary-distance slot counting: Choosing a component $C^* \in S$ that maximizes the minimum endpoint distance $d(C)$ does not force neighbours of $C^*$ to appear at distance $d^*$. That claim fails at $m = 6$ Class 2 (`abbcbb` and `bbcbbd`), where $C_c = \{x_3, y_2\}$ has $d^* = 2$ while all three of its $G_2(M)$-neighbours sit at $d = 0$, and it fails on every $a Z_k d$ ($c_k$ has $d^* = 2^{k-1}$ while $a$ and $d$ sit at $d = 0$).
* At most one edge per matrix entry: Even if one only seeks a per-entry degree bound on a `minDist`-maximal vertex $C^*$, that fails at $m = 5$ on `X = 00100` and `Y = 02001`. There the component $\{y_1\}$ (`2`, `minDist = 1`) gains two distinct neighbours from `XY` alone (at shifts $1$ and $2$), while gaining $0$ from `XX` and `YX` and $1$ from `YY` (total degree $2$).

## Stage 0 Computational Verification

Three Stage 0 checks now confirm `g2_three_degenerate` well past the OEIS A152959 all-$q$ horizon ($m = 10$):

* Exact SAT $4$-core search (`scripts/stage0a_g2_sat.py` using PySAT `Cadical195` over all realizable matrices via `realizable_iff_validColoring` with $\{I, T, V, TV\}$ symmetry breaking): Returns `UNSAT` across all alphabet sizes $q$ for every $m \in [4, 16]$. Single-process runs prove $m = 4 \dots 14$ (`0.003s` at $m = 4$ up to `35.85s` at $m = 14$), and $8$-worker parallel cube-and-conquer (`--jobs 8 --cube-bits 5`) proves $m = 15$ (`35,928` variables, `232,482` clauses, `78.41s`) and $m = 16$ (`42,926` variables, `281,804` clauses, `163.95s`).
* Heuristic $16$-thread search (`scripts/stage0c_search.c`, $5.0\text{s}$ per length across $m = 11 \dots 20$): Evaluates $186{,}096{,}064$ word pairs (`42.0M` at $m = 11$ down to `9.8M` at $m = 20$) with `max_degen = 3` and `max_4core = 0` at every length. Every densest $3$-core hits $(n, e) \in \{(4, 6), (5, 9), (6, 12)\}$ with $e - (3n - 6) = 0$.
* SAT peeling-measure and structural screening (`scripts/stage0_peeling_sat.py`, $m = 5 \dots 10$ across all $q$): Refutes naive minimum multiplicity `M1` (`min_mult`) at $m = 8$ (`0.09s`, `XY=01000101`, Zimin $a Z_2 d$ boundary singletons), whereas `M2` (`max_minDist`), `M3` (`interior_min_mult`), `M4` (`max_minDist_then_min_mult`), `S1_6` ($e \ge 13$ on $6$ vertices), `S1_7` ($e \ge 16$ on $7$ vertices), and `S2_K33` ($K_{3,3}$ subgraph) all return `UNSAT` (zero violations) for all $m \le 10$. Although the neighbour-distance sub-lemma fails at $m = 6$ Class 2, the `minDist`-maximal peeling inequality `M2` itself holds through $m = 10$.
* Structural implication: The planar *octahedron* $K_{2,2,2}$ has $(n, e) = (6, 12)$ and $e = 3n - 6$, yet is $4$-regular (a $4$-core of treewidth $4$). Its exact absence through $m = 16$, together with the absence of $K_{3,3}$ and $e \ge 3|S| - 5$ through $m = 10$, points toward a structural peeling or treewidth-$\le 3$ property rather than an edge-density bound alone.

## Three-Stage Roadmap to Settle `g2_three_degenerate`

1. Stress-testing and inspecting `M2` and `M3`: Extend `scripts/stage0_peeling_sat.py` on `M2` (`max_minDist`) and `M3` (`interior_min_mult`) through $m = 11 \dots 13$ (and check the stronger claim that every $\mu$-extremal vertex in $S$ has degree at most $3$), then inspect tight degree-$3$ `M2` and `M3` witnesses to identify why a fourth neighbour in $S$ is blocked.
2. Coupled four-entry quotient proof: By `realizable_iff_validColoring`, $G_2(M)$ depends only on the quotient word pair $(\bar{X}, \bar{Y})$ labelled by `compOf M p`. An edge $\{C_u, C_v\}$ at $(E, s)$ means the two length-$(m - s)$ factors $\bar{U}[s \dots m - 1]$ and $\bar{V}[0 \dots m - s - 1]$ differ only on pairs in $\{C_u, C_v\}$. A valid paper proof must show that four distinct neighbours in $S$ at a `minDist`-maximal or interior-minimum-multiplicity component force either a merge between two components or a fifth component to disagree on one of the four shifts.
3. Lean 4 formalization: Once a paper proof exists, formalizing it in `WordOverlapProofs/Pair/Hypergraph.lean` requires finite extremal selection over `S : List (Component M)`, quotient-word helper lemmas linking `G2Edge` directly to `compOf M` equality along shifts (reusing `WordOverlapProofs/FineWilf.lean` if periodicity enters), and the four-neighbour contradiction lemma. Proving `g2_three_degenerate` alone yields $\chi(G_2(M)) \le 4$; higher-arity $0$-shift clauses ($|e| \ge 3$) still remain to settle `pair_saturation_q4`.
