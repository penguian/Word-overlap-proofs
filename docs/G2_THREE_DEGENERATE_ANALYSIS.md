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

Two Stage 0 checks now confirm `g2_three_degenerate` well past the OEIS A152959 all-$q$ horizon ($m = 10$):

* Exact SAT $4$-core search (`scripts/stage0a_g2_sat.py` using PySAT `Cadical195` over all realizable matrices via `realizable_iff_validColoring` with $\{I, T, V, TV\}$ symmetry breaking): Returns `UNSAT` across all alphabet sizes $q$ for every $m \in [4, 14]$, from `0.003s` at $m = 4$ ($1{,}130$ variables, $4{,}622$ clauses) up to `35.85s` at $m = 14$ ($29{,}730$ variables, $189{,}292$ clauses).
* Heuristic $16$-thread search (`scripts/stage0c_search.c`, $5.0\text{s}$ per length across $m = 11 \dots 20$): Evaluates $186{,}096{,}064$ word pairs (`42.0M` at $m = 11$ down to `9.8M` at $m = 20$) with `max_degen = 3` and `max_4core = 0` at every length. Every densest $3$-core hits $(n, e) \in \{(4, 6), (5, 9), (6, 12)\}$ with $e - (3n - 6) = 0$.
* Structural implication: The planar *octahedron* $K_{2,2,2}$ has $(n, e) = (6, 12)$ and $e = 3n - 6$, yet is $4$-regular (a $4$-core of treewidth $4$). Its exact absence through $m = 14$ points toward a structural peeling or treewidth-$\le 3$ property rather than an edge-density bound alone, since $e \le 3n - 6$ by itself only gives $5$-degeneracy.

## Three-Stage Roadmap to Settle `g2_three_degenerate`

1. Candidate peeling-measure screening via SAT: With the initial $4$-core probe complete through $m = 14$ (exact) and $m = 20$ (heuristic), the next computational step is to extend `scripts/stage0a_g2_sat.py` to test candidate peeling invariants directly—adding the clause that every vertex in $S$ extremal for a measure $\mu$ still has $\deg_S(v) \ge 4$. Candidate measures include minimum component multiplicity $|C|$ (in $a Z_k d$, $c_k$ has $|C| = 2$, the interior minimum), lexicographic pairs such as $(|C|, -\text{minDist}(C))$, maximum shift length of incident $2$-edges, and treewidth-$\le 3$ or $K_{2,2,2}$-minor avoidance.
2. Coupled four-entry quotient proof: By `realizable_iff_validColoring`, $G_2(M)$ depends only on the quotient word pair $(\bar{X}, \bar{Y})$ labelled by `compOf M p`. An edge $\{C_u, C_v\}$ at $(E, s)$ means the two length-$(m - s)$ factors $\bar{U}[s \dots m - 1]$ and $\bar{V}[0 \dots m - s - 1]$ differ only on pairs in $\{C_u, C_v\}$. A valid paper proof must use a coupled four-entry charging or shift-incompatibility argument to show that four distinct neighbours in $S$ force either a merge between two components or a fifth component to disagree on one of the four shifts.
3. Lean 4 formalization: Once a paper proof exists, formalizing it in `WordOverlapProofs/Pair/Hypergraph.lean` requires finite extremal selection over `S : List (Component M)`, quotient-word helper lemmas linking `G2Edge` directly to `compOf M` equality along shifts (reusing `WordOverlapProofs/FineWilf.lean` if periodicity enters), and the four-neighbour contradiction lemma. Proving `g2_three_degenerate` alone yields $\chi(G_2(M)) \le 4$; higher-arity $0$-shift clauses ($|e| \ge 3$) still remain to settle `pair_saturation_q4`.
