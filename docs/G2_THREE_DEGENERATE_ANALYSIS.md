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

## Three-Stage Roadmap to Settle `g2_three_degenerate`

1. SAT/CSP probe for 4-cores and candidate peeling measures: A counterexample to `g2_three_degenerate` is a realizable matrix $M$ whose $G_2(M)$ contains a $4$-core (an induced subgraph of minimum degree at least $4$, forcing at least $5$ components and $10$ edges). Encoding "$1$-bit quotient $(\bar{X}, \bar{Y})$ has a $4$-core in $G_2(M)$" in Z3 or PySAT for $m = 8 \dots 16$ would either exhibit a counterexample quickly or reinforce the conjecture. At the same time, computational probes can test alternative peeling measures on dense $G_2(M)$ instances, such as minimum component multiplicity $|C|$ (in $a Z_k d$, $c_k$ has $|C| = 2$, the interior minimum), maximum shift length of incident $2$-edges, or $K_5$ / $K_{3,3}$ minor avoidance.
2. Coupled four-entry quotient proof: By `realizable_iff_validColoring`, $G_2(M)$ depends only on the quotient word pair $(\bar{X}, \bar{Y})$ labelled by `compOf M p`. An edge $\{C_u, C_v\}$ at $(E, s)$ means the two length-$(m - s)$ factors $\bar{U}[s \dots m - 1]$ and $\bar{V}[0 \dots m - s - 1]$ differ only on pairs in $\{C_u, C_v\}$. A valid paper proof must use a coupled four-entry charging or shift-incompatibility argument to show that four distinct neighbours in $S$ force either a merge between two components or a fifth component to disagree on one of the four shifts.
3. Lean 4 formalization: Once a paper proof exists, formalizing it in `WordOverlapProofs/Pair/Hypergraph.lean` requires finite extremal selection over `S : List (Component M)`, quotient-word helper lemmas linking `G2Edge` directly to `compOf M` equality along shifts (reusing `WordOverlapProofs/FineWilf.lean` if periodicity enters), and the four-neighbour contradiction lemma. Proving `g2_three_degenerate` alone yields $\chi(G_2(M)) \le 4$; higher-arity $0$-shift clauses ($|e| \ge 3$) still remain to settle `pair_saturation_q4`.
