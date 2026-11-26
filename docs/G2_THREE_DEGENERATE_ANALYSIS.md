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

## Stage 0 and Phase 1 Computational Verification

Stage 0 and Phase 1 checks now confirm `g2_three_degenerate` well past the OEIS A152959 all-$q$ horizon ($m = 10$), prove that every $3$-core through $m = 11$ is chordal ($3$-tree), and isolate the subset-free local bound of `M2_strong`:

* Exact SAT $4$-core search (`scripts/stage0a_g2_sat.py` using PySAT `Cadical195` over all realizable matrices via `realizable_iff_validColoring` with $\{I, T, V, TV\}$ symmetry breaking): Returns `UNSAT` across all alphabet sizes $q$ for every $m \in [4, 16]$. Single-process runs prove $m = 4 \dots 14$ (`0.003s` at $m = 4$ up to `35.85s` at $m = 14$), and $8$-worker parallel cube-and-conquer (`--jobs 8 --cube-bits 5`) proves $m = 15$ (`35,928` variables, `232,482` clauses, `78.41s`) and $m = 16$ (`42,926` variables, `281,804` clauses, `163.95s`).
* Heuristic $16$-thread search (`scripts/stage0c_search.c`, $5.0\text{s}$ per length across $m = 11 \dots 20$): Evaluates $186{,}096{,}064$ word pairs (`42.0M` at $m = 11$ down to `9.8M` at $m = 20$) with `max_degen = 3` and `max_4core = 0` at every length. Every densest $3$-core hits $(n, e) \in \{(4, 6), (5, 9), (6, 12)\}$ with $e - (3n - 6) = 0$.
* Subset-free local equivalence of `M2_strong` (`scripts/stage1_sat_m2_checks.py` and `scripts/stage0_peeling_sat.py`): Quantifying `M2_strong` over all vertex subsets $S \subseteq V(G_2(M))$ is strictly equivalent to the subset-free local bound $\forall C \in V(G_2(M)),\ |\{N \in N_{G_2}(C) : \operatorname{minDist}(N) \le \operatorname{minDist}(C)\}| \le 3$. While `M1` (`min_mult`) fails at $m = 8$ and `M3`/`M3_strong` fail at $m = 13$, exact SAT returns `UNSAT` for `M2_strong` across all $q$ for every $m \le 15$ (`m = 5..13` in `stage0_peeling_sat.py`, `m = 6..10` in `0.14s`–`3.80s`, `m = 14` in `68.39s`, and `m = 15` in `114.34s` via $6$-worker cube-and-conquer). Heuristically, `scripts/stage1_m2_greedy_probe.c` finds zero `M2_strong` violations (`max_M2 = 3`) across $4{,}333{,}653$ exhaustive all-$q$ pairs ($m = 2 \dots 6$) and $52{,}277{,}248$ heuristic pairs ($m = 14 \dots 24$).
* Exact `M2_simplicial` SAT check and witness analysis (`scripts/stage1_sat_m2_checks.py` and `scripts/stage0_tight_peel_analysis.py`): All `20` distinct tight $3$-core classes under $\{I, T, V, TV\}$ symmetry for $m = 5 \dots 9$ (`0` at $m = 5$, `2` at $m = 6$, `2` at $m = 7$, `7` at $m = 8$, `9` at $m = 9$) have exact degree $3$ and are *simplicial* (`20/20`: their three neighbours form a $K_3$ triangle). Exact SAT (`Glucose42`) returns `UNSAT` for `M2_simplicial` across all $q$ for every $m \in [6, 11]$ (`0.15s` at $m = 6$ to `10.35s` at $m = 11$), and `scripts/stage1_m2_greedy_probe.c` finds `non_simp = 0` across $m = 14 \dots 24$.
* Single-word $G_2(v)$ warm-up (`scripts/stage1_single_word_g2.py`, $m = 2 \dots 16$, all $q$ via binary words): Every realizable single-word $2$-edge graph $G_2(v)$ has `max_degen = 1` (a forest) and satisfies the $1$-word `M2_strong` inequality (`max_M2_deg = 1`, zero counterexamples across $m = 2 \dots 16$ in `0.05s` total).
* Structural implication: Every $3$-core through $m = 11$ is a chordal $3$-tree ($K_{2,2,2}$ and $K_{3,3}$ cannot occur), and `M2_strong` reduces `g2_three_degenerate` completely to the local inequality $|\{N \in N_{G_2}(C) : \operatorname{minDist}(N) \le \operatorname{minDist}(C)\}| \le 3$.

## Three-Stage Roadmap to Settle `g2_three_degenerate`

1. Single-word Rosetta Stone and UNSAT-core inspection: Prove the $1$-word `M2_strong` bound ($\deg_{\le \operatorname{minDist}(C)}(C) \le 1$ in $G_2(v)$) using `WordOverlapProofs/FineWilf.lean`, and extract minimal SAT resolution UNSAT cores for fixed 4-neighbour shift templates of $2$-word `M2_strong` at $m = 6 \dots 8$.
2. Coupled four-entry quotient proof of `M2_strong`: By `realizable_iff_validColoring`, $G_2(M)$ depends only on the quotient word pair $(\bar{X}, \bar{Y})$ labelled by `compOf M p`. Prove the subset-free local bound $|\{N \in N_{G_2}(C) : \operatorname{minDist}(N) \le \operatorname{minDist}(C)\}| \le 3$ via almost-periodicity (Fine–Wilf with mismatches), showing that four $G_2$-neighbours with $\operatorname{minDist}(N) \le \operatorname{minDist}(C)$ force either a component merge or a fifth disagreeing component.
3. Lean 4 formalization: Once the local bound is proved on paper, formalizing it in `WordOverlapProofs/Pair/Hypergraph.lean` immediately proves `g2_three_degenerate` by picking any `minDist`-maximal element of `S : List (Component M)`. Reverse-`M2` greedy $4$-colouring closure over higher-arity $0$-shift clauses (`|e| >= 3`) then settles `pair_saturation_q4`.
