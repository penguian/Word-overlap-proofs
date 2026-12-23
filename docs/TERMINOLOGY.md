# Unified Terminology Standard

This document defines a single standard vocabulary for `paper/word_overlap_pair_saturation.tex`, repository documentation under `docs/`, and the Lean 4 library under `WordOverlapProofs/`. It reviews established usage in combinatorics on words and in vertex colourings of hypergraphs, separates false friends, and maps mathematical terms directly to active Lean 4 identifiers and their earlier names.

## 1. Purpose and Design Principles

The paper and the Lean 4 library drifted apart during simplification. The Lean 4 library now spans 31 files and 21,453 lines, including the root import file `WordOverlapProofs.lean` (30 lines) and 30 modules under `WordOverlapProofs/` (21,423 lines). All Lean 4 modules, the exploratory Python scripts under `scripts/*.py`, the working-draft paper, and active repository documentation conform to the unified vocabulary below (using Python `snake_case` equivalents such as `aligned_pos`, `pos_dist`, `self_overlap`, `cross_overlap`, and `delete_factor`).

Four principles govern every terminological choice in this standard:

1. Literature alignment: adopt established terms from combinatorics on words and hypergraph vertex-colouring theory whenever they match the exact mathematical semantics.
2. False-friend separation: never reuse an established term with altered semantics. This standard explicitly separates *masked word* from *partial word*, *disjunctive pair-clause* from *weak hyperedge*, and *forced conflict graph* from *2-section*.
3. Specification-base stability: keep the 4-file specification base (`Basic.lean`, `Pair/Defs.lean`, `Pair/HypergraphDefs.lean`, and `Pair/Hypergraph.lean`) compact and stable. Position names (`Pos`, `alignedPos`, `evalPos`) align with the standard vocabulary, while `Hypergraph` (`Pair/HypergraphDefs.lean`, `Pair/Hypergraph.lean`, `ValidHypergraphColoring`) remains the concise Lean convention for the mismatch constraint system $\mathcal{H}(M)$.
4. Retirement of historical jargon: phase out legacy development labels such as `Regime2`, `Visibility`, `Square`/`Rect`, `NoCrossF`, `SingleStarClose`, `dropSeg`, `a1b`/`a2b`, and out-of-order `R1`–`R5` tags, along with deleted mechanisms such as `TwoSidedMultiR1Splice`, `TriggerR4_CY_Ov`, and `single_star_normalize`.

## 2. Combinatorics on Words Terminology

Standard references in combinatorics on words establish a consistent core vocabulary for finite sequences, periodicity, and overlaps [Lothaire 2002]. Adopting that core keeps our notation readable to both mathematicians and formal-methods reviewers.

### 2.1 Words, Factors, and Periodicity

A *word* $w$ of *length* $|w| = m$ over a finite *alphabet* $[q] = \{0, 1, \dots, q - 1\}$ is a map $w : [m]_0 \to [q]$ indexed by the *position* set $[m]_0 = \{0, 1, \dots, m - 1\}$. Each value $w[i] \in [q]$ is a *letter* (or *symbol*). Inside vertex-colouring statements, letters serve as *colours*.

A contiguous slice $w[a \dots b)$ is a *factor* of $w$. When $a = 0$, the factor is a *prefix*; when $b = m$, it is a *suffix*. The *reversal* $w^R$ satisfies $w^R[i] = w[m - 1 - i]$ for every $i \in [m]_0$.

An integer $p \ge 1$ is a *period* of $w$ if $w[i + p] = w[i]$ whenever $i + p < m$ [Fine & Wilf 1965; Lothaire 2002]. A *border* of $w$ is a proper factor that is both a prefix and a suffix of $w$. Thus $w$ has a proper period $0 < p < m$ if and only if $w$ has a non-empty border of length $m - p$. A word with no non-empty proper border is *unbordered* (also called *bifix-free* in the literature [Lothaire 2002]).

### 2.2 Overlaps, Autocorrelations, and Pair Correlations

Given two words $u, v$ of length $m$ and a shift $s \in [m]_0$, the *overlap indicator* $\operatorname{overlapMatch}(u, v, s)$ records whether $u[s + j] = v[j]$ for all $0 \le j < m - s$ [Guibas & Odlyzko 1981b]. For a single word $w$, the binary *autocorrelation* vector $\operatorname{autocorr}(w) \in \{0, 1\}^m$ sets entry $s$ to $1$ precisely when $\operatorname{overlapMatch}(w, w, s) = 1$ [Guibas & Odlyzko 1981a; Halava, Harju & Ilie 2000]. Its $1$-positions form the *period set* of $w$ (under $0$-based indexing, $0$ always lies in the period set; under $1$-based indexing, $m$ does) [Rivals & Rahmann 2003; Rivals, Sweering & Wang 2025].

For two words $u$ and $v$, Guibas and Odlyzko [Guibas & Odlyzko 1981b] call the directed overlap vector from $u$ to $v$ the *correlation* of $u$ and $v$ (also studied in overlap-pair counting by [Rivals & Wang 2026]). For an ordered pair $(X, Y)$ of distinct length-$m$ words, assembling all four overlap vectors gives the $2 \times 2$ *correlation matrix* $M(X, Y)$ with entries $XX, XY, YX, YY$.

Quotienting realizable correlation matrices by word swap $V$ and simultaneous reversal $T$ yields *correlation classes* $[M] = \{M, M^T, M^V, M^{TV}\}$ under the Klein four-group [Leopardi 2008; Leopardi 2009; OEIS A152139; OEIS A152959]. The count $b(m, q)$ reaches *alphabet saturation* at threshold $q^*$ if $b(m, q) = b(m, q^*)$ for all $q \ge q^*$.

When $X$ and $Y$ have possibly unequal lengths $(m_X, m_Y)$, a signed integer shift $\delta \in \mathbb{Z}$ aligns position $i$ of $X$ with position $j$ of $Y$ whenever $i = j + \delta$. Agreement on all overlapping positions defines a *cross-overlap* at shift $\delta$ (excluding $\delta = 0$ when $m_X = m_Y$), with *overlap width* $w(\delta) = |\{i \in [m_X]_0 : 0 \le i - \delta < m_Y\}|$. Agreement at a positive shift $p \ge 1$ within a single word defines a *self-overlap*.

### 2.3 Partial Words versus Masked Words

In combinatorics on words, Berstel and Boasson [Berstel & Boasson 1999] introduced *partial words*, later developed systematically by Blanchet-Sadri [Blanchet-Sadri 2007]. A partial word over an alphabet $A$ is a sequence over $A \cup \{\diamond\}$, where $\diamond$ is a *hole* (or "do not know" symbol). Two partial words $u$ and $v$ of equal length are *compatible*, written $u \uparrow v$, when $u[i] = v[i]$ at every position where neither carries a hole.

The Lean 4 type `MaskedWord` (`Fin m → MaskedSym q`, formerly `PWord`) is *not* a Berstel–Boasson partial word. Its symbol alphabet $\mathcal{A}_q = \{*, ?, c_0, \dots, c_{q-1}\}$ contains two distinct special symbols with different matching rules:

1. A *hole* `?` (`MaskedSym.hole`, formerly `Sym.qmark`) marks an uncoloured non-target position that can be filled arbitrarily when projecting a partial colouring.
2. A *target symbol* `*` (`MaskedSym.target`, formerly `Sym.star`) marks a position belonging to the uncoloured component currently being extended. Under exact self-overlaps and cross-overlaps, `*` matches only `*`. Under a *blocking shift* for colour $c$, every aligned position in the overlap window is hole-free, `*` also pairs with $c$, and at least one aligned pair equals $\{*, c\}$.

Calling `MaskedWord` a partial word would mislead readers familiar with [Berstel & Boasson 1999] and [Blanchet-Sadri 2007]. This standard reserves *partial word* exclusively for the classical hole-compatibility sense. It uses *masked word* for `MaskedWord`, *hole* for `.hole` (`?`), and *target symbol* for `.target` (`*`) across both prose and the Lean 4 library.

### 2.4 Word Contractions and Factor Excision

During induction on $m_X + m_Y$, proof steps shorten one or both words while preserving the blocked-colour invariant. Deleting a contiguous factor $[a, a + q_0)$ and concatenating the prefix $[0, a)$ with the suffix $[a + q_0, m)$ is *factor excision*, replacing the informal label "segment drop" (`dropSeg`). When $a = 0$ and the deleted length equals a self-period $p$, the operation is a *prefix contraction*; when $a + p = m$, it is a *suffix contraction*.

## 3. Vertex Colourings of Hypergraphs Terminology

Hypergraph colouring theory provides standard definitions for set-system constraints, their associated graphs, and greedy elimination orderings [Berge 1989; Jensen & Toft 1994; Bujtás, Tuza & Voloshin 2015]. Mapping our constraint system onto that taxonomy clarifies both what matches classical theory and where exact distinctions matter.

### 3.1 Classical and Mixed Hypergraph Colourings

A *hypergraph* $H = (V, \mathcal{E})$ consists of a finite *vertex* set $V$ and a family $\mathcal{E}$ of subsets of $V$ called *hyperedges*. It is *$r$-uniform* if every hyperedge has size $r$. Following Erdős and Hajnal [Erdős & Hajnal 1966] and Berge [Berge 1989], a *weak (proper) vertex $k$-colouring* assigns each vertex a colour in $[k]$ so that no hyperedge of size at least $2$ is monochromatic. A hypergraph admitting a weak $2$-colouring has *Property B*.

By contrast, a *strong vertex $k$-colouring* requires all vertices inside each hyperedge to receive pairwise distinct colours. The *chromatic number* $\chi(H)$ is the least $k$ admitting a weak $k$-colouring. Berge's *2-section* (also called the *primal graph*) $[H]_2$ has vertex set $V$ and joins two distinct vertices by an edge whenever they belong to a common hyperedge of $H$ [Berge 1989].

Voloshin [Voloshin 2002] generalized weak colouring to a *mixed hypergraph* $\mathcal{H} = (V, \mathcal{C}, \mathcal{D})$ with two edge families [Bujtás, Tuza & Voloshin 2015]. Every *D-edge* $D \in \mathcal{D}$ requires at least two distinct colours among its vertices. Every *C-edge* $C \in \mathcal{C}$ requires at least two vertices to share a common colour.

### 3.2 Classification of the Correlation Constraint System $\mathcal{H}(M)$

The correlation constraint system $\mathcal{H}(M)$ does not fit a plain weak hypergraph or even a Voloshin mixed hypergraph verbatim, for two reasons:

1. Exact $1$-bit equalities versus C-edges: each $1$-bit $M_E(s) = 1$ forces $c(u) = c(v)$ for every aligned pair $(u, v)$. That requirement is stronger than a Voloshin C-edge on sets of size at least $3$, though it agrees with a size-$2$ C-edge. Taking connected components of the *equality graph* $E_1(M) = (\Sigma_m, \leftrightarrow_1)$ contracts all forced equalities into the *equality-component vertex set* $V(M) = \Sigma_m / {\sim_M}$.
2. Disjunctive pair-clauses versus D-edges: each $0$-bit $M_E(s) = 0$ induces a *disjunctive pair-clause* $D(E, s) \subseteq \binom{V(M)}{2}$ of disagreeing component pairs. A colouring satisfies $D(E, s)$ when at least one pair $\{A, B\} \in D(E, s)$ receives distinct colours. Whenever $D(E, s)$ is connected as a graph on its vertex support $U(E, s) = \bigcup D(E, s)$, this condition coincides with a weak hyperedge (D-edge) on $U(E, s)$. When $D(E, s)$ is disconnected—as for $X = 01$ and $Y = 23$ at $(XY, 0)$—the clause is strictly stronger than forbidding monochromaticity on $U(E, s)$.

Retaining only singleton clauses $|D(E, s)| = 1$ yields a simple undirected graph, the *forced conflict graph* $G_2(M)$, whose links are *edges* (never "2-edges"). Every valid colouring of $\mathcal{H}(M)$ properly colours $G_2(M)$, so $\chi(G_2(M)) \le \chi(\mathcal{H}(M))$. Notice that $G_2(M)$ is generally a strict subgraph of the $2$-section $[\mathcal{H}(M)]_2$, because multi-pair clauses need not force pairwise non-equality between their vertices.

In the Lean 4 library, the modules `Pair/HypergraphDefs.lean` and `Pair/Hypergraph.lean` and the predicate `ValidHypergraphColoring` keep the concise `Hypergraph` naming convention, reflecting that every connected clause $D(E, s)$ is a weak hyperedge on its support. Prose and docstrings describe $\mathcal{H}(M)$ precisely as a *mismatch constraint system* with *disjunctive pair-clauses* and call $G_2(M)$ (`G2Edge`) its *forced conflict graph*, avoiding "2-edge" and Berge's $2$-section.

### 3.3 Degeneracy, Greedy Colouring, and Extremal Graphs

A graph $G$ is *$k$-degenerate* if every non-empty induced subgraph contains a vertex of degree at most $k$ [Lick & White 1970]. Equivalently, $G$ admits a *degeneracy ordering* (or *greedy elimination ordering*) in which each vertex has at most $k$ earlier neighbours, implying $\chi(G) \le k + 1$ [Szekeres & Wilf 1968] and *$(k + 1)$-choosability* (list $(k + 1)$-colourability, surveyed in [Alon 1993]). The *$k$-core* of $G$ is its maximal induced subgraph of minimum degree at least $k$ [Seidman 1983], so $G$ is $k$-degenerate precisely when its $(k + 1)$-core is empty.

In structural graph theory, a vertex is *simplicial* if its neighbourhood induces a clique [Dirac 1961]. A graph is *chordal* if and only if every non-empty induced subgraph has a simplicial vertex [Dirac 1961; Rose 1970]. A *$k$-tree* is a maximal $k$-degenerate chordal graph built from $K_{k+1}$ by repeatedly attaching a vertex to a $k$-clique; a $3$-tree on $n \ge 3$ vertices has exactly $3n - 6$ edges [Beineke & Pippert 1969]. The recursively defined *Zimin words* $Z_1 = b$, $Z_k = Z_{k-1} c_k Z_{k-1}$ ($k \ge 2$) [Zimin 1984] yield pairs $(a Z_k, Z_k d)$ ($k \ge 2$, length $m = 2^k$) whose forced conflict graphs $G_2(M)$ are $3$-trees, showing that $3$-degeneracy is tight.

In this proof, ordering equality components by non-decreasing *component boundary distance* $\minDist(C)$ supplies a single greedy colouring ordering. At each step, at most three earlier colours are blocked even across multi-pair disjunctive clauses. That single bound proves $3$-degeneracy (and hence $4$-choosability) of $G_2(M)$ and backtrack-free greedy $4$-colourability of $\mathcal{H}(M)$.

## 4. Unified Standard for Paper and Lean 4 Code

The five tables below map standard prose terms and mathematical symbols to the active Lean 4 identifiers and their earlier names. Table 4.1 documents the 4-file specification base (541 lines), where position names (`Pos`, `alignedPos`, `evalPos`) match the standard vocabulary and the concise `Hypergraph` convention is retained for $\mathcal{H}(M)$. Tables 4.2–4.5 record the active Lean 4 identifiers across all other proof modules.

### Table 4.1: Specification Base

| Standard prose term | Symbol | Previous Lean identifier | Active Lean identifier | Module |
| :--- | :--- | :--- | :--- | :--- |
| word | $w \in [q]^m$ | `Word` | `Word` | `Basic.lean` |
| boolean correlation vector | $v \in \{0, 1\}^m$ | `BoolVec` | `BoolVec` | `Basic.lean` |
| overlap indicator | $\operatorname{overlapMatch}(u, v, s)$ | `overlapMatch` | `overlapMatch` | `Basic.lean` |
| matrix entry selector | $E \in \{XX, XY, YX, YY\}$ | `Entry` | `Entry` | `Pair/Defs.lean` |
| correlation matrix | $M(X, Y)$ | `CorrMatrix`, `corrMatrixOf` | `CorrMatrix`, `corrMatrixOf` | `Pair/Defs.lean` |
| $q$-realizable matrix | $M$ realizable over $[q]$ | `Realizable` | `Realizable` | `Pair/Defs.lean` |
| correlation class | $[M] = \{M, M^T, M^V, M^{TV}\}$ | `SameCorrClass` | `SameCorrClass` | `Pair/Defs.lean` |
| position (in $\Sigma_m$) | $p \in \{x_i\} \sqcup \{y_i\}$ | `Slot` | `Pos` | `Pair/HypergraphDefs.lean` |
| aligned position pair | $\operatorname{aligned}(E, s, j)$ | `alignedSlots` | `alignedPos` | `Pair/HypergraphDefs.lean` |
| $1$-bit equality step | $p \leftrightarrow_1 q$ | `OneBitStep` | `OneBitStep` | `Pair/HypergraphDefs.lean` |
| equality-component relation | $p \sim_M q$ | `SameComp` | `SameComp` | `Pair/HypergraphDefs.lean` |
| equality component | $C \in V(M) = \Sigma_m / {\sim_M}$ | `Component`, `compOf` | `Component`, `compOf` | `Pair/HypergraphDefs.lean` |
| position evaluation | $X[i]$ or $Y[i]$ | `evalSlot` | `evalPos` | `Pair/HypergraphDefs.lean` |
| valid $k$-colouring of $\mathcal{H}(M)$ | $c : V(M) \to [k]$ valid | `ValidHypergraphColoring` | `ValidHypergraphColoring` | `Pair/HypergraphDefs.lean` |
| edge of forced conflict graph | $\{C_1, C_2\} \in E(G_2(M))$ | `G2Edge` | `G2Edge` | `Pair/HypergraphDefs.lean` |
| $3$-degeneracy theorem | $G_2(M)$ is $3$-degenerate | `g2_three_degenerate` | `g2_three_degenerate` | `Pair/Hypergraph.lean` |
| $q = 4$ saturation theorem | $b(m, q) = b(m, 4)$ | `pair_saturation_q4` | `pair_saturation_q4` | `Pair/Hypergraph.lean` |

### Table 4.2: Single-Word, Periodicity, and Boundary-Distance Layer

| Standard prose term | Symbol | Previous Lean identifier | Active Lean identifier |
| :--- | :--- | :--- | :--- |
| period | $p \ge 1$ | `HasPeriod` | `HasPeriod` |
| autocorrelation vector | $\operatorname{autocorr}(w)$ | `autocorrOf` | `autocorrOf` |
| $q$-realizable autocorrelation | $v$ realizable over $[q]$ | `RealizableAC` | `RealizableAC` |
| single-word equality component | $C \in [m]_0 / {\sim_v}$ | `Comp1`, `compOf1` | `Comp1`, `compOf1` |
| canonical quotient word | $\bar{w}$ | `quotWord` | `quotWord` |
| edge of single-word $G_2(v)$ | $\{C_1, C_2\} \in E(G_2(v))$ | `G2Edge1` | `G2Edge1` |
| position boundary distance | $\operatorname{posDist}(m, i)$ | `slotDist`, `slotDist2`, `slotPosDist`, `vslotDist2` | `posDist`, `posDist2`, `pairPosDist` |
| component boundary distance | $\minDist(C)$ | `minDistLeComp`, `compMinDist` | `minDistLeComp`, `compMinDist` |
| valid partial $4$-colouring | partial $c$ on $V(M)$ | `ValidPartialColoring` | `ValidPartialColoring` |

### Table 4.3: Masked Words, Overlaps, Boundary Shells, and Blocking Shifts

| Standard prose term | Symbol | Previous Lean identifier | Active Lean identifier |
| :--- | :--- | :--- | :--- |
| masked symbol | $a \in \{*, ?, c_0, \dots, c_{q-1}\}$ | `Sym` (`.star`, `.qmark`, `.col`) | `MaskedSym` (`.target`, `.hole`, `.col`) |
| masked word | $w : [m]_0 \to \mathcal{A}_q$ | `PWord` | `MaskedWord` |
| pair position | $u \in [m_X]_0 \sqcup [m_Y]_0$ | `VSlot` | `PairPos` |
| minimum target boundary distance | $d^*$ | `HasMinStarDist1`, `HasMinStarDist2` | `HasMinTargetDist1`, `HasMinTargetDist` |
| self-overlap | period $p \ge 1$ of masked word | `FullMatch1` | `SelfOverlap` |
| cross-overlap | exact match at shift $\delta \in \mathbb{Z}$ | `FullMatchCross` | `CrossOverlap` |
| overlap width | $w(\delta)$ | `crossWidth` | `overlapWidth` |
| overlap-equivalence edge | aligned pair from overlap | `FullMatchEdge` | `OverlapEdge` |
| soft cross-overlap / edge / path | relaxed overlap transfer | `SoftFullMatchCross`, `SoftEdge`, `SoftPath` | `SoftCrossOverlap`, `SoftOverlapEdge`, `SoftOverlapPath` |
| target connectivity | all $*$-positions connected | `StarConn`, `StarConn1` | `TargetConn`, `TargetConn1` |
| same-symbol path | path preserving symbol $a$ | `SymPath1`, `ColorConn1` | `SameSymPath`, `ColorConn1` |
| boundary shell reachability | path to non-hole in $B(d^*)$ | `Reach1`, `Reach2`, `SoftReach2` | `ShellReach1`, `ShellReach2`, `SoftShellReach2` |
| blocking shift | self- or cross-blocking shift | `Blocks1`, `BlocksCross`, `Blocks2` | `SelfBlocks`, `CrossBlocks`, `Blocks` |
| universal blocking transfer | 1-colour prefix–suffix lift | `universal_blocks2_transfer`, `blocks1_prefix_transfer` | `universal_blocks_transfer`, `selfBlocks_prefix_transfer` |
| left / right position span | distance to left / right end | `leftLen`, `rightLen` | `leftSpan`, `rightSpan` |
| four distinct blocked colours | $c_0, c_1, c_2, c_3$ distinct & blocked | unbundled `h01..h23`, `hb0..hb3` | `Distinct4`, `Blocked4` |
| prefix / suffix / index helpers | take prefix, drop prefix, value eq. | `r1X'`, `r3X'`, `r4Y'`, `r3Y'` | `MaskedWord.takePrefix`, `MaskedWord.dropPrefix`, `MaskedWord.eq_of_val_eq` |
| short-shell closure | $m_X, m_Y \le 2d^* + 2$ | `two_word_ccenter_at_most_three`, `ccenter_*` | `two_word_shortShell_at_most_three`, `shortShell_*` |

### Table 4.4: Proof Branches, Contractions, and $1{+}1$ Base Case

| Standard prose term | Previous Lean identifier | Active Lean identifier |
| :--- | :--- | :--- |
| equal-length blocked-colour bound | `SquareRegime2BoundAt`, `SquareRegime2Bound` | `EqLenBlockedBoundAt`, `EqLenBlockedBound` |
| arbitrary-length two-sided invariant | `RectTwoSidedInv`, `SoftRectInv` | `TwoSidedInv`, `SoftTwoSidedInv` |
| one-sided invariant | `RectSingleStarInv` | `OneSidedInv` |
| short-$Y$ invariant ($m_Y \le m_X$) | `ShortYInv` | `ShortYInv` |
| two-prefix reachability | `ReachTwo` | `TwoPrefixReach` |
| multi-target pair ($|S| \ge 3$) | `ThreeStars` | `MultiTarget` |
| $1{+}1$ pair ($|S_X| = |S_Y| = 1$) | `TwoSided11Pair` | `TwoSided11Pair` |
| factor excision | `dropSeg`, `dropSegX_contract` | `deleteFactor`, `deleteFactorX_contract` |
| five-way multi-target trigger | `rect_multi_star_trigger` | `multi_target_trigger` |
| 1. self-period prefix contraction | `TriggerR1_CX` | `SelfPeriodPrefixTrigger` |
| 2. embedded cross-shift excision | `TriggerR2_EmbSplice` | `EmbeddedCrossTrigger` |
| 3. straddling cross-shift excision | `TriggerR5_StraddlePref` | `StraddlingCrossTrigger` |
| 4. overhanging double-shift contraction | `TriggerR3_C2` | `DoubleShiftTrigger` |
| 5. simultaneous-period contraction | `TriggerR4_SimSplice` | `SimultaneousPeriodTrigger` |
| $1{+}1$ normalization (private) | `Rect11Norm` | `Pair11Norm` |
| $1{+}1$ displacement blocking (private) | `RectBlocksDisp11` | `BlocksDisp11` |
| $1{+}1$ core window (private) | `VcoreWin` | `CoreWindow` |
| $1{+}1$ three-position displacement (private) | `Slot211`, `ThreeSlotDisp` | `ThreePosDisp` |
| arbitrary-length $1{+}1$ impossibility | `rect_two_sided_11_false` | `two_sided_11_false` |

### Table 4.5: Module Naming Map

| Layer | Previous module path | Active module path | Status |
| :--- | :--- | :--- | :--- |
| Specification base | `Basic.lean`, `Pair/Defs.lean`, `Pair/HypergraphDefs.lean`, `Pair/Hypergraph.lean` | (unchanged) | Stable |
| Single-word | `FineWilf.lean`, `SingleWord.lean`, `SingleWordG2.lean` | (unchanged) | Stable |
| Masked words and self-push | `Pair/VisibilityDefs.lean`, `Pair/OneWord2HMin.lean` | `Pair/MaskedWordDefs.lean`, `Pair/SelfPush.lean` | Renamed |
| Shell closures and bridge | `Pair/VisibilityHorizon.lean`, `Pair/VisibilityBridge.lean` | `Pair/ShellClosure.lean`, `Pair/ShellBridge.lean` | Renamed |
| No wide cross and overlap bounds | `Pair/NoCrossF.lean`, `Pair/CrossOverlap.lean` | `Pair/NoWideCross.lean`, `Pair/OverlapBounds.lean` | Renamed |
| Modular cycle helpers | `Pair/SingleStarClose.lean` | `Pair/ModularCycle.lean` | Renamed |
| Factor excision (incl. R2/R5) | `Pair/SegmentTransfer.lean`, `Pair/TwoSidedMultiR2.lean`, `Pair/TwoSidedMultiR5.lean` | `Pair/FactorExcision.lean` | Consolidated |
| Border projection and blocking | `Pair/BorderProj.lean`, `Pair/BlocksTransfer.lean` | (unchanged) | Clean |
| One-sided branch | `Pair/OneSidedReduce.lean`, `Pair/OneSidedClose.lean`, `Pair/OneSidedMain.lean` | (unchanged) | Clean |
| Multi-target contractions | `Pair/TwoSidedMultiDefs.lean`, `Pair/TwoSidedMulti.lean`, `Pair/TwoSidedMultiR1.lean`, `Pair/TwoSidedMultiR3.lean` | `Pair/MultiTargetDefs.lean`, `Pair/MultiTarget.lean`, `Pair/MultiTargetSelfPeriod.lean`, `Pair/MultiTargetDoubleShift.lean` | Renamed |
| $1{+}1$ base case and main | `Pair/TwoSidedPair11Rect.lean`, `Pair/TwoSidedMain.lean` | `Pair/TwoSidedPair11.lean`, `Pair/TwoSidedMain.lean` | Renamed / stable |

## 5. Deprecated and Avoided Terms

The table below records legacy, misleading, or deleted terms that prose and new code must stop using.

| Deprecated or avoided term | Reason | Standard replacement |
| :--- | :--- | :--- |
| partial word (for `MaskedWord`, formerly `PWord`) | Clashes with Berstel–Boasson hole compatibility [Berstel & Boasson 1999] | masked word (`MaskedWord`) |
| 2-edge (for edge of $G_2(M)$) | Calls a simple graph edge by a hypergraph term | edge of the forced conflict graph $G_2(M)$ |
| 2-section (for $G_2(M)$) | Confuses singleton clauses with Berge's primal graph $[H]_2$ | forced conflict graph $G_2(M)$ |
| weak hypergraph / hyperedge (for $\mathcal{H}(M)$ or $D(E, s)$ in prose) | Disconnected pair-clauses are strictly stronger than weak hyperedges | mismatch constraint system $\mathcal{H}(M)$ / disjunctive pair-clause $D(E, s)$ (`Pair/Hypergraph*.lean` and `ValidHypergraphColoring` retained as Lean shorthand) |
| slot (`Slot`, `alignedSlots`, `evalSlot`, `slotPosDist`, `ThreeSlotDisp`) | Informal placeholder label drifting from combinatorics on words | position (`Pos`, `alignedPos`, `evalPos`, `posDist2`, `ThreePosDisp`) |
| rectangular / square (for word lengths) | Informal matrix analogy; words have lengths, not sides | arbitrary-length / equal-length word pair |
| visibility horizon | Legacy development metaphor obscuring the geometry | boundary shell $B(d^*)$ / shell closure |
| Regime 2 | Internal branch number from early search notes | blocked-colour bound / $d^* \ge 1, m \ge 2d^* + 3$ |
| star / qmark (in prose) | Code shorthand obscuring semantic role | target symbol (`*`) / hole (`?`) |
| segment drop (`dropSeg`) | Ad hoc phrasing | factor excision (`deleteFactor`) |
| simultaneous splice (`TwoSidedMultiR1Splice`) | Deleted module and proof step; replaced by universal blocking transfer | universal blocking transfer (`universal_blocks_transfer`) |
| `TriggerR4_CY_Ov` | Deleted trigger; replaced by `SelfPeriodPrefixTrigger Y X dstar` | swapped self-period prefix contraction |
| `single_star_normalize` | Deleted with `SingleStar.lean`; subsumed by `ShortYInv` | short-$Y$ normalization (`ShortYInv`) |
| `SemanticSingleWordG2.lean`, `slotDist1` | Deleted abandoned stub module | `SingleWordG2.lean`, `posDist` |

## 6. References

[Alon 1993] Alon, N. (1993). Restricted colorings of graphs. In *Surveys in Combinatorics, 1993*, Cambridge University Press, 1–34. [https://doi.org/10.1017/cbo9780511662089.002](https://doi.org/10.1017/cbo9780511662089.002)

[Beineke & Pippert 1969] Beineke, L. W., & Pippert, R. E. (1969). The number of labeled $k$-dimensional trees. *Journal of Combinatorial Theory*, 6(2), 200–205. [https://doi.org/10.1016/s0021-9800(69)80120-1](https://doi.org/10.1016/s0021-9800%2869%2980120-1)

[Berge 1989] Berge, C. (1989). *Hypergraphs: Combinatorics of Finite Sets*. North-Holland Mathematical Library, Elsevier. ISBN 978-0-444-87489-4.

[Berstel & Boasson 1999] Berstel, J., & Boasson, L. (1999). Partial words and a theorem of Fine and Wilf. *Theoretical Computer Science*, 218(1), 135–141. [https://doi.org/10.1016/s0304-3975(98)00255-2](https://doi.org/10.1016/s0304-3975%2898%2900255-2)

[Blanchet-Sadri 2007] Blanchet-Sadri, F. (2007). *Algorithmic Combinatorics on Partial Words*. Chapman & Hall/CRC. [https://doi.org/10.1201/9781420060935](https://doi.org/10.1201/9781420060935)

[Bujtás, Tuza & Voloshin 2015] Bujtás, C., Tuza, Z., & Voloshin, V. I. (2015). Hypergraph colouring. In *Topics in Chromatic Graph Theory*, Cambridge University Press, 230–254. [https://doi.org/10.1017/cbo9781139519793.014](https://doi.org/10.1017/cbo9781139519793.014)

[Dirac 1961] Dirac, G. A. (1961). On rigid circuit graphs. *Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg*, 25(1–2), 71–76. [https://doi.org/10.1007/bf02992776](https://doi.org/10.1007/bf02992776)

[Erdős & Hajnal 1966] Erdős, P., & Hajnal, A. (1966). On chromatic number of graphs and set-systems. *Acta Mathematica Academiae Scientiarum Hungaricae*, 17(1–2), 61–99. [https://doi.org/10.1007/bf02020444](https://doi.org/10.1007/bf02020444)

[Fine & Wilf 1965] Fine, N. J., & Wilf, H. S. (1965). Uniqueness theorems for periodic functions. *Proceedings of the American Mathematical Society*, 16(1), 109–114. [https://doi.org/10.1090/s0002-9939-1965-0174934-9](https://doi.org/10.1090/s0002-9939-1965-0174934-9)

[Guibas & Odlyzko 1981a] Guibas, L. J., & Odlyzko, A. M. (1981). Periods in strings. *Journal of Combinatorial Theory, Series A*, 30(1), 19–42. [https://doi.org/10.1016/0097-3165(81)90038-8](https://doi.org/10.1016/0097-3165%2881%2990038-8)

[Guibas & Odlyzko 1981b] Guibas, L. J., & Odlyzko, A. M. (1981). String overlaps, pattern matching, and nontransitive games. *Journal of Combinatorial Theory, Series A*, 30(2), 183–208. [https://doi.org/10.1016/0097-3165(81)90005-4](https://doi.org/10.1016/0097-3165%2881%2990005-4)

[Halava, Harju & Ilie 2000] Halava, V., Harju, T., & Ilie, L. (2000). Periods and Binary Words. *Journal of Combinatorial Theory, Series A*, 89(2), 298–303. [https://doi.org/10.1006/jcta.1999.3014](https://doi.org/10.1006/jcta.1999.3014)

[Jensen & Toft 1994] Jensen, T. R., & Toft, B. (1994). *Graph Coloring Problems*. Wiley. [https://doi.org/10.1002/9781118032497](https://doi.org/10.1002/9781118032497)

[Leopardi 2008] Leopardi, P. (2008). *Accurate computation of the variance of the number of missing words in a random string*. Presentation, 4th International Conference on Combinatorial Mathematics and Combinatorial Computing (4ICC), Auckland, New Zealand, Zenodo. [https://doi.org/10.5281/zenodo.24971974](https://doi.org/10.5281/zenodo.24971974)

[Leopardi 2009] Leopardi, P. (2009). Testing the Tests: Using Random Number Generators to Improve Empirical Tests. In *Monte Carlo and Quasi-Monte Carlo Methods 2008*, Springer Berlin Heidelberg, 501–512. [https://doi.org/10.1007/978-3-642-04107-5_32](https://doi.org/10.1007/978-3-642-04107-5_32)

[Lick & White 1970] Lick, D. R., & White, A. T. (1970). $k$-Degenerate graphs. *Canadian Journal of Mathematics*, 22(5), 1082–1096. [https://doi.org/10.4153/cjm-1970-125-1](https://doi.org/10.4153/cjm-1970-125-1)

[Lothaire 2002] Lothaire, M. (2002). *Algebraic Combinatorics on Words*. Cambridge University Press. [https://doi.org/10.1017/cbo9781107326019](https://doi.org/10.1017/cbo9781107326019)

[OEIS A152139] Leopardi, P. (2008). Sequence A152139: Correlation classes of pairs of different words. *The On-Line Encyclopedia of Integer Sequences*. [https://oeis.org/A152139](https://oeis.org/A152139)

[OEIS A152959] Leopardi, P. (2008). Sequence A152959: Number of correlation classes for pairs of different words in an alphabet of size 4. *The On-Line Encyclopedia of Integer Sequences*. [https://oeis.org/A152959](https://oeis.org/A152959)

[Rivals & Rahmann 2003] Rivals, E., & Rahmann, S. (2003). Combinatorics of periods in strings. *Journal of Combinatorial Theory, Series A*, 104(1), 95–113. [https://doi.org/10.1016/s0097-3165(03)00123-7](https://doi.org/10.1016/s0097-3165%2803%2900123-7)

[Rivals, Sweering & Wang 2025] Rivals, E., Sweering, M., & Wang, P. (2025). Convergence of the number of period sets in strings. *Algorithmica*, 87(5), 690–711. [https://doi.org/10.1007/s00453-025-01295-y](https://doi.org/10.1007/s00453-025-01295-y)

[Rivals & Wang 2026] Rivals, E., & Wang, P. (2026). Counting overlapping pairs of words. In *Computing and Combinatorics*, Lecture Notes in Computer Science, Springer Nature Singapore, 381–395. [https://doi.org/10.1007/978-981-95-0218-9_28](https://doi.org/10.1007/978-981-95-0218-9_28)

[Rose 1970] Rose, D. J. (1970). Triangulated graphs and the elimination process. *Journal of Mathematical Analysis and Applications*, 32(3), 597–609. [https://doi.org/10.1016/0022-247x(70)90282-9](https://doi.org/10.1016/0022-247x%2870%2990282-9)

[Seidman 1983] Seidman, S. B. (1983). Network structure and minimum degree. *Social Networks*, 5(3), 269–287. [https://doi.org/10.1016/0378-8733(83)90028-x](https://doi.org/10.1016/0378-8733%2883%2990028-x)

[Szekeres & Wilf 1968] Szekeres, G., & Wilf, H. S. (1968). An inequality for the chromatic number of a graph. *Journal of Combinatorial Theory*, 4(1), 1–3. [https://doi.org/10.1016/s0021-9800(68)80081-x](https://doi.org/10.1016/s0021-9800%2868%2980081-x)

[Voloshin 2002] Voloshin, V. I. (2002). *Coloring Mixed Hypergraphs: Theory, Algorithms and Applications*. Fields Institute Monographs 17, American Mathematical Society. [https://doi.org/10.1090/fim/017](https://doi.org/10.1090/fim/017)

[Zimin 1984] Zimin, A. I. (1984). Blocking sets of terms. *Mathematics of the USSR-Sbornik*, 47(2), 353–364. [https://doi.org/10.1070/sm1984v047n02abeh002647](https://doi.org/10.1070/sm1984v047n02abeh002647)
