/-
  Pair-Correlation Saturation Benchmark (OEIS A152139 / A152959).
  Zero external dependencies (Lean 4 core only).

  Contains:
    - Definitions of 2x2 word correlation matrices M(X, Y), realizability over
      alphabet size q, and the Rahmann–Rivals 4-element symmetry group {I, T, V, TV}.
    - Kernel-checked (`by decide`) extremal witnesses for B(m, 4) \ B(m, 3) at
      m = 4, m = 6 (both classes), and m = 7 (both classes).
    - The 1-bit equality equivalence relation `SameComp`, quotient `Component M`,
      hypergraph realizability `ValidHypergraphColoring`, and 2-edge subgraph `G2Edge`.
    - Open proof targets (`sorry`): `realizable_iff_validColoring`,
      `g2_three_degenerate`, and `pair_saturation_q4` (Leopardi's conjecture).
-/

namespace PairCorrelation

/-- A word of length `m` over an alphabet of size `q`. -/
abbrev Word (m q : Nat) := Fin m → Fin q

/-- The four entries of a 2x2 correlation matrix. -/
inductive Entry where
  | XX | XY | YX | YY
  deriving DecidableEq, Repr

/-- A 2x2 binary correlation matrix of length `m`. -/
structure CorrMatrix (m : Nat) where
  xx : Fin m → Bool
  xy : Fin m → Bool
  yx : Fin m → Bool
  yy : Fin m → Bool

def CorrMatrix.get {m : Nat} (M : CorrMatrix m) : Entry → Fin m → Bool
  | .XX => M.xx
  | .XY => M.xy
  | .YX => M.yx
  | .YY => M.yy

/-- Decidable pointwise equality for `Fin m → Bool`. -/
def boolVecEq {m : Nat} (u v : Fin m → Bool) : Bool :=
  (List.finRange m).all fun s => u s == v s

theorem boolVecEq_eq_true_iff {m : Nat} {u v : Fin m → Bool} :
    boolVecEq u v = true ↔ u = v := by
  constructor
  · intro h
    funext s
    exact beq_iff_eq.mp (List.all_eq_true.mp h s (List.mem_finRange s))
  · intro h
    subst h
    exact List.all_eq_true.mpr fun s _ => beq_self_eq_true (u s)

/-- Decidable equality check for `CorrMatrix m`. -/
def CorrMatrix.beq {m : Nat} (M₁ M₂ : CorrMatrix m) : Bool :=
  boolVecEq M₁.xx M₂.xx &&
  boolVecEq M₁.xy M₂.xy &&
  boolVecEq M₁.yx M₂.yx &&
  boolVecEq M₁.yy M₂.yy

theorem corrMatrix_eq_of_beq {m : Nat} {M₁ M₂ : CorrMatrix m}
    (h : CorrMatrix.beq M₁ M₂ = true) : M₁ = M₂ := by
  cases M₁
  cases M₂
  unfold CorrMatrix.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hxx, hxy⟩, hyx⟩, hyy⟩
  rw [boolVecEq_eq_true_iff.mp hxx,
      boolVecEq_eq_true_iff.mp hxy,
      boolVecEq_eq_true_iff.mp hyx,
      boolVecEq_eq_true_iff.mp hyy]

/-- Overlap agreement predicate for two length-`m` words `(U, V)` at shift `s`.
    Evaluates to `true` iff `U[s + j] = V[j]` for all `0 ≤ j < m - s`. -/
def overlapMatch {m q : Nat} (U V : Word m q) (s : Fin m) : Bool :=
  (List.range (m - s.val)).all fun j =>
    if h : s.val + j < m then
      decide (U ⟨s.val + j, h⟩ = V ⟨j, by omega⟩)
    else
      true

/-- The 2x2 correlation matrix `M(X, Y)` induced by a pair of words `(X, Y)`. -/
def corrMatrixOf {m q : Nat} (X Y : Word m q) : CorrMatrix m where
  xx s := overlapMatch X X s
  xy s := overlapMatch X Y s
  yx s := overlapMatch Y X s
  yy s := overlapMatch Y Y s

/-- A correlation matrix `M` is realizable over an alphabet of size `q` if
    there exist distinct words `X ≠ Y` of length `m` over `Fin q` with
    `corrMatrixOf X Y = M`. -/
def Realizable (m q : Nat) (M : CorrMatrix m) : Prop :=
  ∃ (X Y : Word m q), X ≠ Y ∧ corrMatrixOf X Y = M

/-- The 4-element Rahmann–Rivals symmetry group `{I, T, V, TV}`. -/
def CorrMatrix.transpose {m : Nat} (M : CorrMatrix m) : CorrMatrix m where
  xx := M.xx
  xy := M.yx
  yx := M.xy
  yy := M.yy

def CorrMatrix.swapWords {m : Nat} (M : CorrMatrix m) : CorrMatrix m where
  xx := M.yy
  xy := M.yx
  yx := M.xy
  yy := M.xx

def CorrMatrix.transposeSwap {m : Nat} (M : CorrMatrix m) : CorrMatrix m :=
  M.transpose.swapWords

def SameCorrClass {m : Nat} (M₁ M₂ : CorrMatrix m) : Prop :=
  M₂ = M₁ ∨ M₂ = M₁.transpose ∨ M₂ = M₁.swapWords ∨ M₂ = M₁.transposeSwap

/-! ### Executable Ground-Truth Witnesses (`m = 4`, `m = 6`, `m = 7`) -/

def wordOfList (m q : Nat) (xs : List (Fin q)) (h : 0 < q) : Word m q :=
  fun i => xs.getD i.val ⟨0, h⟩

def boolVecOfList (m : Nat) (bs : List Bool) : Fin m → Bool :=
  fun i => bs.getD i.val false

/-- Unique `m = 4` extremal witness in `B(4, 4) \ B(4, 3)`: `X = abcb`, `Y = bcbd`. -/
def X_m4 : Word 4 4 := wordOfList 4 4 [0, 1, 2, 1] (by decide)
def Y_m4 : Word 4 4 := wordOfList 4 4 [1, 2, 1, 3] (by decide)

def M_m4_expected : CorrMatrix 4 where
  xx := boolVecOfList 4 [true, false, false, false]
  xy := boolVecOfList 4 [false, true, false, true]
  yx := boolVecOfList 4 [false, false, false, false]
  yy := boolVecOfList 4 [true, false, false, false]

theorem check_m4_witness : corrMatrixOf X_m4 Y_m4 = M_m4_expected :=
  corrMatrix_eq_of_beq (by decide)

/-- `m = 6` Class 1 witness in `B(6, 4) \ B(6, 3)`: `X = abcbcb`, `Y = bcbcbd`. -/
def X_m6_1 : Word 6 4 := wordOfList 6 4 [0, 1, 2, 1, 2, 1] (by decide)
def Y_m6_1 : Word 6 4 := wordOfList 6 4 [1, 2, 1, 2, 1, 3] (by decide)

def M_m6_1_expected : CorrMatrix 6 where
  xx := boolVecOfList 6 [true, false, false, false, false, false]
  xy := boolVecOfList 6 [false, true, false, true, false, true]
  yx := boolVecOfList 6 [false, false, false, false, false, false]
  yy := boolVecOfList 6 [true, false, false, false, false, false]

theorem check_m6_1_witness : corrMatrixOf X_m6_1 Y_m6_1 = M_m6_1_expected :=
  corrMatrix_eq_of_beq (by decide)

/-- `m = 6` Class 2 witness in `B(6, 4) \ B(6, 3)`: `X = abbcbb`, `Y = bbcbbd`. -/
def X_m6_2 : Word 6 4 := wordOfList 6 4 [0, 1, 1, 2, 1, 1] (by decide)
def Y_m6_2 : Word 6 4 := wordOfList 6 4 [1, 1, 2, 1, 1, 3] (by decide)

def M_m6_2_expected : CorrMatrix 6 where
  xx := boolVecOfList 6 [true, false, false, false, false, false]
  xy := boolVecOfList 6 [false, true, false, false, true, true]
  yx := boolVecOfList 6 [false, false, false, false, false, false]
  yy := boolVecOfList 6 [true, false, false, false, false, false]

theorem check_m6_2_witness : corrMatrixOf X_m6_2 Y_m6_2 = M_m6_2_expected :=
  corrMatrix_eq_of_beq (by decide)

/-- `m = 7` Class 1 witness in `B(7, 4) \ B(7, 3)`: `X = abaabac`, `Y = dabaaba`. -/
def X_m7_1 : Word 7 4 := wordOfList 7 4 [0, 1, 0, 0, 1, 0, 2] (by decide)
def Y_m7_1 : Word 7 4 := wordOfList 7 4 [3, 0, 1, 0, 0, 1, 0] (by decide)

def M_m7_1_expected : CorrMatrix 7 where
  xx := boolVecOfList 7 [true, false, false, false, false, false, false]
  xy := boolVecOfList 7 [false, false, false, false, false, false, false]
  yx := boolVecOfList 7 [false, true, false, false, true, false, true]
  yy := boolVecOfList 7 [true, false, false, false, false, false, false]

theorem check_m7_1_witness : corrMatrixOf X_m7_1 Y_m7_1 = M_m7_1_expected :=
  corrMatrix_eq_of_beq (by decide)

/-- `m = 7` Class 2 witness in `B(7, 4) \ B(7, 3)`: `X = aabaaca`, `Y = adaabaa`.
    Note that both off-diagonal entries `XY` and `YX` are nonzero. -/
def X_m7_2 : Word 7 4 := wordOfList 7 4 [0, 0, 1, 0, 0, 2, 0] (by decide)
def Y_m7_2 : Word 7 4 := wordOfList 7 4 [0, 3, 0, 0, 1, 0, 0] (by decide)

def M_m7_2_expected : CorrMatrix 7 where
  xx := boolVecOfList 7 [true, false, false, false, false, false, true]
  xy := boolVecOfList 7 [false, false, false, false, false, false, true]
  yx := boolVecOfList 7 [false, false, true, false, false, true, true]
  yy := boolVecOfList 7 [true, false, false, false, false, false, true]

theorem check_m7_2_witness : corrMatrixOf X_m7_2 Y_m7_2 = M_m7_2_expected :=
  corrMatrix_eq_of_beq (by decide)

/-! ### 1-Bit Equality Components, Hypergraph `H(M)`, and `G_2(M)` -/

/-- A character slot in `(X, Y)`: `Sum.inl i` is `x_i`, `Sum.inr i` is `y_i`. -/
abbrev Slot (m : Nat) := Fin m ⊕ Fin m

/-- Extract the aligned slot pair `(u, v)` for entry `E`, shift `s`, and offset `j`. -/
def alignedSlots {m : Nat} (E : Entry) (s : Fin m) (j : Nat) (hj : s.val + j < m) :
    Slot m × Slot m :=
  let iU : Fin m := ⟨s.val + j, hj⟩
  let iV : Fin m := ⟨j, by omega⟩
  match E with
  | .XX => (.inl iU, .inl iV)
  | .XY => (.inl iU, .inr iV)
  | .YX => (.inr iU, .inl iV)
  | .YY => (.inr iU, .inr iV)

/-- Single-step equality forced by a 1-bit `M.get E s = true` at overlap offset `j`. -/
def OneBitStep {m : Nat} (M : CorrMatrix m) (p q : Slot m) : Prop :=
  ∃ (E : Entry) (s : Fin m) (j : Nat) (hj : s.val + j < m),
    M.get E s = true ∧
    let pair := alignedSlots E s j hj
    (p = pair.1 ∧ q = pair.2) ∨ (p = pair.2 ∧ q = pair.1)

/-- Reflexive–transitive closure of `OneBitStep`, partitioning the `2m` slots
    into 1-bit equality components. -/
inductive SameComp {m : Nat} (M : CorrMatrix m) : Slot m → Slot m → Prop where
  | refl (p : Slot m) : SameComp M p p
  | step {p q r : Slot m} : OneBitStep M p q → SameComp M q r → SameComp M p r

theorem sameComp_trans {m : Nat} {M : CorrMatrix m} {p q r : Slot m}
    (h1 : SameComp M p q) (h2 : SameComp M q r) : SameComp M p r := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem sameComp_symm {m : Nat} {M : CorrMatrix m} {p q : Slot m}
    (h : SameComp M p q) : SameComp M q p := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih =>
    rcases hstep with ⟨E, s, j, hj, hM, hpair⟩
    have hrev : OneBitStep M _ _ :=
      ⟨E, s, j, hj, hM, hpair.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
    exact sameComp_trans ih (.step hrev (.refl _))

def compSetoid {m : Nat} (M : CorrMatrix m) : Setoid (Slot m) where
  r := SameComp M
  iseqv := {
    refl := SameComp.refl
    symm := sameComp_symm
    trans := sameComp_trans
  }

/-- Vertex set `V(H(M))`: equivalence classes of `2m` positions under 1-bit equalities. -/
abbrev Component {m : Nat} (M : CorrMatrix m) := Quotient (compSetoid M)

def compOf {m : Nat} (M : CorrMatrix m) (p : Slot m) : Component M :=
  Quotient.mk (compSetoid M) p

/-- A `k`-coloring of `V(H(M))` is valid for `M` iff `X ≠ Y` and every 0-shift
    has at least one aligned pair receiving distinct colors. -/
def ValidHypergraphColoring {m k : Nat} (M : CorrMatrix m)
    (c : Component M → Fin k) : Prop :=
  (∃ i : Fin m, c (compOf M (.inl i)) ≠ c (compOf M (.inr i))) ∧
  ∀ (E : Entry) (s : Fin m),
    M.get E s = false →
    ∃ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      c (compOf M pair.1) ≠ c (compOf M pair.2)

/-- An undirected 2-edge `{C₁, C₂}` in `G_2(M)` arises from a 0-shift whose
    disagreeing component pairs involve only `{C₁, C₂}`. -/
def G2Edge {m : Nat} (M : CorrMatrix m) (C₁ C₂ : Component M) : Prop :=
  C₁ ≠ C₂ ∧
  ∃ (E : Entry) (s : Fin m),
    M.get E s = false ∧
    (∃ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      compOf M pair.1 ≠ compOf M pair.2) ∧
    ∀ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      let cu := compOf M pair.1
      let cv := compOf M pair.2
      cu = cv ∨ (cu = C₁ ∧ cv = C₂) ∨ (cu = C₂ ∧ cv = C₁)

theorem g2Edge_symm {m : Nat} {M : CorrMatrix m} {C₁ C₂ : Component M}
    (h : G2Edge M C₁ C₂) : G2Edge M C₂ C₁ := by
  rcases h with ⟨hne, E, s, hzero, hex, hall⟩
  refine ⟨hne.symm, E, s, hzero, hex, ?_⟩
  intro j hj
  rcases hall j hj with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl heq
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-! ### Open Proof Targets -/

/-- Bridge theorem: `M` is realizable over `Fin k` iff `H(M)` admits a valid
    `k`-coloring (assuming all 1-bits of `M` are consistent). -/
theorem realizable_iff_validColoring {m k : Nat} (M : CorrMatrix m) :
    Realizable m k M ↔
      (∃ c : Component M → Fin k, ValidHypergraphColoring M c) := by
  sorry

/-- Open structural question: is the 2-edge subgraph `G_2(M)` always 3-degenerate? -/
theorem g2_three_degenerate {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  sorry

/-- Leopardi's pair-correlation saturation conjecture (OEIS A152139 / A152959):
    every realizable 2x2 correlation matrix over any alphabet size `q` is
    realizable (up to correlation-class equivalence) over an alphabet of size 4. -/
theorem pair_saturation_q4 {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) :
    ∃ M' : CorrMatrix m, SameCorrClass M M' ∧ Realizable m 4 M' := by
  sorry

end PairCorrelation
