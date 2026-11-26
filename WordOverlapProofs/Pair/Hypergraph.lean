/-
  The 1-bit equality component hypergraph H(M), its 2-edge subgraph G_2(M),
  and the open targets for OEIS A152139 / A152959.
  Zero external dependencies (Lean 4 core only).
-/
import WordOverlapProofs.Pair.Defs

namespace WordOverlapProofs.Pair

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

/-- Single-step equality forced by a `1`-bit `M.get E s = true` at overlap offset `j`. -/
def OneBitStep {m : Nat} (M : CorrMatrix m) (p q : Slot m) : Prop :=
  ∃ (E : Entry) (s : Fin m) (j : Nat) (hj : s.val + j < m),
    M.get E s = true ∧
    let pair := alignedSlots E s j hj
    (p = pair.1 ∧ q = pair.2) ∨ (p = pair.2 ∧ q = pair.1)

theorem oneBitStep_symm {m : Nat} {M : CorrMatrix m} {p q : Slot m}
    (h : OneBitStep M p q) : OneBitStep M q p := by
  rcases h with ⟨E, s, j, hj, hM, hpair⟩
  exact ⟨E, s, j, hj, hM,
    hpair.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩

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
  | step hs _ ih => exact sameComp_trans ih (.step (oneBitStep_symm hs) (.refl _))

def compSetoid {m : Nat} (M : CorrMatrix m) : Setoid (Slot m) where
  r := SameComp M
  iseqv := {
    refl := SameComp.refl
    symm := sameComp_symm
    trans := sameComp_trans
  }

/-- Vertex set `V(H(M))`: equivalence classes of `2m` positions under `1`-bit equalities. -/
abbrev Component {m : Nat} (M : CorrMatrix m) := Quotient (compSetoid M)

def compOf {m : Nat} (M : CorrMatrix m) (p : Slot m) : Component M :=
  Quotient.mk (compSetoid M) p

/-- Evaluate a slot on a pair of words `(X, Y)`. -/
def evalSlot {m k : Nat} (X Y : Word m k) : Slot m → Fin k
  | .inl i => X i
  | .inr i => Y i

theorem evalSlot_eq_of_oneBitStep {m k : Nat} {M : CorrMatrix m} {X Y : Word m k}
    (hM : corrMatrixOf X Y = M) {p q : Slot m} (hstep : OneBitStep M p q) :
    evalSlot X Y p = evalSlot X Y q := by
  rcases hstep with ⟨E, s, j, hj, hbit, hpair⟩
  have hmatch :
      evalSlot X Y (alignedSlots E s j hj).1 = evalSlot X Y (alignedSlots E s j hj).2 := by
    have hget : (corrMatrixOf X Y).get E s = true := by rw [hM]; exact hbit
    cases E <;> exact overlapMatch_eq_true_iff.mp hget j hj
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hmatch
  · exact hmatch.symm

theorem evalSlot_eq_of_sameComp {m k : Nat} {M : CorrMatrix m} {X Y : Word m k}
    (hM : corrMatrixOf X Y = M) {p q : Slot m} (hsame : SameComp M p q) :
    evalSlot X Y p = evalSlot X Y q := by
  induction hsame with
  | refl _ => rfl
  | step hs _ ih => exact (evalSlot_eq_of_oneBitStep hM hs).trans ih

/-- A `k`-colouring of `V(H(M))` is valid for `M` iff `X ≠ Y` and every `0`-shift
    has at least one aligned pair receiving distinct colours. -/
def ValidHypergraphColoring {m k : Nat} (M : CorrMatrix m)
    (c : Component M → Fin k) : Prop :=
  (∃ i : Fin m, c (compOf M (.inl i)) ≠ c (compOf M (.inr i))) ∧
  ∀ (E : Entry) (s : Fin m),
    M.get E s = false →
    ∃ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      c (compOf M pair.1) ≠ c (compOf M pair.2)

/-- Bridge theorem: `M` is realizable over `Fin k` iff `H(M)` admits a valid
    `k`-colouring. -/
theorem realizable_iff_validColoring {m k : Nat} (M : CorrMatrix m) :
    Realizable m k M ↔
      (∃ c : Component M → Fin k, ValidHypergraphColoring M c) := by
  constructor
  · rintro ⟨X, Y, hne, hM⟩
    let c : Component M → Fin k :=
      Quotient.lift (evalSlot X Y) fun _ _ h => evalSlot_eq_of_sameComp hM h
    refine ⟨c, ?_, ?_⟩
    · apply Classical.byContradiction
      intro hno
      apply hne
      funext i
      exact Classical.byContradiction fun hdiff => hno ⟨i, hdiff⟩
    · intro E s hzero
      have hget : (corrMatrixOf X Y).get E s = false := by rw [hM]; exact hzero
      cases E
      · rcases overlapMatch_eq_false_iff.mp hget with ⟨j, hj, hdiff⟩
        exact ⟨j, hj, hdiff⟩
      · rcases overlapMatch_eq_false_iff.mp hget with ⟨j, hj, hdiff⟩
        exact ⟨j, hj, hdiff⟩
      · rcases overlapMatch_eq_false_iff.mp hget with ⟨j, hj, hdiff⟩
        exact ⟨j, hj, hdiff⟩
      · rcases overlapMatch_eq_false_iff.mp hget with ⟨j, hj, hdiff⟩
        exact ⟨j, hj, hdiff⟩
  · rintro ⟨c, hne, hzero⟩
    let X : Word m k := fun i => c (compOf M (.inl i))
    let Y : Word m k := fun i => c (compOf M (.inr i))
    refine ⟨X, Y, ?_, ?_⟩
    · rcases hne with ⟨i, hi⟩
      intro heq
      exact hi (congrFun heq i)
    · have hentry : ∀ (E : Entry) (s : Fin m), (corrMatrixOf X Y).get E s = M.get E s := by
        intro E s
        cases hM : M.get E s with
        | true =>
          have hstep : ∀ (j : Nat) (hj : s.val + j < m),
              evalSlot X Y (alignedSlots E s j hj).1 =
              evalSlot X Y (alignedSlots E s j hj).2 := by
            intro j hj
            have heval : ∀ p : Slot m, evalSlot X Y p = c (compOf M p) := by
              rintro (i | i) <;> rfl
            rw [heval, heval]
            apply congrArg c
            apply Quotient.sound
            exact SameComp.step ⟨E, s, j, hj, hM, Or.inl ⟨rfl, rfl⟩⟩ (SameComp.refl _)
          cases E <;> exact overlapMatch_eq_true_iff.mpr hstep
        | false =>
          rcases hzero E s hM with ⟨j, hj, hdiff⟩
          cases E <;> exact overlapMatch_eq_false_iff.mpr ⟨j, hj, hdiff⟩
      ext s
      · exact hentry .XX s
      · exact hentry .XY s
      · exact hentry .YX s
      · exact hentry .YY s

/-- An undirected 2-edge `{C₁, C₂}` in `G_2(M)` arises from a `0`-shift whose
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

/-- Open structural conjecture: is the 2-edge subgraph `G_2(M)` always 3-degenerate?
    Note: the naive boundary-distance maximality argument is invalid (falsified at
    `m = 6` Class 2 `abbcbb`/`bbcbbd`, where `C_c = {x_3, y_2}` has `minDist = 2`
    while all three of its `G_2(M)`-neighbours have `minDist = 0`). -/
theorem g2_three_degenerate {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  sorry

/-- Leopardi's pair-correlation saturation conjecture (OEIS A152139 / A152959):
    every realizable 2x2 correlation matrix over any alphabet size `q` is
    realizable over an alphabet of size 4. -/
theorem pair_saturation_q4 {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) : Realizable m 4 M := by
  sorry

end WordOverlapProofs.Pair
