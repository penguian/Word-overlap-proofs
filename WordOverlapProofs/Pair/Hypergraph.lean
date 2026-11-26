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

/-- Bridge theorem: `M` is realizable over `Fin k` iff `H(M)` admits a valid
    `k`-colouring. -/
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
    realizable over an alphabet of size 4. -/
theorem pair_saturation_q4 {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) : Realizable m 4 M := by
  sorry

end WordOverlapProofs.Pair
