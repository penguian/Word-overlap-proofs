/-
  Purpose:
    Position and component boundary-distance preorder and reduction from
    subset-free `M2_strong` to `3`-degeneracy of the forced conflict graph `G_2(M)`.

  Main exports:
    - `slotPosDist`, `minDistLeComp`, `g2_three_degenerate_of_m2_strong`

  Key idea:
    Every non-empty finite vertex list contains a vertex maximizing component
    boundary distance `minDist`; its earlier neighbours are bounded by `3`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.HypergraphDefs

namespace WordOverlapProofs.Pair

private def slotIndex {m : Nat} : Slot m → Fin m
  | .inl i => i
  | .inr i => i

/-- Boundary distance of a slot in `Fin m ⊕ Fin m`. -/
def slotPosDist (m : Nat) (p : Slot m) : Nat :=
  min (slotIndex p).val (m - 1 - (slotIndex p).val)

/-- Total preorder comparing component minimum boundary distance: `minDist N ≤ minDist C`. -/
def minDistLeComp {m : Nat} (M : CorrMatrix m) (N C : Component M) : Prop :=
  ∀ p : Slot m, compOf M p = C → ∃ q : Slot m, compOf M q = N ∧ slotPosDist m q ≤ slotPosDist m p

private theorem minDistLeComp_refl {m : Nat} {M : CorrMatrix m} (C : Component M) :
    minDistLeComp M C C :=
  fun p hp => ⟨p, hp, Nat.le_refl _⟩

private theorem minDistLeComp_trans {m : Nat} {M : CorrMatrix m} {A B C : Component M}
    (h1 : minDistLeComp M A B) (h2 : minDistLeComp M B C) : minDistLeComp M A C := by
  intro p hp
  rcases h2 p hp with ⟨q, hq, hqp⟩
  rcases h1 q hq with ⟨r, hr, hrq⟩
  exact ⟨r, hr, Nat.le_trans hrq hqp⟩

private theorem minDistLeComp_total {m : Nat} {M : CorrMatrix m} (A B : Component M) :
    minDistLeComp M A B ∨ minDistLeComp M B A := by
  by_cases h : minDistLeComp M A B
  · exact Or.inl h
  · right
    intro q hq
    apply Classical.byContradiction
    intro hno
    apply h
    intro p hp
    cases Nat.lt_or_ge (slotPosDist m q) (slotPosDist m p) with
    | inl hlt => exact ⟨q, hq, Nat.le_of_lt hlt⟩
    | inr hge => exact False.elim (hno ⟨p, hp, hge⟩)

/-- Every non-empty list `S : List (Component M)` contains an element maximizing `minDist`. -/
private theorem exists_minDist_max_comp {m : Nat} {M : CorrMatrix m} :
    ∀ S : List (Component M), S ≠ [] → ∃ C ∈ S, ∀ N ∈ S, minDistLeComp M N C
  | [], hne => absurd rfl hne
  | [c], _ => ⟨c, List.mem_cons_self, fun N hN => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rw [hN]; exact minDistLeComp_refl c⟩
  | c :: d :: rest, _ => by
    rcases exists_minDist_max_comp (d :: rest) (by simp) with ⟨C', hC', hmax⟩
    rcases minDistLeComp_total C' c with hc | hC'max
    · refine ⟨c, List.mem_cons_self, fun N hN => ?_⟩
      rcases List.mem_cons.mp hN with hNc | hNr
      · rw [hNc]; exact minDistLeComp_refl c
      · exact minDistLeComp_trans (hmax N hNr) hc
    · refine ⟨C', List.mem_cons_of_mem c hC', fun N hN => ?_⟩
      rcases List.mem_cons.mp hN with hNc | hNr
      · rw [hNc]; exact hC'max
      · exact hmax N hNr

/-- Subset-free `M2_strong` immediately implies `3`-degeneracy of every induced subgraph `S`. -/
theorem g2_three_degenerate_of_m2_strong {m : Nat} {M : CorrMatrix m}
    (hm2 : ∀ C : Component M, ∃ N₁ N₂ N₃ : Component M,
      ∀ N : Component M, G2Edge M C N → minDistLeComp M N C → N = N₁ ∨ N = N₂ ∨ N = N₃)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  rcases exists_minDist_max_comp S hne with ⟨C, hC, hmax⟩
  rcases hm2 C with ⟨N₁, N₂, N₃, hbound⟩
  exact ⟨C, hC, N₁, N₂, N₃, fun N hN hE => hbound N hE (hmax N hN)⟩

end WordOverlapProofs.Pair
