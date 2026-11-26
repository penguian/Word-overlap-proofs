/-
  Semantic (letter-level) single-word `G_2` structure for arbitrary words
  `w : Word m q`, without requiring `w` to be the syntactic `1`-bit quotient.

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.FineWilf

namespace WordOverlapProofs.SemanticSingleWord

/-- Boundary distance of position `i : Fin m`: `min i (m - 1 - i)`. -/
def slotDist1 (m : Nat) (i : Fin m) : Nat :=
  min i.val (m - 1 - i.val)

/-- Total preorder comparing minimum boundary distance between letters `u` and `c`
    occurring in word `w : Word m q`. -/
def minDistLeWord {m q : Nat} (w : Word m q) (u c : Fin q) : Prop :=
  ∀ i : Fin m, w i = c → ∃ k : Fin m, w k = u ∧ slotDist1 m k ≤ slotDist1 m i

theorem minDistLeWord_refl {m q : Nat} (w : Word m q) (c : Fin q) :
    minDistLeWord w c c :=
  fun i hi => ⟨i, hi, Nat.le_refl _⟩

theorem minDistLeWord_trans {m q : Nat} {w : Word m q} {a b c : Fin q}
    (h1 : minDistLeWord w a b) (h2 : minDistLeWord w b c) : minDistLeWord w a c := by
  intro i hi
  rcases h2 i hi with ⟨j, hj, hji⟩
  rcases h1 j hj with ⟨k, hk, hkj⟩
  exact ⟨k, hk, Nat.le_trans hkj hji⟩

theorem minDistLeWord_total {m q : Nat} (w : Word m q) (a b : Fin q) :
    minDistLeWord w a b ∨ minDistLeWord w b a := by
  by_cases h : minDistLeWord w a b
  · exact Or.inl h
  · right
    intro j hj
    apply Classical.byContradiction
    intro hno
    apply h
    intro i hi
    cases Nat.lt_or_ge (slotDist1 m j) (slotDist1 m i) with
    | inl hlt => exact ⟨j, hj, Nat.le_of_lt hlt⟩
    | inr hge => exact False.elim (hno ⟨i, hi, hge⟩)

/-- Undirected letter-level `2`-edge `{c, u}` in `w : Word m q`: some shift `s`
    has a mismatch `(w[s + j] ≠ w[j])`, and every mismatch pairs `{c, u}`. -/
def SemG2Edge {m q : Nat} (w : Word m q) (c u : Fin q) : Prop :=
  c ≠ u ∧
  ∃ s : Fin m,
    (∃ (j : Nat) (hj : s.val + j < m), w ⟨s.val + j, hj⟩ ≠ w ⟨j, by omega⟩) ∧
    ∀ (j : Nat) (hj : s.val + j < m),
      w ⟨s.val + j, hj⟩ = w ⟨j, by omega⟩ ∨
      (w ⟨s.val + j, hj⟩ = c ∧ w ⟨j, by omega⟩ = u) ∨
      (w ⟨s.val + j, hj⟩ = u ∧ w ⟨j, by omega⟩ = c)

theorem semG2Edge_symm {m q : Nat} {w : Word m q} {c u : Fin q}
    (h : SemG2Edge w c u) : SemG2Edge w u c := by
  rcases h with ⟨hne, s, hex, hall⟩
  refine ⟨hne.symm, s, hex, fun j hj => ?_⟩
  rcases hall j hj with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl heq
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- Replace every occurrence of letter `c` with `u` across `w`. -/
def mergeLetter {m q : Nat} (u c : Fin q) (w : Word m q) : Word m q :=
  fun i => if w i = c then u else w i

/-- Merging the two endpoints `{c, u}` of a `SemG2Edge` turns every witnessing
    shift `s` into an exact period of `mergeLetter u c w`. -/
theorem hasPeriod_mergeLetter_of_semG2Edge {m q : Nat} (w : Word m q) (c u : Fin q)
    (s : Fin m)
    (hall : ∀ (j : Nat) (hj : s.val + j < m),
      w ⟨s.val + j, hj⟩ = w ⟨j, by omega⟩ ∨
      (w ⟨s.val + j, hj⟩ = c ∧ w ⟨j, by omega⟩ = u) ∨
      (w ⟨s.val + j, hj⟩ = u ∧ w ⟨j, by omega⟩ = c)) :
    HasPeriod (mergeLetter u c w) s.val := by
  intro j hj
  simp only [mergeLetter]
  rcases hall j hj with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [heq]
  · rw [h1, h2]
    by_cases huc : u = c <;> simp [huc]
  · rw [h1, h2]
    by_cases huc : u = c <;> simp [huc]

/-- Zero-distance base case: if letter `c` occurs at an endpoint (`slotDist1 = 0`),
    at most one other letter `u ≠ c` satisfies `minDistLeWord w u c`. -/
theorem sem_g2_m2_strong_zero_dist {m q : Nat} (w : Word m q) (hm : 0 < m) (c : Fin q)
    (h0 : ∃ i₀ : Fin m, slotDist1 m i₀ = 0 ∧ w i₀ = c) :
    ∃ u₁ : Fin q, ∀ u : Fin q, u ≠ c → minDistLeWord w u c → u = u₁ := by
  let b₀ : Fin m := ⟨0, hm⟩
  let b₁ : Fin m := ⟨m - 1, by omega⟩
  have hb : ∀ k : Fin m, slotDist1 m k = 0 → k = b₀ ∨ k = b₁ := by
    intro k hk
    simp only [slotDist1] at hk
    by_cases hk0 : k.val = 0
    · exact Or.inl (Fin.ext hk0)
    · exact Or.inr (Fin.ext (by dsimp [b₁]; omega))
  rcases h0 with ⟨i₀, hi₀_sd, hi₀_eq⟩
  have hsd0 : slotDist1 m b₀ = 0 := by simp only [slotDist1, b₀]; omega
  have hsd1 : slotDist1 m b₁ = 0 := by simp only [slotDist1, b₁]; omega
  rcases hb i₀ hi₀_sd with hi₀ | hi₀ <;> rw [hi₀] at hi₀_eq
  · refine ⟨w b₁, fun u hne hmd => ?_⟩
    rcases hmd b₀ hi₀_eq with ⟨k, hk_u, hk_le⟩
    have hk0 : slotDist1 m k = 0 := by omega
    rcases hb k hk0 with hk | hk <;> rw [hk] at hk_u
    · exact absurd (hk_u.symm.trans hi₀_eq) hne
    · exact hk_u.symm
  · refine ⟨w b₀, fun u hne hmd => ?_⟩
    rcases hmd b₁ hi₀_eq with ⟨k, hk_u, hk_le⟩
    have hk0 : slotDist1 m k = 0 := by omega
    rcases hb k hk0 with hk | hk <;> rw [hk] at hk_u
    · exact hk_u.symm
    · exact absurd (hk_u.symm.trans hi₀_eq) hne

/-- Interior shell preservation: when `3 ≤ m` and neither `c` nor `u` occurs at
    the boundary positions `0` and `m - 1`, any `SemG2Edge w c u` with
    `minDistLeWord w u c` restricts cleanly to the stripped interior word `w[1 .. m - 2]`. -/
theorem semG2Edge_interior_of_not_end {m q : Nat} (w : Word m q) (hm3 : 3 ≤ m)
    {c u : Fin q}
    (hc0 : w ⟨0, by omega⟩ ≠ c) (hcm : w ⟨m - 1, by omega⟩ ≠ c)
    (hu0 : w ⟨0, by omega⟩ ≠ u) (hum : w ⟨m - 1, by omega⟩ ≠ u)
    (hE : SemG2Edge w c u) (hmd : minDistLeWord w u c) :
    let w' : Word (m - 2) q := fun i => w ⟨i.val + 1, by omega⟩
    SemG2Edge w' c u ∧ minDistLeWord w' u c := by
  intro w'
  rcases hE with ⟨hne_cu, s, ⟨j₀, hj₀, hne₀⟩, hall⟩
  have hs_pos : 0 < s.val := by
    apply Classical.byContradiction
    intro hs0
    apply hne₀
    congr 1; exact Fin.ext (by dsimp; omega)
  have hj₀_pos : 1 ≤ j₀ := by
    apply Classical.byContradiction
    intro hj0
    have hj0_eq : j₀ = 0 := by omega
    subst hj0_eq
    rcases hall 0 hj₀ with heq | ⟨_, hb⟩ | ⟨_, hb⟩
    · exact absurd heq hne₀
    · exact hu0 hb
    · exact hc0 hb
  have hsj₀_lt : s.val + j₀ < m - 1 := by
    apply Classical.byContradiction
    intro hge
    have heq_end : (⟨s.val + j₀, hj₀⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rcases hall j₀ hj₀ with heq | ⟨ha, _⟩ | ⟨ha, _⟩
    · exact absurd heq hne₀
    · exact hcm (by rw [← heq_end]; exact ha)
    · exact hum (by rw [← heq_end]; exact ha)
  have hs_lt : s.val < m - 2 := by omega
  let s' : Fin (m - 2) := ⟨s.val, hs_lt⟩
  constructor
  · refine ⟨hne_cu, s', ?_, ?_⟩
    · refine ⟨j₀ - 1, by dsimp [s']; omega, ?_⟩
      intro heq
      apply hne₀
      have i1 : (⟨s.val + j₀, hj₀⟩ : Fin m) = ⟨(⟨s'.val + (j₀ - 1), by dsimp [s']; omega⟩ : Fin (m - 2)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp [s']; omega)
      have i2 : (⟨j₀, by omega⟩ : Fin m) = ⟨(⟨j₀ - 1, by omega⟩ : Fin (m - 2)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [i1, i2]
      exact heq
    · intro j hj
      have hj1 : s.val + (j + 1) < m := by dsimp [s'] at hj; omega
      have i1 : (⟨(⟨s'.val + j, hj⟩ : Fin (m - 2)).val + 1, by omega⟩ : Fin m) = ⟨s.val + (j + 1), hj1⟩ :=
        Fin.ext (by dsimp [s']; omega)
      have i2 : (⟨(⟨j, by omega⟩ : Fin (m - 2)).val + 1, by omega⟩ : Fin m) = ⟨j + 1, by omega⟩ :=
        Fin.ext rfl
      show w ⟨(⟨s'.val + j, hj⟩ : Fin (m - 2)).val + 1, _⟩ = w ⟨(⟨j, _⟩ : Fin (m - 2)).val + 1, _⟩ ∨ _
      rw [i1, i2]
      exact hall (j + 1) hj1
  · intro i' hi'
    let i : Fin m := ⟨i'.val + 1, by omega⟩
    rcases hmd i hi' with ⟨k, hk_u, hk_le⟩
    have hk_pos : 1 ≤ k.val := by
      apply Classical.byContradiction
      intro hk0
      have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this] at hk_u
      exact hu0 hk_u
    have hk_lt : k.val < m - 1 := by
      apply Classical.byContradiction
      intro hkm
      have hk_isLt := k.isLt
      have : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this] at hk_u
      exact hum hk_u
    let k' : Fin (m - 2) := ⟨k.val - 1, by omega⟩
    refine ⟨k', ?_, ?_⟩
    · have : (⟨k'.val + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [k']; omega)
      change w ⟨k'.val + 1, _⟩ = u
      rw [this]
      exact hk_u
    · simp only [slotDist1] at hk_le ⊢
      dsimp [k', i] at hk_le ⊢
      omega

end WordOverlapProofs.SemanticSingleWord
