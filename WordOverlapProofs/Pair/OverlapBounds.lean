/-
  Overlap and period constraints for general the two-word blocked-colour bound (`|S| >= 2`, `XX + YY`):
    1. `blocks1_ge_dstar_add_one_of_two`: any two distinct colours blocked within one word
       require blocking shifts `≥ d* + 1`.
    2. `starConn_exists_star_cross`: when `S` intersects both `X` and `Y`, `TargetConn` forces a
       cross-word full-match shift `S(delta)` aligning a `*` of `X` with a `*` of `Y`
       (hence of overlap width `overlapWidth mX mY delta ≥ 2 * d* + 1`).
    3. `fullMatch1_no_short_period_of_star`: any `*`-containing word under `HasMinTargetDist`
       has no nonzero self-period `p ≤ d*`.

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.SelfPush

namespace WordOverlapProofs.Pair

/-! ### Single-Word Shift Lower Bounds and `TargetConn` Crossing -/

/-- If `W` admits blocking self-shifts for two distinct colours `c₁ ≠ c₂` and every `*` lies
    at boundary distance `≥ d*`, then both blocking shifts are at least `d* + 1`. -/
theorem blocks1_ge_dstar_add_one_of_two {m q dstar s₁ s₂ : Nat} {W : MaskedWord m q} {c₁ c₂ : Fin q}
    (hmin : ∀ u : Fin m, W u = .target → dstar ≤ posDist m u)
    (h12 : c₁ ≠ c₂) (hb₁ : SelfBlocks W c₁ s₁) (hb₂ : SelfBlocks W c₂ s₂) :
    dstar + 1 ≤ s₁ ∧ dstar + 1 ≤ s₂ := by
  by_cases hlt₁ : s₁ < s₂
  · have hs1 := xx_push_lemma hb₁ hb₂ h12 hlt₁ hmin; omega
  · by_cases hlt₂ : s₂ < s₁
    · have hs2 := xx_push_lemma hb₂ hb₁ h12.symm hlt₂ hmin; omega
    · have heq : s₁ = s₂ := by omega
      subst heq
      exact absurd (blocks1_same_shift_eq_col hb₁ hb₂) h12

/-- Whenever `S` touches both `X` and `Y`, `TargetConn` forces a cross-word full-match shift
    `S(delta)` that aligns some `*` of `X` with some `*` of `Y`. -/
theorem starConn_exists_star_cross {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hx : ∃ i : Fin mX, X i = .target) (hy : ∃ j : Fin mY, Y j = .target) :
    ∃ (delta : Int) (i : Fin mX) (j : Fin mY),
      CrossOverlap X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
      X i = .target ∧ Y j = .target := by
  rcases hx with ⟨i₀, hi₀⟩
  rcases hy with ⟨j₀, hj₀⟩
  have aux : ∀ {v : PairPos mX mY}, TargetConn X Y (.inl i₀) v →
      (∃ j : Fin mY, v = .inr j) →
      ∃ (delta : Int) (i : Fin mX) (j : Fin mY),
        CrossOverlap X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
        X i = .target ∧ Y j = .target := by
    intro v hsc
    induction hsc with
    | refl _ => rintro ⟨_, hj⟩; cases hj
    | @step b _ hsc_b hedge hwc ih =>
      rintro ⟨j, rfl⟩
      cases b with
      | inl i =>
        have hbi : X i = .target := hsc_b.dst_target
        rcases hedge with ⟨_, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
            ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
            ⟨i', j', delta, hfc, hrel, ⟨hi, hj⟩ | ⟨h1, _⟩⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases hi; cases hj; exact ⟨delta, i, j, hfc, hrel, hbi, hwc⟩
        · cases h1
      | inr jb => exact ih ⟨jb, rfl⟩
  exact aux (hsconn (.inl i₀) (.inr j₀) hi₀ hj₀) ⟨j₀, rfl⟩

/-! ### Short-Period No-Go Along `*`-Aligning Cross-Shifts -/

/-- No masked word with a `*` and minimum `*`-boundary distance `d*` can have a positive
    full-match period `p ≤ d*`. -/
theorem fullMatch1_no_short_period_of_star {L q dstar p : Nat} {V : MaskedWord L q}
    (hmin : ∀ k : Fin L, V k = .target → dstar ≤ posDist L k)
    (hstar : ∃ k : Fin L, V k = .target)
    (hp0 : 0 < p) (hp_le : p ≤ dstar) (hfm : SelfOverlap V p) : False := by
  rcases hstar with ⟨k₀, hk₀⟩
  have hdk := hmin k₀ hk₀
  have hlt : k₀.val % p < L := by have := Nat.mod_lt k₀.val hp0; dsimp [posDist] at hdk; omega
  have heq := hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod V p).mp hfm)
    k₀ ⟨k₀.val % p, hlt⟩ (Nat.mod_mod k₀.val p).symm
  have hrm := hmin ⟨k₀.val % p, hlt⟩ ((MaskedSym.toFin_injective heq).symm.trans hk₀)
  have hmod_lt := Nat.mod_lt k₀.val hp0
  dsimp [posDist] at hrm
  omega

end WordOverlapProofs.Pair
