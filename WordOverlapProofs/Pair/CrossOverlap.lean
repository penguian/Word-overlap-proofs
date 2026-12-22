/-
  Overlap and period constraints for general Two-Word Regime 2 (`|S| >= 2`, `XX + YY`):
    1. `blocks1_ge_dstar_add_one_of_two`: any two distinct colours blocked within one word
       require blocking shifts `≥ d* + 1`.
    2. `starConn_exists_star_cross`: when `S` intersects both `X` and `Y`, `StarConn` forces a
       cross-word full-match shift `S(delta)` aligning a `*` of `X` with a `*` of `Y`
       (hence of overlap width `crossWidth mX mY delta ≥ 2 * d* + 1`).
    3. `fullMatch1_no_short_period_of_star`: any `*`-containing word under `HasMinStarDist2`
       has no nonzero self-period `p ≤ d*`.

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.OneWord2HMin

namespace WordOverlapProofs.Pair

/-! ### Single-Word Shift Lower Bounds and `StarConn` Crossing -/

/-- If `W` admits blocking self-shifts for two distinct colours `c₁ ≠ c₂` and every `*` lies
    at boundary distance `≥ d*`, then both blocking shifts are at least `d* + 1`. -/
theorem blocks1_ge_dstar_add_one_of_two {m q dstar s₁ s₂ : Nat} {W : PWord m q} {c₁ c₂ : Fin q}
    (hmin : ∀ u : Fin m, W u = .star → dstar ≤ slotDist m u)
    (h12 : c₁ ≠ c₂) (hb₁ : Blocks1 W c₁ s₁) (hb₂ : Blocks1 W c₂ s₂) :
    dstar + 1 ≤ s₁ ∧ dstar + 1 ≤ s₂ := by
  by_cases hlt₁ : s₁ < s₂
  · have hs1 := xx_push_lemma hb₁ hb₂ h12 hlt₁ hmin; omega
  · by_cases hlt₂ : s₂ < s₁
    · have hs2 := xx_push_lemma hb₂ hb₁ h12.symm hlt₂ hmin; omega
    · have heq : s₁ = s₂ := by omega
      subst heq
      exact absurd (blocks1_same_shift_eq_col hb₁ hb₂) h12

private theorem starConn_dst_star {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (hc : StarConn X Y u v) : pairAt X Y v = .star := by
  induction hc with
  | refl h => exact h
  | step _ _ h => exact h

/-- Whenever `S` touches both `X` and `Y`, `StarConn` forces a cross-word full-match shift
    `S(delta)` that aligns some `*` of `X` with some `*` of `Y`. -/
theorem starConn_exists_star_cross {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hx : ∃ i : Fin mX, X i = .star) (hy : ∃ j : Fin mY, Y j = .star) :
    ∃ (delta : Int) (i : Fin mX) (j : Fin mY),
      FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
      X i = .star ∧ Y j = .star := by
  rcases hx with ⟨i₀, hi₀⟩
  rcases hy with ⟨j₀, hj₀⟩
  have aux : ∀ {v : VSlot mX mY}, StarConn X Y (.inl i₀) v →
      (∃ j : Fin mY, v = .inr j) →
      ∃ (delta : Int) (i : Fin mX) (j : Fin mY),
        FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
        X i = .star ∧ Y j = .star := by
    intro v hsc
    induction hsc with
    | refl _ => rintro ⟨_, hj⟩; cases hj
    | @step b _ hsc_b hedge hwc ih =>
      rintro ⟨j, rfl⟩
      cases b with
      | inl i =>
        have hbi : X i = .star := starConn_dst_star hsc_b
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

/-- No partial word with a `*` and minimum `*`-boundary distance `d*` can have a positive
    full-match period `p ≤ d*`. -/
theorem fullMatch1_no_short_period_of_star {L q dstar p : Nat} {V : PWord L q}
    (hmin : ∀ k : Fin L, V k = .star → dstar ≤ slotDist L k)
    (hstar : ∃ k : Fin L, V k = .star)
    (hp0 : 0 < p) (hp_le : p ≤ dstar) (hfm : FullMatch1 V p) : False := by
  rcases hstar with ⟨k₀, hk₀⟩
  have hdk := hmin k₀ hk₀
  have hlt : k₀.val % p < L := by have := Nat.mod_lt k₀.val hp0; dsimp [slotDist] at hdk; omega
  have heq := hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod V p).mp hfm)
    k₀ ⟨k₀.val % p, hlt⟩ (Nat.mod_mod k₀.val p).symm
  have hrm := hmin ⟨k₀.val % p, hlt⟩ ((Sym.toFin_injective heq).symm.trans hk₀)
  have hmod_lt := Nat.mod_lt k₀.val hp0
  dsimp [slotDist] at hrm
  omega

end WordOverlapProofs.Pair
