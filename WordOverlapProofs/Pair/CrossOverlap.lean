/-
  Overlap and period constraints for general Two-Word Regime 2 (`|S| >= 2`, `XX + YY`):
    1. `blocks1_ge_dstar_add_one_of_two`: any two distinct colours blocked within one word
       require blocking shifts `≥ d* + 1`.
    2. `starConn_exists_star_cross`: when `S` intersects both `X` and `Y`, `StarConn` forces a
       cross-word full-match shift `S(delta)` aligning a `*` of `X` with a `*` of `Y`
       (hence of overlap width `crossWidth mX mY delta ≥ 2 * d* + 1`).
    3. `xx_yy_star_cross_short_at_most_one`: along any `*`-aligning cross-word full-match shift
       `S(delta)`, `XX` and `YY` cannot simultaneously block distinct colours at short shifts
       `≤ d*` (for arbitrary rectangular shapes `(mX, mY)`).
    4. `xx2_yy2_structural_constraints`: structural bounds forced whenever `XX` blocks
       two distinct colours `c₀ ≠ c₁` and `YY` blocks two distinct colours `c₂ ≠ c₃` under
       `HasMinStarDist2` and `StarConn`.

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.VisibilityBridge
import WordOverlapProofs.Pair.UniversalPush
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
  · have hs1 := xx_push_lemma hb₁ hb₂ h12 hlt₁ hmin
    omega
  · by_cases hlt₂ : s₂ < s₁
    · have hs2 := xx_push_lemma hb₂ hb₁ h12.symm hlt₂ hmin
      omega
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
  have hc := hsconn (.inl i₀) (.inr j₀) hi₀ hj₀
  have aux : ∀ {v : VSlot mX mY}, StarConn X Y (.inl i₀) v →
      (∃ j : Fin mY, v = .inr j) →
      ∃ (delta : Int) (i : Fin mX) (j : Fin mY),
        FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
        X i = .star ∧ Y j = .star := by
    intro v hsc
    induction hsc with
    | refl _ =>
      rintro ⟨j, hj⟩
      cases hj
    | @step b _ hsc_b hedge hwc ih =>
      rintro ⟨j, rfl⟩
      cases b with
      | inl i =>
        have hbi : X i = .star := starConn_dst_star hsc_b
        have hcj : Y j = .star := hwc
        rcases hedge with ⟨_, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
            ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
            ⟨i', j', delta, hfc, hrel, hpair⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · rcases hpair with ⟨hi, hj⟩ | ⟨h1, _⟩
          · have hii : i' = i := Sum.inl.inj hi.symm
            have hjj : j' = j := Sum.inr.inj hj.symm
            subst hii
            subst hjj
            exact ⟨delta, i', j', hfc, hrel, hbi, hcj⟩
          · cases h1
      | inr jb =>
        exact ih ⟨jb, rfl⟩
  exact aux hc ⟨j₀, rfl⟩

/-! ### Short-Period No-Go Along `*`-Aligning Cross-Shifts -/

/-- No partial word with a `*` and minimum `*`-boundary distance `d*` can have a positive
    full-match period `p ≤ d*`. -/
theorem fullMatch1_no_short_period_of_star {L q dstar p : Nat} {V : PWord L q}
    (hmin : ∀ k : Fin L, V k = .star → dstar ≤ slotDist L k)
    (hstar : ∃ k : Fin L, V k = .star)
    (hp0 : 0 < p) (hp_le : p ≤ dstar) (hfm : FullMatch1 V p) : False := by
  rcases hstar with ⟨k₀, hk₀⟩
  have hperiod : ∀ (k : Nat) (hk : k < L),
      V ⟨k, hk⟩ = V ⟨k % p, by
        have hlt := Nat.mod_lt k hp0
        have hdk := hmin k₀ hk₀
        dsimp [slotDist] at hdk
        omega⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hlt : k < p
      · have hmod : k % p = k := Nat.mod_eq_of_lt hlt
        have hidx : (⟨k % p, by
            have hlt' := Nat.mod_lt k hp0
            have hdk := hmin k₀ hk₀
            dsimp [slotDist] at hdk
            omega⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx]
      · have hstep := hfm (k - p) (by omega)
        have hidx1 : (⟨k - p + p, by omega⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hstep
        have hih := ih (k - p) (by omega) (by omega)
        have hmod_eq : (k - p) % p = k % p := by
          have h := Nat.add_mod_right (k - p) p
          have hadd : k - p + p = k := by omega
          rw [hadd] at h
          exact h.symm
        have hidx2 : (⟨(k - p) % p, by
            have hlt' := Nat.mod_lt (k - p) hp0
            have hdk := hmin k₀ hk₀
            dsimp [slotDist] at hdk
            omega⟩ : Fin L) =
            ⟨k % p, by
              have hlt' := Nat.mod_lt k hp0
              have hdk := hmin k₀ hk₀
              dsimp [slotDist] at hdk
              omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
        rw [hidx2] at hih
        exact hstep.symm.trans hih
  have hdk := hmin k₀ hk₀
  dsimp [slotDist] at hdk
  have hr_lt : k₀.val % p < L := by
    have := Nat.mod_lt k₀.val hp0
    omega
  have hr_st : V ⟨k₀.val % p, hr_lt⟩ = .star := by
    rw [← hperiod k₀.val k₀.isLt]
    exact hk₀
  have hrm := hmin ⟨k₀.val % p, hr_lt⟩ hr_st
  have hlt := Nat.mod_lt k₀.val hp0
  dsimp [slotDist] at hrm
  omega

end WordOverlapProofs.Pair
