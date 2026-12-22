/-
  Purpose:
    Overhanging double-shift case split and simultaneous contraction for
    arbitrary-length two-sided multi-target pairs satisfying `DoubleShiftTrigger`.

  Main exports:
    `DoubleShiftCase1`, `double_shift_case_split`, `double_shift_case1_contract`.

  Key idea:
    Either `Y` has no short self-overlap period, permitting simultaneous
    contraction `(X.takePrefix q0, Y.dropPrefix q0)` with `q0 = d₂ - d₁`, or
    the minimal target-carrying period of `Y` triggers `SelfPeriodPrefixTrigger`
    on `(Y, X)` or reduces to `DoubleShiftCase1` after simultaneous reversal.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.FactorExcision

namespace WordOverlapProofs.Pair

section DoubleShiftCore

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}

private theorem doubleShift_rem_ge
    (hmin : HasMinTargetDist X Y dstar) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd2star : TargetCrossShift X Y d₂) :
    d₂.toNat < mX ∧
      2 * dstar + 1 ≤ mX - d₂.toNat ∧
      mX - d₂.toNat < mY ∧
      0 < d₂.toNat - d₁.toNat ∧
      2 * dstar + 1 ≤ mX - (d₂.toNat - d₁.toNat) ∧
      mX - (d₂.toNat - d₁.toNat) = d₁.toNat + (mX - d₂.toNat) :=
  cross_right_rem_ge hmin (by omega) hd12 (by omega) hd2star

private theorem doubleShift_X_suffix_eq
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    {i : Nat} (hi_ge : d₂.toNat ≤ i) (hi_lt : i < mX) :
    i - (d₂.toNat - d₁.toNat) < mX - (d₂.toNat - d₁.toNat) ∧
      X.takePrefix (d₂.toNat - d₁.toNat) ⟨i - (d₂.toNat - d₁.toNat), by omega⟩ = X ⟨i, hi_lt⟩ := by
  have hy_lt : i - d₂.toNat < mY := by omega
  have hi0_lt : i - (d₂.toNat - d₁.toNat) < mX - (d₂.toNat - d₁.toNat) := by omega
  refine ⟨hi0_lt, ?_⟩
  have h2 := hfc2.2 i hi_lt (i - d₂.toNat) hy_lt (by omega)
  have h1 := hfc1.2 (i - (d₂.toNat - d₁.toNat)) (by omega) (i - d₂.toNat) hy_lt (by omega)
  dsimp [MaskedWord.takePrefix]
  exact h1.trans h2.symm

private theorem doubleShift_no_cross_mid
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .target)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d)
    {d : Int} (hd_0 : 0 ≤ d) (hd_M : d ≤ (mX : Int) - mY) :
    ¬ CrossOverlap X Y d := by
  intro hfc
  rcases hstarY with ⟨j₀, hj₀⟩
  let i₀ : Nat := j₀.val + d.toNat
  have hj0_lt := j₀.isLt
  have hi0_lt : i₀ < mX := by dsimp [i₀]; omega
  have heq := hfc.2 i₀ hi0_lt j₀.val hj0_lt (by dsimp [i₀]; omega)
  exact hno_mid d hd_0 hd_M ⟨hfc, ⟨i₀, hi0_lt⟩, j₀, by dsimp [i₀]; omega, heq.trans hj₀, hj₀⟩

private theorem doubleShift_fmX_transfer
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int))
    {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap X p) :
    0 < p - (d₂.toNat - d₁.toNat) ∧
      SelfOverlap (X.takePrefix (d₂.toNat - d₁.toNat)) (p - (d₂.toNat - d₁.toNat)) := by
  have hpb := hp_bnd p hp0 hfm
  let q0 := d₂.toNat - d₁.toNat
  refine ⟨by omega, ?_⟩
  intro i hi
  have hip : i + p < mX := by omega
  have hi_ge : d₂.toNat ≤ i + p := by omega
  have hsf := doubleShift_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hi_ge hip
  have heq := hfm i hip
  have heq' : X.takePrefix q0 ⟨i + (p - q0), hi⟩ = X ⟨i + p, hip⟩ := by
    rw [MaskedWord.eq_of_val_eq (X.takePrefix q0) hi hsf.1 (by omega)]
    exact hsf.2
  dsimp [MaskedWord.takePrefix]
  exact heq.trans heq'.symm

private theorem doubleShift_Y_prefix_eq
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    {j : Nat} (hj_lt : j < mX - d₂.toNat) :
    j < mY - (d₂.toNat - d₁.toNat) ∧
      Y.dropPrefix (d₂.toNat - d₁.toNat) ⟨j, by omega⟩ = Y ⟨j, by omega⟩ := by
  let q0 := d₂.toNat - d₁.toNat
  have hxq_lt : j + q0 < mY := by dsimp [q0]; omega
  refine ⟨by omega, ?_⟩
  have hx_lt : j + d₂.toNat < mX := by omega
  have h1 := hfc1.2 (j + d₂.toNat) hx_lt (j + q0) hxq_lt (by dsimp [q0]; omega)
  have h2 := hfc2.2 (j + d₂.toNat) hx_lt j (by omega) (by omega)
  dsimp [MaskedWord.dropPrefix]
  exact h1.symm.trans h2

end DoubleShiftCore

private theorem doubleShift_refine_min_pair_raw {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : TargetCrossShift X Y d₁) (hd2star : TargetCrossShift X Y d₂)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int)) :
    ∃ d₁' d₂' : Int, (mX : Int) - mY < d₁' ∧ d₁' < d₂' ∧
      TargetCrossShift X Y d₁' ∧ TargetCrossShift X Y d₂' ∧
      (∀ d : Int, (mX : Int) - mY < d → d < d₁' → ¬ TargetCrossShift X Y d) ∧
      (∀ d : Int, d₁' < d → d < d₂' → ¬ TargetCrossShift X Y d) ∧
      (∀ p : Nat, 0 < p → SelfOverlap X p → d₂' < (p : Int)) := by
  let base : Int := (mX : Int) - mY
  let P1 : Nat → Prop := fun k => 0 < k ∧ TargetCrossShift X Y (base + (k : Int))
  have hP1 : ∃ k : Nat, P1 k := ⟨(d₁ - base).toNat, by dsimp [base]; omega, by
    have heq : base + ((d₁ - base).toNat : Int) = d₁ := by dsimp [base]; omega
    rw [heq]; exact hd1star⟩
  rcases exists_min_nat hP1 with ⟨k₁, ⟨hk1_0, hd1'_sc⟩, hk1_min⟩
  let d₁' : Int := base + (k₁ : Int)
  have hd1'_M : base < d₁' := by dsimp [d₁']; omega
  have hd1'_le : d₁' ≤ d₁ := by
    have hle := hk1_min (d₁ - base).toNat ⟨by dsimp [base]; omega, by
      have heq : base + ((d₁ - base).toNat : Int) = d₁ := by dsimp [base]; omega
      rw [heq]; exact hd1star⟩
    dsimp [d₁', base] at *; omega
  let P2 : Nat → Prop := fun k => 0 < k ∧ TargetCrossShift X Y (d₁' + (k : Int))
  have hP2 : ∃ k : Nat, P2 k := ⟨(d₂ - d₁').toNat, by omega, by
    have heq : d₁' + ((d₂ - d₁').toNat : Int) = d₂ := by omega
    rw [heq]; exact hd2star⟩
  rcases exists_min_nat hP2 with ⟨k₂, ⟨hk2_0, hd2'_sc⟩, hk2_min⟩
  let d₂' : Int := d₁' + (k₂ : Int)
  have hd2'_lt : d₁' < d₂' := by dsimp [d₂']; omega
  have hd2'_le : d₂' ≤ d₂ := by
    have hle := hk2_min (d₂ - d₁').toNat ⟨by omega, by
      have heq : d₁' + ((d₂ - d₁').toNat : Int) = d₂ := by omega
      rw [heq]; exact hd2star⟩
    dsimp [d₂'] at *; omega
  refine ⟨d₁', d₂', hd1'_M, hd2'_lt, hd1'_sc, hd2'_sc, ?_, ?_, ?_⟩
  · intro d hd_gt hd_lt hsc
    have hle := hk1_min (d - base).toNat ⟨by dsimp [base]; omega, by
      have heq : base + ((d - base).toNat : Int) = d := by dsimp [base]; omega
      rw [heq]; exact hsc⟩
    dsimp [d₁', base] at *; omega
  · intro d hd_gt hd_lt hsc
    have hle := hk2_min (d - d₁').toNat ⟨by omega, by
      have heq : d₁' + ((d - d₁').toNat : Int) = d := by omega
      rw [heq]; exact hsc⟩
    dsimp [d₂'] at *; omega
  · intro p hp0 hfm
    have hpb := hp_bnd p hp0 hfm
    omega

private theorem doubleShift_refine_min_pair {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (_hmYX : mY ≤ mX) (ht : DoubleShiftTrigger X Y) :
    (∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d) ∧
    ∃ d₁' d₂' : Int, (mX : Int) - mY < d₁' ∧ d₁' < d₂' ∧
      TargetCrossShift X Y d₁' ∧ TargetCrossShift X Y d₂' ∧
      (∀ d : Int, (mX : Int) - mY < d → d < d₁' → ¬ TargetCrossShift X Y d) ∧
      (∀ d : Int, d₁' < d → d < d₂' → ¬ TargetCrossShift X Y d) ∧
      (∀ p : Nat, 0 < p → SelfOverlap X p → d₂' < (p : Int)) := by
  rcases ht with ⟨hno_mid, d₁, d₂, hd1_M, hd12, hd1star, hd2star, _hno_bet, hp_bnd⟩
  exact ⟨hno_mid, doubleShift_refine_min_pair_raw hd1_M hd12 hd1star hd2star hp_bnd⟩

private theorem doubleShift_fmX_of_neg_cross {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ delta : Int} (hd1_M : (mX : Int) - mY < d₁) (hd_neg : delta < 0)
    (hfc1 : CrossOverlap X Y d₁) (hfc : CrossOverlap X Y delta) :
    SelfOverlap X (d₁ - delta).toNat := by
  let p : Nat := (d₁ - delta).toNat
  intro k hk
  let y : Nat := k + (-delta).toNat
  have hy_lt : y < mY := by dsimp [y, p] at hk ⊢; omega
  have hL := hfc.2 k (by omega) y hy_lt (by dsimp [y]; omega)
  have hR := hfc1.2 (k + p) hk y hy_lt (by dsimp [y, p]; omega)
  exact hL.trans hR.symm

/-! ### Simultaneous Contraction `(X.takePrefix q0, Y.dropPrefix q0)` for R3_C2 Case 1 -/

private theorem doubleShift_sim_min_new {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : TargetCrossShift X Y d₁) (hd2star : TargetCrossShift X Y d₂) :
    HasMinTargetDist (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat)) dstar ∧
      2 * dstar + 1 ≤ mY - (d₂.toNat - d₁.toNat) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hrem := doubleShift_rem_ge hmin hmYX hd1_M hd12 hd2star
  have hmYq : 2 * dstar + 1 ≤ mY - q0 := by dsimp [d1N, d2N, q0]; omega
  have hge_dstar : ∀ u : PairPos (mX - q0) (mY - q0),
      pairAt (X.takePrefix q0) (Y.dropPrefix q0) u = .target → dstar ≤ pairPosDist (mX - q0) (mY - q0) u := by
    intro u hust
    cases u with
    | inl i =>
      dsimp [pairAt, MaskedWord.takePrefix] at hust
      have hi_lt := i.isLt
      have hx_dist := hmin.2 (.inl ⟨i.val, by omega⟩) hust
      dsimp [pairPosDist, posDist] at hx_dist ⊢
      have hleft : dstar ≤ i.val := by omega
      have hright : dstar ≤ (mX - q0) - 1 - i.val := by
        by_cases hid1 : i.val < d1N
        · omega
        · have hy_lt : i.val - d1N < mY := by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega
          have hiq_lt : i.val + q0 < mX := by omega
          have hy_eq := hd1star.1.2 i.val (by omega) (i.val - d1N) hy_lt (by dsimp [d1N]; omega)
          have hx_eq := hd2star.1.2 (i.val + q0) hiq_lt (i.val - d1N) hy_lt (by dsimp [d1N, d2N, q0]; omega)
          have hiq_st : X ⟨i.val + q0, hiq_lt⟩ = .target := by
            rw [hx_eq, ← hy_eq]; exact hust
          have hx_dist2 := hmin.2 (.inl ⟨i.val + q0, hiq_lt⟩) hiq_st
          dsimp [pairPosDist, posDist] at hx_dist2
          omega
      omega
    | inr j =>
      dsimp [pairAt, MaskedWord.dropPrefix] at hust
      have hj_lt := j.isLt
      have hy_dist := hmin.2 (.inr ⟨j.val + q0, by omega⟩) hust
      dsimp [pairPosDist, posDist] at hy_dist ⊢
      have hright : dstar ≤ (mY - q0) - 1 - j.val := by omega
      have hleft : dstar ≤ j.val := by
        by_cases hjd : j.val < mX - d2N
        · have hpf := doubleShift_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (j := j.val) (by dsimp [d2N] at hjd; omega)
          have hst0 : Y ⟨j.val, by dsimp [d1N, d2N, q0] at *; omega⟩ = .target := by
            have heq := hpf.2
            dsimp [MaskedWord.dropPrefix] at heq
            rw [← heq]; exact hust
          have hy_dist0 := hmin.2 (.inr ⟨j.val, by dsimp [d1N, d2N, q0] at *; omega⟩) hst0
          dsimp [pairPosDist, posDist] at hy_dist0
          omega
        · dsimp [d2N] at hjd; omega
      omega
  rcases hmin.1 with ⟨u₀, hu0st, hu0dist⟩
  have hwit : ∃ u' : PairPos (mX - q0) (mY - q0),
      pairAt (X.takePrefix q0) (Y.dropPrefix q0) u' = .target ∧ pairPosDist (mX - q0) (mY - q0) u' ≤ dstar := by
    cases u₀ with
    | inl i =>
      have hi_lt := i.isLt
      dsimp [pairPosDist, posDist] at hu0dist
      by_cases hi1 : i.val < mX - q0
      · by_cases hleft : i.val = dstar
        · refine ⟨.inl ⟨i.val, hi1⟩, hu0st, ?_⟩
          dsimp [pairPosDist, posDist]; omega
        · have hge_r := hge_dstar (.inl ⟨i.val, hi1⟩) hu0st
          dsimp [pairPosDist, posDist] at hge_r
          omega
      · by_cases hi2 : i.val < d2N
        · omega
        · have hsf := doubleShift_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (i := i.val) (by omega) hi_lt
          refine ⟨.inl ⟨i.val - q0, hsf.1⟩, ?_, ?_⟩
          · dsimp [pairAt]
            change X.takePrefix q0 ⟨i.val - (d₂.toNat - d₁.toNat), _⟩ = .target
            rw [hsf.2]; exact hu0st
          · dsimp [pairPosDist, posDist]; omega
    | inr j =>
      have hj_lt := j.isLt
      dsimp [pairPosDist, posDist] at hu0dist
      by_cases hj1 : j.val < mX - d2N
      · have hpf := doubleShift_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (j := j.val) (by dsimp [d2N] at hj1; omega)
        refine ⟨.inr ⟨j.val, hpf.1⟩, ?_, ?_⟩
        · dsimp [pairAt]
          change Y.dropPrefix q0 ⟨j.val, hpf.1⟩ = .target
          rw [hpf.2]; exact hu0st
        · dsimp [pairPosDist, posDist]; omega
      · by_cases hj2 : j.val < q0
        · dsimp [d1N, d2N, q0] at hj1 hj2; omega
        · refine ⟨.inr ⟨j.val - q0, by omega⟩, ?_, ?_⟩
          · dsimp [pairAt, MaskedWord.dropPrefix]
            rw [MaskedWord.eq_of_val_eq Y _ j.isLt (by omega)]; exact hu0st
          · by_cases hright : mY - 1 - j.val = dstar
            · dsimp [pairPosDist, posDist]; omega
            · have hleft : j.val = dstar := by omega
              have hge_l := hge_dstar (.inr ⟨j.val - q0, by omega⟩) (by
                dsimp [pairAt, MaskedWord.dropPrefix]
                rw [MaskedWord.eq_of_val_eq Y _ j.isLt (by omega)]; exact hu0st)
              dsimp [pairPosDist, posDist] at hge_l
              omega
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩, hmYq⟩

private theorem doubleShift_sim_fmY_transfer {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂) (hd2_lt : d₂.toNat < mX)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    (hpY_bnd : ∀ p : Nat, 0 < p → SelfOverlap Y p → mY - (mX - d₂.toNat) ≤ p)
    {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap Y p) :
    0 < p - (d₂.toNat - d₁.toNat) ∧
      SelfOverlap (Y.dropPrefix (d₂.toNat - d₁.toNat)) (p - (d₂.toNat - d₁.toNat)) := by
  have hpY := hpY_bnd p hp0 hfm
  let q0 := d₂.toNat - d₁.toNat
  refine ⟨by omega, ?_⟩
  intro k hk
  have hk_rem : k < mX - d₂.toNat := by omega
  have hpf := doubleShift_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hk_rem
  have hkp : k + p < mY := by omega
  have heq := hfm k hkp
  have heqL : Y.dropPrefix q0 ⟨k, by dsimp [q0] at *; omega⟩ = Y ⟨k, by omega⟩ := hpf.2
  have heqR : Y.dropPrefix q0 ⟨k + (p - q0), hk⟩ = Y ⟨k + p, hkp⟩ := by
    dsimp [MaskedWord.dropPrefix]
    exact MaskedWord.eq_of_val_eq Y _ hkp (by dsimp [q0]; omega)
  rw [heqL, heqR]
  exact heq

private theorem doubleShift_sim_fmc_shift {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {q0 : Nat} {delta : Int} (hfc : CrossOverlap X Y delta) :
    SoftCrossOverlap (X.takePrefix q0) (Y.dropPrefix q0) (delta + (q0 : Int)) := by
  intro x hx y hy hrel
  dsimp [MaskedWord.takePrefix, MaskedWord.dropPrefix]
  exact hfc.2 x (by omega) (y + q0) (by omega) (by omega)

private theorem doubleShift_sim_fmc_R_same {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    {delta : Int} (hd : d₁ ≤ delta) (hfc : CrossOverlap X Y delta) :
    SoftCrossOverlap (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat)) delta := by
  intro x hx y hy hrel
  have hy_rem : y < mX - d₂.toNat := by omega
  have heqR : Y.dropPrefix (d₂.toNat - d₁.toNat) ⟨y, hy⟩ = Y ⟨y, by omega⟩ :=
    (doubleShift_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem).2
  dsimp [MaskedWord.takePrefix]
  rw [heqR]
  exact hfc.2 x (by omega) y (by omega) hrel

private theorem doubleShift_sim_fmc_R_sub {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    {delta : Int} (hd : d₂ ≤ delta) (hfc : CrossOverlap X Y delta) :
    SoftCrossOverlap (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat))
      (delta - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  intro x hx y hy hrel
  let q0 := d₂.toNat - d₁.toNat
  have hxq_ge : d₂.toNat ≤ x + q0 := by dsimp [q0]; omega
  have hxq_lt : x + q0 < mX := by dsimp [q0] at *; omega
  have hsf := doubleShift_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxq_ge hxq_lt
  have heqL : X.takePrefix q0 ⟨x, hx⟩ = X ⟨x + q0, hxq_lt⟩ := by
    rw [MaskedWord.eq_of_val_eq (X.takePrefix q0) hx hsf.1 (by omega)]
    exact hsf.2
  have hy_rem : y < mX - d₂.toNat := by dsimp [q0] at *; omega
  have hpf := doubleShift_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have heqR : Y.dropPrefix q0 ⟨y, hy⟩ = Y ⟨y, by omega⟩ := hpf.2
  rw [heqL, heqR]
  exact hfc.2 (x + q0) hxq_lt y (by omega) (by dsimp [q0]; omega)

private theorem doubleShift_sim_bridge_X {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    {i : Nat} (hi_ge : d₂.toNat ≤ i) (hi_lt : i < mX - (d₂.toNat - d₁.toNat)) :
    SoftOverlapPath (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat))
      (.inl ⟨i, hi_lt⟩) (.inl ⟨i - (d₂.toNat - d₁.toNat), by omega⟩) := by
  have hpf := doubleShift_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := i - d₂.toNat) (by omega)
  exact (SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₂.toNat, hpf.1⟩, d₂,
      doubleShift_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (by omega) hfc2, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))).step
    (Or.inr (Or.inr ⟨⟨i - (d₂.toNat - d₁.toNat), by omega⟩, ⟨i - d₂.toNat, hpf.1⟩, d₁,
      doubleShift_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₁) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))

private theorem doubleShift_sim_bridge_Y {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : CrossOverlap X Y d₁) (hfc2 : CrossOverlap X Y d₂)
    {j : Nat} (hj_ge : d₂.toNat - d₁.toNat ≤ j) (hj_lt : j < mX - d₂.toNat)
    (hj_sub : j < mY - (d₂.toNat - d₁.toNat)) :
    SoftOverlapPath (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat))
      (.inr ⟨j, hj_sub⟩) (.inr ⟨j - (d₂.toNat - d₁.toNat), by omega⟩) := by
  have hx_lt : j + d₁.toNat < mX - (d₂.toNat - d₁.toNat) := by omega
  exact (SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j, hj_sub⟩, d₁,
      doubleShift_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₁) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))).step
    (Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j - (d₂.toNat - d₁.toNat), by omega⟩, d₂,
      doubleShift_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (by omega) hfc2, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))

private def R3SimProp {mX mY : Nat} (d1N d2N : Nat) (hremY : mX - d2N ≤ mY - (d2N - d1N))
    (P : PairPos (mX - (d2N - d1N)) (mY - (d2N - d1N)) → Prop) : PairPos mX mY → Prop
  | .inl i =>
    (∀ (hi1 : i.val < mX - (d2N - d1N)), P (.inl ⟨i.val, hi1⟩)) ∧
    (∀ (hi2 : d2N ≤ i.val), P (.inl ⟨i.val - (d2N - d1N), by omega⟩))
  | .inr j =>
    (∀ (hj1 : j.val < mX - d2N), P (.inr ⟨j.val, by omega⟩)) ∧
    (∀ (hj2 : d2N - d1N ≤ j.val), P (.inr ⟨j.val - (d2N - d1N), by omega⟩))

private theorem doubleShift_sim_step_prop {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {D : Distinct4 q}
    (hinv : TwoSidedInv X Y dstar D) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : TargetCrossShift X Y d₁) (hd2star : TargetCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ TargetCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → SelfOverlap Y p → mY - (mX - d₂.toNat) ≤ p)
    (hremY : mX - d₂.toNat ≤ mY - (d₂.toNat - d₁.toNat))
    (P : PairPos (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat)) → Prop)
    (hP : ∀ {u v}, P u → SoftOverlapEdge (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat)) u v → P v)
    {a b : PairPos mX mY} (hedge : OverlapEdge X Y a b)
    (iha : R3SimProp d₁.toNat d₂.toNat hremY P a) :
    R3SimProp d₁.toNat d₂.toNat hremY P b := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hrem := doubleShift_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i', j', delta, hfc, hrel, hpair⟩
  · have hpb := hp_bnd p hp0 hfm
    have hfm' := doubleShift_fmX_transfer hmYX hd1_M hd12 hd1star.1 hd2star.1 hp_bnd hp0 hfm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
      have hi1_bnd : i₁.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
      have hi2_ge : d2N ≤ i₂.val := by dsimp [d2N]; omega
      have hr2 := hP (iha.1 hi1_bnd) (Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
        hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
      exact ⟨fun hi2_lt' => (doubleShift_sim_bridge_X hmYX hd1_M hd12 hd1star.1 hd2star.1 hi2_ge hi2_lt').symm.elim hP hr2,
        fun _ => hr2⟩
    · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
      have hi2_ge : d2N ≤ i₂.val := by dsimp [d2N]; omega
      have hi1_bnd : i₁.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
      have hr1 := hP (iha.2 hi2_ge) (Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
        hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
      exact ⟨fun _ => hr1,
        fun hi1_ge => (doubleShift_sim_bridge_X hmYX hd1_M hd12 hd1star.1 hd2star.1 hi1_ge hi1_bnd).elim hP hr1⟩
  · have hpY := hpY_bnd p hp0 hfm
    have hfm' := doubleShift_sim_fmY_transfer hmYX hd1_M hd12 hrem.1 hd1star.1 hd2star.1 hpY_bnd hp0 hfm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hj1_lt := j₁.isLt; have hj2_lt := j₂.isLt
      have hj1_rem : j₁.val < mX - d2N := by dsimp [d2N]; omega
      have hj2_ge : q0 ≤ j₂.val := by dsimp [d1N, d2N, q0]; omega
      have hr2 := hP (iha.1 hj1_rem) (Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q0, by omega⟩, p - q0,
        hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩))
      exact ⟨fun hj2_rem => (doubleShift_sim_bridge_Y hmYX hd1_M hd12 hd1star.1 hd2star.1 hj2_ge hj2_rem (by omega)).symm.elim hP hr2,
        fun _ => hr2⟩
    · have hj1_lt := j₁.isLt; have hj2_lt := j₂.isLt
      have hj2_ge : q0 ≤ j₂.val := by dsimp [d1N, d2N, q0]; omega
      have hj1_rem : j₁.val < mX - d2N := by dsimp [d2N]; omega
      have hr1 := hP (iha.2 hj2_ge) (Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q0, by omega⟩, p - q0,
        hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩))
      exact ⟨fun _ => hr1,
        fun hj1_ge => (doubleShift_sim_bridge_Y hmYX hd1_M hd12 hd1star.1 hd2star.1 hj1_ge hj1_rem (by omega)).elim hP hr1⟩
  · have hi_lt := i'.isLt; have hj_lt := j'.isLt
    by_cases hd_neg : delta < 0
    · have hfmX := doubleShift_fmX_of_neg_cross hmYX hd1_M hd_neg hd1star.1 hfc
      have hpb := hp_bnd (d₁ - delta).toNat (by omega) hfmX
      have hi_bnd : i'.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
      have hj_ge : q0 ≤ j'.val := by dsimp [d1N, d2N, q0]; omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hrR := hP (iha.1 hi_bnd) (Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val - q0, by omega⟩, delta + (q0 : Int),
          doubleShift_sim_fmc_shift hfc, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩))
        exact ⟨fun hj_rem => (doubleShift_sim_bridge_Y hmYX hd1_M hd12 hd1star.1 hd2star.1 hj_ge hj_rem (by omega)).symm.elim hP hrR,
          fun _ => hrR⟩
      · have hrL := hP (iha.2 hj_ge) (Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val - q0, by omega⟩, delta + (q0 : Int),
          doubleShift_sim_fmc_shift hfc, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩))
        exact ⟨fun _ => hrL,
          fun hi_ge => (doubleShift_sim_bridge_X hmYX hd1_M hd12 hd1star.1 hd2star.1 hi_ge hi_bnd).elim hP hrL⟩
    · by_cases hd_mid : delta ≤ (mX : Int) - mY
      · exact absurd hfc (doubleShift_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
      · by_cases hd_lt1 : delta < d₁
        · rcases hd1star with ⟨_, i₁, j₁, _, _, hj₁⟩
          exact absurd hfc (no_cross_between_of_no_targetCross (by omega) ⟨j₁, hj₁, by have := i₁.isLt; omega⟩ hno_lt (by omega) hd_lt1)
        · by_cases hd_eq1 : delta = d₁
          · have hrel' : (i'.val : Int) - d₁ = (j'.val : Int) := by rw [← hd_eq1]; exact hrel
            have hsd1 := doubleShift_sim_fmc_R_same hmYX hd1_M hd12 hd1star.1 hd2star.1 (Int.le_refl d₁) hd1star.1
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun hj_rem => hP (iha.1 (by omega))
                (Or.inr (Or.inr ⟨⟨i'.val, by omega⟩, ⟨j'.val, by omega⟩, d₁, hsd1, hrel', Or.inl ⟨rfl, rfl⟩⟩)),
                fun hj_ge => hP (iha.2 (by omega))
                (Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val - q0, by omega⟩, d₁, hsd1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))⟩
            · exact ⟨fun hi_bnd => hP (iha.1 (by omega))
                (Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val, by omega⟩, d₁, hsd1, hrel', Or.inr ⟨rfl, rfl⟩⟩)),
                fun hi_ge => hP (iha.2 (by omega))
                (Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val - q0, by omega⟩, d₁, hsd1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))⟩
          · by_cases hd_lt2 : delta < d₂
            · rcases hd2star with ⟨_, i₂, j₂, _, _, hj₂⟩
              exact absurd hfc (no_cross_between_of_no_targetCross (by omega) ⟨j₂, hj₂, by have := i₂.isLt; omega⟩ hno_bet (by omega) hd_lt2)
            · have hd_ge2 : d₂ ≤ delta := by omega
              have hi_ge : d2N ≤ i'.val := by dsimp [d2N]; omega
              have hj_rem : j'.val < mX - d2N := by omega
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have hrL := hP (iha.2 hi_ge) (Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val, by omega⟩, delta - (q0 : Int),
                  doubleShift_sim_fmc_R_sub hmYX hd1_M hd12 hd1star.1 hd2star.1 hd_ge2 hfc, by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩))
                exact ⟨fun _ => hrL,
                  fun hj_ge => (doubleShift_sim_bridge_Y hmYX hd1_M hd12 hd1star.1 hd2star.1 hj_ge hj_rem (by omega)).elim hP hrL⟩
              · have hrR := hP (iha.1 hj_rem) (Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val, by omega⟩, delta - (q0 : Int),
                  doubleShift_sim_fmc_R_sub hmYX hd1_M hd12 hd1star.1 hd2star.1 hd_ge2 hfc, by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩))
                exact ⟨fun hi_bnd => (doubleShift_sim_bridge_X hmYX hd1_M hd12 hd1star.1 hd2star.1 hi_ge hi_bnd).symm.elim hP hrR,
                  fun _ => hrR⟩

private theorem doubleShift_sim_shellReach2_transfer {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {D : Distinct4 q}
    (hinv : TwoSidedInv X Y dstar D) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : TargetCrossShift X Y d₁) (hd2star : TargetCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ TargetCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → SelfOverlap Y p → mY - (mX - d₂.toNat) ≤ p)
    {u : PairPos (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    (hr : ShellReach2 X Y dstar (match u with
      | .inl i => .inl ⟨i.val, by omega⟩
      | .inr j => .inr ⟨j.val + (d₂.toNat - d₁.toNat), by omega⟩)) :
    SoftShellReach2 (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat)) dstar u := by
  let q0 := d₂.toNat - d₁.toNat
  have hrem := doubleShift_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  have hnq_new : ∀ w : PairPos (mX - q0) (mY - q0), pairAt (X.takePrefix q0) (Y.dropPrefix q0) w ≠ .hole := fun w =>
    match w with
    | .inl k => hinv.hnq (.inl ⟨k.val, by omega⟩)
    | .inr j => hinv.hnq (.inr ⟨j.val + q0, by omega⟩)
  have hwalk : ∀ {w : PairPos mX mY}, ShellReach2 X Y dstar w →
      R3SimProp d₁.toNat d₂.toNat (by omega) (SoftShellReach2 (X.takePrefix q0) (Y.dropPrefix q0) dstar) w := by
    intro w hrw
    induction hrw with
    | shell v _ hud =>
      cases v with
      | inl i =>
        have hi_lt := i.isLt; dsimp [pairPosDist, posDist] at hud
        exact ⟨fun hi1 => .shell (.inl ⟨i.val, hi1⟩) (hnq_new _) (by dsimp [pairPosDist, posDist]; omega),
          fun hi2 => .shell (.inl ⟨i.val - q0, by omega⟩) (hnq_new _) (by dsimp [pairPosDist, posDist]; omega)⟩
      | inr j =>
        have hj_lt := j.isLt; dsimp [pairPosDist, posDist] at hud
        exact ⟨fun hj1 => .shell (.inr ⟨j.val, by omega⟩) (hnq_new _) (by dsimp [pairPosDist, posDist]; omega),
          fun hj2 => .shell (.inr ⟨j.val - q0, by omega⟩) (hnq_new _) (by dsimp [pairPosDist, posDist]; omega)⟩
    | step _ _ _ hedge _ ih =>
      exact doubleShift_sim_step_prop hinv hmYX hd1_M hd12 hd1star hd2star hno_mid hno_lt hno_bet hp_bnd hpY_bnd
        (by omega) (SoftShellReach2 (X.takePrefix q0) (Y.dropPrefix q0) dstar) (softReach2_step_of_softEdge hnq_new) hedge ih
  have hfin := hwalk hr
  cases u with
  | inl i => exact hfin.1 i.isLt
  | inr j =>
    have hsub := hfin.2 (by dsimp [q0]; omega)
    rwa [← (Fin.ext (by dsimp [q0]; omega) : (⟨j.val + q0 - q0, by omega⟩ : Fin (mY - q0)) = j)]

private theorem doubleShift_sim_targetConn_transfer {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {D : Distinct4 q}
    (hinv : TwoSidedInv X Y dstar D) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : TargetCrossShift X Y d₁) (hd2star : TargetCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ TargetCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → SelfOverlap Y p → mY - (mX - d₂.toNat) ≤ p)
    {u v : PairPos (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    (hust : pairAt (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat)) u = .target)
    (hvst : pairAt (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat)) v = .target) :
    SoftTargetConn (X.takePrefix (d₂.toNat - d₁.toNat)) (Y.dropPrefix (d₂.toNat - d₁.toNat)) u v := by
  let q0 := d₂.toNat - d₁.toNat
  have hrem := doubleShift_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  let lift : PairPos (mX - q0) (mY - q0) → PairPos mX mY
    | .inl i => .inl ⟨i.val, by omega⟩
    | .inr j => .inr ⟨j.val + q0, by omega⟩
  have hust' : pairAt X Y (lift u) = .target := by cases u <;> exact hust
  have hvst' : pairAt X Y (lift v) = .target := by cases v <;> exact hvst
  let P := SoftTargetConn (X.takePrefix q0) (Y.dropPrefix q0) u
  have hwalk : ∀ {w : PairPos mX mY}, TargetConn X Y (lift u) w → R3SimProp d₁.toNat d₂.toNat (by omega) P w := by
    intro w hcw
    induction hcw with
    | refl _ =>
      cases u with
      | inl i =>
        exact ⟨fun _ => .refl (.inl i) hust, fun hi2 =>
          (doubleShift_sim_bridge_X hmYX hd1_M hd12 hd1star.1 hd2star.1 hi2 i.isLt).elim softStarConn_step_of_softEdge (.refl (.inl i) hust)⟩
      | inr j =>
        have hidx : (⟨j.val + q0 - q0, by omega⟩ : Fin (mY - q0)) = j := Fin.ext (by dsimp; omega)
        exact ⟨fun hj1 =>
          have hj1' : j.val + q0 < mX - d₂.toNat := hj1
          (doubleShift_sim_bridge_Y hmYX hd1_M hd12 hd1star.1 hd2star.1
            (by omega) hj1' (by dsimp [q0] at hj1' ⊢; omega)).symm.elim softStarConn_step_of_softEdge (by rw [hidx]; exact .refl (.inr j) hust),
          fun _ => by rw [hidx]; exact .refl (.inr j) hust⟩
    | step _ hedge _ ih =>
      exact doubleShift_sim_step_prop hinv hmYX hd1_M hd12 hd1star hd2star hno_mid hno_lt hno_bet hp_bnd hpY_bnd
        (by omega) P softStarConn_step_of_softEdge hedge ih
  have hfin := hwalk (hinv.hsconn (lift u) (lift v) hust' hvst')
  cases v with
  | inl i => exact hfin.1 i.isLt
  | inr j =>
    have hsub := hfin.2 (by dsimp [q0]; omega)
    rwa [← (Fin.ext (by dsimp [q0]; omega) : (⟨j.val + q0 - q0, by omega⟩ : Fin (mY - q0)) = j)]

/-! ### Case 1 / Case 2 Reduction (`double_shift_case_split`) -/

/-- Double-shift trigger with no short self-overlap period on `Y`. -/
def DoubleShiftCase1 {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) : Prop :=
  ∃ d₁ d₂ : Int,
    (∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d) ∧
    (mX : Int) - mY < d₁ ∧ d₁ < d₂ ∧
    TargetCrossShift X Y d₁ ∧ TargetCrossShift X Y d₂ ∧
    (∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ TargetCrossShift X Y d) ∧
    (∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int)) ∧
    (∀ p : Nat, 0 < p → SelfOverlap Y p → mY - (mX - d₂.toNat) ≤ p)



section DoubleShiftCase1Section

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {D : Distinct4 q}

/-- Split `DoubleShiftTrigger` into `DoubleShiftCase1`, swapped self-period contraction, or reversed `DoubleShiftCase1`. -/
theorem double_shift_case_split
    (hinv : TwoSidedInv X Y dstar D) (hmYX : mY ≤ mX)
    (ht : DoubleShiftTrigger X Y) :
    DoubleShiftCase1 X Y ∨ SelfPeriodPrefixTrigger Y X dstar ∨ DoubleShiftCase1 X.reverse Y.reverse := by
  rcases doubleShift_refine_min_pair hmYX ht with
    ⟨hno_mid, d₁, d₂, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd⟩
  have hrem := doubleShift_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  by_cases hC1 : ∀ p : Nat, 0 < p → SelfOverlap Y p → mY - (mX - d₂.toNat) ≤ p
  · exact Or.inl ⟨d₁, d₂, hno_mid, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd, hC1⟩
  · have hp0_ex : ∃ p₀ : Nat, 0 < p₀ ∧ SelfOverlap Y p₀ ∧ p₀ < mY - (mX - d₂.toNat) := by
      apply Classical.byContradiction
      intro hno
      apply hC1
      intro p hp0 hfm
      by_cases hge : mY - (mX - d₂.toNat) ≤ p
      · exact hge
      · exfalso; exact hno ⟨p, hp0, hfm, by omega⟩
    rcases hp0_ex with ⟨p₀, hp0_pos, hp0_fm, hp0_lt⟩
    rcases hd2star with ⟨_, i₂, j₂, hij2, _, hj2⟩
    have hi2_lt := i₂.isLt
    have hj2_lt : j₂.val + p₀ < mY := by omega
    have hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j := fun j hj => by
      simpa [pairPosDist] using hinv.hmin.2 (.inr j) hj
    have hp0_ge : dstar + 1 ≤ p₀ := Classical.byContradiction fun hlt =>
      selfOverlap_no_short_period_of_star hminY ⟨j₂, hj2⟩ hp0_pos (by omega) hp0_fm
    have hp0_ub : p₀ ≤ mY - 2 * dstar - 1 := by omega
    have hp0_sh : TargetSelfShiftX Y dstar p₀ := ⟨hp0_ge, hp0_ub, hp0_fm, j₂.val, hj2_lt, hj2⟩
    rcases exists_min_nat (P := TargetSelfShiftX Y dstar) ⟨p₀, hp0_sh⟩ with ⟨pY, hpY_sh, hpY_least⟩
    have hpY_le : pY ≤ p₀ := hpY_least p₀ hp0_sh
    have hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p := fun p hp_pos hp_lt hfm => by
      rcases hpY_sh with ⟨_, hpY_ub, _, j₀, hj0_lt, hj0_st⟩
      have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
        selfOverlap_no_short_period_of_star hminY ⟨⟨j₀, by omega⟩, hj0_st⟩ hp_pos (by omega) hfm
      exact absurd (hpY_least p ⟨hge, by omega, hfm, j₀, by omega, hj0_st⟩) (by omega)
    by_cases hR1 : ∀ d'₁ d'₂ : Int, d'₁ < d'₂ →
        TargetCrossShift Y X d'₁ → TargetCrossShift Y X d'₂ →
        HitsGap mY mX pY d'₁ → HitsGap mY mX pY d'₂ → ¬ SameRegion mY mX d'₁ d'₂
    · exact Or.inr (Or.inl ⟨pY, hpY_sh, hpY_min, hR1⟩)
    · have hex_pair : ∃ d'₁ d'₂ : Int, d'₁ < d'₂ ∧
          TargetCrossShift Y X d'₁ ∧ TargetCrossShift Y X d'₂ ∧
          HitsGap mY mX pY d'₁ ∧ HitsGap mY mX pY d'₂ ∧ SameRegion mY mX d'₁ d'₂ := by
        apply Classical.byContradiction
        intro hno
        apply hR1
        intro d'₁ d'₂ hd' h1 h2 hg1 hg2 hsm
        exact hno ⟨d'₁, d'₂, hd', h1, h2, hg1, hg2, hsm⟩
      rcases hex_pair with ⟨d'₁, d'₂, hd12', hsc1', hsc2', hgap1', hgap2', hsame'⟩
      rcases hgap1' with ⟨hgap1_L, hgap1_R⟩
      rcases hgap2' with ⟨hgap2_L, hgap2_R⟩
      rcases hsame' with ⟨hd1_neg, hd2_neg⟩ | ⟨hd1_0, hd1_M, hd2_0, hd2_M⟩ | ⟨hd1_R, hd2_R⟩
      · exfalso
        have hsc_n1 : TargetCrossShift X Y (-d'₁) := targetCrossShift_swap hsc1'
        have hsc_n2 : TargetCrossShift X Y (-d'₂) := targetCrossShift_swap hsc2'
        have hn1_lt : -d'₁ < d₂ := by omega
        by_cases heq1 : -d'₁ = d₁
        · have hn2_lt : -d'₂ < d₁ := by omega
          by_cases hmid : -d'₂ ≤ (mX : Int) - mY
          · exact hno_mid (-d'₂) (by omega) hmid hsc_n2
          · exact hno_lt (-d'₂) (by omega) hn2_lt hsc_n2
        · by_cases hmid : -d'₁ ≤ (mX : Int) - mY
          · exact hno_mid (-d'₁) (by omega) hmid hsc_n1
          · by_cases hlt1 : -d'₁ < d₁
            · exact hno_lt (-d'₁) (by omega) hlt1 hsc_n1
            · exact hno_bet (-d'₁) (by omega) hn1_lt hsc_n1
      · exfalso; omega
      · by_cases hd1_le0 : d'₁ ≤ 0
        · exfalso
          exact hno_mid (-d'₁) (by omega) (by omega) (targetCrossShift_swap hsc1')
        · have hd1_pos : 0 < d'₁ := by omega
          let d_r1 : Int := (mX : Int) - mY + d'₁
          let d_r2 : Int := (mX : Int) - mY + d'₂
          have hdr1_sc : TargetCrossShift X.reverse Y.reverse d_r1 := by
            have h := targetCrossShift_reverse (targetCrossShift_swap hsc1')
            have heq : (mX : Int) - (mY : Int) - (-d'₁) = d_r1 := by dsimp [d_r1]; omega
            rw [heq] at h; exact h
          have hdr2_sc : TargetCrossShift X.reverse Y.reverse d_r2 := by
            have h := targetCrossShift_reverse (targetCrossShift_swap hsc2')
            have heq : (mX : Int) - (mY : Int) - (-d'₂) = d_r2 := by dsimp [d_r2]; omega
            rw [heq] at h; exact h
          have hno_mid_rev : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY →
              ¬ TargetCrossShift X.reverse Y.reverse d := by
            intro d hd0 hdM hsc
            have heq : (mX : Int) - (mY : Int) - ((mX : Int) - mY - d) = d := by omega
            rw [← heq, targetCrossShift_reverse_iff] at hsc
            exact hno_mid ((mX : Int) - mY - d) (by omega) (by omega) hsc
          rcases doubleShift_refine_min_pair_raw (by dsimp [d_r1]; omega) (by dsimp [d_r1, d_r2]; omega)
              hdr1_sc hdr2_sc (fun p hp0 hfm => by
                have hpb := hp_bnd p hp0 (by simpa [MaskedWord.reverse_reverse] using hfm.reverse)
                dsimp [d_r2]; omega) with
            ⟨d₁_r, d₂_r, hd1M_r, hd12_r, hd1s_r, hd2s_r, hno_lt_r, hno_bet_r, hp_bnd_r⟩
          have hd1r_le : d₁_r ≤ d_r1 := by
            by_cases hlt : d_r1 < d₁_r
            · exact absurd hdr1_sc (hno_lt_r d_r1 (by dsimp [d_r1]; omega) hlt)
            · omega
          have hd2r_le : d₂_r ≤ d_r2 := by
            by_cases heq : d₁_r = d_r1
            · by_cases hlt : d_r2 < d₂_r
              · exact absurd hdr2_sc (hno_bet_r d_r2 (by rw [heq]; dsimp [d_r1, d_r2]; omega) hlt)
              · omega
            · by_cases hlt : d_r1 < d₂_r
              · exact absurd hdr1_sc (hno_bet_r d_r1 (by omega) hlt)
              · dsimp [d_r1, d_r2] at *; omega
          refine Or.inr (Or.inr ⟨d₁_r, d₂_r, hno_mid_rev, hd1M_r, hd12_r, hd1s_r, hd2s_r,
            hno_lt_r, hno_bet_r, hp_bnd_r, ?_⟩)
          intro p hp0 hfm
          have hfmY : SelfOverlap Y p := by simpa [MaskedWord.reverse_reverse] using hfm.reverse
          have hp_ge_Y : pY ≤ p := by
            by_cases hge : pY ≤ p
            · exact hge
            · exfalso; exact hpY_min p hp0 (by omega) hfmY
          dsimp [d_r2] at hd2r_le
          omega

/-- Simultaneously contract `(X.takePrefix q0, Y.dropPrefix q0)` under `DoubleShiftCase1`. -/
theorem double_shift_case1_contract (hinv : TwoSidedInv X Y dstar D)
    (hmYX : mY ≤ mX) (hc1 : DoubleShiftCase1 X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : MaskedWord mX' q) (Y' : MaskedWord mY' q),
      mX' + mY' < mX + mY ∧ TwoSidedInv X' Y' dstar D := by
  rcases hc1 with ⟨d₁, d₂, hno_mid, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd, hpY_bnd⟩
  let q0 := d₂.toNat - d₁.toNat
  let X' := X.takePrefix q0
  let Y' := Y.dropPrefix q0
  have hrem := doubleShift_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  have hmin := doubleShift_sim_min_new hinv.hmin hmYX hd1_M hd12 hd1star hd2star
  have hd1_pos : (0 : Int) < d₁ := by omega
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
  have hstarX' : ∃ i : Fin (mX - q0), X' i = .target := by
    have hi_lt := i₂.isLt
    have hsf := doubleShift_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (by omega) hi_lt
    refine ⟨⟨i₂.val - q0, hsf.1⟩, ?_⟩
    exact hsf.2.trans hi2st
  have hstarY' : ∃ j : Fin (mY - q0), Y' j = .target := by
    have hi_lt := i₂.isLt
    have hj_rem : j₂.val < mX - d₂.toNat := by omega
    have hpf := doubleShift_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hj_rem
    refine ⟨⟨j₂.val, hpf.1⟩, ?_⟩
    exact hpf.2.trans hj2st
  have hnq' : ∀ u : PairPos (mX - q0) (mY - q0), pairAt X' Y' u ≠ .hole := by
    intro u
    cases u with
    | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
    | inr j => exact hinv.hnq (.inr ⟨j.val + q0, by omega⟩)
  have hstarM : ∃ sL sR : PairPos mX mY,
      pairAt X Y sL = .target ∧ pairAt X Y sR = .target ∧
      leftSpan mX mY sL + rightSpan mX mY sR + 1 ≤ mX - d₂.toNat := by
    have hi_lt := i₂.isLt; have hj_lt := j₂.isLt
    exact ⟨.inr j₂, .inl i₂, hj2st, hi2st,
      by dsimp [leftSpan, rightSpan]; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : PairPos mX mY, pairAt X Y u = .col c → ShellReach2 X Y dstar u) →
      Blocks X Y c → Blocks X' Y' c :=
    fun hrc hb => universal_blocks_transfer (M := mX - d₂.toNat)
      hinv.hmin hnq' hinv.hsconn
      (by omega) (by omega) (fun _ _ => rfl)
      (fun k hk => by
        have hsf := doubleShift_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (i := mX - 1 - k) (by omega) (by omega)
        rw [← (Fin.ext (by dsimp [q0]; omega) : (⟨mX - 1 - k - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨mX - q0 - 1 - k, by omega⟩)]
        exact hsf.2)
      (by omega) (by omega)
      (fun j hj => (doubleShift_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hj).2)
      (fun k hk => by
        dsimp [Y', MaskedWord.dropPrefix]
        exact MaskedWord.eq_of_val_eq Y _ (by omega) (by omega))
      hstarM hrc hb
  have hsoft : SoftTwoSidedInv X' Y' dstar D :=
    { hd1 := hinv.hd1
      hmX := by omega
      hmY := hmin.2
      hmin := hmin.1
      hnq := hnq'
      hstarX := hstarX'
      hstarY := hstarY'
      hsconn := fun u v hu hv => doubleShift_sim_targetConn_transfer hinv hmYX hd1_M hd12
        ⟨hd1star.1, hd1star.2⟩ ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
        hno_mid hno_lt hno_bet hp_bnd hpY_bnd hu hv
      hreach := fun u hcol => by
        refine doubleShift_sim_shellReach2_transfer hinv hmYX hd1_M hd12 hd1star ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
          hno_mid hno_lt hno_bet hp_bnd hpY_bnd ?_
        cases u with
        | inl i => exact hinv.hreach (.inl ⟨i.val, by omega⟩) hcol
        | inr j => exact hinv.hreach (.inr ⟨j.val + q0, by omega⟩) hcol
      hblk := hinv.hblk.map (fun c hc hb =>
        hb_reduce (fun u hu => hinv.hreach u (by rcases hc with rfl | rfl | rfl | rfl <;> simp [Distinct4.symMem, hu])) hb) }
  rcases softTwoSidedInv_to_inv_or_false hsoft with hfalse | hinv'
  · exact Or.inl hfalse
  · exact Or.inr ⟨mX - q0, mY - q0, X', Y', by omega, hinv'⟩

end DoubleShiftCase1Section

end WordOverlapProofs.Pair
