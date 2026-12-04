import WordOverlapProofs.Pair.TwoSidedMulti

/-!
# Two-Sided Rectangular Multi-Star Reduction: R3_C2 Core Infrastructure

Helper lemmas for the right-region contraction `R3_C2` (`r3X' q0 X = r4Y' q0 X`),
where `(mX : Int) - mY < d₁ < d₂` and `q0 = d₂.toNat - d₁.toNat`.
-/

namespace WordOverlapProofs.Pair

/-- Prefix contraction for `R3_C2`: keep `[0, mX - q0)` where `q0 = d₂.toNat - d₁.toNat`. -/
abbrev r3X' {mX q : Nat} (q0 : Nat) (X : PWord mX q) : PWord (mX - q0) q :=
  r4Y' q0 X

theorem r3_rem_ge {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd2star : StarCrossShift X Y d₂) :
    d₂.toNat < mX ∧
      2 * dstar + 1 ≤ mX - d₂.toNat ∧
      mX - d₂.toNat < mY ∧
      0 < d₂.toNat - d₁.toNat ∧
      2 * dstar + 1 ≤ mX - (d₂.toNat - d₁.toNat) ∧
      mX - (d₂.toNat - d₁.toNat) = d₁.toNat + (mX - d₂.toNat) := by
  rcases hd2star with ⟨_, i, j, hij, hi, hj⟩
  have hdj : dstar ≤ j.val := by
    have h := hmin.2 (.inr j) hj
    dsimp [vslotDist2, slotDist] at h
    omega
  have hdi : dstar ≤ mX - 1 - i.val := by
    have h := hmin.2 (.inl i) hi
    dsimp [vslotDist2, slotDist] at h
    have hi_lt := i.isLt
    omega
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hid2 : i.val = j.val + d₂.toNat := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem r3_X_suffix_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {i : Nat} (hi_ge : d₂.toNat ≤ i) (hi_lt : i < mX) :
    i - (d₂.toNat - d₁.toNat) < mX - (d₂.toNat - d₁.toNat) ∧
      r3X' (d₂.toNat - d₁.toNat) X ⟨i - (d₂.toNat - d₁.toNat), by omega⟩ = X ⟨i, hi_lt⟩ := by
  have hy_lt : i - d₂.toNat < mY := by omega
  have hi0_lt : i - (d₂.toNat - d₁.toNat) < mX - (d₂.toNat - d₁.toNat) := by omega
  refine ⟨hi0_lt, ?_⟩
  have h2 := hfc2.2 i hi_lt (i - d₂.toNat) hy_lt (by omega)
  have h1 := hfc1.2 (i - (d₂.toNat - d₁.toNat)) (by omega) (i - d₂.toNat) hy_lt (by omega)
  dsimp [r3X', r4Y']
  exact h1.trans h2.symm

theorem r3_no_cross_mid {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {d : Int} (hd_0 : 0 ≤ d) (hd_M : d ≤ (mX : Int) - mY) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hstarY with ⟨j₀, hj₀⟩
  let i₀ : Nat := j₀.val + d.toNat
  have hj0_lt := j₀.isLt
  have hi0_lt : i₀ < mX := by dsimp [i₀]; omega
  have heq := hfc.2 i₀ hi0_lt j₀.val hj0_lt (by dsimp [i₀]; omega)
  exact hno_mid d hd_0 hd_M ⟨hfc, ⟨i₀, hi0_lt⟩, j₀, by dsimp [i₀]; omega, heq.trans hj₀, hj₀⟩

theorem r3_no_cross_between {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁)
    (hd2star : StarCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    {d : Int} (hd_gt : d₁ < d) (hd_lt : d < d₂) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hd2star with ⟨_, i₂, j₂, hij, _, hj₂⟩
  let x₀ : Nat := j₂.val + d.toNat
  have hi2_lt := i₂.isLt
  have hx0_lt : x₀ < mX := by dsimp [x₀]; omega
  have heq := hfc.2 x₀ hx0_lt j₂.val j₂.isLt (by dsimp [x₀]; omega)
  exact hno_bet d hd_gt hd_lt ⟨hfc, ⟨x₀, hx0_lt⟩, j₂, by dsimp [x₀]; omega, heq.trans hj₂, hj₂⟩

theorem r3_min_new {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂) :
    HasMinStarDist2 (r3X' (d₂.toNat - d₁.toNat) X) Y dstar := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hrem := r3_rem_ge hmin hmYX hd1_M hd12 hd2star
  have hge_dstar : ∀ u : VSlot (mX - q0) mY,
      pairAt (r3X' q0 X) Y u = .star → dstar ≤ vslotDist2 (mX - q0) mY u := by
    intro u hust
    cases u with
    | inr j => exact hmin.2 (.inr j) hust
    | inl i =>
      dsimp [pairAt, r3X', r4Y'] at hust
      have hi_lt := i.isLt
      have hx_dist := hmin.2 (.inl ⟨i.val, by omega⟩) hust
      dsimp [vslotDist2, slotDist] at hx_dist ⊢
      have hleft : dstar ≤ i.val := by omega
      have hright : dstar ≤ (mX - q0) - 1 - i.val := by
        by_cases hid1 : i.val < d1N
        · omega
        · have hy_lt : i.val - d1N < mY := by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega
          have hiq_lt : i.val + q0 < mX := by omega
          have hy_eq := hd1star.1.2 i.val (by omega) (i.val - d1N) hy_lt (by dsimp [d1N]; omega)
          have hx_eq := hd2star.1.2 (i.val + q0) hiq_lt (i.val - d1N) hy_lt (by dsimp [d1N, d2N, q0]; omega)
          have hiq_st : X ⟨i.val + q0, hiq_lt⟩ = .star := by
            rw [hx_eq, ← hy_eq]; exact hust
          have hx_dist2 := hmin.2 (.inl ⟨i.val + q0, hiq_lt⟩) hiq_st
          dsimp [vslotDist2, slotDist] at hx_dist2
          omega
      omega
  rcases hmin.1 with ⟨u₀, hu0st, hu0dist⟩
  have hwit : ∃ u' : VSlot (mX - q0) mY,
      pairAt (r3X' q0 X) Y u' = .star ∧ vslotDist2 (mX - q0) mY u' ≤ dstar := by
    cases u₀ with
    | inr j =>
      dsimp [vslotDist2] at hu0dist ⊢
      exact ⟨.inr j, hu0st, Nat.le_of_eq hu0dist⟩
    | inl i =>
      have hi_lt := i.isLt
      dsimp [vslotDist2, slotDist] at hu0dist
      by_cases hi1 : i.val < mX - q0
      · by_cases hleft : i.val = dstar
        · refine ⟨.inl ⟨i.val, hi1⟩, hu0st, ?_⟩
          dsimp [vslotDist2, slotDist]; omega
        · have hge_r := hge_dstar (.inl ⟨i.val, hi1⟩) hu0st
          dsimp [vslotDist2, slotDist] at hge_r
          omega
      · by_cases hi2 : i.val < d2N
        · omega
        · have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (i := i.val) (by omega) hi_lt
          refine ⟨.inl ⟨i.val - q0, hsf.1⟩, ?_, ?_⟩
          · dsimp [pairAt]
            change r3X' q0 X ⟨i.val - (d₂.toNat - d₁.toNat), _⟩ = .star
            rw [hsf.2]; exact hu0st
          · dsimp [vslotDist2, slotDist]; omega
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩

theorem r3_fmX_transfer {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    0 < p - (d₂.toNat - d₁.toNat) ∧
      FullMatch1 (r3X' (d₂.toNat - d₁.toNat) X) (p - (d₂.toNat - d₁.toNat)) := by
  have hpb := hp_bnd p hp0 hfm
  let q0 := d₂.toNat - d₁.toNat
  refine ⟨by omega, ?_⟩
  intro i hi
  have hip : i + p < mX := by omega
  have hi_ge : d₂.toNat ≤ i + p := by omega
  have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hi_ge hip
  have heq := hfm i hip
  have hidx : (⟨i + p - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨i + (p - q0), hi⟩ :=
    Fin.ext (by dsimp [q0]; omega)
  have heq' : r3X' q0 X ⟨i + (p - q0), hi⟩ = X ⟨i + p, hip⟩ := by
    rw [← hidx]; exact hsf.2
  dsimp [r3X', r4Y']
  exact heq.trans heq'.symm

theorem r3_fmc_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {q0 : Nat} {d : Int} (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r3X' q0 X) Y d := by
  intro x hx y hy hrel
  dsimp [r3X', r4Y']
  exact hfc.2 x (by omega) y hy hrel

theorem r3_fmc_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {d : Int} (hd : d₂ ≤ d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r3X' (d₂.toNat - d₁.toNat) X) Y (d - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  intro x hx y hy hrel
  let q0 := d₂.toNat - d₁.toNat
  have hxq_ge : d₂.toNat ≤ x + q0 := by dsimp [q0]; omega
  have hxq_lt : x + q0 < mX := by dsimp [q0] at *; omega
  have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxq_ge hxq_lt
  have hidx : (⟨x + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x, hx⟩ :=
    Fin.ext (by dsimp [q0]; omega)
  have heq_r : r3X' q0 X ⟨x, hx⟩ = X ⟨x + q0, hxq_lt⟩ := by
    rw [← hidx]; exact hsf.2
  exact heq_r.trans (hfc.2 (x + q0) hxq_lt y hy (by dsimp [q0]; omega))

/-- Suffix contraction of `Y` for `R3_C2` Case 1: drop `[0, q0)` where `q0 = d₂.toNat - d₁.toNat`. -/
def r3Y' {mY q : Nat} (q0 : Nat) (Y : PWord mY q) : PWord (mY - q0) q :=
  fun j => Y ⟨j.val + q0, by omega⟩

theorem r3_Y_prefix_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {j : Nat} (hj_lt : j < mX - d₂.toNat) :
    j < mY - (d₂.toNat - d₁.toNat) ∧
      r3Y' (d₂.toNat - d₁.toNat) Y ⟨j, by omega⟩ = Y ⟨j, by omega⟩ := by
  let q0 := d₂.toNat - d₁.toNat
  have hxq_lt : j + q0 < mY := by dsimp [q0]; omega
  refine ⟨by omega, ?_⟩
  have hx_lt : j + d₂.toNat < mX := by omega
  have h1 := hfc1.2 (j + d₂.toNat) hx_lt (j + q0) hxq_lt (by dsimp [q0]; omega)
  have h2 := hfc2.2 (j + d₂.toNat) hx_lt j (by omega) (by omega)
  dsimp [r3Y']
  exact h1.symm.trans h2

theorem r3_refine_min_pair {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (_hmYX : mY ≤ mX) (ht : TriggerR3_C2 X Y) :
    (∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d) ∧
    ∃ d₁' d₂' : Int, (mX : Int) - mY < d₁' ∧ d₁' < d₂' ∧
      StarCrossShift X Y d₁' ∧ StarCrossShift X Y d₂' ∧
      (∀ d : Int, (mX : Int) - mY < d → d < d₁' → ¬ StarCrossShift X Y d) ∧
      (∀ d : Int, d₁' < d → d < d₂' → ¬ StarCrossShift X Y d) ∧
      (∀ p : Nat, 0 < p → FullMatch1 X p → d₂' < (p : Int)) := by
  rcases ht with ⟨hno_mid, d₁, d₂, hd1_M, hd12, hd1star, _hd2star, _hno_bet, hp_bnd⟩
  let base : Int := (mX : Int) - mY
  let P1 : Nat → Prop := fun k => 0 < k ∧ StarCrossShift X Y (base + (k : Int))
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
  let P2 : Nat → Prop := fun k => 0 < k ∧ StarCrossShift X Y (d₁' + (k : Int))
  have hP2 : ∃ k : Nat, P2 k := ⟨(d₂ - d₁').toNat, by omega, by
    have heq : d₁' + ((d₂ - d₁').toNat : Int) = d₂ := by omega
    rw [heq]; exact _hd2star⟩
  rcases exists_min_nat hP2 with ⟨k₂, ⟨hk2_0, hd2'_sc⟩, hk2_min⟩
  let d₂' : Int := d₁' + (k₂ : Int)
  have hd2'_lt : d₁' < d₂' := by dsimp [d₂']; omega
  have hd2'_le : d₂' ≤ d₂ := by
    have hle := hk2_min (d₂ - d₁').toNat ⟨by omega, by
      have heq : d₁' + ((d₂ - d₁').toNat : Int) = d₂ := by omega
      rw [heq]; exact _hd2star⟩
    dsimp [d₂'] at *; omega
  refine ⟨hno_mid, d₁', d₂', hd1'_M, hd2'_lt, hd1'_sc, hd2'_sc, ?_, ?_, ?_⟩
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

theorem r3_no_cross_lt_d1 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ : Int} (_hd1_M : (mX : Int) - mY < d₁)
    (hd1star : StarCrossShift X Y d₁)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    {d : Int} (hd_gt : (mX : Int) - mY < d) (hd_lt : d < d₁) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hd1star with ⟨_, i₁, j₁, hij, _, hj₁⟩
  let x₀ : Nat := j₁.val + d.toNat
  have hi1_lt := i₁.isLt
  have hx0_lt : x₀ < mX := by dsimp [x₀]; omega
  have heq := hfc.2 x₀ hx0_lt j₁.val j₁.isLt (by dsimp [x₀]; omega)
  exact hno_lt d hd_gt hd_lt ⟨hfc, ⟨x₀, hx0_lt⟩, j₁, by dsimp [x₀]; omega, heq.trans hj₁, hj₁⟩

theorem r3_fmX_of_neg_cross {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ delta : Int} (hd1_M : (mX : Int) - mY < d₁) (hd_neg : delta < 0)
    (hfc1 : FullMatchCross X Y d₁) (hfc : FullMatchCross X Y delta) :
    FullMatch1 X (d₁ - delta).toNat := by
  let p : Nat := (d₁ - delta).toNat
  intro k hk
  let y : Nat := k + (-delta).toNat
  have hy_lt : y < mY := by dsimp [y, p] at hk ⊢; omega
  have hL := hfc.2 k (by omega) y hy_lt (by dsimp [y]; omega)
  have hR := hfc1.2 (k + p) hk y hy_lt (by dsimp [y, p]; omega)
  exact hL.trans hR.symm

/-! ### Simultaneous Contraction `(r3X' q0 X, r3Y' q0 Y)` for R3_C2 Case 1 -/

theorem r3_sim_min_new {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂) :
    HasMinStarDist2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar ∧
      2 * dstar + 1 ≤ mY - (d₂.toNat - d₁.toNat) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hrem := r3_rem_ge hmin hmYX hd1_M hd12 hd2star
  have hmYq : 2 * dstar + 1 ≤ mY - q0 := by dsimp [d1N, d2N, q0]; omega
  have hge_dstar : ∀ u : VSlot (mX - q0) (mY - q0),
      pairAt (r3X' q0 X) (r3Y' q0 Y) u = .star → dstar ≤ vslotDist2 (mX - q0) (mY - q0) u := by
    intro u hust
    cases u with
    | inl i =>
      dsimp [pairAt, r3X', r4Y'] at hust
      have hi_lt := i.isLt
      have hx_dist := hmin.2 (.inl ⟨i.val, by omega⟩) hust
      dsimp [vslotDist2, slotDist] at hx_dist ⊢
      have hleft : dstar ≤ i.val := by omega
      have hright : dstar ≤ (mX - q0) - 1 - i.val := by
        by_cases hid1 : i.val < d1N
        · omega
        · have hy_lt : i.val - d1N < mY := by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega
          have hiq_lt : i.val + q0 < mX := by omega
          have hy_eq := hd1star.1.2 i.val (by omega) (i.val - d1N) hy_lt (by dsimp [d1N]; omega)
          have hx_eq := hd2star.1.2 (i.val + q0) hiq_lt (i.val - d1N) hy_lt (by dsimp [d1N, d2N, q0]; omega)
          have hiq_st : X ⟨i.val + q0, hiq_lt⟩ = .star := by
            rw [hx_eq, ← hy_eq]; exact hust
          have hx_dist2 := hmin.2 (.inl ⟨i.val + q0, hiq_lt⟩) hiq_st
          dsimp [vslotDist2, slotDist] at hx_dist2
          omega
      omega
    | inr j =>
      dsimp [pairAt, r3Y'] at hust
      have hj_lt := j.isLt
      have hy_dist := hmin.2 (.inr ⟨j.val + q0, by omega⟩) hust
      dsimp [vslotDist2, slotDist] at hy_dist ⊢
      have hright : dstar ≤ (mY - q0) - 1 - j.val := by omega
      have hleft : dstar ≤ j.val := by
        by_cases hjd : j.val < mX - d2N
        · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (j := j.val) (by dsimp [d2N] at hjd; omega)
          have hst0 : Y ⟨j.val, by dsimp [d1N, d2N, q0] at *; omega⟩ = .star := by
            have heq := hpf.2
            dsimp [r3Y'] at heq
            have hidx : (⟨j.val + q0, by omega⟩ : Fin mY) = ⟨j.val + (d₂.toNat - d₁.toNat), by omega⟩ := rfl
            rw [← heq]; exact hust
          have hy_dist0 := hmin.2 (.inr ⟨j.val, by dsimp [d1N, d2N, q0] at *; omega⟩) hst0
          dsimp [vslotDist2, slotDist] at hy_dist0
          omega
        · dsimp [d2N] at hjd; omega
      omega
  rcases hmin.1 with ⟨u₀, hu0st, hu0dist⟩
  have hwit : ∃ u' : VSlot (mX - q0) (mY - q0),
      pairAt (r3X' q0 X) (r3Y' q0 Y) u' = .star ∧ vslotDist2 (mX - q0) (mY - q0) u' ≤ dstar := by
    cases u₀ with
    | inl i =>
      have hi_lt := i.isLt
      dsimp [vslotDist2, slotDist] at hu0dist
      by_cases hi1 : i.val < mX - q0
      · by_cases hleft : i.val = dstar
        · refine ⟨.inl ⟨i.val, hi1⟩, hu0st, ?_⟩
          dsimp [vslotDist2, slotDist]; omega
        · have hge_r := hge_dstar (.inl ⟨i.val, hi1⟩) hu0st
          dsimp [vslotDist2, slotDist] at hge_r
          omega
      · by_cases hi2 : i.val < d2N
        · omega
        · have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (i := i.val) (by omega) hi_lt
          refine ⟨.inl ⟨i.val - q0, hsf.1⟩, ?_, ?_⟩
          · dsimp [pairAt]
            change r3X' q0 X ⟨i.val - (d₂.toNat - d₁.toNat), _⟩ = .star
            rw [hsf.2]; exact hu0st
          · dsimp [vslotDist2, slotDist]; omega
    | inr j =>
      have hj_lt := j.isLt
      dsimp [vslotDist2, slotDist] at hu0dist
      by_cases hj1 : j.val < mX - d2N
      · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (j := j.val) (by dsimp [d2N] at hj1; omega)
        refine ⟨.inr ⟨j.val, hpf.1⟩, ?_, ?_⟩
        · dsimp [pairAt]
          change r3Y' q0 Y ⟨j.val, hpf.1⟩ = .star
          rw [hpf.2]; exact hu0st
        · dsimp [vslotDist2, slotDist]; omega
      · by_cases hj2 : j.val < q0
        · dsimp [d1N, d2N, q0] at hj1 hj2; omega
        · refine ⟨.inr ⟨j.val - q0, by omega⟩, ?_, ?_⟩
          · dsimp [pairAt, r3Y']
            have hidx : (⟨j.val - q0 + q0, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
            rw [hidx]; exact hu0st
          · by_cases hright : mY - 1 - j.val = dstar
            · dsimp [vslotDist2, slotDist]; omega
            · have hleft : j.val = dstar := by omega
              have hge_l := hge_dstar (.inr ⟨j.val - q0, by omega⟩) (by
                dsimp [pairAt, r3Y']
                have hidx : (⟨j.val - q0 + q0, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
                rw [hidx]; exact hu0st)
              dsimp [vslotDist2, slotDist] at hge_l
              omega
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩, hmYq⟩

theorem r3_sim_fmY_same {mY q q0 p : Nat} {Y : PWord mY q}
    (hfm : FullMatch1 Y p) : FullMatch1 (r3Y' q0 Y) p := by
  intro j hj
  dsimp [r3Y']
  have heq := hfm (j + q0) (by omega)
  have hidx : (⟨j + q0 + p, by omega⟩ : Fin mY) = ⟨j + p + q0, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx] at heq
  exact heq

theorem r3_sim_fmY_transfer {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂) (hd2_lt : d₂.toNat < mX)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 Y p) :
    0 < p - (d₂.toNat - d₁.toNat) ∧
      FullMatch1 (r3Y' (d₂.toNat - d₁.toNat) Y) (p - (d₂.toNat - d₁.toNat)) := by
  have hpY := hpY_bnd p hp0 hfm
  let q0 := d₂.toNat - d₁.toNat
  refine ⟨by omega, ?_⟩
  intro k hk
  have hk_rem : k < mX - d₂.toNat := by omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hk_rem
  have hkp : k + p < mY := by omega
  have heq := hfm k hkp
  have heqL : r3Y' q0 Y ⟨k, by dsimp [q0] at *; omega⟩ = Y ⟨k, by omega⟩ := hpf.2
  have heqR : r3Y' q0 Y ⟨k + (p - q0), hk⟩ = Y ⟨k + p, hkp⟩ := by
    dsimp [r3Y']
    have hidx : (⟨k + (p - q0) + q0, by omega⟩ : Fin mY) = ⟨k + p, hkp⟩ := Fin.ext (by dsimp [q0]; omega)
    rw [hidx]
  rw [heqL, heqR]
  exact heq

theorem r3_sim_fmc_shift {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {q0 : Nat} {delta : Int} (hfc : FullMatchCross X Y delta) :
    SoftFullMatchCross (r3X' q0 X) (r3Y' q0 Y) (delta + (q0 : Int)) := by
  intro x hx y hy hrel
  dsimp [r3X', r4Y', r3Y']
  exact hfc.2 x (by omega) (y + q0) (by omega) (by omega)

theorem r3_sim_fmc_d1 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂) :
    SoftFullMatchCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) d₁ := by
  intro x hx y hy hrel
  let q0 := d₂.toNat - d₁.toNat
  have hy_rem : y < mX - d₂.toNat := by omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have heqR : r3Y' q0 Y ⟨y, hy⟩ = Y ⟨y, by omega⟩ := hpf.2
  dsimp [r3X', r4Y']
  rw [heqR]
  exact hfc1.2 x (by omega) y (by omega) hrel

theorem r3_sim_fmc_R_same {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {delta : Int} (hd : d₂ ≤ delta) (hfc : FullMatchCross X Y delta) :
    SoftFullMatchCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) delta := by
  intro x hx y hy hrel
  let q0 := d₂.toNat - d₁.toNat
  have hy_rem : y < mX - d₂.toNat := by omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have heqR : r3Y' q0 Y ⟨y, hy⟩ = Y ⟨y, by omega⟩ := hpf.2
  dsimp [r3X', r4Y']
  rw [heqR]
  exact hfc.2 x (by omega) y (by omega) hrel

theorem r3_sim_fmc_R_sub {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {delta : Int} (hd : d₂ ≤ delta) (hfc : FullMatchCross X Y delta) :
    SoftFullMatchCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y)
      (delta - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  intro x hx y hy hrel
  let q0 := d₂.toNat - d₁.toNat
  have hxq_ge : d₂.toNat ≤ x + q0 := by dsimp [q0]; omega
  have hxq_lt : x + q0 < mX := by dsimp [q0] at *; omega
  have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxq_ge hxq_lt
  have hidx : (⟨x + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x, hx⟩ := Fin.ext (by dsimp [q0]; omega)
  have heqL : r3X' q0 X ⟨x, hx⟩ = X ⟨x + q0, hxq_lt⟩ := by rw [← hidx]; exact hsf.2
  have hy_rem : y < mX - d₂.toNat := by dsimp [q0] at *; omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have heqR : r3Y' q0 Y ⟨y, hy⟩ = Y ⟨y, by omega⟩ := hpf.2
  rw [heqL, heqR]
  exact hfc.2 (x + q0) hxq_lt y (by omega) (by dsimp [q0]; omega)

def R3InGap (d1N d2N mX mY : Nat) : VSlot mX mY → Prop
  | .inl i => mX - (d2N - d1N) ≤ i.val ∧ i.val < d2N
  | .inr j => mX - d2N ≤ j.val ∧ j.val < d2N - d1N

theorem r3_sim_gap_unreachable {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {w : VSlot mX mY} (hr : Reach2 X Y dstar w) :
    ¬ R3InGap d₁.toNat d₂.toNat mX mY w := by
  have hrem := r3_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  induction hr with
  | shell u _ hud =>
    cases u with
    | inl i =>
      have hi_lt := i.isLt
      dsimp [R3InGap, vslotDist2, slotDist] at hud ⊢
      omega
    | inr j =>
      have hj_lt := j.isLt
      dsimp [R3InGap, vslotDist2, slotDist] at hud ⊢
      omega
  | step a b _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i', j', delta, hfc, hrel, hpair⟩
    · have hpb := hp_bnd p hp0 hfm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp [R3InGap]; have := i₂.isLt; omega)
    · have hpY := hpY_bnd p hp0 hfm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp [R3InGap]; have := j₂.isLt; omega)
    · have hi_lt := i'.isLt; have hj_lt := j'.isLt
      by_cases hd_neg : delta < 0
      · have hfmX := r3_fmX_of_neg_cross hmYX hd1_M hd_neg hd1star.1 hfc
        have hpb := hp_bnd (d₁ - delta).toNat (by omega) hfmX
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [R3InGap]; omega)
      · by_cases hd_mid : delta ≤ (mX : Int) - mY
        · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
        · by_cases hd_lt1 : delta < d₁
          · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
          · by_cases hd_eq1 : delta = d₁
            · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · intro hbad; apply ih; dsimp [R3InGap] at hbad ⊢; omega
              · intro hbad; apply ih; dsimp [R3InGap] at hbad ⊢; omega
            · by_cases hd_lt2 : delta < d₂
              · exact absurd hfc (r3_no_cross_between hmYX hd1_M hd2star hno_bet (by omega) hd_lt2)
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [R3InGap]; omega)

theorem r3_sim_gap_nostar {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {w : VSlot mX mY} (hgap : R3InGap d₁.toNat d₂.toNat mX mY w) :
    pairAt X Y w ≠ .star := by
  have hrem := r3_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  intro hw_st
  have hwalk : ∀ {z : VSlot mX mY}, StarConn X Y w z → R3InGap d₁.toNat d₂.toNat mX mY z := by
    intro z hsc
    induction hsc with
    | refl _ => exact hgap
    | @step a b _ hedge _ ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i', j', delta, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp [R3InGap] at ih; omega
        · dsimp [R3InGap] at ih; have := i₂.isLt; omega
      · have hpY := hpY_bnd p hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp [R3InGap] at ih; omega
        · dsimp [R3InGap] at ih; have := j₂.isLt; omega
      · have hi_lt := i'.isLt; have hj_lt := j'.isLt
        by_cases hd_neg : delta < 0
        · have hfmX := r3_fmX_of_neg_cross hmYX hd1_M hd_neg hd1star.1 hfc
          have hpb := hp_bnd (d₁ - delta).toNat (by omega) hfmX
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [R3InGap] at ih; omega)
        · by_cases hd_mid : delta ≤ (mX : Int) - mY
          · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
          · by_cases hd_lt1 : delta < d₁
            · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
            · by_cases hd_eq1 : delta = d₁
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  (dsimp [R3InGap] at ih ⊢; omega)
              · by_cases hd_lt2 : delta < d₂
                · exact absurd hfc (r3_no_cross_between hmYX hd1_M hd2star hno_bet (by omega) hd_lt2)
                · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [R3InGap] at ih; omega)
  rcases hd2star with ⟨_, i₂, j₂, hij, _, hj₂⟩
  have hi2_lt := i₂.isLt
  have hbad := hwalk (hinv.hsconn w (.inr j₂) hw_st hj₂)
  dsimp [R3InGap] at hbad
  omega

private theorem r3_sim_softReach_X_L_to_R {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {i : Nat} (hi_ge : d₂.toNat ≤ i) (hi_lt : i < mX - (d₂.toNat - d₁.toNat))
    (hr : SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inl ⟨i, hi_lt⟩)) :
    SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inl ⟨i - (d₂.toNat - d₁.toNat), by omega⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hy_rem : i - d₂.toNat < mX - d₂.toNat := by omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have hnqY : ∀ j : Fin (mY - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inr j) ≠ .qmark := fun j =>
    hnq (.inr ⟨j.val + q0, by omega⟩)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inl k) ≠ .qmark := fun k =>
    hnq (.inl ⟨k.val, by omega⟩)
  have h1 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inr ⟨i - d₂.toNat, hpf.1⟩) := by
    refine .step (.inl ⟨i, hi_lt⟩) (.inr ⟨i - d₂.toNat, hpf.1⟩) hr ?_ (hnqY _)
    exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₂.toNat, hpf.1⟩, d₂,
      r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
  refine .step (.inr ⟨i - d₂.toNat, hpf.1⟩) (.inl ⟨i - q0, by omega⟩) h1 ?_ (hnqX _)
  exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₂.toNat, hpf.1⟩, d₁,
    r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
    by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)

private theorem r3_sim_softReach_X_R_to_L {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {i : Nat} (hi_ge : d₂.toNat ≤ i) (hi_lt : i < mX - (d₂.toNat - d₁.toNat))
    (hr : SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inl ⟨i - (d₂.toNat - d₁.toNat), by omega⟩)) :
    SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inl ⟨i, hi_lt⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hy_rem : i - d₂.toNat < mX - d₂.toNat := by omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have hnqY : ∀ j : Fin (mY - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inr j) ≠ .qmark := fun j =>
    hnq (.inr ⟨j.val + q0, by omega⟩)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inl k) ≠ .qmark := fun k =>
    hnq (.inl ⟨k.val, by omega⟩)
  have h1 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inr ⟨i - d₂.toNat, hpf.1⟩) := by
    refine .step (.inl ⟨i - q0, by omega⟩) (.inr ⟨i - d₂.toNat, hpf.1⟩) hr ?_ (hnqY _)
    exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₂.toNat, hpf.1⟩, d₁,
      r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
      by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
  refine .step (.inr ⟨i - d₂.toNat, hpf.1⟩) (.inl ⟨i, hi_lt⟩) h1 ?_ (hnqX _)
  exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₂.toNat, hpf.1⟩, d₂,
    r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
    by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)

private theorem r3_sim_softReach_Y_L_to_R {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {j : Nat} (hj_ge : d₂.toNat - d₁.toNat ≤ j) (hj_lt : j < mX - d₂.toNat)
    (hj_sub : j < mY - (d₂.toNat - d₁.toNat))
    (hr : SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inr ⟨j, hj_sub⟩)) :
    SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inr ⟨j - (d₂.toNat - d₁.toNat), by omega⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hx_lt : j + d₁.toNat < mX - q0 := by dsimp [q0]; omega
  have hnqY : ∀ k : Fin (mY - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inr k) ≠ .qmark := fun k =>
    hnq (.inr ⟨k.val + q0, by omega⟩)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inl k) ≠ .qmark := fun k =>
    hnq (.inl ⟨k.val, by omega⟩)
  have h1 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inl ⟨j + d₁.toNat, hx_lt⟩) := by
    refine .step (.inr ⟨j, hj_sub⟩) (.inl ⟨j + d₁.toNat, hx_lt⟩) hr ?_ (hnqX _)
    exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j, hj_sub⟩, d₁,
      r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
      by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
  refine .step (.inl ⟨j + d₁.toNat, hx_lt⟩) (.inr ⟨j - q0, by omega⟩) h1 ?_ (hnqY _)
  exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j - q0, by omega⟩, d₂,
    r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
    by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)

private theorem r3_sim_softReach_Y_R_to_L {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {j : Nat} (hj_ge : d₂.toNat - d₁.toNat ≤ j) (hj_lt : j < mX - d₂.toNat)
    (hj_sub : j < mY - (d₂.toNat - d₁.toNat))
    (hr : SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inr ⟨j - (d₂.toNat - d₁.toNat), by omega⟩)) :
    SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar
      (.inr ⟨j, hj_sub⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hx_lt : j + d₁.toNat < mX - q0 := by dsimp [q0]; omega
  have hnqY : ∀ k : Fin (mY - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inr k) ≠ .qmark := fun k =>
    hnq (.inr ⟨k.val + q0, by omega⟩)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inl k) ≠ .qmark := fun k =>
    hnq (.inl ⟨k.val, by omega⟩)
  have h1 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inl ⟨j + d₁.toNat, hx_lt⟩) := by
    refine .step (.inr ⟨j - q0, by omega⟩) (.inl ⟨j + d₁.toNat, hx_lt⟩) hr ?_ (hnqX _)
    exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j - q0, by omega⟩, d₂,
      r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
      by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
  refine .step (.inl ⟨j + d₁.toNat, hx_lt⟩) (.inr ⟨j, hj_sub⟩) h1 ?_ (hnqY _)
  exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j, hj_sub⟩, d₁,
    r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)

private def R3SimReachProp {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar d1N d2N : Nat) (hremY : mX - d2N ≤ mY - (d2N - d1N)) : VSlot mX mY → Prop
  | .inl i =>
    ¬ R3InGap d1N d2N mX mY (.inl i) ∧
    (∀ (hi1 : i.val < mX - (d2N - d1N)),
      SoftReach2 (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) dstar (.inl ⟨i.val, hi1⟩)) ∧
    (∀ (hi2 : d2N ≤ i.val),
      SoftReach2 (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) dstar (.inl ⟨i.val - (d2N - d1N), by omega⟩))
  | .inr j =>
    ¬ R3InGap d1N d2N mX mY (.inr j) ∧
    (∀ (hj1 : j.val < mX - d2N),
      SoftReach2 (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) dstar (.inr ⟨j.val, by omega⟩)) ∧
    (∀ (hj2 : d2N - d1N ≤ j.val),
      SoftReach2 (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) dstar (.inr ⟨j.val - (d2N - d1N), by omega⟩))

theorem r3_sim_reach2_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {u : VSlot (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    (hr : Reach2 X Y dstar (match u with
      | .inl i => .inl ⟨i.val, by omega⟩
      | .inr j => .inr ⟨j.val + (d₂.toNat - d₁.toNat), by omega⟩)) :
    SoftReach2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) dstar u := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hrem := r3_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  have hnqY : ∀ j : Fin (mY - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inr j) ≠ .qmark := fun j =>
    hinv.hnq (.inr ⟨j.val + q0, by omega⟩)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r3X' q0 X) (r3Y' q0 Y) (.inl k) ≠ .qmark := fun k =>
    hinv.hnq (.inl ⟨k.val, by omega⟩)
  have hwalk : ∀ {w : VSlot mX mY}, Reach2 X Y dstar w →
      R3SimReachProp X Y dstar d1N d2N (by dsimp [d1N, d2N]; omega) w := by
    intro w hrw
    induction hrw with
    | shell v _ hud =>
      cases v with
      | inl i =>
        have hi_lt := i.isLt
        dsimp [vslotDist2, slotDist] at hud
        refine ⟨by dsimp [R3InGap]; omega, ?_, ?_⟩
        · intro hi1
          refine .shell (.inl ⟨i.val, hi1⟩) (hnqX _) ?_
          dsimp [vslotDist2, slotDist]; omega
        · intro hi2
          refine .shell (.inl ⟨i.val - q0, by omega⟩) (hnqX _) ?_
          dsimp [vslotDist2, slotDist]; omega
      | inr j =>
        have hj_lt := j.isLt
        dsimp [vslotDist2, slotDist] at hud
        refine ⟨by dsimp [R3InGap]; omega, ?_, ?_⟩
        · intro hj1
          refine .shell (.inr ⟨j.val, by omega⟩) (hnqY _) ?_
          dsimp [vslotDist2, slotDist]; omega
        · intro hj2
          refine .shell (.inr ⟨j.val - q0, by omega⟩) (hnqY _) ?_
          dsimp [vslotDist2, slotDist]; omega
    | step a b hrb hedge _ ih =>
      have hnotgap_b : ¬ R3InGap d1N d2N mX mY b :=
        r3_sim_gap_unreachable hinv hmYX hd1_M hd12 hd1star hd2star hno_mid hno_lt hno_bet hp_bnd hpY_bnd
          (.step a b hrb hedge (by cases b <;> exact hinv.hnq _))
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i', j', delta, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := r3_fmX_transfer hmYX hd1_M hd12 hd1star.1 hd2star.1 hp_bnd hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
          have hi2_ge : d2N ≤ i₂.val := by dsimp [d2N]; omega
          have hr2 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inl ⟨i₂.val - q0, by omega⟩) := by
            refine .step (.inl ⟨i₁.val, hi1_bnd⟩) (.inl ⟨i₂.val - q0, by omega⟩)
              (ih.2.1 hi1_bnd) ?_ (hnqX _)
            exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩
          refine ⟨hnotgap_b, ?_, fun _ => hr2⟩
          intro hi2_lt'
          exact r3_sim_softReach_X_R_to_L hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
            hi2_ge hi2_lt' hr2
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi2_ge : d2N ≤ i₂.val := by dsimp [d2N]; omega
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
          have hr1 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inl ⟨i₁.val, hi1_bnd⟩) := by
            refine .step (.inl ⟨i₂.val - q0, by omega⟩) (.inl ⟨i₁.val, hi1_bnd⟩)
              (ih.2.2 hi2_ge) ?_ (hnqX _)
            exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩
          refine ⟨hnotgap_b, fun _ => hr1, ?_⟩
          intro hi1_ge
          exact r3_sim_softReach_X_L_to_R hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
            hi1_ge hi1_bnd hr1
      · have hpY := hpY_bnd p hp0 hfm
        have hfm' := r3_sim_fmY_transfer hmYX hd1_M hd12 hrem.1 hd1star.1 hd2star.1 hpY_bnd hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hj1_lt := j₁.isLt; have hj2_lt := j₂.isLt
          have hj1_rem : j₁.val < mX - d2N := by dsimp [d2N]; omega
          have hj2_ge : q0 ≤ j₂.val := by dsimp [d1N, d2N, q0]; omega
          have hr2 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inr ⟨j₂.val - q0, by omega⟩) := by
            refine .step (.inr ⟨j₁.val, by omega⟩) (.inr ⟨j₂.val - q0, by omega⟩)
              (ih.2.1 hj1_rem) ?_ (hnqY _)
            exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
          refine ⟨hnotgap_b, ?_, fun _ => hr2⟩
          intro hj2_rem
          exact r3_sim_softReach_Y_R_to_L hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
            hj2_ge hj2_rem (by omega) hr2
        · have hj1_lt := j₁.isLt; have hj2_lt := j₂.isLt
          have hj2_ge : q0 ≤ j₂.val := by dsimp [d1N, d2N, q0]; omega
          have hj1_rem : j₁.val < mX - d2N := by dsimp [d2N]; omega
          have hr1 : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inr ⟨j₁.val, by omega⟩) := by
            refine .step (.inr ⟨j₂.val - q0, by omega⟩) (.inr ⟨j₁.val, by omega⟩)
              (ih.2.2 hj2_ge) ?_ (hnqY _)
            exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
          refine ⟨hnotgap_b, fun _ => hr1, ?_⟩
          intro hj1_ge
          exact r3_sim_softReach_Y_L_to_R hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
            hj1_ge hj1_rem (by omega) hr1
      · have hi_lt := i'.isLt; have hj_lt := j'.isLt
        by_cases hd_neg : delta < 0
        · have hfmX := r3_fmX_of_neg_cross hmYX hd1_M hd_neg hd1star.1 hfc
          have hpb := hp_bnd (d₁ - delta).toNat (by omega) hfmX
          have hi_bnd : i'.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
          have hj_ge : q0 ≤ j'.val := by dsimp [d1N, d2N, q0]; omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hrR : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inr ⟨j'.val - q0, by omega⟩) := by
              refine .step (.inl ⟨i'.val, hi_bnd⟩) (.inr ⟨j'.val - q0, by omega⟩)
                (ih.2.1 hi_bnd) ?_ (hnqY _)
              exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val - q0, by omega⟩, delta + (q0 : Int),
                r3_sim_fmc_shift hfc, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
            refine ⟨hnotgap_b, ?_, fun _ => hrR⟩
            intro hj_rem
            exact r3_sim_softReach_Y_R_to_L hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
              hj_ge hj_rem (by omega) hrR
          · have hrL : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inl ⟨i'.val, hi_bnd⟩) := by
              refine .step (.inr ⟨j'.val - q0, by omega⟩) (.inl ⟨i'.val, hi_bnd⟩)
                (ih.2.2 hj_ge) ?_ (hnqX _)
              exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val - q0, by omega⟩, delta + (q0 : Int),
                r3_sim_fmc_shift hfc, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            refine ⟨hnotgap_b, fun _ => hrL, ?_⟩
            intro hi_ge
            exact r3_sim_softReach_X_L_to_R hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
              hi_ge hi_bnd hrL
        · by_cases hd_mid : delta ≤ (mX : Int) - mY
          · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
          · by_cases hd_lt1 : delta < d₁
            · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
            · by_cases hd_eq1 : delta = d₁
              · have hfc1' : FullMatchCross X Y d₁ := by rw [← hd_eq1]; exact hfc
                have hrel' : (i'.val : Int) - d₁ = (j'.val : Int) := by rw [← hd_eq1]; exact hrel
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · refine ⟨hnotgap_b, ?_, ?_⟩
                  · intro hj_rem
                    have hi_bnd : i'.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
                    refine .step (.inl ⟨i'.val, hi_bnd⟩) (.inr ⟨j'.val, by omega⟩)
                      (ih.2.1 hi_bnd) ?_ (hnqY _)
                    exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      hrel', Or.inl ⟨rfl, rfl⟩⟩)
                  · intro hj_ge
                    have hi_ge : d2N ≤ i'.val := by dsimp [d1N, d2N, q0] at hj_ge ⊢; omega
                    refine .step (.inl ⟨i'.val - q0, by omega⟩) (.inr ⟨j'.val - q0, by omega⟩)
                      (ih.2.2 hi_ge) ?_ (hnqY _)
                    exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val - q0, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                · refine ⟨hnotgap_b, ?_, ?_⟩
                  · intro hi_bnd
                    have hj_rem : j'.val < mX - d2N := by dsimp [d1N, d2N, q0] at hi_bnd ⊢; omega
                    refine .step (.inr ⟨j'.val, by omega⟩) (.inl ⟨i'.val, hi_bnd⟩)
                      (ih.2.1 hj_rem) ?_ (hnqX _)
                    exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      hrel', Or.inr ⟨rfl, rfl⟩⟩)
                  · intro hi_ge
                    have hj_ge : q0 ≤ j'.val := by dsimp [d1N, d2N, q0] at hi_ge ⊢; omega
                    refine .step (.inr ⟨j'.val - q0, by omega⟩) (.inl ⟨i'.val - q0, by omega⟩)
                      (ih.2.2 hj_ge) ?_ (hnqX _)
                    exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val - q0, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              · by_cases hd_lt2 : delta < d₂
                · exact absurd hfc (r3_no_cross_between hmYX hd1_M hd2star hno_bet (by omega) hd_lt2)
                · have hd_ge2 : d₂ ≤ delta := by omega
                  have hi_ge : d2N ≤ i'.val := by dsimp [d2N]; omega
                  have hj_rem : j'.val < mX - d2N := by omega
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hrL : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inr ⟨j'.val, by omega⟩) := by
                      refine .step (.inl ⟨i'.val - q0, by omega⟩) (.inr ⟨j'.val, by omega⟩)
                        (ih.2.2 hi_ge) ?_ (hnqY _)
                      exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val, by omega⟩, delta - (q0 : Int),
                        r3_sim_fmc_R_sub hmYX hd1_M hd12 hd1star.1 hd2star.1 hd_ge2 hfc,
                        by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                    refine ⟨hnotgap_b, fun _ => hrL, ?_⟩
                    intro hj_ge
                    exact r3_sim_softReach_Y_L_to_R hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
                      hj_ge hj_rem (by omega) hrL
                  · have hrR : SoftReach2 (r3X' q0 X) (r3Y' q0 Y) dstar (.inl ⟨i'.val - q0, by omega⟩) := by
                      refine .step (.inr ⟨j'.val, by omega⟩) (.inl ⟨i'.val - q0, by omega⟩)
                        (ih.2.1 hj_rem) ?_ (hnqX _)
                      exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val, by omega⟩, delta - (q0 : Int),
                        r3_sim_fmc_R_sub hmYX hd1_M hd12 hd1star.1 hd2star.1 hd_ge2 hfc,
                        by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
                    refine ⟨hnotgap_b, ?_, fun _ => hrR⟩
                    intro hi_bnd
                    exact r3_sim_softReach_X_R_to_L hinv.hnq hmYX hd1_M hd12 hd1star.1 hd2star.1
                      hi_ge hi_bnd hrR
  have hfin := hwalk hr
  cases u with
  | inl i => exact hfin.2.1 i.isLt
  | inr j =>
    have hsub := hfin.2.2 (by dsimp [d1N, d2N, q0]; omega)
    have hidx : (⟨j.val + q0 - q0, by omega⟩ : Fin (mY - q0)) = j := Fin.ext (by dsimp [q0]; omega)
    rw [← hidx]; exact hsub

private theorem r3_sim_softStar_X_L_to_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {u0 : VSlot (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    {i : Nat} (hi_ge : d₂.toNat ≤ i) (hi_lt : i < mX - (d₂.toNat - d₁.toNat))
    (hist : X ⟨i, by omega⟩ = .star)
    (hsc : SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inl ⟨i, hi_lt⟩)) :
    SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inl ⟨i - (d₂.toNat - d₁.toNat), by omega⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hy_rem : i - d₂.toNat < mX - d₂.toNat := by omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have hy_st : r3Y' q0 Y ⟨i - d₂.toNat, hpf.1⟩ = .star := by
    have heq := hfc2.2 i (by omega) (i - d₂.toNat) (by omega) (by omega)
    dsimp [q0] at *; rw [hpf.2, ← heq]; exact hist
  have hxq_st : r3X' q0 X ⟨i - q0, by omega⟩ = .star := by
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hi_ge (by omega)
    dsimp [q0]; rw [hsf.2]; exact hist
  have h1 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u0 (.inr ⟨i - d₂.toNat, hpf.1⟩) := by
    refine .step hsc ?_ hy_st
    exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₂.toNat, hpf.1⟩, d₂,
      r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
  refine .step h1 ?_ hxq_st
  exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₂.toNat, hpf.1⟩, d₁,
    r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
    by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)

private theorem r3_sim_softStar_X_R_to_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {u0 : VSlot (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    {i : Nat} (hi_ge : d₂.toNat ≤ i) (hi_lt : i < mX - (d₂.toNat - d₁.toNat))
    (hist : X ⟨i, by omega⟩ = .star)
    (hsc : SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inl ⟨i - (d₂.toNat - d₁.toNat), by omega⟩)) :
    SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inl ⟨i, hi_lt⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hy_rem : i - d₂.toNat < mX - d₂.toNat := by omega
  have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
  have hy_st : r3Y' q0 Y ⟨i - d₂.toNat, hpf.1⟩ = .star := by
    have heq := hfc2.2 i (by omega) (i - d₂.toNat) (by omega) (by omega)
    dsimp [q0] at *; rw [hpf.2, ← heq]; exact hist
  have hi_st : r3X' q0 X ⟨i, hi_lt⟩ = .star := hist
  have h1 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u0 (.inr ⟨i - d₂.toNat, hpf.1⟩) := by
    refine .step hsc ?_ hy_st
    exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₂.toNat, hpf.1⟩, d₁,
      r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
      by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
  refine .step h1 ?_ hi_st
  exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₂.toNat, hpf.1⟩, d₂,
    r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
    by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)

private theorem r3_sim_softStar_Y_L_to_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {u0 : VSlot (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    {j : Nat} (hj_ge : d₂.toNat - d₁.toNat ≤ j) (hj_lt : j < mX - d₂.toNat)
    (hj_sub : j < mY - (d₂.toNat - d₁.toNat))
    (hjst : Y ⟨j, by omega⟩ = .star)
    (hsc : SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inr ⟨j, hj_sub⟩)) :
    SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inr ⟨j - (d₂.toNat - d₁.toNat), by omega⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hx_lt : j + d₁.toNat < mX - q0 := by dsimp [q0]; omega
  have hx_st : r3X' q0 X ⟨j + d₁.toNat, hx_lt⟩ = .star := by
    have heq := hfc1.2 (j + d₁.toNat) (by omega) j (by omega) (by omega)
    dsimp [r3X', r4Y']; rw [heq]; exact hjst
  have hy_st : r3Y' q0 Y ⟨j - q0, by omega⟩ = .star := by
    dsimp [r3Y']
    have hidx : (⟨j - q0 + q0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext (by dsimp [q0]; omega)
    rw [hidx]; exact hjst
  have h1 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u0 (.inl ⟨j + d₁.toNat, hx_lt⟩) := by
    refine .step hsc ?_ hx_st
    exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j, hj_sub⟩, d₁,
      r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
      by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
  refine .step h1 ?_ hy_st
  exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j - q0, by omega⟩, d₂,
    r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
    by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)

private theorem r3_sim_softStar_Y_R_to_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {u0 : VSlot (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    {j : Nat} (hj_ge : d₂.toNat - d₁.toNat ≤ j) (hj_lt : j < mX - d₂.toNat)
    (hj_sub : j < mY - (d₂.toNat - d₁.toNat))
    (hjst : Y ⟨j, by omega⟩ = .star)
    (hsc : SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inr ⟨j - (d₂.toNat - d₁.toNat), by omega⟩)) :
    SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u0
      (.inr ⟨j, hj_sub⟩) := by
  let q0 := d₂.toNat - d₁.toNat
  have hx_lt : j + d₁.toNat < mX - q0 := by dsimp [q0]; omega
  have hx_st : r3X' q0 X ⟨j + d₁.toNat, hx_lt⟩ = .star := by
    have heq := hfc1.2 (j + d₁.toNat) (by omega) j (by omega) (by omega)
    dsimp [r3X', r4Y']; rw [heq]; exact hjst
  have hy_st : r3Y' q0 Y ⟨j, hj_sub⟩ = .star := by
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hj_lt
    dsimp [q0]; rw [hpf.2]; exact hjst
  have h1 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u0 (.inl ⟨j + d₁.toNat, hx_lt⟩) := by
    refine .step hsc ?_ hx_st
    exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j - q0, by omega⟩, d₂,
      r3_sim_fmc_R_same hmYX hd1_M hd12 hfc1 hfc2 (Int.le_refl d₂) hfc2,
      by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
  refine .step h1 ?_ hy_st
  exact Or.inr (Or.inr ⟨⟨j + d₁.toNat, hx_lt⟩, ⟨j, hj_sub⟩, d₁,
    r3_sim_fmc_d1 hmYX hd1_M hd12 hfc1 hfc2,
    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)

private def R3SimStarProp {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (d1N d2N : Nat) (hremY : mX - d2N ≤ mY - (d2N - d1N))
    (u0 : VSlot (mX - (d2N - d1N)) (mY - (d2N - d1N))) : VSlot mX mY → Prop
  | .inl i =>
    pairAt X Y (.inl i) = .star ∧
    ¬ R3InGap d1N d2N mX mY (.inl i) ∧
    (∀ (hi1 : i.val < mX - (d2N - d1N)),
      SoftStarConn (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) u0 (.inl ⟨i.val, hi1⟩)) ∧
    (∀ (hi2 : d2N ≤ i.val),
      SoftStarConn (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) u0 (.inl ⟨i.val - (d2N - d1N), by omega⟩))
  | .inr j =>
    pairAt X Y (.inr j) = .star ∧
    ¬ R3InGap d1N d2N mX mY (.inr j) ∧
    (∀ (hj1 : j.val < mX - d2N),
      SoftStarConn (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) u0 (.inr ⟨j.val, by omega⟩)) ∧
    (∀ (hj2 : d2N - d1N ≤ j.val),
      SoftStarConn (r3X' (d2N - d1N) X) (r3Y' (d2N - d1N) Y) u0 (.inr ⟨j.val - (d2N - d1N), by omega⟩))

theorem r3_sim_starConn_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {u v : VSlot (mX - (d₂.toNat - d₁.toNat)) (mY - (d₂.toNat - d₁.toNat))}
    (hust : pairAt (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u = .star)
    (hvst : pairAt (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) v = .star) :
    SoftStarConn (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) u v := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hrem := r3_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  let lift : VSlot (mX - q0) (mY - q0) → VSlot mX mY
    | .inl i => .inl ⟨i.val, by omega⟩
    | .inr j => .inr ⟨j.val + q0, by omega⟩
  have hust' : pairAt X Y (lift u) = .star := by cases u <;> exact hust
  have hvst' : pairAt X Y (lift v) = .star := by cases v <;> exact hvst
  have hsc := hinv.hsconn (lift u) (lift v) hust' hvst'
  have hwalk : ∀ {w : VSlot mX mY}, StarConn X Y (lift u) w →
      R3SimStarProp X Y d1N d2N (by dsimp [d1N, d2N]; omega) u w := by
    intro w hcw
    induction hcw with
    | refl _ =>
      cases u with
      | inl i =>
        have hi_lt := i.isLt
        refine ⟨hust', ?_, ?_, ?_⟩
        · intro hgap; dsimp [lift, R3InGap] at hgap; change mX - q0 ≤ i.val ∧ _ at hgap; omega
        · intro hi1
          have hidx : (⟨i.val, hi1⟩ : Fin (mX - q0)) = i := Fin.ext rfl
          rw [hidx]; exact .refl (.inl i) hust
        · intro hi2
          have hi2' : d2N ≤ i.val := by change d2N ≤ i.val at hi2; exact hi2
          exact r3_sim_softStar_X_L_to_R hmYX hd1_M hd12 hd1star.1 hd2star.1
            hi2' hi_lt hust (.refl (.inl i) hust)
      | inr j =>
        have hj_lt := j.isLt
        refine ⟨hust', ?_, ?_, ?_⟩
        · intro hgap; dsimp [lift, R3InGap] at hgap; change _ ∧ j.val + q0 < q0 at hgap; omega
        · intro hj1
          have hj1' : j.val + q0 < mX - d2N := by change j.val + q0 < mX - d2N at hj1; exact hj1
          exact r3_sim_softStar_Y_R_to_L hmYX hd1_M hd12 hd1star.1 hd2star.1
            (by omega) hj1' (by omega) hust (by
              have hidx : (⟨j.val + q0 - q0, by omega⟩ : Fin (mY - q0)) = j := Fin.ext (by dsimp [q0]; omega)
              rw [hidx]; exact .refl (.inr j) hust)
        · intro hj2
          have hidx : (⟨j.val + q0 - q0, by omega⟩ : Fin (mY - q0)) = j := Fin.ext (by dsimp [q0]; omega)
          rw [hidx]; exact .refl (.inr j) hust
    | @step a b _ hedge hwbst ih =>
      have hnotgap_b : ¬ R3InGap d1N d2N mX mY b := by
        intro hgap
        exact r3_sim_gap_nostar hinv hmYX hd1_M hd12 hd1star hd2star hno_mid hno_lt hno_bet
          hp_bnd hpY_bnd hgap hwbst
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i', j', delta, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := r3_fmX_transfer hmYX hd1_M hd12 hd1star.1 hd2star.1 hp_bnd hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
          have hi2_ge : d2N ≤ i₂.val := by dsimp [d2N]; omega
          have hsc2 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inl ⟨i₂.val - q0, by omega⟩) := by
            refine .step (ih.2.2.1 hi1_bnd) ?_ ?_
            · exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
                hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩
            · dsimp [pairAt]
              have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hi2_ge hi2_lt
              change r3X' q0 X ⟨i₂.val - (d₂.toNat - d₁.toNat), _⟩ = .star
              rw [hsf.2]; exact hwbst
          refine ⟨hwbst, hnotgap_b, ?_, fun _ => hsc2⟩
          intro hi2_lt'
          exact r3_sim_softStar_X_R_to_L hmYX hd1_M hd12 hd1star.1 hd2star.1
            hi2_ge hi2_lt' hwbst hsc2
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi2_ge : d2N ≤ i₂.val := by dsimp [d2N]; omega
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
          have hsc1 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inl ⟨i₁.val, hi1_bnd⟩) := by
            refine .step (ih.2.2.2 hi2_ge) ?_ hwbst
            exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩
          refine ⟨hwbst, hnotgap_b, fun _ => hsc1, ?_⟩
          intro hi1_ge
          exact r3_sim_softStar_X_L_to_R hmYX hd1_M hd12 hd1star.1 hd2star.1
            hi1_ge hi1_bnd hwbst hsc1
      · have hpY := hpY_bnd p hp0 hfm
        have hfm' := r3_sim_fmY_transfer hmYX hd1_M hd12 hrem.1 hd1star.1 hd2star.1 hpY_bnd hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hj1_lt := j₁.isLt; have hj2_lt := j₂.isLt
          have hj1_rem : j₁.val < mX - d2N := by dsimp [d2N]; omega
          have hj2_ge : q0 ≤ j₂.val := by dsimp [d1N, d2N, q0]; omega
          have hj2q_st : r3Y' q0 Y ⟨j₂.val - q0, by omega⟩ = .star := by
            dsimp [r3Y']
            have hidx : (⟨j₂.val - q0 + q0, by omega⟩ : Fin mY) = j₂ := Fin.ext (by dsimp [q0]; omega)
            rw [hidx]; exact hwbst
          have hsc2 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inr ⟨j₂.val - q0, by omega⟩) := by
            refine .step (ih.2.2.1 hj1_rem) ?_ hj2q_st
            exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
          refine ⟨hwbst, hnotgap_b, ?_, fun _ => hsc2⟩
          intro hj2_rem
          exact r3_sim_softStar_Y_R_to_L hmYX hd1_M hd12 hd1star.1 hd2star.1
            hj2_ge hj2_rem (by omega) hwbst hsc2
        · have hj1_lt := j₁.isLt; have hj2_lt := j₂.isLt
          have hj2_ge : q0 ≤ j₂.val := by dsimp [d1N, d2N, q0]; omega
          have hj1_rem : j₁.val < mX - d2N := by dsimp [d2N]; omega
          have hj1_st : r3Y' q0 Y ⟨j₁.val, by omega⟩ = .star := by
            have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hj1_rem
            dsimp [q0]; rw [hpf.2]; exact hwbst
          have hsc1 : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inr ⟨j₁.val, by omega⟩) := by
            refine .step (ih.2.2.2 hj2_ge) ?_ hj1_st
            exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
          refine ⟨hwbst, hnotgap_b, fun _ => hsc1, ?_⟩
          intro hj1_ge
          exact r3_sim_softStar_Y_L_to_R hmYX hd1_M hd12 hd1star.1 hd2star.1
            hj1_ge hj1_rem (by omega) hwbst hsc1
      · have hi_lt := i'.isLt; have hj_lt := j'.isLt
        by_cases hd_neg : delta < 0
        · have hfmX := r3_fmX_of_neg_cross hmYX hd1_M hd_neg hd1star.1 hfc
          have hpb := hp_bnd (d₁ - delta).toNat (by omega) hfmX
          have hi_bnd : i'.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
          have hj_ge : q0 ≤ j'.val := by dsimp [d1N, d2N, q0]; omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hjq_st : r3Y' q0 Y ⟨j'.val - q0, by omega⟩ = .star := by
              dsimp [r3Y']
              have hidx : (⟨j'.val - q0 + q0, by omega⟩ : Fin mY) = j' := Fin.ext (by dsimp [q0]; omega)
              rw [hidx]; exact hwbst
            have hscR : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inr ⟨j'.val - q0, by omega⟩) := by
              refine .step (ih.2.2.1 hi_bnd) ?_ hjq_st
              exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val - q0, by omega⟩, delta + (q0 : Int),
                r3_sim_fmc_shift hfc, by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
            refine ⟨hwbst, hnotgap_b, ?_, fun _ => hscR⟩
            intro hj_rem
            exact r3_sim_softStar_Y_R_to_L hmYX hd1_M hd12 hd1star.1 hd2star.1
              hj_ge hj_rem (by omega) hwbst hscR
          · have hscL : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inl ⟨i'.val, hi_bnd⟩) := by
              refine .step (ih.2.2.2 hj_ge) ?_ hwbst
              exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val - q0, by omega⟩, delta + (q0 : Int),
                r3_sim_fmc_shift hfc, by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            refine ⟨hwbst, hnotgap_b, fun _ => hscL, ?_⟩
            intro hi_ge
            exact r3_sim_softStar_X_L_to_R hmYX hd1_M hd12 hd1star.1 hd2star.1
              hi_ge hi_bnd hwbst hscL
        · by_cases hd_mid : delta ≤ (mX : Int) - mY
          · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
          · by_cases hd_lt1 : delta < d₁
            · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
            · by_cases hd_eq1 : delta = d₁
              · have hfc1' : FullMatchCross X Y d₁ := by rw [← hd_eq1]; exact hfc
                have hrel' : (i'.val : Int) - d₁ = (j'.val : Int) := by rw [← hd_eq1]; exact hrel
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · refine ⟨hwbst, hnotgap_b, ?_, ?_⟩
                  · intro hj_rem
                    have hi_bnd : i'.val < mX - q0 := by dsimp [d1N, d2N, q0]; omega
                    have hj_st : r3Y' q0 Y ⟨j'.val, by omega⟩ = .star := by
                      have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hj_rem
                      dsimp [q0]; rw [hpf.2]; exact hwbst
                    refine .step (ih.2.2.1 hi_bnd) ?_ hj_st
                    exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      hrel', Or.inl ⟨rfl, rfl⟩⟩)
                  · intro hj_ge
                    have hi_ge : d2N ≤ i'.val := by dsimp [d1N, d2N, q0] at hj_ge ⊢; omega
                    have hjq_st : r3Y' q0 Y ⟨j'.val - q0, by omega⟩ = .star := by
                      dsimp [r3Y']
                      have hidx : (⟨j'.val - q0 + q0, by omega⟩ : Fin mY) = j' := Fin.ext (by dsimp [q0]; omega)
                      rw [hidx]; exact hwbst
                    refine .step (ih.2.2.2 hi_ge) ?_ hjq_st
                    exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val - q0, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                · refine ⟨hwbst, hnotgap_b, ?_, ?_⟩
                  · intro hi_bnd
                    have hj_rem : j'.val < mX - d2N := by dsimp [d1N, d2N, q0] at hi_bnd ⊢; omega
                    refine .step (ih.2.2.1 hj_rem) ?_ hwbst
                    exact Or.inr (Or.inr ⟨⟨i'.val, hi_bnd⟩, ⟨j'.val, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      hrel', Or.inr ⟨rfl, rfl⟩⟩)
                  · intro hi_ge
                    have hj_ge : q0 ≤ j'.val := by dsimp [d1N, d2N, q0] at hi_ge ⊢; omega
                    have hxq_st : r3X' q0 X ⟨i'.val - q0, by omega⟩ = .star := by
                      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hi_ge hi_lt
                      dsimp [q0]; rw [hsf.2]; exact hwbst
                    refine .step (ih.2.2.2 hj_ge) ?_ hxq_st
                    exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val - q0, by omega⟩, d₁,
                      r3_sim_fmc_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1,
                      by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              · by_cases hd_lt2 : delta < d₂
                · exact absurd hfc (r3_no_cross_between hmYX hd1_M hd2star hno_bet (by omega) hd_lt2)
                · have hd_ge2 : d₂ ≤ delta := by omega
                  have hi_ge : d2N ≤ i'.val := by dsimp [d2N]; omega
                  have hj_rem : j'.val < mX - d2N := by omega
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hj_st : r3Y' q0 Y ⟨j'.val, by omega⟩ = .star := by
                      have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hj_rem
                      dsimp [q0]; rw [hpf.2]; exact hwbst
                    have hscL : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inr ⟨j'.val, by omega⟩) := by
                      refine .step (ih.2.2.2 hi_ge) ?_ hj_st
                      exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val, by omega⟩, delta - (q0 : Int),
                        r3_sim_fmc_R_sub hmYX hd1_M hd12 hd1star.1 hd2star.1 hd_ge2 hfc,
                        by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                    refine ⟨hwbst, hnotgap_b, fun _ => hscL, ?_⟩
                    intro hj_ge
                    exact r3_sim_softStar_Y_L_to_R hmYX hd1_M hd12 hd1star.1 hd2star.1
                      hj_ge hj_rem (by omega) hwbst hscL
                  · have hxq_st : r3X' q0 X ⟨i'.val - q0, by omega⟩ = .star := by
                      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hi_ge hi_lt
                      dsimp [q0]; rw [hsf.2]; exact hwbst
                    have hscR : SoftStarConn (r3X' q0 X) (r3Y' q0 Y) u (.inl ⟨i'.val - q0, by omega⟩) := by
                      refine .step (ih.2.2.1 hj_rem) ?_ hxq_st
                      exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨j'.val, by omega⟩, delta - (q0 : Int),
                        r3_sim_fmc_R_sub hmYX hd1_M hd12 hd1star.1 hd2star.1 hd_ge2 hfc,
                        by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
                    refine ⟨hwbst, hnotgap_b, ?_, fun _ => hscR⟩
                    intro hi_bnd
                    exact r3_sim_softStar_X_R_to_L hmYX hd1_M hd12 hd1star.1 hd2star.1
                      hi_ge hi_bnd hwbst hscR
  have hfin := hwalk hsc
  cases v with
  | inl i => exact hfin.2.2.1 i.isLt
  | inr j =>
    have hsub := hfin.2.2.2 (by dsimp [d1N, d2N, q0]; omega)
    have hidx : (⟨j.val + q0 - q0, by omega⟩ : Fin (mY - q0)) = j := Fin.ext (by dsimp [q0]; omega)
    rw [← hidx]; exact hsub

/-! ### Case 1 / Case 2 Reduction (`r3_case_split`) -/

def R3Case1 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) : Prop :=
  ∃ d₁ d₂ : Int,
    (∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d) ∧
    (mX : Int) - mY < d₁ ∧ d₁ < d₂ ∧
    StarCrossShift X Y d₁ ∧ StarCrossShift X Y d₂ ∧
    (∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d) ∧
    (∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int)) ∧
    (∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)

private theorem r3_starCrossShift_swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d : Int} (h : StarCrossShift X Y d) : StarCrossShift Y X (-d) := by
  rcases h with ⟨hfc, i, j, hij, hi, hj⟩
  refine ⟨⟨fun hm => hfc.1 hm.symm |> fun hne => by omega, fun y hy x hx hrel => ?_⟩,
    j, i, by omega, hj, hi⟩
  exact (hfc.2 x hx y hy (by omega)).symm

private theorem r3_fullMatch1_of_reverse {m q p : Nat} {W : PWord m q}
    (hfm : FullMatch1 W.reverse p) : FullMatch1 W p := by
  intro j hj
  have h := hfm (m - 1 - p - j) (by omega)
  dsimp [PWord.reverse] at h
  have ha : (⟨m - 1 - (m - 1 - p - j), by omega⟩ : Fin m) = ⟨j + p, hj⟩ := Fin.ext (by dsimp; omega)
  have hb : (⟨m - 1 - (m - 1 - p - j + p), by omega⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [ha, hb] at h
  exact h.symm

private theorem r3_starXXShift_ge_dstar {m q dstar p : Nat} {W : PWord m q}
    (hmin : ∀ i : Fin m, W i = .star → dstar ≤ slotDist m i)
    (hp0 : 0 < p) (hfm : FullMatch1 W p)
    {j₀ : Nat} (hj_lt : j₀ + p < m) (hj_st : W ⟨j₀, by omega⟩ = .star) :
    dstar + 1 ≤ p := by
  by_cases hle : dstar + 1 ≤ p
  · exact hle
  · exfalso
    let k : Nat := (m - 1 - j₀) / p
    have hkp_lt : j₀ + k * p < m := by
      have hk_le : k * p ≤ m - 1 - j₀ := Nat.div_mul_le_self (m - 1 - j₀) p
      omega
    have hrem_lt : m - 1 - (j₀ + k * p) < p := by
      have hdiv : (m - 1 - j₀) % p < p := Nat.mod_lt _ hp0
      have hsplit : k * p + (m - 1 - j₀) % p = m - 1 - j₀ := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (m - 1 - j₀) p
      omega
    have hst : W ⟨j₀ + k * p, hkp_lt⟩ = .star := by
      rw [fullMatch1_mul_eq hfm k j₀ hkp_lt]; exact hj_st
    have hd := hmin ⟨j₀ + k * p, hkp_lt⟩ hst
    dsimp [slotDist] at hd
    omega

private theorem r3_starXXShift_minimal_no_short {m q dstar p₀ : Nat} {W : PWord m q}
    (hmin : ∀ i : Fin m, W i = .star → dstar ≤ slotDist m i)
    (hp0 : StarXXShift W dstar p₀)
    (hleast : ∀ p : Nat, StarXXShift W dstar p → p₀ ≤ p) :
    ∀ p : Nat, 0 < p → p < p₀ → ¬ FullMatch1 W p := by
  rcases hp0 with ⟨_, hp0_ub, _, j₀, hj0_lt, hj0_st⟩
  intro p hp_pos hp_lt hfm
  have hge := r3_starXXShift_ge_dstar hmin hp_pos hfm (j₀ := j₀) (by omega) hj0_st
  have hsh : StarXXShift W dstar p := ⟨hge, by omega, hfm, j₀, by omega, hj0_st⟩
  have hle := hleast p hsh
  omega

theorem r3_case_split {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmYX : mY ≤ mX)
    (ht : TriggerR3_C2 X Y) :
    R3Case1 X Y ∨ TriggerR1_CX Y X dstar ∨ R3Case1 X.reverse Y.reverse := by
  rcases r3_refine_min_pair hmYX ht with
    ⟨hno_mid, d₁, d₂, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd⟩
  have hrem := r3_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  by_cases hC1 : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p
  · exact Or.inl ⟨d₁, d₂, hno_mid, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd, hC1⟩
  · have hp0_ex : ∃ p₀ : Nat, 0 < p₀ ∧ FullMatch1 Y p₀ ∧ p₀ < mY - (mX - d₂.toNat) := by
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
    have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => by
      simpa [vslotDist2] using hinv.hmin.2 (.inr j) hj
    have hp0_ge : dstar + 1 ≤ p₀ := r3_starXXShift_ge_dstar hminY hp0_pos hp0_fm hj2_lt hj2
    have hp0_ub : p₀ ≤ mY - 2 * dstar - 1 := by omega
    have hp0_sh : StarXXShift Y dstar p₀ := ⟨hp0_ge, hp0_ub, hp0_fm, j₂.val, hj2_lt, hj2⟩
    rcases exists_min_nat (P := StarXXShift Y dstar) ⟨p₀, hp0_sh⟩ with ⟨pY, hpY_sh, hpY_least⟩
    have hpY_le : pY ≤ p₀ := hpY_least p₀ hp0_sh
    have hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p :=
      r3_starXXShift_minimal_no_short hminY hpY_sh hpY_least
    by_cases hR1 : ∀ d'₁ d'₂ : Int, d'₁ < d'₂ →
        StarCrossShift Y X d'₁ → StarCrossShift Y X d'₂ →
        HitsGap mY mX pY d'₁ → HitsGap mY mX pY d'₂ → ¬ SameRegion mY mX d'₁ d'₂
    · exact Or.inr (Or.inl ⟨pY, hpY_sh, hpY_min, hR1⟩)
    · have hex_pair : ∃ d'₁ d'₂ : Int, d'₁ < d'₂ ∧
          StarCrossShift Y X d'₁ ∧ StarCrossShift Y X d'₂ ∧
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
        have hsc_n1 : StarCrossShift X Y (-d'₁) := r3_starCrossShift_swap hsc1'
        have hsc_n2 : StarCrossShift X Y (-d'₂) := r3_starCrossShift_swap hsc2'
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
          exact hno_mid (-d'₁) (by omega) (by omega) (r3_starCrossShift_swap hsc1')
        · have hd1_pos : 0 < d'₁ := by omega
          let d_r1 : Int := (mX : Int) - mY + d'₁
          let d_r2 : Int := (mX : Int) - mY + d'₂
          have hdr1_sc : StarCrossShift X.reverse Y.reverse d_r1 := by
            have h := starCrossShift_reverse (r3_starCrossShift_swap hsc1')
            have heq : (mX : Int) - (mY : Int) - (-d'₁) = d_r1 := by dsimp [d_r1]; omega
            rw [heq] at h; exact h
          have hdr2_sc : StarCrossShift X.reverse Y.reverse d_r2 := by
            have h := starCrossShift_reverse (r3_starCrossShift_swap hsc2')
            have heq : (mX : Int) - (mY : Int) - (-d'₂) = d_r2 := by dsimp [d_r2]; omega
            rw [heq] at h; exact h
          have hno_mid_rev : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY →
              ¬ StarCrossShift X.reverse Y.reverse d := by
            intro d hd0 hdM hsc
            have heq : (mX : Int) - (mY : Int) - ((mX : Int) - mY - d) = d := by omega
            rw [← heq, starCrossShift_reverse_iff] at hsc
            exact hno_mid ((mX : Int) - mY - d) (by omega) (by omega) hsc
          let P_gap : Nat → Prop := fun k => 0 < k ∧ StarCrossShift X.reverse Y.reverse (d_r1 + (k : Int))
          have hP_gap : ∃ k : Nat, P_gap k := ⟨(d_r2 - d_r1).toNat, by dsimp [d_r1, d_r2]; omega, by
            have heq : d_r1 + ((d_r2 - d_r1).toNat : Int) = d_r2 := by dsimp [d_r1, d_r2]; omega
            rw [heq]; exact hdr2_sc⟩
          rcases exists_min_nat hP_gap with ⟨k_r, ⟨hkr_0, hdr2'_sc⟩, hkr_min⟩
          let d_r2' : Int := d_r1 + (k_r : Int)
          have hdr2'_le : d_r2' ≤ d_r2 := by
            have hle := hkr_min (d_r2 - d_r1).toNat ⟨by dsimp [d_r1, d_r2]; omega, by
              have heq : d_r1 + ((d_r2 - d_r1).toNat : Int) = d_r2 := by dsimp [d_r1, d_r2]; omega
              rw [heq]; exact hdr2_sc⟩
            dsimp [d_r2'] at *; omega
          have hp_bnd_rev : ∀ p : Nat, 0 < p → FullMatch1 X.reverse p → d_r2' < (p : Int) := by
            intro p hp0 hfm
            have hpb := hp_bnd p hp0 (r3_fullMatch1_of_reverse hfm)
            dsimp [d_r2] at hdr2'_le; omega
          have ht_rev : TriggerR3_C2 X.reverse Y.reverse := by
            refine ⟨hno_mid_rev, d_r1, d_r2', by dsimp [d_r1]; omega, by dsimp [d_r2']; omega,
              hdr1_sc, hdr2'_sc, ?_, hp_bnd_rev⟩
            intro d hd1 hd2 hsc
            have hle := hkr_min (d - d_r1).toNat ⟨by omega, by
              have heq : d_r1 + ((d - d_r1).toNat : Int) = d := by omega
              rw [heq]; exact hsc⟩
            dsimp [d_r2'] at *; omega
          rcases r3_refine_min_pair hmYX ht_rev with
            ⟨hno_mid_r, d₁_r, d₂_r, hd1M_r, hd12_r, hd1s_r, hd2s_r, hno_lt_r, hno_bet_r, hp_bnd_r⟩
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
          refine Or.inr (Or.inr ⟨d₁_r, d₂_r, hno_mid_r, hd1M_r, hd12_r, hd1s_r, hd2s_r,
            hno_lt_r, hno_bet_r, hp_bnd_r, ?_⟩)
          intro p hp0 hfm
          have hfmY : FullMatch1 Y p := r3_fullMatch1_of_reverse hfm
          have hp_ge_Y : pY ≤ p := by
            by_cases hge : pY ≤ p
            · exact hge
            · exfalso; exact hpY_min p hp0 (by omega) hfmY
          dsimp [d_r2] at hd2r_le
          omega

theorem r3_sim_blocks1_X_direct {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 X c s) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c ∨
      (s < d₂.toNat ∧
        ∃ (j : Nat) (hj : j + s < mX),
          mX - (d₂.toNat - d₁.toNat) ≤ j + s ∧ j < d₂.toNat ∧
          ((X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
           (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star))) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, _, _⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  have hq0_lt : q0 < d2N := by dsimp [d1N, d2N, q0]; omega
  rcases hb with ⟨hs0, hsmX, hpair, ⟨j, hj, hw⟩⟩
  by_cases hs_ge : d2N ≤ s
  · refine Or.inl (Or.inl ⟨s - q0, by omega, by omega, fun k hk => ?_, ?_⟩)
    · have hks : k + s < mX := by omega
      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (i := k + s) (by omega) hks
      have hidx : (⟨k + s - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨k + (s - q0), hk⟩ :=
        Fin.ext (by dsimp [q0]; omega)
      have heqr : r3X' q0 X ⟨k + (s - q0), hk⟩ = X ⟨k + s, hks⟩ := by
        rw [← hidx]; exact hsf.2
      have hp := hpair k hks
      dsimp [r3X', r4Y'] at heqr ⊢
      rw [heqr]; exact hp
    · refine ⟨j, by omega, ?_⟩
      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (i := j + s) (by omega) hj
      have hidx : (⟨j + s - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨j + (s - q0), by omega⟩ :=
        Fin.ext (by dsimp [q0]; omega)
      have heqr : r3X' q0 X ⟨j + (s - q0), by omega⟩ = X ⟨j + s, hj⟩ := by
        rw [← hidx]; exact hsf.2
      dsimp [r3X', r4Y'] at heqr ⊢
      rw [heqr]; exact hw
  · have hs_lt2 : s < d2N := by omega
    by_cases hjs1 : j + s < mX - q0
    · refine Or.inl (Or.inl ⟨s, hs0, by omega, fun k hk => hpair k (by omega), ⟨j, hjs1, hw⟩⟩)
    · by_cases hj2 : d2N ≤ j
      · refine Or.inl (Or.inl ⟨s, hs0, by dsimp [d2N, q0] at *; omega,
          fun k hk => hpair k (by omega), ⟨j - q0, by dsimp [d2N, q0] at *; omega, ?_⟩⟩)
        have hsfL := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hj2 (by omega)
        have hsfR := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (i := j + s) (by omega) hj
        have hidxR : (⟨j + s - q0, hsfR.1⟩ : Fin (mX - q0)) =
            ⟨(j - q0) + s, by dsimp [d2N, q0] at *; omega⟩ := Fin.ext (by dsimp [d2N, q0]; omega)
        have heqL : r3X' q0 X ⟨j - q0, by dsimp [d2N, q0] at *; omega⟩ = X ⟨j, by omega⟩ := hsfL.2
        have heqR : r3X' q0 X ⟨(j - q0) + s, by dsimp [d2N, q0] at *; omega⟩ = X ⟨j + s, hj⟩ := by
          rw [← hidxR]; exact hsfR.2
        dsimp [r3X', r4Y'] at heqL heqR ⊢
        rw [heqL, heqR]; exact hw
      · exact Or.inr ⟨hs_lt2, j, hj, by omega, by omega, hw⟩

theorem r3_sim_blocks1_Y_direct {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c ∨
      (s < mY - (mX - d₂.toNat) ∧
        ∃ (j : Nat) (hj : j + s < mY),
          j < d₂.toNat - d₁.toNat ∧ mX - d₂.toNat ≤ j + s ∧
          ((Y ⟨j, by omega⟩ = .star ∧ Y ⟨j + s, hj⟩ = .col c) ∨
           (Y ⟨j, by omega⟩ = .col c ∧ Y ⟨j + s, hj⟩ = .star))) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, _, _⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  have hq0_lt : q0 < mY - (mX - d2N) := by dsimp [d1N, d2N, q0]; omega
  rcases hb with ⟨hs0, hsmY, hpair, ⟨j, hj, hw⟩⟩
  by_cases hs_ge : mY - (mX - d2N) ≤ s
  · refine Or.inl (Or.inr (Or.inl ⟨s - q0, by omega, by omega, fun k hk => ?_, ?_⟩))
    · have hk_rem : k < mX - d2N := by dsimp [d2N, q0] at hk hs_ge ⊢; omega
      have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hk_rem
      have hks : k + s < mY := by dsimp [q0] at hk; omega
      have heqL : r3Y' q0 Y ⟨k, by omega⟩ = Y ⟨k, by omega⟩ := hpf.2
      have heqR : r3Y' q0 Y ⟨k + (s - q0), hk⟩ = Y ⟨k + s, hks⟩ := by
        dsimp [r3Y']
        have hidx : (⟨k + (s - q0) + q0, by omega⟩ : Fin mY) = ⟨k + s, hks⟩ := Fin.ext (by dsimp [q0]; omega)
        rw [hidx]
      have hp := hpair k hks
      rw [heqL, heqR]; exact hp
    · have hj_rem : j < mX - d2N := by dsimp [d2N] at hs_ge ⊢; omega
      have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hj_rem
      refine ⟨j, by omega, ?_⟩
      have heqL : r3Y' q0 Y ⟨j, by omega⟩ = Y ⟨j, by omega⟩ := hpf.2
      have heqR : r3Y' q0 Y ⟨j + (s - q0), by omega⟩ = Y ⟨j + s, hj⟩ := by
        dsimp [r3Y']
        have hidx : (⟨j + (s - q0) + q0, by omega⟩ : Fin mY) = ⟨j + s, hj⟩ := Fin.ext (by dsimp [q0]; omega)
        rw [hidx]
      rw [heqL, heqR]; exact hw
  · have hs_lt_bnd : s < mY - (mX - d2N) := by omega
    by_cases hj_ge : q0 ≤ j
    · refine Or.inl (Or.inr (Or.inl ⟨s, hs0, by dsimp [d1N, d2N, q0] at *; omega, fun k hk => ?_, ?_⟩))
      · dsimp [r3Y']
        have hp := hpair (k + q0) (by omega)
        have hidx : (⟨k + q0 + s, by omega⟩ : Fin mY) = ⟨k + s + q0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hp; exact hp
      · refine ⟨j - q0, by dsimp [q0] at *; omega, ?_⟩
        dsimp [r3Y']
        have hidxL : (⟨j - q0 + q0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext (by dsimp [q0]; omega)
        have hidxR : (⟨j - q0 + s + q0, by omega⟩ : Fin mY) = ⟨j + s, hj⟩ := Fin.ext (by dsimp [q0]; omega)
        rw [hidxL, hidxR]; exact hw
    · by_cases hjs_rem : j + s < mX - d2N
      · refine Or.inl (Or.inr (Or.inl ⟨s, hs0, by dsimp [d1N, d2N, q0] at *; omega, fun k hk => ?_, ?_⟩))
        · dsimp [r3Y']
          have hp := hpair (k + q0) (by omega)
          have hidx : (⟨k + q0 + s, by omega⟩ : Fin mY) = ⟨k + s + q0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hp; exact hp
        · have hpfL := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (j := j) (by omega)
          have hpfR := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (j := j + s) hjs_rem
          refine ⟨j, by dsimp [d1N, d2N, q0] at *; omega, ?_⟩
          have heqL : r3Y' q0 Y ⟨j, by dsimp [d1N, d2N, q0] at *; omega⟩ = Y ⟨j, by omega⟩ := hpfL.2
          have heqR : r3Y' q0 Y ⟨j + s, by dsimp [d1N, d2N, q0] at *; omega⟩ = Y ⟨j + s, hj⟩ := hpfR.2
          rw [heqL, heqR]; exact hw
      · exact Or.inr ⟨hs_lt_bnd, j, hj, by omega, by omega, hw⟩

theorem r3_sim_blocksCross_direct {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    {c : Fin q} {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c ∨
      (delta < d₂ ∧ delta ≠ d₁ ∧
        ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
          (mX - (d₂.toNat - d₁.toNat) ≤ x ∨ y < d₂.toNat - d₁.toNat) ∧
          (x : Int) - delta = (y : Int) ∧
          ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
           (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, _, _⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
  by_cases hd_gt2 : d₂ < delta
  · refine Or.inl (Or.inr (Or.inr ⟨delta - (q0 : Int), fun x' hx' y' hy' hrel' => ?_, ?_⟩))
    · have hxq_ge : d2N ≤ x' + q0 := by dsimp [d2N, q0]; omega
      have hxq_lt : x' + q0 < mX := by dsimp [q0] at *; omega
      have hy_rem : y' < mX - d2N := by dsimp [d2N, q0] at hx' hrel' ⊢; omega
      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hxq_ge hxq_lt
      have hidx : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ := Fin.ext (by dsimp [q0]; omega)
      have heqL : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hxq_lt⟩ := by rw [← hidx]; exact hsf.2
      have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hy_rem
      have heqR : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y', by omega⟩ := hpf.2
      rw [heqL, heqR]
      exact hbc.1 (x' + q0) hxq_lt y' (by omega) (by dsimp [q0]; omega)
    · have hx_ge2 : d2N ≤ x := by dsimp [d2N]; omega
      have hy_rem : y < mX - d2N := by dsimp [d2N]; omega
      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hx_ge2 hx
      have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hy_rem
      refine ⟨x - q0, by dsimp [d2N, q0] at *; omega, y, hpf.1, by dsimp [q0]; omega, ?_⟩
      have heqL : r3X' q0 X ⟨x - q0, by dsimp [d2N, q0] at *; omega⟩ = X ⟨x, hx⟩ := hsf.2
      have heqR : r3Y' q0 Y ⟨y, hpf.1⟩ = Y ⟨y, hy⟩ := hpf.2
      rw [heqL, heqR]; exact hw
  · by_cases hd_eq2 : delta = d₂
    · subst hd_eq2
      exfalso
      rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · have heq := hfc2.2 x hx y hy hrel; rw [hst, hcol] at heq; cases heq
      · have heq := hfc2.2 x hx y hy hrel; rw [hcol, hst] at heq; cases heq
    · by_cases hd_eq1 : delta = d₁
      · subst hd_eq1
        exfalso
        rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · have heq := hd1star.1.2 x hx y hy hrel; rw [hst, hcol] at heq; cases heq
        · have heq := hd1star.1.2 x hx y hy hrel; rw [hcol, hst] at heq; cases heq
      · by_cases hxy : x < mX - q0 ∧ q0 ≤ y
        · refine Or.inl (Or.inr (Or.inr ⟨delta + (q0 : Int), fun x' hx' y' hy' hrel' => ?_, ?_⟩))
          · dsimp [r3X', r4Y', r3Y']
            exact hbc.1 x' (by omega) (y' + q0) (by omega) (by omega)
          · refine ⟨x, hxy.1, y - q0, by omega, by omega, ?_⟩
            dsimp [r3X', r4Y', r3Y']
            have hidx : (⟨y - q0 + q0, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [q0]; omega)
            rw [hidx]; exact hw
        · exact Or.inr ⟨by omega, hd_eq1, x, hx, y, hy, by omega, hrel, hw⟩

end WordOverlapProofs.Pair
