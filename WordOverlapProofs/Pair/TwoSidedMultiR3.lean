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

/-! ### Phase 3: Blocks Reductions and `rect_r3_case1_contract` -/

private theorem r3_reach2_of_star {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {u : VSlot mX mY} (hu : pairAt X Y u = .star) :
    Reach2 X Y dstar u := by
  rcases hinv.hmin.1 with ⟨v₀, hv₀_st, hv₀_d⟩
  have hsc := hinv.hsconn v₀ u hv₀_st hu
  have haux : ∀ {w : VSlot mX mY}, StarConn X Y v₀ w → Reach2 X Y dstar w := by
    intro w hs
    induction hs with
    | refl _ =>
      exact Reach2.shell v₀ (hinv.hnq v₀) (Nat.le_of_eq hv₀_d)
    | step _ hedge _ ih =>
      exact Reach2.step _ _ ih hedge (hinv.hnq _)
  exact haux hsc

private theorem r3_not_gap_of_star_or_col {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {w : VSlot mX mY} (hw : pairAt X Y w = .star ∨ pairAt X Y w = .col c) :
    ¬ R3InGap d₁.toNat d₂.toNat mX mY w := by
  rcases hw with hst | hcol
  · exact fun hg => r3_sim_gap_nostar hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hg hst
  · refine r3_sim_gap_unreachable hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd ?_
    apply hinv.hreach w
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl hcol
    · exact Or.inr (Or.inl hcol)
    · exact Or.inr (Or.inr (Or.inl hcol))
    · exact Or.inr (Or.inr (Or.inr hcol))

private theorem r3_reach2_of_star_or_col {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {w : VSlot mX mY} (hw : pairAt X Y w = .star ∨ pairAt X Y w = .col c) :
    Reach2 X Y dstar w := by
  rcases hw with hst | hcol
  · exact r3_reach2_of_star hinv hst
  · apply hinv.hreach w
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl hcol
    · exact Or.inr (Or.inl hcol)
    · exact Or.inr (Or.inr (Or.inl hcol))
    · exact Or.inr (Or.inr (Or.inr hcol))

/-- Elementary single-word reduction for `Blocks1 Y c s` when `s < q0`. -/
private theorem r3_blocks1_Y_lt_q0 {mY q : Nat} {Y : PWord mY q} {c : Fin q}
    {q0 rem s : Nat} (hs0 : 0 < s) (hs_lt : s < q0) (hrem_q0 : rem + q0 < mY)
    (hper : ∀ {k : Nat} (hk : k < rem),
      Y ⟨k + q0, by omega⟩ = Y ⟨k, by omega⟩)
    (hgap : ∀ {g : Nat} (_hg : rem ≤ g) (hg2 : g < q0),
      Y ⟨g, by omega⟩ ≠ .star ∧ Y ⟨g, by omega⟩ ≠ .col c)
    (hb : Blocks1 Y c s)
    {j0 : Nat} (hj0_lt : j0 < rem) (hj0_sum : q0 ≤ j0 + s) (hj0_bnd : j0 + s < mY)
    (hj0_wit : (Y ⟨j0, by omega⟩ = .star ∧ Y ⟨j0 + s, hj0_bnd⟩ = .col c) ∨
               (Y ⟨j0, by omega⟩ = .col c ∧ Y ⟨j0 + s, hj0_bnd⟩ = .star)) :
    Blocks1 (r3Y' q0 Y) c s ∨ Blocks1 (r3Y' q0 Y) c (q0 - s) := by
  by_cases hrem_lt_s : rem < s
  · exfalso
    let d := q0 - s
    have hd_pos : 0 < d := by dsimp [d]; omega
    have hP0 : Y ⟨j0, by omega⟩ = .star ∨ Y ⟨j0, by omega⟩ = .col c := by
      rcases hj0_wit with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hstep : ∀ n : Nat,
        j0 + n * d < rem ∧
          ∃ hn : j0 + n * d < mY,
            Y ⟨j0 + n * d, hn⟩ = .star ∨ Y ⟨j0 + n * d, hn⟩ = .col c := by
      intro n
      induction n with
      | zero =>
        have hidx0 : (⟨j0 + 0 * d, by omega⟩ : Fin mY) = ⟨j0, by omega⟩ :=
          Fin.ext (by simp)
        refine ⟨by omega, by omega, ?_⟩
        rw [hidx0]; exact hP0
      | succ n ih =>
        rcases ih with ⟨hk_lt, hk_mY, hk_P⟩
        let k := j0 + n * d
        have hk_lt' : k < rem := hk_lt
        have hk_mY' : k < mY := hk_mY
        have hk_q0 : k + q0 < mY := by omega
        have hper_k : Y ⟨k + q0, hk_q0⟩ = Y ⟨k, hk_mY'⟩ := hper hk_lt'
        have hk_d_s : (k + d) + s = k + q0 := by dsimp [d]; omega
        have hk_d_lt : k + d < mY := by omega
        have hpair := hb.2.2.1 (k + d) (by omega)
        have hidx_sum : (⟨(k + d) + s, by omega⟩ : Fin mY) = ⟨k + q0, hk_q0⟩ :=
          Fin.ext (by dsimp [d]; omega)
        rw [hidx_sum, hper_k] at hpair
        have hkd_P : Y ⟨k + d, hk_d_lt⟩ = .star ∨ Y ⟨k + d, hk_d_lt⟩ = .col c := by
          rcases hpair with ⟨_, _, heq | ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · rw [heq]; exact hk_P
          · exact Or.inl h1
          · exact Or.inr h1
        have hkd_lt_q0 : k + d < q0 := by dsimp [d]; omega
        have hkd_lt_rem : k + d < rem := by
          by_cases hlt : k + d < rem
          · exact hlt
          · exfalso
            have hgap_kd := hgap (by omega) hkd_lt_q0
            rcases hkd_P with hst | hcol
            · exact hgap_kd.1 hst
            · exact hgap_kd.2 hcol
        have hmul_eq : j0 + (n + 1) * d = k + d := by dsimp [k]; rw [Nat.succ_mul]; omega
        refine ⟨by rw [hmul_eq]; exact hkd_lt_rem, by rw [hmul_eq]; exact hk_d_lt, ?_⟩
        have hidx_n : (⟨j0 + (n + 1) * d, by omega⟩ : Fin mY) = ⟨k + d, hk_d_lt⟩ :=
          Fin.ext hmul_eq
        rw [hidx_n]; exact hkd_P
    have hbig := (hstep rem).1
    have hmul : rem ≤ rem * d := Nat.le_mul_of_pos_right rem hd_pos
    omega
  · have hs_le_rem : s ≤ rem := by omega
    by_cases hYs : Blocks1 (r3Y' q0 Y) c s
    · exact Or.inl hYs
    · right
      have hper_suf : ∀ {u : Nat} (hu1 : rem ≤ u) (hu2 : u + s < mY),
          Y ⟨u + s, hu2⟩ = Y ⟨u, by omega⟩ := by
        intro u hu1 hu2
        have hpair := hb.2.2.1 u hu2
        rcases hpair with ⟨hn1, hn2, heq | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact heq.symm
        · exfalso
          by_cases hu_q0 : u < q0
          · exact (hgap hu1 hu_q0).1 h1
          · apply hYs
            refine ⟨hs0, by omega, fun k hk => ?_, ⟨u - q0, by omega, ?_⟩⟩
            · dsimp [r3Y']
              have hp := hb.2.2.1 (k + q0) (by omega)
              have hidx : (⟨k + q0 + s, by omega⟩ : Fin mY) = ⟨k + s + q0, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hp; exact hp
            · dsimp [r3Y']
              have ha : (⟨u - q0 + q0, by omega⟩ : Fin mY) = ⟨u, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hb' : (⟨u - q0 + s + q0, by omega⟩ : Fin mY) = ⟨u + s, hu2⟩ :=
                Fin.ext (by dsimp; omega)
              rw [ha, hb']; exact Or.inl ⟨h1, h2⟩
        · exfalso
          by_cases hu_q0 : u < q0
          · exact (hgap hu1 hu_q0).2 h1
          · apply hYs
            refine ⟨hs0, by omega, fun k hk => ?_, ⟨u - q0, by omega, ?_⟩⟩
            · dsimp [r3Y']
              have hp := hb.2.2.1 (k + q0) (by omega)
              have hidx : (⟨k + q0 + s, by omega⟩ : Fin mY) = ⟨k + s + q0, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hp; exact hp
            · dsimp [r3Y']
              have ha : (⟨u - q0 + q0, by omega⟩ : Fin mY) = ⟨u, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hb' : (⟨u - q0 + s + q0, by omega⟩ : Fin mY) = ⟨u + s, hu2⟩ :=
                Fin.ext (by dsimp; omega)
              rw [ha, hb']; exact Or.inr ⟨h1, h2⟩
      have hper_mod : ∀ {u v : Nat} (hu : rem ≤ u) (hv : v < mY) (huv : u ≤ v)
          (hdiv : (v - u) % s = 0), Y ⟨v, hv⟩ = Y ⟨u, by omega⟩ := by
        intro u v hu hv huv hdiv
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hdiv
        have hrec : ∀ t' u' v' : Nat, rem ≤ u' → (huv' : u' ≤ v') → (hv' : v' < mY) →
            v' = u' + s * t' → Y ⟨v', hv'⟩ = Y ⟨u', by omega⟩ := by
          intro t'
          induction t' with
          | zero =>
            intro u' v' hu' huv' hv' heq
            have hidx : (⟨v', hv'⟩ : Fin mY) = ⟨u', by omega⟩ :=
              Fin.ext (by dsimp; rw [heq, Nat.mul_zero, Nat.add_zero])
            rw [hidx]
          | succ t' ih =>
            intro u' v' hu' huv' hv' heq
            have hv1 : u' + s * t' + s = v' := by rw [Nat.mul_succ] at heq; omega
            have hstep1 := hper_suf (u := u' + s * t') (by omega) (by omega)
            have hidx : (⟨u' + s * t' + s, by omega⟩ : Fin mY) = ⟨v', hv'⟩ :=
              Fin.ext (by dsimp; exact hv1)
            rw [hidx] at hstep1
            have ih1 := ih u' (u' + s * t') hu' (Nat.le_add_right u' (s * t')) (by omega) rfl
            exact hstep1.trans ih1
        exact hrec t u v hu huv hv (by omega)
      refine ⟨by omega, by omega, fun a ha => ?_, ?_⟩
      · let b := a + (q0 - s)
        have hb_lt : b < mY - q0 := ha
        by_cases hb_rem : b < rem
        · have hper_b := hper hb_rem
          have hpair := hb.2.2.1 b (by dsimp [b]; omega)
          dsimp [r3Y']
          have ha_idx : (⟨a + q0, by omega⟩ : Fin mY) = ⟨b + s, by dsimp [b]; omega⟩ :=
            Fin.ext (by dsimp [b]; omega)
          rw [ha_idx, hper_b]
          rcases hpair with ⟨hn1, hn2, heq | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨hn2, hn1, Or.inl heq.symm⟩
          · exact ⟨hn2, hn1, Or.inr (Or.inr ⟨h2, h1⟩)⟩
          · exact ⟨hn2, hn1, Or.inr (Or.inl ⟨h2, h1⟩)⟩
        · have hb_ge : rem ≤ b := by omega
          have hYb : Y ⟨b + s, by dsimp [b]; omega⟩ = Y ⟨b, by omega⟩ :=
            hper_suf hb_ge (by dsimp [b]; omega)
          let u := rem + (b - rem) % s
          have hu_ge : rem ≤ u := by dsimp [u]; omega
          have hu_lt : u < rem + s := by
            dsimp [u]
            have := Nat.mod_lt (b - rem) hs0
            omega
          let k := u - s
          have hk_lt : k < rem := by dsimp [k]; omega
          have hks_eq : k + s = u := by dsimp [k]; omega
          have hkq0_ge : rem ≤ k + q0 := by dsimp [k]; omega
          have hkq0_lt : k + q0 < mY := by omega
          have hbu_div : (b - u) % s = 0 := by
            dsimp [u]
            have heq : b - (rem + (b - rem) % s) = s * ((b - rem) / s) := by
              have hdm := Nat.div_add_mod (b - rem) s
              omega
            rw [heq, Nat.mul_mod_right]
          have hbu_le : u ≤ b := by
            dsimp [u]
            have hle := Nat.mod_le (b - rem) s
            omega
          have hYb_u := hper_mod hu_ge (by omega : b < mY) hbu_le hbu_div
          have hYbq_u := hper_mod hkq0_ge (by omega : b + q0 < mY) (by omega) (by
            have heq : b + q0 - (k + q0) = b - u + s := by dsimp [k]; omega
            rw [heq, Nat.add_mod, hbu_div, Nat.mod_self]; simp)
          have hper_k := hper hk_lt
          have hpair := hb.2.2.1 k (by omega)
          dsimp [r3Y']
          have ha_idx : (⟨a + q0, by omega⟩ : Fin mY) = ⟨b + s, by dsimp [b]; omega⟩ :=
            Fin.ext (by dsimp [b]; omega)
          have hu_idx : (⟨u, by omega⟩ : Fin mY) = ⟨k + s, by omega⟩ :=
            Fin.ext (by dsimp [k]; omega)
          rw [ha_idx, hYb, hYb_u, hYbq_u, hper_k, hu_idx]
          rcases hpair with ⟨hn1, hn2, heq | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨hn2, hn1, Or.inl heq.symm⟩
          · exact ⟨hn2, hn1, Or.inr (Or.inr ⟨h2, h1⟩)⟩
          · exact ⟨hn2, hn1, Or.inr (Or.inl ⟨h2, h1⟩)⟩
      · refine ⟨j0 + s - q0, by omega, ?_⟩
        dsimp [r3Y']
        have hper_j0 := hper hj0_lt
        have ha_idx : (⟨j0 + s - q0 + q0, by omega⟩ : Fin mY) = ⟨j0 + s, hj0_bnd⟩ :=
          Fin.ext (by dsimp; omega)
        have hb_idx : (⟨j0 + s - q0 + (q0 - s) + q0, by omega⟩ : Fin mY) = ⟨j0 + q0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ha_idx, hb_idx, hper_j0]
        rcases hj0_wit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_X_lt_q0 {mX q : Nat} {X : PWord mX q} {c : Fin q}
    {d1N d2N s : Nat} (hd1_pos : 0 < d1N) (hd12 : d1N < d2N) (hd2_lt : d2N < mX)
    (hs0 : 0 < s) (hs_lt : s < d2N - d1N)
    (hper : ∀ {i : Nat} (hi_ge : d2N ≤ i) (hi_lt : i < mX),
      X ⟨i - (d2N - d1N), by omega⟩ = X ⟨i, hi_lt⟩)
    (hgap : ∀ {g : Nat}, mX - (d2N - d1N) ≤ g → ∀ (hg2 : g < d2N),
      X ⟨g, by omega⟩ ≠ .star ∧ X ⟨g, by omega⟩ ≠ .col c)
    (hb : Blocks1 X c s)
    {j : Nat} (hj_bnd : j + s < mX) (hj_lt : j < mX - (d2N - d1N)) (hj_ge : d2N ≤ j + s)
    (hj_wit : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj_bnd⟩ = .col c) ∨
              (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj_bnd⟩ = .star)) :
    Blocks1 (r3X' (d2N - d1N) X) c s ∨ Blocks1 (r3X' (d2N - d1N) X) c ((d2N - d1N) - s) := by
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hbR := blocks1_reverse hb
  have hresR := r3_blocks1_Y_lt_q0 (Y := X.reverse) (q0 := q0) (rem := rem) (s := s)
    hs0 hs_lt (by dsimp [rem, q0]; omega)
    (fun {k} hk => by
      dsimp [PWord.reverse]
      have hsf := hper (i := mX - 1 - k) (by dsimp [rem] at hk; omega) (by omega)
      have hidx1 : (⟨mX - 1 - (k + q0), by omega⟩ : Fin mX) = ⟨mX - 1 - k - q0, by omega⟩ :=
        Fin.ext (by dsimp [q0]; omega)
      rw [hidx1]; exact hsf)
    (fun {g} hg1 hg2 => by
      exact hgap (g := mX - 1 - g) (by dsimp [rem, q0] at *; omega) (by dsimp [rem, q0] at *; omega))
    hbR (j0 := mX - 1 - (j + s)) (by dsimp [rem]; omega) (by dsimp [q0]; omega) (by omega) (by
      dsimp [PWord.reverse]
      have hidx1 : (⟨mX - 1 - (mX - 1 - (j + s)), by omega⟩ : Fin mX) = ⟨j + s, hj_bnd⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨mX - 1 - (mX - 1 - (j + s) + s), by omega⟩ : Fin mX) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2]
      rcases hj_wit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩)
  have hrev_eq : r3Y' q0 X.reverse = (r3X' q0 X).reverse := by
    funext idx
    dsimp [r3Y', r3X', r4Y', PWord.reverse]
    congr 1; apply Fin.ext; dsimp; omega
  rw [hrev_eq] at hresR
  have unrev : ∀ {sp : Nat}, Blocks1 (r3X' q0 X).reverse c sp → Blocks1 (r3X' q0 X) c sp := by
    intro sp hbr
    have hbr2 := blocks1_reverse hbr
    have hrr : (r3X' q0 X).reverse.reverse = r3X' q0 X := by
      funext idx
      dsimp [PWord.reverse]
      congr 1; apply Fin.ext; dsimp; omega
    rwa [hrr] at hbr2
  rcases hresR with h1 | h2
  · exact Or.inl (unrev h1)
  · exact Or.inr (unrev h2)

private theorem r3_blocks1_Y_case_mid {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hs_lt : s < mY - (mX - d₂.toNat))
    {j : Nat} (hj_rem : j < mX - d₂.toNat) (hjs_lt : j + s < mX - d₁.toNat)
    (hjs_ge : d₂.toNat - d₁.toNat ≤ j + s)
    (hjw : (Y ⟨j, by omega⟩ = .star ∧ Y ⟨j + s, by omega⟩ = .col c) ∨
           (Y ⟨j, by omega⟩ = .col c ∧ Y ⟨j + s, by omega⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (s : Int) - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : 0 ≤ d₁ := by omega
  refine ⟨fun x' hx' y' hy' hrel' => ?_, ?_⟩
  · have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_ge1 : d1N ≤ x' := by dsimp [d1N, d2N, q0] at *; omega
    have hyr_lt : y' + s - q0 < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hyq_le : q0 ≤ y' + s := by dsimp [d1N, d2N, q0] at *; omega
    have hys_mY : y' + s < mY := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_eq : r3X' q0 X ⟨x', hx'⟩ = Y ⟨y' + s - q0, by omega⟩ := by
      dsimp [r3X', r4Y']
      exact hd1star.1.2 x' (by omega) (y' + s - q0) (by omega) (by dsimp [d1N, d2N, q0] at *; omega)
    have hy_eq : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y', by omega⟩ :=
      (r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hy_rem).2
    have hY_eq : Y ⟨y' + s - q0, by omega⟩ = Y ⟨y' + s, hys_mY⟩ := by
      have hpf := (r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hyr_lt).2
      dsimp [r3Y'] at hpf
      have hidx : (⟨y' + s - q0 + q0, by dsimp [q0] at *; omega⟩ : Fin mY) = ⟨y' + s, hys_mY⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hpf
      exact hpf.symm
    rw [hx_eq, hy_eq, hY_eq]
    have hpair := hb.2.2.1 y' hys_mY
    rcases hpair with ⟨hn1, hn2, heq | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hn2, hn1, Or.inl heq.symm⟩
    · exact ⟨hn2, hn1, Or.inr (Or.inr ⟨h2, h1⟩)⟩
    · exact ⟨hn2, hn1, Or.inr (Or.inl ⟨h2, h1⟩)⟩
  · refine ⟨j + s - q0 + d1N, by dsimp [d1N, d2N, q0] at *; omega,
      j, by omega, by dsimp [d1N, d2N, q0]; omega, ?_⟩
    have hx_eq : r3X' q0 X ⟨j + s - q0 + d1N, by dsimp [d1N, d2N, q0] at *; omega⟩ =
        Y ⟨j + s - q0, by dsimp [d1N, d2N, q0] at *; omega⟩ := by
      dsimp [r3X', r4Y']
      exact hd1star.1.2 (j + s - q0 + d1N) (by dsimp [d1N, d2N, q0] at *; omega)
        (j + s - q0) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [d1N]; omega)
    have hjs_mY : j + s < mY := by dsimp [d1N, d2N, q0] at *; omega
    have hY_eq : Y ⟨j + s - q0, by dsimp [d1N, d2N, q0] at *; omega⟩ = Y ⟨j + s, hjs_mY⟩ := by
      have hpf := (r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1
        (j := j + s - q0) (by dsimp [d1N, d2N, q0] at *; omega)).2
      dsimp [r3Y'] at hpf
      have hidx : (⟨j + s - q0 + q0, by dsimp [q0] at *; omega⟩ : Fin mY) = ⟨j + s, hjs_mY⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hpf; exact hpf.symm
    have hy_eq : r3Y' q0 Y ⟨j, by dsimp [d1N, d2N, q0] at *; omega⟩ = Y ⟨j, by omega⟩ :=
      (r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hj_rem).2
    rw [hx_eq, hY_eq, hy_eq]
    rcases hjw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_X_case_mid {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 X c s)
    (hs_gt : d₂.toNat - d₁.toNat < s)
    {j : Nat} (hj_ge1 : d₁.toNat ≤ j) (hj_lt : j < mX - (d₂.toNat - d₁.toNat))
    (hjs_ge2 : d₂.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hjw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hjs_lt⟩ = .col c) ∨
           (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hjs_lt⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (s : Int) - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  refine ⟨fun x' hx' y' hy' hrel' => ?_, ?_⟩
  · have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_ge1 : d1N ≤ x' := by dsimp [d1N, d2N, q0] at *; omega
    have hxq_lt : x' + q0 < mX := by dsimp [d1N, d2N, q0] at *; omega
    have hxq_ge2 : d2N ≤ x' + q0 := by dsimp [d1N, d2N, q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hxq_ge2 hxq_lt
    have hidxX : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have hx_eq : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hxq_lt⟩ := by rw [← hidxX]; exact hsf.2
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hy_rem
    have hy_eq : r3Y' q0 Y ⟨y', hy'⟩ = X ⟨y' + d1N, by omega⟩ := by
      rw [hpf.2]
      exact (hd1star.1.2 (y' + d1N) (by omega) y' (by omega) (by dsimp [d1N]; omega)).symm
    rw [hx_eq, hy_eq]
    have hpair := hb.2.2.1 (y' + d1N) (by dsimp [d1N, d2N, q0] at *; omega)
    have hidxR : (⟨y' + d1N + s, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mX) = ⟨x' + q0, hxq_lt⟩ :=
      Fin.ext (by dsimp [d1N, d2N, q0] at *; omega)
    rw [hidxR] at hpair
    rcases hpair with ⟨hn1, hn2, heq | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hn2, hn1, Or.inl heq.symm⟩
    · exact ⟨hn2, hn1, Or.inr (Or.inr ⟨h2, h1⟩)⟩
    · exact ⟨hn2, hn1, Or.inr (Or.inl ⟨h2, h1⟩)⟩
  · refine ⟨j + s - q0, by dsimp [d1N, d2N, q0] at *; omega,
      j - d1N, by dsimp [d1N, d2N, q0] at *; omega, by dsimp [d1N, d2N, q0]; omega, ?_⟩
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hjs_ge2 hjs_lt
    have hx_eq : r3X' q0 X ⟨j + s - q0, by dsimp [d1N, d2N, q0] at *; omega⟩ = X ⟨j + s, hjs_lt⟩ :=
      hsf.2
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1
      (j := j - d1N) (by dsimp [d1N, d2N, q0] at *; omega)
    have hy_eq : r3Y' q0 Y ⟨j - d1N, by dsimp [d1N, d2N, q0] at *; omega⟩ = X ⟨j, by omega⟩ := by
      have hpf2 := hpf.2
      dsimp [r3Y'] at hpf2 ⊢
      have hidx : (⟨j - d1N + q0, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mY) = ⟨j - d1N + q0, by omega⟩ :=
        rfl
      rw [hpf2]
      exact (hd1star.1.2 j (by omega) (j - d1N) (by dsimp [d1N, d2N, q0] at *; omega)
        (by dsimp [d1N]; omega)).symm
    rw [hx_eq, hy_eq]
    rcases hjw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_X'_eq_left {mX q q0 : Nat} {X : PWord mX q}
    {i : Nat} (hi : i < mX - q0) :
    r3X' q0 X ⟨i, hi⟩ = X ⟨i, by omega⟩ := rfl

private theorem r3_blocksCross_of_all_c_star_rem {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hdstar : 1 ≤ dstar)
    (hmin : HasMinStarDist2 X Y dstar) (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q}
    (hall : ∀ k : Nat, (hk : k < mX - d₂.toNat) →
      Y ⟨k, by omega⟩ = .star ∨ Y ⟨k, by omega⟩ = .col c)
    (hex : ∃ k : Nat, ∃ hk : k < mX - d₂.toNat, Y ⟨k, by omega⟩ = .star) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c (d₁ + 1) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hmY_ge_rem : rem ≤ mY := by dsimp [rem, d2N]; omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hy1_lt : y' + 1 < rem := by dsimp [rem, d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hy_lt : y' < rem := by omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_lt
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y', by omega⟩ := hpf.2
    have hx_eq : r3X' q0 X ⟨x', hx'⟩ = Y ⟨y' + 1, by omega⟩ := by
      rw [r3_X'_eq_left hx']
      exact hfc1.2 x' (by omega) (y' + 1) (by omega) (by dsimp [d1N] at hrel' ⊢; omega)
    rw [hx_eq, heqR]
    rcases hall (y' + 1) hy1_lt with h1 | h1 <;> rcases hall y' hy_lt with h2 | h2
    · rw [h1, h2]
      exact ⟨(fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
    · rw [h1, h2]
      exact ⟨(fun h => by cases h), (fun h => by cases h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [h1, h2]
      exact ⟨(fun h => by cases h), (fun h => by cases h), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rw [h1, h2]
      exact ⟨(fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
  · rcases exists_min_nat (P := fun k => ∃ hk : k < rem, Y ⟨k, by omega⟩ = .star) hex with
      ⟨k₀, ⟨hk0_rem, hk0_st⟩, hk0_min⟩
    have hk0_ne0 : k₀ ≠ 0 := by
      intro h0
      subst h0
      have hd := hmin.2 (.inr ⟨0, by omega⟩) hk0_st
      dsimp [vslotDist2, slotDist] at hd
      omega
    have hk1_rem : k₀ - 1 < rem := by omega
    have hk1_col : Y ⟨k₀ - 1, by omega⟩ = .col c := by
      rcases hall (k₀ - 1) hk1_rem with hst | hcol
      · exfalso
        have hle := hk0_min (k₀ - 1) ⟨hk1_rem, hst⟩
        omega
      · exact hcol
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hk1_rem
    have hx'_lt : k₀ + d1N < mX - q0 := by dsimp [rem, d1N, d2N, q0] at hk0_rem ⊢; omega
    refine ⟨k₀ + d1N, hx'_lt, k₀ - 1, hpf.1, by dsimp [d1N]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨k₀ + d1N, hx'_lt⟩ = Y ⟨k₀, by omega⟩ := by
      rw [r3_X'_eq_left hx'_lt]
      exact hfc1.2 (k₀ + d1N) (by omega) k₀ (by omega) (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨k₀ - 1, hpf.1⟩ = Y ⟨k₀ - 1, by omega⟩ := hpf.2
    rw [heqL, heqR, hk0_st, hk1_col]
    exact Or.inl ⟨rfl, rfl⟩

private theorem r3_blocksCross_case_d2_rem {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {delta : Int} (hbc : BlocksCross X Y c delta) (hd_lt2 : delta < d₂)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge : d₂.toNat ≤ x) (hy_rem : y < mX - d₂.toNat)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
      (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + d₂ - delta) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hd1_pos : (0 : Int) < d₁ := by omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hx'_gt : d1N < x' := by dsimp [d1N, d2N] at *; omega
    have hxm_lt : x' - d1N < mY := by dsimp [d1N, d2N, q0] at hx' ⊢; omega
    have hyd2_lt : y' + d2N < mX := by dsimp [d1N, d2N, q0] at hx' hrel' ⊢; omega
    have heqL : r3X' q0 X ⟨x', hx'⟩ = Y ⟨x' - d1N, hxm_lt⟩ := by
      rw [r3_X'_eq_left hx']
      exact hfc1.2 x' (by omega) (x' - d1N) hxm_lt (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = X ⟨y' + d2N, hyd2_lt⟩ := by
      dsimp [r3Y']
      exact (hfc1.2 (y' + d2N) hyd2_lt (y' + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)).symm
    have hpair := hbc.1 (y' + d2N) hyd2_lt (x' - d1N) hxm_lt (by dsimp [d1N, d2N] at hrel' ⊢; omega)
    rw [heqL, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := x - d2N) (by dsimp [d2N]; omega)
    have hy1_lt : y + d1N < mX - q0 := by dsimp [d1N, d2N, q0] at hy_rem ⊢; omega
    refine ⟨y + d1N, hy1_lt, x - d2N, hpf.1, by dsimp [d1N, d2N]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨y + d1N, hy1_lt⟩ = Y ⟨y, hy⟩ := by
      rw [r3_X'_eq_left hy1_lt]
      exact hfc1.2 (y + d1N) (by omega) y hy (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨x - d2N, hpf.1⟩ = X ⟨x, hx⟩ := by
      rw [hpf.2]
      exact (hfc2.2 x hx (x - d2N) (by omega) (by dsimp [d2N]; omega)).symm
    rw [heqL, heqR]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocksCross_case_gt_d1 {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd1_lt : d₁ < delta) (hd_lt2 : delta < d₂)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (_hreg : mX - (d₂.toNat - d₁.toNat) ≤ x ∨ y < d₂.toNat - d₁.toNat)
    (hngX : ¬ R3InGap d₁.toNat d₂.toNat mX mY (.inl ⟨x, hx⟩))
    (hngY : ¬ R3InGap d₁.toNat d₂.toNat mX mY (.inr ⟨y, hy⟩))
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
      (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c (d₁ + d₂ - delta) ∨
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c delta := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hpairs : ∀ (x' : Nat) (hx' : x' < mX - q0) (y' : Nat) (hy' : y' < mY - q0),
      (x' : Int) - delta = (y' : Int) →
      r3X' q0 X ⟨x', hx'⟩ ≠ .qmark ∧
      r3Y' q0 Y ⟨y', hy'⟩ ≠ .qmark ∧
      (r3X' q0 X ⟨x', hx'⟩ = r3Y' q0 Y ⟨y', hy'⟩ ∨
        (r3X' q0 X ⟨x', hx'⟩ = .star ∧ r3Y' q0 Y ⟨y', hy'⟩ = .col c) ∨
        (r3X' q0 X ⟨x', hx'⟩ = .col c ∧ r3Y' q0 Y ⟨y', hy'⟩ = .star)) := by
    intro x' hx' y' hy' hrel'
    have hx'_gt : d1N < x' := by dsimp [d1N] at *; omega
    have hxm_lt : x' - d1N < mY := by dsimp [d1N, d2N, q0] at hx' ⊢; omega
    have heqL : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, by omega⟩ := by
      rw [r3_X'_eq_left hx']
      exact (hfc1.2 x' (by omega) (x' - d1N) hxm_lt (by dsimp [d1N]; omega)).trans
        (hfc2.2 (x' + q0) (by omega) (x' - d1N) hxm_lt (by dsimp [d1N, d2N, q0]; omega)).symm
    rw [heqL]
    exact hbc.1 (x' + q0) (by omega) (y' + q0) (by omega) (by omega)
  by_cases hy_rem : y < mX - d2N
  · by_cases hx_lt : x < mX - q0
    · refine Or.inr ⟨hpairs, ?_⟩
      have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := y) hy_rem
      refine ⟨x, hx_lt, y, hpf.1, hrel, ?_⟩
      rw [r3_X'_eq_left hx_lt, hpf.2]
      exact hw
    · have hx_ge : d2N ≤ x := by
        dsimp [R3InGap] at hngX
        dsimp [d1N, d2N, q0] at hx_lt ⊢; omega
      exact Or.inl (r3_blocksCross_case_d2_rem hmYX hd1_M hd12 hfc1 hfc2 hbc hd_lt2
        hx hy hx_ge hy_rem hrel hw)
  · by_cases hy_q0 : y < q0
    · exfalso; apply hngY; dsimp [R3InGap, d1N, d2N, q0] at *; omega
    · have hx_ge_m : mX - q0 ≤ x := by dsimp [q0] at *; omega
      have hx_ge : d2N ≤ x := by
        dsimp [R3InGap] at hngX
        dsimp [d1N, d2N, q0] at hx_ge_m ⊢; omega
      refine Or.inr ⟨hpairs, ?_⟩
      have hx'_lt : x - q0 < mX - q0 := by dsimp [d1N, d2N, q0] at hx_ge hx ⊢; omega
      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hx_ge hx
      refine ⟨x - q0, hx'_lt, y - q0, by omega, by dsimp [q0]; omega, ?_⟩
      have heqL : r3X' q0 X ⟨x - q0, hx'_lt⟩ = X ⟨x, hx⟩ := hsf.2
      have heqR : r3Y' q0 Y ⟨y - q0, by omega⟩ = Y ⟨y, hy⟩ := by
        dsimp [r3Y']
        have hidx : (⟨y - q0 + q0, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [q0]; omega)
        rw [hidx]
      rw [heqL, heqR]
      exact hw

private theorem r3_blocksCross_case_le0 {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hmYX : mY ≤ mX) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁)
    {c : Fin q} {delta : Int} (hbc : BlocksCross X Y c delta) (hd_le0 : delta ≤ 0)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_lt : x < d₁.toNat) (hy_rem : y < mX - d₂.toNat)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
      (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) :
    Blocks1 (r3X' (d₂.toNat - d₁.toNat) X) c (d₁.toNat - delta).toNat := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let s := (d1N - delta).toNat
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hs0 : 0 < s := by dsimp [s, d1N]; omega
  have hxs_lt : x + s < mX - q0 := by dsimp [s, d1N, d2N, q0] at *; omega
  have hs_lt : s < mX - q0 := by omega
  refine ⟨hs0, hs_lt, ?_, ?_⟩
  · intro j hj
    have hj_lt : j < mX - q0 := by omega
    have hy'_lt : j + s - d1N < mY := by dsimp [s, d1N, d2N, q0] at hj ⊢; omega
    have heqR : r3X' q0 X ⟨j + s, hj⟩ = Y ⟨j + s - d1N, hy'_lt⟩ := by
      rw [r3_X'_eq_left hj]
      exact hfc1.2 (j + s) (by omega) (j + s - d1N) hy'_lt (by dsimp [s, d1N]; omega)
    rw [r3_X'_eq_left hj_lt, heqR]
    exact hbc.1 j (by omega) (j + s - d1N) hy'_lt (by dsimp [s, d1N]; omega)
  · refine ⟨x, hxs_lt, ?_⟩
    have heqR : r3X' q0 X ⟨x + s, hxs_lt⟩ = Y ⟨y, hy⟩ := by
      rw [r3_X'_eq_left hxs_lt]
      exact hfc1.2 (x + s) (by omega) y hy (by dsimp [s, d1N]; omega)
    rw [r3_X'_eq_left (by omega), heqR]
    exact hw

private theorem r3_blocksCross_case_lt_d1_2d1 {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {delta : Int} (hbc : BlocksCross X Y c delta) (hd_lt1 : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
      (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hcase : (d₁.toNat ≤ x ∧ x < mX - (d₂.toNat - d₁.toNat) ∧ y < mX - d₂.toNat) ∨
      (d₂.toNat ≤ x ∧ d₂.toNat - d₁.toNat ≤ y ∧ y < (mX - d₂.toNat) + (d₂.toNat - d₁.toNat))) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c (2 * d₁ - delta) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hd1_pos : (0 : Int) < d₁ := by omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hx'_gt : d1N < x' := by dsimp [d1N] at *; omega
    have hxm_lt : x' - d1N < mY := by dsimp [d1N, d2N, q0] at hx' ⊢; omega
    have hyd2_lt : y' + d2N < mX := by dsimp [d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hyd1_lt : y' + d1N < mX := by dsimp [d1N, d2N] at *; omega
    have heqL : r3X' q0 X ⟨x', hx'⟩ = Y ⟨x' - d1N, hxm_lt⟩ := by
      rw [r3_X'_eq_left hx']
      exact hfc1.2 x' (by omega) (x' - d1N) hxm_lt (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = X ⟨y' + d1N, hyd1_lt⟩ := by
      dsimp [r3Y']
      have h1 := hfc1.2 (y' + d2N) hyd2_lt (y' + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)
      have h2 := hfc2.2 (y' + d2N) hyd2_lt y' (by omega) (by dsimp [d2N]; omega)
      have h3 := hfc1.2 (y' + d1N) hyd1_lt y' (by omega) (by dsimp [d1N]; omega)
      exact h1.symm.trans (h2.trans h3.symm)
    have hpair := hbc.1 (y' + d1N) hyd1_lt (x' - d1N) hxm_lt (by dsimp [d1N] at hrel' ⊢; omega)
    rw [heqL, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · rcases hcase with ⟨hx1, hx2, hy_rem⟩ | ⟨hx2, hy1, hy2⟩
    · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := x - d1N) (by dsimp [d1N, d2N, q0] at *; omega)
      have hy1_lt : y + d1N < mX - q0 := by dsimp [d1N, d2N, q0] at hy_rem ⊢; omega
      refine ⟨y + d1N, hy1_lt, x - d1N, hpf.1, by dsimp [d1N]; omega, ?_⟩
      have heqL : r3X' q0 X ⟨y + d1N, hy1_lt⟩ = Y ⟨y, hy⟩ := by
        rw [r3_X'_eq_left hy1_lt]
        exact hfc1.2 (y + d1N) (by omega) y hy (by dsimp [d1N]; omega)
      have heqR : r3Y' q0 Y ⟨x - d1N, hpf.1⟩ = X ⟨x, hx⟩ := by
        rw [hpf.2]
        exact (hfc1.2 x hx (x - d1N) (by omega) (by dsimp [d1N]; omega)).symm
      rw [heqL, heqR]
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := x - d2N) (by dsimp [d2N]; omega)
      have hyd1_ge : d2N ≤ y + d1N := by dsimp [d1N, d2N, q0] at *; omega
      have hyd1_lt : y + d1N < mX := by dsimp [d1N, d2N, q0] at *; omega
      have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hyd1_ge hyd1_lt
      refine ⟨y + d1N - q0, hsf.1, x - d2N, hpf.1, by dsimp [d1N, d2N, q0]; omega, ?_⟩
      have heqL : r3X' q0 X ⟨y + d1N - q0, hsf.1⟩ = Y ⟨y, hy⟩ := by
        rw [hsf.2]
        exact hfc1.2 (y + d1N) hyd1_lt y hy (by dsimp [d1N]; omega)
      have heqR : r3Y' q0 Y ⟨x - d2N, hpf.1⟩ = X ⟨x, hx⟩ := by
        rw [hpf.2]
        exact (hfc2.2 x hx (x - d2N) (by omega) (by dsimp [d2N]; omega)).symm
      rw [heqL, heqR]
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_Y_case2_C1_pairs {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) :
    (∀ (x' : Nat) (hx' : x' < mX - (d₂.toNat - d₁.toNat))
       (y' : Nat) (hy' : y' < mY - (d₂.toNat - d₁.toNat)),
      (x' : Int) - (d₁ + (s : Int) - ((d₂.toNat - d₁.toNat : Nat) : Int)) = (y' : Int) →
      r3X' (d₂.toNat - d₁.toNat) X ⟨x', hx'⟩ ≠ .qmark ∧
      r3Y' (d₂.toNat - d₁.toNat) Y ⟨y', hy'⟩ ≠ .qmark ∧
      (r3X' (d₂.toNat - d₁.toNat) X ⟨x', hx'⟩ = r3Y' (d₂.toNat - d₁.toNat) Y ⟨y', hy'⟩ ∨
        (r3X' (d₂.toNat - d₁.toNat) X ⟨x', hx'⟩ = .star ∧
         r3Y' (d₂.toNat - d₁.toNat) Y ⟨y', hy'⟩ = .col c) ∨
        (r3X' (d₂.toNat - d₁.toNat) X ⟨x', hx'⟩ = .col c ∧
         r3Y' (d₂.toNat - d₁.toNat) Y ⟨y', hy'⟩ = .star))) ∧
    (¬ BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
        (d₁ + (s : Int) - ((d₂.toNat - d₁.toNat : Nat) : Int)) →
      ∀ k : Nat, (hks : k + s < mX - d₁.toNat) →
        Y ⟨k, by omega⟩ = Y ⟨k + s, by omega⟩) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hpairs : ∀ (x' : Nat) (hx' : x' < mX - q0) (y' : Nat) (hy' : y' < mY - q0),
      (x' : Int) - (d₁ + (s : Int) - (q0 : Int)) = (y' : Int) →
      r3X' q0 X ⟨x', hx'⟩ ≠ .qmark ∧
      r3Y' q0 Y ⟨y', hy'⟩ ≠ .qmark ∧
      (r3X' q0 X ⟨x', hx'⟩ = r3Y' q0 Y ⟨y', hy'⟩ ∨
        (r3X' q0 X ⟨x', hx'⟩ = .star ∧ r3Y' q0 Y ⟨y', hy'⟩ = .col c) ∨
        (r3X' q0 X ⟨x', hx'⟩ = .col c ∧ r3Y' q0 Y ⟨y', hy'⟩ = .star)) := by
    intro x' hx' y' hy' hrel'
    have hx'_gt : d1N < x' := by dsimp [d1N, q0] at *; omega
    have hxm_lt : x' - d1N < mY := by dsimp [d1N, d2N, q0] at hx' ⊢; omega
    have hxq_lt : x' + q0 < mX := by omega
    have hys_lt : y' + s < mY := by dsimp [d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hyd2_lt : y' + d2N < mX := by dsimp [d1N, d2N, q0] at hx' hrel' ⊢; omega
    have heqL : r3X' q0 X ⟨x', hx'⟩ = Y ⟨y' + s, hys_lt⟩ := by
      rw [r3_X'_eq_left hx']
      have h1 := hfc1.2 x' (by omega) (x' - d1N) hxm_lt (by dsimp [d1N]; omega)
      have h2 := hfc2.2 (x' + q0) hxq_lt (x' - d1N) hxm_lt (by dsimp [d1N, d2N, q0]; omega)
      have h3 := hfc1.2 (x' + q0) hxq_lt (y' + s) hys_lt (by dsimp [d1N, q0] at hrel' ⊢; omega)
      exact h1.trans (h2.symm.trans h3)
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y', by omega⟩ := by
      dsimp [r3Y']
      have h1 := hfc1.2 (y' + d2N) hyd2_lt (y' + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)
      have h2 := hfc2.2 (y' + d2N) hyd2_lt y' (by omega) (by dsimp [d2N]; omega)
      exact h1.symm.trans h2
    have hpair := hb.2.2.1 y' hys_lt
    rw [heqL, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  refine ⟨hpairs, ?_⟩
  intro hno k hks
  have hx'_lt : k + d1N + s - q0 < mX - q0 := by dsimp [d1N, d2N, q0] at *; omega
  have hy'_lt : k < mY - q0 := by dsimp [d1N, d2N, q0] at *; omega
  have hks_mY : k + s < mY := by dsimp [d1N] at *; omega
  have hrel' : ((k + d1N + s - q0 : Nat) : Int) - (d₁ + (s : Int) - (q0 : Int)) = (k : Int) := by
    dsimp [d1N, d2N, q0] at *; omega
  have heqL : r3X' q0 X ⟨k + d1N + s - q0, hx'_lt⟩ = Y ⟨k + s, hks_mY⟩ := by
    rw [r3_X'_eq_left hx'_lt]
    have h1 := hfc1.2 (k + d1N + s - q0) (by omega) (k + s - q0) (by omega) (by dsimp [d1N]; omega)
    have h2 := hfc2.2 (k + d1N + s) (by dsimp [d1N, d2N, q0] at *; omega) (k + s - q0) (by omega)
      (by dsimp [d1N, d2N, q0] at *; omega)
    have h3 := hfc1.2 (k + d1N + s) (by dsimp [d1N, d2N, q0] at *; omega) (k + s) hks_mY
      (by dsimp [d1N]; omega)
    exact h1.trans (h2.symm.trans h3)
  have heqR : r3Y' q0 Y ⟨k, hy'_lt⟩ = Y ⟨k, by omega⟩ := by
    have hyd2_lt : k + d2N < mX := by dsimp [d1N, d2N, q0] at *; omega
    dsimp [r3Y']
    have h1 := hfc1.2 (k + d2N) hyd2_lt (k + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)
    have h2 := hfc2.2 (k + d2N) hyd2_lt k (by omega) (by dsimp [d2N]; omega)
    exact h1.symm.trans h2
  rcases (hb.2.2.1 k hks_mY).2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact heq
  · exfalso; apply hno; refine ⟨hpairs, k + d1N + s - q0, hx'_lt, k, hy'_lt, hrel', ?_⟩
    rw [heqL, heqR]; exact Or.inr ⟨h2, h1⟩
  · exfalso; apply hno; refine ⟨hpairs, k + d1N + s - q0, hx'_lt, k, hy'_lt, hrel', ?_⟩
    rw [heqL, heqR]; exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_Y_case2_fmY {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s)
    (hs_lt : s < mY - (mX - d₂.toNat))
    {p : Nat} (_hp_bnd : mY - (mX - d₂.toNat) ≤ p) (hfmY : FullMatch1 Y p)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hks : k + s < mY) (hp_le : p ≤ k + s)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, hks⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, hks⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (p : Int) - (s : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hd1_pos : (0 : Int) < d₁ := by omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hx'_gt : d1N < x' := by dsimp [d1N] at *; omega
    have hxm_lt : x' - d1N < mY := by dsimp [d1N, d2N, q0] at hx' ⊢; omega
    have hyd2_lt : y' + d2N < mX := by dsimp [d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hyp_lt : y' + p < mY := by omega
    have heqL : r3X' q0 X ⟨x', hx'⟩ = Y ⟨x' - d1N, hxm_lt⟩ := by
      rw [r3_X'_eq_left hx']
      exact hfc1.2 x' (by omega) (x' - d1N) hxm_lt (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y' + p, hyp_lt⟩ := by
      dsimp [r3Y']
      have h1 := hfc1.2 (y' + d2N) hyd2_lt (y' + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)
      have h2 := hfc2.2 (y' + d2N) hyd2_lt y' (by omega) (by dsimp [d2N]; omega)
      exact h1.symm.trans (h2.trans (hfmY y' hyp_lt))
    have hpair := hb.2.2.1 (x' - d1N) (by dsimp [d1N] at hrel' hyp_lt ⊢; omega)
    have hidx : (⟨(x' - d1N) + s, by dsimp [d1N] at hrel' hyp_lt ⊢; omega⟩ : Fin mY) =
        ⟨y' + p, hyp_lt⟩ := Fin.ext (by dsimp [d1N] at hrel' ⊢; omega)
    rw [hidx] at hpair
    rw [heqL, heqR]
    exact ⟨hpair.1, hpair.2.1, hpair.2.2⟩
  · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := k + s - p) (by omega)
    have hk_lt : k + d1N < mX - q0 := by dsimp [d1N, d2N, q0] at hk_rem ⊢; omega
    refine ⟨k + d1N, hk_lt, k + s - p, hpf.1, by dsimp [d1N]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨k + d1N, hk_lt⟩ = Y ⟨k, by omega⟩ := by
      rw [r3_X'_eq_left hk_lt]
      exact hfc1.2 (k + d1N) (by omega) k (by omega) (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨k + s - p, hpf.1⟩ = Y ⟨k + s, hks⟩ := by
      rw [hpf.2]
      have hfm := hfmY (k + s - p) (by omega)
      have hidx : (⟨k + s - p + p, by omega⟩ : Fin mY) = ⟨k + s, hks⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hfm
      exact hfm
    rw [heqL, heqR]
    exact hw

private theorem r3_blocks1_Y_case2_fmc_ge {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s) (hs_lt : s < mY - (mX - d₂.toNat))
    {kdp : Nat} (hkdp_gt : d₂.toNat - d₁.toNat < kdp)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int))) (hs_le : s ≤ kdp)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hks : k + s < mY) (hkdp_le : kdp ≤ k + s)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, hks⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, hks⟩ = .star)) :
    Blocks1 (r3X' (d₂.toNat - d₁.toNat) X) c (d₁.toNat + kdp - s) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let sp := d1N + kdp - s
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hsp0 : 0 < sp := by dsimp [sp, d1N]; omega
  have hks_x : (k + s - kdp) + sp = k + d1N := by dsimp [sp, d1N]; omega
  have hsp_lt : sp < mX - q0 := by dsimp [sp, d1N, d2N, q0] at *; omega
  refine ⟨hsp0, hsp_lt, ?_, ?_⟩
  · intro i' hi'
    have hi'_lt : i' < mX - q0 := by omega
    have hik_lt : i' + kdp < mY := by omega
    have his_lt : i' + sp - d1N < mY := by dsimp [sp, d1N, d2N, q0] at hi' ⊢; omega
    have heqL : r3X' q0 X ⟨i', hi'_lt⟩ = Y ⟨i' + kdp, hik_lt⟩ := by
      rw [r3_X'_eq_left hi'_lt]
      exact hfc_neg.2 i' (by omega) (i' + kdp) hik_lt (by omega)
    have heqR : r3X' q0 X ⟨i' + sp, hi'⟩ = Y ⟨i' + sp - d1N, his_lt⟩ := by
      rw [r3_X'_eq_left hi']
      exact hfc1.2 (i' + sp) (by omega) (i' + sp - d1N) his_lt (by dsimp [sp, d1N]; omega)
    have hpair := hb.2.2.1 (i' + sp - d1N) (by dsimp [sp, d1N] at hik_lt ⊢; omega)
    have hidx : (⟨(i' + sp - d1N) + s, by dsimp [sp, d1N] at hik_lt ⊢; omega⟩ : Fin mY) =
        ⟨i' + kdp, hik_lt⟩ := Fin.ext (by dsimp [sp, d1N]; omega)
    rw [hidx] at hpair
    rw [heqL, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hx_lt : k + s - kdp + sp < mX - q0 := by dsimp [sp, d1N, d2N, q0] at *; omega
    refine ⟨k + s - kdp, hx_lt, ?_⟩
    have heqL : r3X' q0 X ⟨k + s - kdp, by omega⟩ = Y ⟨k + s, hks⟩ := by
      rw [r3_X'_eq_left (by omega)]
      exact hfc_neg.2 (k + s - kdp) (by omega) (k + s) hks (by omega)
    have heqR : r3X' q0 X ⟨k + s - kdp + sp, hx_lt⟩ = Y ⟨k, by omega⟩ := by
      rw [r3_X'_eq_left hx_lt]
      exact hfc1.2 (k + s - kdp + sp) (by omega) k (by omega) (by dsimp [sp, d1N]; omega)
    rw [heqL, heqR]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_Y_case2_fmc_dp2_pos {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s) (hs_lt : s < mY - (mX - d₂.toNat))
    {kdp : Nat} (hkdp_gt : d₂.toNat - d₁.toNat < kdp) (_hkdp_lt : kdp < s)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int)))
    {dp2 : Int} (hdp2_ge : d₁ ≤ dp2) (hfc_pos : FullMatchCross X Y dp2)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hks : k + s < mY)
    (hle : (kdp : Int) + dp2 ≤ (k + s : Int))
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, hks⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, hks⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (kdp : Int) + dp2 - (s : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hdp2_pos : 0 < dp2 := by omega
  let dp2N := dp2.toNat
  have hsum_gt : s < kdp + dp2N := by dsimp [dp2N, d1N, d2N, q0] at *; omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hx'_gt : d1N < x' := by dsimp [d1N, dp2N] at *; omega
    have hxm_lt : x' - d1N < mY := by dsimp [d1N, d2N, q0] at hx' ⊢; omega
    have hyd2_lt : y' + d2N < mX := by dsimp [d1N, d2N, q0, dp2N] at hx' hrel' ⊢; omega
    have hydp_lt : y' + dp2N < mX := by dsimp [d1N, d2N, q0, dp2N] at hx' hrel' hs_lt ⊢; omega
    have hyk_lt : y' + dp2N + kdp < mY := by dsimp [d1N, d2N, q0, dp2N] at hx' hrel' hs_lt ⊢; omega
    have heqL : r3X' q0 X ⟨x', hx'⟩ = Y ⟨x' - d1N, hxm_lt⟩ := by
      rw [r3_X'_eq_left hx']
      exact hfc1.2 x' (by omega) (x' - d1N) hxm_lt (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y' + dp2N + kdp, hyk_lt⟩ := by
      dsimp [r3Y']
      have h1 := hfc1.2 (y' + d2N) hyd2_lt (y' + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)
      have h2 := hfc2.2 (y' + d2N) hyd2_lt y' (by omega) (by dsimp [d2N]; omega)
      have h3 := hfc_pos.2 (y' + dp2N) hydp_lt y' (by omega) (by dsimp [dp2N]; omega)
      have h4 := hfc_neg.2 (y' + dp2N) hydp_lt (y' + dp2N + kdp) hyk_lt (by omega)
      exact h1.symm.trans (h2.trans (h3.symm.trans h4))
    have hpair := hb.2.2.1 (x' - d1N) (by dsimp [d1N, dp2N] at hrel' hyk_lt ⊢; omega)
    have hidx : (⟨(x' - d1N) + s, by dsimp [d1N, dp2N] at hrel' hyk_lt ⊢; omega⟩ : Fin mY) =
        ⟨y' + dp2N + kdp, hyk_lt⟩ := Fin.ext (by dsimp [d1N, dp2N] at hrel' ⊢; omega)
    rw [hidx] at hpair
    rw [heqL, heqR]
    exact ⟨hpair.1, hpair.2.1, hpair.2.2⟩
  · have hy'_rem : k + s - (kdp + dp2N) < mX - d2N := by dsimp [dp2N, d2N] at *; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy'_rem
    have hx'_lt : k + d1N < mX - q0 := by dsimp [d1N, d2N, q0] at hk_rem ⊢; omega
    refine ⟨k + d1N, hx'_lt, k + s - (kdp + dp2N), hpf.1, by dsimp [d1N, dp2N]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨k + d1N, hx'_lt⟩ = Y ⟨k, by omega⟩ := by
      rw [r3_X'_eq_left hx'_lt]
      exact hfc1.2 (k + d1N) (by omega) k (by omega) (by dsimp [d1N]; omega)
    have heqR : r3Y' q0 Y ⟨k + s - (kdp + dp2N), hpf.1⟩ = Y ⟨k + s, hks⟩ := by
      rw [hpf.2]
      have hx_mid_lt : k + s - kdp < mX := by omega
      have h1 := hfc_pos.2 (k + s - kdp) hx_mid_lt (k + s - (kdp + dp2N)) (by omega)
        (by dsimp [dp2N]; omega)
      have h2 := hfc_neg.2 (k + s - kdp) hx_mid_lt (k + s) hks (by omega)
      exact h1.symm.trans h2
    rw [heqL, heqR]
    exact hw

private theorem r3_blocks1_Y_case2_fmc_dp2_neg_rem {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s)
    {kdp kdp2 : Nat} (hkdp_lt : kdp < s) (hkdp12 : kdp < kdp2)
    (hfc_neg1 : FullMatchCross X Y (-(kdp : Int)))
    (hfc_neg2 : FullMatchCross X Y (-(kdp2 : Int)))
    (hrem_bnd : mY - s - (kdp2 - kdp) ≤ mX - d₂.toNat)
    {k : Nat} (hk_rem : k < mX - d₂.toNat)
    (hks2 : k + s + (kdp2 - kdp) < mY)
    (hs_gt : d₂.toNat - d₁.toNat < s)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    Blocks1 (r3Y' (d₂.toNat - d₁.toNat) Y) c (s - (d₂.toNat - d₁.toNat) + (kdp2 - kdp)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let d := kdp2 - kdp
  let s' := s - q0 + d
  have hs'0 : 0 < s' := by dsimp [s', d, q0] at *; omega
  have hs'_lt : s' < mY - q0 := by dsimp [s', d, q0] at *; omega
  refine ⟨hs'0, hs'_lt, ?_, ?_⟩
  · intro j' hj'
    have hj'_rem : j' < mX - d2N := by dsimp [s', d, d2N, q0] at hj' hrem_bnd ⊢; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hj'_rem
    have hjs_lt : j' + s < mY := by omega
    have hxm_lt : j' + s - kdp < mX := by omega
    have heqL : r3Y' q0 Y ⟨j', by omega⟩ = Y ⟨j', by omega⟩ := hpf.2
    have heqR : r3Y' q0 Y ⟨j' + s', hj'⟩ = Y ⟨j' + s, hjs_lt⟩ := by
      dsimp [r3Y']
      have h1 := hfc_neg1.2 (j' + s - kdp) hxm_lt (j' + s) hjs_lt (by omega)
      have h2 := hfc_neg2.2 (j' + s - kdp) hxm_lt (j' + s' + q0) (by omega)
        (by dsimp [s', d, q0] at *; omega)
      exact h2.symm.trans h1
    rw [heqL, heqR]
    exact hb.2.2.1 j' hjs_lt
  · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hk_rem
    have hk_bnd : k + s' < mY - q0 := by dsimp [s', d, q0] at *; omega
    refine ⟨k, hk_bnd, ?_⟩
    have heqL : r3Y' q0 Y ⟨k, by omega⟩ = Y ⟨k, by omega⟩ := hpf.2
    have heqR : r3Y' q0 Y ⟨k + s', hk_bnd⟩ = Y ⟨k + s, by omega⟩ := by
      dsimp [r3Y']
      have hxm_lt : k + s - kdp < mX := by omega
      have h1 := hfc_neg1.2 (k + s - kdp) hxm_lt (k + s) (by omega) (by omega)
      have h2 := hfc_neg2.2 (k + s - kdp) hxm_lt (k + s' + q0) (by omega)
        (by dsimp [s', d, q0] at *; omega)
      exact h2.symm.trans h1
    rw [heqL, heqR]
    exact hw

/-! ### Window, Negative-Cross, and Full Reductions (`Y`, `X`, `Cross`) -/

private theorem r3_rem_ge_two_dstar {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) {d₂ : Int} (hd2_pos : 0 ≤ d₂)
    (hd2star : StarCrossShift X Y d₂) :
    2 * dstar + 1 ≤ mX - d₂.toNat := by
  rcases hd2star with ⟨_, i₂, j₂, hij2, hi2st, hj2st⟩
  have h1 := hmin.2 (.inr j₂) hj2st
  have h2 := hmin.2 (.inl i₂) hi2st
  dsimp [vslotDist2, slotDist] at h1 h2
  omega

private theorem r3_no_cross_neg_le_q0 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    {kdp : Nat} (hkdp_pos : 0 < kdp) (hkdp_le : kdp ≤ d₂.toNat - d₁.toNat) :
    ¬ FullMatchCross X Y (-↑kdp) := by
  intro hfc
  let d1N := d₁.toNat
  let p := d1N + kdp
  have hfm : FullMatch1 X p := by
    intro i hi
    have hik_lt : i + kdp < mY := by dsimp [p, d1N] at hi ⊢; omega
    have h1 := hfc.2 i (by omega) (i + kdp) hik_lt (by omega)
    have hid_lt : d1N + (i + kdp) < mX := by dsimp [p, d1N] at hi ⊢; omega
    have h2 := hfc1.2 (d1N + (i + kdp)) hid_lt (i + kdp) hik_lt (by dsimp [d1N]; omega)
    have hidx : (⟨d1N + (i + kdp), hid_lt⟩ : Fin mX) = ⟨i + p, hi⟩ :=
      Fin.ext (by dsimp [p, d1N]; omega)
    rw [h1, ← h2, hidx]
  have hpb := hp_bnd p (by dsimp [p]; omega) hfm
  dsimp [p, d1N] at hpb
  omega

private theorem r3_fmc_neg_gt_q0 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    {dp : Int} (hdp_neg : dp < 0) (hfc : FullMatchCross X Y dp) :
    d₂.toNat - d₁.toNat < (-dp).toNat := by
  refine Classical.byContradiction fun hle => ?_
  have hle' : (-dp).toNat ≤ d₂.toNat - d₁.toNat := by omega
  have hneg : dp = -↑((-dp).toNat) := by omega
  rw [hneg] at hfc
  exact r3_no_cross_neg_le_q0 hmYX hd1_M hd12 hfc1 hp_bnd (by omega) hle' hfc

private theorem r3_fmY_of_neg_cross {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ : Int} (hd1_pos : 0 ≤ d₁) (hfc1 : FullMatchCross X Y d₁)
    {kdp : Nat} (hkdp_pos : 0 < kdp) (hfc : FullMatchCross X Y (-↑kdp)) :
    FullMatch1 Y (d₁.toNat + kdp) := by
  intro j hj
  let d1N := d₁.toNat
  have hdj_lt : d1N + j < mX := by dsimp [d1N]; omega
  have h1 := hfc1.2 (d1N + j) hdj_lt j (by omega) (by dsimp [d1N]; omega)
  have h2 := hfc.2 (d1N + j) hdj_lt (j + (d1N + kdp)) hj (by dsimp [d1N]; omega)
  rw [← h1, h2]

private theorem r3_half1_X_lt_rem {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hno_neg : ¬ ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {i : Nat} (hi_lt : i < d₁.toNat)
    (hi_val : X ⟨i, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .star ∨
      X ⟨i, by
        have hd2_lt : d₂.toNat < mX := by
          rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
        omega⟩ = .col c) :
    i ≤ dstar ∨ ∃ p : Nat, d₂.toNat < p ∧ FullMatch1 X p ∧ i + p < mX := by
  have hd2_lt : d₂.toNat < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
  have hrem2 := r3_rem_ge_two_dstar hinv.hmin (by omega) hd2star
  have hmX_d2 : d₂.toNat + 2 * dstar + 1 ≤ mX := by omega
  have hreach := r3_reach2_of_star_or_col hinv hc (w := .inl ⟨i, by omega⟩) hi_val
  have hP : ∀ u : VSlot mX mY, Reach2 X Y dstar u →
      ∀ (x : Nat) (hx : x < mX), u = .inl ⟨x, hx⟩ → x < d₁.toNat →
        x ≤ dstar ∨ ∃ p : Nat, d₂.toNat < p ∧ FullMatch1 X p ∧ x + p < mX := by
    intro u hr
    induction hr with
    | shell u _ hdist =>
      intro x hx hu hx_lt
      subst hu
      dsimp [vslotDist2, slotDist] at hdist
      omega
    | step u v _ hedge _ _ =>
      intro x hx hv hx_lt
      rcases hedge with hX | hY | hC
      · rcases hX with ⟨i₁, i₂, p, hp0, hfm, hrel, hpair⟩
        have hpb := hp_bnd p hp0 hfm
        have hi1_lt := i₁.isLt
        have hi2_lt := i₂.isLt
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · have hx2 : x = i₂.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
          exfalso; omega
        · have hx1 : x = i₁.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
          exact Or.inr ⟨p, by omega, hfm, by omega⟩
      · rcases hY with ⟨_, _, _, _, _, _, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
      · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · exact absurd (hv.symm.trans hveq) (by simp)
        · have hx_eq : x = i'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
          have hj_lt := j'.isLt
          by_cases hd_neg : dp < 0
          · exact absurd ⟨dp, hd_neg, hfc⟩ hno_neg
          · by_cases hd_mid : dp ≤ (mX : Int) - mY
            · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
            · by_cases hd_lt1 : dp < d₁
              · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
              · exfalso; omega
  exact hP (.inl ⟨i, by omega⟩) hreach i (by omega) rfl hi_lt

private theorem r3_half1_Y_ge_mY_sub_rem {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    (hno_neg : ¬ ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {j : Nat} (hj_ge : mX - d₁.toNat ≤ j) (hj_lt : j < mY)
    (hj_val : Y ⟨j, hj_lt⟩ = .star ∨ Y ⟨j, hj_lt⟩ = .col c) :
    mY - 1 - dstar ≤ j ∨ ∃ p : Nat, mY - (mX - d₂.toNat) ≤ p ∧ FullMatch1 Y p ∧ p ≤ j := by
  have hd2_lt : d₂.toNat < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
  have hrem2 := r3_rem_ge_two_dstar hinv.hmin (by omega) hd2star
  have hmX_d2 : d₂.toNat + 2 * dstar + 1 ≤ mX := by omega
  have hreach := r3_reach2_of_star_or_col hinv hc (w := .inr ⟨j, hj_lt⟩) hj_val
  have hP : ∀ u : VSlot mX mY, Reach2 X Y dstar u →
      ∀ (y : Nat) (hy : y < mY), u = .inr ⟨y, hy⟩ → mX - d₁.toNat ≤ y →
        mY - 1 - dstar ≤ y ∨ ∃ p : Nat, mY - (mX - d₂.toNat) ≤ p ∧ FullMatch1 Y p ∧ p ≤ y := by
    intro u hr
    induction hr with
    | shell u _ hdist =>
      intro y hy hu hy_ge
      subst hu
      dsimp [vslotDist2, slotDist] at hdist
      omega
    | step u v _ hedge _ _ =>
      intro y hy hv hy_ge
      rcases hedge with hX | hY | hC
      · rcases hX with ⟨_, _, _, _, _, _, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
      · rcases hY with ⟨j₁, j₂, p, hp0, hfm, hrel, hpair⟩
        have hpb := hpY_bnd p hp0 hfm
        have hj1_lt := j₁.isLt
        have hj2_lt := j₂.isLt
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · have hy2 : y = j₂.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
          exact Or.inr ⟨p, hpb, hfm, by omega⟩
        · have hy1 : y = j₁.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
          exfalso; omega
      · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · have hy_eq : y = j'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
          have hi_lt := i'.isLt
          by_cases hd_neg : dp < 0
          · exact absurd ⟨dp, hd_neg, hfc⟩ hno_neg
          · by_cases hd_mid : dp ≤ (mX : Int) - mY
            · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
            · by_cases hd_lt1 : dp < d₁
              · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
              · exfalso; omega
        · exact absurd (hv.symm.trans hveq) (by simp)
  exact hP (.inr ⟨j, hj_lt⟩) hreach j hj_lt rfl hj_ge

private theorem r3_half1_Y_ge_mY_sub_rem_star {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    (hno_neg : ¬ ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp)
    {j : Nat} (hj_ge : mX - d₁.toNat ≤ j) (hj_lt : j < mY)
    (hj_st : Y ⟨j, hj_lt⟩ = .star) :
    ∃ p : Nat, mY - (mX - d₂.toNat) ≤ p ∧ FullMatch1 Y p ∧ p ≤ j := by
  rcases hd2star with ⟨_, i₂, j₂, hij2, _, hj2st⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hsc := hinv.hsconn (.inr j₂) (.inr ⟨j, hj_lt⟩) hj2st hj_st
  have hP : ∀ u : VSlot mX mY, StarConn X Y (.inr j₂) u →
      ∀ (y : Nat) (hy : y < mY), u = .inr ⟨y, hy⟩ → mX - d₁.toNat ≤ y →
        ∃ p : Nat, mY - (mX - d₂.toNat) ≤ p ∧ FullMatch1 Y p ∧ p ≤ y := by
    intro u h
    induction h with
    | refl =>
      intro y hy hu hy_ge
      have hy_eq : y = j₂.val := congrArg Fin.val (Sum.inr.inj hu.symm)
      exfalso; omega
    | step _ hedge _ _ =>
      intro y hy hv hy_ge
      rcases hedge with hX | hY | hC
      · rcases hX with ⟨_, _, _, _, _, _, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
      · rcases hY with ⟨j₁', j₂', p, hp0, hfm, hrel, hpair⟩
        have hpb := hpY_bnd p hp0 hfm
        have hj1_lt := j₁'.isLt
        have hj2'_lt := j₂'.isLt
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · have hy2 : y = j₂'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
          exact ⟨p, hpb, hfm, by omega⟩
        · have hy1 : y = j₁'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
          exfalso; omega
      · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · have hy_eq : y = j'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
          have hi_lt := i'.isLt
          by_cases hd_neg : dp < 0
          · exact absurd ⟨dp, hd_neg, hfc⟩ hno_neg
          · by_cases hd_mid : dp ≤ (mX : Int) - mY
            · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
            · by_cases hd_lt1 : dp < d₁
              · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
              · exfalso; omega
        · exact absurd (hv.symm.trans hveq) (by simp)
  exact hP (.inr ⟨j, hj_lt⟩) hsc j hj_lt rfl hj_ge

private theorem r3_half1_X_lt_rem_star {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hno_neg : ¬ ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp)
    {i : Nat} (hi_lt : i < d₁.toNat)
    (hi_st : X ⟨i, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .star) :
    ∃ p : Nat, d₂.toNat < p ∧ FullMatch1 X p ∧ i + p < mX := by
  rcases hd2star with ⟨_, i₂, j₂, hij2, hi2st, _⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hsc := hinv.hsconn (.inl i₂) (.inl ⟨i, by omega⟩) hi2st hi_st
  have hP : ∀ u : VSlot mX mY, StarConn X Y (.inl i₂) u →
      ∀ (x : Nat) (hx : x < mX), u = .inl ⟨x, hx⟩ → x < d₁.toNat →
        ∃ p : Nat, d₂.toNat < p ∧ FullMatch1 X p ∧ x + p < mX := by
    intro u h
    induction h with
    | refl =>
      intro x hx hu hx_lt
      have hx_eq : x = i₂.val := congrArg Fin.val (Sum.inl.inj hu.symm)
      exfalso; omega
    | step _ hedge _ _ =>
      intro x hx hv hx_lt
      rcases hedge with hX | hY | hC
      · rcases hX with ⟨i₁', i₂', p, hp0, hfm, hrel, hpair⟩
        have hpb := hp_bnd p hp0 hfm
        have hi1_lt := i₁'.isLt
        have hi2'_lt := i₂'.isLt
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · have hx2 : x = i₂'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
          exfalso; omega
        · have hx1 : x = i₁'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
          exact ⟨p, by omega, hfm, by omega⟩
      · rcases hY with ⟨_, _, _, _, _, _, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
      · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
        rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
        · exact absurd (hv.symm.trans hveq) (by simp)
        · have hx_eq : x = i'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
          have hj_lt := j'.isLt
          by_cases hd_neg : dp < 0
          · exact absurd ⟨dp, hd_neg, hfc⟩ hno_neg
          · by_cases hd_mid : dp ≤ (mX : Int) - mY
            · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hd_mid)
            · by_cases hd_lt1 : dp < d₁
              · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hd_lt1)
              · exfalso; omega
  exact hP (.inl ⟨i, by omega⟩) hsc i (by omega) rfl hi_lt

private theorem r3_blocks1_Y_case2_half1 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    (hno_neg : ¬ ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 Y c s) (hs_lt : s < mY - (mX - d₂.toNat))
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hks_ge : mX - d₁.toNat ≤ k + s)
    (hks_lt : k + s < mY)
    (hkw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, hks_lt⟩ = .col c) ∨
           (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, hks_lt⟩ = .star)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  have hd2_lt : d₂.toNat < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
  have hrem2 := r3_rem_ge_two_dstar hinv.hmin (by omega) hd2star
  have hfmY_exists : ∃ p : Nat, mY - (mX - d₂.toNat) ≤ p ∧ FullMatch1 Y p ∧ p ≤ k + s := by
    rcases hkw with ⟨hk_st, hks_col⟩ | ⟨hk_col, hks_st⟩
    · have hk_xst : X ⟨d₂.toNat + k, by omega⟩ = .star := by
        rw [hd2star.1.2 (d₂.toNat + k) (by omega) k (by omega) (by omega)]
        exact hk_st
      have hk_d2 := hinv.hmin.2 (.inl ⟨d₂.toNat + k, by omega⟩) hk_xst
      dsimp [vslotDist2, slotDist] at hk_d2
      have hks_bnd : k + s < mY - 1 - dstar := by omega
      rcases r3_half1_Y_ge_mY_sub_rem hinv hmYX hd1_M hd12 hd1star hd2star hno_mid hno_lt hpY_bnd hno_neg hc
          hks_ge hks_lt (Or.inr hks_col) with hsh | hfm
      · exfalso; omega
      · exact hfm
    · exact r3_half1_Y_ge_mY_sub_rem_star hinv hmYX hd1_M hd12 hd1star hd2star hno_mid hno_lt hpY_bnd hno_neg
        hks_ge hks_lt hks_st
  rcases hfmY_exists with ⟨p, hp_ge, hfmY, hp_le⟩
  exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmY hmYX hd1_M hd12 hd1star.1 hd2star.1
    hb hs_lt hp_ge hfmY hk_rem hks_lt hp_le hkw⟩)
private theorem r3_blocks1_Y_case2_fmc_fmX_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s ys : Nat} (hb : Blocks1 Y c s)
    (hs_bnd : s < mY - (mX - d₂.toNat))
    (hys_bnd : ys < mY - (mX - d₂.toNat))
    (hmatch : ∀ j : Nat, j < mX - d₂.toNat →
      ∀ (hj1 : j + ys < mY) (hj2 : j + s < mY),
        Y ⟨j + ys, hj1⟩ = Y ⟨j + s, hj2⟩)
    {kdp p : Nat} (hkdp_lt : kdp < ys)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int)))
    (hp_gt : d₂.toNat < p) (hfmX : FullMatch1 X p)
    {k : Nat} (hk_rem : k < mX - d₂.toNat)
    (hk_sum : k + ys - kdp + p < mX)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      ((p : Int) + (ys : Int) - (kdp : Int) - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : 0 ≤ d₁ := by omega
  have hys_Δ : ∀ (j : Nat) (hjrem : j < rem) (hj : j + ys < mY),
      Y ⟨j + ys, hj⟩ = Y ⟨j + s, by dsimp [rem, d2N] at hjrem; omega⟩ :=
    fun j hjrem hj => hmatch j hjrem hj (by dsimp [rem, d2N] at hjrem; omega)
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_q0_lt : x' + q0 < mX := by dsimp [d1N, d2N, q0] at hx' ⊢; omega
    have hx_q0_ge : d2N ≤ x' + q0 := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hx_q0_ge hx_q0_lt
    have hidxX : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have heqX : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hx_q0_lt⟩ := by
      rw [← hidxX]; exact hsf.2
    have hsub_lt : y' + ys - kdp < mX := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hp_eq : y' + ys - kdp + p = x' + q0 := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hfmX_eq : X ⟨y' + ys - kdp, hsub_lt⟩ = X ⟨x' + q0, hx_q0_lt⟩ := by
      have hidx : (⟨y' + ys - kdp + p, by omega⟩ : Fin mX) = ⟨x' + q0, hx_q0_lt⟩ :=
        Fin.ext hp_eq
      rw [← hidx]
      exact hfmX (y' + ys - kdp) (by omega)
    have hysΔ_lt : y' + ys < mY := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hfc_eq : X ⟨y' + ys - kdp, hsub_lt⟩ = Y ⟨y' + ys, hysΔ_lt⟩ :=
      hfc_neg.2 (y' + ys - kdp) hsub_lt (y' + ys) hysΔ_lt (by omega)
    have hper_eq := hys_Δ y' hy_rem hysΔ_lt
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := y') hy_rem
    have hidxY : (⟨y', hpf.1⟩ : Fin (mY - q0)) = ⟨y', hy'⟩ := rfl
    have heqY : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y', by omega⟩ := by
      rw [← hidxY]; exact hpf.2
    have hpair := hb.2.2.1 y' (by omega)
    rw [heqX, ← hfmX_eq, hfc_eq, hper_eq, heqY]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := k) hk_rem
    have hx_wit_lt : k + ys - kdp + p - q0 < mX - q0 := by
      dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_q0_lt : (k + ys - kdp + p - q0) + q0 < mX := by
      dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_q0_ge : d2N ≤ (k + ys - kdp + p - q0) + q0 := by
      dsimp [rem, d1N, d2N, q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hx_q0_ge hx_q0_lt
    have hidxX : (⟨(k + ys - kdp + p - q0) + q0 - q0, hsf.1⟩ : Fin (mX - q0)) =
        ⟨k + ys - kdp + p - q0, hx_wit_lt⟩ := Fin.ext (by dsimp [q0]; omega)
    have heqX : r3X' q0 X ⟨k + ys - kdp + p - q0, hx_wit_lt⟩ =
        X ⟨k + ys - kdp + p, by omega⟩ := by
      have heq := hsf.2
      rw [hidxX] at heq
      have hidx2 : (⟨(k + ys - kdp + p - q0) + q0, hx_q0_lt⟩ : Fin mX) =
          ⟨k + ys - kdp + p, by omega⟩ := Fin.ext (by dsimp [q0]; omega)
      rw [hidx2] at heq; exact heq
    have hfmX_eq : X ⟨k + ys - kdp, by omega⟩ = X ⟨k + ys - kdp + p, by omega⟩ :=
      hfmX (k + ys - kdp) (by omega)
    have hksΔ_lt : k + ys < mY := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hfc_eq : X ⟨k + ys - kdp, by omega⟩ = Y ⟨k + ys, hksΔ_lt⟩ :=
      hfc_neg.2 (k + ys - kdp) (by omega) (k + ys) hksΔ_lt (by omega)
    have hper_eq := hys_Δ k hk_rem hksΔ_lt
    refine ⟨k + ys - kdp + p - q0, hx_wit_lt, k, hpf.1,
      by dsimp [rem, d1N, d2N, q0] at *; omega, ?_⟩
    rw [heqX, ← hfmX_eq, hfc_eq, hper_eq, hpf.2]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_Y_case2_shift_rem {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s Δ : Nat} (hb : Blocks1 Y c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hΔ_pos : 0 < Δ)
    (hrem_bnd : mY - s - Δ ≤ mX - d₂.toNat)
    (hper : ∀ j : Nat, s ≤ j → ∀ hj : j + Δ < mY,
      Y ⟨j, by omega⟩ = Y ⟨j + Δ, hj⟩)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hks_Δ : k + s + Δ < mY)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    Blocks1 (r3Y' (d₂.toNat - d₁.toNat) Y) c (s - (d₂.toNat - d₁.toNat) + Δ) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : 0 ≤ d₁ := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j hj
    have hj_rem : j < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hj_rem
    have hidxL : (⟨j, hpf.1⟩ : Fin (mY - q0)) = ⟨j, by omega⟩ := rfl
    have heqL : r3Y' q0 Y ⟨j, by omega⟩ = Y ⟨j, by omega⟩ := by
      rw [← hidxL]; exact hpf.2
    have hjsΔ_lt : j + s + Δ < mY := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hidxR : (⟨j + (s - q0 + Δ) + q0, by dsimp [q0]; omega⟩ : Fin mY) =
        ⟨j + s + Δ, hjsΔ_lt⟩ := Fin.ext (by dsimp [q0]; omega)
    have heqR : r3Y' q0 Y ⟨j + (s - q0 + Δ), hj⟩ = Y ⟨j + s, by omega⟩ := by
      dsimp [r3Y']
      rw [hidxR, ← hper (j + s) (by omega) hjsΔ_lt]
    rw [heqL, heqR]
    exact hb.2.2.1 j (by omega)
  · have hkw_lt : k + (s - q0 + Δ) < mY - q0 := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hk_rem
    have hidxL : (⟨k, hpf.1⟩ : Fin (mY - q0)) = ⟨k, by omega⟩ := rfl
    have heqL : r3Y' q0 Y ⟨k, by omega⟩ = Y ⟨k, by omega⟩ := by
      rw [← hidxL]; exact hpf.2
    have hidxR : (⟨k + (s - q0 + Δ) + q0, by dsimp [q0]; omega⟩ : Fin mY) =
        ⟨k + s + Δ, hks_Δ⟩ := Fin.ext (by dsimp [q0]; omega)
    have heqR : r3Y' q0 Y ⟨k + (s - q0 + Δ), hkw_lt⟩ = Y ⟨k + s, by omega⟩ := by
      dsimp [r3Y']
      rw [hidxR, ← hper (k + s) (by omega) hks_Δ]
    refine ⟨k, hkw_lt, ?_⟩
    rw [heqL, heqR]
    exact hw

private theorem r3_blocks1_Y_case2_fmY_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s Δ : Nat} (hb : Blocks1 Y c s)
    (hsΔ_bnd : s + Δ < mY - (mX - d₂.toNat))
    (hper : Δ = 0 ∨ ∀ j : Nat, s ≤ j → ∀ hj : j + Δ < mY,
      Y ⟨j, by omega⟩ = Y ⟨j + Δ, hj⟩)
    {p : Nat} (_hp_bnd : mY - (mX - d₂.toNat) ≤ p) (hfmY : FullMatch1 Y p)
    (hp_gt : s + Δ < p)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hksΔ : k + s + Δ < mY) (hp_le : p ≤ k + s + Δ)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (p : Int) - (s : Int) - (Δ : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : 0 ≤ d₁ := by omega
  have hys_Δ : ∀ (j : Nat) (hj : j + s + Δ < mY),
      Y ⟨j + s + Δ, hj⟩ = Y ⟨j + s, by omega⟩ := by
    intro j hj
    rcases hper with rfl | hper'
    · rfl
    · exact (hper' (j + s) (by omega) hj).symm
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_ge1 : d1N ≤ x' := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hyp_lt : y' + p < mY := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hidxX : x' - d1N = y' + p - s - Δ := by dsimp [rem, d1N, d2N, q0] at *; omega
    have heqX : r3X' q0 X ⟨x', hx'⟩ = Y ⟨y' + p - s - Δ, by omega⟩ := by
      rw [r3_X'_eq_left hx']
      exact hfc1.2 x' (by omega) (y' + p - s - Δ) (by omega) (by omega)
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := y') hy_rem
    have hidxY : (⟨y', hpf.1⟩ : Fin (mY - q0)) = ⟨y', hy'⟩ := rfl
    have heqY : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y' + p, hyp_lt⟩ := by
      rw [← hidxY, hpf.2]
      exact hfmY y' hyp_lt
    have heqY2 : Y ⟨y' + p, hyp_lt⟩ = Y ⟨y' + p - s - Δ + s, by omega⟩ := by
      have hsub := hys_Δ (y' + p - s - Δ) (by omega)
      have hidxA : (⟨y' + p - s - Δ + s + Δ, by omega⟩ : Fin mY) = ⟨y' + p, hyp_lt⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidxA] at hsub
      exact hsub
    have hpair := hb.2.2.1 (y' + p - s - Δ) (by omega)
    rw [heqX, heqY, heqY2]
    exact hpair
  · have hy_wit_rem : k + s + Δ - p < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hx_wit_lt : d1N + k < mX - q0 := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2
      (i := d2N + k) (by dsimp [d2N]; omega) (by dsimp [rem, d2N] at *; omega)
    have hidxX : (⟨d2N + k - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨d1N + k, hx_wit_lt⟩ :=
      Fin.ext (by dsimp [d1N, d2N, q0]; omega)
    have heqX : r3X' q0 X ⟨d1N + k, hx_wit_lt⟩ = Y ⟨k, by omega⟩ := by
      rw [← hidxX, hsf.2]
      exact hfc2.2 (d2N + k) (by dsimp [rem, d2N] at *; omega) k (by omega) (by dsimp [d2N]; omega)
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := k + s + Δ - p) hy_wit_rem
    have heqY : r3Y' q0 Y ⟨k + s + Δ - p, hpf.1⟩ = Y ⟨k + s, by omega⟩ := by
      rw [hpf.2]
      have h1 := hfmY (k + s + Δ - p) (by omega)
      have hidxA : (⟨k + s + Δ - p + p, by omega⟩ : Fin mY) = ⟨k + s + Δ, hksΔ⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidxA] at h1
      rw [h1]
      exact hys_Δ k hksΔ
    refine ⟨d1N + k, hx_wit_lt, k + s + Δ - p, hpf.1,
      by dsimp [d1N, d2N, q0]; omega, ?_⟩
    rw [heqX, heqY]
    exact hw

private theorem r3_blocks1_Y_case2_fmc_ge_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s ys : Nat} (hb : Blocks1 Y c s)
    (hs_bnd : s < mY - (mX - d₂.toNat))
    (hys_bnd : ys < mY - (mX - d₂.toNat))
    (hmatch : ∀ j : Nat, j < mX - d₂.toNat →
      ∀ (hj1 : j + ys < mY) (hj2 : j + s < mY),
        Y ⟨j + ys, hj1⟩ = Y ⟨j + s, hj2⟩)
    {kdp : Nat} (hkdp_gt : d₂.toNat - d₁.toNat < kdp)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int))) (hys_lt : ys < kdp)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hkys : k + ys < mY) (hkdp_le : kdp ≤ k + ys)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    Blocks1 (r3X' (d₂.toNat - d₁.toNat) X) c (d₁.toNat + kdp - ys) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  let p' := d1N + kdp - ys
  have hd1_pos : 0 ≤ d₁ := by omega
  have hp'_pos : 0 < p' := by omega
  have hp'_lt : p' < mX - q0 := by omega
  refine ⟨hp'_pos, hp'_lt, ?_, ?_⟩
  · intro j hj
    have hj_rem : j < rem := by dsimp [p', rem, d1N, d2N, q0] at hj ⊢; omega
    have hj_lt : j < mX - q0 := by omega
    have hjkdp_lt : j + kdp < mY := by
      have h1 : j + (d₁.toNat + kdp - ys) < mX - (d₂.toNat - d₁.toNat) := hj
      omega
    have heqL : r3X' q0 X ⟨j, hj_lt⟩ = Y ⟨j + kdp, hjkdp_lt⟩ := by
      rw [r3_X'_eq_left hj_lt]
      exact hfc_neg.2 j (by omega) (j + kdp) hjkdp_lt (by omega)
    have hjpq0_ge : d2N ≤ j + p' + q0 := by dsimp [p', d1N, d2N, q0] at *; omega
    have hjpq0_lt : j + p' + q0 < mX := by dsimp [p', rem, d1N, d2N, q0] at hj ⊢; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hjpq0_ge hjpq0_lt
    have hidxR : (⟨j + p' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨j + p', hj⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have hsub_lt : j + kdp - ys < mY := by dsimp [p', rem, d1N, d2N, q0] at *; omega
    have heqR : r3X' q0 X ⟨j + p', hj⟩ = Y ⟨j + kdp - ys, hsub_lt⟩ := by
      rw [← hidxR, hsf.2]
      exact hfc2.2 (j + p' + q0) hjpq0_lt (j + kdp - ys) hsub_lt
        (by dsimp [p', d1N, d2N, q0]; omega)
    have heqL2 : Y ⟨j + kdp, hjkdp_lt⟩ = Y ⟨j + kdp - ys + s, by omega⟩ := by
      have hu_rem : j + kdp - ys < rem := by dsimp [p', rem, d1N, d2N, q0] at *; omega
      have h1 := hmatch (j + kdp - ys) hu_rem (by
        have : j + kdp - ys + ys = j + kdp := by omega
        omega) (by omega)
      have hidxA : (⟨j + kdp - ys + ys, by omega⟩ : Fin mY) = ⟨j + kdp, hjkdp_lt⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidxA] at h1
      exact h1
    have hpair := hb.2.2.1 (j + kdp - ys) (by omega)
    rw [heqL, heqL2, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hjw_bnd : (k + ys - kdp) + p' < mX - q0 := by
      dsimp [p', rem, d1N, d2N, q0] at *; omega
    have heqL : r3X' q0 X ⟨k + ys - kdp, by omega⟩ = Y ⟨k + s, by omega⟩ := by
      rw [r3_X'_eq_left (by omega)]
      have h1 := hfc_neg.2 (k + ys - kdp) (by omega) (k + ys) hkys (by omega)
      rw [h1]
      exact hmatch k hk_rem hkys (by omega)
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2
      (i := d2N + k) (by dsimp [d2N]; omega) (by dsimp [rem, d2N] at hk_rem ⊢; omega)
    have hidxR : (⟨d2N + k - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨(k + ys - kdp) + p', hjw_bnd⟩ :=
      Fin.ext (by dsimp [p', d1N, d2N, q0]; omega)
    have heqR : r3X' q0 X ⟨(k + ys - kdp) + p', hjw_bnd⟩ = Y ⟨k, by omega⟩ := by
      rw [← hidxR, hsf.2]
      exact hfc2.2 (d2N + k) (by dsimp [rem, d2N] at *; omega) k (by omega) (by dsimp [d2N]; omega)
    refine ⟨k + ys - kdp, hjw_bnd, ?_⟩
    rw [heqL, heqR]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_Y_case2_fmc_dp2_pos_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s Δ : Nat} (hb : Blocks1 Y c s)
    (hsΔ_bnd : s + Δ < mY - (mX - d₂.toNat))
    (hper : Δ = 0 ∨ ∀ j : Nat, s ≤ j → ∀ hj : j + Δ < mY,
      Y ⟨j, by omega⟩ = Y ⟨j + Δ, hj⟩)
    {kdp : Nat} (hkdp_gt : d₂.toNat - d₁.toNat < kdp)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int)))
    {dp2 : Int} (hdp2_ge : d₁ ≤ dp2) (hfc_pos : FullMatchCross X Y dp2)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hksΔ : k + s + Δ < mY)
    (hle : (kdp : Int) + dp2 ≤ ((k + s + Δ : Nat) : Int))
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (kdp : Int) + dp2 - (s : Int) - (Δ : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : 0 ≤ d₁ := by omega
  have hdp2_pos : 0 < dp2 := by omega
  have hdp2N : (dp2.toNat : Int) = dp2 := Int.toNat_of_nonneg (by omega)
  let dp2N := dp2.toNat
  have hy_Δ : ∀ (j : Nat) (hj : j + Δ < mY) (_hj_ge : s ≤ j),
      Y ⟨j + Δ, hj⟩ = Y ⟨j, by omega⟩ := by
    intro j hj hj_ge
    rcases hper with rfl | hper'
    · rfl
    · exact (hper' j hj_ge hj).symm
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0, dp2N] at *; omega
    have hx_ge1 : d1N ≤ x' := by dsimp [rem, d1N, d2N, q0, dp2N] at *; omega
    have hykdp_lt : y' + kdp + dp2N < mY := by dsimp [rem, d1N, d2N, q0, dp2N] at *; omega
    have hykdp_Δ_ge : s + Δ ≤ y' + kdp + dp2N := by dsimp [rem, d1N, d2N, q0, dp2N] at *; omega
    have hsub_ge : 0 ≤ (y' : Int) + (kdp : Int) + dp2 - (s : Int) - (Δ : Int) := by
      dsimp [rem, d1N, d2N, q0] at *; omega
    let ym := y' + kdp + dp2N - s - Δ
    have heqX : r3X' q0 X ⟨x', hx'⟩ = Y ⟨ym, by omega⟩ := by
      rw [r3_X'_eq_left hx']
      exact hfc1.2 x' (by omega) ym (by omega) (by dsimp [ym, d1N, dp2N]; omega)
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := y') hy_rem
    have hidxY : (⟨y', hpf.1⟩ : Fin (mY - q0)) = ⟨y', hy'⟩ := rfl
    have heqY : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨ym + s, by omega⟩ := by
      rw [← hidxY, hpf.2]
      have h1 := hfc_pos.2 (y' + dp2N) (by dsimp [rem, d1N, d2N, q0, dp2N] at *; omega) y'
        (by omega) (by dsimp [dp2N]; omega)
      have h2 := hfc_neg.2 (y' + dp2N) (by dsimp [rem, d1N, d2N, q0, dp2N] at *; omega)
        (y' + kdp + dp2N) hykdp_lt (by omega)
      rw [← h1, h2]
      have h3 := hy_Δ (ym + s) (by
        have : ym + s + Δ = y' + kdp + dp2N := by dsimp [ym]; omega
        rw [this]; exact hykdp_lt) (by omega)
      have hidxA : (⟨ym + s + Δ, by dsimp [ym]; omega⟩ : Fin mY) = ⟨y' + kdp + dp2N, hykdp_lt⟩ :=
        Fin.ext (by dsimp [ym]; omega)
      rw [hidxA] at h3
      exact h3
    have hpair := hb.2.2.1 ym (by omega)
    rw [heqX, heqY]
    exact hpair
  · have hy_wit_rem : k + s + Δ - kdp - dp2N < rem := by
      dsimp [rem, d1N, d2N, q0, dp2N] at *; omega
    have hx_wit_lt : d1N + k < mX - q0 := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2
      (i := d2N + k) (by dsimp [d2N]; omega) (by dsimp [rem, d2N] at *; omega)
    have hidxX : (⟨d2N + k - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨d1N + k, hx_wit_lt⟩ :=
      Fin.ext (by dsimp [d1N, d2N, q0]; omega)
    have heqX : r3X' q0 X ⟨d1N + k, hx_wit_lt⟩ = Y ⟨k, by omega⟩ := by
      rw [← hidxX, hsf.2]
      exact hfc2.2 (d2N + k) (by dsimp [rem, d2N] at *; omega) k (by omega) (by dsimp [d2N]; omega)
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 (j := k + s + Δ - kdp - dp2N) hy_wit_rem
    have heqY : r3Y' q0 Y ⟨k + s + Δ - kdp - dp2N, hpf.1⟩ = Y ⟨k + s, by omega⟩ := by
      rw [hpf.2]
      have h1 := hfc_pos.2 (k + s + Δ - kdp) (by dsimp [dp2N] at *; omega)
        (k + s + Δ - kdp - dp2N) (by omega) (by dsimp [dp2N] at *; omega)
      have h2 := hfc_neg.2 (k + s + Δ - kdp) (by omega) (k + s + Δ) hksΔ (by omega)
      rw [← h1, h2]
      exact hy_Δ (k + s) hksΔ (by omega)
    refine ⟨d1N + k, hx_wit_lt, k + s + Δ - kdp - dp2N, hpf.1,
      by dsimp [rem, d1N, d2N, q0, dp2N] at *; omega, ?_⟩
    rw [heqX, heqY]
    exact hw

private theorem r3_blocks1_Y_case2_fmc_eq_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s ys : Nat} (hb : Blocks1 Y c s)
    (hs_bnd : s < mY - (mX - d₂.toNat))
    (hys_bnd : ys < mY - (mX - d₂.toNat))
    (hmatch : ∀ j : Nat, j < mX - d₂.toNat →
      ∀ (hj1 : j + ys < mY) (hj2 : j + s < mY),
        Y ⟨j + ys, hj1⟩ = Y ⟨j + s, hj2⟩)
    (hfc_neg : FullMatchCross X Y (-(ys : Int)))
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hkys : k + ys < mY)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    Blocks1 (r3X' (d₂.toNat - d₁.toNat) X) c d₁.toNat := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : 0 < d₁ := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j hj
    have hj_rem : j < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hj_lt : j < mX - q0 := by omega
    have hjys_lt : j + ys < mY := by dsimp [rem, d1N, d2N, q0] at *; omega
    have heqL : r3X' q0 X ⟨j, hj_lt⟩ = Y ⟨j + s, by omega⟩ := by
      rw [r3_X'_eq_left hj_lt]
      have h1 := hfc_neg.2 j (by omega) (j + ys) hjys_lt (by omega)
      rw [h1]
      exact hmatch j hj_rem hjys_lt (by omega)
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2
      (i := j + d1N + q0) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [rem, d1N, d2N, q0] at *; omega)
    have hidxR : (⟨j + d1N + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨j + d1N, hj⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have heqR : r3X' q0 X ⟨j + d1N, hj⟩ = Y ⟨j, by omega⟩ := by
      rw [← hidxR, hsf.2]
      exact hfc2.2 (j + d1N + q0) (by dsimp [rem, d1N, d2N, q0] at *; omega) j (by omega)
        (by dsimp [d1N, d2N, q0]; omega)
    have hpair := hb.2.2.1 j (by omega)
    rw [heqL, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hkw_lt : k + d1N < mX - q0 := by dsimp [rem, d1N, d2N, q0] at *; omega
    have heqL : r3X' q0 X ⟨k, by omega⟩ = Y ⟨k + s, by omega⟩ := by
      rw [r3_X'_eq_left (by omega)]
      have h1 := hfc_neg.2 k (by omega) (k + ys) hkys (by omega)
      rw [h1]
      exact hmatch k hk_rem hkys (by omega)
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2
      (i := d2N + k) (by dsimp [d2N]; omega) (by dsimp [rem, d2N] at *; omega)
    have hidxR : (⟨d2N + k - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨k + d1N, hkw_lt⟩ :=
      Fin.ext (by dsimp [d1N, d2N, q0]; omega)
    have heqR : r3X' q0 X ⟨k + d1N, hkw_lt⟩ = Y ⟨k, by omega⟩ := by
      rw [← hidxR, hsf.2]
      exact hfc2.2 (d2N + k) (by dsimp [rem, d2N] at *; omega) k (by omega) (by dsimp [d2N]; omega)
    refine ⟨k, hkw_lt, ?_⟩
    rw [heqL, heqR]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_Y_case2_fmc_period_left {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s)
    (hs_lt : s < mY - (mX - d₂.toNat))
    {kdp k x : Nat} (hk_rem : k < mX - d₂.toNat) (hx_le : x ≤ k)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int)))
    (hmatch : ∀ j : Nat, j < (mX - d₂.toNat) - k + x →
      ∃ (hjk : j + kdp < mY) (hjs : j + k - x + s < mY),
        Y ⟨j + kdp, hjk⟩ = Y ⟨j + k - x + s, hjs⟩)
    (hw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, by omega⟩ = .col c) ∨
      (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, by omega⟩ = .star)) :
    Blocks1 (r3X' (d₂.toNat - d₁.toNat) X) c (d₁.toNat + k - x) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  let p' := d1N + k - x
  have hd1_pos : 0 < d₁ := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j hj
    have hj_bnd : j < rem - k + x := by dsimp [p', rem, d1N, d2N, q0] at hj ⊢; omega
    rcases hmatch j hj_bnd with ⟨hjk, hjs, heqM⟩
    have hj_lt : j < mX - q0 := by dsimp [rem, d1N, d2N, q0] at *; omega
    have heqL : r3X' q0 X ⟨j, hj_lt⟩ = Y ⟨j + k - x + s, hjs⟩ := by
      rw [r3_X'_eq_left hj_lt]
      have h1 := hfc_neg.2 j (by dsimp [rem, d1N, d2N, q0] at *; omega) (j + kdp) hjk (by omega)
      rw [h1, heqM]
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2
      (i := j + p' + q0) (by dsimp [p', d1N, d2N, q0] at *; omega)
      (by dsimp [p', rem, d1N, d2N, q0] at hj ⊢; omega)
    have hidxR : (⟨j + p' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨j + p', hj⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have heqR : r3X' q0 X ⟨j + p', hj⟩ = Y ⟨j + k - x, by omega⟩ := by
      rw [← hidxR, hsf.2]
      exact hfc2.2 (j + p' + q0) (by dsimp [p', rem, d1N, d2N, q0] at hj ⊢; omega)
        (j + k - x) (by omega) (by dsimp [p', d1N, d2N, q0]; omega)
    have hpair := hb.2.2.1 (j + k - x) (by omega)
    rw [heqL, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hxw_bnd : x + p' < mX - q0 := by dsimp [p', rem, d1N, d2N, q0] at *; omega
    have hxw_rem : x < rem - k + x := by omega
    rcases hmatch x hxw_rem with ⟨hxk, hxs, heqM⟩
    have heqL : r3X' q0 X ⟨x, by omega⟩ = Y ⟨k + s, by omega⟩ := by
      rw [r3_X'_eq_left (by omega)]
      have h1 := hfc_neg.2 x (by dsimp [rem, d1N, d2N, q0] at *; omega) (x + kdp) hxk (by omega)
      rw [h1, heqM]
      exact congrArg Y (Fin.ext (by dsimp; omega))
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2
      (i := d2N + k) (by dsimp [d2N]; omega) (by dsimp [rem, d2N] at *; omega)
    have hidxR : (⟨d2N + k - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x + p', hxw_bnd⟩ :=
      Fin.ext (by dsimp [p', d1N, d2N, q0]; omega)
    have heqR : r3X' q0 X ⟨x + p', hxw_bnd⟩ = Y ⟨k, by omega⟩ := by
      rw [← hidxR, hsf.2]
      exact hfc2.2 (d2N + k) (by dsimp [rem, d2N] at *; omega) k (by omega) (by dsimp [d2N]; omega)
    refine ⟨x, hxw_bnd, ?_⟩
    rw [heqL, heqR]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_half2_dp2_ge_d1_or_absurd {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hstarY : ∃ j, Y j = .star)
    {k : Nat} (hk_rem : k < mX - d₂.toNat) (hk_q0 : k < d₂.toNat - d₁.toNat)
    {x y dp2 : Nat} (hx_lt : x < mX) (hy_lt : y < mY)
    (hx_ub : x < k + d₁.toNat)
    (hfc_dp2 : FullMatchCross X Y (dp2 : Int)) (hrel : x = dp2 + y)
    (hstar_wit : Y ⟨k, by omega⟩ = .star ∨ X ⟨x, hx_lt⟩ = .star) :
    dp2 = d₁.toNat := by
  by_cases hdp_mid : (dp2 : Int) ≤ (mX : Int) - mY
  · exact absurd hfc_dp2 (r3_no_cross_mid hstarY hno_mid (by omega) hdp_mid)
  · by_cases hdp_lt1 : (dp2 : Int) < d₁
    · exact absurd hfc_dp2 (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
    · by_cases hdp_eq1 : (dp2 : Int) = d₁
      · omega
      · by_cases hdp_bet : (dp2 : Int) < d₂
        · exfalso
          rcases hstar_wit with hk_st | hx_st
          · have hkdp_lt : k + dp2 < mX := by omega
            have hst_x : X ⟨k + dp2, hkdp_lt⟩ = .star := by
              rw [hfc_dp2.2 (k + dp2) hkdp_lt k (by omega) (by omega)]; exact hk_st
            exact hno_bet dp2 (by omega) hdp_bet
              ⟨hfc_dp2, ⟨k + dp2, hkdp_lt⟩, ⟨k, by omega⟩, by dsimp; try omega, hst_x, hk_st⟩
          · have hy_st : Y ⟨y, hy_lt⟩ = .star := by
              rw [← hfc_dp2.2 x hx_lt y hy_lt (by omega)]; exact hx_st
            exact hno_bet dp2 (by omega) hdp_bet
              ⟨hfc_dp2, ⟨x, hx_lt⟩, ⟨y, hy_lt⟩, by dsimp; try omega, hx_st, hy_st⟩
        · exfalso; omega

private theorem r3_half2_match_rem_of {mX mY q : Nat} {Y : PWord mY q}
    {d₁ d₂ : Int} {s Δ₀ y_prev : Nat}
    (hsΔ : s + Δ₀ < mY - (mX - d₂.toNat))
    (hper : Δ₀ = 0 ∨ ∀ j : Nat, s ≤ j → ∀ hj : j + Δ₀ < mY,
      Y ⟨j, by omega⟩ = Y ⟨j + Δ₀, hj⟩)
    {k : Nat} (hk_q0 : k < d₂.toNat - d₁.toNat) (hk_rem : k < mX - d₂.toNat)
    (hy_gt : k < y_prev) (hy_le : y_prev ≤ k + s + Δ₀)
    (hy_match : ∀ u : Nat, k + s + Δ₀ - k ≤ u → ∀ hu : u < mY,
      ∃ hu' : u - (k + s + Δ₀ - y_prev) < mY,
        Y ⟨u, hu⟩ = Y ⟨u - (k + s + Δ₀ - y_prev), hu'⟩) :
    ∀ j : Nat, j < mX - d₂.toNat →
      ∀ (hj1 : j + (y_prev - k) < mY) (hj2 : j + s < mY),
        Y ⟨j + (y_prev - k), hj1⟩ = Y ⟨j + s, hj2⟩ := by
  intro j hj_rem hj1 hj2
  have hu_lt : j + s + Δ₀ < mY := by omega
  have hu_ge : k + s + Δ₀ - k ≤ j + s + Δ₀ := by omega
  rcases hy_match (j + s + Δ₀) hu_ge hu_lt with ⟨hu', hmatch_u⟩
  have heq_per : Y ⟨j + s, hj2⟩ = Y ⟨j + s + Δ₀, hu_lt⟩ := by
    rcases hper with rfl | hper'
    · rfl
    · exact hper' (j + s) (by omega) hu_lt
  have hidx : (⟨j + s + Δ₀ - (k + s + Δ₀ - y_prev), hu'⟩ : Fin mY) =
      ⟨j + (y_prev - k), hj1⟩ := by
    refine Fin.ext (by dsimp; omega)
  exact (heq_per.trans (hmatch_u.trans (congrArg Y hidx))).symm

private theorem r3_blocks1_Y_case2_half2_reach {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 Y c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hs_lt : s < mY - (mX - d₂.toNat))
    {k : Nat} (hk_q0 : k < d₂.toNat - d₁.toNat) (hk_rem : k < mX - d₂.toNat)
    (hks_ge : mX - d₁.toNat ≤ k + s) (hks_lt : k + s < mY)
    (hk_st : Y ⟨k, by omega⟩ = .star) (hks_col : Y ⟨k + s, hks_lt⟩ = .col c) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd2_lt : d2N < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; dsimp [d2N]; omega
  have hd1_pos : 0 < d₁ := by omega
  have hk_dstar : dstar ≤ k := by
    have hk_d := hinv.hmin.2 (.inr ⟨k, by omega⟩) hk_st
    dsimp [vslotDist2, slotDist] at hk_d; omega
  have hk_xst : X ⟨d2N + k, by dsimp [d2N, rem] at *; omega⟩ = .star := by
    rw [hd2star.1.2 (d2N + k) (by dsimp [d2N, rem] at *; omega) k (by omega) (by dsimp [d2N]; omega)]
    exact hk_st
  have hk_d2 : dstar + k ≤ rem - 1 := by
    have hk_d := hinv.hmin.2 (.inl ⟨d2N + k, by dsimp [d2N, rem] at *; omega⟩) hk_xst
    dsimp [vslotDist2, slotDist] at hk_d
    dsimp [rem, d2N] at *; omega
  have hcore : ∀ (M Δ₀ : Nat), M = mY - (k + s + Δ₀) →
      mX - d1N ≤ k + s + Δ₀ → k + s + Δ₀ < mY → s + Δ₀ < mY - rem →
      (Δ₀ = 0 ∨ ∀ j : Nat, s ≤ j → ∀ hj : j + Δ₀ < mY,
        Y ⟨j, by omega⟩ = Y ⟨j + Δ₀, hj⟩) →
      Blocks2 (r3X' q0 X) (r3Y' q0 Y) c := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih_M =>
      intro Δ₀ hM hge hlt hsΔ hper
      let y_base := k + s + Δ₀
      have hper' : Δ₀ = 0 ∨ ∀ j : Nat, s ≤ j → ∀ hj : j + Δ₀ < mY,
          Y ⟨j, by omega⟩ = Y ⟨j + Δ₀, hj⟩ := hper
      have hYb_col : Y ⟨y_base, hlt⟩ = .col c := by
        rcases hper with rfl | hp'
        · exact hks_col
        · rw [← hp' (k + s) (by omega) hlt]; exact hks_col
      have hreach := r3_reach2_of_star_or_col hinv hc (w := .inr ⟨y_base, hlt⟩) (Or.inr hYb_col)
      have hP : ∀ v : VSlot mX mY, Reach2 X Y dstar v →
          (∀ (y : Nat) (hy : y < mY), v = .inr ⟨y, hy⟩ →
            k < y → y ≤ y_base → mX - d1N ≤ y →
            (∀ u : Nat, y_base - k ≤ u → ∀ hu : u < mY,
              ∃ hu' : u - (y_base - y) < mY, Y ⟨u, hu⟩ = Y ⟨u - (y_base - y), hu'⟩) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) ∧
          (∀ (x : Nat) (hx : x < mX), v = .inl ⟨x, hx⟩ → k < x →
            ∀ (y_prev kdp : Nat), k < y_prev → y_prev ≤ y_base → mX - d1N ≤ y_prev →
            (∀ u : Nat, y_base - k ≤ u → ∀ hu : u < mY,
              ∃ hu' : u - (y_base - y_prev) < mY, Y ⟨u, hu⟩ = Y ⟨u - (y_base - y_prev), hu'⟩) →
            q0 < kdp → kdp < y_prev - k → x = y_prev - kdp →
            FullMatchCross X Y (-(kdp : Int)) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) := by
        intro v hr
        induction hr with
        | shell u _ hdist =>
          refine ⟨fun y hy hu hy_gt hy_le hy_ge _ => ?_, fun x hx hu hx_gt y_prev kdp _ hy_le _ _ hkdp_gt hkdp_lt hx_eq _ => ?_⟩
          · subst hu; dsimp [vslotDist2, slotDist] at hdist; exfalso; omega
          · subst hu; dsimp [vslotDist2, slotDist] at hdist; exfalso; omega
        | step u v _ hedge _ ih =>
          refine ⟨fun y hy hv hy_gt hy_le hy_ge hy_match => ?_,
                  fun x hx hv hx_gt y_prev kdp hy_gt hy_le hy_ge hy_match hkdp_gt hkdp_lt hx_eq hfc_neg => ?_⟩
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hY with ⟨j₁, j₂, p, hp0, hfm, hrel, hpair⟩
              have hpb := hpY_bnd p hp0 hfm
              have hj1_lt := j₁.isLt
              have hj2_lt := j₂.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
              · have hy2 : y = j₂.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hd2star.1
                  hb hsΔ hper hpb hfm (by dsimp [rem, d2N] at *; omega) hk_rem hlt (by dsimp [y_base] at hy_le; omega)
                  (Or.inl ⟨hk_st, hks_col⟩)⟩)
              · have hy1 : y = j₁.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                exfalso; dsimp [rem, d1N, d2N] at *; omega
            · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · have hy_eq_j' : y = j'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hi_lt := i'.isLt
                by_cases hdp_neg : dp < 0
                · have hkdp_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc
                  let kdp := (-dp).toNat
                  have hkdp_def : dp = -(kdp : Int) := by dsimp [kdp]; omega
                  rw [hkdp_def] at hfc
                  have hmatch_rem := r3_half2_match_rem_of hsΔ hper hk_q0 hk_rem hy_gt hy_le hy_match
                  by_cases hx_gt_k : k < i'.val
                  · exact ih.2 i'.val hi_lt hueq hx_gt_k y kdp hy_gt hy_le hy_ge hy_match
                      hkdp_gt (by dsimp [kdp] at *; omega) (by dsimp [kdp] at *; omega) hfc
                  · have hx_le_k : i'.val ≤ k := by omega
                    by_cases hxeq : i'.val = k
                    · have hfc' : FullMatchCross X Y (-((y - k : Nat) : Int)) := by
                        have : (y - k : Nat) = kdp := by dsimp [kdp] at *; omega
                        rwa [this]
                      exact Or.inl ⟨_, r3_blocks1_Y_case2_fmc_eq_shift hmYX hd1_M hd12 hd1star.1 hd2star.1
                        hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                        hmatch_rem hfc' hk_rem (by omega) (Or.inl ⟨hk_st, hks_col⟩)⟩
                    · exact Or.inl ⟨_, r3_blocks1_Y_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hd2star.1
                        hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                        hmatch_rem hkdp_gt hfc (by dsimp [kdp] at *; omega) hk_rem (by omega)
                        (by dsimp [kdp] at *; omega) (Or.inl ⟨hk_st, hks_col⟩)⟩
                · by_cases hdp_mid : dp ≤ (mX : Int) - mY
                  · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hdp_mid)
                  · by_cases hdp_lt1 : dp < d₁
                    · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
                    · exfalso; dsimp [d1N] at *; omega
              · exact absurd (hv.symm.trans hveq) (by simp)
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨x₁, x₂, p, hp0, hfm, hrel, hpair⟩
              have hpb := hp_bnd p hp0 hfm
              have hx1_lt := x₁.isLt
              have hx2_lt := x₂.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
              · have hx2 : x = x₂.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                exfalso; dsimp [rem, d1N, d2N, q0, y_base] at *; omega
              · have hx1 : x = x₁.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hmatch_rem := r3_half2_match_rem_of hsΔ hper hk_q0 hk_rem hy_gt hy_le hy_match
                exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmc_fmX_shift hmYX hd1_M hd12 hd1star.1 hd2star.1
                  hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                  hmatch_rem hkdp_lt hfc_neg (by dsimp [d2N] at *; omega) hfm hk_rem
                  (by omega) (Or.inl ⟨hk_st, hks_col⟩)⟩)
            · rcases hY with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hC with ⟨i', j', dp2, hfc2, hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · exact absurd (hv.symm.trans hveq) (by simp)
              · have hx_eq' : x = i'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hj_lt := j'.isLt
                by_cases hdp_neg : dp2 < 0
                · have hkdp2_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc2
                  let kdp2 := (-dp2).toNat
                  have hkdp2_def : dp2 = -(kdp2 : Int) := by dsimp [kdp2]; omega
                  rw [hkdp2_def] at hfc2
                  have hj_val : j'.val = y_prev - kdp + kdp2 := by dsimp [kdp2] at *; omega
                  by_cases hj_mX : j'.val < mX - d1N
                  · have hfmX2 := r3_fmX_of_neg_cross hmYX hd1_M hdp_neg hd1star.1 (by rw [hkdp2_def]; exact hfc2)
                    rw [hkdp2_def] at hfmX2
                    have hp2_eq : (d₁ - -↑kdp2).toNat = d1N + kdp2 := by dsimp [d1N]; omega
                    rw [hp2_eq] at hfmX2
                    have hmatch_rem := r3_half2_match_rem_of hsΔ hper hk_q0 hk_rem hy_gt hy_le hy_match
                    exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmc_fmX_shift hmYX hd1_M hd12 hd1star.1 hd2star.1
                      hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                      hmatch_rem hkdp_lt hfc_neg (by dsimp [d1N, d2N, q0] at *; omega) hfmX2 hk_rem
                      (by dsimp [d1N, d2N, q0] at *; omega) (Or.inl ⟨hk_st, hks_col⟩)⟩)
                  · by_cases hj_le : j'.val ≤ y_base
                    · refine ih.1 j'.val hj_lt hueq (by omega) hj_le (by omega) (fun u hu_ge hu_lt => ?_)
                      rcases hy_match u hu_ge hu_lt with ⟨hu', hmu⟩
                      have hu'_ge : y_prev - k ≤ u - (y_base - y_prev) := by omega
                      have hu'_sub : u - (y_base - y_prev) - kdp + kdp < mY := by omega
                      have hu'_x_lt : u - (y_base - y_prev) - kdp < mX := by omega
                      have hu''_lt : u - (y_base - j'.val) < mY := by omega
                      have heq1 := hfc_neg.2 (u - (y_base - y_prev) - kdp) hu'_x_lt
                        (u - (y_base - y_prev)) hu' (by omega)
                      have heq2 := hfc2.2 (u - (y_base - y_prev) - kdp) hu'_x_lt
                        (u - (y_base - j'.val)) hu''_lt (by omega)
                      exact ⟨hu''_lt, hmu.trans (heq1.symm.trans heq2)⟩
                    · have hy_gt_base : y_base < j'.val := by omega
                      let Δ' := j'.val - (k + s)
                      have hΔ'_gt : Δ₀ < Δ' := by dsimp [Δ', y_base] at *; omega
                      have hper_new : ∀ j : Nat, s ≤ j → ∀ hj : j + Δ' < mY,
                          Y ⟨j, by omega⟩ = Y ⟨j + Δ', hj⟩ := by
                        intro j hj_ge hj_lt'
                        have hu_lt : j + Δ₀ < mY := by omega
                        have hu_ge : y_base - k ≤ j + Δ₀ := by dsimp [y_base]; omega
                        have heq_base : Y ⟨j, by omega⟩ = Y ⟨j + Δ₀, hu_lt⟩ := by
                          rcases hper with rfl | hp'
                          · rfl
                          · exact hp' j hj_ge hu_lt
                        rcases hy_match (j + Δ₀) hu_ge hu_lt with ⟨hu', hmu⟩
                        have hx'_lt : (j + Δ₀) - (y_base - y_prev) - kdp < mX := by dsimp [y_base] at *; omega
                        have heq1 := hfc_neg.2 ((j + Δ₀) - (y_base - y_prev) - kdp) hx'_lt
                          ((j + Δ₀) - (y_base - y_prev)) hu' (by dsimp [y_base] at *; omega)
                        have heq2 := hfc2.2 ((j + Δ₀) - (y_base - y_prev) - kdp) hx'_lt
                          (j + Δ') hj_lt' (by dsimp [Δ', y_base] at *; omega)
                        exact heq_base.trans (hmu.trans (heq1.symm.trans heq2))
                      by_cases hsΔ'_rem : mY - rem ≤ s + Δ'
                      · exact Or.inr (Or.inl ⟨_, r3_blocks1_Y_case2_shift_rem hmYX hd1_M hd12 hd1star.1 hd2star.1
                          hb (by dsimp [d1N, d2N] at *; omega) (by omega)
                          (by dsimp [rem, d2N] at *; omega) hper_new hk_rem
                          (by dsimp [Δ'] at *; omega) (Or.inl ⟨hk_st, hks_col⟩)⟩)
                      · have hM' : mY - (k + s + Δ') < M := by dsimp [Δ', y_base] at *; omega
                        exact ih_M (mY - (k + s + Δ')) hM' Δ' rfl
                          (by dsimp [Δ', y_base, d1N] at *; omega)
                          (by dsimp [Δ'] at *; omega)
                          (by omega) (Or.inr hper_new)
                · have hdp_eq := r3_half2_dp2_ge_d1_or_absurd hmYX hd1_M hd12 hd1star
                    hno_mid hno_lt hno_bet hinv.hstarY hk_rem hk_q0 hx hj_lt
                    (dp2 := dp2.toNat) (by dsimp [d1N, rem, d2N, q0, y_base] at *; omega)
                    (by rw [Int.toNat_of_nonneg (by omega)]; exact hfc2)
                    (by omega) (Or.inl hk_st)
                  have hfmY := r3_fmY_of_neg_cross hmYX (by omega) hd1star.1 (kdp := kdp)
                    (by dsimp [q0] at *; omega) hfc_neg
                  have hpbY := hpY_bnd (d1N + kdp) (by dsimp [d1N] at *; omega) hfmY
                  exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hd2star.1
                    hb hsΔ hper hpbY hfmY (by dsimp [d1N, rem, d2N] at *; omega) hk_rem hlt
                    (by dsimp [d1N, y_base] at *; omega) (Or.inl ⟨hk_st, hks_col⟩)⟩)
      exact (hP (.inr ⟨y_base, hlt⟩) hreach).1 y_base hlt rfl (by dsimp [y_base]; omega)
        (Nat.le_refl y_base) hge (fun u _ hu => by rw [Nat.sub_self, Nat.sub_zero]; exact ⟨hu, rfl⟩)
  exact hcore (mY - (k + s)) 0 rfl hks_ge hks_lt (by omega) (Or.inl rfl)

private theorem r3_blocks1_Y_case2_half2_star {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} {s : Nat} (hb : Blocks1 Y c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hs_lt : s < mY - (mX - d₂.toNat))
    {k : Nat} (hk_q0 : k < d₂.toNat - d₁.toNat) (hk_rem : k < mX - d₂.toNat)
    (hks_ge : mX - d₁.toNat ≤ k + s) (hks_lt : k + s < mY)
    (hk_col : Y ⟨k, by omega⟩ = .col c) (hks_st : Y ⟨k + s, hks_lt⟩ = .star) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd2star' : StarCrossShift X Y d₂ := hd2star
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hj2_rem : j₂.val < rem := by dsimp [rem, d2N] at *; omega
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  have hd1_pos : 0 < d₁ := by omega
  have hcore : ∀ (M Δ₀ : Nat), M = mY - (k + s + Δ₀) →
      mX - d1N ≤ k + s + Δ₀ → k + s + Δ₀ < mY → s + Δ₀ < mY - rem →
      (Δ₀ = 0 ∨ ∀ j : Nat, s ≤ j → ∀ hj : j + Δ₀ < mY,
        Y ⟨j, by omega⟩ = Y ⟨j + Δ₀, hj⟩) →
      Blocks2 (r3X' q0 X) (r3Y' q0 Y) c := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih_M =>
      intro Δ₀ hM hge hlt hsΔ hper
      let y_base := k + s + Δ₀
      have hYb_st : Y ⟨y_base, hlt⟩ = .star := by
        rcases hper with rfl | hp'
        · exact hks_st
        · rw [← hp' (k + s) (by omega) hlt]; exact hks_st
      have hsc := hinv.hsconn (.inr j₂) (.inr ⟨y_base, hlt⟩) hj2st hYb_st
      have hP : ∀ v : VSlot mX mY, StarConn X Y (.inr j₂) v →
          (∀ (y : Nat) (hy : y < mY), v = .inr ⟨y, hy⟩ →
            k < y → y ≤ y_base → mX - d1N ≤ y →
            (∀ u : Nat, y_base - k ≤ u → ∀ hu : u < mY,
              ∃ hu' : u - (y_base - y) < mY, Y ⟨u, hu⟩ = Y ⟨u - (y_base - y), hu'⟩) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) ∧
          (∀ (x : Nat) (hx : x < mX), v = .inl ⟨x, hx⟩ → k < x →
            X ⟨x, hx⟩ = .star →
            ∀ (y_prev kdp : Nat), k < y_prev → y_prev ≤ y_base → mX - d1N ≤ y_prev →
            (∀ u : Nat, y_base - k ≤ u → ∀ hu : u < mY,
              ∃ hu' : u - (y_base - y_prev) < mY, Y ⟨u, hu⟩ = Y ⟨u - (y_base - y_prev), hu'⟩) →
            q0 < kdp → kdp < y_prev - k → x = y_prev - kdp →
            FullMatchCross X Y (-(kdp : Int)) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) := by
        intro v hst
        induction hst with
        | refl =>
          refine ⟨fun y hy hu _ _ hy_ge _ => ?_, fun _ _ hu _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
          · have hy_eq : y = j₂.val := congrArg Fin.val (Sum.inr.inj hu.symm)
            exfalso; dsimp [rem, d1N, d2N] at *; omega
          · exact absurd hu (by simp)
        | step _ hedge hst_w ih =>
          refine ⟨fun y hy hv hy_gt hy_le hy_ge hy_match => ?_,
                  fun x hx hv hx_gt hx_st y_prev kdp hy_gt hy_le hy_ge hy_match hkdp_gt hkdp_lt hx_eq hfc_neg => ?_⟩
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hY with ⟨j₁', j₂', p, hp0, hfm, hrel, hpair⟩
              have hpb := hpY_bnd p hp0 hfm
              have hj1_lt := j₁'.isLt
              have hj2'_lt := j₂'.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
              · have hy2 : y = j₂'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hd2star'.1
                  hb hsΔ hper hpb hfm (by dsimp [rem, d2N] at *; omega) hk_rem hlt (by dsimp [y_base] at hy_le; omega)
                  (Or.inr ⟨hk_col, hks_st⟩)⟩)
              · have hy1 : y = j₁'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                exfalso; dsimp [rem, d1N, d2N] at *; omega
            · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · have hy_eq_j' : y = j'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hi_lt := i'.isLt
                by_cases hdp_neg : dp < 0
                · have hkdp_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc
                  let kdp := (-dp).toNat
                  have hkdp_def : dp = -(kdp : Int) := by dsimp [kdp]; omega
                  rw [hkdp_def] at hfc
                  have hmatch_rem := r3_half2_match_rem_of hsΔ hper hk_q0 hk_rem hy_gt hy_le hy_match
                  by_cases hx_gt_k : k < i'.val
                  · have hi_st : X i' = .star := by
                      have hvy : pairAt X Y (.inr ⟨y, hy⟩) = .star := by rwa [← hv]
                      rw [hfc.2 i'.val hi_lt y hy (by dsimp [kdp] at *; omega)]; exact hvy
                    exact ih.2 i'.val hi_lt hueq hx_gt_k hi_st y kdp hy_gt hy_le hy_ge hy_match
                      hkdp_gt (by dsimp [kdp] at *; omega) (by dsimp [kdp] at *; omega) hfc
                  · have hx_le_k : i'.val ≤ k := by omega
                    by_cases hxeq : i'.val = k
                    · have hfc' : FullMatchCross X Y (-((y - k : Nat) : Int)) := by
                        have : (y - k : Nat) = kdp := by dsimp [kdp] at *; omega
                        rwa [this]
                      exact Or.inl ⟨_, r3_blocks1_Y_case2_fmc_eq_shift hmYX hd1_M hd12 hd1star.1 hd2star'.1
                        hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                        hmatch_rem hfc' hk_rem (by omega) (Or.inr ⟨hk_col, hks_st⟩)⟩
                    · exact Or.inl ⟨_, r3_blocks1_Y_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hd2star'.1
                        hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                        hmatch_rem hkdp_gt hfc (by dsimp [kdp] at *; omega) hk_rem (by omega)
                        (by dsimp [kdp] at *; omega) (Or.inr ⟨hk_col, hks_st⟩)⟩
                · by_cases hdp_mid : dp ≤ (mX : Int) - mY
                  · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hdp_mid)
                  · by_cases hdp_lt1 : dp < d₁
                    · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
                    · exfalso; dsimp [d1N] at *; omega
              · exact absurd (hv.symm.trans hveq) (by simp)
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨x₁, x₂, p, hp0, hfm, hrel, hpair⟩
              have hpb := hp_bnd p hp0 hfm
              have hx1_lt := x₁.isLt
              have hx2_lt := x₂.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
              · have hx2 : x = x₂.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                exfalso; dsimp [rem, d1N, d2N, q0, y_base] at *; omega
              · have hx1 : x = x₁.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hmatch_rem := r3_half2_match_rem_of hsΔ hper hk_q0 hk_rem hy_gt hy_le hy_match
                exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmc_fmX_shift hmYX hd1_M hd12 hd1star.1 hd2star'.1
                  hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                  hmatch_rem hkdp_lt hfc_neg (by dsimp [d2N] at *; omega) hfm hk_rem
                  (by omega) (Or.inr ⟨hk_col, hks_st⟩)⟩)
            · rcases hY with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hC with ⟨i', j', dp2, hfc2', hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · exact absurd (hv.symm.trans hveq) (by simp)
              · have hx_eq' : x = i'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hj_lt := j'.isLt
                by_cases hdp_neg : dp2 < 0
                · have hkdp2_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc2'
                  let kdp2 := (-dp2).toNat
                  have hkdp2_def : dp2 = -(kdp2 : Int) := by dsimp [kdp2]; omega
                  rw [hkdp2_def] at hfc2'
                  have hj_val : j'.val = y_prev - kdp + kdp2 := by dsimp [kdp2] at *; omega
                  by_cases hj_mX : j'.val < mX - d1N
                  · have hfmX2 := r3_fmX_of_neg_cross hmYX hd1_M hdp_neg hd1star.1 (by rw [hkdp2_def]; exact hfc2')
                    rw [hkdp2_def] at hfmX2
                    have hp2_eq : (d₁ - -↑kdp2).toNat = d1N + kdp2 := by dsimp [d1N]; omega
                    rw [hp2_eq] at hfmX2
                    have hmatch_rem := r3_half2_match_rem_of hsΔ hper hk_q0 hk_rem hy_gt hy_le hy_match
                    exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmc_fmX_shift hmYX hd1_M hd12 hd1star.1 hd2star'.1
                      hb (by dsimp [rem, d2N] at *; omega) (by dsimp [rem, d2N, y_base] at *; omega)
                      hmatch_rem hkdp_lt hfc_neg (by dsimp [d1N, d2N, q0] at *; omega) hfmX2 hk_rem
                      (by dsimp [d1N, d2N, q0] at *; omega) (Or.inr ⟨hk_col, hks_st⟩)⟩)
                  · by_cases hj_le : j'.val ≤ y_base
                    · refine ih.1 j'.val hj_lt hueq (by omega) hj_le (by omega) (fun u hu_ge hu_lt => ?_)
                      rcases hy_match u hu_ge hu_lt with ⟨hu', hmu⟩
                      have hu'_ge : y_prev - k ≤ u - (y_base - y_prev) := by omega
                      have hu'_sub : u - (y_base - y_prev) - kdp + kdp < mY := by omega
                      have hu'_x_lt : u - (y_base - y_prev) - kdp < mX := by omega
                      have hu''_lt : u - (y_base - j'.val) < mY := by omega
                      have heq1 := hfc_neg.2 (u - (y_base - y_prev) - kdp) hu'_x_lt
                        (u - (y_base - y_prev)) hu' (by omega)
                      have heq2 := hfc2'.2 (u - (y_base - y_prev) - kdp) hu'_x_lt
                        (u - (y_base - j'.val)) hu''_lt (by omega)
                      exact ⟨hu''_lt, hmu.trans (heq1.symm.trans heq2)⟩
                    · have hy_gt_base : y_base < j'.val := by omega
                      let Δ' := j'.val - (k + s)
                      have hΔ'_gt : Δ₀ < Δ' := by dsimp [Δ', y_base] at *; omega
                      have hper_new : ∀ j : Nat, s ≤ j → ∀ hj : j + Δ' < mY,
                          Y ⟨j, by omega⟩ = Y ⟨j + Δ', hj⟩ := by
                        intro j hj_ge hj_lt'
                        have hu_lt : j + Δ₀ < mY := by omega
                        have hu_ge : y_base - k ≤ j + Δ₀ := by dsimp [y_base]; omega
                        have heq_base : Y ⟨j, by omega⟩ = Y ⟨j + Δ₀, hu_lt⟩ := by
                          rcases hper with rfl | hp'
                          · rfl
                          · exact hp' j hj_ge hu_lt
                        rcases hy_match (j + Δ₀) hu_ge hu_lt with ⟨hu', hmu⟩
                        have hx'_lt : (j + Δ₀) - (y_base - y_prev) - kdp < mX := by dsimp [y_base] at *; omega
                        have heq1 := hfc_neg.2 ((j + Δ₀) - (y_base - y_prev) - kdp) hx'_lt
                          ((j + Δ₀) - (y_base - y_prev)) hu' (by dsimp [y_base] at *; omega)
                        have heq2 := hfc2'.2 ((j + Δ₀) - (y_base - y_prev) - kdp) hx'_lt
                          (j + Δ') hj_lt' (by dsimp [Δ', y_base] at *; omega)
                        exact heq_base.trans (hmu.trans (heq1.symm.trans heq2))
                      by_cases hsΔ'_rem : mY - rem ≤ s + Δ'
                      · exact Or.inr (Or.inl ⟨_, r3_blocks1_Y_case2_shift_rem hmYX hd1_M hd12 hd1star.1 hd2star'.1
                          hb (by dsimp [d1N, d2N] at *; omega) (by omega)
                          (by dsimp [rem, d2N] at *; omega) hper_new hk_rem
                          (by dsimp [Δ'] at *; omega) (Or.inr ⟨hk_col, hks_st⟩)⟩)
                      · have hM' : mY - (k + s + Δ') < M := by dsimp [Δ', y_base] at *; omega
                        exact ih_M (mY - (k + s + Δ')) hM' Δ' rfl
                          (by dsimp [Δ', y_base, d1N] at *; omega)
                          (by dsimp [Δ'] at *; omega)
                          (by omega) (Or.inr hper_new)
                · have hdp_eq := r3_half2_dp2_ge_d1_or_absurd hmYX hd1_M hd12 hd1star
                    hno_mid hno_lt hno_bet hinv.hstarY hk_rem hk_q0 hx hj_lt
                    (dp2 := dp2.toNat) (by dsimp [d1N, rem, d2N, q0, y_base] at *; omega)
                    (by rw [Int.toNat_of_nonneg (by omega)]; exact hfc2')
                    (by omega) (Or.inr hx_st)
                  have hfmY := r3_fmY_of_neg_cross hmYX (by omega) hd1star.1 (kdp := kdp)
                    (by dsimp [q0] at *; omega) hfc_neg
                  have hpbY := hpY_bnd (d1N + kdp) (by dsimp [d1N] at *; omega) hfmY
                  exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hd2star'.1
                    hb hsΔ hper hpbY hfmY (by dsimp [d1N, rem, d2N] at *; omega) hk_rem hlt
                    (by dsimp [d1N, y_base] at *; omega) (Or.inr ⟨hk_col, hks_st⟩)⟩)
      exact (hP (.inr ⟨y_base, hlt⟩) hsc).1 y_base hlt rfl (by dsimp [y_base]; omega)
        (Nat.le_refl y_base) hge (fun u _ hu => by rw [Nat.sub_self, Nat.sub_zero]; exact ⟨hu, rfl⟩)
  exact hcore (mY - (k + s)) 0 rfl hks_ge hks_lt (by omega) (Or.inl rfl)

private theorem r3_blocks1_Y_case2_half2 {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 Y c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hs_lt : s < mY - (mX - d₂.toNat))
    {k : Nat} (hk_q0 : k < d₂.toNat - d₁.toNat) (hk_rem : k < mX - d₂.toNat)
    (hks_ge : mX - d₁.toNat ≤ k + s) (hks_lt : k + s < mY)
    (hkw : (Y ⟨k, by omega⟩ = .star ∧ Y ⟨k + s, hks_lt⟩ = .col c) ∨
           (Y ⟨k, by omega⟩ = .col c ∧ Y ⟨k + s, hks_lt⟩ = .star)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  rcases hkw with ⟨hk_st, hks_col⟩ | ⟨hk_col, hks_st⟩
  · exact r3_blocks1_Y_case2_half2_reach hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hb hs_gt hs_lt hk_q0 hk_rem hks_ge hks_lt
      hk_st hks_col
  · exact r3_blocks1_Y_case2_half2_star hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hb hs_gt hs_lt hk_q0 hk_rem hks_ge hks_lt
      hk_col hks_st

theorem r3_sim_blocks1_Y_reduce {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 Y c s) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  rcases r3_sim_blocks1_Y_direct hmYX hd1_M hd12 hd1star hd2star hb with
    hdone | ⟨hs_lt, j, hj, hj_q0, hj_rem_sum, hjw⟩
  · exact hdone
  · have hd2_lt : d2N < mX := by
      rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; dsimp [d2N]; omega
    have hd1_pos : 0 < d1N := by dsimp [d1N]; omega
    have hj_lt_mY : j < mY := by omega
    have hj_val : pairAt X Y (.inr ⟨j, hj_lt_mY⟩) = .star ∨
        pairAt X Y (.inr ⟨j, hj_lt_mY⟩) = .col c := by
      rcases hjw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hng1 := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hj_val
    dsimp [R3InGap] at hng1
    have hj_rem : j < rem := by dsimp [rem, d1N, d2N, q0] at *; omega
    have hjs_val : pairAt X Y (.inr ⟨j + s, hj⟩) = .star ∨
        pairAt X Y (.inr ⟨j + s, hj⟩) = .col c := by
      rcases hjw with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    have hng2 := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hjs_val
    dsimp [R3InGap] at hng2
    have hjs_q0 : q0 ≤ j + s := by dsimp [rem, d1N, d2N, q0] at *; omega
    by_cases hs_lt_q0 : s < q0
    · have hres := r3_blocks1_Y_lt_q0 hb.1 hs_lt_q0 (by dsimp [rem, d1N, d2N, q0] at *; omega)
        (fun {k} hk => by
          have hpf := (r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (j := k) hk).2
          dsimp [r3Y', q0] at hpf; exact hpf)
        (fun {g} hg hg2 => by
          have hng := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
            hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc (w := .inr ⟨g, by omega⟩)
          refine ⟨fun hst => hng (Or.inl hst) ⟨hg, hg2⟩, fun hcol => hng (Or.inr hcol) ⟨hg, hg2⟩⟩)
        hb hj_rem hjs_q0 hj hjw
      rcases hres with h1 | h2
      · exact Or.inr (Or.inl ⟨s, h1⟩)
      · exact Or.inr (Or.inl ⟨q0 - s, h2⟩)
    · by_cases hs_eq_q0 : s = q0
      · exfalso
        have hpf := (r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 (j := j) hj_rem).2
        dsimp [r3Y'] at hpf
        have hidx : (⟨j + q0, by omega⟩ : Fin mY) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hpf
        rcases hjw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hpf, h1] at h2; exact absurd h2 (by simp)
        · rw [hpf, h1] at h2; exact absurd h2 (by simp)
      · have hs_gt : q0 < s := by omega
        by_cases hjs_mid : j + s < mX - d1N
        · exact Or.inr (Or.inr ⟨_, r3_blocks1_Y_case_mid hmYX hd1_M hd12 hd1star hd2star hb
            hs_gt hs_lt hj_rem hjs_mid hjs_q0 hjw⟩)
        · have hjs_ge : mX - d1N ≤ j + s := by omega
          by_cases hneg : ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp
          · exact r3_blocks1_Y_case2_half2 hinv hmYX hd1_M hd12 hd1star hd2star
              hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hb hs_gt hs_lt hj_q0 hj_rem hjs_ge hj hjw
          · exact r3_blocks1_Y_case2_half1 hinv hmYX hd1_M hd12 hd1star hd2star
              hno_mid hno_lt hpY_bnd hneg hc hb hs_lt hj_rem hjs_ge hj hjw

private theorem r3_blocksCross_case_Csub1_fmX {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd_pos : 0 < delta) (_hd_lt1 : delta < d₁)
    {p : Nat} (hp_gt : d₂.toNat < p) (hfmX : FullMatch1 X p)
    {x : Nat} (hx_lt : x < d₁.toNat) {y : Nat} (hy_rem : y < mX - d₂.toNat)
    (hxp : x + p < mX) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨y, by omega⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨y, by omega⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (delta + (p : Int) - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hy_rem' : y' < rem := by dsimp [rem, d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem'
    have hxq_ge : d2N ≤ x' + q0 := by dsimp [d1N, d2N, q0] at *; omega
    have hxq_lt : x' + q0 < mX := by dsimp [q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxq_ge hxq_lt
    have hidxX : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have heqL : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hxq_lt⟩ := by rw [← hidxX]; exact hsf.2
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y', by omega⟩ := hpf.2
    have hyd_lt : y' + delta.toNat < mX := by dsimp [rem, q0] at hy_rem' ⊢; omega
    have hfm := hfmX (y' + delta.toNat) (by dsimp [rem, q0] at hy_rem' ⊢; omega)
    have hidxF : (⟨y' + delta.toNat + p, by omega⟩ : Fin mX) = ⟨x' + q0, hxq_lt⟩ :=
      Fin.ext (by dsimp [d1N, d2N, q0] at hrel' ⊢; omega)
    rw [hidxF] at hfm
    rw [heqL, heqR, ← hfm]
    exact hbc.1 (y' + delta.toNat) hyd_lt y' (by omega) (by omega)
  · have hxp_ge : d2N ≤ x + p := by dsimp [d2N]; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxp_ge hxp
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
    refine ⟨x + p - q0, hsf.1, y, hpf.1, by dsimp [d1N, d2N, q0]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨x + p - q0, hsf.1⟩ = X ⟨x, by omega⟩ := by
      rw [hsf.2]; exact (hfmX x hxp).symm
    have heqR : r3Y' q0 Y ⟨y, hpf.1⟩ = Y ⟨y, by omega⟩ := hpf.2
    rw [heqL, heqR]
    exact hw

private theorem r3_blocksCross_case_Csub1_no_neg {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hno_neg : ¬ ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd_pos : 0 < delta) (hd_lt1 : delta < d₁)
    {x : Nat} (hx_lt : x < d₁.toNat) {y : Nat} (hy_rem : y < mX - d₂.toNat)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .star ∧ Y ⟨y, by omega⟩ = .col c) ∨
      (X ⟨x, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .col c ∧ Y ⟨y, by omega⟩ = .star)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  have hd2_lt : d₂.toNat < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
  have hp_ex : ∃ p : Nat, d₂.toNat < p ∧ FullMatch1 X p ∧ x + p < mX := by
    rcases hw with ⟨hx_st, _⟩ | ⟨hx_col, hy_st⟩
    · exact r3_half1_X_lt_rem_star hinv hmYX hd1_M hd12 hd1star hd2star
        hno_mid hno_lt hp_bnd hno_neg hx_lt hx_st
    · have hy_dstar : dstar ≤ y := by
        have hd := hinv.hmin.2 (.inr ⟨y, by omega⟩) hy_st
        dsimp [vslotDist2, slotDist] at hd; omega
      rcases r3_half1_X_lt_rem hinv hmYX hd1_M hd12 hd1star hd2star
          hno_mid hno_lt hp_bnd hno_neg hc hx_lt (Or.inr hx_col) with hle | hex
      · exfalso; omega
      · exact hex
  rcases hp_ex with ⟨p, hp_gt, hfmX, hxp⟩
  exact Or.inr (Or.inr ⟨_, r3_blocksCross_case_Csub1_fmX hmYX hd1_M hd12 hd1star.1 hd2star.1
    hbc hd_pos hd_lt1 hp_gt hfmX hx_lt hy_rem hxp hrel hw⟩)

private theorem r3_blocks1_X_case2_fmX {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s : Nat} (hb : Blocks1 X c s)
    (hs_lt : s < d₂.toNat)
    {p : Nat} (hp_gt : d₂.toNat < p) (hfmX : FullMatch1 X p)
    {j : Nat} (hj_lt : j < d₁.toNat) (hjs_ge : d₂.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hjp_lt : j + p < mX)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hjs_lt⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hjs_lt⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (p : Int) - (s : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : (0 : Int) < d₁ := by omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hxq_ge : d2N ≤ x' + q0 := by dsimp [d1N, d2N, q0] at *; omega
    have hxq_lt : x' + q0 < mX := by dsimp [q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxq_ge hxq_lt
    have hidxX : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have heqL : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hxq_lt⟩ := by rw [← hidxX]; exact hsf.2
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
    have hyd2_lt : y' + d2N < mX := by dsimp [rem] at hy_rem; omega
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = X ⟨y' + d2N, hyd2_lt⟩ := by
      rw [hpf.2]
      exact (hfc2.2 (y' + d2N) hyd2_lt y' (by omega) (by dsimp [d2N]; omega)).symm
    let ib := y' + d2N - s
    have hib_eq : ib + p = x' + q0 := by dsimp [ib, d1N, d2N, q0] at hrel' ⊢; omega
    have hib_s : ib + s = y' + d2N := by dsimp [ib]; omega
    have hfm := hfmX ib (by omega)
    have hidxP : (⟨ib + p, by omega⟩ : Fin mX) = ⟨x' + q0, hxq_lt⟩ := Fin.ext hib_eq
    have hidxS : (⟨ib + s, by omega⟩ : Fin mX) = ⟨y' + d2N, hyd2_lt⟩ := Fin.ext hib_s
    have hpair := hb.2.2.1 ib (by omega)
    rw [heqL, heqR, ← hidxP, ← hfm, ← hidxS]
    exact hpair
  · have hjp_ge : d2N ≤ j + p := by dsimp [d2N]; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hjp_ge hjp_lt
    have hys_rem : j + s - d2N < rem := by dsimp [rem, d2N] at *; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hys_rem
    refine ⟨j + p - q0, hsf.1, j + s - d2N, hpf.1, by dsimp [d1N, d2N, q0]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨j + p - q0, hsf.1⟩ = X ⟨j, by omega⟩ := by
      rw [hsf.2]; exact (hfmX j hjp_lt).symm
    have heqR : r3Y' q0 Y ⟨j + s - d2N, hpf.1⟩ = X ⟨j + s, hjs_lt⟩ := by
      rw [hpf.2]
      exact (hfc2.2 (j + s) hjs_lt (j + s - d2N) (by omega) (by dsimp [d2N]; omega)).symm
    rw [heqL, heqR]
    exact hw

private theorem r3_blocks1_X_case2_half1 {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hno_neg : ¬ ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 X c s) (hs_lt : s < d₂.toNat)
    {j : Nat} (hj_lt : j < d₁.toNat) (hjs_ge : d₂.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hjw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hjs_lt⟩ = .col c) ∨
           (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hjs_lt⟩ = .star)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  have hd2_lt : d₂.toNat < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
  have hp_ex : ∃ p : Nat, d₂.toNat < p ∧ FullMatch1 X p ∧ j + p < mX := by
    rcases hjw with ⟨hj_st, _⟩ | ⟨hj_col, hjs_st⟩
    · exact r3_half1_X_lt_rem_star hinv hmYX hd1_M hd12 hd1star hd2star
        hno_mid hno_lt hp_bnd hno_neg hj_lt hj_st
    · have hjs_yst : Y ⟨j + s - d₂.toNat, by omega⟩ = .star := by
        rw [← hd2star.1.2 (j + s) hjs_lt (j + s - d₂.toNat) (by omega) (by omega)]
        exact hjs_st
      have hd_yst := hinv.hmin.2 (.inr ⟨j + s - d₂.toNat, by omega⟩) hjs_yst
      dsimp [vslotDist2, slotDist] at hd_yst
      rcases r3_half1_X_lt_rem hinv hmYX hd1_M hd12 hd1star hd2star
          hno_mid hno_lt hp_bnd hno_neg hc hj_lt (Or.inr hj_col) with hle | hex
      · exfalso; omega
      · exact hex
  rcases hp_ex with ⟨p, hp_gt, hfmX, hjp_lt⟩
  exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmX hmYX hd1_M hd12 hd1star.1 hd2star.1
    hb hs_lt hp_gt hfmX hj_lt hjs_ge hjs_lt hjp_lt hjw⟩)

private theorem r3_X_half2_match_end {mX q : Nat} {X : PWord mX q}
    {c : Fin q} {s Δ₀ x_base x : Nat} (hb : Blocks1 X c s)
    (hs_base : s + Δ₀ < mX)
    (hper : Δ₀ = 0 ∨ ∀ (i : Nat) (_hi : i + (s + Δ₀) < mX),
      X ⟨i, by omega⟩ = X ⟨i + Δ₀, by omega⟩)
    (hx_match : ∀ u : Nat, u + (s + Δ₀) < mX →
      ∃ hu' : u + (x - x_base) < mX, X ⟨u, by omega⟩ = X ⟨u + (x - x_base), hu'⟩)
    (_hx_ge : x_base ≤ x) (hxs_eq : x - x_base ≤ s + Δ₀) :
    ∀ (i : Nat) (hi : i < mX) (hix : i + (s + Δ₀ - (x - x_base)) < mX),
      s + Δ₀ ≤ i + (s + Δ₀ - (x - x_base)) →
      X ⟨i, hi⟩ ≠ .qmark ∧ X ⟨i + (s + Δ₀ - (x - x_base)), hix⟩ ≠ .qmark ∧
        (X ⟨i, hi⟩ = X ⟨i + (s + Δ₀ - (x - x_base)), hix⟩ ∨
          (X ⟨i, hi⟩ = .star ∧ X ⟨i + (s + Δ₀ - (x - x_base)), hix⟩ = .col c) ∨
          (X ⟨i, hi⟩ = .col c ∧ X ⟨i + (s + Δ₀ - (x - x_base)), hix⟩ = .star)) := by
  intro i hi hix hi_ge
  let s_base := s + Δ₀
  let xs := s_base - (x - x_base)
  let u₀ := i + xs - s_base
  have hu0_sb : u₀ + s_base < mX := by dsimp [u₀, s_base, xs] at *; omega
  rcases hx_match u₀ hu0_sb with ⟨hu', hmu⟩
  have hidx_i : (⟨u₀ + (x - x_base), hu'⟩ : Fin mX) = ⟨i, hi⟩ := by
    refine Fin.ext (by dsimp [u₀, s_base, xs] at *; omega)
  have heq_per : X ⟨u₀, by omega⟩ = X ⟨u₀ + Δ₀, by omega⟩ := by
    rcases hper with rfl | hper'
    · rfl
    · exact hper' u₀ hu0_sb
  have hpair := hb.2.2.1 (u₀ + Δ₀) (by dsimp [u₀, s_base, xs] at *; omega)
  have hidx_R : (⟨u₀ + Δ₀ + s, by dsimp [u₀, s_base, xs] at *; omega⟩ : Fin mX) = ⟨i + xs, hix⟩ := by
    refine Fin.ext (by dsimp [u₀, s_base, xs] at *; omega)
  rw [hidx_R] at hpair
  have heqL : X ⟨i, hi⟩ = X ⟨u₀ + Δ₀, by omega⟩ := by
    rw [← hidx_i, ← hmu, heq_per]
  dsimp [s_base, xs] at heqL hpair ⊢
  rw [heqL]
  exact hpair

private theorem r3_blocks1_X_case2_shift_rem {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {s Δ : Nat} (hb : Blocks1 X c s)
    (hs_ge : d₂.toNat ≤ s + Δ) (hs_lt : s + Δ < mX)
    (hper : ∀ (i : Nat) (_hi : i + (s + Δ) < mX), X ⟨i, by omega⟩ = X ⟨i + Δ, by omega⟩)
    {j : Nat} (hj_ge : Δ ≤ j) (hjs_lt : j + s < mX) (hjs_ge : d₂.toNat ≤ j + s)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hjs_lt⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hjs_lt⟩ = .star)) :
    Blocks1 (r3X' (d₂.toNat - d₁.toNat) X) c (s + Δ - (d₂.toNat - d₁.toNat)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let sp := s + Δ - q0
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro k hk
    have hk_lt : k < mX - q0 := by omega
    have hksΔ_lt : k + (s + Δ) < mX := by omega
    have hksΔ_ge : d2N ≤ k + (s + Δ) := by dsimp only [d2N] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hksΔ_ge hksΔ_lt
    have hidxR : (⟨k + (s + Δ) - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨k + sp, hk⟩ :=
      Fin.ext (by dsimp only [sp, q0]; omega)
    have heqR : r3X' q0 X ⟨k + sp, hk⟩ = X ⟨k + (s + Δ), hksΔ_lt⟩ := by rw [← hidxR]; exact hsf.2
    have heqL : r3X' q0 X ⟨k, hk_lt⟩ = X ⟨k + Δ, by omega⟩ := by
      rw [r3_X'_eq_left hk_lt]; exact hper k hksΔ_lt
    have hpair := hb.2.2.1 (k + Δ) (by omega)
    have hidxP : (⟨k + Δ + s, by omega⟩ : Fin mX) = ⟨k + (s + Δ), hksΔ_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxP] at hpair
    rw [heqL, heqR]
    exact hpair
  · have hjb_lt : (j - Δ) + sp < mX - q0 := by dsimp [sp, d1N, d2N, q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hjs_ge hjs_lt
    have hidxR : (⟨j + s - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨(j - Δ) + sp, hjb_lt⟩ :=
      Fin.ext (by dsimp [sp, q0]; omega)
    have heqR : r3X' q0 X ⟨(j - Δ) + sp, hjb_lt⟩ = X ⟨j + s, hjs_lt⟩ := by rw [← hidxR]; exact hsf.2
    have heqL : r3X' q0 X ⟨j - Δ, by omega⟩ = X ⟨j, by omega⟩ := by
      rw [r3_X'_eq_left (by omega)]
      have hp := hper (j - Δ) (by omega)
      have hidx : (⟨j - Δ + Δ, by omega⟩ : Fin mX) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hidx] at hp
    refine ⟨j - Δ, hjb_lt, ?_⟩
    rw [heqL, heqR]
    exact hw

private theorem r3_blocks1_X_case2_fmX_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {xs s_base : Nat}
    (hxs_lt : xs < d₂.toNat) (hsb_lt : s_base < d₂.toNat)
    (hpair_xs : ∀ (i : Nat) (hi : i < mX) (hix : i + xs < mX), s_base ≤ i + xs →
      X ⟨i, hi⟩ ≠ .qmark ∧ X ⟨i + xs, hix⟩ ≠ .qmark ∧
        (X ⟨i, hi⟩ = X ⟨i + xs, hix⟩ ∨
          (X ⟨i, hi⟩ = .star ∧ X ⟨i + xs, hix⟩ = .col c) ∨
          (X ⟨i, hi⟩ = .col c ∧ X ⟨i + xs, hix⟩ = .star)))
    {p : Nat} (hp_gt : d₂.toNat < p) (hfmX : FullMatch1 X p)
    {x : Nat} (_hx_lt : x < d₁.toNat) (hxs_ge2 : d₂.toNat ≤ x + xs) (hxs_mX : x + xs < mX)
    (hxp_lt : x + p < mX)
    (hw : (X ⟨x, by omega⟩ = .star ∧ X ⟨x + xs, hxs_mX⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ X ⟨x + xs, hxs_mX⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      (d₁ + (p : Int) - (xs : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : (0 : Int) < d₁ := by omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hxq_ge : d2N ≤ x' + q0 := by dsimp [d1N, d2N, q0] at *; omega
    have hxq_lt : x' + q0 < mX := by dsimp [q0] at *; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxq_ge hxq_lt
    have hidxX : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have heqL : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hxq_lt⟩ := by rw [← hidxX]; exact hsf.2
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
    have hyd2_lt : y' + d2N < mX := by dsimp [rem] at hy_rem; omega
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = X ⟨y' + d2N, hyd2_lt⟩ := by
      rw [hpf.2]
      exact (hfc2.2 (y' + d2N) hyd2_lt y' (by omega) (by dsimp [d2N]; omega)).symm
    let ib := y' + d2N - xs
    have hib_eq : ib + p = x' + q0 := by dsimp [ib, d1N, d2N, q0] at hrel' ⊢; omega
    have hib_s : ib + xs = y' + d2N := by dsimp [ib]; omega
    have hfm := hfmX ib (by omega)
    have hidxP : (⟨ib + p, by omega⟩ : Fin mX) = ⟨x' + q0, hxq_lt⟩ := Fin.ext hib_eq
    have hidxS : (⟨ib + xs, by omega⟩ : Fin mX) = ⟨y' + d2N, hyd2_lt⟩ := Fin.ext hib_s
    have hpair := hpair_xs ib (by omega) (by omega) (by omega)
    rw [heqL, heqR, ← hidxP, ← hfm, ← hidxS]
    exact hpair
  · have hxp_ge : d2N ≤ x + p := by dsimp [d2N]; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxp_ge hxp_lt
    have hys_rem : x + xs - d2N < rem := by dsimp [rem, d2N] at *; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hys_rem
    refine ⟨x + p - q0, hsf.1, x + xs - d2N, hpf.1, by dsimp [d1N, d2N, q0]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨x + p - q0, hsf.1⟩ = X ⟨x, by omega⟩ := by
      rw [hsf.2]; exact (hfmX x hxp_lt).symm
    have heqR : r3Y' q0 Y ⟨x + xs - d2N, hpf.1⟩ = X ⟨x + xs, hxs_mX⟩ := by
      rw [hpf.2]
      exact (hfc2.2 (x + xs) hxs_mX (x + xs - d2N) (by omega) (by dsimp [d2N]; omega)).symm
    rw [heqL, heqR]
    exact hw

private theorem r3_blocks1_X_case2_fmc_ge_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {xs s_base : Nat}
    (hxs_lt : xs < d₂.toNat) (hsb_lt : s_base < d₂.toNat)
    (hpair_xs : ∀ (i : Nat) (hi : i < mX) (hix : i + xs < mX), s_base ≤ i + xs →
      X ⟨i, hi⟩ ≠ .qmark ∧ X ⟨i + xs, hix⟩ ≠ .qmark ∧
        (X ⟨i, hi⟩ = X ⟨i + xs, hix⟩ ∨
          (X ⟨i, hi⟩ = .star ∧ X ⟨i + xs, hix⟩ = .col c) ∨
          (X ⟨i, hi⟩ = .col c ∧ X ⟨i + xs, hix⟩ = .star)))
    {kdp : Nat} (hkdp_gt : d₂.toNat - d₁.toNat < kdp)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int))) (hmY_le : mY + xs ≤ mX + kdp)
    {x : Nat} (_hx_lt : x < d₁.toNat) (hxs_ge2 : d₂.toNat ≤ x + xs) (hxs_mX : x + xs < mX)
    (hxk_mY : x + kdp < mY)
    (hw : (X ⟨x, by omega⟩ = .star ∧ X ⟨x + xs, hxs_mX⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ X ⟨x + xs, hxs_mX⟩ = .star)) :
    Blocks1 (r3Y' (d₂.toNat - d₁.toNat) Y) c (d₁.toNat + kdp - xs) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  let p' := d1N + kdp - xs
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hp'_pos : 0 < p' := by dsimp [p', d1N, d2N, q0] at *; omega
  have hky_rem : x + xs - d2N < rem := by dsimp [rem, d2N] at *; omega
  have hkw_lt : (x + xs - d2N) + p' < mY - q0 := by dsimp [p', d1N, d2N, q0] at *; omega
  refine ⟨hp'_pos, by omega, ?_, ?_⟩
  · intro i' hi'
    have hi_rem : i' < rem := by dsimp [rem, p', d1N, d2N, q0] at hi' ⊢; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hi_rem
    have hid2_lt : i' + d2N < mX := by dsimp [rem] at hi_rem; omega
    have heqL : r3Y' q0 Y ⟨i', by omega⟩ = X ⟨i' + d2N, hid2_lt⟩ := by
      rw [hpf.2]
      exact (hfc2.2 (i' + d2N) hid2_lt i' (by omega) (by dsimp [d2N]; omega)).symm
    have hip_lt : i' + p' + q0 < mY := by dsimp [q0] at hi' ⊢; omega
    have hisub_lt : i' + d2N - xs < mX := by dsimp [rem, d2N] at hi_rem ⊢; omega
    have heqR : r3Y' q0 Y ⟨i' + p', hi'⟩ = X ⟨i' + d2N - xs, hisub_lt⟩ := by
      dsimp [r3Y']
      exact (hfc_neg.2 (i' + d2N - xs) hisub_lt (i' + p' + q0) hip_lt
        (by dsimp [p', d1N, d2N, q0]; omega)).symm
    have hpair := hpair_xs (i' + d2N - xs) hisub_lt (by omega) (by omega)
    have hidx : (⟨i' + d2N - xs + xs, by omega⟩ : Fin mX) = ⟨i' + d2N, hid2_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hpair
    rw [heqL, heqR]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hky_rem
    have heqL : r3Y' q0 Y ⟨x + xs - d2N, hpf.1⟩ = X ⟨x + xs, hxs_mX⟩ := by
      rw [hpf.2]
      exact (hfc2.2 (x + xs) hxs_mX (x + xs - d2N) (by omega) (by dsimp [d2N]; omega)).symm
    have heqR : r3Y' q0 Y ⟨(x + xs - d2N) + p', hkw_lt⟩ = X ⟨x, by omega⟩ := by
      dsimp [r3Y']
      have hidx : (⟨(x + xs - d2N) + p' + q0, by omega⟩ : Fin mY) = ⟨x + kdp, hxk_mY⟩ :=
        Fin.ext (by dsimp [p', d1N, d2N, q0]; omega)
      rw [hidx]
      exact (hfc_neg.2 x (by omega) (x + kdp) hxk_mY (by omega)).symm
    refine ⟨x + xs - d2N, hkw_lt, ?_⟩
    rw [heqL, heqR]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_blocks1_X_case2_fmY_shift {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {c : Fin q} {xs s_base : Nat}
    (hxs_lt : xs < d₂.toNat) (hsb_lt : s_base < d₂.toNat)
    (hpair_xs : ∀ (i : Nat) (hi : i < mX) (hix : i + xs < mX), s_base ≤ i + xs →
      X ⟨i, hi⟩ ≠ .qmark ∧ X ⟨i + xs, hix⟩ ≠ .qmark ∧
        (X ⟨i, hi⟩ = X ⟨i + xs, hix⟩ ∨
          (X ⟨i, hi⟩ = .star ∧ X ⟨i + xs, hix⟩ = .col c) ∨
          (X ⟨i, hi⟩ = .col c ∧ X ⟨i + xs, hix⟩ = .star)))
    {kdp p : Nat} (hkdp_lt : kdp < xs)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int)))
    (hp_bnd : mY - (mX - d₂.toNat) ≤ p) (hfmY : FullMatch1 Y p)
    (hneg_gap : mX + kdp - xs < mY)
    {x : Nat} (hxs_ge2 : d₂.toNat ≤ x + xs) (hxs_mX : x + xs < mX)
    (hxk_mY : x + kdp < mY) (hp_le : p ≤ x + kdp)
    (hw : (X ⟨x, by omega⟩ = .star ∧ X ⟨x + xs, hxs_mX⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ X ⟨x + xs, hxs_mX⟩ = .star)) :
    BlocksCross (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c
      ((xs : Int) + (p : Int) - (kdp : Int) - ((d₂.toNat - d₁.toNat : Nat) : Int)) := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hkdp_lt_p : kdp < p := by dsimp [d2N] at *; omega
  have hd2_le_sum : d2N ≤ xs + p - kdp := by dsimp [d2N] at *; omega
  refine ⟨?_, ?_⟩
  · intro x' hx' y' hy' hrel'
    have hxq_ge : d2N ≤ x' + q0 := by dsimp [d1N, d2N, q0] at *; omega
    have hxq_lt : x' + q0 < mX := by dsimp [q0] at *; omega
    have hxs_le_xq : xs ≤ x' + q0 := by dsimp [d1N, d2N, q0] at hrel' ⊢; omega
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxq_ge hxq_lt
    have hidxX : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ :=
      Fin.ext (by dsimp [q0]; omega)
    have heqL : r3X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hxq_lt⟩ := by rw [← hidxX]; exact hsf.2
    have hy_rem : y' < rem := by dsimp [rem, d1N, d2N, q0] at hx' hrel' ⊢; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
    have hyp_lt : y' + p < mY := by dsimp [d1N, d2N, q0] at hrel' hxq_lt ⊢; omega
    have heqR : r3Y' q0 Y ⟨y', hy'⟩ = Y ⟨y' + p, hyp_lt⟩ := by
      rw [hpf.2]; exact hfmY y' hyp_lt
    have hisub_lt : x' + q0 - xs < mX := by dsimp [d1N, d2N, q0] at *; omega
    have heqY : Y ⟨y' + p, hyp_lt⟩ = X ⟨x' + q0 - xs, hisub_lt⟩ :=
      (hfc_neg.2 (x' + q0 - xs) hisub_lt (y' + p) hyp_lt
        (by dsimp [d1N, d2N, q0] at hrel' ⊢; omega)).symm
    have hpair := hpair_xs (x' + q0 - xs) hisub_lt (by omega) (by omega)
    have hidxR : (⟨x' + q0 - xs + xs, by omega⟩ : Fin mX) = ⟨x' + q0, hxq_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxR] at hpair
    rw [heqL, heqR, heqY]
    refine ⟨hpair.2.1, hpair.1, ?_⟩
    rcases hpair.2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hy_rem : x + kdp - p < rem := by dsimp [rem, d2N] at *; omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hfc1 hfc2 hy_rem
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hfc1 hfc2 hxs_ge2 hxs_mX
    refine ⟨x + xs - q0, hsf.1, x + kdp - p, hpf.1, by dsimp [d1N, d2N, q0]; omega, ?_⟩
    have heqL : r3X' q0 X ⟨x + xs - q0, hsf.1⟩ = X ⟨x + xs, hxs_mX⟩ := hsf.2
    have heqR : r3Y' q0 Y ⟨x + kdp - p, hpf.1⟩ = X ⟨x, by omega⟩ := by
      rw [hpf.2]
      have hfm := hfmY (x + kdp - p) (by omega)
      have hidx : (⟨x + kdp - p + p, by omega⟩ : Fin mY) = ⟨x + kdp, hxk_mY⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hfm
      rw [hfm]
      exact (hfc_neg.2 x (by omega) (x + kdp) hxk_mY (by omega)).symm
    rw [heqL, heqR]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r3_X_half2_period_step {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {s Δ₀ j x_prev kdp kdp2 i' : Nat}
    (hper : Δ₀ = 0 ∨ ∀ (i : Nat) (_hi : i + (s + Δ₀) < mX),
      X ⟨i, by omega⟩ = X ⟨i + Δ₀, by omega⟩)
    (hx_match : ∀ u : Nat, u + (s + Δ₀) < mX →
      ∃ hu' : u + (x_prev - (j - Δ₀)) < mX,
        X ⟨u, by omega⟩ = X ⟨u + (x_prev - (j - Δ₀)), hu'⟩)
    (hfc_neg : FullMatchCross X Y (-(kdp : Int)))
    (hfc2' : FullMatchCross X Y (-(kdp2 : Int)))
    (hmY_le : ¬ (mY + (j + s - x_prev) ≤ mX + kdp))
    (hΔ_le : Δ₀ ≤ j) (hi_lt_xb : i' < j - Δ₀)
    (hxp_ge : j - Δ₀ ≤ x_prev) (hxp_js : x_prev < j + s)
    (hi_val : i' + kdp2 = x_prev + kdp) :
    ∀ (u : Nat) (_hu : u + (s + (j - i')) < mX),
      X ⟨u, by omega⟩ = X ⟨u + (j - i'), by omega⟩ := by
  intro u hu_lt
  let x_base := j - Δ₀
  let s_base := s + Δ₀
  let Δ' := j - i'
  let v := u + (x_base - i')
  have hv_sb : v + s_base < mX := by dsimp [v, s_base, x_base] at hu_lt ⊢; omega
  rcases hx_match v hv_sb with ⟨hv', hmv⟩
  have heq_per : X ⟨v, by omega⟩ = X ⟨u + Δ', by omega⟩ := by
    rcases hper with rfl | hp'
    · exact congrArg X (Fin.ext (by dsimp [v, Δ', x_base]; try omega))
    · have hpv := hp' v hv_sb
      have hidx : (⟨v + Δ₀, by omega⟩ : Fin mX) = ⟨u + Δ', by omega⟩ :=
        Fin.ext (by dsimp [v, Δ', x_base]; omega)
      rwa [hidx] at hpv
  have hu_y_lt : u + kdp2 < mY := by dsimp only [Δ'] at *; omega
  have heq1 := hfc_neg.2 (v + (x_prev - x_base)) hv' (u + kdp2) hu_y_lt
    (by dsimp [v, x_base]; omega)
  have heq2 := hfc2'.2 u (by omega) (u + kdp2) hu_y_lt (by omega)
  exact (heq2.trans heq1.symm).trans (hmv.symm.trans heq_per)

private theorem r3_X_half2_reach_dp2_ge0 {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc2 : FullMatchCross X Y d₂)
    (hstarY : ∃ j : Fin mY, Y j = .star)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hd1star : StarCrossShift X Y d₁)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    {c : Fin q} {s Δ₀ j x_prev kdp : Nat}
    (hb : Blocks1 X c s)
    (hper : Δ₀ = 0 ∨ ∀ (i : Nat) (_hi : i + (s + Δ₀) < mX),
      X ⟨i, by omega⟩ = X ⟨i + Δ₀, by omega⟩)
    (hjs_ge : d₂.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hsΔ : s + Δ₀ < d₂.toNat)
    (hky_lt_mY : j + s - d₂.toNat < mY)
    (hky_st : Y ⟨j + s - d₂.toNat, hky_lt_mY⟩ = .star)
    (hxp_ge : j - Δ₀ ≤ x_prev) (hxp_lt : x_prev < d₁.toNat)
    (hΔ_le : Δ₀ ≤ j)
    (hx_match : ∀ u : Nat, u + (s + Δ₀) < mX →
      ∃ hu' : u + (x_prev - (j - Δ₀)) < mX,
        X ⟨u, by omega⟩ = X ⟨u + (x_prev - (j - Δ₀)), hu'⟩)
    (hkdp_gt : d₂.toNat - d₁.toNat < kdp)
    (hkdp_lt : kdp < j + s - x_prev)
    {i' : Fin mX} {j' : Fin mY} {dp2 : Int}
    (hfc_neg : FullMatchCross X Y (-(kdp : Int)))
    (hfc2' : FullMatchCross X Y dp2)
    (hrel : (i'.val : Int) - dp2 = j'.val)
    (hy_eq : j'.val = x_prev + kdp)
    (hdp_ge0 : 0 ≤ dp2)
    (hx_col : X ⟨x_prev, by omega⟩ = .col c)
    (hjs_st : X ⟨j + s, hjs_lt⟩ = .star) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hi'_lt := i'.isLt
  by_cases hdp_mid : dp2 ≤ (mX : Int) - mY
  · exact absurd hfc2' (r3_no_cross_mid hstarY hno_mid hdp_ge0 hdp_mid)
  · by_cases hdp_lt1 : dp2 < d₁
    · exact absurd hfc2' (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
    · by_cases hdp_bet : d₁ < dp2 ∧ dp2 < d₂
      · have hi_bet : j + s - d₂.toNat + dp2.toNat < mX := by omega
        have heq_st := hfc2'.2 (j + s - d₂.toNat + dp2.toNat) hi_bet (j + s - d₂.toNat) hky_lt_mY
          (by omega)
        exact absurd ⟨hfc2', ⟨j + s - d₂.toNat + dp2.toNat, hi_bet⟩, ⟨j + s - d₂.toNat, hky_lt_mY⟩,
          by dsimp; omega, heq_st.trans hky_st, hky_st⟩ (hno_bet dp2 hdp_bet.1 hdp_bet.2)
      · let p2 := (dp2 - (-(kdp : Int))).toNat
        have hp2_def : p2 = dp2.toNat + kdp := by omega
        have hfm : FullMatch1 X p2 := r3_fmX_of_neg_cross hmYX
          (by omega : (mX : Int) - mY < dp2) (by omega) hfc2' hfc_neg
        have hpb := hp_bnd p2 (by omega) hfm
        have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
          hxp_ge (by omega)
        have hxp_eq : (s + Δ₀) - (x_prev - (j - Δ₀)) = j + s - x_prev := by omega
        rw [hxp_eq] at hpair_xs
        have hjs_st' : X ⟨x_prev + (j + s - x_prev), by omega⟩ = .star := by
          have hidx : (⟨x_prev + (j + s - x_prev), by omega⟩ : Fin mX) = ⟨j + s, hjs_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]; exact hjs_st
        exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmX_shift hmYX hd1_M hd12 hd1star.1 hfc2
          (by omega) hsΔ hpair_xs (by omega) hfm hxp_lt (by omega) (by omega)
          (by omega) (Or.inr ⟨hx_col, hjs_st'⟩)⟩)

private theorem r3_blocks1_X_case2_half2_reach {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 X c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hs_lt : s < d₂.toNat)
    {j : Nat} (hj_lt : j < d₁.toNat) (hjs_ge : d₂.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hj_col : X ⟨j, by omega⟩ = .col c) (hjs_st : X ⟨j + s, hjs_lt⟩ = .star) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd2star' : StarCrossShift X Y d₂ := hd2star
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, _, _⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hrem2 := r3_rem_ge_two_dstar hinv.hmin (by omega) hd2star'
  have hky_st : Y ⟨j + s - d2N, by omega⟩ = .star := by
    rw [← hfc2.2 (j + s) hjs_lt (j + s - d2N) (by omega) (by dsimp [d2N]; omega)]
    exact hjs_st
  have hds1 := hinv.hmin.2 (.inr ⟨j + s - d2N, by omega⟩) hky_st
  have hds2 := hinv.hmin.2 (.inl ⟨j + s, hjs_lt⟩) hjs_st
  dsimp [vslotDist2, slotDist] at hds1 hds2
  have hds_sum : dstar + d2N ≤ j + s := by dsimp only [d2N] at hds1 ⊢; omega
  have hcore : ∀ (M Δ₀ : Nat), M = j - Δ₀ →
      Δ₀ ≤ j → dstar < j - Δ₀ → j - Δ₀ < d1N → s + Δ₀ < d2N →
      (Δ₀ = 0 ∨ ∀ (i : Nat) (_hi : i + (s + Δ₀) < mX),
        X ⟨i, by omega⟩ = X ⟨i + Δ₀, by omega⟩) →
      Blocks2 (r3X' q0 X) (r3Y' q0 Y) c := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih_M =>
      intro Δ₀ hM hΔ_le hdst_lt hxb_lt hsΔ hper
      let x_base := j - Δ₀
      let s_base := s + Δ₀
      have hxb_col : X ⟨x_base, by omega⟩ = .col c := by
        rcases hper with rfl | hp'
        · exact hj_col
        · have hp := hp' x_base (by dsimp [x_base, s_base]; omega)
          have hidx : (⟨x_base + Δ₀, by dsimp [x_base]; omega⟩ : Fin mX) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp [x_base]; omega)
          rw [hidx] at hp; rw [hp]; exact hj_col
      have hx_col_of : ∀ {x : Nat} (hx : x < mX), x_base ≤ x →
          (∀ u : Nat, u + s_base < mX →
            ∃ hu' : u + (x - x_base) < mX, X ⟨u, by omega⟩ = X ⟨u + (x - x_base), hu'⟩) →
          X ⟨x, hx⟩ = .col c := by
        intro x hx _hxb' hxm'
        rcases hxm' x_base (by dsimp [x_base, s_base]; omega) with ⟨hu', hmu⟩
        have hidx : (⟨x_base + (x - x_base), hu'⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx, ← hmu]; exact hxb_col
      have hjs_st_of : ∀ {x : Nat} (_hx_le : x ≤ j + s) (hx : x + (j + s - x) < mX),
          X ⟨x + (j + s - x), hx⟩ = .star := by
        intro x hx_le hx
        have hidx : (⟨x + (j + s - x), hx⟩ : Fin mX) = ⟨j + s, hjs_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hjs_st
      have hreach := r3_reach2_of_star_or_col hinv hc (w := .inl ⟨x_base, by omega⟩) (Or.inr hxb_col)
      have hP : ∀ v : VSlot mX mY, Reach2 X Y dstar v →
          (∀ (x : Nat) (hx : x < mX), v = .inl ⟨x, hx⟩ →
            x_base ≤ x → x < d1N →
            (∀ u : Nat, u + s_base < mX →
              ∃ hu' : u + (x - x_base) < mX, X ⟨u, by omega⟩ = X ⟨u + (x - x_base), hu'⟩) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) ∧
          (∀ (y : Nat) (hy : y < mY), v = .inr ⟨y, hy⟩ →
            ∀ (x_prev kdp : Nat), x_base ≤ x_prev → x_prev < d1N →
            (∀ u : Nat, u + s_base < mX →
              ∃ hu' : u + (x_prev - x_base) < mX, X ⟨u, by omega⟩ = X ⟨u + (x_prev - x_base), hu'⟩) →
            q0 < kdp → kdp < j + s - x_prev → y = x_prev + kdp →
            FullMatchCross X Y (-(kdp : Int)) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) := by
        intro v hr
        induction hr with
        | shell u _ hdist =>
          refine ⟨fun x hx hu hxb hx_lt _ => ?_,
                  fun y hy hu x_prev kdp hxp_ge hxp_lt hx_match hkdp_gt hkdp_lt hy_eq hfc_neg => ?_⟩
          · subst hu
            dsimp [vslotDist2, slotDist] at hdist
            exfalso
            have hrem_dstar : 2 * dstar + 1 ≤ mX - d₂.toNat := hrem2
            have hx_gt_dst : dstar < x := by dsimp only [x_base] at hdst_lt hxb; omega
            have hx_lt_d1' : x < d₁.toNat := by dsimp only [d1N] at hx_lt; exact hx_lt
            omega
          · subst hu
            dsimp [vslotDist2, slotDist] at hdist
            have hmy_le : mY + (j + s - x_prev) ≤ mX + kdp := by
              dsimp only [x_base, s_base] at hxp_ge hsΔ ⊢; omega
            have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
              hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
            have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
              dsimp only [s_base, x_base]; omega
            rw [hxp_eq] at hpair_xs
            have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
            have hxs_d2 : j + s - x_prev < d₂.toNat := by
              dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
            have hx_lt_d1 : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
            have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
            exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
              hxs_d2 hsb_d2 hpair_xs hkdp_gt hfc_neg hmy_le hx_lt_d1 hge_d2 (by omega)
              (by omega) (Or.inr ⟨hx_col_of _ hxp_ge hx_match, hjs_st_of (by omega) _⟩)⟩)
        | step u v _ hedge _ ih =>
          refine ⟨fun x hx hv hxb hx_lt hx_match => ?_,
                  fun y hy hv x_prev kdp hxp_ge hxp_lt hx_match hkdp_gt hkdp_lt hy_eq hfc_neg => ?_⟩
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨x₁, x₂, p, hp0, hfm, hrel, hpair⟩
              have hpb := hp_bnd p hp0 hfm
              have hx1_lt := x₁.isLt
              have hx2_lt := x₂.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
              · have hx2 : x = x₂.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                exfalso; dsimp only [d2N, d1N] at hpb hx_lt ⊢; omega
              · have hx1 : x = x₁.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                  hxb (by dsimp only [s_base, x_base] at hsΔ hxb ⊢; omega)
                have hxp_eq : s_base - (x - x_base) = j + s - x := by
                  dsimp only [s_base, x_base]; omega
                rw [hxp_eq] at hpair_xs
                have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                have hxs_d2 : j + s - x < d₂.toNat := by
                  dsimp only [s_base, x_base, d2N] at hxb hsΔ ⊢; omega
                have hp_gt : d₂.toNat < p := by omega
                have hx_lt_d1 : x < d₁.toNat := by dsimp only [d1N] at hx_lt; exact hx_lt
                have hge_d2 : d₂.toNat ≤ x + (j + s - x) := by omega
                exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmX_shift hmYX hd1_M hd12 hd1star.1 hfc2
                  hxs_d2 hsb_d2 hpair_xs hp_gt hfm hx_lt_d1 hge_d2 (by omega)
                  (by omega) (Or.inr ⟨hx_col_of _ hxb hx_match, hjs_st_of (by omega) _⟩)⟩)
            · rcases hY with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · exact absurd (hv.symm.trans hveq) (by simp)
              · have hx_eq : x = i'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hj'_lt := j'.isLt
                by_cases hdp_neg : dp < 0
                · have hkdp_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc
                  let kdp := (-dp).toNat
                  have hkdp_def : dp = -(kdp : Int) := by dsimp [kdp]; omega
                  rw [hkdp_def] at hfc
                  by_cases hy_lt_end : j'.val < j + s
                  · exact ih.2 j'.val hj'_lt hueq x kdp hxb hx_lt hx_match
                      hkdp_gt (by dsimp only [kdp] at *; omega) (by dsimp only [kdp] at *; omega) hfc
                  · have hmy_le : mY + (j + s - x) ≤ mX + kdp := by
                      dsimp only [kdp] at *; omega
                    have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                      hxb (by dsimp only [s_base, x_base] at hsΔ hxb ⊢; omega)
                    have hxp_eq : s_base - (x - x_base) = j + s - x := by
                      dsimp only [s_base, x_base]; omega
                    rw [hxp_eq] at hpair_xs
                    have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                    have hxs_d2 : j + s - x < d₂.toNat := by
                      dsimp only [s_base, x_base, d2N] at hxb hsΔ ⊢; omega
                    have hx_lt_d1 : x < d₁.toNat := by dsimp only [d1N] at hx_lt; exact hx_lt
                    have hge_d2 : d₂.toNat ≤ x + (j + s - x) := by omega
                    exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                      hxs_d2 hsb_d2 hpair_xs hkdp_gt hfc hmy_le hx_lt_d1 hge_d2 (by omega)
                      (by dsimp only [kdp] at *; omega)
                      (Or.inr ⟨hx_col_of _ hxb hx_match, hjs_st_of (by omega) _⟩)⟩)
                · by_cases hdp_mid : dp ≤ (mX : Int) - mY
                  · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hdp_mid)
                  · by_cases hdp_lt1 : dp < d₁
                    · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
                    · exfalso; dsimp only [d1N] at hx_lt ⊢; omega
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hY with ⟨j₁', j₂', p, hp0, hfm, hrel, hpair⟩
              have hpb := hpY_bnd p hp0 hfm
              have hj1'_lt := j₁'.isLt
              have hj2'_lt := j₂'.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨hueq, hveq⟩
              · have hy2 : y = j₂'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                  hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                  dsimp only [s_base, x_base]; omega
                rw [hxp_eq] at hpair_xs
                have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                have hxs_d2 : j + s - x_prev < d₂.toNat := by
                  dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                by_cases hmY_le : mY + (j + s - x_prev) ≤ mX + kdp
                · have hx_lt_d1 : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
                  exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                    hxs_d2 hsb_d2 hpair_xs hkdp_gt hfc_neg hmY_le hx_lt_d1 hge_d2 (by omega)
                    (by omega) (Or.inr ⟨hx_col_of _ hxp_ge hx_match, hjs_st_of (by omega) _⟩)⟩)
                · have hp_bnd' : mY - (mX - d₂.toNat) ≤ p := hpb
                  have hneg_gap : mX + kdp - (j + s - x_prev) < mY := by omega
                  exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hfc2
                    hxs_d2 hsb_d2 hpair_xs hkdp_lt hfc_neg hp_bnd' hfm hneg_gap hge_d2 (by omega)
                    (by omega) (by omega) (Or.inr ⟨hx_col_of _ hxp_ge hx_match, hjs_st_of (by omega) _⟩)⟩)
              · have hy1 : y = j₁'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hfc_kp : FullMatchCross X Y (-((kdp + p : Nat) : Int)) := by
                  refine ⟨fun _ => by omega, fun i hi j' hj' hij => ?_⟩
                  have hfm_eq := hfm (i + kdp) (by omega)
                  have hidx : (⟨i + kdp + p, by omega⟩ : Fin mY) = ⟨j', hj'⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at hfm_eq
                  exact (hfc_neg.2 i hi (i + kdp) (by omega) (by omega)).trans hfm_eq
                by_cases h_ge : j + s - x_prev ≤ kdp + p
                · have hmy_le : mY + (j + s - x_prev) ≤ mX + (kdp + p) := by omega
                  have hsb_d2 : s_base < d₂.toNat := by dsimp [s_base, d2N] at hsΔ ⊢; omega
                  have hxs_d2 : j + s - x_prev < d₂.toNat := by
                    dsimp [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                  have hq0_kp : d₂.toNat - d₁.toNat < kdp + p := by
                    dsimp [q0, d1N, d2N] at hkdp_gt ⊢; omega
                  have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                  have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                    hxp_ge (by dsimp only [s_base, x_base] at hxp_ge hsΔ ⊢; omega)
                  have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                    dsimp only [s_base, x_base]; omega
                  rw [hxp_eq] at hpair_xs
                  exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                    hxs_d2 hsb_d2 hpair_xs hq0_kp hfc_kp hmy_le hxp_lt hge_d2 (by omega)
                    (by omega) (Or.inr ⟨hx_col_of _ hxp_ge hx_match, hjs_st_of (by omega) _⟩)⟩)
                · exact ih.2 j₂'.val hj2'_lt hueq x_prev (kdp + p) hxp_ge hxp_lt hx_match
                    (by omega) (by omega) (by omega) hfc_kp
            · rcases hC with ⟨i', j', dp2, hfc2', hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · have hy_eq_j' : y = j'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hi'_lt := i'.isLt
                by_cases hdp_neg : dp2 < 0
                · have hkdp2_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc2'
                  let kdp2 := (-dp2).toNat
                  have hkdp2_def : dp2 = -(kdp2 : Int) := by dsimp [kdp2]; omega
                  rw [hkdp2_def] at hfc2'
                  have hi_val : i'.val + kdp2 = x_prev + kdp := by dsimp [kdp2] at *; omega
                  by_cases hmY_le : mY + (j + s - x_prev) ≤ mX + kdp
                  · have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                      hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                    have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                      dsimp only [s_base, x_base]; omega
                    rw [hxp_eq] at hpair_xs
                    have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                    have hxs_d2 : j + s - x_prev < d₂.toNat := by
                      dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                    have hx_lt_d1 : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
                    have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                    exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                      hxs_d2 hsb_d2 hpair_xs hkdp_gt hfc_neg hmY_le hx_lt_d1 hge_d2 (by omega)
                      (by omega) (Or.inr ⟨hx_col_of _ hxp_ge hx_match, hjs_st_of (by omega) _⟩)⟩)
                  · by_cases hi_ge_d1 : d1N ≤ i'.val
                    · have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                        hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                      have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                        dsimp only [s_base, x_base]; omega
                      rw [hxp_eq] at hpair_xs
                      have hfmY2 := r3_fmY_of_neg_cross hmYX (by omega) hd1star.1 (kdp := kdp2)
                        (by omega) hfc2'
                      have hpbY2 := hpY_bnd (d1N + kdp2) (by dsimp [d1N]; omega) hfmY2
                      have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                      have hxs_d2 : j + s - x_prev < d₂.toNat := by
                        dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                      have hp_bnd' : mY - (mX - d₂.toNat) ≤ d1N + kdp2 := hpbY2
                      have hneg_gap : mX + kdp - (j + s - x_prev) < mY := by omega
                      have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                      exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hfc2
                        hxs_d2 hsb_d2 hpair_xs hkdp_lt hfc_neg hp_bnd' hfmY2 hneg_gap hge_d2 (by omega)
                        (by omega) (by dsimp only [d1N] at hi_ge_d1 ⊢; omega)
                        (Or.inr ⟨hx_col_of _ hxp_ge hx_match, hjs_st_of (by omega) _⟩)⟩)
                    · have hi_lt_d1 : i'.val < d1N := by omega
                      by_cases hxb_le : x_base ≤ i'.val
                      · refine ih.1 i'.val hi'_lt hueq hxb_le hi_lt_d1 (fun u hu_sb => ?_)
                        rcases hx_match u hu_sb with ⟨hu', hmu⟩
                        have hu'_lt : u + (x_prev - x_base) + kdp < mY := by
                          dsimp only [s_base, x_base] at hu_sb ⊢; omega
                        have hu''_lt : u + (i'.val - x_base) < mX := by omega
                        have heq1 := hfc_neg.2 (u + (x_prev - x_base)) hu'
                          (u + (x_prev - x_base) + kdp) hu'_lt (by omega)
                        have heq2 := hfc2'.2 (u + (i'.val - x_base)) hu''_lt
                          (u + (x_prev - x_base) + kdp) hu'_lt (by omega)
                        exact ⟨hu''_lt, hmu.trans (heq1.trans heq2.symm)⟩
                      · have hi_lt_xb : i'.val < x_base := by omega
                        have hi_lt_j : i'.val < j := by dsimp only [x_base] at hi_lt_xb; omega
                        have hxp_js : x_prev < j + s := by omega
                        have hper_new := r3_X_half2_period_step hper hx_match hfc_neg hfc2'
                          hmY_le hΔ_le hi_lt_xb (by dsimp only [x_base] at hxp_ge; exact hxp_ge)
                          hxp_js hi_val
                        by_cases hd2_le : d2N ≤ s + (j - i'.val)
                        · have hsΔ_ge : d₂.toNat ≤ s + (j - i'.val) := by
                            dsimp only [d2N] at hd2_le; exact hd2_le
                          have hsΔ_lt : s + (j - i'.val) < mX := by omega
                          have hj_ge_Δ : j - i'.val ≤ j := by omega
                          exact Or.inl ⟨_, r3_blocks1_X_case2_shift_rem hmYX hd1_M hd12 hd1star.1 hfc2 hb
                            hsΔ_ge hsΔ_lt hper_new hj_ge_Δ hjs_lt hjs_ge (Or.inr ⟨hj_col, hjs_st⟩)⟩
                        · have hM' : j - (j - i'.val) < M := by
                            dsimp only [x_base] at hM hi_lt_xb; omega
                          have hdst_lt' : dstar < j - (j - i'.val) := by omega
                          have hsΔ' : s + (j - i'.val) < d2N := by omega
                          exact ih_M (j - (j - i'.val)) hM' (j - i'.val) rfl (by omega)
                            hdst_lt' (by omega) hsΔ' (Or.inr hper_new)
                · have hdp_ge0 : 0 ≤ dp2 := by omega
                  have hky_lt_mY : j + s - d₂.toNat < mY := by dsimp only [rem, d2N] at *; omega
                  have hky_st' : Y ⟨j + s - d₂.toNat, hky_lt_mY⟩ = .star := hky_st
                  have hxs_lt : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
                  have hkdp_lt' : kdp < j + s - x_prev := hkdp_lt
                  have hxp_ge' : j - Δ₀ ≤ x_prev := hxp_ge
                  have hsΔ' : s + Δ₀ < d₂.toNat := by dsimp only [d2N] at hsΔ; exact hsΔ
                  have hkdp_gt' : d₂.toNat - d₁.toNat < kdp := hkdp_gt
                  exact r3_X_half2_reach_dp2_ge0 hmYX hd1_M hd12 hfc2 hinv.hstarY
                    hno_mid hno_lt hno_bet hd1star hp_bnd hb hper hjs_ge hjs_lt hsΔ'
                    hky_lt_mY hky_st' hxp_ge' hxs_lt hΔ_le hx_match hkdp_gt' hkdp_lt'
                    (i' := i') (j' := j') hfc_neg hfc2' hrel (hy_eq_j'.symm.trans hy_eq)
                    hdp_ge0 (hx_col_of _ hxp_ge hx_match) hjs_st
              · exact absurd (hv.symm.trans hveq) (by simp)
      exact (hP (.inl ⟨x_base, by omega⟩) hreach).1 x_base (by omega) rfl (Nat.le_refl x_base)
        hxb_lt (fun u hu_sb => ⟨by omega, congrArg X (Fin.ext (by dsimp; omega))⟩)
  exact hcore j 0 rfl (Nat.zero_le j) (by omega) (by omega) hs_lt (Or.inl rfl)

private theorem r3_blocks1_X_case2_half2_star {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} {s : Nat} (hb : Blocks1 X c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hs_lt : s < d₂.toNat)
    {j : Nat} (hj_lt : j < d₁.toNat) (hjs_ge : d₂.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hj_st : X ⟨j, by omega⟩ = .star) (hjs_col : X ⟨j + s, hjs_lt⟩ = .col c) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd2star' : StarCrossShift X Y d₂ := hd2star
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, _, hj2st⟩
  have hi2_lt := i₂.isLt
  have hj2_lt := j₂.isLt
  have hd2_lt : d2N < mX := by dsimp [d2N]; omega
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hj2_rem : j₂.val < rem := by dsimp [rem, d2N] at *; omega
  have hcore : ∀ (M Δ₀ : Nat), M = j - Δ₀ →
      Δ₀ ≤ j → j - Δ₀ < d1N → s + Δ₀ < d2N →
      (Δ₀ = 0 ∨ ∀ (i : Nat) (_hi : i + (s + Δ₀) < mX),
        X ⟨i, by omega⟩ = X ⟨i + Δ₀, by omega⟩) →
      Blocks2 (r3X' q0 X) (r3Y' q0 Y) c := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih_M =>
      intro Δ₀ hM hΔ_le hxb_lt hsΔ hper
      let x_base := j - Δ₀
      let s_base := s + Δ₀
      have hxb_st : X ⟨x_base, by omega⟩ = .star := by
        rcases hper with rfl | hp'
        · exact hj_st
        · have hp := hp' x_base (by dsimp [x_base, s_base]; omega)
          have hidx : (⟨x_base + Δ₀, by dsimp [x_base]; omega⟩ : Fin mX) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp [x_base]; omega)
          rw [hidx] at hp; rw [hp]; exact hj_st
      have hx_st_of : ∀ {x : Nat} (hx : x < mX), x_base ≤ x →
          (∀ u : Nat, u + s_base < mX →
            ∃ hu' : u + (x - x_base) < mX, X ⟨u, by omega⟩ = X ⟨u + (x - x_base), hu'⟩) →
          X ⟨x, hx⟩ = .star := by
        intro x hx _hxb' hxm'
        rcases hxm' x_base (by dsimp [x_base, s_base]; omega) with ⟨hu', hmu⟩
        have hidx : (⟨x_base + (x - x_base), hu'⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx, ← hmu]; exact hxb_st
      have hjs_col_of : ∀ {x : Nat} (_hx_le : x ≤ j + s) (hx : x + (j + s - x) < mX),
          X ⟨x + (j + s - x), hx⟩ = .col c := by
        intro x _hx_le hx
        have hidx : (⟨x + (j + s - x), hx⟩ : Fin mX) = ⟨j + s, hjs_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hjs_col
      have hsc := hinv.hsconn (.inr j₂) (.inl ⟨x_base, by omega⟩) hj2st hxb_st
      have hP : ∀ v : VSlot mX mY, StarConn X Y (.inr j₂) v →
          (∀ (x : Nat) (hx : x < mX), v = .inl ⟨x, hx⟩ →
            x_base ≤ x → x < d1N →
            (∀ u : Nat, u + s_base < mX →
              ∃ hu' : u + (x - x_base) < mX, X ⟨u, by omega⟩ = X ⟨u + (x - x_base), hu'⟩) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) ∧
          (∀ (y : Nat) (hy : y < mY), v = .inr ⟨y, hy⟩ →
            Y ⟨y, hy⟩ = .star →
            ∀ (x_prev kdp : Nat), x_base ≤ x_prev → x_prev < d1N →
            (∀ u : Nat, u + s_base < mX →
              ∃ hu' : u + (x_prev - x_base) < mX, X ⟨u, by omega⟩ = X ⟨u + (x_prev - x_base), hu'⟩) →
            q0 < kdp → kdp < j + s - x_prev → y = x_prev + kdp →
            FullMatchCross X Y (-(kdp : Int)) →
            Blocks2 (r3X' q0 X) (r3Y' q0 Y) c) := by
        intro v hst
        induction hst with
        | refl =>
          refine ⟨fun _ _ hu _ _ _ => absurd hu (by simp),
                  fun y hy hu _ x_prev kdp hxp_ge hxp_lt hx_match hkdp_gt hkdp_lt hy_eq hfc_neg => ?_⟩
          have hy_eq2 : y = j₂.val := congrArg Fin.val (Sum.inr.inj hu.symm)
          let p2 := (d₂ - (-(kdp : Int))).toNat
          have hp2_def : p2 = d2N + kdp := by dsimp [p2, d2N]; omega
          have hfm : FullMatch1 X p2 := r3_fmX_of_neg_cross hmYX
            (by omega : (mX : Int) - mY < d₂) (by omega) hfc2 hfc_neg
          have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
          have hxs_d2 : j + s - x_prev < d₂.toNat := by
            dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
          have hp2_gt : d₂.toNat < p2 := by dsimp only [d2N, q0] at hkdp_gt hp2_def ⊢; omega
          have hx_lt_d1 : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
          have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
          have hxs_mX : x_prev + (j + s - x_prev) < mX := by omega
          have hxp2_lt : x_prev + p2 < mX := by dsimp only [d2N] at hi2_lt hij2 hp2_def ⊢; omega
          have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
            hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
          have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
            dsimp only [s_base, x_base]; omega
          rw [hxp_eq] at hpair_xs
          exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmX_shift hmYX hd1_M hd12 hd1star.1 hfc2
            hxs_d2 hsb_d2 hpair_xs hp2_gt hfm hx_lt_d1 hge_d2 hxs_mX
            hxp2_lt (Or.inl ⟨hx_st_of _ hxp_ge hx_match, hjs_col_of (by omega) _⟩)⟩)
        | step _ hedge _ ih =>
          refine ⟨fun x hx hv hxb hx_lt hx_match => ?_,
                  fun y hy hv hy_st x_prev kdp hxp_ge hxp_lt hx_match hkdp_gt hkdp_lt hy_eq hfc_neg => ?_⟩
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨x₁, x₂, p, hp0, hfm, hrel, hpair⟩
              have hpb := hp_bnd p hp0 hfm
              have hx1_lt := x₁.isLt
              have hx2_lt := x₂.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
              · have hx2 : x = x₂.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                exfalso; dsimp only [d2N, d1N] at hpb hx_lt ⊢; omega
              · have hx1 : x = x₁.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                  hxb (by dsimp only [s_base, x_base] at hsΔ hxb ⊢; omega)
                have hxp_eq : s_base - (x - x_base) = j + s - x := by
                  dsimp only [s_base, x_base]; omega
                rw [hxp_eq] at hpair_xs
                have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                have hxs_d2 : j + s - x < d₂.toNat := by
                  dsimp only [s_base, x_base, d2N] at hxb hsΔ ⊢; omega
                have hp_gt : d₂.toNat < p := by omega
                have hx_lt_d1 : x < d₁.toNat := by dsimp only [d1N] at hx_lt; exact hx_lt
                have hge_d2 : d₂.toNat ≤ x + (j + s - x) := by omega
                exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmX_shift hmYX hd1_M hd12 hd1star.1 hfc2
                  hxs_d2 hsb_d2 hpair_xs hp_gt hfm hx_lt_d1 hge_d2 (by omega)
                  (by omega) (Or.inl ⟨hx_st_of _ hxb hx_match, hjs_col_of (by omega) _⟩)⟩)
            · rcases hY with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hC with ⟨i', j', dp, hfc, hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · exact absurd (hv.symm.trans hveq) (by simp)
              · have hx_eq : x = i'.val := congrArg Fin.val (Sum.inl.inj (hv.symm.trans hveq))
                have hj'_lt := j'.isLt
                by_cases hdp_neg : dp < 0
                · have hkdp_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc
                  let kdp := (-dp).toNat
                  have hkdp_def : dp = -(kdp : Int) := by dsimp [kdp]; omega
                  rw [hkdp_def] at hfc
                  have hj'_st : Y ⟨j'.val, hj'_lt⟩ = .star := by
                    rw [← hfc.2 x hx j'.val hj'_lt (by dsimp [kdp] at *; omega)]
                    exact hx_st_of _ hxb hx_match
                  by_cases hy_lt_end : j'.val < j + s
                  · exact ih.2 j'.val hj'_lt hueq hj'_st x kdp hxb hx_lt hx_match
                      hkdp_gt (by dsimp only [kdp] at *; omega) (by dsimp only [kdp] at *; omega) hfc
                  · have hmy_le : mY + (j + s - x) ≤ mX + kdp := by
                      dsimp only [kdp] at *; omega
                    have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                      hxb (by dsimp only [s_base, x_base] at hsΔ hxb ⊢; omega)
                    have hxp_eq : s_base - (x - x_base) = j + s - x := by
                      dsimp only [s_base, x_base]; omega
                    rw [hxp_eq] at hpair_xs
                    have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                    have hxs_d2 : j + s - x < d₂.toNat := by
                      dsimp only [s_base, x_base, d2N] at hxb hsΔ ⊢; omega
                    have hkdp_gt' : d₂.toNat - d₁.toNat < kdp := hkdp_gt
                    have hx_lt_d1 : x < d₁.toNat := by dsimp only [d1N] at hx_lt; exact hx_lt
                    have hge_d2 : d₂.toNat ≤ x + (j + s - x) := by omega
                    exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                      hxs_d2 hsb_d2 hpair_xs hkdp_gt' hfc hmy_le hx_lt_d1 hge_d2 (by omega)
                      (by dsimp only [kdp] at *; omega)
                      (Or.inl ⟨hx_st_of _ hxb hx_match, hjs_col_of (by omega) _⟩)⟩)
                · by_cases hdp_mid : dp ≤ (mX : Int) - mY
                  · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hdp_mid)
                  · by_cases hdp_lt1 : dp < d₁
                    · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
                    · exfalso; dsimp only [d1N] at *; omega
          · rcases hedge with hX | hY | hC
            · rcases hX with ⟨_, _, _, _, _, _, hpair⟩
              rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd (hv.symm.trans hveq) (by simp)
            · rcases hY with ⟨j₁', j₂', p, hp0, hfm, hrel, hpair⟩
              have hpb := hpY_bnd p hp0 hfm
              have hj1'_lt := j₁'.isLt
              have hj2'_lt := j₂'.isLt
              rcases hpair with ⟨_, hveq⟩ | ⟨hueq, hveq⟩
              · have hy2 : y = j₂'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                  hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                  dsimp only [s_base, x_base]; omega
                rw [hxp_eq] at hpair_xs
                have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                have hxs_d2 : j + s - x_prev < d₂.toNat := by
                  dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                by_cases hmY_le : mY + (j + s - x_prev) ≤ mX + kdp
                · have hkdp_gt' : d₂.toNat - d₁.toNat < kdp := by
                    dsimp only [q0, d1N, d2N] at hkdp_gt; exact hkdp_gt
                  have hx_lt_d1 : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
                  exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                    hxs_d2 hsb_d2 hpair_xs hkdp_gt' hfc_neg hmY_le hx_lt_d1 hge_d2 (by omega)
                    (by omega) (Or.inl ⟨hx_st_of _ hxp_ge hx_match, hjs_col_of (by omega) _⟩)⟩)
                · have hp_bnd' : mY - (mX - d₂.toNat) ≤ p := hpb
                  have hneg_gap : mX + kdp - (j + s - x_prev) < mY := by omega
                  exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hfc2
                    hxs_d2 hsb_d2 hpair_xs hkdp_lt hfc_neg hp_bnd' hfm hneg_gap hge_d2 (by omega)
                    (by omega) (by omega) (Or.inl ⟨hx_st_of _ hxp_ge hx_match, hjs_col_of (by omega) _⟩)⟩)
              · have hy1 : y = j₁'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hfc_kp : FullMatchCross X Y (-((kdp + p : Nat) : Int)) := by
                  refine ⟨fun _ => by omega, fun i hi j' hj' hij => ?_⟩
                  have hfm_eq := hfm (i + kdp) (by omega)
                  have hidx : (⟨i + kdp + p, by omega⟩ : Fin mY) = ⟨j', hj'⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at hfm_eq
                  exact (hfc_neg.2 i hi (i + kdp) (by omega) (by omega)).trans hfm_eq
                have hj2'_st : Y ⟨j₂'.val, hj2'_lt⟩ = .star := by
                  have hfm_y := hfm y (by omega)
                  have hidx : (⟨y + p, by omega⟩ : Fin mY) = ⟨j₂'.val, hj2'_lt⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at hfm_y
                  exact hfm_y.symm.trans hy_st
                by_cases h_ge : j + s - x_prev ≤ kdp + p
                · have hmy_le : mY + (j + s - x_prev) ≤ mX + (kdp + p) := by omega
                  have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                  have hxs_d2 : j + s - x_prev < d₂.toNat := by
                    dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                  have hq0_kp : d₂.toNat - d₁.toNat < kdp + p := by
                    dsimp only [q0, d1N, d2N] at hkdp_gt ⊢; omega
                  have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                  have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                    hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                  have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                    dsimp only [s_base, x_base]; omega
                  rw [hxp_eq] at hpair_xs
                  exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                    hxs_d2 hsb_d2 hpair_xs hq0_kp hfc_kp hmy_le hxp_lt hge_d2 (by omega)
                    (by omega) (Or.inl ⟨hx_st_of _ hxp_ge hx_match, hjs_col_of (by omega) _⟩)⟩)
                · exact ih.2 j₂'.val hj2'_lt hueq hj2'_st x_prev (kdp + p) hxp_ge hxp_lt hx_match
                    (by omega) (by omega) (by omega) hfc_kp
            · rcases hC with ⟨i', j', dp2, hfc2', hrel, hpair⟩
              rcases hpair with ⟨hueq, hveq⟩ | ⟨hueq, hveq⟩
              · have hy_eq_j' : y = j'.val := congrArg Fin.val (Sum.inr.inj (hv.symm.trans hveq))
                have hi'_lt := i'.isLt
                by_cases hdp_neg : dp2 < 0
                · have hkdp2_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc2'
                  let kdp2 := (-dp2).toNat
                  have hkdp2_def : dp2 = -(kdp2 : Int) := by dsimp [kdp2]; omega
                  rw [hkdp2_def] at hfc2'
                  have hi_val : i'.val + kdp2 = x_prev + kdp := by dsimp [kdp2] at *; omega
                  by_cases hmY_le : mY + (j + s - x_prev) ≤ mX + kdp
                  · have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                      hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                    have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                      dsimp only [s_base, x_base]; omega
                    rw [hxp_eq] at hpair_xs
                    have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                    have hxs_d2 : j + s - x_prev < d₂.toNat := by
                      dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                    have hkdp_gt' : d₂.toNat - d₁.toNat < kdp := hkdp_gt
                    have hx_lt_d1 : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
                    have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                    exact Or.inr (Or.inl ⟨_, r3_blocks1_X_case2_fmc_ge_shift hmYX hd1_M hd12 hd1star.1 hfc2
                      hxs_d2 hsb_d2 hpair_xs hkdp_gt' hfc_neg hmY_le hx_lt_d1 hge_d2 (by omega)
                      (by omega) (Or.inl ⟨hx_st_of _ hxp_ge hx_match, hjs_col_of (by omega) _⟩)⟩)
                  · by_cases hi_ge_d1 : d1N ≤ i'.val
                    · have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                        hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                      have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                        dsimp only [s_base, x_base]; omega
                      rw [hxp_eq] at hpair_xs
                      have hfmY2 := r3_fmY_of_neg_cross hmYX (by omega) hd1star.1 (kdp := kdp2)
                        (by omega) hfc2'
                      have hpbY2 := hpY_bnd (d1N + kdp2) (by dsimp [d1N]; omega) hfmY2
                      have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                      have hxs_d2 : j + s - x_prev < d₂.toNat := by
                        dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                      have hp_bnd' : mY - (mX - d₂.toNat) ≤ d1N + kdp2 := hpbY2
                      have hneg_gap : mX + kdp - (j + s - x_prev) < mY := by omega
                      have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                      exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmY_shift hmYX hd1_M hd12 hd1star.1 hfc2
                        hxs_d2 hsb_d2 hpair_xs hkdp_lt hfc_neg hp_bnd' hfmY2 hneg_gap hge_d2 (by omega)
                        (by omega) (by dsimp only [d1N] at hi_ge_d1 ⊢; omega)
                        (Or.inl ⟨hx_st_of _ hxp_ge hx_match, hjs_col_of (by omega) _⟩)⟩)
                    · have hi_lt_d1 : i'.val < d1N := by omega
                      by_cases hxb_le : x_base ≤ i'.val
                      · refine ih.1 i'.val hi'_lt hueq hxb_le hi_lt_d1 (fun u hu_sb => ?_)
                        rcases hx_match u hu_sb with ⟨hu', hmu⟩
                        have hu'_lt : u + (x_prev - x_base) + kdp < mY := by
                          dsimp only [s_base, x_base] at hu_sb ⊢; omega
                        have hu''_lt : u + (i'.val - x_base) < mX := by omega
                        have heq1 := hfc_neg.2 (u + (x_prev - x_base)) hu'
                          (u + (x_prev - x_base) + kdp) hu'_lt (by omega)
                        have heq2 := hfc2'.2 (u + (i'.val - x_base)) hu''_lt
                          (u + (x_prev - x_base) + kdp) hu'_lt (by omega)
                        exact ⟨hu''_lt, hmu.trans (heq1.trans heq2.symm)⟩
                      · have hi_lt_xb : i'.val < x_base := by omega
                        have hi_lt_j : i'.val < j := by dsimp only [x_base] at hi_lt_xb; omega
                        have hxp_js : x_prev < j + s := by omega
                        have hper_new := r3_X_half2_period_step hper hx_match hfc_neg hfc2'
                          hmY_le hΔ_le hi_lt_xb (by dsimp only [x_base] at hxp_ge; exact hxp_ge)
                          hxp_js hi_val
                        by_cases hd2_le : d2N ≤ s + (j - i'.val)
                        · have hsΔ_ge : d₂.toNat ≤ s + (j - i'.val) := by
                            dsimp only [d2N] at hd2_le; exact hd2_le
                          have hsΔ_lt : s + (j - i'.val) < mX := by omega
                          have hj_ge_Δ : j - i'.val ≤ j := by omega
                          exact Or.inl ⟨_, r3_blocks1_X_case2_shift_rem hmYX hd1_M hd12 hd1star.1 hfc2 hb
                            hsΔ_ge hsΔ_lt hper_new hj_ge_Δ hjs_lt hjs_ge (Or.inl ⟨hj_st, hjs_col⟩)⟩
                        · have hM' : j - (j - i'.val) < M := by
                            dsimp only [x_base] at hM hi_lt_xb; omega
                          have hsΔ' : s + (j - i'.val) < d2N := by omega
                          exact ih_M (j - (j - i'.val)) hM' (j - i'.val) rfl (by omega)
                            (by omega) hsΔ' (Or.inr hper_new)
                · have hdp_ge0 : 0 ≤ dp2 := by omega
                  by_cases hdp_mid : dp2 ≤ (mX : Int) - mY
                  · exact absurd hfc2' (r3_no_cross_mid hinv.hstarY hno_mid hdp_ge0 hdp_mid)
                  · by_cases hdp_lt1 : dp2 < d₁
                    · exact absurd hfc2' (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
                    · by_cases hdp_bet : d₁ < dp2 ∧ dp2 < d₂
                      · have hi'_st : X i' = .star := by
                          rw [hfc2'.2 i'.val hi'_lt y hy (by omega)]
                          exact hy_st
                        exact absurd ⟨hfc2', i', ⟨y, hy⟩, by dsimp; omega, hi'_st, hy_st⟩
                          (hno_bet dp2 hdp_bet.1 hdp_bet.2)
                      · let p2 := (dp2 - (-(kdp : Int))).toNat
                        have hp2_def : p2 = dp2.toNat + kdp := by omega
                        have hfm : FullMatch1 X p2 := r3_fmX_of_neg_cross hmYX
                          (by omega : (mX : Int) - mY < dp2) (by omega) hfc2' hfc_neg
                        have hpb := hp_bnd p2 (by omega) hfm
                        have hpair_xs := r3_X_half2_match_end hb (by omega) hper hx_match
                          hxp_ge (by dsimp only [s_base, x_base] at hsΔ hxp_ge ⊢; omega)
                        have hxp_eq : s_base - (x_prev - x_base) = j + s - x_prev := by
                          dsimp only [s_base, x_base]; omega
                        rw [hxp_eq] at hpair_xs
                        have hsb_d2 : s_base < d₂.toNat := by dsimp only [s_base, d2N] at hsΔ ⊢; omega
                        have hxs_d2 : j + s - x_prev < d₂.toNat := by
                          dsimp only [s_base, x_base, d2N] at hxp_ge hsΔ ⊢; omega
                        have hp2_gt : d₂.toNat < p2 := by have : d₂ < (p2 : Int) := hpb; omega
                        have hx_lt_d1 : x_prev < d₁.toNat := by dsimp only [d1N] at hxp_lt; exact hxp_lt
                        have hge_d2 : d₂.toNat ≤ x_prev + (j + s - x_prev) := by omega
                        have hxs_mX : x_prev + (j + s - x_prev) < mX := by omega
                        have hxp2_lt : x_prev + p2 < mX := by omega
                        exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case2_fmX_shift hmYX hd1_M hd12 hd1star.1 hfc2
                          hxs_d2 hsb_d2 hpair_xs hp2_gt hfm hx_lt_d1 hge_d2 hxs_mX
                          hxp2_lt (Or.inl ⟨hx_st_of _ hxp_ge hx_match, hjs_col_of (by omega) _⟩)⟩)
              · exact absurd (hv.symm.trans hveq) (by simp)
      exact (hP (.inl ⟨x_base, by omega⟩) hsc).1 x_base (by omega) rfl (Nat.le_refl x_base)
        hxb_lt (fun u hu_sb => ⟨by omega, congrArg X (Fin.ext (by dsimp; omega))⟩)
  exact hcore j 0 rfl (Nat.zero_le j) (by omega) hs_lt (Or.inl rfl)

private theorem r3_blocks1_X_case2_half2 {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 X c s)
    (hs_gt : d₂.toNat - d₁.toNat < s) (hs_lt : s < d₂.toNat)
    {j : Nat} (hj_lt : j < d₁.toNat) (hjs_ge : d₂.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hjw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hjs_lt⟩ = .col c) ∨
           (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hjs_lt⟩ = .star)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  rcases hjw with ⟨hj_st, hjs_col⟩ | ⟨hj_col, hjs_st⟩
  · exact r3_blocks1_X_case2_half2_star hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hb hs_gt hs_lt hj_lt hjs_ge hjs_lt hj_st hjs_col
  · exact r3_blocks1_X_case2_half2_reach hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hb hs_gt hs_lt hj_lt hjs_ge hjs_lt hj_col hjs_st

theorem r3_sim_blocks1_X_reduce {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hb : Blocks1 X c s) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  rcases r3_sim_blocks1_X_direct hmYX hd1_M hd12 hd1star hd2star hb with
    hdone | ⟨hs_lt, j, hj, hjs_mX, hj_d2, hjw⟩
  · exact hdone
  · have hd2_lt : d2N < mX := by
      rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; dsimp [d2N]; omega
    have hd1_pos : 0 < d1N := by dsimp [d1N]; omega
    have hj_lt_mX : j < mX := by omega
    have hj_val : pairAt X Y (.inl ⟨j, hj_lt_mX⟩) = .star ∨
        pairAt X Y (.inl ⟨j, hj_lt_mX⟩) = .col c := by
      rcases hjw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hng1 := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hj_val
    dsimp [R3InGap] at hng1
    have hj_lt_mq : j < mX - q0 := by dsimp [d1N, d2N, q0] at *; omega
    have hjs_val : pairAt X Y (.inl ⟨j + s, hj⟩) = .star ∨
        pairAt X Y (.inl ⟨j + s, hj⟩) = .col c := by
      rcases hjw with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    have hng2 := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hjs_val
    dsimp [R3InGap] at hng2
    have hjs_ge2 : d2N ≤ j + s := by dsimp [d1N, d2N, q0] at *; omega
    by_cases hs_lt_q0 : s < q0
    · have hres := r3_blocks1_X_lt_q0 hd1_pos (by dsimp [d1N, d2N]; omega) hd2_lt hb.1 hs_lt_q0
        (fun {i} hi_ge hi_lt => by
          have hsf := (r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hi_ge hi_lt).2
          dsimp [r3X', r4Y'] at hsf
          exact hsf)
        (fun {g} hg hg2 => by
          have hng := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
            hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc (w := .inl ⟨g, by omega⟩)
          refine ⟨fun hst => hng (Or.inl hst) ⟨hg, hg2⟩, fun hcol => hng (Or.inr hcol) ⟨hg, hg2⟩⟩)
        hb hj hj_lt_mq hjs_ge2 hjw
      rcases hres with h1 | h2
      · exact Or.inl ⟨s, h1⟩
      · exact Or.inl ⟨q0 - s, h2⟩
    · by_cases hs_eq_q0 : s = q0
      · exfalso
        have hj_ge1 : d1N ≤ j := by dsimp [d1N, d2N, q0] at *; omega
        have hjm_lt : j - d1N < mY := by dsimp [d1N, d2N, q0] at *; omega
        have h1 := hd1star.1.2 j hj_lt_mX (j - d1N) hjm_lt (by dsimp [d1N]; omega)
        have h2 := hd2star.1.2 (j + s) hj (j - d1N) hjm_lt (by dsimp [d1N, d2N, q0] at *; omega)
        have heq : X ⟨j, hj_lt_mX⟩ = X ⟨j + s, hj⟩ := h1.trans h2.symm
        rcases hjw with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [← heq, ha] at hb'; exact absurd hb' (by simp)
        · rw [← heq, ha] at hb'; exact absurd hb' (by simp)
      · have hs_gt : q0 < s := by omega
        by_cases hj_ge1 : d1N ≤ j
        · exact Or.inr (Or.inr ⟨_, r3_blocks1_X_case_mid hmYX hd1_M hd12 hd1star hd2star hb
            hs_gt hj_ge1 hj_lt_mq hjs_ge2 hj hjw⟩)
        · have hj_lt_d1 : j < d1N := by omega
          by_cases hneg : ∃ dp : Int, dp < 0 ∧ FullMatchCross X Y dp
          · exact r3_blocks1_X_case2_half2 hinv hmYX hd1_M hd12 hd1star hd2star
              hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hb hs_gt hs_lt hj_lt_d1 hjs_ge2 hj hjw
          · exact r3_blocks1_X_case2_half1 hinv hmYX hd1_M hd12 hd1star hd2star
              hno_mid hno_lt hp_bnd hneg hc hb hs_lt hj_lt_d1 hjs_ge2 hj hjw

private theorem r3_blocksCross_Csub1_step {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd_pos : 0 < delta) (hd_lt1 : delta < d₁)
    {x : Nat} (hx_lt : x < d₁.toNat) {y : Nat} (hy_rem : y < mX - d₂.toNat)
    (hrel : (x : Int) - delta = (y : Int))
    (hx_mX : x < mX)
    (hw : (X ⟨x, hx_mX⟩ = .star ∧ Y ⟨y, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .col c) ∨
      (X ⟨x, hx_mX⟩ = .col c ∧ Y ⟨y, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .star))
    {u : VSlot mX mY} (hedge : FullMatchEdge X Y u (.inl ⟨x, hx_mX⟩)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  have hd2_lt : d₂.toNat < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
  rcases hedge with hX | hY | hC
  · rcases hX with ⟨x₁, x₂, p, hp0, hfm, _hrelX, hpair⟩
    have hpb := hp_bnd p hp0 hfm
    have hx1_lt := x₁.isLt
    have hx2_lt := x₂.isLt
    rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
    · have hx2 : x = x₂.val := congrArg Fin.val (Sum.inl.inj hveq)
      exfalso; omega
    · have hx1 : x = x₁.val := congrArg Fin.val (Sum.inl.inj hveq)
      exact Or.inr (Or.inr ⟨_, r3_blocksCross_case_Csub1_fmX hmYX hd1_M hd12 hd1star.1 hd2star.1
        hbc hd_pos hd_lt1 (by omega) hfm hx_lt hy_rem (by omega) hrel hw⟩)
  · rcases hY with ⟨_, _, _, _, _, _, hpair⟩
    rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd hveq (by simp)
  · rcases hC with ⟨i', j', dp, hfc, hrelC, hpair⟩
    rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
    · exact absurd hveq (by simp)
    · have hx_eq : x = i'.val := congrArg Fin.val (Sum.inl.inj hveq)
      have hj'_lt := j'.isLt
      by_cases hdp_neg : dp < 0
      · have hkdp_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc
        let kdp := (-dp).toNat
        have hkdp_def : dp = -(kdp : Int) := by dsimp [kdp]; omega
        rw [hkdp_def] at hfc
        let d0 := delta.toNat
        let sY := kdp + d0
        have hs0 : 0 < sY := by dsimp [sY, d0]; omega
        have hj'_val : j'.val = y + sY := by dsimp [sY, d0, kdp] at *; omega
        have hbY : Blocks1 Y c sY := by
          refine ⟨hs0, by omega, ?_, ⟨y, by omega, ?_⟩⟩
          · intro u hu
            have hud0_lt : u + d0 < mX := by dsimp [sY, d0] at hu ⊢; omega
            have hbc_u := hbc.1 (u + d0) hud0_lt u (by omega) (by dsimp [d0]; omega)
            have hfc_u := hfc.2 (u + d0) hud0_lt (u + sY) hu (by dsimp [sY, d0]; omega)
            rw [← hfc_u]
            refine ⟨hbc_u.2.1, hbc_u.1, ?_⟩
            rcases hbc_u.2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl heq.symm
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
          · have hys_lt : y + sY < mY := by omega
            have hfc_w := hfc.2 x hx_mX (y + sY) hys_lt (by dsimp [sY, d0]; omega)
            rw [← hfc_w]
            rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact Or.inl ⟨h2, h1⟩
        exact r3_sim_blocks1_Y_reduce hinv hmYX hd1_M hd12 hd1star hd2star
          hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbY
      · by_cases hdp_mid : dp ≤ (mX : Int) - mY
        · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hdp_mid)
        · by_cases hdp_lt1 : dp < d₁
          · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
          · exfalso; omega

private theorem r3_blocksCross_case_Csub1 {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd_pos : 0 < delta) (hd_lt1 : delta < d₁)
    {x : Nat} (hx_lt : x < d₁.toNat) {y : Nat} (hy_rem : y < mX - d₂.toNat)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .star ∧ Y ⟨y, by omega⟩ = .col c) ∨
      (X ⟨x, by
      have hd2_lt : d₂.toNat < mX := by
        rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
      omega⟩ = .col c ∧ Y ⟨y, by omega⟩ = .star)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  have hd2_lt : d₂.toNat < mX := by
    rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; omega
  have hx_mX : x < mX := by omega
  rcases hw with ⟨hx_st, hy_col⟩ | ⟨hx_col, hy_st⟩
  · have hd2star' : StarCrossShift X Y d₂ := hd2star
    rcases hd2star' with ⟨_, _, j₂, _, _, hj2st⟩
    have hsc := hinv.hsconn (.inr j₂) (.inl ⟨x, hx_mX⟩) hj2st hx_st
    have hP : ∀ v : VSlot mX mY, StarConn X Y (.inr j₂) v →
        v = .inl ⟨x, hx_mX⟩ →
        Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
      intro v hst
      induction hst with
      | refl => intro hu; exact absurd hu (by simp)
      | step _ hedge _ _ =>
        intro hv
        subst hv
        exact r3_blocksCross_Csub1_step hinv hmYX hd1_M hd12 hd1star hd2star
          hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbc hd_pos hd_lt1 hx_lt hy_rem
          hrel hx_mX (Or.inl ⟨hx_st, hy_col⟩) hedge
    exact hP (.inl ⟨x, hx_mX⟩) hsc rfl
  · have hds := hinv.hmin.2 (.inr ⟨y, by omega⟩) hy_st
    dsimp [vslotDist2, slotDist] at hds
    have hrem2 := r3_rem_ge_two_dstar hinv.hmin (by omega) hd2star
    have hreach := r3_reach2_of_star_or_col hinv hc (w := .inl ⟨x, hx_mX⟩) (Or.inr hx_col)
    have hP : ∀ v : VSlot mX mY, Reach2 X Y dstar v →
        v = .inl ⟨x, hx_mX⟩ →
        Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
      intro v hr
      induction hr with
      | shell u _ hdist =>
        intro hu; subst hu; dsimp [vslotDist2, slotDist] at hdist; exfalso; omega
      | step _ _ _ hedge _ _ =>
        intro hv; subst hv
        exact r3_blocksCross_Csub1_step hinv hmYX hd1_M hd12 hd1star hd2star
          hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbc hd_pos hd_lt1 hx_lt hy_rem
          hrel hx_mX (Or.inr ⟨hx_col, hy_st⟩) hedge
    exact hP (.inl ⟨x, hx_mX⟩) hreach rfl

private theorem r3_blocksCross_case_Csub2_le_M {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁)
    {c : Fin q} {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd_le_M : delta ≤ (mX : Int) - mY) (hd_lt1 : delta < d₁)
    {x : Nat} (hx_ge : d₂.toNat ≤ x) (hx_lt : x < mX)
    {y : Nat} (hy_ge : mX - d₁.toNat ≤ y) (hy_lt : y < mY)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx_lt⟩ = .star ∧ Y ⟨y, hy_lt⟩ = .col c) ∨
      (X ⟨x, hx_lt⟩ = .col c ∧ Y ⟨y, hy_lt⟩ = .star)) :
    Blocks1 (r3Y' (d₂.toNat - d₁.toNat) Y) c (d₁ - delta).toNat := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  let s' := (d₁ - delta).toNat
  have hd1_pos : (0 : Int) < d₁ := by omega
  have hs0 : 0 < s' := by dsimp [s']; omega
  have hks_lt : (x - d2N) + s' < mY - q0 := by dsimp [s', d1N, d2N, q0] at *; omega
  have hs_lt : s' < mY - q0 := by omega
  refine ⟨hs0, hs_lt, ?_, ?_⟩
  · intro j' hj'
    have hj'_lt : j' < mY - q0 := by omega
    have hj'_rem : j' < rem := by dsimp [rem, s', d1N, d2N, q0] at hj' ⊢; omega
    have hj_d2 : j' + d2N < mX := by dsimp [rem] at hj'_rem; omega
    have heqL : r3Y' q0 Y ⟨j', hj'_lt⟩ = X ⟨j' + d2N, hj_d2⟩ := by
      dsimp [r3Y']
      exact (hfc1.2 (j' + d2N) hj_d2 (j' + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)).symm
    have heqR : r3Y' q0 Y ⟨j' + s', hj'⟩ = Y ⟨j' + s' + q0, by omega⟩ := rfl
    rw [heqL, heqR]
    exact hbc.1 (j' + d2N) hj_d2 (j' + s' + q0) (by omega) (by dsimp [s', d1N, d2N, q0]; omega)
  · refine ⟨x - d2N, hks_lt, ?_⟩
    have heqL : r3Y' q0 Y ⟨x - d2N, by omega⟩ = X ⟨x, hx_lt⟩ := by
      dsimp [r3Y']
      have h1 := hfc1.2 x hx_lt (x - d2N + q0) (by omega) (by dsimp [d1N, d2N, q0]; omega)
      exact h1.symm
    have heqR : r3Y' q0 Y ⟨(x - d2N) + s', hks_lt⟩ = Y ⟨y, hy_lt⟩ := by
      dsimp [r3Y']
      have hidx : (⟨(x - d2N) + s' + q0, by omega⟩ : Fin mY) = ⟨y, hy_lt⟩ :=
        Fin.ext (by dsimp [s', d1N, d2N, q0]; omega)
      rw [hidx]
    rw [heqL, heqR]
    exact hw

private theorem r3_blocksCross_Csub2_step {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd_gt_M : (mX : Int) - mY < delta) (hd_lt1 : delta < d₁)
    {x : Nat} (hx_ge : d₂.toNat ≤ x) (hx_lt : x < mX)
    {y : Nat} (hy_ge : mX - d₁.toNat ≤ y) (hy_lt : y < mY)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx_lt⟩ = .star ∧ Y ⟨y, hy_lt⟩ = .col c) ∨
      (X ⟨x, hx_lt⟩ = .col c ∧ Y ⟨y, hy_lt⟩ = .star))
    {u : VSlot mX mY} (hedge : FullMatchEdge X Y u (.inr ⟨y, hy_lt⟩)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  have hd1_pos : (0 : Int) < d₁ := by omega
  rcases hedge with hX | hY | hC
  · rcases hX with ⟨_, _, _, _, _, _, hpair⟩
    rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩ <;> exact absurd hveq (by simp)
  · rcases hY with ⟨j₁', j₂', p, hp0, hfm, _hrelY, hpair⟩
    have hpb := hpY_bnd p hp0 hfm
    have hj1'_lt := j₁'.isLt
    have hj2'_lt := j₂'.isLt
    rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
    · have hy2 : y = j₂'.val := congrArg Fin.val (Sum.inr.inj hveq)
      refine Or.inr (Or.inr ⟨delta + (p : Int) - (q0 : Int), ?_, ?_⟩)
      · intro x'' hx'' y'' hy'' hrel''
        have hxq_ge : d2N ≤ x'' + q0 := by dsimp [d1N, d2N, q0] at *; omega
        have hxq_lt : x'' + q0 < mX := by dsimp [q0] at *; omega
        have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hxq_ge hxq_lt
        have hidxX : (⟨x'' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x'', hx''⟩ :=
          Fin.ext (by dsimp [q0]; omega)
        have heqL : r3X' q0 X ⟨x'', hx''⟩ = X ⟨x'' + q0, hxq_lt⟩ := by rw [← hidxX]; exact hsf.2
        have hyp_lt : y'' + p < mY := by dsimp [d1N, d2N, q0] at hrel'' hxq_lt ⊢; omega
        have hy_rem : y'' < rem := by dsimp [rem, d2N] at *; omega
        have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hy_rem
        have heqR : r3Y' q0 Y ⟨y'', hy''⟩ = Y ⟨y'' + p, hyp_lt⟩ := by
          rw [hpf.2]; exact hfm y'' hyp_lt
        rw [heqL, heqR]
        exact hbc.1 (x'' + q0) hxq_lt (y'' + p) hyp_lt (by dsimp [d1N, d2N, q0] at hrel'' ⊢; omega)
      · have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hx_ge hx_lt
        have hyp_rem : y - p < rem := by dsimp [rem, d1N, d2N] at *; omega
        have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hd2star.1 hyp_rem
        refine ⟨x - q0, hsf.1, y - p, hpf.1, by dsimp [q0]; omega, ?_⟩
        have heqL : r3X' q0 X ⟨x - q0, hsf.1⟩ = X ⟨x, hx_lt⟩ := hsf.2
        have heqR : r3Y' q0 Y ⟨y - p, hpf.1⟩ = Y ⟨y, hy_lt⟩ := by
          rw [hpf.2]
          have hfm_y := hfm (y - p) (by omega)
          have hidx : (⟨y - p + p, by omega⟩ : Fin mY) = ⟨y, hy_lt⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx] at hfm_y
        rw [heqL, heqR]
        exact hw
    · have hy1 : y = j₁'.val := congrArg Fin.val (Sum.inr.inj hveq)
      exfalso; omega
  · rcases hC with ⟨i', j', dp, hfc, hrelC, hpair⟩
    rcases hpair with ⟨_, hveq⟩ | ⟨_, hveq⟩
    · have hy_eq : y = j'.val := congrArg Fin.val (Sum.inr.inj hveq)
      have hi'_lt := i'.isLt
      by_cases hdp_neg : dp < 0
      · have hkdp_gt := r3_fmc_neg_gt_q0 hmYX hd1_M hd12 hd1star.1 hp_bnd hdp_neg hfc
        let kdp := (-dp).toNat
        have hkdp_def : dp = -(kdp : Int) := by dsimp [kdp]; omega
        rw [hkdp_def] at hfc
        let d0 := delta.toNat
        let sX := kdp + d0
        have hs0 : 0 < sX := by dsimp [sX, d0, kdp, q0, d1N, d2N] at *; omega
        have hi'_val : i'.val + sX = x := by dsimp [sX, d0, kdp] at *; omega
        have hbX : Blocks1 X c sX := by
          refine ⟨hs0, by omega, ?_, ⟨i'.val, by omega, ?_⟩⟩
          · intro u hu
            have huk_lt : u + kdp < mY := by dsimp [sX, d0] at hu ⊢; omega
            have hfc_u := hfc.2 u (by omega) (u + kdp) huk_lt (by omega)
            have hbc_u := hbc.1 (u + sX) hu (u + kdp) huk_lt (by dsimp [sX, d0]; omega)
            rw [hfc_u]
            refine ⟨hbc_u.2.1, hbc_u.1, ?_⟩
            rcases hbc_u.2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl heq.symm
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
          · have hfc_w := hfc.2 i'.val hi'_lt y hy_lt (by omega)
            have hidx : (⟨i'.val + sX, by omega⟩ : Fin mX) = ⟨x, hx_lt⟩ := Fin.ext hi'_val
            rw [hfc_w, hidx]
            rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact Or.inl ⟨h2, h1⟩
        exact r3_sim_blocks1_X_reduce hinv hmYX hd1_M hd12 hd1star hd2star
          hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbX
      · by_cases hdp_mid : dp ≤ (mX : Int) - mY
        · exact absurd hfc (r3_no_cross_mid hinv.hstarY hno_mid (by omega) hdp_mid)
        · by_cases hdp_lt1 : dp < d₁
          · exact absurd hfc (r3_no_cross_lt_d1 hmYX hd1_M hd1star hno_lt (by omega) hdp_lt1)
          · exfalso; omega
    · exact absurd hveq (by simp)

private theorem r3_blocksCross_case_Csub2 {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) (hd_lt1 : delta < d₁)
    {x : Nat} (hx_ge : d₂.toNat ≤ x) (hx_lt : x < mX)
    {y : Nat} (hy_ge : mX - d₁.toNat ≤ y) (hy_lt : y < mY)
    (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx_lt⟩ = .star ∧ Y ⟨y, hy_lt⟩ = .col c) ∨
      (X ⟨x, hx_lt⟩ = .col c ∧ Y ⟨y, hy_lt⟩ = .star)) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  by_cases hd_le_M : delta ≤ (mX : Int) - mY
  · exact Or.inr (Or.inl ⟨_, r3_blocksCross_case_Csub2_le_M hmYX hd1_M hd12 hd1star.1
      hbc hd_le_M hd_lt1 hx_ge hx_lt hy_ge hy_lt hrel hw⟩)
  · have hd_gt_M : (mX : Int) - mY < delta := by omega
    rcases hw with ⟨hx_st, hy_col⟩ | ⟨hx_col, hy_st⟩
    · have hds := hinv.hmin.2 (.inl ⟨x, hx_lt⟩) hx_st
      dsimp [vslotDist2, slotDist] at hds
      have hrem2 := r3_rem_ge_two_dstar hinv.hmin (by omega) hd2star
      have hreach := r3_reach2_of_star_or_col hinv hc (w := .inr ⟨y, hy_lt⟩) (Or.inr hy_col)
      have hP : ∀ v : VSlot mX mY, Reach2 X Y dstar v →
          v = .inr ⟨y, hy_lt⟩ →
          Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
        intro v hr
        induction hr with
        | shell u _ hdist =>
          intro hu; subst hu; dsimp [vslotDist2, slotDist] at hdist; exfalso; omega
        | step _ _ _ hedge _ _ =>
          intro hv; subst hv
          exact r3_blocksCross_Csub2_step hinv hmYX hd1_M hd12 hd1star hd2star
            hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbc hd_gt_M hd_lt1 hx_ge hx_lt hy_ge hy_lt
            hrel (Or.inl ⟨hx_st, hy_col⟩) hedge
      exact hP (.inr ⟨y, hy_lt⟩) hreach rfl
    · have hd2star' : StarCrossShift X Y d₂ := hd2star
      rcases hd2star' with ⟨_, i₂, j₂, hij2, _, hj2st⟩
      have hj2_lt := j₂.isLt
      have hi2_lt := i₂.isLt
      have hsc := hinv.hsconn (.inr j₂) (.inr ⟨y, hy_lt⟩) hj2st hy_st
      have hP : ∀ v : VSlot mX mY, StarConn X Y (.inr j₂) v →
          v = .inr ⟨y, hy_lt⟩ →
          Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
        intro v hst
        induction hst with
        | refl =>
          intro hu
          have hy_eq := congrArg Fin.val (Sum.inr.inj hu.symm)
          dsimp at hy_eq
          exfalso; omega
        | step _ hedge _ _ =>
          intro hv; subst hv
          exact r3_blocksCross_Csub2_step hinv hmYX hd1_M hd12 hd1star hd2star
            hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbc hd_gt_M hd_lt1 hx_ge hx_lt hy_ge hy_lt
            hrel (Or.inr ⟨hx_col, hy_st⟩) hedge
      exact hP (.inr ⟨y, hy_lt⟩) hsc rfl

theorem r3_sim_blocksCross_reduce {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  let rem := mX - d2N
  rcases r3_sim_blocksCross_direct hmYX hd1_M hd12 hd1star hd2star hbc with
    hdone | ⟨hd_lt2, hd_ne1, x, hx, y, hy, hreg, hrel, hw⟩
  · exact hdone
  · have hd2_lt : d2N < mX := by
      rcases hd2star with ⟨_, i₂, _, _, _, _⟩; have := i₂.isLt; dsimp [d2N]; omega
    have hd1_pos : (0 : Int) < d₁ := by omega
    have hx_val : pairAt X Y (.inl ⟨x, hx⟩) = .star ∨
        pairAt X Y (.inl ⟨x, hx⟩) = .col c := by
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hngX := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hx_val
    have hy_val : pairAt X Y (.inr ⟨y, hy⟩) = .star ∨
        pairAt X Y (.inr ⟨y, hy⟩) = .col c := by
      rcases hw with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    have hngY := r3_not_gap_of_star_or_col hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hy_val
    by_cases hd_gt1 : d₁ < delta
    · rcases r3_blocksCross_case_gt_d1 hmYX hd1_M hd12 hd1star.1 hd2star.1 hbc
          hd_gt1 hd_lt2 hx hy hreg hngX hngY hrel hw with h1 | h2
      · exact Or.inr (Or.inr ⟨_, h1⟩)
      · exact Or.inr (Or.inr ⟨_, h2⟩)
    · have hd_lt1 : delta < d₁ := by omega
      by_cases hy_rem : y < rem
      · by_cases hx_ge1 : d1N ≤ x
        · exact Or.inr (Or.inr ⟨_, r3_blocksCross_case_lt_d1_2d1 hmYX hd1_M hd12
            hd1star.1 hd2star.1 hbc hd_lt1 hx hy hrel hw
            (Or.inl ⟨hx_ge1, by dsimp [rem, d1N, d2N] at *; omega, hy_rem⟩)⟩)
        · have hx_lt1 : x < d1N := by omega
          by_cases hd_le0 : delta ≤ 0
          · exact Or.inl ⟨_, r3_blocksCross_case_le0 hd1_M hmYX hd12 hd1star.1
              hbc hd_le0 hx hy hx_lt1 hy_rem hrel hw⟩
          · exact r3_blocksCross_case_Csub1 hinv hmYX hd1_M hd12 hd1star hd2star
              hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbc (by omega) hd_lt1
              hx_lt1 hy_rem hrel hw
      · dsimp [R3InGap] at hngX hngY
        have hy_q0 : d2N - d1N ≤ y := by dsimp [rem, d1N, d2N] at *; omega
        have hx_ge2 : d2N ≤ x := by dsimp [rem, d1N, d2N] at *; omega
        by_cases hy_bnd : y < rem + (d2N - d1N)
        · exact Or.inr (Or.inr ⟨_, r3_blocksCross_case_lt_d1_2d1 hmYX hd1_M hd12
            hd1star.1 hd2star.1 hbc hd_lt1 hx hy hrel hw
            (Or.inr ⟨hx_ge2, hy_q0, hy_bnd⟩)⟩)
        · have hy_ge_m : mX - d1N ≤ y := by dsimp [rem, d1N, d2N] at *; omega
          exact r3_blocksCross_case_Csub2 hinv hmYX hd1_M hd12 hd1star hd2star
            hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hbc hd_lt1 hx_ge2 hx hy_ge_m hy hrel hw

private theorem r3_sim_blocks2_reduce {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX)
    {d₁ d₂ : Int} (hd1_M : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hno_lt : ∀ d : Int, (mX : Int) - mY < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))
    (hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks2 X Y c) :
    Blocks2 (r3X' (d₂.toNat - d₁.toNat) X) (r3Y' (d₂.toNat - d₁.toNat) Y) c := by
  rcases hb with ⟨s, hX⟩ | ⟨s, hY⟩ | ⟨delta, hC⟩
  · exact r3_sim_blocks1_X_reduce hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hX
  · exact r3_sim_blocks1_Y_reduce hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hY
  · exact r3_sim_blocksCross_reduce hinv hmYX hd1_M hd12 hd1star hd2star
      hno_mid hno_lt hno_bet hp_bnd hpY_bnd hc hC

theorem rect_r3_case1_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX) (hc1 : R3Case1 X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases hc1 with ⟨d₁, d₂, hno_mid, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd, hpY_bnd⟩
  let q0 := d₂.toNat - d₁.toNat
  let X' := r3X' q0 X
  let Y' := r3Y' q0 Y
  have hrem := r3_rem_ge hinv.hmin hmYX hd1_M hd12 hd2star
  have hmin := r3_sim_min_new hinv.hmin hmYX hd1_M hd12 hd1star hd2star
  have hd1_pos : (0 : Int) < d₁ := by omega
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
  have hstarX' : ∃ i : Fin (mX - q0), X' i = .star := by
    have hi_lt := i₂.isLt
    have hsf := r3_X_suffix_eq hmYX hd1_M hd12 hd1star.1 hfc2 (by omega) hi_lt
    refine ⟨⟨i₂.val - q0, hsf.1⟩, ?_⟩
    exact hsf.2.trans hi2st
  have hstarY' : ∃ j : Fin (mY - q0), Y' j = .star := by
    have hi_lt := i₂.isLt
    have hj_rem : j₂.val < mX - d₂.toNat := by omega
    have hpf := r3_Y_prefix_eq hmYX hd1_M hd12 hd1star.1 hfc2 hj_rem
    refine ⟨⟨j₂.val, hpf.1⟩, ?_⟩
    exact hpf.2.trans hj2st
  have hnq' : ∀ u : VSlot (mX - q0) (mY - q0), pairAt X' Y' u ≠ .qmark := by
    intro u
    cases u with
    | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
    | inr j => exact hinv.hnq (.inr ⟨j.val + q0, by omega⟩)
  have hsoft : SoftRectInv X' Y' dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := by omega
      hmY := hmin.2
      hmin := hmin.1
      hnq := hnq'
      hstarX := hstarX'
      hstarY := hstarY'
      hsconn := fun u v hu hv => r3_sim_starConn_transfer hinv hmYX hd1_M hd12
        ⟨hd1star.1, hd1star.2⟩ ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
        hno_mid hno_lt hno_bet hp_bnd hpY_bnd hu hv
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := fun u hcol => by
        refine r3_sim_reach2_transfer hinv hmYX hd1_M hd12 hd1star ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
          hno_mid hno_lt hno_bet hp_bnd hpY_bnd ?_
        cases u with
        | inl i => exact hinv.hreach (.inl ⟨i.val, by omega⟩) hcol
        | inr j => exact hinv.hreach (.inr ⟨j.val + q0, by omega⟩) hcol
      hb0 := r3_sim_blocks2_reduce hinv hmYX hd1_M hd12 hd1star ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
        hno_mid hno_lt hno_bet hp_bnd hpY_bnd (Or.inl rfl) hinv.hb0
      hb1 := r3_sim_blocks2_reduce hinv hmYX hd1_M hd12 hd1star ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
        hno_mid hno_lt hno_bet hp_bnd hpY_bnd (Or.inr (Or.inl rfl)) hinv.hb1
      hb2 := r3_sim_blocks2_reduce hinv hmYX hd1_M hd12 hd1star ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
        hno_mid hno_lt hno_bet hp_bnd hpY_bnd (Or.inr (Or.inr (Or.inl rfl))) hinv.hb2
      hb3 := r3_sim_blocks2_reduce hinv hmYX hd1_M hd12 hd1star ⟨hfc2, i₂, j₂, hij2, hi2st, hj2st⟩
        hno_mid hno_lt hno_bet hp_bnd hpY_bnd (Or.inr (Or.inr (Or.inr rfl))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hsoft with hfalse | hinv'
  · exact Or.inl hfalse
  · exact Or.inr ⟨mX - q0, mY - q0, X', Y', by omega, hinv'⟩

end WordOverlapProofs.Pair
