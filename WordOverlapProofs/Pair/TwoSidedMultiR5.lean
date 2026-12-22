import WordOverlapProofs.Pair.SegmentTransfer

/-!
# Two-Sided Rectangular Multi-Star Reduction: R5_StraddlePref

Helper lemmas and transfers for the straddling prefix contraction
`R5_StraddlePref` (`r5X' q0 X = r4Y' q0 X`), where `d₀ ≤ mX - mY < d₁`
and `q0 = d₁.toNat - d₀.toNat`.
-/

namespace WordOverlapProofs.Pair

/-- Prefix contraction for `R5_StraddlePref`: keep `[0, mX - q0)` where `q0 = d₁.toNat - d₀.toNat`. -/
abbrev r5X' {mX q : Nat} (q0 : Nat) (X : PWord mX q) : PWord (mX - q0) q :=
  r4Y' q0 X

theorem r5_rem_ge {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd1star : StarCrossShift X Y d₁) :
    d₁.toNat < mX ∧
      2 * dstar + 1 ≤ mX - d₁.toNat ∧
      mX - d₁.toNat < mY ∧
      0 < d₁.toNat - d₀.toNat ∧
      2 * dstar + 1 ≤ mX - (d₁.toNat - d₀.toNat) ∧
      mX - (d₁.toNat - d₀.toNat) = d₀.toNat + (mX - d₁.toNat) := by
  rcases hd1star with ⟨_, i, j, hij, hi, hj⟩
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
  have hid1 : i.val = j.val + d₁.toNat := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem r5_X_suffix_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hfc0 : FullMatchCross X Y d₀) (hfc1 : FullMatchCross X Y d₁)
    {i : Nat} (hi_ge : d₁.toNat ≤ i) (hi_lt : i < mX) :
    i - (d₁.toNat - d₀.toNat) < mX - (d₁.toNat - d₀.toNat) ∧
      r5X' (d₁.toNat - d₀.toNat) X ⟨i - (d₁.toNat - d₀.toNat), by omega⟩ = X ⟨i, hi_lt⟩ := by
  have hy_lt : i - d₁.toNat < mY := by omega
  have hi0_lt : i - (d₁.toNat - d₀.toNat) < mX - (d₁.toNat - d₀.toNat) := by omega
  refine ⟨hi0_lt, ?_⟩
  have h1 := hfc1.2 i hi_lt (i - d₁.toNat) hy_lt (by omega)
  have h0 := hfc0.2 (i - (d₁.toNat - d₀.toNat)) (by omega) (i - d₁.toNat) hy_lt (by omega)
  dsimp [r5X', r4Y']
  exact h0.trans h1.symm

private theorem r5_fmc_pair_nat {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hfc0 : FullMatchCross X Y d₀) (hfc1 : FullMatchCross X Y d₁) :
    FullMatchCross X Y (d₀.toNat : Int) ∧
      FullMatchCross X Y ((d₀.toNat + (d₁.toNat - d₀.toNat) : Nat) : Int) := by
  have h0 : (d₀.toNat : Int) = d₀ := by omega
  have h1 : ((d₀.toNat + (d₁.toNat - d₀.toNat) : Nat) : Int) = d₁ := by omega
  exact ⟨h0.symm ▸ hfc0, h1.symm ▸ hfc1⟩

private theorem r5_no_fmc_between_nat {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (_hd1_lt : d₁.toNat < mX)
    (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d) :
    ∀ d : Int, (d₀.toNat : Int) < d → d < ((d₀.toNat + (d₁.toNat - d₀.toNat) : Nat) : Int) →
      ¬ FullMatchCross X Y d := by
  intro d hd_gt hd_lt
  rcases hd1star with ⟨_, i₁, j₁, hij, _, hj₁⟩
  have hfit : j₁.val + d₁.toNat ≤ mX := by have := i₁.isLt; omega
  exact no_cross_between_of_no_starCross hd0_0 ⟨j₁, hj₁, hfit⟩ hno_bet (by omega) (by omega)

private theorem r5_hp_bnd_nat {mX mY q : Nat} {X : PWord mX q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hmY : 0 < mY)
    (hfm_gt : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int)) :
    ∀ p : Nat, 0 < p → FullMatch1 X p →
      d₀.toNat + (d₁.toNat - d₀.toNat) < p ∧ mX - p < d₀.toNat + mY := by
  intro p hp0 hfm
  have h := hfm_gt p hp0 hfm
  omega

/-- **`R5_StraddlePref` (`T5`)**: straddling prefix contraction of `X` keeping `[0, mX - (d₁ - d₀))` while leaving `Y` unchanged. -/
theorem rect_r5_straddle_pref_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (htrig : TriggerR5_StraddlePref X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨d₀, d₁, hd0_0, hd01, hd1_M, hd0star, hd1star, hno_bet, hfm_gt⟩
  let d0N : Nat := d₀.toNat
  let d1N : Nat := d₁.toNat
  let q0 : Nat := d1N - d0N
  have hrem := r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star
  have hq0_pos : 0 < q0 := hrem.2.2.2.1
  have hmX' : 2 * dstar + 1 ≤ mX - q0 := hrem.2.2.2.2.1
  let X' := r5X' q0 X
  obtain ⟨hfc0', hfc1'⟩ := r5_fmc_pair_nat hd0_0 hd01 hd1_M hd0star.1 hd1star.1
  have hno_fmc := r5_no_fmc_between_nat hd0_0 hrem.1 hd1star hno_bet
  have hp_nat := r5_hp_bnd_nat hd0_0 hd01 hd1_M (by have := hinv.hd1; have := hinv.hmY; omega) hfm_gt
  have hgap_nostar : ∀ i : Fin mX, d0N + mY ≤ i.val → i.val < d0N + q0 → X i ≠ .star :=
    gap_nostar_X hinv hno_fmc hp_nat
  have hd_fit : d0N + q0 ≤ mX := by dsimp [d0N, d1N, q0]; omega
  have hX'_eq : X' = dropSeg d0N q0 hd_fit X :=
    dropSeg_eq_r4Y' hd_fit (by dsimp [d0N, d1N, q0]; omega) hfc0' hfc1'
  have hnq_new : ∀ u : VSlot (mX - q0) mY, pairAt X' Y u ≠ .qmark := by
    rw [hX'_eq]; exact dropSeg_ne_qmark_X hinv.hnq hd_fit
  have hmin_new : HasMinStarDist2 X' Y dstar := by
    rw [hX'_eq]
    exact dropSegX_min_new hinv.hmin hinv.hmY hd_fit (by dsimp [d0N]; omega)
      (by dsimp [d0N, d1N, q0]; have := hrem.2.1; omega) hfc0' hfc1' hgap_nostar
  have hreach_new : ∀ u : VSlot (mX - q0) mY,
      (pairAt X' Y u = .col c₀ ∨ pairAt X' Y u = .col c₁ ∨
       pairAt X' Y u = .col c₂ ∨ pairAt X' Y u = .col c₃) →
      SoftReach2 X' Y dstar u := by
    have hnq_d : ∀ u : VSlot (mX - q0) mY, pairAt (dropSeg d0N q0 hd_fit X) Y u ≠ .qmark :=
      dropSeg_ne_qmark_X hinv.hnq hd_fit
    rw [hX'_eq]
    exact dropSegX_reach2_transfer hinv hq0_pos hd_fit (by dsimp [d0N]; omega)
      (by dsimp [d0N, d1N, q0]; have := hrem.2.1; omega) hfc0' hfc1' hno_fmc hp_nat hnq_d
  have hsconn_new : ∀ u v : VSlot (mX - q0) mY,
      pairAt X' Y u = .star → pairAt X' Y v = .star → SoftStarConn X' Y u v := by
    rw [hX'_eq]
    exact dropSegX_starConn_transfer hinv hq0_pos hd_fit (by dsimp [d0N]; omega)
      (by dsimp [d0N, d1N, q0]; have := hrem.2.1; omega) hfc0' hfc1' hno_fmc hp_nat
  have hstarX_new : ∃ i : Fin (mX - q0), X' i = .star := by
    rcases hd1star with ⟨hfc1, i₁, j₁, hij, hXi₁, _⟩
    have hi1_lt := i₁.isLt
    have hi1_ge : d1N ≤ i₁.val := by have := j₁.isLt; dsimp [d1N]; omega
    have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hfc1 hi1_ge hi1_lt
    refine ⟨⟨i₁.val - q0, hsf.1⟩, ?_⟩
    dsimp [X']
    rw [hsf.2]
    exact hXi₁
  have hstarM : ∃ sL sR : VSlot mX mY,
      pairAt X Y sL = .star ∧ pairAt X Y sR = .star ∧
      leftLen mX mY sL + rightLen mX mY sR + 1 ≤ mX - d1N := by
    rcases hd1star with ⟨_, i₁, j₁, hij, hXi₁, hYj₁⟩
    have hi1_lt := i₁.isLt; have hj1_lt := j₁.isLt
    exact ⟨.inr j₁, .inl i₁, hYj₁, hXi₁,
      by dsimp [leftLen, rightLen, d1N]; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u) →
      Blocks2 X Y c → Blocks2 X' Y c :=
    fun hrc hb => universal_blocks2_transfer
      (A_X := mX - q0) (B_X := mX - d1N) (A_Y := mY) (B_Y := mY) (M := mX - d1N)
      hinv.hmin hnq_new hinv.hsconn
      (Nat.le_refl _) (by omega) (fun _ _ => rfl)
      (by dsimp [d0N, d1N, q0]; omega) (by omega) (fun k hk => by
        have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1
          (i := mX - 1 - k) (by dsimp [d1N] at hk ⊢; omega) (by omega)
        have hidx : (⟨mX - 1 - k - (d1N - d0N), hsf.1⟩ : Fin (mX - q0)) =
            ⟨mX - q0 - 1 - k, by omega⟩ := Fin.ext (by dsimp [d0N, d1N, q0]; omega)
        rw [← hidx]
        exact hsf.2)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (by dsimp [d0N, d1N, q0]; omega) (Nat.le_refl _)
      (by have := hrem.2.2.1; dsimp [d1N]; omega) (by have := hrem.2.2.1; dsimp [d1N]; omega)
      hstarM hrc hb
  have hs_inv : SoftRectInv X' Y dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := hmX'
      hmY := hinv.hmY
      hmin := hmin_new
      hnq := hnq_new
      hstarX := hstarX_new
      hstarY := hinv.hstarY
      hsconn := hsconn_new
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := hreach_new
      hb0 := hb_reduce (fun u hu => hinv.hreach u (Or.inl hu)) hinv.hb0
      hb1 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inl hu))) hinv.hb1
      hb2 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))) hinv.hb2
      hb3 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX - q0, mY, X', Y, by omega, hstrict⟩

end WordOverlapProofs.Pair
