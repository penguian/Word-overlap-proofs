/-
  Two-sided rectangular multi-star contraction `R2_EmbSplice`:
    `0 ≤ d₁ < d₂ ≤ mX - mY`, `StarCrossShift X Y d₁`, `StarCrossShift X Y d₂`,
    no `StarCrossShift` strictly between `d₁` and `d₂`, and all `FullMatch1 X p` satisfy
    `d₂ < p ∧ mX - p < d₁ + mY`.
    Contraction: `X' = r2X' d1N (d2N - d1N) _ X` (splice `[d1N .. d2N - 1]`), `Y' = Y`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.SegmentTransfer

namespace WordOverlapProofs.Pair

/-! ### Contraction `R2_EmbSplice`: Splice Definition and Direct `Blocks1 X` Reductions -/

abbrev r2X' {mX q : Nat} (d1N q0 : Nat) (h : d1N + q0 ≤ mX) (X : PWord mX q) : PWord (mX - q0) q :=
  dropSeg d1N q0 h X

private theorem r2_fmc_pair_nat {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂) :
    FullMatchCross X Y (d₁.toNat : Int) ∧
      FullMatchCross X Y ((d₁.toNat + (d₂.toNat - d₁.toNat) : Nat) : Int) := by
  have h1 : (d₁.toNat : Int) = d₁ := by omega
  have h2 : ((d₁.toNat + (d₂.toNat - d₁.toNat) : Nat) : Int) = d₂ := by omega
  exact ⟨h1.symm ▸ hfc1, h2.symm ▸ hfc2⟩

private theorem r2_no_fmc_between {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d) :
    ∀ d : Int, (d₁.toNat : Int) < d → d < ((d₁.toNat + (d₂.toNat - d₁.toNat) : Nat) : Int) →
      ¬ FullMatchCross X Y d := by
  intro d hd_gt hd_lt
  rcases hinv.hstarY with ⟨j₀, hj₀⟩
  have hfit : j₀.val + d₂.toNat ≤ mX := by have := j₀.isLt; omega
  exact no_cross_between_of_no_starCross hd1_0 ⟨j₀, hj₀, hfit⟩ hno_bet (by omega) (by omega)

private theorem r2_hp_bnd_nat {mX mY q : Nat} {X : PWord mX q}
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hmY : 0 < mY)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY) :
    ∀ p : Nat, 0 < p → FullMatch1 X p →
      d₁.toNat + (d₂.toNat - d₁.toNat) < p ∧ mX - p < d₁.toNat + mY := by
  intro p hp0 hfm
  have ⟨h1, h2⟩ := hp_bnd p hp0 hfm
  omega

/-- **`R2_EmbSplice` (`T2`)**: interior splice of `X` between two embedded star-cross shifts `d₁ < d₂` while leaving `Y` unchanged. -/
theorem rect_r2_emb_splice_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (htrig : TriggerR2_EmbSplice X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨d₁, d₂, hd1_0, hd12, hd2_M, hd1star, hd2star, hno_bet, hp_bnd⟩
  let d1N : Nat := d₁.toNat
  let d2N : Nat := d₂.toNat
  let q0 : Nat := d2N - d1N
  have hq0_pos : 0 < q0 := by dsimp [d1N, d2N, q0]; omega
  have hbnd : d1N + q0 + mY ≤ mX := by dsimp [d1N, d2N, q0]; omega
  obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hd1star.1 hd2star.1
  have hno_fmc := r2_no_fmc_between hinv hd1_0 hd12 hd2_M hno_bet
  have hp_nat := r2_hp_bnd_nat hd1_0 hd12 (by have := hinv.hd1; have := hinv.hmY; omega) hp_bnd
  have hgap_nostar : ∀ i : Fin mX, d1N + mY ≤ i.val → i.val < d1N + q0 → X i ≠ .star :=
    gap_nostar_X hinv hno_fmc hp_nat
  let X' := r2X' d1N q0 (by omega) X
  have hmY := hinv.hmY
  have hmX' : 2 * dstar + 1 ≤ mX - q0 := by omega
  have hnq_new := dropSeg_ne_qmark_X hinv.hnq (cut := d1N) (q0 := q0) (by omega)
  have hmin_new := dropSegX_min_new hinv.hmin hmY (by omega) (by omega) (by omega) hfc1' hfc2' hgap_nostar
  have hreach_new := dropSegX_reach2_transfer hinv hq0_pos (by omega) (by omega) (by omega) hfc1' hfc2' hno_fmc hp_nat hnq_new
  have hsconn_new := dropSegX_starConn_transfer hinv hq0_pos (by omega) (by omega) (by omega) hfc1' hfc2' hno_fmc hp_nat
  have hstarX_new : ∃ i : Fin (mX - q0), X' i = .star := by
    rcases hd1star with ⟨_, i₀, j₀, hrel, hXi0, _⟩
    have hj0_lt := j₀.isLt
    have hi_lt : j₀.val + d1N < mX - q0 := by omega
    refine ⟨⟨j₀.val + d1N, hi_lt⟩, ?_⟩
    dsimp [X', r2X']
    rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' hi_lt (by omega)]
    have hidx : (⟨j₀.val + d1N, by omega⟩ : Fin mX) = i₀ := Fin.ext (by dsimp [d1N] at *; omega)
    rw [hidx]; exact hXi0
  have hstarM : ∃ sL sR : VSlot mX mY,
      pairAt X Y sL = .star ∧ pairAt X Y sR = .star ∧
      leftLen mX mY sL + rightLen mX mY sR + 1 ≤ mY := by
    rcases hinv.hstarY with ⟨j_st, hYj_st⟩
    exact ⟨.inr j_st, .inr j_st, hYj_st, hYj_st,
      by dsimp [leftLen, rightLen]; have := j_st.isLt; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u) →
      Blocks2 X Y c → Blocks2 X' Y c :=
    fun hrc hb => universal_blocks2_transfer
      (A_X := d1N + mY) (B_X := mX - q0 - d1N) (A_Y := mY) (B_Y := mY) (M := mY)
      hinv.hmin hnq_new hinv.hsconn
      (by omega) (by omega) (fun i hi =>
        dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hi)
      (by omega) (by omega) (fun k hk => by
        rw [dropSeg_eq_ge X (by omega) (by omega) (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega))
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
      hstarM hrc hb
  have hs_inv : SoftRectInv X' Y dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := hmX'
      hmY := hmY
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
