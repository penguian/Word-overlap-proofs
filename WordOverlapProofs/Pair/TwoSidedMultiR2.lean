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

theorem r2_blocks1_X_direct {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q}
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {s : Nat} (hbx : Blocks1 X c s)
    (hcase : (d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY) ∨
             (∃ u : Nat, ∃ hu : u + s < mX,
               ((X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
                (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) ∧
               ((s ≤ mY ∧ ((u + s < d₁.toNat + mY) ∨ (d₂.toNat ≤ u))) ∨
                (d₁.toNat ≤ u + s ∧ u + s < d₁.toNat + mY ∧ u < d₁.toNat + mY) ∨
                (d₂.toNat ≤ u ∧ u < d₂.toNat + mY ∧ d₂.toNat ≤ u + s)))) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hbnd : d1N + q0 + mY ≤ mX := by dsimp [d1N, d2N, q0]; omega
  obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hfc1 hfc2
  have hs0 := hbx.1
  have hsmX := hbx.2.1
  rcases hcase with ⟨hs_ge, hms_le⟩ | ⟨u, hu, huw, hsub⟩
  · have hs_gt_q0 : q0 < s := by
      apply Classical.byContradiction
      intro hle
      have hseq : s = q0 := by dsimp [d1N, d2N, q0] at *; omega
      have hd1_zero : d1N = 0 := by dsimp [d1N, d2N, q0] at *; omega
      rcases hbx.2.2.2 with ⟨u, hu, huw⟩
      have hu_mY : u < mY := by dsimp [d1N] at *; omega
      have h1 := hfc1'.2 u (by omega) u hu_mY (by dsimp [d1N] at *; omega)
      have h2 := hfc2'.2 (u + q0) (by omega) u hu_mY (by dsimp [d1N, d2N, q0] at *; omega)
      have heq : X ⟨u, by omega⟩ = X ⟨u + s, hu⟩ := by
        have hidx : (⟨u + q0, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]; exact h1.trans h2.symm
      rcases huw with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [← heq, ha] at hb; cases hb
      · rw [← heq, ha] at hb; cases hb
    refine Or.inl ⟨s - q0, by omega, by dsimp [d1N, d2N, q0] at *; omega, fun i hi => ?_, ?_⟩
    · have hi1 : i < d1N + mY := by dsimp [d1N, d2N, q0] at *; omega
      have hi2 : d1N ≤ i + (s - q0) := by dsimp [d1N, d2N, q0] at *; omega
      dsimp [r2X']
      rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hi1]
      rw [dropSeg_eq_ge X (by omega) (by omega) hi2]
      have hidx : (⟨i + (s - q0) + q0, by omega⟩ : Fin mX) = ⟨i + s, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hbx.2.2.1 i (by omega)
    · rcases hbx.2.2.2 with ⟨u, hu, huw⟩
      refine ⟨u, by omega, ?_⟩
      have hu1 : u < d1N + mY := by dsimp [d1N, d2N, q0] at *; omega
      have hu2 : d1N ≤ u + (s - q0) := by dsimp [d1N, d2N, q0] at *; omega
      dsimp [r2X']
      rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hu1]
      rw [dropSeg_eq_ge X (by omega) (by omega) hu2]
      have hidx : (⟨u + (s - q0) + q0, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact huw
  · rcases hsub with ⟨hs_le, hpos⟩ | ⟨hA1, hA2, hA3⟩ | ⟨hB1, hB2, hB3⟩
    · refine Or.inl ⟨s, hs0, by dsimp [d1N, d2N, q0] at *; omega, fun i hi => ?_, ?_⟩
      · by_cases hi_d1 : i < d1N
        · have hi1 : i < d1N + mY := by omega
          have hi2 : i + s < d1N + mY := by omega
          dsimp [r2X']
          rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hi1]
          rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hi2]
          exact hbx.2.2.1 i (by omega)
        · have hi_ge : d1N ≤ i := by omega
          dsimp [r2X']
          rw [dropSeg_eq_ge X (by omega) (by omega) hi_ge]
          rw [dropSeg_eq_ge X (by omega) (by omega) (by dsimp [d1N, d2N, q0] at *; omega)]
          have hidx : (⟨i + s + q0, by omega⟩ : Fin mX) = ⟨(i + q0) + s, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hbx.2.2.1 (i + q0) (by omega)
      · rcases hpos with hus_lt | hu_ge
        · refine ⟨u, by dsimp [d1N, d2N, q0] at *; omega, ?_⟩
          have hu1 : u < d1N + mY := by dsimp [d1N] at *; omega
          have hus1 : u + s < d1N + mY := by dsimp [d1N] at *; omega
          dsimp [r2X']
          rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hu1]
          rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hus1]
          exact huw
        · refine ⟨u - q0, by dsimp [d1N, d2N, q0] at *; omega, ?_⟩
          dsimp [r2X']
          rw [dropSeg_eq_ge X (by omega) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)]
          rw [dropSeg_eq_ge X (by omega) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)]
          have hidx1 : (⟨u - q0 + q0, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mX) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨u - q0 + s + q0, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]; exact huw
    · let delta' : Int := (d1N : Int) - s
      refine Or.inr (Or.inr ⟨delta', ?_, u, by dsimp [d1N, d2N, q0] at *; omega,
        u + s - d1N, by dsimp [d1N] at *; omega, by dsimp [delta', d1N]; omega, ?_⟩)
      · intro i hi j hj hrel
        have hi1 : i < d1N + mY := by dsimp [delta', d1N] at hrel; omega
        dsimp [r2X']
        rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' hi hi1]
        have his_lt : i + s < mX := by dsimp [delta', d1N] at hrel ⊢; omega
        have h1 := hfc1'.2 (i + s) his_lt j hj (by dsimp [delta', d1N] at hrel; omega)
        rw [← h1]
        exact hbx.2.2.1 i (by omega)
      · have hu1 : u < d1N + mY := by dsimp [d1N] at *; omega
        dsimp [r2X']
        rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hu1]
        have h1 := hfc1'.2 (u + s) hu (u + s - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N] at *; omega)
        rw [← h1]
        exact huw
    · let delta' : Int := (d1N : Int) + s
      refine Or.inr (Or.inr ⟨delta', ?_, u + s - q0, by dsimp [d1N, d2N, q0] at *; omega,
        u - d2N, by dsimp [d2N] at *; omega, by dsimp [delta', d1N, d2N, q0] at *; omega, ?_⟩)
      · intro i hi j hj hrel
        have hi_ge : d1N ≤ i := by dsimp [delta', d1N] at hrel; omega
        dsimp [r2X']
        rw [dropSeg_eq_ge X (by omega) hi hi_ge]
        have hj_lt_mX : j + d2N < mX := by omega
        have h1 := hfc2'.2 (j + d2N) hj_lt_mX j hj (by dsimp [d1N, d2N, q0]; omega)
        have h2 := hbx.2.2.1 (j + d2N) (by dsimp [delta', d1N, d2N, q0] at hrel ⊢; omega)
        have his_eq : (j + d2N) + s = i + q0 := by dsimp [delta', d1N, d2N, q0] at hrel; omega
        have hidx : (⟨(j + d2N) + s, by omega⟩ : Fin mX) = ⟨i + q0, by omega⟩ := Fin.ext his_eq
        rw [hidx] at h2
        rw [h1] at h2
        exact r4y_blockPair h2
      · dsimp [r2X']
        rw [dropSeg_eq_ge X (by omega) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)]
        have hidx1 : (⟨u + s - q0 + q0, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mX) = ⟨u + s, hu⟩ :=
          Fin.ext (by dsimp [d1N, d2N, q0] at *; omega)
        have h1 := hfc2'.2 u (by omega) (u - d2N) (by dsimp [d2N] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)
        rw [hidx1, ← h1]
        rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr ⟨h2', h1'⟩
        · exact Or.inl ⟨h2', h1'⟩

theorem r2_blocks1_X_le_mY {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hbx : Blocks1 X c s) (hs_le : s ≤ mY) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  have hbnd : d₁.toNat + (d₂.toNat - d₁.toNat) + mY ≤ mX := by omega
  obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hd1star.1 hd2star.1
  have hno_fmc := r2_no_fmc_between hinv hd1_0 hd12 hd2_M hno_bet
  have hp_nat := r2_hp_bnd_nat hd1_0 hd12 (by have := hinv.hd1; have := hinv.hmY; omega) hp_bnd
  have hgap_unreach : ∀ i : Fin mX, d₁.toNat + mY ≤ i.val → i.val < d₁.toNat + (d₂.toNat - d₁.toNat) →
      ¬ Reach2 X Y dstar (.inl i) := fun _ hg1 hg2 =>
    gap_unreachable_X hinv (by have := hinv.hd1; have := hinv.hmY; omega) hno_fmc hp_nat hg1 hg2
  have hgap_nostar : ∀ i : Fin mX, d₁.toNat + mY ≤ i.val → i.val < d₁.toNat + (d₂.toNat - d₁.toNat) →
      X i ≠ .star := gap_nostar_X hinv hno_fmc hp_nat
  rcases hbx.2.2.2 with ⟨u, hu, huw⟩
  by_cases hu_left : u + s < d₁.toNat + mY
  · exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx
      (Or.inr ⟨u, hu, huw, Or.inl ⟨hs_le, Or.inl hu_left⟩⟩)
  · by_cases hu_right : d₂.toNat ≤ u
    · exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx
        (Or.inr ⟨u, hu, huw, Or.inl ⟨hs_le, Or.inr hu_right⟩⟩)
    · have hnot_gap : ¬ (d₁.toNat + mY ≤ u ∧ u < d₂.toNat) := by
        intro ⟨hg1, hg2⟩
        rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
        · exact hgap_nostar ⟨u, by omega⟩ hg1 (by dsimp; omega) hst
        · exact hgap_unreach ⟨u, by omega⟩ hg1 (by dsimp; omega)
            (reach2_of_witness_endpoint_X hinv hc (Or.inr hcol))
      have hu_lt_r : u < d₁.toNat + mY := by omega
      have hu_ge_d1 : d₁.toNat ≤ u := by omega
      have hbc := blocksCross_of_blocks1_X_hit_ge0 hbx hd1_0 hd1star.1 hu
        (u := u) ⟨by omega, by omega⟩ huw
      exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2' hgap_unreach hgap_nostar hc hbc

theorem r2_s_lt_p {mX mY q : Nat} {X : PWord mX q}
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (_hd12 : d₁ < d₂) (_hd2_M : d₂ ≤ (mX : Int) - mY)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {s p : Nat} (hnot_dir : ¬ (d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY))
    (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    s < p := by
  have ⟨h1, h2⟩ := hp_bnd p hp0 hfm
  omega

theorem r2_blocks1_X_case1 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hbx : Blocks1 X c s) (hs_gt : mY < s)
    (_hnot_dir : ¬ (d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY))
    {u : Nat} (hu : u + s < mX)
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star))
    (hus_lt : u + s < d₁.toNat) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  have hmY := hinv.hmY
  have hr : Reach2 X Y dstar (.inl ⟨u + s, hu⟩) := by
    apply reach2_of_witness_endpoint_X hinv hc
    rcases huw with ⟨_, hcol⟩ | ⟨_, hst⟩
    · exact Or.inr hcol
    · exact Or.inl hst
  cases hr with
  | shell _ _ hud =>
    dsimp [vslotDist2, slotDist] at hud
    omega
  | step _ _ _ hedge _ =>
    rcases hedge with ⟨ia, ib, p, hp0, hfm, hib, hpair⟩ |
        ⟨_, _, _, _, _, _, hpair⟩ | ⟨i, j, delta, hfc, hrel, hpair⟩
    · have hpb := hp_bnd p hp0 hfm
      rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · have hib_eq : ib.val = u + s := congrArg Fin.val (Sum.inl.inj hEq).symm
        omega
      · have hia_eq : ia.val = u + s := congrArg Fin.val (Sum.inl.inj hEq).symm
        have hib_lt := ib.isLt
        have hu_add : u + p + s < mX := by omega
        have hbx' := blocks1_X_add_p hbx hp0 hfm hu_add huw
        exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx'
          (Or.inl ⟨by omega, by omega⟩)
    · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
    · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · cases hEq
      · have hi_eq : i.val = u + s := congrArg Fin.val (Sum.inl.inj hEq).symm
        have hj_lt := j.isLt
        have hbc := blocksCross_of_blocks1_X_hit_leM hbx (delta := delta) (by omega) hfc hu
          ⟨by omega, by omega⟩ huw
        have hbnd : d₁.toNat + (d₂.toNat - d₁.toNat) + mY ≤ mX := by omega
        obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hd1star.1 hd2star.1
        have hno_fmc := r2_no_fmc_between hinv hd1_0 hd12 hd2_M hno_bet
        have hp_nat := r2_hp_bnd_nat hd1_0 hd12 (by have := hinv.hd1; have := hinv.hmY; omega) hp_bnd
        exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2'
          (fun _ hg1 hg2 => gap_unreachable_X hinv (by have := hinv.hd1; have := hinv.hmY; omega) hno_fmc hp_nat hg1 hg2)
          (gap_nostar_X hinv hno_fmc hp_nat) hc hbc

theorem r2_blocks1_X_case2 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hbx : Blocks1 X c s) (_hs_gt : mY < s)
    (_hnot_dir : ¬ (d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY))
    {u : Nat} (hu : u + s < mX)
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star))
    (hu_ge : d₂.toNat + mY ≤ u) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  have hmY := hinv.hmY
  have hu_lt : u < mX := by omega
  have hr : Reach2 X Y dstar (.inl ⟨u, hu_lt⟩) := by
    apply reach2_of_witness_endpoint_X hinv hc
    rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
    · exact Or.inl hst
    · exact Or.inr hcol
  cases hr with
  | shell _ _ hud =>
    dsimp [vslotDist2, slotDist] at hud
    omega
  | step _ _ _ hedge _ =>
    rcases hedge with ⟨ia, ib, p, hp0, hfm, hib, hpair⟩ |
        ⟨_, _, _, _, _, _, hpair⟩ | ⟨i, j, delta, hfc, hrel, hpair⟩
    · have hpb := hp_bnd p hp0 hfm
      rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · have hib_eq : ib.val = u := congrArg Fin.val (Sum.inl.inj hEq).symm
        have hp_le : p ≤ u := by omega
        have hia_eq : ia.val = u - p := by omega
        have hu'_add : (u - p) + p + s < mX := by omega
        have heq1 := hfm (u - p) (by omega)
        have hidx1 : (⟨(u - p) + p, by omega⟩ : Fin mX) = ⟨u, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at heq1
        have heq2 := hfm ((u - p) + s) (by omega)
        have hidx2 : (⟨(u - p) + s + p, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx2] at heq2
        have huw' : (X ⟨u - p, by omega⟩ = .star ∧ X ⟨(u - p) + s, by omega⟩ = .col c) ∨
                    (X ⟨u - p, by omega⟩ = .col c ∧ X ⟨(u - p) + s, by omega⟩ = .star) := by
          rw [heq1, heq2]; exact huw
        have hbx' := blocks1_X_add_p hbx hp0 hfm hu'_add huw'
        exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx'
          (Or.inl ⟨by omega, by omega⟩)
      · have hia_eq : ia.val = u := congrArg Fin.val (Sum.inl.inj hEq).symm
        have hib_lt := ib.isLt
        omega
    · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
    · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · cases hEq
      · have hi_eq : i.val = u := congrArg Fin.val (Sum.inl.inj hEq).symm
        have hj_lt := j.isLt
        have hbc := blocksCross_of_blocks1_X_hit_ge0 hbx (delta := delta) (by omega) hfc hu
          ⟨by omega, by omega⟩ huw
        have hbnd : d₁.toNat + (d₂.toNat - d₁.toNat) + mY ≤ mX := by omega
        obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hd1star.1 hd2star.1
        have hno_fmc := r2_no_fmc_between hinv hd1_0 hd12 hd2_M hno_bet
        have hp_nat := r2_hp_bnd_nat hd1_0 hd12 (by have := hinv.hd1; have := hinv.hmY; omega) hp_bnd
        exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2'
          (fun _ hg1 hg2 => gap_unreachable_X hinv (by have := hinv.hd1; have := hinv.hmY; omega) hno_fmc hp_nat hg1 hg2)
          (gap_nostar_X hinv hno_fmc hp_nat) hc hbc

private theorem r2_blocks1_X_both_p {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {s : Nat} (hbx : Blocks1 X c s)
    (hnot_dir : ¬ (d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY))
    {u : Nat} (hu : u + s < mX)
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star))
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p)
    (hup : u + p < mX) (hpu : p ≤ u + s) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hbnd : d1N + q0 + mY ≤ mX := by dsimp [d1N, d2N, q0]; omega
  obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hfc1 hfc2
  have hpb := hp_bnd p hp0 hfm
  have hsp : s < p := r2_s_lt_p hd1_0 hd12 hd2_M hp_bnd hnot_dir hp0 hfm
  let t : Nat := 2 * p - s - q0
  have ht0 : 0 < t := by dsimp [t, d1N, d2N, q0]; omega
  have htm : t < mX - q0 := by dsimp [t, d1N, d2N, q0]; omega
  refine Or.inl ⟨t, ht0, htm, fun i hi => ?_, ?_⟩
  · have hi_2ps : i + (2 * p - s) < mX := by dsimp [t, d1N, d2N, q0] at hi ⊢; omega
    have hi1 : i < d1N + mY := by dsimp [d1N, d2N, q0] at hi ⊢; omega
    have hi2 : d1N ≤ i + t := by dsimp [t, d1N, d2N, q0]; omega
    dsimp [r2X']
    rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hi1]
    rw [dropSeg_eq_ge X (by omega) hi hi2]
    have hidx_r : (⟨i + t + q0, by omega⟩ : Fin mX) = ⟨i + (2 * p - s), hi_2ps⟩ :=
      Fin.ext (by dsimp [t, d1N, d2N, q0]; omega)
    rw [hidx_r]
    have h1 := hfm (i + p - s) (by omega)
    have hidx1 : (⟨i + p - s + p, by omega⟩ : Fin mX) = ⟨i + (2 * p - s), hi_2ps⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hfm i (by omega)
    have hbp := hbx.2.2.1 (i + p - s) (by omega)
    have hidx2 : (⟨i + p - s + s, by omega⟩ : Fin mX) = ⟨i + p, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at hbp
    have hnq1 : X ⟨i, by omega⟩ ≠ .qmark := by rw [h2]; exact hbp.2.1
    have hnq2 : X ⟨i + (2 * p - s), hi_2ps⟩ ≠ .qmark := by rw [← h1]; exact hbp.1
    refine ⟨hnq1, hnq2, ?_⟩
    exact (r4y_blockPair (r4y_blockPair_eqL h1.symm (r4y_blockPair_eqR h2 hbp))).2.2
  · refine ⟨u + s - p, by dsimp [t, d1N, d2N, q0]; omega, ?_⟩
    have hi0_1 : u + s - p < d1N + mY := by dsimp [d1N, d2N, q0]; omega
    have hi0_2 : d1N ≤ (u + s - p) + t := by dsimp [t, d1N, d2N, q0]; omega
    dsimp [r2X']
    rw [dropSeg_eq_left_of_fmc (by omega) hfc1' hfc2' (by omega) hi0_1]
    rw [dropSeg_eq_ge X (by omega) (by dsimp [t, d1N, d2N, q0]; omega) hi0_2]
    have hidx_r : (⟨u + s - p + t + q0, by omega⟩ : Fin mX) = ⟨u + p, hup⟩ :=
      Fin.ext (by dsimp [t, d1N, d2N, q0]; omega)
    have h1 := hfm (u + s - p) (by omega)
    have hidx1 : (⟨u + s - p + p, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hfm u hup
    rw [hidx_r, h1, ← h2]
    rcases huw with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

theorem r2_blocks1_X_case3 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hbx : Blocks1 X c s) (hs_gt : mY < s)
    (hnot_dir : ¬ (d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY))
    {u : Nat} (hu : u + s < mX)
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star))
    (hu_lt : u < d₁.toNat) (hus_ge : d₂.toNat + mY ≤ u + s) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  have hd1 := hinv.hd1
  have hmY := hinv.hmY
  have hbnd : d₁.toNat + (d₂.toNat - d₁.toNat) + mY ≤ mX := by omega
  obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hd1star.1 hd2star.1
  have hno_fmc := r2_no_fmc_between hinv hd1_0 hd12 hd2_M hno_bet
  have hp_nat := r2_hp_bnd_nat hd1_0 hd12 (by omega) hp_bnd
  have hnot_u_mY_us_geM : u < mY → u + s < mX - mY := by
    intro hu_mY
    have hd2_lt_s : d₂.toNat < s := by omega
    have hms_gt : d₁.toNat + mY < mX - s := by
      apply Classical.byContradiction
      intro hle
      exact hnot_dir ⟨by omega, by omega⟩
    omega
  have hr_u : Reach2 X Y dstar (.inl ⟨u, by omega⟩) := by
    apply reach2_of_witness_endpoint_X hinv hc
    rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
    · exact Or.inl hst
    · exact Or.inr hcol
  have hr_us : Reach2 X Y dstar (.inl ⟨u + s, hu⟩) := by
    apply reach2_of_witness_endpoint_X hinv hc
    rcases huw with ⟨_, hcol⟩ | ⟨_, hst⟩
    · exact Or.inr hcol
    · exact Or.inl hst
  have hL : (∃ delta : Int, 0 ≤ delta ∧ FullMatchCross X Y delta ∧
              delta ≤ (u : Int) ∧ (u : Int) - delta < (mY : Int)) ∨
            u < mY ∨
            (∃ p₁ : Nat, 0 < p₁ ∧ FullMatch1 X p₁ ∧ u + p₁ < mX) := by
    cases hr_u with
    | shell _ _ hud =>
      dsimp [vslotDist2, slotDist] at hud
      exact Or.inr (Or.inl (by omega))
    | step _ _ _ hedge _ =>
      rcases hedge with ⟨ia, ib, p₁, hp0, hfm, hib, hpair⟩ |
          ⟨_, _, _, _, _, _, hpair⟩ | ⟨i, j, delta, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p₁ hp0 hfm
        rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · have hib_eq : ib.val = u := congrArg Fin.val (Sum.inl.inj hEq).symm
          omega
        · have hia_eq : ia.val = u := congrArg Fin.val (Sum.inl.inj hEq).symm
          have hib_lt := ib.isLt
          exact Or.inr (Or.inr ⟨p₁, hp0, hfm, by omega⟩)
      · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
      · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · cases hEq
        · have hi_eq : i.val = u := congrArg Fin.val (Sum.inl.inj hEq).symm
          have hj_lt := j.isLt
          by_cases hd0 : 0 ≤ delta
          · exact Or.inl ⟨delta, hd0, hfc, by omega, by omega⟩
          · exact Or.inr (Or.inl (by omega))
  have hR : (∃ delta' : Int, delta' ≤ (mX : Int) - mY ∧ FullMatchCross X Y delta' ∧
              delta' ≤ ((u + s : Nat) : Int) ∧ ((u + s : Nat) : Int) - delta' < (mY : Int)) ∨
            mX - mY < u + s ∨
            (∃ p₂ : Nat, 0 < p₂ ∧ FullMatch1 X p₂ ∧ p₂ ≤ u + s) := by
    cases hr_us with
    | shell _ _ hud =>
      dsimp [vslotDist2, slotDist] at hud
      exact Or.inr (Or.inl (by omega))
    | step _ _ _ hedge _ =>
      rcases hedge with ⟨ia, ib, p₂, hp0, hfm, hib, hpair⟩ |
          ⟨_, _, _, _, _, _, hpair⟩ | ⟨i, j, delta', hfc, hrel, hpair⟩
      · have hpb := hp_bnd p₂ hp0 hfm
        rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · have hib_eq : ib.val = u + s := congrArg Fin.val (Sum.inl.inj hEq).symm
          exact Or.inr (Or.inr ⟨p₂, hp0, hfm, by omega⟩)
        · have hia_eq : ia.val = u + s := congrArg Fin.val (Sum.inl.inj hEq).symm
          have hib_lt := ib.isLt
          omega
      · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
      · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · cases hEq
        · have hi_eq : i.val = u + s := congrArg Fin.val (Sum.inl.inj hEq).symm
          have hj_lt := j.isLt
          by_cases hdM : delta' ≤ (mX : Int) - mY
          · exact Or.inl ⟨delta', hdM, hfc, by omega, by omega⟩
          · exact Or.inr (Or.inl (by omega))
  rcases hL with ⟨delta, hd0, hfc, hhit1, hhit2⟩ | hL_rem
  · have hbc := blocksCross_of_blocks1_X_hit_ge0 hbx hd0 hfc hu ⟨hhit1, hhit2⟩ huw
    exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2'
      (fun _ hg1 hg2 => gap_unreachable_X hinv (by omega) hno_fmc hp_nat hg1 hg2)
      (gap_nostar_X hinv hno_fmc hp_nat) hc hbc
  · rcases hR with ⟨delta', hdM, hfc, hhit1, hhit2⟩ | hR_rem
    · have hbc := blocksCross_of_blocks1_X_hit_leM hbx hdM hfc hu ⟨hhit1, hhit2⟩ huw
      exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2'
        (fun _ hg1 hg2 => gap_unreachable_X hinv (by omega) hno_fmc hp_nat hg1 hg2)
        (gap_nostar_X hinv hno_fmc hp_nat) hc hbc
    · rcases hL_rem with hu_mY | ⟨p₁, hp1_0, hfm1, hup1⟩
      · rcases hR_rem with hus_gtM | ⟨p₂, hp2_0, hfm2, hp2_u⟩
        · exact absurd (hnot_u_mY_us_geM hu_mY) (by omega)
        · have hlt := hnot_u_mY_us_geM hu_mY
          have hms_gt : d₁.toNat + mY < mX - s := by
            have hd2_lt_s : d₂.toNat < s := by omega
            apply Classical.byContradiction
            intro hle
            exact hnot_dir ⟨by omega, by omega⟩
          exact r2_blocks1_X_both_p hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hp_bnd hbx hnot_dir hu huw
            hp2_0 hfm2 (by omega) hp2_u
      · rcases hR_rem with hus_gtM | ⟨p₂, hp2_0, hfm2, hp2_u⟩
        · have hp1_le : p₁ ≤ u + s := by
            apply Classical.byContradiction
            intro hgt
            have hu_mY : u < mY := by omega
            exact absurd (hnot_u_mY_us_geM hu_mY) (by omega)
          exact r2_blocks1_X_both_p hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hp_bnd hbx hnot_dir hu huw
            hp1_0 hfm1 hup1 hp1_le
        · by_cases hle : p₁ ≤ p₂
          · exact r2_blocks1_X_both_p hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hp_bnd hbx hnot_dir hu huw
              hp1_0 hfm1 hup1 (by omega)
          · exact r2_blocks1_X_both_p hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hp_bnd hbx hnot_dir hu huw
              hp2_0 hfm2 (by omega) hp2_u

theorem r2_blocks1_X_reduce {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hbx : Blocks1 X c s) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  have hbnd : d₁.toNat + (d₂.toNat - d₁.toNat) + mY ≤ mX := by omega
  obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hd1star.1 hd2star.1
  have hno_fmc := r2_no_fmc_between hinv hd1_0 hd12 hd2_M hno_bet
  have hp_nat := r2_hp_bnd_nat hd1_0 hd12 (by have := hinv.hd1; have := hinv.hmY; omega) hp_bnd
  have hgap_unreach : ∀ i : Fin mX, d₁.toNat + mY ≤ i.val → i.val < d₁.toNat + (d₂.toNat - d₁.toNat) →
      ¬ Reach2 X Y dstar (.inl i) := fun _ hg1 hg2 =>
    gap_unreachable_X hinv (by have := hinv.hd1; have := hinv.hmY; omega) hno_fmc hp_nat hg1 hg2
  have hgap_nostar : ∀ i : Fin mX, d₁.toNat + mY ≤ i.val → i.val < d₁.toNat + (d₂.toNat - d₁.toNat) →
      X i ≠ .star := gap_nostar_X hinv hno_fmc hp_nat
  by_cases hs_le : s ≤ mY
  · exact r2_blocks1_X_le_mY hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd hc hbx hs_le
  · have hs_gt : mY < s := by omega
    by_cases hdir : d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY
    · exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx (Or.inl hdir)
    · rcases hbx.2.2.2 with ⟨u, hu, huw⟩
      have hnot_gap : ∀ {x : Nat} (hx : x < mX),
          (X ⟨x, hx⟩ = .star ∨ X ⟨x, hx⟩ = .col c) →
          ¬ (d₁.toNat + mY ≤ x ∧ x < d₂.toNat) := by
        intro x hx hxw ⟨hg1, hg2⟩
        rcases hxw with hst | hcol
        · exact hgap_nostar ⟨x, hx⟩ hg1 (by dsimp; omega) hst
        · exact hgap_unreach ⟨x, hx⟩ hg1 (by dsimp; omega)
            (reach2_of_witness_endpoint_X hinv hc (Or.inr hcol))
      have hu_not_gap : ¬ (d₁.toNat + mY ≤ u ∧ u < d₂.toNat) := by
        apply hnot_gap (by omega)
        rcases huw with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      have hus_not_gap : ¬ (d₁.toNat + mY ≤ u + s ∧ u + s < d₂.toNat) := by
        apply hnot_gap hu
        rcases huw with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inr h
        · exact Or.inl h
      by_cases hus_lt1 : u + s < d₁.toNat
      · exact r2_blocks1_X_case1 hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd hc hbx hs_gt hdir
          hu huw hus_lt1
      · by_cases hus_lt1m : u + s < d₁.toNat + mY
        · exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx
            (Or.inr ⟨u, hu, huw, Or.inr (Or.inl ⟨by omega, hus_lt1m, by omega⟩)⟩)
        · by_cases hu_ge2m : d₂.toNat + mY ≤ u
          · exact r2_blocks1_X_case2 hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd hc hbx hs_gt hdir
              hu huw hu_ge2m
          · by_cases hu_ge2 : d₂.toNat ≤ u
            · exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx
                (Or.inr ⟨u, hu, huw, Or.inr (Or.inr ⟨hu_ge2, by omega, by omega⟩)⟩)
            · have hu_lt1m : u < d₁.toNat + mY := by omega
              have hus_ge2 : d₂.toNat ≤ u + s := by omega
              by_cases hu_ge1 : d₁.toNat ≤ u
              · have hbc := blocksCross_of_blocks1_X_hit_ge0 hbx hd1_0 hd1star.1 hu
                  (u := u) ⟨by omega, by omega⟩ huw
                exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2' hgap_unreach hgap_nostar hc hbc
              · by_cases hus_lt2m : u + s < d₂.toNat + mY
                · have hbc := blocksCross_of_blocks1_X_hit_leM hbx hd2_M hd2star.1 hu
                    ⟨by omega, by omega⟩ huw
                  exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2' hgap_unreach hgap_nostar hc hbc
                · exact r2_blocks1_X_case3 hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd hc hbx hs_gt hdir
                    hu huw (by omega) (by omega)

theorem r2_blocks_reduce {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hd1star : StarCrossShift X Y d₁) (hd2star : StarCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks2 X Y c) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact r2_blocks1_X_reduce hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd hc hbx
  · exact Or.inr (Or.inl ⟨s, hby⟩)
  · have hbnd : d₁.toNat + (d₂.toNat - d₁.toNat) + mY ≤ mX := by omega
    obtain ⟨hfc1', hfc2'⟩ := r2_fmc_pair_nat hd1_0 hd12 hd1star.1 hd2star.1
    have hno_fmc := r2_no_fmc_between hinv hd1_0 hd12 hd2_M hno_bet
    have hp_nat := r2_hp_bnd_nat hd1_0 hd12 (by have := hinv.hd1; have := hinv.hmY; omega) hp_bnd
    exact dropSegX_blocksCross_reduce hinv hbnd hfc1' hfc2'
      (fun _ hg1 hg2 => gap_unreachable_X hinv (by have := hinv.hd1; have := hinv.hmY; omega) hno_fmc hp_nat hg1 hg2)
      (gap_nostar_X hinv hno_fmc hp_nat) hc hbc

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
      hb0 := r2_blocks_reduce hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd (Or.inl rfl) hinv.hb0
      hb1 := r2_blocks_reduce hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd (Or.inr (Or.inl rfl)) hinv.hb1
      hb2 := r2_blocks_reduce hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd (Or.inr (Or.inr (Or.inl rfl))) hinv.hb2
      hb3 := r2_blocks_reduce hinv hd1_0 hd12 hd2_M hd1star hd2star hno_bet hp_bnd (Or.inr (Or.inr (Or.inr rfl))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX - q0, mY, X', Y, by omega, hstrict⟩

end WordOverlapProofs.Pair
