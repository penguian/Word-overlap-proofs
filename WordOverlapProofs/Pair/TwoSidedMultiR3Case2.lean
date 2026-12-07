/-
  Rectangular two-sided `R3_C2` contraction (`rect_r3_c2_contract_of_r1`):
    Splits via `r3_case_split`:
      - `R3Case1 X Y` and `R3Case1 X.reverse Y.reverse` close via `rect_r3_case1_contract`.
      - Middle branch `TriggerR1_CX Y X dstar`: if `mX = mY`, apply `hR1` to the swapped
        pair `(Y, X)`; otherwise `mY < mX`, contract `Y` to `r4Y' pY Y` using `r4Y'`-transfer
        lemmas that hold unconditionally even when `Y` has stars in `[mY - pY, pY - 1]`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.TwoSidedMultiR3

namespace WordOverlapProofs.Pair

/-! ### Part 1: Trigger Bounds, Gap-Cross Characterization, and Uniqueness -/

theorem r3c2_starCrossShift_swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (hsc : StarCrossShift X Y delta) : StarCrossShift Y X (-delta) := by
  refine ⟨⟨fun heq h0 => hsc.1.1 heq.symm (by omega), fun y hy x hx hrel => ?_⟩, ?_⟩
  · exact (hsc.1.2 x hx y hy (by omega)).symm
  · rcases hsc.2 with ⟨i, j, hrel, hxi, hyj⟩
    exact ⟨j, i, by omega, hyj, hxi⟩

theorem r3c2_rem_ge {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hSY : StarYYShift Y dstar pY) :
    2 * dstar + 1 ≤ mY - pY ∧ dstar + 1 ≤ pY ∧ pY < mY := by
  rcases hSY with ⟨hp1, hp2, hfm, j, hj, hst⟩
  have h1 := hmin.2 (.inr ⟨j, by omega⟩) hst
  have hst2 : Y ⟨j + pY, hj⟩ = .star := by
    have he := hfm j hj
    rw [← he]; exact hst
  have h2 := hmin.2 (.inr ⟨j + pY, hj⟩) hst2
  dsimp [vslotDist2, slotDist] at h1 h2
  omega

private theorem r3c2_not_hitsGap_d2 {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {d₁ d₂ : Int} (hmYX : mY ≤ mX) (hd1 : 1 ≤ dstar)
    (hd1_R : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hsc1 : StarCrossShift X Y d₁) (hsc2 : StarCrossShift X Y d₂)
    (hSY : StarYYShift Y dstar pY)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b) :
    mX - d₂.toNat ≤ mY - pY ∧ d₂ < (mX : Int) := by
  have hpY0 : 0 < pY := by have := hSY.1; omega
  have hsc2_bound : d₂ < (mX : Int) := by
    rcases hsc2.2 with ⟨i, j, hrel, _, _⟩
    omega
  have hsc1_rev : StarCrossShift Y X (-d₁) := r3c2_starCrossShift_swap hsc1
  have hsc2_rev : StarCrossShift Y X (-d₂) := r3c2_starCrossShift_swap hsc2
  have hsame : SameRegion mY mX (-d₂) (-d₁) := by
    left
    exact ⟨by omega, by omega⟩
  have hnot_both : ¬ (HitsGap mY mX pY (-d₂) ∧ HitsGap mY mX pY (-d₁)) := by
    intro ⟨hg2, hg1⟩
    exact huniq (-d₂) (-d₁) (by omega) hsc2_rev hsc1_rev hg2 hg1 hsame
  have hg2_left : -d₂ ≤ (pY : Int) - 1 := by omega
  have hnot_hg2 : ¬ HitsGap mY mX pY (-d₂) := by
    intro hg2
    apply hnot_both
    refine ⟨hg2, ⟨by omega, ?_⟩⟩
    exact Int.le_trans hg2.2 (by omega)
  have hnot_right : ¬ ((mY : Int) - pY ≤ -d₂ + mX - 1) := fun hr => hnot_hg2 ⟨hg2_left, hr⟩
  refine ⟨?_, hsc2_bound⟩
  omega

private theorem r3c2_no_m_fmc {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (_hmYX : mY ≤ mX) (hSY : StarYYShift Y dstar pY)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {d : Int} (h0 : 0 ≤ d) (hle : d ≤ (mX : Int) - mY) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hSY with ⟨_, _, _, j_st, hj_st_bnd, hst⟩
  have hj_lt : j_st < mY := by omega
  have hd_nat : (d.toNat : Int) = d := Int.toNat_of_nonneg h0
  have hi_lt : j_st + d.toNat < mX := by omega
  let i : Fin mX := ⟨j_st + d.toNat, hi_lt⟩
  have hrel : (i.val : Int) = ((⟨j_st, hj_lt⟩ : Fin mY).val : Int) + d := by
    dsimp [i]; omega
  have hxi_st : X i = .star := by
    have he := hfc.2 i.val i.isLt j_st hj_lt (by dsimp [i]; omega)
    rw [he]; exact hst
  exact hno_mid d h0 hle ⟨hfc, i, ⟨j_st, hj_lt⟩, hrel, hxi_st, hst⟩

private theorem r3c2_fmc_gap_is_star {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX)
    (hSY : StarYYShift Y dstar pY)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {d : Int} (hfc : FullMatchCross X Y d)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY)
    (hxg_lo : 0 ≤ (g : Int) + d) (hxg_hi : (g : Int) + d < mX) :
    StarCrossShift X Y d ∧ HitsGap mY mX pY (-d) := by
  have hSY' := hSY
  rcases hSY' with ⟨_, _, hfmY, j_st, hj_st_bnd, hst⟩
  have hst2 : Y ⟨j_st + pY, hj_st_bnd⟩ = .star := by
    have he := hfmY j_st hj_st_bnd
    rw [← he]; exact hst
  have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
    by_cases h0 : 0 ≤ d
    · by_cases hle : d ≤ (mX : Int) - mY
      · exact False.elim (r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hhits : HitsGap mY mX pY (-d) := ⟨by omega, by omega⟩
  rcases hnot_mid with hd_L | hd_R
  · have hj2_x : 0 ≤ ((j_st + pY : Nat) : Int) + d ∧ ((j_st + pY : Nat) : Int) + d < mX := by
      omega
    let x : Nat := ((j_st + pY : Nat) + d).toNat
    have hx : x < mX := by dsimp [x]; omega
    have he := hfc.2 x hx (j_st + pY) hj_st_bnd (by dsimp [x]; omega)
    have hst_x : X ⟨x, hx⟩ = .star := by rw [he]; exact hst2
    exact ⟨⟨hfc, ⟨x, hx⟩, ⟨j_st + pY, hj_st_bnd⟩, by dsimp [x]; omega, hst_x, hst2⟩, hhits⟩
  · have hj1_lt : j_st < mY := by omega
    have hj1_x : 0 ≤ (j_st : Int) + d ∧ (j_st : Int) + d < mX := by omega
    let x : Nat := (j_st + d).toNat
    have hx : x < mX := by dsimp [x]; omega
    have he := hfc.2 x hx j_st hj1_lt (by dsimp [x]; omega)
    have hst_x : X ⟨x, hx⟩ = .star := by rw [he]; exact hst
    exact ⟨⟨hfc, ⟨x, hx⟩, ⟨j_st, hj1_lt⟩, by dsimp [x]; omega, hst_x, hst⟩, hhits⟩

private theorem r3c2_gap_reach_exists_cross {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY)
    (hg_mY : g < mY)
    (hr : Reach2 X Y dstar (.inr ⟨g, hg_mY⟩)) :
    ∃ d : Int, StarCrossShift X Y d ∧ HitsGap mY mX pY (-d) ∧
      0 ≤ (g : Int) + d ∧ (g : Int) + d < mX := by
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  suffices h : ∀ {v : VSlot mX mY}, Reach2 X Y dstar v → v = .inr ⟨g, hg_mY⟩ →
      ∃ d : Int, StarCrossShift X Y d ∧ HitsGap mY mX pY (-d) ∧
        0 ≤ (g : Int) + d ∧ (g : Int) + d < mX from h hr rfl
  intro v hv hveq
  cases hv with
  | shell u _ hle =>
    subst hveq
    dsimp [vslotDist2, slotDist] at hle
    omega
  | step a b _ hedge _ =>
    subst hveq
    rcases hedge with ⟨i₁, i₂, p, _, _, _, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨i, j, d, hfc, hrel, hpair⟩
    · rcases hpair with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> cases hbad
    · by_cases hlt : p < pY
      · exact False.elim (hpY_min p hp0 hlt hfm)
      · rcases hpair with ⟨_, hjb⟩ | ⟨_, hjb⟩
        · have hj2 : j₂.val = g := (congrArg Fin.val (Sum.inr.inj hjb)).symm
          omega
        · have hj1 : j₁.val = g := (congrArg Fin.val (Sum.inr.inj hjb)).symm
          omega
    · rcases hpair with ⟨_, hjb⟩ | ⟨_, hbad⟩
      · have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj hjb)).symm
        have hxg_lo : 0 ≤ (g : Int) + d := by omega
        have hxg_hi : (g : Int) + d < mX := by omega
        rcases r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc hg_lo hg_hi hxg_lo hxg_hi with
          ⟨hsc, hhg⟩
        exact ⟨d, hsc, hhg, hxg_lo, hxg_hi⟩
      · cases hbad

private theorem r3c2_gap_star_exists_cross {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY)
    (hg_mY : g < mY) (hg_st : Y ⟨g, hg_mY⟩ = .star) :
    ∃ d : Int, StarCrossShift X Y d ∧ HitsGap mY mX pY (-d) ∧
      0 ≤ (g : Int) + d ∧ (g : Int) + d < mX := by
  rcases hinv.hstarX with ⟨i0, hi0⟩
  have hsc := hinv.hsconn (.inl i0) (.inr ⟨g, hg_mY⟩) hi0 hg_st
  suffices h : ∀ {u v : VSlot mX mY}, StarConn X Y u v → u = .inl i0 → v = .inr ⟨g, hg_mY⟩ →
      ∃ d : Int, StarCrossShift X Y d ∧ HitsGap mY mX pY (-d) ∧
        0 ≤ (g : Int) + d ∧ (g : Int) + d < mX from h hsc rfl rfl
  intro u v hconn hueq hveq
  cases hconn with
  | refl =>
    rw [hueq] at hveq; cases hveq
  | step _ hedge _ =>
    subst hveq
    rcases hedge with ⟨i₁, i₂, p, _, _, _, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨i, j, d, hfc, hrel, hpair⟩
    · rcases hpair with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> cases hbad
    · by_cases hlt : p < pY
      · exact False.elim (hpY_min p hp0 hlt hfm)
      · rcases hpair with ⟨_, hjb⟩ | ⟨_, hjb⟩
        · have hj2 : j₂.val = g := (congrArg Fin.val (Sum.inr.inj hjb)).symm
          omega
        · have hj1 : j₁.val = g := (congrArg Fin.val (Sum.inr.inj hjb)).symm
          omega
    · rcases hpair with ⟨_, hjb⟩ | ⟨_, hbad⟩
      · have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj hjb)).symm
        have hxg_lo : 0 ≤ (g : Int) + d := by omega
        have hxg_hi : (g : Int) + d < mX := by omega
        rcases r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc hg_lo hg_hi hxg_lo hxg_hi with
          ⟨hsc_d, hhg⟩
        exact ⟨d, hsc_d, hhg, hxg_lo, hxg_hi⟩
      · cases hbad

private theorem r3c2_x_mid_exists_cross {mX mY q dstar pY d₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hmXd2 : mX - d₂ ≤ mY - pY)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < p)
    {x : Nat} (hx_lo : mY - pY ≤ x) (hx_hi : x ≤ mX - 1 - (mY - pY))
    (hx_mX : x < mX)
    (hr : Reach2 X Y dstar (.inl ⟨x, hx_mX⟩)) :
    ∃ d : Int, StarCrossShift X Y d ∧
      0 ≤ (x : Int) - d ∧ (x : Int) - d < mY := by
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  suffices h : ∀ {v : VSlot mX mY}, Reach2 X Y dstar v → v = .inl ⟨x, hx_mX⟩ →
      ∃ d : Int, StarCrossShift X Y d ∧
        0 ≤ (x : Int) - d ∧ (x : Int) - d < mY from h hr rfl
  intro v hv hveq
  cases hv with
  | shell u _ hle =>
    subst hveq
    dsimp [vslotDist2, slotDist] at hle
    omega
  | step a b _ hedge _ =>
    subst hveq
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, _, _, _, hpair⟩ |
        ⟨i, j, d, hfc, hrel, hpair⟩
    · have hp_gt : d₂ < p := hp_bnd p hp0 hfm
      rcases hpair with ⟨_, hib⟩ | ⟨_, hib⟩
      · have hi2 : i₂.val = x := (congrArg Fin.val (Sum.inl.inj hib)).symm
        omega
      · have hi1 : i₁.val = x := (congrArg Fin.val (Sum.inl.inj hib)).symm
        omega
    · rcases hpair with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> cases hbad
    · rcases hpair with ⟨_, hbad⟩ | ⟨_, hib⟩
      · cases hbad
      · have hix : i.val = x := (congrArg Fin.val (Sum.inl.inj hib)).symm
        have hyd_lo : 0 ≤ (x : Int) - d := by omega
        have hyd_hi : (x : Int) - d < mY := by omega
        have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
          by_cases h0 : 0 ≤ d
          · by_cases hle : d ≤ (mX : Int) - mY
            · exact False.elim (r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc)
            · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        rcases hSY with ⟨_, _, hfmY, j_st, hj_st_bnd, hst⟩
        have hst2 : Y ⟨j_st + pY, hj_st_bnd⟩ = .star := by
          rw [← hfmY j_st hj_st_bnd]; exact hst
        have hjd1 := hinv.hmin.2 (.inr ⟨j_st, by omega⟩) hst
        have hjd2 := hinv.hmin.2 (.inr ⟨j_st + pY, hj_st_bnd⟩) hst2
        dsimp [vslotDist2, slotDist] at hjd1 hjd2
        rcases hnot_mid with hd_L | hd_R
        · have hj2_x : 0 ≤ ((j_st + pY : Nat) : Int) + d ∧ ((j_st + pY : Nat) : Int) + d < mX := by
            omega
          let x2 : Nat := ((j_st + pY : Nat) + d).toNat
          have hx2 : x2 < mX := by dsimp [x2]; omega
          have he := hfc.2 x2 hx2 (j_st + pY) hj_st_bnd (by dsimp [x2]; omega)
          have hst_x : X ⟨x2, hx2⟩ = .star := by rw [he]; exact hst2
          exact ⟨d, ⟨hfc, ⟨x2, hx2⟩, ⟨j_st + pY, hj_st_bnd⟩, by dsimp [x2]; omega, hst_x, hst2⟩,
            hyd_lo, hyd_hi⟩
        · have hj1_lt : j_st < mY := by omega
          have hj1_x : 0 ≤ (j_st : Int) + d ∧ (j_st : Int) + d < mX := by omega
          let x1 : Nat := (j_st + d).toNat
          have hx1 : x1 < mX := by dsimp [x1]; omega
          have he := hfc.2 x1 hx1 j_st hj1_lt (by dsimp [x1]; omega)
          have hst_x : X ⟨x1, hx1⟩ = .star := by rw [he]; exact hst
          exact ⟨d, ⟨hfc, ⟨x1, hx1⟩, ⟨j_st, hj1_lt⟩, by dsimp [x1]; omega, hst_x, hst⟩,
            hyd_lo, hyd_hi⟩

/-! ### Part 2: Unconditional `r4Y'` Contraction Helpers (`HasMinStarDist2`, `SoftReach2`, `SoftStarConn`) -/

theorem r3c2_min_new {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hSY : StarYYShift Y dstar pY) :
    HasMinStarDist2 X (r4Y' pY Y) dstar := by
  have hrem := r3c2_rem_ge hmin hSY
  rcases hSY with ⟨_, _, hfmY, j_st, hj_st_bnd, hst_j⟩
  have hmin_ge : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u = .star →
      dstar ≤ vslotDist2 mX (mY - pY) u := by
    intro u hu
    cases u with
    | inl i => exact hmin.2 (.inl i) hu
    | inr j =>
      have hst : Y ⟨j.val, by omega⟩ = .star := hu
      have hst2 : Y ⟨j.val + pY, by omega⟩ = .star := by
        have he := hfmY j.val (by omega)
        rw [← he]; exact hst
      have hd1 := hmin.2 (.inr ⟨j.val, by omega⟩) hst
      have hd2 := hmin.2 (.inr ⟨j.val + pY, by omega⟩) hst2
      dsimp [vslotDist2, slotDist] at hd1 hd2 ⊢
      omega
  refine ⟨?_, hmin_ge⟩
  rcases hmin.1 with ⟨u, hust, hud⟩
  cases u with
  | inl i => exact ⟨.inl i, hust, hud⟩
  | inr j =>
    dsimp [pairAt, vslotDist2, slotDist] at hust hud
    by_cases hj_lo : j.val < mY - pY
    · exact ⟨.inr ⟨j.val, hj_lo⟩, hust, by dsimp [vslotDist2, slotDist]; omega⟩
    · have hj_hi : pY ≤ j.val := by
        have hj_bnd1 := hmin.2 (.inr ⟨j_st, by omega⟩) hst_j
        have hj_bnd2 := hmin.2 (.inr ⟨j_st + pY, hj_st_bnd⟩) (by
          have he := hfmY j_st hj_st_bnd
          dsimp [pairAt]; rw [← he]; exact hst_j)
        dsimp [vslotDist2, slotDist] at hj_bnd1 hj_bnd2
        omega
      have hj_sub : j.val - pY < mY - pY := by omega
      have hst_sub : Y ⟨j.val - pY, by omega⟩ = .star := by
        have he := hfmY (j.val - pY) (by omega)
        have hidx : (⟨(j.val - pY) + pY, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at he
        rw [he]; exact hust
      exact ⟨.inr ⟨j.val - pY, hj_sub⟩, hst_sub, by dsimp [vslotDist2, slotDist]; omega⟩

private theorem r3c2_hsfc_L {mX mY q pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (hfc : FullMatchCross X Y delta) :
    SoftFullMatchCross X (r4Y' pY Y) delta := fun x hx y hy hrel =>
  hfc.2 x hx y (by omega) hrel

private theorem r3c2_hsfc_R {mX mY q pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpY : pY ≤ mY) (hfmY : FullMatch1 Y pY) {delta : Int} (hfc : FullMatchCross X Y delta) :
    SoftFullMatchCross X (r4Y' pY Y) (delta + pY) := fun x hx y hy hrel => by
  have he := hfmY y (by omega)
  dsimp [r4Y']
  rw [he]
  exact hfc.2 x hx (y + pY) (by omega) (by omega)

private theorem r3c2_lr_cross_makes_fm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) {dL dR : Int} (hdL : dL < 0) (hdR : (mX : Int) - mY < dR)
    (hcL : FullMatchCross X Y dL) (hcR : FullMatchCross X Y dR) :
    FullMatch1 X (dR - dL).toNat := by
  let p : Nat := (dR - dL).toNat
  have hp_eq : (p : Int) = dR - dL := by dsimp [p]; omega
  intro u hu
  let ju : Nat := ((u : Int) - dL).toNat
  have hju_lt : ju < mY := by dsimp [ju]; omega
  have heL := hcL.2 u (by omega) ju hju_lt (by dsimp [ju]; omega)
  have heR := hcR.2 (u + p) hu ju hju_lt (by dsimp [ju]; omega)
  exact heL.trans heR.symm

private theorem r3c2_X_walk_between {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmYX : mY ≤ mX) (hSY : StarYYShift Y dstar pY)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hnqX : ∀ i : Fin mX, X i ≠ .qmark)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY)
    {d₁ d₂ : Int} (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hx1_lo : 0 ≤ (g : Int) + d₁) (hx1_hi : (g : Int) + d₁ < mX)
    (hx2_lo : 0 ≤ (g : Int) + d₂) (hx2_hi : (g : Int) + d₂ < mX) :
    SoftReach2 X (r4Y' pY Y) dstar (.inl ⟨(g + d₁).toNat, by omega⟩) →
    SoftReach2 X (r4Y' pY Y) dstar (.inl ⟨(g + d₂).toNat, by omega⟩) := by
  intro hr1
  rcases r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc1 hg_lo hg_hi hx1_lo hx1_hi with ⟨hsc1, hg1⟩
  rcases r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc2 hg_lo hg_hi hx2_lo hx2_hi with ⟨hsc2, hg2⟩
  by_cases heq : d₁ = d₂
  · subst heq; exact hr1
  · have hnot1 : ¬ (0 ≤ d₁ ∧ d₁ ≤ (mX : Int) - mY) := fun ⟨h0, hle⟩ =>
      r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc1
    have hnot2 : ¬ (0 ≤ d₂ ∧ d₂ ≤ (mX : Int) - mY) := fun ⟨h0, hle⟩ =>
      r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc2
    have hnsame : ¬ SameRegion mY mX (-d₁) (-d₂) := by
      rcases Int.lt_trichotomy d₁ d₂ with hlt | heq' | hgt
      · intro hsr
        have hsr' : SameRegion mY mX (-d₂) (-d₁) := by
          rcases hsr with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
        exact huniq (-d₂) (-d₁) (by omega)
          (r3c2_starCrossShift_swap hsc2) (r3c2_starCrossShift_swap hsc1) hg2 hg1 hsr'
      · exact absurd heq' heq
      · exact huniq (-d₁) (-d₂) (by omega)
          (r3c2_starCrossShift_swap hsc1) (r3c2_starCrossShift_swap hsc2) hg1 hg2
    by_cases hd1L : d₁ < 0
    · by_cases hd2R : (mX : Int) - mY < d₂
      · have hfmX := r3c2_lr_cross_makes_fm hmYX hd1L hd2R hfc1 hfc2
        let p : Nat := (d₂ - d₁).toNat
        have hp0 : 0 < p := by dsimp [p]; omega
        have hstep := softReach2_walk_X_r X (r4Y' pY Y) hp0 hfmX hnqX 1
          (g + d₁).toNat (by dsimp [p]; omega) hr1
        have hidx : (⟨(g + d₁).toNat + 1 * p, by dsimp [p]; omega⟩ : Fin mX) =
            ⟨(g + d₂).toNat, by omega⟩ := Fin.ext (by dsimp [p]; omega)
        rwa [hidx] at hstep
      · exfalso
        have hd2L : d₂ < 0 := by omega
        exact hnsame (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · have hd1R : (mX : Int) - mY < d₁ := by omega
      have hd2L : d₂ < 0 := by
        by_cases hd2_neg : d₂ < 0
        · exact hd2_neg
        · exfalso
          have hd2R : (mX : Int) - mY < d₂ := by omega
          exact hnsame (Or.inl ⟨by omega, by omega⟩)
      have hfmX := r3c2_lr_cross_makes_fm hmYX hd2L hd1R hfc2 hfc1
      let p : Nat := (d₁ - d₂).toNat
      have hp0 : 0 < p := by dsimp [p]; omega
      have hstep := softReach2_walk_X_l X (r4Y' pY Y) hp0 hfmX hnqX 1
        (g + d₁).toNat (by dsimp [p]; omega) (by omega) hr1
      have hidx : (⟨(g + d₁).toNat - 1 * p, by dsimp [p]; omega⟩ : Fin mX) =
          ⟨(g + d₂).toNat, by omega⟩ := Fin.ext (by dsimp [p]; omega)
      rwa [hidx] at hstep

private def R3c2ReachProp {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar pY : Nat) : VSlot mX mY → Prop
  | .inl i => SoftReach2 X (r4Y' pY Y) dstar (.inl i)
  | .inr j =>
    if _ : j.val < mY - pY then
      SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j.val, by omega⟩)
    else if _ : pY ≤ j.val then
      SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j.val - pY, by omega⟩)
    else
      ∀ d : Int, FullMatchCross X Y d →
        ∀ (_ : 0 ≤ (j.val : Int) + d) (_ : (j.val : Int) + d < mX),
        SoftReach2 X (r4Y' pY Y) dstar (.inl ⟨((j.val : Int) + d).toNat, by omega⟩)

private theorem r3c2_reachProp_lo {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {j : Fin mY} (h : j.val < mY - pY) :
    R3c2ReachProp X Y dstar pY (.inr j) ↔
      SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j.val, h⟩) := by
  dsimp [R3c2ReachProp]; split <;> first | exact Iff.rfl | (exfalso; omega)

private theorem r3c2_reachProp_hi {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {j : Fin mY} (hn : ¬ j.val < mY - pY) (h : pY ≤ j.val) (hb : j.val - pY < mY - pY) :
    R3c2ReachProp X Y dstar pY (.inr j) ↔
      SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j.val - pY, hb⟩) := by
  dsimp [R3c2ReachProp]
  split
  · exfalso; omega
  · exact Iff.rfl

private theorem r3c2_reachProp_mid {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {j : Fin mY} (h1 : mY - pY ≤ j.val) (h2 : j.val < pY) :
    R3c2ReachProp X Y dstar pY (.inr j) ↔
      ∀ d : Int, FullMatchCross X Y d →
        ∀ (_ : 0 ≤ (j.val : Int) + d) (_ : (j.val : Int) + d < mX),
        SoftReach2 X (r4Y' pY Y) dstar (.inl ⟨((j.val : Int) + d).toNat, by omega⟩) := by
  dsimp [R3c2ReachProp]
  split
  · exfalso; omega
  · split <;> first | (exfalso; omega) | exact Iff.rfl

private theorem r3c2_reach2_inv_core {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (_hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hgap_walk : ∀ {jv : Fin mY} {d d' : Int},
      mY - pY ≤ jv.val → jv.val < pY →
      FullMatchCross X Y d → FullMatchCross X Y d' →
      ∀ (hd0 : 0 ≤ (jv.val : Int) + d) (hdM : (jv.val : Int) + d < mX)
        (hd0' : 0 ≤ (jv.val : Int) + d') (hdM' : (jv.val : Int) + d' < mX),
      SoftReach2 X (r4Y' pY Y) dstar (.inl ⟨((jv.val : Int) + d).toNat, by omega⟩) →
      SoftReach2 X (r4Y' pY Y) dstar (.inl ⟨((jv.val : Int) + d').toNat, by omega⟩)) :
    ∀ {u : VSlot mX mY}, Reach2 X Y dstar u → R3c2ReachProp X Y dstar pY u := by
  have hrem_all := r3c2_rem_ge hinv.hmin hSY
  have hrem := hrem_all.1
  have hpY_pos : 0 < pY := by omega
  have hfmY : FullMatch1 Y pY := hSY.2.2.1
  have hnqY' : ∀ j : Fin (mY - pY), r4Y' pY Y j ≠ .qmark := fun j =>
    hinv.hnq (.inr ⟨j.val, by omega⟩)
  let Y' := r4Y' pY Y
  intro u hr
  induction hr with
  | shell u hnq hle =>
    cases u with
    | inl i => exact SoftReach2.shell (.inl i) hnq hle
    | inr j =>
      dsimp [vslotDist2, slotDist] at hle
      by_cases hj_lo : j.val < mY - pY
      · exact (r3c2_reachProp_lo hj_lo).mpr
          (SoftReach2.shell (.inr ⟨j.val, hj_lo⟩) hnq (by dsimp [vslotDist2, slotDist]; omega))
      · have hj_hi : pY ≤ j.val := by omega
        have hb : j.val - pY < mY - pY := by omega
        exact (r3c2_reachProp_hi hj_lo hj_hi hb).mpr
          (SoftReach2.shell (.inr ⟨j.val - pY, hb⟩) (hnqY' ⟨j.val - pY, hb⟩)
            (by dsimp [vslotDist2, slotDist]; omega))
  | step u v _ hedge hnq_v ih =>
    cases u with
    | inl iu =>
      dsimp [R3c2ReachProp] at ih
      cases v with
      | inl iv =>
        rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
            ⟨j₁, j₂, p, _, _, _, hpair⟩ |
            ⟨i, j, d, _, _, hpair⟩
        · have hpair' : (Sum.inl iu : VSlot mX (mY - pY)) = .inl i₁ ∧ (Sum.inl iv : VSlot mX (mY - pY)) = .inl i₂ ∨
              (Sum.inl iu : VSlot mX (mY - pY)) = .inl i₂ ∧ (Sum.inl iv : VSlot mX (mY - pY)) = .inl i₁ := by
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Sum.inl (Sum.inl.inj h1), congrArg Sum.inl (Sum.inl.inj h2)⟩
            · exact Or.inr ⟨congrArg Sum.inl (Sum.inl.inj h1), congrArg Sum.inl (Sum.inl.inj h2)⟩
          have hedge' : SoftEdge X Y' (.inl iu) (.inl iv) :=
            Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, hpair'⟩
          exact SoftReach2.step (.inl iu) (.inl iv) ih hedge' hnq_v
        · rcases hpair with ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
        · rcases hpair with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;> cases hbad
      | inr jv =>
        rcases hedge with ⟨i₁, i₂, p, _, _, _, hpair⟩ |
            ⟨j₁, j₂, p, _, _, _, hpair⟩ |
            ⟨i, j, d, hfc, hrel, hpair⟩
        · rcases hpair with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> cases hbad
        · rcases hpair with ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
        · rcases hpair with ⟨hiu, hjv⟩ | ⟨hbad, _⟩
          · obtain hiu' := Sum.inl.inj hiu; obtain hjv' := Sum.inr.inj hjv
            subst hiu'; subst hjv'
            by_cases hj_lo : jv.val < mY - pY
            · have hedge' : SoftEdge X Y' (.inl iu) (.inr ⟨jv.val, hj_lo⟩) :=
                Or.inr (Or.inr ⟨iu, ⟨jv.val, hj_lo⟩, d, r3c2_hsfc_L hfc, hrel, Or.inl ⟨rfl, rfl⟩⟩)
              exact (r3c2_reachProp_lo hj_lo).mpr
                (SoftReach2.step (.inl iu) (.inr ⟨jv.val, hj_lo⟩) ih hedge' (hnqY' ⟨jv.val, hj_lo⟩))
            · by_cases hj_hi : pY ≤ jv.val
              · have hb : jv.val - pY < mY - pY := by omega
                have hedge' : SoftEdge X Y' (.inl iu) (.inr ⟨jv.val - pY, hb⟩) :=
                  Or.inr (Or.inr ⟨iu, ⟨jv.val - pY, hb⟩, d + pY, r3c2_hsfc_R (by omega) hfmY hfc,
                    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
                exact (r3c2_reachProp_hi hj_lo hj_hi hb).mpr
                  (SoftReach2.step (.inl iu) (.inr ⟨jv.val - pY, hb⟩) ih hedge' (hnqY' ⟨jv.val - pY, hb⟩))
              · apply (r3c2_reachProp_mid (by omega) (by omega)).mpr
                intro d' hfc' hx'_lo hx'_hi
                have hi_eq : (⟨((jv.val : Int) + d).toNat, by omega⟩ : Fin mX) = iu :=
                  Fin.ext (by dsimp; omega)
                have ih' : SoftReach2 X Y' dstar (.inl ⟨((jv.val : Int) + d).toNat, by omega⟩) := by
                  rw [hi_eq]; exact ih
                exact hgap_walk (by omega) (by omega) hfc hfc' (by omega) (by omega) hx'_lo hx'_hi ih'
          · cases hbad
    | inr ju =>
      cases v with
      | inl iv =>
        rcases hedge with ⟨i₁, i₂, p, _, _, _, hpair⟩ |
            ⟨j₁, j₂, p, _, _, _, hpair⟩ |
            ⟨i, j, d, hfc, hrel, hpair⟩
        · rcases hpair with ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
        · rcases hpair with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> cases hbad
        · rcases hpair with ⟨hbad, _⟩ | ⟨hju, hiv⟩
          · cases hbad
          · obtain hju' := Sum.inr.inj hju; obtain hiv' := Sum.inl.inj hiv
            subst hju'; subst hiv'
            by_cases hj_lo : ju.val < mY - pY
            · have ih' := (r3c2_reachProp_lo hj_lo).mp ih
              have hedge' : SoftEdge X Y' (.inr ⟨ju.val, hj_lo⟩) (.inl iv) :=
                Or.inr (Or.inr ⟨iv, ⟨ju.val, hj_lo⟩, d, r3c2_hsfc_L hfc, hrel, Or.inr ⟨rfl, rfl⟩⟩)
              exact SoftReach2.step _ (.inl iv) ih' hedge' hnq_v
            · by_cases hj_hi : pY ≤ ju.val
              · have hb : ju.val - pY < mY - pY := by omega
                have ih' := (r3c2_reachProp_hi hj_lo hj_hi hb).mp ih
                have hedge' : SoftEdge X Y' (.inr ⟨ju.val - pY, hb⟩) (.inl iv) :=
                  Or.inr (Or.inr ⟨iv, ⟨ju.val - pY, hb⟩, d + pY, r3c2_hsfc_R (by omega) hfmY hfc,
                    by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                exact SoftReach2.step _ (.inl iv) ih' hedge' hnq_v
              · have ih' := (r3c2_reachProp_mid (by omega) (by omega)).mp ih
                have hres := ih' d hfc (by omega) (by omega)
                have hi_eq : (⟨((ju.val : Int) + d).toNat, by omega⟩ : Fin mX) = iv :=
                  Fin.ext (by dsimp; omega)
                rwa [← hi_eq]
      | inr jv =>
        rcases hedge with ⟨i₁, i₂, p, _, _, _, hpair⟩ |
            ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
            ⟨i, j, d, _, _, hpair⟩
        · rcases hpair with ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
        · have hpm : p < mY := by omega
          have hy_split' := r4y_Y_to_Yp_fm hpY_pos hfmY hpY_min hp0 hpm hfm
          rcases hy_split' with hp_eq | ⟨hgt, hm_lt, hfm'⟩ | ⟨hgt, hm_le, hdvd⟩
          · rcases hpair with ⟨hju, hjv⟩ | ⟨hju, hjv⟩
            · obtain hju' := Sum.inr.inj hju; obtain hjv' := Sum.inr.inj hjv
              subst hju'; subst hjv'
              have hj1_lo : ju.val < mY - pY := by omega
              have ih' := (r3c2_reachProp_lo hj1_lo).mp ih
              by_cases hj2_lo : jv.val < mY - pY
              · have hfm_pY : FullMatch1 Y' pY := fun a ha => by
                  dsimp [Y', r4Y']; exact hfmY a (by omega)
                have hedge' : SoftEdge X Y' (.inr ⟨ju.val, hj1_lo⟩) (.inr ⟨jv.val, hj2_lo⟩) :=
                  Or.inr (Or.inl ⟨⟨ju.val, hj1_lo⟩, ⟨jv.val, hj2_lo⟩, pY, hpY_pos, hfm_pY,
                    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
                exact (r3c2_reachProp_lo hj2_lo).mpr
                  (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val, hj2_lo⟩))
              · have hj2_hi : pY ≤ jv.val := by omega
                have hb2 : jv.val - pY < mY - pY := by omega
                have hfin : (⟨jv.val - pY, hb2⟩ : Fin (mY - pY)) = ⟨ju.val, hj1_lo⟩ :=
                  Fin.ext (by dsimp; omega)
                exact (r3c2_reachProp_hi hj2_lo hj2_hi hb2).mpr (by rwa [hfin])
            · obtain hju' := Sum.inr.inj hju; obtain hjv' := Sum.inr.inj hjv
              subst hju'; subst hjv'
              have hj1_lo : jv.val < mY - pY := by omega
              by_cases hj2_lo : ju.val < mY - pY
              · have ih' := (r3c2_reachProp_lo hj2_lo).mp ih
                have hfm_pY : FullMatch1 Y' pY := fun a ha => by
                  dsimp [Y', r4Y']; exact hfmY a (by omega)
                have hedge' : SoftEdge X Y' (.inr ⟨ju.val, hj2_lo⟩) (.inr ⟨jv.val, hj1_lo⟩) :=
                  Or.inr (Or.inl ⟨⟨jv.val, hj1_lo⟩, ⟨ju.val, hj2_lo⟩, pY, hpY_pos, hfm_pY,
                    by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                exact (r3c2_reachProp_lo hj1_lo).mpr
                  (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val, hj1_lo⟩))
              · have hj2_hi : pY ≤ ju.val := by omega
                have hb2 : ju.val - pY < mY - pY := by omega
                have ih' := (r3c2_reachProp_hi hj2_lo hj2_hi hb2).mp ih
                have hfin : (⟨ju.val - pY, hb2⟩ : Fin (mY - pY)) = ⟨jv.val, hj1_lo⟩ :=
                  Fin.ext (by dsimp; omega)
                exact (r3c2_reachProp_lo hj1_lo).mpr (by rwa [← hfin])
          · rcases hpair with ⟨hju, hjv⟩ | ⟨hju, hjv⟩
            · obtain hju' := Sum.inr.inj hju; obtain hjv' := Sum.inr.inj hjv
              subst hju'; subst hjv'
              have hj1_lo : ju.val < mY - pY := by omega
              have hj2_hi : pY ≤ jv.val := by omega
              have hj2_nlo : ¬ jv.val < mY - pY := by omega
              have hb2 : jv.val - pY < mY - pY := by omega
              have ih' := (r3c2_reachProp_lo hj1_lo).mp ih
              have hedge' : SoftEdge X Y' (.inr ⟨ju.val, hj1_lo⟩) (.inr ⟨jv.val - pY, hb2⟩) :=
                Or.inr (Or.inl ⟨⟨ju.val, hj1_lo⟩, ⟨jv.val - pY, hb2⟩, p - pY, by omega, hfm',
                  by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
              exact (r3c2_reachProp_hi hj2_nlo hj2_hi hb2).mpr
                (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val - pY, hb2⟩))
            · obtain hju' := Sum.inr.inj hju; obtain hjv' := Sum.inr.inj hjv
              subst hju'; subst hjv'
              have hj1_lo : jv.val < mY - pY := by omega
              have hj2_hi : pY ≤ ju.val := by omega
              have hj2_nlo : ¬ ju.val < mY - pY := by omega
              have hb2 : ju.val - pY < mY - pY := by omega
              have ih' := (r3c2_reachProp_hi hj2_nlo hj2_hi hb2).mp ih
              have hedge' : SoftEdge X Y' (.inr ⟨ju.val - pY, hb2⟩) (.inr ⟨jv.val, hj1_lo⟩) :=
                Or.inr (Or.inl ⟨⟨jv.val, hj1_lo⟩, ⟨ju.val - pY, hb2⟩, p - pY, by omega, hfm',
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
              exact (r3c2_reachProp_lo hj1_lo).mpr
                (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val, hj1_lo⟩))
          · have hfm_sub : FullMatch1 Y' (p - pY) := by
              intro a ha
              have ha_mY : a + p < mY := by omega
              have ha_pY : Y' ⟨a + (p - pY), ha⟩ = Y ⟨a + p, ha_mY⟩ := by
                have he := hfmY (a + (p - pY)) (by omega)
                have hidx : (⟨a + (p - pY) + pY, by omega⟩ : Fin mY) = ⟨a + p, ha_mY⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at he
                dsimp [Y', r4Y']
                exact he
              rcases hdvd with ⟨k, hk⟩
              have hk' : k * pY = p := by rw [hk, Nat.mul_comm]
              have he_k := fullMatch1_mul_eq hfmY k a (by rw [hk']; omega)
              have hidx2 : (⟨a + k * pY, by omega⟩ : Fin mY) =
                  ⟨a + p, ha_mY⟩ := Fin.ext (by dsimp; rw [hk'])
              rw [hidx2] at he_k
              dsimp [Y', r4Y'] at ha_pY ⊢
              rw [ha_pY, he_k]
            rcases hpair with ⟨hju, hjv⟩ | ⟨hju, hjv⟩
            · obtain hju' := Sum.inr.inj hju; obtain hjv' := Sum.inr.inj hjv
              subst hju'; subst hjv'
              by_cases hj1_lo : ju.val < mY - pY
              · have ih' := (r3c2_reachProp_lo hj1_lo).mp ih
                by_cases hj2_lo : jv.val < mY - pY
                · have hfm_p : FullMatch1 Y' p := fun a ha => by
                    dsimp [Y', r4Y']; exact hfm a (by omega)
                  have hedge' : SoftEdge X Y' (.inr ⟨ju.val, hj1_lo⟩) (.inr ⟨jv.val, hj2_lo⟩) :=
                    Or.inr (Or.inl ⟨⟨ju.val, hj1_lo⟩, ⟨jv.val, hj2_lo⟩, p, hp0, hfm_p,
                      by dsimp; exact hj, Or.inl ⟨rfl, rfl⟩⟩)
                  exact (r3c2_reachProp_lo hj2_lo).mpr
                    (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val, hj2_lo⟩))
                · have hj2_hi : pY ≤ jv.val := by omega
                  have hb2 : jv.val - pY < mY - pY := by omega
                  have hedge' : SoftEdge X Y' (.inr ⟨ju.val, hj1_lo⟩) (.inr ⟨jv.val - pY, hb2⟩) :=
                    Or.inr (Or.inl ⟨⟨ju.val, hj1_lo⟩, ⟨jv.val - pY, hb2⟩, p - pY, by omega, hfm_sub,
                      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
                  exact (r3c2_reachProp_hi hj2_lo hj2_hi hb2).mpr
                    (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val - pY, hb2⟩))
              · have hj1_hi : pY ≤ ju.val := by omega
                have hj2_hi : pY ≤ jv.val := by omega
                have hj2_nlo : ¬ jv.val < mY - pY := by omega
                have hb1 : ju.val - pY < mY - pY := by omega
                have hb2 : jv.val - pY < mY - pY := by omega
                have ih' := (r3c2_reachProp_hi hj1_lo hj1_hi hb1).mp ih
                have hfm_p : FullMatch1 Y' p := fun a ha => by
                  have he1 := hfmY a (by omega)
                  have he2 := hfmY (a + p) (by omega)
                  have he3 := hfm (a + pY) (by omega)
                  have hidx : (⟨a + pY + p, by omega⟩ : Fin mY) = ⟨a + p + pY, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at he3
                  dsimp [Y', r4Y']
                  rw [he1, he2]; exact he3
                have hedge' : SoftEdge X Y' (.inr ⟨ju.val - pY, hb1⟩) (.inr ⟨jv.val - pY, hb2⟩) :=
                  Or.inr (Or.inl ⟨⟨ju.val - pY, hb1⟩, ⟨jv.val - pY, hb2⟩, p, hp0, hfm_p,
                    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
                exact (r3c2_reachProp_hi hj2_nlo hj2_hi hb2).mpr
                  (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val - pY, hb2⟩))
            · obtain hju' := Sum.inr.inj hju; obtain hjv' := Sum.inr.inj hjv
              subst hju'; subst hjv'
              by_cases hj2_lo : jv.val < mY - pY
              · by_cases hj1_lo : ju.val < mY - pY
                · have ih' := (r3c2_reachProp_lo hj1_lo).mp ih
                  have hfm_p : FullMatch1 Y' p := fun a ha => by
                    dsimp [Y', r4Y']; exact hfm a (by omega)
                  have hedge' : SoftEdge X Y' (.inr ⟨ju.val, hj1_lo⟩) (.inr ⟨jv.val, hj2_lo⟩) :=
                    Or.inr (Or.inl ⟨⟨jv.val, hj2_lo⟩, ⟨ju.val, hj1_lo⟩, p, hp0, hfm_p,
                      by dsimp; exact hj, Or.inr ⟨rfl, rfl⟩⟩)
                  exact (r3c2_reachProp_lo hj2_lo).mpr
                    (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val, hj2_lo⟩))
                · have hj1_hi : pY ≤ ju.val := by omega
                  have hb1 : ju.val - pY < mY - pY := by omega
                  have ih' := (r3c2_reachProp_hi hj1_lo hj1_hi hb1).mp ih
                  have hedge' : SoftEdge X Y' (.inr ⟨ju.val - pY, hb1⟩) (.inr ⟨jv.val, hj2_lo⟩) :=
                    Or.inr (Or.inl ⟨⟨jv.val, hj2_lo⟩, ⟨ju.val - pY, hb1⟩, p - pY, by omega, hfm_sub,
                      by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                  exact (r3c2_reachProp_lo hj2_lo).mpr
                    (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val, hj2_lo⟩))
              · have hj2_hi : pY ≤ jv.val := by omega
                have hb2 : jv.val - pY < mY - pY := by omega
                have hj1_nlo : ¬ ju.val < mY - pY := by omega
                have hj1_hi : pY ≤ ju.val := by omega
                have hb1 : ju.val - pY < mY - pY := by omega
                have ih' := (r3c2_reachProp_hi hj1_nlo hj1_hi hb1).mp ih
                have hfm_p : FullMatch1 Y' p := fun a ha => by
                  have he1 := hfmY a (by omega)
                  have he2 := hfmY (a + p) (by omega)
                  have he3 := hfm (a + pY) (by omega)
                  have hidx : (⟨a + pY + p, by omega⟩ : Fin mY) = ⟨a + p + pY, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at he3
                  dsimp [Y', r4Y']
                  rw [he1, he2]; exact he3
                have hedge' : SoftEdge X Y' (.inr ⟨ju.val - pY, hb1⟩) (.inr ⟨jv.val - pY, hb2⟩) :=
                  Or.inr (Or.inl ⟨⟨jv.val - pY, hb2⟩, ⟨ju.val - pY, hb1⟩, p, hp0, hfm_p,
                    by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                exact (r3c2_reachProp_hi hj2_lo hj2_hi hb2).mpr
                  (SoftReach2.step _ _ ih' hedge' (hnqY' ⟨jv.val - pY, hb2⟩))
        · rcases hpair with ⟨hbad, _⟩ | ⟨_, hbad⟩ <;> cases hbad

private theorem r3c2_reach2_inv {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b) :
    ∀ {u : VSlot mX mY}, Reach2 X Y dstar u → R3c2ReachProp X Y dstar pY u :=
  r3c2_reach2_inv_core hmYX hinv hSY hpY_min fun h1 h2 hfc hfc' hx1 hx2 hy1 hy2 ih' =>
    r3c2_X_walk_between hmYX hSY hno_mid huniq (fun i => hinv.hnq (.inl i))
      h1 h2 hfc hfc' hx1 hx2 hy1 hy2 ih'

private theorem r3c2_reach2_inv_empty {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hregA : pY ≤ mY - pY) :
    ∀ {u : VSlot mX mY}, Reach2 X Y dstar u → R3c2ReachProp X Y dstar pY u :=
  r3c2_reach2_inv_core hmYX hinv hSY hpY_min fun h1 h2 => False.elim (by omega)

private def R3c2StarProp {mX mY q : Nat} (pY : Nat) (X : PWord mX q) (Y : PWord mY q)
    (u₀ : VSlot mX (mY - pY)) : VSlot mX mY → Prop
  | .inl i => SoftStarConn X (r4Y' pY Y) u₀ (.inl i)
  | .inr j =>
    (∀ hj : j.val < mY - pY, SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j.val, hj⟩)) ∧
    (∀ hp : pY ≤ j.val, SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j.val - pY, by have := j.isLt; omega⟩)) ∧
    (mY - pY ≤ j.val → j.val < pY →
      ∃ (d : Int) (i : Fin mX), StarCrossShift X Y d ∧ HitsGap mY mX pY (-d) ∧
        (i.val : Int) = (j.val : Int) + d ∧ X i = .star ∧ SoftStarConn X (r4Y' pY Y) u₀ (.inl i))

private theorem r3c2_starConn_transfer_core {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (_hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hgap_inr : ∀ {u₀ : VSlot mX (mY - pY)} {i : Fin mX} {j : Fin mY} {d : Int},
      FullMatchCross X Y d → (i.val : Int) - d = (j.val : Int) →
      X i = .star → SoftStarConn X (r4Y' pY Y) u₀ (.inl i) →
      mY - pY ≤ j.val → j.val < pY →
      ∃ (d' : Int) (i' : Fin mX), StarCrossShift X Y d' ∧ HitsGap mY mX pY (-d') ∧
        (i'.val : Int) = (j.val : Int) + d' ∧ X i' = .star ∧ SoftStarConn X (r4Y' pY Y) u₀ (.inl i'))
    (hgap_inl : ∀ {u₀ : VSlot mX (mY - pY)} {i : Fin mX} {j : Fin mY} {d : Int},
      FullMatchCross X Y d → (i.val : Int) - d = (j.val : Int) → X i = .star →
      mY - pY ≤ j.val → j.val < pY →
      (∃ (d₁ : Int) (i₁ : Fin mX), StarCrossShift X Y d₁ ∧ HitsGap mY mX pY (-d₁) ∧
        (i₁.val : Int) = (j.val : Int) + d₁ ∧ X i₁ = .star ∧ SoftStarConn X (r4Y' pY Y) u₀ (.inl i₁)) →
      SoftStarConn X (r4Y' pY Y) u₀ (.inl i)) :
    ∀ u v : VSlot mX (mY - pY),
      pairAt X (r4Y' pY Y) u = .star → pairAt X (r4Y' pY Y) v = .star →
      SoftStarConn X (r4Y' pY Y) u v := by
  have hpY_pos : 0 < pY := by have := hSY.1; omega
  have hfmY : FullMatch1 Y pY := hSY.2.2.1
  have hpY_le : pY ≤ mY := by have := (r3c2_rem_ge hinv.hmin hSY).2.2; omega
  let Y' := r4Y' pY Y
  have hfmY'_pY : FullMatch1 Y' pY := fun j hj => by
    dsimp [Y', r4Y']
    exact hfmY j (by omega)
  have hY_st_ge : ∀ (j : Fin mY) (hj_ge : pY ≤ j.val), Y j = .star →
      Y' ⟨j.val - pY, by have := j.isLt; omega⟩ = .star := by
    intro j hj_ge hst
    have hj_lt := j.isLt
    dsimp [Y', r4Y']
    have h1 := hfmY (j.val - pY) (by omega)
    have hidx : (⟨j.val - pY + pY, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    exact h1.trans hst
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc
    induction hc with
    | refl h => exact h
    | step _ _ h => exact h
  have hinv_star : ∀ (u₀ : VSlot mX (mY - pY)),
      ∀ {a b : VSlot mX mY}, R3c2StarProp pY X Y u₀ a → StarConn X Y a b → R3c2StarProp pY X Y u₀ b := by
    intro u₀ a b ha hsc
    induction hsc with
    | refl _ => exact ha
    | @step x y hcx hedge hwy ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftStarConn.step ih
            (Or.inl ⟨i₁, i₂, p, hp0, hfm, hib, Or.inl ⟨rfl, rfl⟩⟩) hwy
        · exact SoftStarConn.step ih
            (Or.inl ⟨i₁, i₂, p, hp0, hfm, hib, Or.inr ⟨rfl, rfl⟩⟩) hwy
      · have hlt_mY : p < mY := by omega
        rcases r4y_Y_to_Yp_fm hpY_pos hfmY hpY_min hp0 hlt_mY hfm with
          hp_eq | ⟨hppY, hpm', hYp_fm⟩ | ⟨hppY, hpm', k, hpk⟩
        · have hj1_lt : j₁.val < mY - pY := by have := j₂.isLt; omega
          have hj2_ge : pY ≤ j₂.val := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨fun hj2_lt => ?_, fun _ => ?_, fun _ _ => by omega⟩
            · exact SoftStarConn.step (ih.1 hj1_lt)
                (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, pY, hpY_pos, hfmY'_pY,
                  by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                hwy
            · have hidx : (⟨j₁.val, hj1_lt⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [← hidx]; exact ih.1 hj1_lt
          · refine ⟨fun _ => ?_, fun hj1_ge => ?_, fun _ _ => by omega⟩
            · have hidx : (⟨j₂.val - pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [← hidx]; exact ih.2.1 hj2_ge
            · exact SoftStarConn.step (ih.2.1 hj2_ge)
                (Or.inr (Or.inl ⟨⟨j₁.val - pY, by omega⟩, ⟨j₂.val - pY, by omega⟩, pY, hpY_pos,
                  hfmY'_pY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hY_st_ge j₁ hj1_ge hwy)
        · have hj1_lt : j₁.val < mY - pY := by have := j₂.isLt; omega
          have hj2_ge : pY ≤ j₂.val := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hstep_ge : SoftStarConn X Y' u₀ (.inr ⟨j₂.val - pY, by omega⟩) :=
              SoftStarConn.step (ih.1 hj1_lt)
                (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm,
                  by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                (hY_st_ge j₂ hj2_ge hwy)
            refine ⟨fun hj2_lt => ?_, fun _ => hstep_ge, fun _ _ => by omega⟩
            exact SoftStarConn.step hstep_ge
              (Or.inr (Or.inl ⟨⟨j₂.val - pY, by omega⟩, ⟨j₂.val, hj2_lt⟩, pY, hpY_pos, hfmY'_pY,
                by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
              hwy
          · have hstep_lt : SoftStarConn X Y' u₀ (.inr ⟨j₁.val, hj1_lt⟩) :=
              SoftStarConn.step (ih.2.1 hj2_ge)
                (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm,
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                hwy
            refine ⟨fun _ => hstep_lt, fun hj1_ge => ?_, fun _ _ => by omega⟩
            exact SoftStarConn.step hstep_lt
              (Or.inr (Or.inl ⟨⟨j₁.val - pY, by omega⟩, ⟨j₁.val, hj1_lt⟩, pY, hpY_pos, hfmY'_pY,
                by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
              (hY_st_ge j₁ hj1_ge hwy)
        · have hpk' : k * pY = p := by rw [Nat.mul_comm]; exact hpk.symm
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hst1 := hstar_at hcx
            refine ⟨fun hj2_lt => ?_, fun hj2_ge => ?_, fun hg1 hg2 => by omega⟩
            · have hj1_lt : j₁.val < mY - pY := by omega
              have hidx : (⟨j₁.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val, hj2_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [← hidx]
              exact softStarConn_walk_Y_r X Y' hpY_pos hfmY'_pY u₀ k j₁.val (by omega) hst1 (ih.1 hj1_lt) (by omega)
            · have hj2_isLt := j₂.isLt
              by_cases hj1_lt : j₁.val < mY - pY
              · have hk1 : (k - 1) * pY + pY = p := by
                  rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                have hidx : (⟨j₁.val + (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_r X Y' hpY_pos hfmY'_pY u₀ (k - 1) j₁.val (by omega) hst1 (ih.1 hj1_lt) (by omega)
              · have hj1_ge : pY ≤ j₁.val := by
                  have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                  omega
                have hidx : (⟨(j₁.val - pY) + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_r X Y' hpY_pos hfmY'_pY u₀ k (j₁.val - pY) (by omega)
                  (hY_st_ge j₁ hj1_ge hst1) (ih.2.1 hj1_ge) (by omega)
          · have hst2 := hstar_at hcx
            refine ⟨fun hj1_lt => ?_, fun hj1_ge => ?_, fun hg1 hg2 => by omega⟩
            · by_cases hj2_lt : j₂.val < mY - pY
              · have hidx : (⟨j₂.val - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ :=
                Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_l X Y' hpY_pos hfmY'_pY u₀ k j₂.val (by omega) hj2_lt hst2 (ih.1 hj2_lt)
              · have hj2_ge : pY ≤ j₂.val := by
                  have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                  omega
                have hk1 : (k - 1) * pY + pY = p := by
                  rw [← hpk']; cases k with | zero => simp at hpk; omega | succ k' => simp [Nat.succ_mul]
                have hidx : (⟨(j₂.val - pY) - (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_l X Y' hpY_pos hfmY'_pY u₀ (k - 1) (j₂.val - pY) (by omega)
                  (by have := j₂.isLt; omega) (hY_st_ge j₂ hj2_ge hst2) (ih.2.1 hj2_ge)
            · have hj2_ge : pY ≤ j₂.val := by
                have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                have := j₂.isLt
                omega
              have hidx : (⟨(j₂.val - pY) - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val - pY, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [← hidx]
              exact softStarConn_walk_Y_l X Y' hpY_pos hfmY'_pY u₀ k (j₂.val - pY) (by omega)
                (by have := j₂.isLt; omega) (hY_st_ge j₂ hj2_ge hst2) (ih.2.1 hj2_ge)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨fun hj_lt => ?_, fun hj_ge => ?_, fun hg1 hg2 => ?_⟩
          · exact SoftStarConn.step ih
              (Or.inr (Or.inr ⟨i, ⟨j.val, hj_lt⟩, d, r3c2_hsfc_L hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
              hwy
          · exact SoftStarConn.step ih
              (Or.inr (Or.inr ⟨i, ⟨j.val - pY, by omega⟩, d + (pY : Int), r3c2_hsfc_R hpY_le hfmY hfc,
                by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
              (hY_st_ge j hj_ge hwy)
          · exact hgap_inr hfc hrel (hstar_at hcx) ih hg1 hg2
        · by_cases hj_lt : j.val < mY - pY
          · exact SoftStarConn.step (ih.1 hj_lt)
              (Or.inr (Or.inr ⟨i, ⟨j.val, hj_lt⟩, d, r3c2_hsfc_L hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
              hwy
          · by_cases hj_ge : pY ≤ j.val
            · exact SoftStarConn.step (ih.2.1 hj_ge)
                (Or.inr (Or.inr ⟨i, ⟨j.val - pY, by omega⟩, d + (pY : Int), r3c2_hsfc_R hpY_le hfmY hfc,
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                hwy
            · exact hgap_inl hfc hrel hwy (by omega) (by omega) (ih.2.2 (by omega) (by omega))
  intro u v hu hv
  cases u with
  | inl i =>
    have hinit : R3c2StarProp pY X Y (.inl i) (.inl i) := SoftStarConn.refl (.inl i) hu
    cases v with
    | inl i' => exact hinv_star (.inl i) hinit (hinv.hsconn (.inl i) (.inl i') hu hv)
    | inr j' => exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl i) (.inr ⟨j'.val, by omega⟩) hu hv)).1 j'.isLt
  | inr j =>
    have hj_isLt := j.isLt
    have hinit : R3c2StarProp pY X Y (.inr j) (.inr ⟨j.val, by omega⟩) := by
      refine ⟨fun _ => SoftStarConn.refl (.inr j) hu, fun hge => ?_, fun hg1 hg2 => by dsimp at hg1; omega⟩
      refine SoftStarConn.step (SoftStarConn.refl (.inr j) hu)
        (Or.inr (Or.inl ⟨⟨j.val - pY, by dsimp at hge; omega⟩, j, pY, hpY_pos, hfmY'_pY,
          by dsimp at hge ⊢; omega, Or.inr ⟨rfl, rfl⟩⟩)) ?_
      dsimp [pairAt, Y', r4Y']
      have h1 := hfmY (j.val - pY) (by dsimp at hge; omega)
      have hidx : (⟨j.val - pY + pY, by dsimp at hge; omega⟩ : Fin mY) = ⟨j.val, by omega⟩ :=
        Fin.ext (by dsimp at hge ⊢; omega)
      rw [hidx] at h1
      exact h1.trans hu
    cases v with
    | inl i' => exact hinv_star (.inr j) hinit (hinv.hsconn (.inr ⟨j.val, by omega⟩) (.inl i') hu hv)
    | inr j' => exact (hinv_star (.inr j) hinit (hinv.hsconn (.inr ⟨j.val, by omega⟩) (.inr ⟨j'.val, by omega⟩) hu hv)).1 j'.isLt

private theorem r3c2_starConn_transfer {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b) :
    ∀ u v : VSlot mX (mY - pY),
      pairAt X (r4Y' pY Y) u = .star → pairAt X (r4Y' pY Y) v = .star →
      SoftStarConn X (r4Y' pY Y) u v := by
  refine r3c2_starConn_transfer_core hmYX hinv hSY hpY_min
    (fun {u₀ i j d} hfc hrel hxi_st hi_sc hg1 hg2 => ?_)
    (fun {u₀ i j d} hfc hrel hwy hg1 hg2 hprev => ?_)
  · have hgap := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc hg1 hg2 (by omega) (by omega)
    exact ⟨d, i, hgap.1, hgap.2, by omega, hxi_st, hi_sc⟩
  · rcases hprev with ⟨d₁, i₁, hsc1, hgap1, hrel1, hi1_st, hi1_sc⟩
    have hgap2 := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc hg1 hg2 (by omega) (by omega)
    by_cases hdeq : d₁ = d
    · have hi_eq : i₁ = i := Fin.ext (by omega)
      rw [← hi_eq]; exact hi1_sc
    · by_cases hd12 : d₁ < d
      · have hnsame := huniq (-d) (-d₁) (by omega)
          (r3c2_starCrossShift_swap hgap2.1) (r3c2_starCrossShift_swap hsc1) hgap2.2 hgap1
        have hd1L : d₁ < 0 := Classical.byContradiction fun hge => by
          by_cases hle : d₁ ≤ (mX : Int) - mY
          · exact hno_mid d₁ (by omega) hle hsc1
          · exact hnsame (Or.inl ⟨by omega, by omega⟩)
        have hdR : (mX : Int) - mY < d := Classical.byContradiction fun hle => by
          by_cases h0 : 0 ≤ d
          · exact hno_mid d h0 (by omega) hgap2.1
          · exact hnsame (Or.inr (Or.inr ⟨by omega, by omega⟩))
        have hp0 : 0 < (d - d₁).toNat := by omega
        have hfmX := r3c2_lr_cross_makes_fm hmYX hd1L hdR hsc1.1 hfc
        have hrel_step : i₁.val + (d - d₁).toNat = i.val := by omega
        exact SoftStarConn.step hi1_sc
          (Or.inl ⟨i₁, i, (d - d₁).toNat, hp0, hfmX, hrel_step.symm, Or.inl ⟨rfl, rfl⟩⟩)
          hwy
      · have hd21 : d < d₁ := by omega
        have hnsame := huniq (-d₁) (-d) (by omega)
          (r3c2_starCrossShift_swap hsc1) (r3c2_starCrossShift_swap hgap2.1) hgap1 hgap2.2
        have hdL : d < 0 := Classical.byContradiction fun hge => by
          by_cases hle : d ≤ (mX : Int) - mY
          · exact hno_mid d (by omega) hle hgap2.1
          · exact hnsame (Or.inl ⟨by omega, by omega⟩)
        have hd1R : (mX : Int) - mY < d₁ := Classical.byContradiction fun hle => by
          by_cases h0 : 0 ≤ d₁
          · exact hno_mid d₁ h0 (by omega) hsc1
          · exact hnsame (Or.inr (Or.inr ⟨by omega, by omega⟩))
        have hp0 : 0 < (d₁ - d).toNat := by omega
        have hfmX := r3c2_lr_cross_makes_fm hmYX hdL hd1R hfc hsc1.1
        have hrel_step : i.val + (d₁ - d).toNat = i₁.val := by omega
        exact SoftStarConn.step hi1_sc
          (Or.inl ⟨i, i₁, (d₁ - d).toNat, hp0, hfmX, hrel_step.symm, Or.inr ⟨rfl, rfl⟩⟩)
          hwy

private theorem r3c2_starConn_transfer_empty {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hregA : pY ≤ mY - pY) :
    ∀ u v : VSlot mX (mY - pY),
      pairAt X (r4Y' pY Y) u = .star → pairAt X (r4Y' pY Y) v = .star →
      SoftStarConn X (r4Y' pY Y) u v :=
  r3c2_starConn_transfer_core hmYX hinv hSY hpY_min
    (fun _ _ _ _ h1 h2 => False.elim (by omega))
    (fun _ _ _ h1 h2 _ => False.elim (by omega))

/-! ### Part 2c: Reverse Symmetry, `SymEquiv`, Fine–Wilf, and `BlocksCross` Chains -/

theorem r3c2_hnq_new {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hSY : StarYYShift Y dstar pY) :
    ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark := by
  have hpY_le : pY ≤ mY := by have := (r3c2_rem_ge hinv.hmin hSY).2.2; omega
  intro u
  cases u with
  | inl i => exact hinv.hnq (.inl i)
  | inr j => exact hinv.hnq (.inr ⟨j.val, by omega⟩)

private theorem r3c2_starYYShift_reverse {mY q dstar pY : Nat} {Y : PWord mY q}
    (hSY : StarYYShift Y dstar pY) : StarYYShift Y.reverse dstar pY := by
  have hrev := starXXShift_reverse hSY
  exact hrev

private theorem r3c2_hpX_bnd_reverse {mX r q : Nat} {X : PWord mX q}
    (hbnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - r < p) :
    ∀ p : Nat, 0 < p → FullMatch1 X.reverse p → mX - r < p := fun p hp0 hfm =>
  hbnd p hp0 (PWord.reverse_reverse X ▸ fullMatch1_reverse_tm hfm)

private theorem r3c2_hno_mid_reverse {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d) :
    ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X.reverse Y.reverse d := by
  intro d h0 hle hsc
  have hsc' : StarCrossShift X Y ((mX : Int) - mY - d) := by
    have hiff := starCrossShift_reverse_iff X Y ((mX : Int) - mY - d)
    have heq : (mX : Int) - mY - ((mX : Int) - mY - d) = d := by omega
    rw [heq] at hiff
    exact hiff.mp hsc
  exact hno_mid ((mX : Int) - mY - d) (by omega) (by omega) hsc'

private theorem r3c2_huniq_reverse {mX mY q pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b) :
    ∀ a b : Int, a < b → StarCrossShift Y.reverse X.reverse a → StarCrossShift Y.reverse X.reverse b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b := by
  intro a b hab hsca hscb hga hgb hsame
  have hsca' : StarCrossShift Y X ((mY : Int) - mX - a) := by
    have hiff := starCrossShift_reverse_iff Y X ((mY : Int) - mX - a)
    have heq : (mY : Int) - mX - ((mY : Int) - mX - a) = a := by omega
    rw [heq] at hiff
    exact hiff.mp hsca
  have hscb' : StarCrossShift Y X ((mY : Int) - mX - b) := by
    have hiff := starCrossShift_reverse_iff Y X ((mY : Int) - mX - b)
    have heq : (mY : Int) - mX - ((mY : Int) - mX - b) = b := by omega
    rw [heq] at hiff
    exact hiff.mp hscb
  have hga' : HitsGap mY mX pY ((mY : Int) - mX - a) := by
    have hiff := hitsGap_reverse_iff mY mX pY ((mY : Int) - mX - a)
    have heq : (mY : Int) - mX - ((mY : Int) - mX - a) = a := by omega
    rw [heq] at hiff
    exact hiff.mp hga
  have hgb' : HitsGap mY mX pY ((mY : Int) - mX - b) := by
    have hiff := hitsGap_reverse_iff mY mX pY ((mY : Int) - mX - b)
    have heq : (mY : Int) - mX - ((mY : Int) - mX - b) = b := by omega
    rw [heq] at hiff
    exact hiff.mp hgb
  have hsame' : SameRegion mY mX ((mY : Int) - mX - b) ((mY : Int) - mX - a) := by
    rcases hsame with ⟨ha, hb⟩ | ⟨ha1, ha2, hb1, hb2⟩ | ⟨ha, hb⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    · exact Or.inl ⟨by omega, by omega⟩
  exact huniq ((mY : Int) - mX - b) ((mY : Int) - mX - a) (by omega) hscb' hsca' hgb' hga' hsame'

private theorem r3c2_exists_min_nat (P : Nat → Prop) :
    ∀ bound : Nat, (∃ n : Nat, n ≤ bound ∧ P n) →
      ∃ n : Nat, n ≤ bound ∧ P n ∧ ∀ k : Nat, k < n → ¬ P k := by
  intro bound hex
  induction bound with
  | zero =>
    rcases hex with ⟨n, hn, hp⟩
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    exact ⟨0, Nat.le_refl 0, hp, fun k hk => by omega⟩
  | succ b ih =>
    by_cases hle : ∃ n : Nat, n ≤ b ∧ P n
    · obtain ⟨n, hn, hp, hmin⟩ := ih hle
      exact ⟨n, Nat.le_succ_of_le hn, hp, hmin⟩
    · rcases hex with ⟨n, hn, hp⟩
      have hnb : n = b + 1 := by
        cases Nat.lt_or_eq_of_le hn with
        | inl hlt => exact False.elim (hle ⟨n, Nat.lt_succ_iff.mp hlt, hp⟩)
        | inr heq => exact heq
      subst hnb
      exact ⟨b + 1, Nat.le_refl _, hp, fun k hk => fun hpk => hle ⟨k, Nat.lt_succ_iff.mp hk, hpk⟩⟩

private theorem r3c2_exists_max_nat_le (P : Nat → Prop) (bound : Nat) :
    (∃ n : Nat, n ≤ bound ∧ P n) →
      ∃ n : Nat, n ≤ bound ∧ P n ∧ ∀ k : Nat, n < k → k ≤ bound → ¬ P k := by
  intro hex
  have hex' : ∃ d : Nat, d ≤ bound ∧ P (bound - d) := by
    rcases hex with ⟨n, hn, hp⟩
    refine ⟨bound - n, by omega, ?_⟩
    have heq : bound - (bound - n) = n := by omega
    rwa [heq]
  obtain ⟨d, hd_le, hp, hmin⟩ := r3c2_exists_min_nat (fun d => P (bound - d)) bound hex'
  refine ⟨bound - d, by omega, hp, fun k hk1 hk2 hpk => ?_⟩
  exact hmin (bound - k) (by omega) (by
    have heq : bound - (bound - k) = k := by omega
    rwa [heq])

theorem r3c2_min_step_back {x r l : Nat} (_hr : 0 < r) (hx : l ≤ x)
    (hex : ∃ k : Nat, 1 ≤ k ∧ k * r ≤ x ∧ x - k * r < l) :
    ∃ k : Nat, 1 ≤ k ∧ k * r ≤ x ∧ x - k * r < l ∧ l ≤ x - (k - 1) * r ∧
      (k - 1) * r + r = k * r := by
  obtain ⟨k0, hk0_1, hk0_le, hk0_lt⟩ := hex
  obtain ⟨k, _, ⟨hk1, hk_le, hk_lt⟩, hmin⟩ :=
    r3c2_exists_min_nat (fun m => 1 ≤ m ∧ m * r ≤ x ∧ x - m * r < l) k0
      ⟨k0, Nat.le_refl _, hk0_1, hk0_le, hk0_lt⟩
  have hk_mul : (k - 1) * r + r = k * r := by
    have h1 : (k - 1).succ * r = (k - 1) * r + r := Nat.succ_mul (k - 1) r
    have heq : (k - 1).succ = k := by omega
    rw [heq] at h1
    exact h1.symm
  have hprev : l ≤ x - (k - 1) * r := by
    by_cases hk_eq : k = 1
    · subst hk_eq; simp; exact hx
    · have hk1_ge : 1 ≤ k - 1 := by omega
      have hk1_le : (k - 1) * r ≤ x := by omega
      by_cases hlt : x - (k - 1) * r < l
      · exact False.elim (hmin (k - 1) (by omega) ⟨hk1_ge, hk1_le, hlt⟩)
      · omega
  exact ⟨k, hk1, hk_le, hk_lt, hprev, hk_mul⟩

private def R3c2SymEq {q : Nat} (c : Fin q) (a b : Sym q) : Prop :=
  a = b ∨ ((a = .star ∨ a = .col c) ∧ (b = .star ∨ b = .col c))

private theorem r3c2SymEq_refl {q : Nat} (c : Fin q) (a : Sym q) : R3c2SymEq c a a :=
  Or.inl rfl

private theorem r3c2SymEq_symm {q : Nat} {c : Fin q} {a b : Sym q}
    (h : R3c2SymEq c a b) : R3c2SymEq c b a := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hb, ha⟩

private theorem r3c2SymEq_trans {q : Nat} {c : Fin q} {a b d : Sym q}
    (h1 : R3c2SymEq c a b) (h2 : R3c2SymEq c b d) : R3c2SymEq c a d := by
  rcases h1 with rfl | ⟨ha, _⟩
  · exact h2
  · rcases h2 with rfl | ⟨_, hd⟩
    · exact Or.inr ⟨ha, ‹_›⟩
    · exact Or.inr ⟨ha, hd⟩

private theorem r3c2SymEq_of_blockPair {q : Nat} {c : Fin q} {a b : Sym q}
    (h : a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star))) :
    R3c2SymEq c a b := by
  rcases h.2.2 with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl heq
  · exact Or.inr ⟨Or.inl ha, Or.inr hb⟩
  · exact Or.inr ⟨Or.inr ha, Or.inl hb⟩

private theorem r3c2SymEq_to_blockPair {q : Nat} {c : Fin q} {a b : Sym q}
    (ha : a ≠ .qmark) (hb : b ≠ .qmark) (h : R3c2SymEq c a b) :
    a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)) := by
  refine ⟨ha, hb, ?_⟩
  rcases h with rfl | ⟨ha', hb'⟩
  · exact Or.inl rfl
  · rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl

private theorem r3c2_blockPair_trans {q : Nat} {c : Fin q} {a b d : Sym q}
    (h1 : a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)))
    (h2 : b ≠ .qmark ∧ d ≠ .qmark ∧ (b = d ∨ (b = .star ∧ d = .col c) ∨ (b = .col c ∧ d = .star))) :
    a ≠ .qmark ∧ d ≠ .qmark ∧ (a = d ∨ (a = .star ∧ d = .col c) ∨ (a = .col c ∧ d = .star)) :=
  r3c2SymEq_to_blockPair h1.1 h2.2.1 (r3c2SymEq_trans (r3c2SymEq_of_blockPair h1) (r3c2SymEq_of_blockPair h2))

private theorem r3c2_gcd_sub_self_right {p q : Nat} (hle : p ≤ q) :
    Nat.gcd p (q - p) = Nat.gcd p q := by
  have hmod : (q - p) % p = q % p := by
    have h1 : q = (q - p) + 1 * p := by omega
    conv => rhs; rw [h1]
    rw [Nat.add_mul_mod_self_right]
  rw [Nat.gcd_rec p (q - p), Nat.gcd_rec p q, hmod]

private theorem r3c2_rel_add_mul {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    {d : Nat} (hd : ∀ j, j + d < m → R j (j + d)) :
    ∀ (k a : Nat), a + k * d < m → R a (a + k * d) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have ha' : a < m := by omega
    simpa using hrefl a ha'
  | succ k ih =>
    intro a ha
    have hmul : (k + 1) * d = k * d + d := Nat.succ_mul k d
    have h1 := ih a (by rw [hmul] at ha; omega)
    have h2 := hd (a + k * d) (by rw [hmul] at ha; omega)
    have heq : a + k * d + d = a + (k + 1) * d := by rw [hmul]; omega
    rw [heq] at h2
    exact htrans _ _ _ h1 h2

private theorem r3c2_rel_fine_wilf_step_lt {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a)
    (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {p q : Nat}
    (hp : ∀ j, j + p < m → R j (j + p))
    (hq : ∀ j, j + q < m → R j (j + q))
    (hp0 : 0 < p) (hpq : p < q) (hlen : p + q - Nat.gcd p q ≤ m)
    (ih : ∀ (m' : Nat) (R' : Nat → Nat → Prop),
      (∀ a, a < m' → R' a a) →
      (∀ a b, R' a b → R' b a) →
      (∀ a b c, R' a b → R' b c → R' a c) →
      ∀ (p' q' : Nat), p' + q' < p + q →
      (∀ j, j + p' < m' → R' j (j + p')) →
      (∀ j, j + q' < m' → R' j (j + q')) →
      0 < p' → 0 < q' → p' + q' - Nat.gcd p' q' ≤ m' →
      ∀ j, j + Nat.gcd p' q' < m' → R' j (j + Nat.gcd p' q')) :
    ∀ j, j + Nat.gcd p q < m → R j (j + Nat.gcd p q) := by
  let d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp0
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right p q
  have hd_le_p : d ≤ p := Nat.le_of_dvd hp0 hd_dvd_p
  have hd_dvd_sub : d ∣ q - p := Nat.dvd_sub hd_dvd_q hd_dvd_p
  have hd_le_sub : d ≤ q - p := Nat.le_of_dvd (by omega) hd_dvd_sub
  have h2p_le : 2 * p ≤ m := by omega
  let R' : Nat → Nat → Prop := fun a b => R (a + p) (b + p)
  have hrefl' : ∀ a, a < m - p → R' a a := fun a ha => hrefl (a + p) (by omega)
  have hsymm' : ∀ a b, R' a b → R' b a := fun a b hab => hsymm _ _ hab
  have htrans' : ∀ a b c, R' a b → R' b c → R' a c :=
    fun a b c hab hbc => htrans _ _ _ hab hbc
  have hp' : ∀ i, i + p < m - p → R' i (i + p) := fun i hi => hp (i + p) (by omega)
  have hq' : ∀ i, i + (q - p) < m - p → R' i (i + (q - p)) := by
    intro i hi
    have h1 := hp i (by omega)
    have h2 := hq i (by omega)
    have heq : i + (q - p) + p = i + q := by omega
    dsimp [R']
    rw [heq]
    exact htrans _ _ _ (hsymm _ _ h1) h2
  have hgcd_sub : Nat.gcd p (q - p) = d := r3c2_gcd_sub_self_right (by omega)
  have hd' : ∀ i, i + d < m - p → R (i + p) (i + d + p) := by
    intro i hi
    have hres := ih (m - p) R' hrefl' hsymm' htrans' p (q - p) (by omega) hp' hq' hp0 (by omega)
      (by rw [hgcd_sub]; omega) i (by rw [hgcd_sub]; exact hi)
    rw [hgcd_sub] at hres
    exact hres
  intro j hj
  change j + d < m at hj
  change R j (j + d)
  by_cases hjp : p ≤ j
  · have hres := hd' (j - p) (by omega)
    have ha : j - p + p = j := by omega
    have hb : j - p + d + p = j + d := by omega
    rw [ha, hb] at hres
    exact hres
  · by_cases hdj : p ≤ d + j
    · have h1 := hp j (by omega)
      obtain ⟨k, hk⟩ : ∃ k : Nat, p - d = k * d := by
        obtain ⟨k, hk⟩ := Nat.dvd_sub hd_dvd_p (Nat.dvd_refl d)
        exact ⟨k, by rw [Nat.mul_comm]; exact hk⟩
      have hmul_R : ∀ (k' i : Nat), i + k' * d < m - p → R (i + p) (i + k' * d + p) :=
        r3c2_rel_add_mul R' hrefl' htrans' hd'
      have h2 := hmul_R k (d + j - p) (by rw [← hk]; omega)
      have ha : d + j - p + p = j + d := by omega
      have hb : d + j - p + k * d + p = j + p := by rw [← hk]; omega
      rw [ha, hb] at h2
      exact htrans _ _ _ h1 (hsymm _ _ h2)
    · have h1 := hp j (by omega)
      have h2 := hd' j (by omega)
      have h3 := hp (j + d) (by omega)
      exact htrans _ _ _ h1 (htrans _ _ _ h2 (hsymm _ _ h3))

private theorem r3c2_rel_fine_wilf_aux :
    ∀ (N m : Nat) (R : Nat → Nat → Prop)
      (_ : ∀ a, a < m → R a a)
      (_ : ∀ a b, R a b → R b a)
      (_ : ∀ a b c, R a b → R b c → R a c)
      (p q : Nat),
      p + q ≤ N →
      (∀ j, j + p < m → R j (j + p)) →
      (∀ j, j + q < m → R j (j + q)) →
      0 < p → 0 < q → p + q - Nat.gcd p q ≤ m →
      ∀ j, j + Nat.gcd p q < m → R j (j + Nat.gcd p q) := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ p q hN _ _ hp0 _; omega
  | succ N ih =>
    intro m R hrefl hsymm htrans p q hN hp hq hp0 hq0 hlen j hj
    rcases Nat.lt_trichotomy p q with hpq | rfl | hqp
    · exact r3c2_rel_fine_wilf_step_lt R hrefl hsymm htrans hp hq hp0 hpq hlen
        (fun m' R' hr hs ht p' q' hlt hp' hq' hp0' hq0' hlen' =>
          ih m' R' hr hs ht p' q' (by omega) hp' hq' hp0' hq0' hlen') j hj
    · rw [Nat.gcd_self] at hj ⊢
      exact hp j hj
    · have hcomm : Nat.gcd p q = Nat.gcd q p := Nat.gcd_comm p q
      rw [hcomm] at hj ⊢
      exact r3c2_rel_fine_wilf_step_lt R hrefl hsymm htrans hq hp hq0 hqp (by rw [← hcomm]; omega)
        (fun m' R' hr hs ht p' q' hlt hp' hq' hp0' hq0' hlen' =>
          ih m' R' hr hs ht p' q' (by omega) hp' hq' hp0' hq0' hlen') j hj

private theorem r3c2_rel_fine_wilf {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a)
    (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {p q : Nat}
    (hp : ∀ j, j + p < m → R j (j + p))
    (hq : ∀ j, j + q < m → R j (j + q))
    (hp0 : 0 < p) (hq0 : 0 < q) (hlen : p + q - Nat.gcd p q ≤ m) :
    ∀ j, j + Nat.gcd p q < m → R j (j + Nat.gcd p q) :=
  r3c2_rel_fine_wilf_aux (p + q) m R hrefl hsymm htrans p q (Nat.le_refl _) hp hq hp0 hq0 hlen

private theorem r3c2_rel_fine_wilf_mod {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a)
    (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {p q : Nat}
    (hp : ∀ j, j + p < m → R j (j + p))
    (hq : ∀ j, j + q < m → R j (j + q))
    (hp0 : 0 < p) (hq0 : 0 < q) (hlen : p + q - Nat.gcd p q ≤ m) :
    ∀ a b, a < m → b < m → a % Nat.gcd p q = b % Nat.gcd p q → R a b := by
  let d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp0
  have hd_rel : ∀ j, j + d < m → R j (j + d) :=
    r3c2_rel_fine_wilf R hrefl hsymm htrans hp hq hp0 hq0 hlen
  have hle : ∀ a b, a ≤ b → b < m → a % d = b % d → R a b := by
    intro a b hab hb hmod
    have ha_div := Nat.div_add_mod a d
    have hb_div := Nat.div_add_mod b d
    have hdiff : b - a = (b / d - a / d) * d := by
      rw [Nat.mul_sub_right_distrib]
      have h1 : d * (a / d) = (a / d) * d := Nat.mul_comm _ _
      have h2 : d * (b / d) = (b / d) * d := Nat.mul_comm _ _
      omega
    have hmul := r3c2_rel_add_mul R hrefl htrans hd_rel (b / d - a / d) a (by rw [← hdiff]; omega)
    have heq : a + (b / d - a / d) * d = b := by rw [← hdiff]; omega
    rwa [heq] at hmul
  intro a b ha hb hmod
  by_cases hab : a ≤ b
  · exact hle a b hab hb hmod
  · exact hsymm _ _ (hle b a (by omega) ha hmod.symm)

private theorem r3c2_no_dL_dR_gap_deadend {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY) (hg_mY : g < mY)
    (hreach_g : Reach2 X Y dstar (.inr ⟨g, hg_mY⟩))
    {dL : Int} (hdL_lt : dL < 0) (hfc_dL : FullMatchCross X Y dL)
    (hxd_lo : mY - pY ≤ (g : Int) + dL) (hxd_hi : (g : Int) + dL < mX)
    (hno_dR : ∀ d : Int, (mX : Int) - mY < d → StarCrossShift X Y d →
      (mX : Int) ≤ (g : Int) + d) :
    False := by
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  let x_d : Nat := ((g : Int) + dL).toNat
  have hxd_mX : x_d < mX := by dsimp [x_d]; omega
  have hxd_ge : mY - pY ≤ x_d := by dsimp [x_d]; omega
  have hxd_lt : x_d ≤ mX - 1 - (mY - pY) := by dsimp [x_d]; omega
  have hP : ∀ v : VSlot mX mY, Reach2 X Y dstar v →
      v ≠ .inr ⟨g, hg_mY⟩ ∧ v ≠ .inl ⟨x_d, hxd_mX⟩ := by
    intro v hv
    induction hv with
    | shell u _ hle =>
      dsimp [vslotDist2, slotDist] at hle
      constructor <;> intro heq <;> subst heq <;> dsimp [vslotDist2, slotDist] at hle <;> omega
    | step a b _ hedge _ ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ |
          ⟨i, j, d, hfc, hrel, hpair⟩
      · have hp_gt := hpX_bnd p hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(fun h => by cases h), (fun h => by
            have hi2 : i₂.val = x_d := congrArg Fin.val (Sum.inl.inj h)
            omega)⟩
        · exact ⟨(fun h => by cases h), (fun h => by
            have hi1 : i₁.val = x_d := congrArg Fin.val (Sum.inl.inj h)
            omega)⟩
      · by_cases hlt : p < pY
        · exact False.elim (hpY_min p hp0 hlt hfm)
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨(fun h => by
              have hj2 : j₂.val = g := congrArg Fin.val (Sum.inr.inj h)
              omega), (fun h => by cases h)⟩
          · exact ⟨(fun h => by
              have hj1 : j₁.val = g := congrArg Fin.val (Sum.inr.inj h)
              omega), (fun h => by cases h)⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · constructor
          · intro h
            have hjg : j.val = g := congrArg Fin.val (Sum.inr.inj h)
            have hgap := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc hg_lo hg_hi (by omega) (by omega)
            have hgap_L := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc_dL hg_lo hg_hi (by omega) (by omega)
            have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
              by_cases h0 : 0 ≤ d
              · by_cases hle : d ≤ (mX : Int) - mY
                · exact False.elim (hno_mid d h0 hle hgap.1)
                · exact Or.inr (by omega)
              · exact Or.inl (by omega)
            rcases hnot_mid with hd_lt | hd_gt
            · by_cases hdeq : d = dL
              · subst hdeq
                have hieq : i = ⟨x_d, hxd_mX⟩ := Fin.ext (by dsimp [x_d]; omega)
                exact ih.2 (congrArg Sum.inl hieq)
              · by_cases hlt : d < dL
                · exact huniq (-dL) (-d) (by omega)
                    (r3c2_starCrossShift_swap hgap_L.1) (r3c2_starCrossShift_swap hgap.1)
                    hgap_L.2 hgap.2 (Or.inr (Or.inr ⟨by omega, by omega⟩))
                · exact huniq (-d) (-dL) (by omega)
                    (r3c2_starCrossShift_swap hgap.1) (r3c2_starCrossShift_swap hgap_L.1)
                    hgap.2 hgap_L.2 (Or.inr (Or.inr ⟨by omega, by omega⟩))
            · have hbd := hno_dR d hd_gt hgap.1
              omega
          · intro h; cases h
        · constructor
          · intro h; cases h
          · intro h
            have hix : i.val = x_d := congrArg Fin.val (Sum.inl.inj h)
            have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
              by_cases h0 : 0 ≤ d
              · by_cases hle : d ≤ (mX : Int) - mY
                · exact False.elim (r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc)
                · exact Or.inr (by omega)
              · exact Or.inl (by omega)
            have hsc_d : StarCrossShift X Y d := by
              rcases hSY with ⟨_, _, hfmY, j_st, hj_st_bnd, hst⟩
              have hst2 : Y ⟨j_st + pY, hj_st_bnd⟩ = .star := by rw [← hfmY j_st hj_st_bnd]; exact hst
              have hjd1 := hinv.hmin.2 (.inr ⟨j_st, by omega⟩) hst
              have hjd2 := hinv.hmin.2 (.inr ⟨j_st + pY, hj_st_bnd⟩) hst2
              dsimp [vslotDist2, slotDist] at hjd1 hjd2
              rcases hnot_mid with hd_lt | hd_gt
              · let x2 : Nat := ((j_st + pY : Nat) + d).toNat
                have hx2 : x2 < mX := by dsimp [x2]; omega
                have he := hfc.2 x2 hx2 (j_st + pY) hj_st_bnd (by dsimp [x2]; omega)
                exact ⟨hfc, ⟨x2, hx2⟩, ⟨j_st + pY, hj_st_bnd⟩, by dsimp [x2]; omega, he.trans hst2, hst2⟩
              · let x1 : Nat := (j_st + d).toNat
                have hx1 : x1 < mX := by dsimp [x1]; omega
                have he := hfc.2 x1 hx1 j_st (by omega) (by dsimp [x1]; omega)
                exact ⟨hfc, ⟨x1, hx1⟩, ⟨j_st, by omega⟩, by dsimp [x1]; omega, he.trans hst, hst⟩
            rcases hnot_mid with hd_lt | hd_gt
            · have hgap_d : HitsGap mY mX pY (-d) := by
                have hjlt := j.isLt
                exact ⟨by omega, by omega⟩
              have hgap_L := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc_dL hg_lo hg_hi (by omega) (by omega)
              by_cases hdeq : d = dL
              · subst hdeq
                have hjeq : j = ⟨g, hg_mY⟩ := Fin.ext (by dsimp [x_d] at hix ⊢; omega)
                exact ih.1 (congrArg Sum.inr hjeq)
              · by_cases hlt : d < dL
                · exact huniq (-dL) (-d) (by omega)
                    (r3c2_starCrossShift_swap hgap_L.1) (r3c2_starCrossShift_swap hsc_d)
                    hgap_L.2 hgap_d (Or.inr (Or.inr ⟨by omega, by omega⟩))
                · exact huniq (-d) (-dL) (by omega)
                    (r3c2_starCrossShift_swap hsc_d) (r3c2_starCrossShift_swap hgap_L.1)
                    hgap_d hgap_L.2 (Or.inr (Or.inr ⟨by omega, by omega⟩))
            · have hfmX := r3c2_lr_cross_makes_fm hmYX hdL_lt hd_gt hfc_dL hfc
              have hp_pos : 0 < (d - dL).toNat := by omega
              have hp_gt := hpX_bnd (d - dL).toNat hp_pos hfmX
              have hj_ge0 : (0 : Int) ≤ j.val := by omega
              dsimp [x_d] at hix
              omega
  exact (hP _ hreach_g).1 rfl

private theorem r3c2_blocksCross_diff_sign {mX mY q pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta d : Int}
    (hmYX : mY ≤ mX)
    (hbc : BlocksCross X Y c delta) (hfc : FullMatchCross X Y d)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hw : (X ⟨x₀, hx₀⟩ = .star ∧ Y ⟨y₀, hy₀⟩ = .col c) ∨
          (X ⟨x₀, hx₀⟩ = .col c ∧ Y ⟨y₀, hy₀⟩ = .star))
    (hdel_lt : delta < 0) (hd_gt : (mX : Int) - mY < d)
    (hyd_hi : (y₀ : Int) + d < mX) :
    Blocks2 X (r4Y' pY Y) c := by
  let s : Nat := (d - delta).toNat
  have hs0 : 0 < s := by dsimp [s]; omega
  have hsmX : s < mX := by dsimp [s]; omega
  refine Or.inl ⟨s, hs0, hsmX, fun i hi => ?_, x₀, by dsimp [s]; omega, ?_⟩
  · let j : Nat := ((i : Int) - delta).toNat
    have hj_lt : j < mY := by dsimp [j, s] at hi ⊢; omega
    have h1 := hbc.1 i (by omega) j hj_lt (by dsimp [j]; omega)
    have h2 := hfc.2 (i + s) hi j hj_lt (by dsimp [j, s]; omega)
    exact ⟨h1.1, by rw [h2]; exact h1.2.1, by rw [h2]; exact h1.2.2⟩
  · have h2 := hfc.2 (x₀ + s) (by dsimp [s]; omega) y₀ hy₀ (by dsimp [s]; omega)
    rw [h2]; exact hw

theorem r3c2_blocksCross_sub3_pair_chain {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dR : Int}
    (hmYX : mY ≤ mX) (_hpY_le : pY ≤ mY)
    (hbc : BlocksCross X Y c delta)
    (hdel_0 : 0 ≤ delta) (hdR_gt : (mX : Int) - mY < dR) (hdel_lt : delta < dR)
    (hfc : FullMatchCross X Y dR)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hw : (X ⟨x₀, hx₀⟩ = .star ∧ Y ⟨y₀, hy₀⟩ = .col c) ∨
          (X ⟨x₀, hx₀⟩ = .col c ∧ Y ⟨y₀, hy₀⟩ = .star))
    (hy₀_lo : mY - pY ≤ y₀) (hyd_hi : (y₀ : Int) + dR < mX)
    (hmin_y : ∀ (y : Nat) (_ : y < y₀) (_ : 0 ≤ (y : Int) + delta) (_ : (y : Int) + delta < mX),
      X ⟨((y : Int) + delta).toNat, by omega⟩ = Y ⟨y, by omega⟩)
    (hk_ex : ∃ k : Nat, 1 ≤ k ∧ k * (dR - delta).toNat ≤ y₀ ∧
      y₀ - k * (dR - delta).toNat < mY - pY) :
    Blocks2 X (r4Y' pY Y) c := by
  let s : Nat := (dR - delta).toNat
  have hs0 : 0 < s := by dsimp [s]; omega
  have hdR_eq : (dR.toNat : Int) = dR := by omega
  have hs_eq : (s : Int) = dR - delta := by dsimp [s]; omega
  obtain ⟨k, hk1, hk_le, hk_lt, hprev, hkmul⟩ :=
    r3c2_min_step_back (x := y₀) (r := s) (l := mY - pY) hs0 hy₀_lo hk_ex
  have hchain : ∀ (t a : Nat) (_ : a + t * s < y₀),
      Y ⟨a, by omega⟩ = Y ⟨a + t * s, by omega⟩ := by
    intro t
    induction t with
    | zero => intro a ha; simp
    | succ t ih =>
      intro a ha
      have hmul : (t + 1) * s = t * s + s := Nat.succ_mul t s
      have ha1 : a + t * s < y₀ := by rw [hmul] at ha; omega
      have h1 := ih a ha1
      have hfc1 := hfc.2 (a + t * s + dR.toNat) (by omega) (a + t * s) (by omega) (by omega)
      have hmin1 := hmin_y (a + (t + 1) * s) (by omega) (by omega) (by rw [hmul]; omega)
      have hidx_eq : ((a + (t + 1) * s : Nat) + delta).toNat = a + t * s + dR.toNat := by
        rw [hmul]; omega
      have hidx1 : (⟨((a + (t + 1) * s : Nat) + delta).toNat, by rw [hmul]; omega⟩ : Fin mX) =
          ⟨a + t * s + dR.toNat, by omega⟩ := Fin.ext hidx_eq
      rw [hidx1] at hmin1
      have hstep : Y ⟨a + t * s, by omega⟩ = Y ⟨a + (t + 1) * s, by omega⟩ := hfc1.symm.trans hmin1
      exact h1.trans hstep
  let j₀ : Nat := y₀ - k * s
  let delta' : Int := delta + (k * s : Nat) + (s : Int)
  refine Or.inr (Or.inr ⟨delta', ?_, ((y₀ : Int) + dR).toNat, by omega, j₀, by dsimp [j₀]; omega,
    by dsimp [delta', j₀]; omega, ?_⟩)
  · intro i hi j hj hrel'
    have hjks_lt : j + k * s < mY := by
      dsimp [delta'] at hrel'
      omega
    have hjkm1_lt : j + (k - 1) * s < y₀ := by omega
    have hY_eq := hchain (k - 1) j hjkm1_lt
    let x' : Nat := j + (k - 1) * s + dR.toNat
    have hx'_lt : x' < mX := by dsimp [x']; omega
    have hfc_x' := hfc.2 x' hx'_lt (j + (k - 1) * s) (by omega) (by dsimp [x']; omega)
    have hbc_x' := hbc.1 x' hx'_lt (j + k * s) hjks_lt (by
      dsimp [x']; omega)
    have hfc_i := hfc.2 i hi (j + k * s) hjks_lt (by
      dsimp [delta'] at hrel'
      omega)
    dsimp [r4Y']
    rw [hY_eq, ← hfc_x', hfc_i]
    refine ⟨hbc_x'.2.1, hbc_x'.1, ?_⟩
    rcases hbc_x'.2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · have hj0_km1 : j₀ + (k - 1) * s < y₀ := by dsimp [j₀]; omega
    have hY_eq := hchain (k - 1) j₀ hj0_km1
    have hidx1 : (⟨j₀ + (k - 1) * s, by omega⟩ : Fin mY) = ⟨y₀ - s, by omega⟩ :=
      Fin.ext (by dsimp [j₀]; omega)
    rw [hidx1] at hY_eq
    have hfc_x0 := hfc.2 x₀ hx₀ (y₀ - s) (by omega) (by omega)
    have hfc_xd := hfc.2 ((y₀ : Int) + dR).toNat (by omega) y₀ hy₀ (by omega)
    dsimp [r4Y']
    rw [hY_eq, ← hfc_x0, hfc_xd]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem r3c2_blocksCross_sub2_pair_chain {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dR : Int}
    (hmYX : mY ≤ mX) (_hpY_le : pY ≤ mY)
    (hbc : BlocksCross X Y c delta)
    (hdel_gt : (mX : Int) - mY < delta) (hdR_gt : (mX : Int) - mY < dR) (hdR_lt : dR < delta)
    (hfc : FullMatchCross X Y dR)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hw : (X ⟨x₀, hx₀⟩ = .star ∧ Y ⟨y₀, hy₀⟩ = .col c) ∨
          (X ⟨x₀, hx₀⟩ = .col c ∧ Y ⟨y₀, hy₀⟩ = .star))
    (hy₀_lo : mY - pY ≤ y₀)
    (hmin_y : ∀ (y : Nat) (_ : y < y₀) (_ : 0 ≤ (y : Int) + delta) (_ : (y : Int) + delta < mX),
      X ⟨((y : Int) + delta).toNat, by omega⟩ = Y ⟨y, by omega⟩)
    (hk_ex : ∃ k : Nat, 1 ≤ k ∧ k * (delta - dR).toNat ≤ y₀ ∧
      y₀ - k * (delta - dR).toNat < mY - pY) :
    Blocks2 X (r4Y' pY Y) c := by
  let s : Nat := (delta - dR).toNat
  have hs0 : 0 < s := by dsimp [s]; omega
  have hdel_eq : (delta.toNat : Int) = delta := by omega
  have hs_eq : (s : Int) = delta - dR := by dsimp [s]; omega
  obtain ⟨k, hk1, hk_le, hk_lt, hprev, hkmul⟩ :=
    r3c2_min_step_back (x := y₀) (r := s) (l := mY - pY) hs0 hy₀_lo hk_ex
  have hchain : ∀ (t a : Nat) (_ : a + t * s < y₀),
      Y ⟨a, by omega⟩ = Y ⟨a + t * s, by omega⟩ := by
    intro t
    induction t with
    | zero => intro a ha; simp
    | succ t ih =>
      intro a ha
      have hmul : (t + 1) * s = t * s + s := Nat.succ_mul t s
      have ha1 : a + t * s < y₀ := by rw [hmul] at ha; omega
      have h1 := ih a ha1
      have hmin1 := hmin_y (a + t * s) ha1 (by omega) (by omega)
      have hfc1 := hfc.2 ((a + t * s : Nat) + delta.toNat) (by omega) (a + (t + 1) * s) (by rw [hmul]; omega)
        (by rw [hmul]; omega)
      have hidx1 : (⟨((a + t * s : Nat) + delta).toNat, by omega⟩ : Fin mX) =
          ⟨a + t * s + delta.toNat, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hmin1
      exact h1.trans (hmin1.symm.trans hfc1)
  let j₀ : Nat := y₀ - k * s
  let delta' : Int := delta + (k * s : Nat)
  refine Or.inr (Or.inr ⟨delta', ?_, x₀, hx₀, j₀, by dsimp [j₀]; omega,
    by dsimp [delta', j₀]; omega, ?_⟩)
  · intro i hi j hj hrel'
    have hjks_lt : j + k * s < mY := by
      dsimp [delta'] at hrel'
      omega
    have hjkm1_lt : j + (k - 1) * s < y₀ := by omega
    have hY_eq := hchain (k - 1) j hjkm1_lt
    let x' : Nat := j + (k - 1) * s + delta.toNat
    have hx'_lt : x' < mX := by dsimp [x']; omega
    have hmin_x' := hmin_y (j + (k - 1) * s) hjkm1_lt (by omega) (by omega)
    have hidx1 : (⟨((j + (k - 1) * s : Nat) + delta).toNat, by omega⟩ : Fin mX) =
        ⟨x', hx'_lt⟩ := Fin.ext (by dsimp [x']; omega)
    rw [hidx1] at hmin_x'
    have hfc_x' := hfc.2 x' hx'_lt (j + k * s) hjks_lt (by dsimp [x']; omega)
    have hbc_i := hbc.1 i hi (j + k * s) hjks_lt (by dsimp [delta'] at hrel'; omega)
    dsimp [r4Y']
    rw [hY_eq, ← hmin_x', hfc_x']
    exact hbc_i
  · have hj0_k_le : j₀ + k * s = y₀ := by dsimp [j₀]; omega
    have hY_eq : Y ⟨j₀, by omega⟩ = Y ⟨y₀, hy₀⟩ := by
      have h1 := hchain (k - 1) j₀ (by dsimp [j₀]; omega)
      have hmin1 := hmin_y (j₀ + (k - 1) * s) (by dsimp [j₀]; omega) (by omega) (by omega)
      have hidx1 : (⟨((j₀ + (k - 1) * s : Nat) + delta).toNat, by omega⟩ : Fin mX) =
          ⟨j₀ + (k - 1) * s + delta.toNat, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hmin1
      have hfc1 := hfc.2 (j₀ + (k - 1) * s + delta.toNat) (by omega) y₀ hy₀
        (by dsimp [j₀]; omega)
      exact h1.trans (hmin1.symm.trans hfc1)
    dsimp [r4Y']
    rw [hY_eq]
    exact hw

/-! ### Part 2d: `sub3 + hno_k` Helpers -/

private theorem r3c2_reach_of_col {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (u : VSlot mX mY) (hcol : pairAt X Y u = .col c) :
    Reach2 X Y dstar u := by
  apply hinv.hreach u
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl hcol
  · exact Or.inr (Or.inl hcol)
  · exact Or.inr (Or.inr (Or.inl hcol))
  · exact Or.inr (Or.inr (Or.inr hcol))

private theorem r3c2_x_mid_star_exists_cross {mX mY q dstar pY d₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hmXd2 : mX - d₂ ≤ mY - pY)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < p)
    {x : Nat} (hx_lo : mY - pY ≤ x) (hx_hi : x ≤ mX - 1 - (mY - pY))
    (hx_mX : x < mX) (hx_st : X ⟨x, hx_mX⟩ = .star) :
    ∃ d : Int, StarCrossShift X Y d ∧
      0 ≤ (x : Int) - d ∧ (x : Int) - d < mY := by
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  rcases hinv.hstarY with ⟨j0, hj0⟩
  have hsc := hinv.hsconn (.inr j0) (.inl ⟨x, hx_mX⟩) hj0 hx_st
  suffices h : ∀ {u v : VSlot mX mY}, StarConn X Y u v → u = .inr j0 → v = .inl ⟨x, hx_mX⟩ →
      ∃ d : Int, StarCrossShift X Y d ∧
        0 ≤ (x : Int) - d ∧ (x : Int) - d < mY from h hsc rfl rfl
  intro u v hconn hueq hveq
  cases hconn with
  | refl =>
    rw [hueq] at hveq; cases hveq
  | step _ hedge _ =>
    subst hveq
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, _, _, _, hpair⟩ |
        ⟨i, j, d, hfc, hrel, hpair⟩
    · have hp_gt : d₂ < p := hp_bnd p hp0 hfm
      rcases hpair with ⟨_, hib⟩ | ⟨_, hib⟩
      · have hi2 : i₂.val = x := (congrArg Fin.val (Sum.inl.inj hib)).symm
        omega
      · have hi1 : i₁.val = x := (congrArg Fin.val (Sum.inl.inj hib)).symm
        omega
    · rcases hpair with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> cases hbad
    · rcases hpair with ⟨_, hbad⟩ | ⟨_, hib⟩
      · cases hbad
      · have hix : i.val = x := (congrArg Fin.val (Sum.inl.inj hib)).symm
        have hx_d_lo : 0 ≤ (x : Int) - d := by omega
        have hx_d_hi : (x : Int) - d < mY := by omega
        have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
          by_cases h0 : 0 ≤ d
          · by_cases hle : d ≤ (mX : Int) - mY
            · exact False.elim (r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc)
            · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        have hsc_d : StarCrossShift X Y d := by
          rcases hSY with ⟨_, _, hfmY, j_st, hj_st_bnd, hst⟩
          have hst2 : Y ⟨j_st + pY, hj_st_bnd⟩ = .star := by rw [← hfmY j_st hj_st_bnd]; exact hst
          have hjd1 := hinv.hmin.2 (.inr ⟨j_st, by omega⟩) hst
          have hjd2 := hinv.hmin.2 (.inr ⟨j_st + pY, hj_st_bnd⟩) hst2
          dsimp [vslotDist2, slotDist] at hjd1 hjd2
          rcases hnot_mid with hd_lt | hd_gt
          · let x2 : Nat := ((j_st + pY : Nat) + d).toNat
            have hx2 : x2 < mX := by dsimp [x2]; omega
            have he := hfc.2 x2 hx2 (j_st + pY) hj_st_bnd (by dsimp [x2]; omega)
            exact ⟨hfc, ⟨x2, hx2⟩, ⟨j_st + pY, hj_st_bnd⟩, by dsimp [x2]; omega, he.trans hst2, hst2⟩
          · let x1 : Nat := (j_st + d).toNat
            have hx1 : x1 < mX := by dsimp [x1]; omega
            have he := hfc.2 x1 hx1 j_st (by omega) (by dsimp [x1]; omega)
            exact ⟨hfc, ⟨x1, hx1⟩, ⟨j_st, by omega⟩, by dsimp [x1]; omega, he.trans hst, hst⟩
        exact ⟨d, hsc_d, hx_d_lo, hx_d_hi⟩

private theorem r3c2_x_mid_sc_exists_cross {mX mY q dstar pY d₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hmXd2 : mX - d₂ ≤ mY - pY)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < p)
    {x : Nat} (hx_lo : mY - pY ≤ x) (hx_hi : x ≤ mX - 1 - (mY - pY))
    (hx_mX : x < mX) (hx_sc : X ⟨x, hx_mX⟩ = .star ∨ X ⟨x, hx_mX⟩ = .col c) :
    ∃ d : Int, StarCrossShift X Y d ∧
      0 ≤ (x : Int) - d ∧ (x : Int) - d < mY := by
  rcases hx_sc with hst | hcol
  · exact r3c2_x_mid_star_exists_cross hmYX hinv hSY hno_mid hmXd2 hp_bnd hx_lo hx_hi hx_mX hst
  · exact r3c2_x_mid_exists_cross hmYX hinv hSY hno_mid hmXd2 hp_bnd hx_lo hx_hi hx_mX
      (r3c2_reach_of_col hinv hc (.inl ⟨x, hx_mX⟩) hcol)

private theorem r3c2_no_dL_dR_gap_deadend_star {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY) (hg_mY : g < mY)
    (hg_st : Y ⟨g, hg_mY⟩ = .star)
    {dL : Int} (hdL_lt : dL < 0) (hfc_dL : FullMatchCross X Y dL)
    (hxd_lo : mY - pY ≤ (g : Int) + dL) (hxd_hi : (g : Int) + dL < mX)
    (hno_dR : ∀ d : Int, (mX : Int) - mY < d → StarCrossShift X Y d →
      (mX : Int) ≤ (g : Int) + d) :
    False := by
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  have hSY_copy := hSY
  rcases hSY_copy with ⟨_, _, _, j_st, hj_st_bnd, hst_j⟩
  let x_d : Nat := ((g : Int) + dL).toNat
  have hxd_mX : x_d < mX := by dsimp [x_d]; omega
  have hxd_ge : mY - pY ≤ x_d := by dsimp [x_d]; omega
  have hxd_lt : x_d ≤ mX - 1 - (mY - pY) := by dsimp [x_d]; omega
  have hsc := hinv.hsconn (.inr ⟨j_st, by omega⟩) (.inr ⟨g, hg_mY⟩) hst_j hg_st
  have hP : ∀ {u v : VSlot mX mY}, StarConn X Y u v → u = .inr ⟨j_st, by omega⟩ →
      v ≠ .inr ⟨g, hg_mY⟩ ∧ v ≠ .inl ⟨x_d, hxd_mX⟩ := by
    intro u v hconn
    induction hconn with
    | refl _ =>
      intro hueq
      rw [hueq]
      constructor <;> intro heq
      · have hjg : j_st = g := congrArg Fin.val (Sum.inr.inj heq)
        omega
      · cases heq
    | @step x y _ hedge _ ih =>
      intro hueq
      have ih' := ih hueq
      clear ih
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ |
          ⟨i, j, d, hfc, hrel, hpair⟩
      · have hp_gt := hpX_bnd p hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(fun h => by cases h), (fun h => by
            have hi2 : i₂.val = x_d := congrArg Fin.val (Sum.inl.inj h)
            omega)⟩
        · exact ⟨(fun h => by cases h), (fun h => by
            have hi1 : i₁.val = x_d := congrArg Fin.val (Sum.inl.inj h)
            omega)⟩
      · by_cases hlt : p < pY
        · exact False.elim (hpY_min p hp0 hlt hfm)
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨(fun h => by
              have hj2 : j₂.val = g := congrArg Fin.val (Sum.inr.inj h)
              omega), (fun h => by cases h)⟩
          · exact ⟨(fun h => by
              have hj1 : j₁.val = g := congrArg Fin.val (Sum.inr.inj h)
              omega), (fun h => by cases h)⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · constructor
          · intro h
            have hjg : j.val = g := congrArg Fin.val (Sum.inr.inj h)
            have hgap := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc hg_lo hg_hi (by omega) (by omega)
            have hgap_L := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc_dL hg_lo hg_hi (by omega) (by omega)
            have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
              by_cases h0 : 0 ≤ d
              · by_cases hle : d ≤ (mX : Int) - mY
                · exact False.elim (hno_mid d h0 hle hgap.1)
                · exact Or.inr (by omega)
              · exact Or.inl (by omega)
            rcases hnot_mid with hd_lt | hd_gt
            · by_cases hdeq : d = dL
              · subst hdeq
                have hieq : i = ⟨x_d, hxd_mX⟩ := Fin.ext (by dsimp [x_d]; omega)
                exact ih'.2 (congrArg Sum.inl hieq)
              · by_cases hlt : d < dL
                · exact huniq (-dL) (-d) (by omega)
                    (r3c2_starCrossShift_swap hgap_L.1) (r3c2_starCrossShift_swap hgap.1)
                    hgap_L.2 hgap.2 (Or.inr (Or.inr ⟨by omega, by omega⟩))
                · exact huniq (-d) (-dL) (by omega)
                    (r3c2_starCrossShift_swap hgap.1) (r3c2_starCrossShift_swap hgap_L.1)
                    hgap.2 hgap_L.2 (Or.inr (Or.inr ⟨by omega, by omega⟩))
            · have hbd := hno_dR d hd_gt hgap.1
              omega
          · intro h; cases h
        · constructor
          · intro h; cases h
          · intro h
            have hix : i.val = x_d := congrArg Fin.val (Sum.inl.inj h)
            have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
              by_cases h0 : 0 ≤ d
              · by_cases hle : d ≤ (mX : Int) - mY
                · exact False.elim (r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc)
                · exact Or.inr (by omega)
              · exact Or.inl (by omega)
            have hsc_d : StarCrossShift X Y d := by
              rcases hSY with ⟨_, _, hfmY, j_s, hj_s_bnd, hst_s⟩
              have hst2 : Y ⟨j_s + pY, hj_s_bnd⟩ = .star := by rw [← hfmY j_s hj_s_bnd]; exact hst_s
              have hjd1 := hinv.hmin.2 (.inr ⟨j_s, by omega⟩) hst_s
              have hjd2 := hinv.hmin.2 (.inr ⟨j_s + pY, hj_s_bnd⟩) hst2
              dsimp [vslotDist2, slotDist] at hjd1 hjd2
              rcases hnot_mid with hd_lt | hd_gt
              · let x2 : Nat := ((j_s + pY : Nat) + d).toNat
                have hx2 : x2 < mX := by dsimp [x2]; omega
                have he := hfc.2 x2 hx2 (j_s + pY) hj_s_bnd (by dsimp [x2]; omega)
                exact ⟨hfc, ⟨x2, hx2⟩, ⟨j_s + pY, hj_s_bnd⟩, by dsimp [x2]; omega, he.trans hst2, hst2⟩
              · let x1 : Nat := (j_s + d).toNat
                have hx1 : x1 < mX := by dsimp [x1]; omega
                have he := hfc.2 x1 hx1 j_s (by omega) (by dsimp [x1]; omega)
                exact ⟨hfc, ⟨x1, hx1⟩, ⟨j_s, by omega⟩, by dsimp [x1]; omega, he.trans hst_s, hst_s⟩
            rcases hnot_mid with hd_lt | hd_gt
            · have hgap_d : HitsGap mY mX pY (-d) := by
                have hjlt := j.isLt
                exact ⟨by omega, by omega⟩
              have hgap_L := r3c2_fmc_gap_is_star hmYX hSY hno_mid hfc_dL hg_lo hg_hi (by omega) (by omega)
              by_cases hdeq : d = dL
              · subst hdeq
                have hjeq : j = ⟨g, hg_mY⟩ := Fin.ext (by dsimp [x_d] at hix ⊢; omega)
                exact ih'.1 (congrArg Sum.inr hjeq)
              · by_cases hlt : d < dL
                · exact huniq (-dL) (-d) (by omega)
                    (r3c2_starCrossShift_swap hgap_L.1) (r3c2_starCrossShift_swap hsc_d)
                    hgap_L.2 hgap_d (Or.inr (Or.inr ⟨by omega, by omega⟩))
                · exact huniq (-d) (-dL) (by omega)
                    (r3c2_starCrossShift_swap hsc_d) (r3c2_starCrossShift_swap hgap_L.1)
                    hgap_d hgap_L.2 (Or.inr (Or.inr ⟨by omega, by omega⟩))
            · have hfmX := r3c2_lr_cross_makes_fm hmYX hdL_lt hd_gt hfc_dL hfc
              have hp_pos : 0 < (d - dL).toNat := by omega
              have hp_gt := hpX_bnd (d - dL).toNat hp_pos hfmX
              have hj_ge0 : (0 : Int) ≤ j.val := by omega
              dsimp [x_d] at hix
              omega
  exact (hP hsc rfl).1 rfl

private theorem r3c2_no_dL_dR_gap_deadend_sc {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY) (hg_mY : g < mY)
    (hg_sc : Y ⟨g, hg_mY⟩ = .star ∨ Y ⟨g, hg_mY⟩ = .col c)
    {dL : Int} (hdL_lt : dL < 0) (hfc_dL : FullMatchCross X Y dL)
    (hxd_lo : mY - pY ≤ (g : Int) + dL) (hxd_hi : (g : Int) + dL < mX)
    (hno_dR : ∀ d : Int, (mX : Int) - mY < d → StarCrossShift X Y d →
      (mX : Int) ≤ (g : Int) + d) :
    False := by
  rcases hg_sc with hst | hcol
  · exact r3c2_no_dL_dR_gap_deadend_star hmYX hinv hSY hpY_min hno_mid hpX_bnd huniq
      hg_lo hg_hi hg_mY hst hdL_lt hfc_dL hxd_lo hxd_hi hno_dR
  · exact r3c2_no_dL_dR_gap_deadend hmYX hinv hSY hpY_min hno_mid hpX_bnd huniq
      hg_lo hg_hi hg_mY (r3c2_reach_of_col hinv hc (.inr ⟨g, hg_mY⟩) hcol)
      hdL_lt hfc_dL hxd_lo hxd_hi hno_dR

private theorem r3c2_sub3_hnok_delta_zero {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {dR : Int}
    (hmYX : mY ≤ mX)
    (hbc : BlocksCross X Y c 0)
    (hdR_gt : (mX : Int) - mY < dR)
    (hfc : FullMatchCross X Y dR)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - 0 = y₀)
    (hw : (X ⟨x₀, hx₀⟩ = .star ∧ Y ⟨y₀, hy₀⟩ = .col c) ∨
          (X ⟨x₀, hx₀⟩ = .col c ∧ Y ⟨y₀, hy₀⟩ = .star))
    (hyd_hi : (y₀ : Int) + dR < mX) :
    Blocks1 X c dR.toNat := by
  have hdR_pos : 0 < dR.toNat := by omega
  have hdR_lt : dR.toNat < mX := by omega
  refine ⟨hdR_pos, hdR_lt, fun i hi => ?_, ⟨y₀, by omega, ?_⟩⟩
  · have hi_mY : i < mY := by omega
    have h1 := hbc.1 i (by omega) i hi_mY (by omega)
    have h2 := hfc.2 (i + dR.toNat) hi i hi_mY (by omega)
    rw [h2]
    exact h1
  · have h2 := hfc.2 (y₀ + dR.toNat) (by omega) y₀ hy₀ (by omega)
    have hx_eq : x₀ = y₀ := by omega
    subst hx_eq
    rw [h2]
    exact hw

private theorem r3c2_sub3_hnok_q_x_dL {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {delta dR : Int}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hdel_0 : 0 ≤ delta) (hdR_gt : (mX : Int) - mY < dR) (hdel_lt : delta < dR)
    (hfc : FullMatchCross X Y dR)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hdR_min : ∀ d : Int, (mX : Int) - mY < d → d < dR → StarCrossShift X Y d →
      (mX : Int) ≤ (y₀ : Int) + d)
    (hw : (X ⟨x₀, hx₀⟩ = .star ∧ Y ⟨y₀, hy₀⟩ = .col c) ∨
          (X ⟨x₀, hx₀⟩ = .col c ∧ Y ⟨y₀, hy₀⟩ = .star))
    (hy₀_lo : mY - pY ≤ y₀) (hyd_hi : (y₀ : Int) + dR < mX)
    (hmin_y : ∀ (y : Nat) (_ : y < y₀) (_ : 0 ≤ (y : Int) + delta) (_ : (y : Int) + delta < mX),
      X ⟨((y : Int) + delta).toNat, by omega⟩ = Y ⟨y, by omega⟩)
    (hno_k : ¬ ∃ k : Nat, 1 ≤ k ∧ k * (dR - delta).toNat ≤ y₀ ∧
      y₀ - k * (dR - delta).toNat < mY - pY) :
    let s : Nat := (dR - delta).toNat
    let q₀ : Nat := y₀ % s
    let q_x : Nat := (q₀ + delta).toNat
    mY - pY ≤ q₀ ∧ q₀ < s ∧ mY - pY < s ∧ q_x < mX ∧
      X ⟨q_x, by
        have hq_le : q₀ ≤ y₀ := Nat.mod_le y₀ s
        dsimp [q_x]; omega⟩ = X ⟨x₀, hx₀⟩ ∧
      ∃ dL : Int, dL < 0 ∧ StarCrossShift X Y dL ∧ HitsGap mY mX pY (-dL) ∧
        (pY : Int) ≤ (q_x : Int) - dL ∧ (q_x : Int) - dL < mY := by
  intro s q₀ q_x
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  have hs0 : 0 < s := by dsimp [s]; omega
  have hs_eq : (s : Int) = dR - delta := by dsimp [s]; omega
  let k₀ : Nat := y₀ / s
  have hdiv : y₀ = k₀ * s + q₀ := by
    dsimp [k₀, q₀]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod y₀ s).symm
  have hq₀_lt : q₀ < s := Nat.mod_lt y₀ hs0
  have hq₀_lo : mY - pY ≤ q₀ := by
    by_cases hk : k₀ = 0
    · rw [hk, Nat.zero_mul, Nat.zero_add] at hdiv
      omega
    · have hk1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk
      have hks_ge : s ≤ k₀ * s := by
        calc s = 1 * s := (Nat.one_mul s).symm
          _ ≤ k₀ * s := Nat.mul_le_mul_right s hk1
      have hkle : k₀ * (dR - delta).toNat ≤ y₀ := by
        dsimp [s] at hdiv
        rw [hdiv]
        exact Nat.le_add_right _ _
      have hq₀_sub : y₀ - k₀ * (dR - delta).toNat = q₀ := by
        dsimp [s] at hdiv
        omega
      exact Classical.byContradiction fun hlt => hno_k ⟨k₀, hk1, hkle, by rw [hq₀_sub]; omega⟩
  have hrs : mY - pY < s := by
    by_cases hk : k₀ = 0
    · rw [hk, Nat.zero_mul, Nat.zero_add] at hdiv
      omega
    · have hk1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk
      have hks_ge : s ≤ k₀ * s := by
        calc s = 1 * s := (Nat.one_mul s).symm
          _ ≤ k₀ * s := Nat.mul_le_mul_right s hk1
      omega
  have hq₀_le_y₀ : q₀ ≤ y₀ := Nat.mod_le y₀ s
  have hqx_lt : q_x < mX := by dsimp [q_x]; omega
  have hqx_lo : mY - pY ≤ q_x := by dsimp [q_x]; omega
  have hqx_hi : q_x ≤ mX - 1 - (mY - pY) := by dsimp [q_x]; omega
  have hs_eq : (s : Int) = dR - delta := by dsimp [s]; omega
  have hchainX : ∀ (t a : Nat) (_ : a + t * s ≤ y₀),
      X ⟨((a : Int) + delta).toNat, by omega⟩ =
      X ⟨(((a + t * s : Nat) : Int) + delta).toNat, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro a ha
      simp
    | succ t ih =>
      intro a ha
      have hmul : (t + 1) * s = t * s + s := Nat.succ_mul t s
      have ha1 : a + t * s < y₀ := by rw [hmul] at ha; omega
      have h1 := ih a (by omega)
      have hmin1 := hmin_y (a + t * s) ha1 (by omega) (by omega)
      have hdR_eq : (dR.toNat : Int) = dR := by omega
      have hfc1 := hfc.2 (a + t * s + dR.toNat) (by rw [hmul] at ha; omega)
        (a + t * s) (by omega) (by omega)
      have hfc1' : Y ⟨a + t * s, by omega⟩ =
          X ⟨(((a + (t + 1) * s : Nat) : Int) + delta).toNat, by omega⟩ := by
        have hm_nat : a + (t + 1) * s = a + t * s + s := by rw [hmul]; omega
        rw [← hfc1]
        congr 1
        refine Fin.ext ?_
        dsimp
        rw [Int.add_mul, Int.one_mul]
        omega
      exact h1.trans (hmin1.trans hfc1')
  have hX_eq : X ⟨q_x, hqx_lt⟩ = X ⟨x₀, hx₀⟩ := by
    have hdiv' : q₀ + k₀ * s = y₀ := by rw [Nat.add_comm]; exact hdiv.symm
    have hdiv_int : ((q₀ + k₀ * s : Nat) : Int) = y₀ := congrArg Nat.cast hdiv'
    have h := hchainX k₀ q₀ (by omega)
    have hidx_l : (⟨((q₀ : Int) + delta).toNat, by omega⟩ : Fin mX) = ⟨q_x, hqx_lt⟩ := rfl
    have hidx_r : (⟨(((q₀ + k₀ * s : Nat) : Int) + delta).toNat, by omega⟩ : Fin mX) =
        ⟨x₀, hx₀⟩ := Fin.ext (by dsimp; omega)
    rw [hidx_l, hidx_r] at h
    exact h
  have hqx_sc : X ⟨q_x, hqx_lt⟩ = .star ∨ X ⟨q_x, hqx_lt⟩ = .col c := by
    rw [hX_eq]
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨dL, hsc_L, hlo_L, hhi_L⟩ :=
    r3c2_x_mid_sc_exists_cross (d₂ := mX - (mY - pY)) hmYX hinv hc hSY hno_mid
      (by omega) hpX_bnd hqx_lo hqx_hi hqx_lt hqx_sc
  have hdL_lt : dL < 0 := by
    rcases Int.lt_trichotomy dL 0 with hlt | heq | hgt
    · exact hlt
    · exfalso; exact hno_mid dL (by omega) (by omega) hsc_L
    · by_cases hmid : dL ≤ (mX : Int) - mY
      · exfalso; exact hno_mid dL (by omega) hmid hsc_L
      · exfalso
        have hdL_gt : (mX : Int) - mY < dL := by omega
        have hdL_lt_dR : dL < dR := by
          have : (q_x : Int) < dR := by dsimp [q_x]; omega
          omega
        have hbad := hdR_min dL hdL_gt hdL_lt_dR hsc_L
        omega
  have hhg_L : HitsGap mY mX pY (-dL) := by
    refine ⟨?_, ?_⟩
    · have : (mY : Int) - pY ≤ q_x := by omega
      omega
    · have : mY ≤ mX := hmYX
      have : 0 < pY := by omega
      omega
  have hpY_le_yd : (pY : Int) ≤ (q_x : Int) - dL := by
    refine Classical.byContradiction fun hlt_pY => ?_
    let y' : Nat := ((q_x : Int) - dL).toNat
    have hy'_lo : mY - pY ≤ y' := by dsimp [y']; omega
    have hy'_hi : y' < pY := by dsimp [y']; omega
    have hy'_mY : y' < mY := by omega
    have hY_eq' : Y ⟨y', hy'_mY⟩ = X ⟨q_x, hqx_lt⟩ :=
      (hsc_L.1.2 q_x hqx_lt y' hy'_mY (by dsimp [y']; omega)).symm
    have hy'_sc : Y ⟨y', hy'_mY⟩ = .star ∨ Y ⟨y', hy'_mY⟩ = .col c := by
      rw [hY_eq', hX_eq]
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    by_cases hno_dR' : ∀ d : Int, (mX : Int) - mY < d → StarCrossShift X Y d →
        (mX : Int) ≤ (y' : Int) + d
    · exact r3c2_no_dL_dR_gap_deadend_sc hmYX hinv hc hSY hpY_min hno_mid hpX_bnd huniq
        hy'_lo hy'_hi hy'_mY hy'_sc hdL_lt hsc_L.1 (by dsimp [y']; omega) (by dsimp [y']; omega) hno_dR'
    · obtain ⟨dR', hdR'_gt, hsc_R', hy'dR'_lt⟩ :
          ∃ d : Int, (mX : Int) - mY < d ∧ StarCrossShift X Y d ∧ (y' : Int) + d < mX :=
        Classical.byContradiction fun hnone => hno_dR' fun d hd hsc =>
          Classical.byContradiction fun hlt => hnone ⟨d, hd, hsc, by omega⟩
      have hfmX := r3c2_lr_cross_makes_fm hmYX hdL_lt hdR'_gt hsc_L.1 hsc_R'.1
      have hp_gt := hpX_bnd (dR' - dL).toNat (by omega) hfmX
      have : (dR' - dL).toNat = ((y' : Int) + dR' - q_x).toNat := by
        congr 1; dsimp [y']; omega
      omega
  refine ⟨hq₀_lo, hq₀_lt, hrs, hqx_lt, hX_eq, dL, hdL_lt, hsc_L, hhg_L, hpY_le_yd, hhi_L⟩

private theorem r3c2_sub3_hnok_delta_ge_diff {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {delta dL : Int}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (hbc : BlocksCross X Y c delta)
    (hdL_lt : dL < 0) (hfcL : FullMatchCross X Y dL)
    (hdel_ge : (mX : Int) - mY ≤ delta)
    {q_x : Nat} (hqx_mX : q_x < mX)
    (hpY_le_qd : (pY : Int) ≤ (q_x : Int) - dL) (hqd_lt : (q_x : Int) - dL < mY)
    (hq₀_lo : (mY - pY : Int) ≤ (q_x : Int) - delta) :
    Blocks1 X c (delta - dL).toNat := by
  let t : Nat := (delta - dL).toNat
  have ht_pos : 0 < t := by dsimp [t]; omega
  have ht_lt_pY : t < pY := by dsimp [t]; omega
  have ht_le_bnd : t ≤ mX - (mY - pY) := by omega
  have ht_lt_mX : t < mX := by omega
  have hbp_all : ∀ (i : Nat) (hi : i + t < mX),
      X ⟨i, by omega⟩ ≠ .qmark ∧ X ⟨i + t, hi⟩ ≠ .qmark ∧
      (X ⟨i, by omega⟩ = X ⟨i + t, hi⟩ ∨
        (X ⟨i, by omega⟩ = .star ∧ X ⟨i + t, hi⟩ = .col c) ∨
        (X ⟨i, by omega⟩ = .col c ∧ X ⟨i + t, hi⟩ = .star)) := by
    intro i hi
    let j : Nat := ((i : Int) - dL).toNat
    have hj_lt : j < mY := by dsimp [j, t] at hi ⊢; omega
    have hL := hfcL.2 i (by omega) j hj_lt (by dsimp [j]; omega)
    have hdel := hbc.1 (i + t) hi j hj_lt (by dsimp [j, t]; omega)
    have hdel_sym := r3c2SymEq_to_blockPair hdel.2.1 hdel.1
      (r3c2SymEq_symm (r3c2SymEq_of_blockPair hdel))
    rw [hL]
    exact hdel_sym
  have hnot_fm : ¬ FullMatch1 X t := fun hfm => by
    have hgt := hpX_bnd t ht_pos hfm
    omega
  have hex_neq : ∃ i : Nat, ∃ hi : i + t < mX, X ⟨i, by omega⟩ ≠ X ⟨i + t, hi⟩ :=
    Classical.byContradiction fun hnone => hnot_fm fun i hi =>
      Classical.byContradiction fun hneq => hnone ⟨i, hi, hneq⟩
  obtain ⟨i, hi, hneq⟩ := hex_neq
  have hbp := hbp_all i hi
  rcases hbp.2.2 with heq | hsc | hcs
  · exact absurd heq hneq
  · exact ⟨ht_pos, ht_lt_mX, hbp_all, ⟨i, hi, Or.inl hsc⟩⟩
  · exact ⟨ht_pos, ht_lt_mX, hbp_all, ⟨i, hi, Or.inr hcs⟩⟩

private theorem r3c2_sub3_hnok_s_eq_t {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {delta dR dL : Int}
    (hmYX : mY ≤ mX)
    (hbc : BlocksCross X Y c delta)
    (_hdel_0 : 0 ≤ delta) (hdR_gt : (mX : Int) - mY < dR) (hdL_lt : dL < 0)
    (hfcR : FullMatchCross X Y dR) (hfcL : FullMatchCross X Y dL)
    (hs_eq_t : dR - delta = delta - dL)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hw : (X ⟨x₀, hx₀⟩ = .star ∧ Y ⟨y₀, hy₀⟩ = .col c) ∨
          (X ⟨x₀, hx₀⟩ = .col c ∧ Y ⟨y₀, hy₀⟩ = .star))
    (hyd_hi : (y₀ : Int) + dR < mX)
    (hhi_L : ∃ j : Nat, 0 ≤ (j : Int) + delta - dL ∧ (j : Int) + delta - dL < mY) :
    Blocks1 X c (dR - delta).toNat := by
  let s : Nat := (dR - delta).toNat
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hs_lt_mX : s < mX := by dsimp [s]; omega
  refine ⟨hs_pos, hs_lt_mX, fun i hi => ?_, ⟨x₀, by omega, ?_⟩⟩
  · by_cases hi_del : (i : Int) < delta
    · let j : Nat := ((i : Int) - dL).toNat
      have hj_lt : j < mY := by
        rcases hhi_L with ⟨j', hj'⟩
        dsimp [j]
        omega
      have hL := hfcL.2 i (by omega) j hj_lt (by dsimp [j]; omega)
      have hdel := hbc.1 (i + s) hi j hj_lt (by dsimp [j, s]; omega)
      rw [hL]
      exact r3c2SymEq_to_blockPair hdel.2.1 hdel.1
        (r3c2SymEq_symm (r3c2SymEq_of_blockPair hdel))
    · let j : Nat := ((i : Int) - delta).toNat
      have hj_lt : j < mY := by dsimp [j] at hi ⊢; omega
      have hdel := hbc.1 i (by omega) j hj_lt (by dsimp [j]; omega)
      have hR := hfcR.2 (i + s) hi j hj_lt (by dsimp [j, s]; omega)
      rw [hR]
      exact hdel
  · have hR := hfcR.2 (x₀ + s) (by dsimp [s]; omega) y₀ hy₀ (by dsimp [s]; omega)
    rw [hR]
    exact hw

private theorem r3c2_sub3_hnok_fw_Y {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {delta dR dL : Int}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (hbc : BlocksCross X Y c delta)
    (hdel_0 : 0 ≤ delta) (hdel_lt : delta ≤ (mX : Int) - mY)
    (hdR_gt : (mX : Int) - mY < dR) (hdL_lt : dL < 0)
    (hfcR : FullMatchCross X Y dR) (hfcL : FullMatchCross X Y dL)
    (hs_lt_mY : (dR - delta).toNat < mY)
    (ht_lt_pY : (delta - dL).toNat < pY)
    (hfw_cond : (dR - delta).toNat + (delta - dL).toNat -
      Nat.gcd (dR - delta).toNat (delta - dL).toNat ≤ mY) :
    Blocks1 X c (Nat.gcd (dR - delta).toNat (delta - dL).toNat) := by
  let s : Nat := (dR - delta).toNat
  let t : Nat := (delta - dL).toNat
  let g₁ : Nat := Nat.gcd s t
  have hs0 : 0 < s := by dsimp [s]; omega
  have ht0 : 0 < t := by dsimp [t]; omega
  have hg1_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left t hs0
  have hg1_dvd_s : g₁ ∣ s := Nat.gcd_dvd_left s t
  have hg1_dvd_t : g₁ ∣ t := Nat.gcd_dvd_right s t
  have hg1_le_s : g₁ ≤ s := Nat.le_of_dvd hs0 hg1_dvd_s
  have hg1_le_t : g₁ ≤ t := Nat.le_of_dvd ht0 hg1_dvd_t
  have hg1_lt_mX : g₁ < mX := by omega
  have hY_nq : ∀ (j : Nat) (hj : j < mY), Y ⟨j, hj⟩ ≠ .qmark := fun j hj =>
    (hbc.1 (j + delta.toNat) (by omega) j hj (by omega)).2.1
  have hX_nq : ∀ (i : Nat) (hi : i < mX), X ⟨i, hi⟩ ≠ .qmark := by
    intro i hi
    by_cases hi_del : (i : Int) < delta
    · let j : Nat := ((i : Int) - dL).toNat
      have hj_lt : j < mY := by dsimp [j, t]; omega
      have hL := hfcL.2 i hi j hj_lt (by dsimp [j]; omega)
      rw [hL]; exact hY_nq j hj_lt
    · by_cases hi_mid : (i : Int) - delta < mY
      · let j : Nat := ((i : Int) - delta).toNat
        have hj_lt : j < mY := by dsimp [j]; omega
        exact (hbc.1 i hi j hj_lt (by dsimp [j]; omega)).1
      · let j : Nat := ((i : Int) - dR).toNat
        have hj_lt : j < mY := by dsimp [j]; omega
        have hR := hfcR.2 i hi j hj_lt (by dsimp [j]; omega)
        rw [hR]; exact hY_nq j hj_lt
  let RY : Nat → Nat → Prop := fun a b =>
    ∃ (ha : a < mY) (hb : b < mY), R3c2SymEq c (Y ⟨a, ha⟩) (Y ⟨b, hb⟩)
  have hRY_refl : ∀ a, a < mY → RY a a := fun a ha => ⟨ha, ha, r3c2SymEq_refl c _⟩
  have hRY_symm : ∀ a b, RY a b → RY b a := fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, r3c2SymEq_symm h⟩
  have hRY_trans : ∀ a b d, RY a b → RY b d → RY a d :=
    fun _ _ _ ⟨ha, hb, h1⟩ ⟨_, hd, h2⟩ => ⟨ha, hd, r3c2SymEq_trans h1 h2⟩
  have hRs : ∀ j, j + s < mY → RY j (j + s) := by
    intro j hj
    have hR := hfcR.2 (j + dR.toNat) (by dsimp [s] at hj; omega) j (by omega) (by omega)
    have hdel := hbc.1 (j + dR.toNat) (by dsimp [s] at hj; omega) (j + s) hj (by dsimp [s]; omega)
    refine ⟨by omega, hj, ?_⟩
    rw [← hR]
    exact r3c2SymEq_of_blockPair hdel
  have hRt : ∀ j, j + t < mY → RY j (j + t) := by
    intro j hj
    have hdel := hbc.1 (j + delta.toNat) (by omega) j (by omega) (by omega)
    have hL := hfcL.2 (j + delta.toNat) (by omega) (j + t) hj (by dsimp [t]; omega)
    have hR := r3c2SymEq_of_blockPair hdel
    rw [hL] at hR
    exact ⟨by omega, hj, r3c2SymEq_symm hR⟩
  have hRg_ry : ∀ j, j + g₁ < mY → RY j (j + g₁) :=
    r3c2_rel_fine_wilf RY hRY_refl hRY_symm hRY_trans hRs hRt hs0 ht0 hfw_cond
  have hRg : ∀ (j : Nat) (hj : j + g₁ < mY), R3c2SymEq c (Y ⟨j, by omega⟩) (Y ⟨j + g₁, hj⟩) :=
    fun j hj => let ⟨_, _, h⟩ := hRg_ry j hj; h
  have hR_mul_ry : ∀ k a, a + k * g₁ < mY → RY a (a + k * g₁) :=
    r3c2_rel_add_mul RY hRY_refl hRY_trans hRg_ry
  have hR_mul : ∀ a k (ha : a + k * g₁ < mY),
      R3c2SymEq c (Y ⟨a, by omega⟩) (Y ⟨a + k * g₁, ha⟩) :=
    fun a k ha => let ⟨_, _, h⟩ := hR_mul_ry k a ha; h
  have hbp_all : ∀ (i : Nat) (hi : i + g₁ < mX),
      X ⟨i, by omega⟩ ≠ .qmark ∧ X ⟨i + g₁, hi⟩ ≠ .qmark ∧
      (X ⟨i, by omega⟩ = X ⟨i + g₁, hi⟩ ∨
        (X ⟨i, by omega⟩ = .star ∧ X ⟨i + g₁, hi⟩ = .col c) ∨
        (X ⟨i, by omega⟩ = .col c ∧ X ⟨i + g₁, hi⟩ = .star)) := by
    intro i hi
    apply r3c2SymEq_to_blockPair (hX_nq i (by omega)) (hX_nq (i + g₁) hi)
    by_cases hi_del : (i : Int) < delta
    · by_cases hi_g_del : (i + g₁ : Int) < delta
      · let j : Nat := ((i : Int) - dL).toNat
        have hj_g : j + g₁ < mY := by dsimp [j, t] at *; omega
        have hL1 := hfcL.2 i (by omega) j (by omega) (by dsimp [j]; omega)
        have hL2 := hfcL.2 (i + g₁) hi (j + g₁) hj_g (by dsimp [j]; omega)
        rw [hL1, hL2]
        exact hRg j hj_g
      · let j₁ : Nat := ((i : Int) + g₁ - delta).toNat
        let j₂ : Nat := ((i : Int) - dL).toNat
        have hj₁_lt : j₁ < mY := by dsimp [j₁]; omega
        have hj₂_lt : j₂ < mY := by dsimp [j₂, t] at *; omega
        have hL1 := hfcL.2 i (by omega) j₂ hj₂_lt (by dsimp [j₂]; omega)
        have hdel2 := r3c2SymEq_of_blockPair (hbc.1 (i + g₁) hi j₁ hj₁_lt (by dsimp [j₁]; omega))
        have hkm : ∃ k : Nat, j₁ + k * g₁ = j₂ := by
          obtain ⟨kt, hkt⟩ := hg1_dvd_t
          refine ⟨kt - 1, ?_⟩
          have hkt1 : 1 ≤ kt := by
            rcases Nat.eq_zero_or_pos kt with hk0 | hkpos
            · rw [hk0, Nat.mul_zero] at hkt; omega
            · exact hkpos
          have hmul : (kt - 1) * g₁ + g₁ = kt * g₁ := by
            calc (kt - 1) * g₁ + g₁ = (kt - 1 + 1) * g₁ := (Nat.succ_mul (kt - 1) g₁).symm
              _ = kt * g₁ := by congr 1; omega
          have hkt_eq : t = kt * g₁ := by rw [hkt, Nat.mul_comm]
          dsimp [j₁, j₂, t]
          omega
        obtain ⟨k, hk_eq⟩ := hkm
        have hmul_rel := hR_mul j₁ k (by rw [hk_eq]; exact hj₂_lt)
        have hidx : (⟨j₁ + k * g₁, by rw [hk_eq]; exact hj₂_lt⟩ : Fin mY) = ⟨j₂, hj₂_lt⟩ :=
          Fin.ext hk_eq
        rw [hidx] at hmul_rel
        rw [hL1]
        exact r3c2SymEq_trans (r3c2SymEq_symm hmul_rel) (r3c2SymEq_symm hdel2)
    · by_cases hi_mid : (i : Int) - delta + g₁ < mY
      · let j : Nat := ((i : Int) - delta).toNat
        have hj_g : j + g₁ < mY := by dsimp [j]; omega
        have h1 := r3c2SymEq_of_blockPair (hbc.1 i (by omega) j (by omega) (by dsimp [j]; omega))
        have h2 := r3c2SymEq_of_blockPair (hbc.1 (i + g₁) hi (j + g₁) hj_g (by dsimp [j]; omega))
        exact r3c2SymEq_trans h1 (r3c2SymEq_trans (hRg j hj_g) (r3c2SymEq_symm h2))
      · by_cases hi_dR : dR ≤ (i : Int)
        · let j : Nat := ((i : Int) - dR).toNat
          have hj_g : j + g₁ < mY := by dsimp [j]; omega
          have hR1 := hfcR.2 i (by omega) j (by omega) (by dsimp [j]; omega)
          have hR2 := hfcR.2 (i + g₁) hi (j + g₁) hj_g (by dsimp [j]; omega)
          rw [hR1, hR2]
          exact hRg j hj_g
        · let j₁ : Nat := ((i : Int) + g₁ - dR).toNat
          let j₂ : Nat := ((i : Int) - delta).toNat
          have hj₁_lt : j₁ < mY := by dsimp [j₁]; omega
          have hj₂_lt : j₂ < mY := by dsimp [j₂, s]; omega
          have hdel1 := r3c2SymEq_of_blockPair (hbc.1 i (by omega) j₂ hj₂_lt (by dsimp [j₂]; omega))
          have hR2 := hfcR.2 (i + g₁) hi j₁ hj₁_lt (by dsimp [j₁]; omega)
          have hkm : ∃ k : Nat, j₁ + k * g₁ = j₂ := by
            obtain ⟨ks, hks⟩ := hg1_dvd_s
            refine ⟨ks - 1, ?_⟩
            have hks1 : 1 ≤ ks := by
              rcases Nat.eq_zero_or_pos ks with hk0 | hkpos
              · rw [hk0, Nat.mul_zero] at hks; omega
              · exact hkpos
            have hmul : (ks - 1) * g₁ + g₁ = ks * g₁ := by
              calc (ks - 1) * g₁ + g₁ = (ks - 1 + 1) * g₁ := (Nat.succ_mul (ks - 1) g₁).symm
                _ = ks * g₁ := by congr 1; omega
            have hks_eq : s = ks * g₁ := by rw [hks, Nat.mul_comm]
            dsimp [j₁, j₂, s]
            omega
          obtain ⟨k, hk_eq⟩ := hkm
          have hmul_rel := hR_mul j₁ k (by rw [hk_eq]; exact hj₂_lt)
          have hidx : (⟨j₁ + k * g₁, by rw [hk_eq]; exact hj₂_lt⟩ : Fin mY) = ⟨j₂, hj₂_lt⟩ :=
            Fin.ext hk_eq
          rw [hidx] at hmul_rel
          rw [hR2]
          exact r3c2SymEq_trans hdel1 (r3c2SymEq_symm hmul_rel)
  have hnot_fm : ¬ FullMatch1 X g₁ := fun hfm => by
    have hgt := hpX_bnd g₁ hg1_pos hfm
    omega
  have hex_neq : ∃ i : Nat, ∃ hi : i + g₁ < mX, X ⟨i, by omega⟩ ≠ X ⟨i + g₁, hi⟩ :=
    Classical.byContradiction fun hnone => hnot_fm fun i hi =>
      Classical.byContradiction fun hneq => hnone ⟨i, hi, hneq⟩
  obtain ⟨i, hi, hneq⟩ := hex_neq
  have hbp := hbp_all i hi
  rcases hbp.2.2 with heq | hsc | hcs
  · exact absurd heq hneq
  · exact ⟨hg1_pos, hg1_lt_mX, hbp_all, ⟨i, hi, Or.inl hsc⟩⟩
  · exact ⟨hg1_pos, hg1_lt_mX, hbp_all, ⟨i, hi, Or.inr hcs⟩⟩

private theorem r3c2_sub3_hnok_no_mid_gap {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {dR dL : Int}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hdR_gt : (mX : Int) - mY < dR) (_hdL_lt : dL < 0)
    (hhg_L : HitsGap mY mX pY (-dL)) (hsc_L : StarCrossShift X Y dL)
    {y₀ : Nat} (hy₀_lo : mY - pY ≤ y₀) (hyd_hi : (y₀ : Int) + dR < mX)
    (hdR_min : ∀ d : Int, (mX : Int) - mY < d → d < dR → StarCrossShift X Y d →
      (mX : Int) ≤ (y₀ : Int) + d)
    {i : Nat} (hi_lo : (mY : Int) + dL ≤ i) (hi_hi : (i : Int) < dR) :
    X ⟨i, by omega⟩ ≠ .star ∧ X ⟨i, by omega⟩ ≠ .col c := by
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  have hi_mX : i < mX := by omega
  have hxi_lo : mY - pY ≤ i := by
    have := hhg_L.1
    omega
  have hxi_hi : i ≤ mX - 1 - (mY - pY) := by omega
  constructor
  · intro hst
    obtain ⟨d, hsc_d, hlo_d, hhi_d⟩ :=
      r3c2_x_mid_sc_exists_cross (d₂ := mX - (mY - pY)) hmYX hinv hc hSY hno_mid
        (by omega) hpX_bnd hxi_lo hxi_hi hi_mX (Or.inl hst)
    rcases Int.lt_trichotomy d 0 with hlt | heq | hgt
    · have hhg_d : HitsGap mY mX pY (-d) := by
        refine ⟨?_, ?_⟩
        · have := hhg_L.1; omega
        · have : 0 < pY := by omega
          omega
      have hsame : SameRegion mY mX (-d) (-dL) := by
        right; right
        exact ⟨by omega, by omega⟩
      exact huniq (-d) (-dL) (by omega)
        (r3c2_starCrossShift_swap hsc_d) (r3c2_starCrossShift_swap hsc_L)
        hhg_d hhg_L hsame
    · exact hno_mid d (by omega) (by omega) hsc_d
    · by_cases hmid : d ≤ (mX : Int) - mY
      · exact hno_mid d (by omega) hmid hsc_d
      · have hbad := hdR_min d (by omega) (by omega) hsc_d
        omega
  · intro hcol
    obtain ⟨d, hsc_d, hlo_d, hhi_d⟩ :=
      r3c2_x_mid_sc_exists_cross (d₂ := mX - (mY - pY)) hmYX hinv hc hSY hno_mid
        (by omega) hpX_bnd hxi_lo hxi_hi hi_mX (Or.inr hcol)
    rcases Int.lt_trichotomy d 0 with hlt | heq | hgt
    · have hhg_d : HitsGap mY mX pY (-d) := by
        refine ⟨?_, ?_⟩
        · have := hhg_L.1; omega
        · have : 0 < pY := by omega
          omega
      have hsame : SameRegion mY mX (-d) (-dL) := by
        right; right
        exact ⟨by omega, by omega⟩
      exact huniq (-d) (-dL) (by omega)
        (r3c2_starCrossShift_swap hsc_d) (r3c2_starCrossShift_swap hsc_L)
        hhg_d hhg_L hsame
    · exact hno_mid d (by omega) (by omega) hsc_d
    · by_cases hmid : d ≤ (mX : Int) - mY
      · exact hno_mid d (by omega) hmid hsc_d
      · have hbad := hdR_min d (by omega) (by omega) hsc_d
        omega

private theorem r3c2_pigeonhole_lt :
    ∀ (n : Nat) (f : Nat → Nat), (∀ k : Nat, k ≤ n → f k < n) →
      ∃ a b : Nat, a < b ∧ b ≤ n ∧ f a = f b
  | 0, f, hf => by
    exfalso
    have := hf 0 (Nat.le_refl 0)
    omega
  | n + 1, f, hf => by
    by_cases hex : ∃ k : Nat, k ≤ n ∧ f k = n
    · obtain ⟨k, hk_le, hfk⟩ := hex
      by_cases hfn1 : f (n + 1) = n
      · exact ⟨k, n + 1, by omega, Nat.le_refl (n + 1), hfk.trans hfn1.symm⟩
      · by_cases hex2 : ∃ j : Nat, j ≤ n ∧ j ≠ k ∧ f j = n
        · obtain ⟨j, hj_le, hjne, hfj⟩ := hex2
          rcases Nat.lt_trichotomy j k with hlt | heq | hgt
          · exact ⟨j, k, hlt, by omega, hfj.trans hfk.symm⟩
          · exact absurd heq hjne
          · exact ⟨k, j, hgt, by omega, hfk.trans hfj.symm⟩
        · let g : Nat → Nat := fun j => if j < k then f j else f (j + 1)
          have hg : ∀ j : Nat, j ≤ n → g j < n := by
            intro j hj
            dsimp [g]
            split
            · rename_i hjk
              have hlt := hf j (by omega)
              have hne : f j ≠ n := fun heq => hex2 ⟨j, by omega, by omega, heq⟩
              omega
            · rename_i hjk
              by_cases hjn : j = n
              · have hlt := hf (n + 1) (Nat.le_refl (n + 1))
                rw [hjn]
                omega
              · have hlt := hf (j + 1) (by omega)
                have hne : f (j + 1) ≠ n := fun heq => hex2 ⟨j + 1, by omega, by omega, heq⟩
                omega
          obtain ⟨a, b, hab, hbn, hgab⟩ := r3c2_pigeonhole_lt n g hg
          dsimp [g] at hgab
          split at hgab <;> split at hgab
          · exact ⟨a, b, hab, by omega, hgab⟩
          · exact ⟨a, b + 1, by omega, by omega, hgab⟩
          · rename_i ha hb
            exfalso; omega
          · exact ⟨a + 1, b + 1, by omega, by omega, hgab⟩
    · have hf' : ∀ k : Nat, k ≤ n → f k < n := by
        intro k hk
        have hlt := hf k (by omega)
        have hne : f k ≠ n := fun heq => hex ⟨k, hk, heq⟩
        omega
      obtain ⟨a, b, hab, hbn, hfab⟩ := r3c2_pigeonhole_lt n f hf'
      exact ⟨a, b, hab, by omega, hfab⟩

private theorem r3c2_coprime_dvd_of_mul_dvd {s t u v : Nat}
    (hs0 : 0 < s) (_ht0 : 0 < t)
    (heq : u * (s + t) = v * t) :
    (s + t) / Nat.gcd s t ∣ v := by
  let g : Nat := Nat.gcd s t
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t hs0
  let s' : Nat := s / g
  let t' : Nat := t / g
  have hs_eq : s' * g = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  have ht_eq : t' * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right s t)
  have hst_eq : (s' + t') * g = s + t := by rw [Nat.add_mul, hs_eq, ht_eq]
  have hcop : Nat.Coprime s' t' := by
    change Nat.gcd s' t' = 1
    let k : Nat := Nat.gcd s' t'
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left t' (by
      have := Nat.le_of_dvd hs0 (Nat.gcd_dvd_left s t)
      dsimp [s']
      exact Nat.div_pos this hg_pos)
    have hks : k * g ∣ s := by
      have := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left s' t') g
      rwa [hs_eq] at this
    have hkt : k * g ∣ t := by
      have := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right s' t') g
      rwa [ht_eq] at this
    have hkg : k * g ∣ g := Nat.dvd_gcd hks hkt
    have hle : k * g ≤ g := Nat.le_of_dvd hg_pos hkg
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have ha_pos : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs0 (Nat.gcd_dvd_left s t)) hg_pos
      have := Nat.gcd_pos_of_pos_left t' ha_pos
      omega
    · by_cases hk1 : k = 1
      · exact hk1
      · have hk2 : 2 ≤ k := by omega
        have hm := Nat.mul_le_mul_right g hk2
        omega
  have hcop_sum : Nat.Coprime (s' + t') t' := by
    change Nat.gcd (s' + t') t' = 1
    rw [Nat.gcd_comm (s' + t') t', Nat.gcd_rec t' (s' + t')]
    have hmod : (s' + t') % t' = s' % t' := Nat.add_mod_right s' t'
    rw [hmod, ← Nat.gcd_rec t' s', Nat.gcd_comm t' s']
    exact hcop
  have hdiv_eq : (s + t) / g = s' + t' := by
    calc (s + t) / g = (s' + t') * g / g := by rw [hst_eq]
      _ = s' + t' := Nat.mul_div_cancel _ hg_pos
  rw [hdiv_eq]
  have heq' : u * (s' + t') * g = v * t' * g := by
    calc u * (s' + t') * g = u * ((s' + t') * g) := by rw [Nat.mul_assoc]
      _ = u * (s + t) := by rw [hst_eq]
      _ = v * t := heq
      _ = v * (t' * g) := by rw [ht_eq]
      _ = v * t' * g := by rw [Nat.mul_assoc]
  have heq'' : u * (s' + t') = v * t' := Nat.eq_of_mul_eq_mul_right hg_pos heq'
  have hdvd : (s' + t') ∣ v * t' := ⟨u, by rw [Nat.mul_comm (s' + t') u]; exact heq''.symm⟩
  exact hcop_sum.dvd_of_dvd_mul_right hdvd

private theorem r3c2_sub3_hnok_s_ge_mY {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {delta dR dL : Int}
    (hbc : BlocksCross X Y c delta)
    (hdel_0 : 0 ≤ delta) (hdel_lt : delta < (mX : Int) - mY)
    (hfcL : FullMatchCross X Y dL)
    (hs_ge : mY ≤ (dR - delta).toNat)
    (ht0 : 0 < (delta - dL).toNat)
    (_ht_lt : (delta - dL).toNat < mY)
    (hy₀ : Nat) (hy₀_lt : hy₀ < mY)
    (hx₀_sc : X ⟨((hy₀ : Int) + delta).toNat, by omega⟩ = .star ∨
              X ⟨((hy₀ : Int) + delta).toNat, by omega⟩ = .col c)
    (hno_mid_gap : ∀ (i : Nat) (hi : i < mX), (mY : Int) + dL ≤ i → (i : Int) < dR →
      X ⟨i, hi⟩ ≠ .star ∧ X ⟨i, hi⟩ ≠ .col c) :
    False := by
  let t : Nat := (delta - dL).toNat
  have hdel_eq : (delta.toNat : Int) = delta := by omega
  have ht_eq : (t : Int) = delta - dL := by dsimp [t]; omega
  have hdR_ge : (mY : Int) + delta ≤ dR := by omega
  let RY : Nat → Nat → Prop := fun a b =>
    ∃ (ha : a < mY) (hb : b < mY), R3c2SymEq c (Y ⟨a, ha⟩) (Y ⟨b, hb⟩)
  have hRY_refl : ∀ a, a < mY → RY a a := fun a ha => ⟨ha, ha, r3c2SymEq_refl c _⟩
  have hRY_trans : ∀ a b d, RY a b → RY b d → RY a d :=
    fun _ _ _ ⟨ha, hb, h1⟩ ⟨_, hd, h2⟩ => ⟨ha, hd, r3c2SymEq_trans h1 h2⟩
  have hRt : ∀ j, j + t < mY → RY j (j + t) := by
    intro j hj
    have hdel := hbc.1 (j + delta.toNat) (by omega) j (by omega) (by omega)
    have hL := hfcL.2 (j + delta.toNat) (by omega) (j + t) hj (by omega)
    have hR := r3c2SymEq_of_blockPair hdel
    rw [hL] at hR
    exact ⟨by omega, hj, r3c2SymEq_symm hR⟩
  have hR_mul_ry : ∀ k a, a + k * t < mY → RY a (a + k * t) :=
    r3c2_rel_add_mul RY hRY_refl hRY_trans hRt
  let k : Nat := (mY - 1 - hy₀) / t
  let j₁ : Nat := hy₀ + k * t
  have hj₁_lt : j₁ < mY := by
    dsimp [j₁, k]
    have hle : (mY - 1 - hy₀) / t * t ≤ mY - 1 - hy₀ := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (mY - 1 - hy₀) t
    omega
  have hj₁_lo : mY - t ≤ j₁ := by
    dsimp [j₁, k]
    have hmod := Nat.div_add_mod (mY - 1 - hy₀) t
    have hmod_lt : (mY - 1 - hy₀) % t < t := Nat.mod_lt _ ht0
    have hm1 : t * ((mY - 1 - hy₀) / t) = (mY - 1 - hy₀) / t * t := Nat.mul_comm _ _
    omega
  have hi_lo : (mY : Int) + dL ≤ (j₁ + delta.toNat : Nat) := by omega
  have hi_hi : ((j₁ + delta.toNat : Nat) : Int) < dR := by omega
  have hno := hno_mid_gap (j₁ + delta.toNat) (by omega) hi_lo hi_hi
  obtain ⟨_, _, hR_y₀_j₁⟩ := hR_mul_ry k hy₀ hj₁_lt
  have hdel_j₁ := hbc.1 (j₁ + delta.toNat) (by omega) j₁ hj₁_lt (by omega)
  have hdel_y₀ := hbc.1 (((hy₀ : Int) + delta).toNat) (by omega) hy₀ hy₀_lt (by omega)
  have hR_x₀_xi := r3c2SymEq_trans (r3c2SymEq_of_blockPair hdel_y₀)
    (r3c2SymEq_trans hR_y₀_j₁ (r3c2SymEq_symm (r3c2SymEq_of_blockPair hdel_j₁)))
  have hbp_x₀_xi := r3c2SymEq_to_blockPair hdel_y₀.1 hdel_j₁.1 hR_x₀_xi
  rcases hbp_x₀_xi.2.2 with heq | ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [heq] at hx₀_sc
    rcases hx₀_sc with hst | hcol
    · exact hno.1 hst
    · exact hno.2 hcol
  · exact hno.2 h2
  · exact hno.1 h2

private theorem r3c2_sub3_hnok_T_hits {mX mY q : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {delta dR dL : Int}
    (hbc : BlocksCross X Y c delta)
    (hdel_0 : 0 ≤ delta) (hdel_lt : delta < (mX : Int) - mY)
    (hfcR : FullMatchCross X Y dR) (hfcL : FullMatchCross X Y dL)
    (hs0 : 0 < (dR - delta).toNat) (ht0 : 0 < (delta - dL).toNat)
    (hs_lt_mY : (dR - delta).toNat < mY) (ht_lt_mY : (delta - dL).toNat < mY)
    (hgt_mY : mY < (dR - delta).toNat + (delta - dL).toNat -
      Nat.gcd (dR - delta).toNat (delta - dL).toNat)
    {q₀ : Nat} (hq₀_lt : q₀ < mY)
    (hq₀_sc : Y ⟨q₀, hq₀_lt⟩ = .star ∨ Y ⟨q₀, hq₀_lt⟩ = .col c)
    (hno_mid_gap : ∀ (i : Nat) (hi : i < mX), (mY : Int) + dL ≤ i → (i : Int) < dR →
      X ⟨i, hi⟩ ≠ .star ∧ X ⟨i, hi⟩ ≠ .col c) :
    False := by
  let s : Nat := (dR - delta).toNat
  let t : Nat := (delta - dL).toNat
  have hs_eq : (s : Int) = dR - delta := by dsimp [s]; omega
  have ht_eq : (t : Int) = delta - dL := by dsimp [t]; omega
  have hdel_eq : (delta.toNat : Int) = delta := by omega
  have hdR_eq : (dR.toNat : Int) = dR := by omega
  let g₁ : Nat := Nat.gcd s t
  have hg1_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left t hs0
  have hg1_dvd_s : g₁ ∣ s := Nat.gcd_dvd_left s t
  have hg1_dvd_t : g₁ ∣ t := Nat.gcd_dvd_right s t
  have hRs : ∀ (j : Nat) (hj : j + s < mY), R3c2SymEq c (Y ⟨j, by omega⟩) (Y ⟨j + s, hj⟩) := by
    intro j hj
    have hR := hfcR.2 (j + dR.toNat) (by omega) j (by omega) (by omega)
    have hdel := hbc.1 (j + dR.toNat) (by omega) (j + s) hj (by omega)
    rw [← hR]
    exact r3c2SymEq_of_blockPair hdel
  have hRt : ∀ (j : Nat) (hj : j + t < mY), R3c2SymEq c (Y ⟨j, by omega⟩) (Y ⟨j + t, hj⟩) := by
    intro j hj
    have hdel := hbc.1 (j + delta.toNat) (by omega) j (by omega) (by omega)
    have hL := hfcL.2 (j + delta.toNat) (by omega) (j + t) hj (by omega)
    have hR := r3c2SymEq_of_blockPair hdel
    rw [hL] at hR
    exact r3c2SymEq_symm hR
  let T : Nat → Nat := fun u => if u < mY - t then u + t else if s ≤ u then u - s else u
  let orbit : Nat → Nat := fun k => Nat.rec q₀ (fun _ u => T u) k
  have h_inv : ∀ k : Nat, (∀ j : Nat, j < k → ¬ (mY - t ≤ orbit j ∧ orbit j < s)) →
      orbit k < mY ∧ orbit k % g₁ = q₀ % g₁ ∧
      (∀ (hk : orbit k < mY), R3c2SymEq c (Y ⟨q₀, hq₀_lt⟩) (Y ⟨orbit k, hk⟩)) ∧
      ∃ ck : Nat, orbit k + ck * (s + t) = q₀ + k * t := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : orbit 0 = q₀ := rfl
      rw [h0]
      exact ⟨hq₀_lt, rfl, fun _ => r3c2SymEq_refl c _, ⟨0, by simp⟩⟩
    | succ k ih =>
      intro hno
      have ihk := ih (fun j hj => hno j (by omega))
      obtain ⟨hok_lt, hok_mod, hok_rel, ck, hck⟩ := ihk
      have hnot_in : ¬ (mY - t ≤ orbit k ∧ orbit k < s) := hno k (Nat.lt_succ_self k)
      have horb_succ : orbit (k + 1) = T (orbit k) := rfl
      rw [horb_succ]
      rcases Nat.lt_or_ge (orbit k) (mY - t) with hlt | hge
      · have hT : T (orbit k) = orbit k + t := by
          dsimp [T]
          split
          · rfl
          · omega
        rw [hT]
        refine ⟨by omega, ?_, fun hk' => ?_, ⟨ck, ?_⟩⟩
        · have hdvd_mod : t % g₁ = 0 := Nat.mod_eq_zero_of_dvd hg1_dvd_t
          rw [Nat.add_mod, hok_mod, hdvd_mod, Nat.add_zero, Nat.mod_mod]
        · exact r3c2SymEq_trans (hok_rel hok_lt) (hRt (orbit k) hk')
        · rw [Nat.succ_mul]; omega
      · have hs_le : s ≤ orbit k :=
          Classical.byContradiction fun hns => hnot_in ⟨hge, by omega⟩
        have hT : T (orbit k) = orbit k - s := by
          dsimp [T]
          split
          · omega
          · rfl
        rw [hT]
        refine ⟨by omega, ?_, fun hk' => ?_, ⟨ck + 1, ?_⟩⟩
        · obtain ⟨ks, hks⟩ := hg1_dvd_s
          have hsub : orbit k = (orbit k - s) + ks * g₁ := by
            have hks' : g₁ * ks = s := hks.symm
            have hmul' : ks * g₁ = s := by rw [Nat.mul_comm]; exact hks'
            omega
          have h1 : (orbit k) % g₁ = (orbit k - s) % g₁ := by
            have hmod := Nat.add_mul_mod_self_right (orbit k - s) ks g₁
            rw [← hsub] at hmod
            exact hmod
          rw [← h1, hok_mod]
        · have hstep := r3c2SymEq_symm (hRs (orbit k - s) (by omega))
          have hidx : (⟨orbit k - s + s, by omega⟩ : Fin mY) = ⟨orbit k, hok_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hstep
          exact r3c2SymEq_trans (hok_rel hok_lt) hstep
        · have hm1 : (ck + 1) * (s + t) = ck * (s + t) + s + t := by
            rw [Nat.succ_mul]; omega
          have hm2 : (k + 1) * t = k * t + t := Nat.succ_mul k t
          rw [hm1, hm2]
          omega
  let r₀ : Nat := q₀ % g₁
  let M : Nat := (mY - 1 - r₀) / g₁ + 1
  have hM_bound : M < (s + t) / g₁ := by
    have hgt_mY' : mY < s + t - g₁ := hgt_mY
    have hg1_le_st : g₁ ≤ s + t := Nat.le_of_dvd (by omega) (Nat.dvd_add hg1_dvd_s hg1_dvd_t)
    have hmul_st : (s + t) / g₁ * g₁ = s + t :=
      Nat.div_mul_cancel (Nat.dvd_add hg1_dvd_s hg1_dvd_t)
    have hmY_lt : mY - 1 - r₀ < ((s + t) / g₁ - 1) * g₁ := by
      rw [Nat.sub_mul, Nat.one_mul, hmul_st]
      omega
    have hdiv_lt : (mY - 1 - r₀) / g₁ < (s + t) / g₁ - 1 :=
      (Nat.div_lt_iff_lt_mul hg1_pos).mpr hmY_lt
    have hst_div_pos : 1 ≤ (s + t) / g₁ := Nat.div_pos hg1_le_st hg1_pos
    dsimp [M]
    omega
  rcases Classical.em (∃ k : Nat, k < M ∧ (mY - t ≤ orbit k ∧ orbit k < s)) with hhit | hhit
  · obtain ⟨k, _, hk_lo, hk_hi⟩ := hhit
    have hmin := r3c2_exists_min_nat (fun n => mY - t ≤ orbit n ∧ orbit n < s)
      k ⟨k, Nat.le_refl k, hk_lo, hk_hi⟩
    obtain ⟨k₀, _, ⟨hk₀_lo, hk₀_hi⟩, hk₀_min⟩ := hmin
    obtain ⟨hk₀_lt, _, hk₀_rel, _⟩ := h_inv k₀ hk₀_min
    let i : Nat := orbit k₀ + delta.toNat
    have hi_lo : (mY : Int) + dL ≤ i := by dsimp [i]; omega
    have hi_hi : (i : Int) < dR := by dsimp [i]; omega
    have hno := hno_mid_gap i (by omega) hi_lo hi_hi
    have hdel_k₀ := hbc.1 i (by omega) (orbit k₀) hk₀_lt (by dsimp [i]; omega)
    have hY_nq_q₀ : Y ⟨q₀, hq₀_lt⟩ ≠ .qmark :=
      (hbc.1 (q₀ + delta.toNat) (by omega) q₀ hq₀_lt (by omega)).2.1
    have hbp := r3c2SymEq_to_blockPair hY_nq_q₀ hdel_k₀.1
      (r3c2SymEq_trans (hk₀_rel hk₀_lt)
        (r3c2SymEq_symm (r3c2SymEq_of_blockPair hdel_k₀)))
    rcases hbp.2.2 with heq | ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [heq] at hq₀_sc
      rcases hq₀_sc with hst | hcol
      · exact hno.1 hst
      · exact hno.2 hcol
    · exact hno.2 h2
    · exact hno.1 h2
  · have hno_all : ∀ k : Nat, k ≤ M → (∀ j : Nat, j < k → ¬ (mY - t ≤ orbit j ∧ orbit j < s)) :=
      fun k hk j hj hbad => hhit ⟨j, by omega, hbad⟩
    let f : Nat → Nat := fun k => (orbit k - r₀) / g₁
    have hf : ∀ k : Nat, k ≤ M → f k < M := by
      intro k hk
      obtain ⟨hok_lt, hok_mod, _, _⟩ := h_inv k (hno_all k hk)
      have hr₀_le : r₀ ≤ orbit k := by
        have : r₀ = orbit k % g₁ := hok_mod.symm
        rw [this]
        exact Nat.mod_le (orbit k) g₁
      have hsub_le : orbit k - r₀ ≤ mY - 1 - r₀ := by omega
      have hdiv_le : (orbit k - r₀) / g₁ ≤ (mY - 1 - r₀) / g₁ :=
        Nat.div_le_div_right hsub_le
      dsimp [f, M] at *
      omega
    obtain ⟨a, b, hab, hbn, hfab⟩ := r3c2_pigeonhole_lt M f hf
    obtain ⟨_, ha_mod, _, ca, hca⟩ := h_inv a (hno_all a (by omega))
    obtain ⟨_, hb_mod, _, cb, hcb⟩ := h_inv b (hno_all b hbn)
    have hfa_eq : f a = orbit a / g₁ := by
      dsimp [f, r₀]
      have hdiv_a : g₁ * (orbit a / g₁) + orbit a % g₁ = orbit a := Nat.div_add_mod (orbit a) g₁
      have hsub_a : orbit a - q₀ % g₁ = (orbit a / g₁) * g₁ := by
        rw [← ha_mod, Nat.mul_comm (orbit a / g₁) g₁]
        omega
      rw [hsub_a]
      exact Nat.mul_div_cancel _ hg1_pos
    have hfb_eq : f b = orbit b / g₁ := by
      dsimp [f, r₀]
      have hdiv_b : g₁ * (orbit b / g₁) + orbit b % g₁ = orbit b := Nat.div_add_mod (orbit b) g₁
      have hsub_b : orbit b - q₀ % g₁ = (orbit b / g₁) * g₁ := by
        rw [← hb_mod, Nat.mul_comm (orbit b / g₁) g₁]
        omega
      rw [hsub_b]
      exact Nat.mul_div_cancel _ hg1_pos
    have hdiv_ab : orbit a / g₁ = orbit b / g₁ := hfa_eq.symm.trans (hfab.trans hfb_eq)
    have horb_eq : orbit a = orbit b := by
      calc orbit a = g₁ * (orbit a / g₁) + orbit a % g₁ := (Nat.div_add_mod (orbit a) g₁).symm
        _ = g₁ * (orbit b / g₁) + orbit b % g₁ := by rw [hdiv_ab, ha_mod, hb_mod]
        _ = orbit b := Nat.div_add_mod (orbit b) g₁
    have hca_lt_cb : ca < cb := by
      refine Classical.byContradiction fun hle => ?_
      have hcb_le_ca : cb ≤ ca := by omega
      have hm1 : cb * (s + t) ≤ ca * (s + t) := Nat.mul_le_mul_right (s + t) hcb_le_ca
      have hm2 : a * t < b * t := Nat.mul_lt_mul_of_pos_right hab ht0
      omega
    have hmul_eq : (cb - ca) * (s + t) = (b - a) * t := by
      rw [Nat.sub_mul, Nat.sub_mul]
      omega
    have hdvd := r3c2_coprime_dvd_of_mul_dvd hs0 ht0 hmul_eq
    have hle : (s + t) / g₁ ≤ b - a := Nat.le_of_dvd (by omega) hdvd
    omega

private theorem r3c2_gap_sc_exists_cross {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {g : Nat} (hg_lo : mY - pY ≤ g) (hg_hi : g < pY)
    (hg_mY : g < mY) (hg_sc : Y ⟨g, hg_mY⟩ = .star ∨ Y ⟨g, hg_mY⟩ = .col c) :
    ∃ d : Int, StarCrossShift X Y d ∧ HitsGap mY mX pY (-d) ∧
      0 ≤ (g : Int) + d ∧ (g : Int) + d < mX := by
  rcases hg_sc with hst | hcol
  · exact r3c2_gap_star_exists_cross hmYX hinv hSY hpY_min hno_mid hg_lo hg_hi hg_mY hst
  · exact r3c2_gap_reach_exists_cross hmYX hinv hSY hpY_min hno_mid hg_lo hg_hi hg_mY
      (r3c2_reach_of_col hinv hc (.inr ⟨g, hg_mY⟩) hcol)

private theorem r3c2_blocksCross_sub3 {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {delta dR : Int}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hbc : BlocksCross X Y c delta)
    (hdel_0 : 0 ≤ delta) (hdR_gt : (mX : Int) - mY < dR) (hdel_lt : delta < dR)
    (hfcR : FullMatchCross X Y dR)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hw : (X ⟨x₀, hx₀⟩ = .star ∧ Y ⟨y₀, hy₀⟩ = .col c) ∨
          (X ⟨x₀, hx₀⟩ = .col c ∧ Y ⟨y₀, hy₀⟩ = .star))
    (hy₀_lo : mY - pY ≤ y₀) (hyd_hi : (y₀ : Int) + dR < mX)
    (hdR_min : ∀ d : Int, (mX : Int) - mY < d → d < dR → StarCrossShift X Y d →
      (mX : Int) ≤ (y₀ : Int) + d)
    (hmin_y : ∀ (y : Nat) (_ : y < y₀) (_ : 0 ≤ (y : Int) + delta) (_ : (y : Int) + delta < mX),
      X ⟨((y : Int) + delta).toNat, by omega⟩ = Y ⟨y, by omega⟩) :
    Blocks2 X (r4Y' pY Y) c := by
  by_cases hk_ex : ∃ k : Nat, 1 ≤ k ∧ k * (dR - delta).toNat ≤ y₀ ∧
      y₀ - k * (dR - delta).toNat < mY - pY
  · exact r3c2_blocksCross_sub3_pair_chain hmYX hpY_le hbc hdel_0 hdR_gt hdel_lt hfcR
      hx₀ hy₀ hrel hw hy₀_lo hyd_hi hmin_y hk_ex
  · by_cases hdel0 : delta = 0
    · subst hdel0
      exact Or.inl ⟨dR.toNat, r3c2_sub3_hnok_delta_zero hmYX hbc hdR_gt hfcR
        hx₀ hy₀ hrel hw hyd_hi⟩
    · have hdel_pos : 0 < delta := by omega
      have hqxd := r3c2_sub3_hnok_q_x_dL hmYX hinv hc hSY hpY_min hno_mid hpX_bnd huniq
        hdel_0 hdR_gt hdel_lt hfcR hx₀ hy₀ hrel hdR_min hw hy₀_lo hyd_hi hmin_y hk_ex
      dsimp only at hqxd
      obtain ⟨hq₀_lo, hq₀_lt_s, hrs, hqx_lt, hX_eq, dL, hdL_lt, hsc_L, hhg_L, hpY_le_qd, hqd_lt⟩ := hqxd
      let s : Nat := (dR - delta).toNat
      let q₀ : Nat := y₀ % s
      let q_x : Nat := (q₀ + delta).toNat
      have hq₀_le_y₀ : q₀ ≤ y₀ := Nat.mod_le y₀ s
      have hq₀_lt_mY : q₀ < mY := by omega
      have hqx_eq : ((q₀ : Int) + delta).toNat = q_x := rfl
      have hdel_eq : (delta.toNat : Int) = delta := by omega
      by_cases hdel_ge : (mX : Int) - mY ≤ delta
      · exact Or.inl ⟨(delta - dL).toNat,
          r3c2_sub3_hnok_delta_ge_diff hmYX hpY_le hpX_bnd hbc hdL_lt hsc_L.1 hdel_ge
            hqx_lt hpY_le_qd hqd_lt (by dsimp [q_x]; omega)⟩
      · have hdel_lt_diff : delta < (mX : Int) - mY := by omega
        by_cases hs_eq_t : dR - delta = delta - dL
        · have hqx_val : (q_x : Int) = q₀ + delta := by dsimp [q_x]; omega
          have hq_same : q₀ = y₀ % (dR - delta).toNat := rfl
          have hqd_lt' : (q₀ : Int) + delta - dL < mY := by rw [← hqx_val]; exact hqd_lt
          have hpY_qd' : (pY : Int) ≤ (q₀ : Int) + delta - dL := by rw [← hqx_val]; exact hpY_le_qd
          exact Or.inl ⟨s, r3c2_sub3_hnok_s_eq_t hmYX hbc hdel_0 hdR_gt hdL_lt hfcR hsc_L.1
            hs_eq_t hx₀ hy₀ hrel hw hyd_hi ⟨q₀, by omega, by omega⟩⟩
        · have hs0 : 0 < s := by dsimp [s]; omega
          let t : Nat := (delta - dL).toNat
          have ht0 : 0 < t := by dsimp [t]; omega
          have ht_lt_pY : t < pY := by dsimp [t, q_x] at hqd_lt; omega
          have ht_lt_mY : t < mY := by omega
          have hno_mid_gap : ∀ (i : Nat) (hi : i < mX), (mY : Int) + dL ≤ i → (i : Int) < dR →
              X ⟨i, hi⟩ ≠ .star ∧ X ⟨i, hi⟩ ≠ .col c := fun i _ hi_lo hi_hi =>
            r3c2_sub3_hnok_no_mid_gap hmYX hinv hc hSY hno_mid hpX_bnd huniq
              hdR_gt hdL_lt hhg_L hsc_L hy₀_lo hyd_hi hdR_min hi_lo hi_hi
          by_cases hmY_le_s : mY ≤ s
          · have hqx_sc : X ⟨((q₀ : Int) + delta).toNat, by omega⟩ = .star ∨
                X ⟨((q₀ : Int) + delta).toNat, by omega⟩ = .col c := by
              have hidx : (⟨((q₀ : Int) + delta).toNat, by omega⟩ : Fin mX) = ⟨q_x, hqx_lt⟩ := rfl
              rw [hidx, hX_eq]
              rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl h1
              · exact Or.inr h1
            exact False.elim (r3c2_sub3_hnok_s_ge_mY hbc hdel_0 hdel_lt_diff hsc_L.1
              hmY_le_s ht0 ht_lt_mY q₀ hq₀_lt_mY hqx_sc hno_mid_gap)
          · have hs_lt_mY : s < mY := by omega
            by_cases hfw : s + t - Nat.gcd s t ≤ mY
            · exact Or.inl ⟨Nat.gcd s t,
                r3c2_sub3_hnok_fw_Y hmYX hpY_le hpX_bnd hbc hdel_0 (by omega)
                  hdR_gt hdL_lt hfcR hsc_L.1 hs_lt_mY ht_lt_pY hfw⟩
            · have hq₀_sc : Y ⟨q₀, hq₀_lt_mY⟩ = .star ∨ Y ⟨q₀, hq₀_lt_mY⟩ = .col c := by
                have hbp := (hbc.1 q_x hqx_lt q₀ hq₀_lt_mY (by dsimp [q_x]; omega)).2.2
                rw [hX_eq] at hbp
                rcases hw with ⟨hx_st, _⟩ | ⟨hx_col, _⟩
                · rw [hx_st] at hbp
                  rcases hbp with heq | ⟨_, h2⟩ | ⟨hbad, _⟩
                  · exact Or.inl heq.symm
                  · exact Or.inr h2
                  · cases hbad
                · rw [hx_col] at hbp
                  rcases hbp with heq | ⟨hbad, _⟩ | ⟨_, h2⟩
                  · exact Or.inr heq.symm
                  · cases hbad
                  · exact Or.inl h2
              have hgt_mY' : mY < (dR - delta).toNat + (delta - dL).toNat -
                  Nat.gcd (dR - delta).toNat (delta - dL).toNat := by
                change mY < s + t - Nat.gcd s t
                omega
              exact False.elim (r3c2_sub3_hnok_T_hits hbc hdel_0 hdel_lt_diff hfcR hsc_L.1
                hs0 ht0 hs_lt_mY ht_lt_mY hgt_mY' hq₀_lt_mY hq₀_sc hno_mid_gap)

/-! ### Part 4: `r3c2_blocksCross_reduce` -/

private theorem r3c2_blocksCross_nonneg_le {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hbc : BlocksCross X Y c delta)
    (hdel_0 : 0 ≤ delta) (hdel_le : delta ≤ (mX : Int) - mY)
    (honly : ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY), (x : Int) - delta = y →
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) → mY - pY ≤ y ∧ y < pY) :
    Blocks2 X (r4Y' pY Y) c := by
  have hpY_fm : FullMatch1 Y pY := hSY.2.2.1
  let P_y : Nat → Prop := fun y =>
    ∃ (hy : y < mY) (x : Nat) (hx : x < mX), (x : Int) - delta = y ∧
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
  have hex_y : ∃ y : Nat, y ≤ pY - 1 ∧ P_y y := by
    rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
    have hgap := honly x hx y hy hrel hw
    exact ⟨y, by omega, hy, x, hx, hrel, hw⟩
  obtain ⟨y₀, _, ⟨hy₀, x₀, hx₀, hrel₀, hw₀⟩, hmin₀⟩ := r3c2_exists_min_nat P_y (pY - 1) hex_y
  have hy₀_gap := honly x₀ hx₀ y₀ hy₀ hrel₀ hw₀
  have hmin_y : ∀ (y : Nat) (_ : y < y₀) (_ : 0 ≤ (y : Int) + delta) (_ : (y : Int) + delta < mX),
      X ⟨((y : Int) + delta).toNat, by omega⟩ = Y ⟨y, by omega⟩ := by
    intro y hy_lt hy_lo hy_hi
    have h1 := (hbc.1 ((y : Int) + delta).toNat (by omega) y (by omega) (by omega)).2.2
    rcases h1 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
    · exact heq
    · exfalso
      have hbad : P_y y := ⟨by omega, ((y : Int) + delta).toNat, by omega, by omega, Or.inl ⟨hst, hcol⟩⟩
      exact hmin₀ y hy_lt hbad
    · exfalso
      have hbad : P_y y := ⟨by omega, ((y : Int) + delta).toNat, by omega, by omega, Or.inr ⟨hcol, hst⟩⟩
      exact hmin₀ y hy_lt hbad
  by_cases hex_R : ∃ d : Int, (mX : Int) - mY < d ∧ StarCrossShift X Y d ∧ (y₀ : Int) + d < mX
  · obtain ⟨d, hd_gt, hsc_d, hyd_lt⟩ := hex_R
    let P_d : Nat → Prop := fun k =>
      (mX : Int) - mY < (k : Int) ∧ StarCrossShift X Y k ∧ (y₀ : Int) + k < mX
    have hex_d : ∃ k : Nat, k ≤ mX ∧ P_d k := by
      refine ⟨d.toNat, by omega, ?_⟩
      have hd_eq : (d.toNat : Int) = d := by omega
      dsimp [P_d]
      rw [hd_eq]
      exact ⟨hd_gt, hsc_d, hyd_lt⟩
    obtain ⟨kR, _, ⟨hkR_gt, hsc_R, hykR_lt⟩, hkR_min⟩ := r3c2_exists_min_nat P_d mX hex_d
    have hdR_min : ∀ d' : Int, (mX : Int) - mY < d' → d' < kR → StarCrossShift X Y d' →
        (mX : Int) ≤ (y₀ : Int) + d' := by
      intro d' hd'_gt hd'_lt hsc'
      refine Classical.byContradiction fun hlt => ?_
      have hd'_eq : (d'.toNat : Int) = d' := by omega
      have hbad : P_d d'.toNat := by dsimp [P_d]; rw [hd'_eq]; exact ⟨hd'_gt, hsc', by omega⟩
      exact hkR_min d'.toNat (by omega) hbad
    exact r3c2_blocksCross_sub3 hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq
      hbc hdel_0 hkR_gt (by omega) hsc_R.1 hx₀ hy₀ hrel₀ hw₀ hy₀_gap.1 hykR_lt hdR_min hmin_y
  · obtain ⟨y_max, _, ⟨hy_max, x_max, hx_max, hrel_max, hw_max⟩, hmax_m⟩ :=
      r3c2_exists_max_nat_le P_y (pY - 1) hex_y
    have hy_max_gap := honly x_max hx_max y_max hy_max hrel_max hw_max
    have hy₀_le_ymax : y₀ ≤ y_max :=
      Classical.byContradiction fun hgt =>
        hmin₀ y_max (by omega) ⟨hy_max, x_max, hx_max, hrel_max, hw_max⟩
    have hy_max_sc : Y ⟨y_max, hy_max⟩ = .star ∨ Y ⟨y_max, hy_max⟩ = .col c := by
      rcases hw_max with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    obtain ⟨d₁, hsc_1, _, hd1_lo, hd1_hi⟩ := r3c2_gap_sc_exists_cross hmYX hinv hc hSY hpY_min hno_mid
      hy_max_gap.1 hy_max_gap.2 hy_max hy_max_sc
    have hd1_lt : d₁ < 0 := by
      by_cases h0 : 0 ≤ d₁
      · by_cases hle : d₁ ≤ (mX : Int) - mY
        · exact False.elim (hno_mid d₁ h0 hle hsc_1)
        · exact False.elim (hex_R ⟨d₁, by omega, hsc_1, by omega⟩)
      · omega
    have hinvR := rectTwoSidedInv_reverse hinv
    have hSYR := r3c2_starYYShift_reverse hSY
    have hpY_minR : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
      hpY_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
    have hno_midR := r3c2_hno_mid_reverse hno_mid
    have hpX_bndR := r3c2_hpX_bnd_reverse hpX_bnd
    have huniqR := r3c2_huniq_reverse huniq
    have hbcR := blocksCross_reverse hbc
    let delta_rev : Int := (mX : Int) - mY - delta
    let y₀_rev : Nat := mY - 1 - y_max
    let x₀_rev : Nat := mX - 1 - x_max
    have hy₀_rev_lt : y₀_rev < mY := by dsimp [y₀_rev]; omega
    have hx₀_rev_lt : x₀_rev < mX := by dsimp [x₀_rev]; omega
    have hrel_rev : (x₀_rev : Int) - delta_rev = y₀_rev := by dsimp [x₀_rev, y₀_rev, delta_rev]; omega
    have hw_rev : (X.reverse ⟨x₀_rev, hx₀_rev_lt⟩ = .star ∧ Y.reverse ⟨y₀_rev, hy₀_rev_lt⟩ = .col c) ∨
        (X.reverse ⟨x₀_rev, hx₀_rev_lt⟩ = .col c ∧ Y.reverse ⟨y₀_rev, hy₀_rev_lt⟩ = .star) := by
      dsimp [PWord.reverse, x₀_rev, y₀_rev]
      have hx_id : (⟨mX - 1 - (mX - 1 - x_max), by omega⟩ : Fin mX) = ⟨x_max, hx_max⟩ :=
        Fin.ext (by dsimp; omega)
      have hy_id : (⟨mY - 1 - (mY - 1 - y_max), by omega⟩ : Fin mY) = ⟨y_max, hy_max⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hx_id, hy_id]
      exact hw_max
    have hy₀_rev_gap : mY - pY ≤ y₀_rev ∧ y₀_rev < pY := by dsimp [y₀_rev]; omega
    have hmin_y_rev : ∀ (y : Nat) (_ : y < y₀_rev) (_ : 0 ≤ (y : Int) + delta_rev)
        (_ : (y : Int) + delta_rev < mX),
        X.reverse ⟨((y : Int) + delta_rev).toNat, by omega⟩ = Y.reverse ⟨y, by omega⟩ := by
      intro y hy_lt hy_lo hy_hi
      have h1 := (hbcR.1 ((y : Int) + delta_rev).toNat (by omega) y (by omega) (by omega)).2.2
      rcases h1 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · exact heq
      · exfalso
        dsimp [y₀_rev] at hy_lt
        dsimp [delta_rev] at hy_lo hy_hi
        let x' : Nat := mX - 1 - ((y : Int) + delta_rev).toNat
        have hx'_lt : x' < mX := by dsimp [x']; omega
        have hy'_lt : mY - 1 - y < mY := by omega
        have hrel' : (x' : Int) - delta = (mY - 1 - y : Nat) := by
          dsimp [x', delta_rev]; omega
        have hw' : (X ⟨x', hx'_lt⟩ = .star ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .col c) ∨
            (X ⟨x', hx'_lt⟩ = .col c ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .star) := by
          dsimp [PWord.reverse, x'] at hst hcol ⊢
          exact Or.inl ⟨hst, hcol⟩
        have hgap' := honly x' hx'_lt (mY - 1 - y) hy'_lt hrel' hw'
        exact hmax_m (mY - 1 - y) (by omega) (by omega) ⟨hy'_lt, x', hx'_lt, hrel', hw'⟩
      · exfalso
        dsimp [y₀_rev] at hy_lt
        dsimp [delta_rev] at hy_lo hy_hi
        let x' : Nat := mX - 1 - ((y : Int) + delta_rev).toNat
        have hx'_lt : x' < mX := by dsimp [x']; omega
        have hy'_lt : mY - 1 - y < mY := by omega
        have hrel' : (x' : Int) - delta = (mY - 1 - y : Nat) := by
          dsimp [x', delta_rev]; omega
        have hw' : (X ⟨x', hx'_lt⟩ = .star ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .col c) ∨
            (X ⟨x', hx'_lt⟩ = .col c ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .star) := by
          dsimp [PWord.reverse, x'] at hst hcol ⊢
          exact Or.inr ⟨hcol, hst⟩
        have hgap' := honly x' hx'_lt (mY - 1 - y) hy'_lt hrel' hw'
        exact hmax_m (mY - 1 - y) (by omega) (by omega) ⟨hy'_lt, x', hx'_lt, hrel', hw'⟩
    let dR_rev0 : Int := (mX : Int) - mY - d₁
    have hdR_rev0_gt : (mX : Int) - mY < dR_rev0 := by dsimp [dR_rev0]; omega
    have hsc_rev0 : StarCrossShift X.reverse Y.reverse dR_rev0 :=
      (starCrossShift_reverse_iff X Y d₁).mpr hsc_1
    have hy₀_rev_d0 : (y₀_rev : Int) + dR_rev0 < mX := by dsimp [y₀_rev, dR_rev0]; omega
    let P_dR : Nat → Prop := fun k =>
      (mX : Int) - mY < (k : Int) ∧ StarCrossShift X.reverse Y.reverse k ∧ (y₀_rev : Int) + k < mX
    have hex_dR : ∃ k : Nat, k ≤ mX ∧ P_dR k := by
      refine ⟨dR_rev0.toNat, by omega, ?_⟩
      have hd_eq : (dR_rev0.toNat : Int) = dR_rev0 := by omega
      dsimp [P_dR]
      rw [hd_eq]
      exact ⟨hdR_rev0_gt, hsc_rev0, hy₀_rev_d0⟩
    obtain ⟨kR, _, ⟨hkR_gt, hsc_R, hykR_lt⟩, hkR_min⟩ := r3c2_exists_min_nat P_dR mX hex_dR
    have hdR_min : ∀ d' : Int, (mX : Int) - mY < d' → d' < kR → StarCrossShift X.reverse Y.reverse d' →
        (mX : Int) ≤ (y₀_rev : Int) + d' := by
      intro d' hd'_gt hd'_lt hsc'
      refine Classical.byContradiction fun hlt => ?_
      have hd'_eq : (d'.toNat : Int) = d' := by omega
      have hbad : P_dR d'.toNat := by dsimp [P_dR]; rw [hd'_eq]; exact ⟨hd'_gt, hsc', by omega⟩
      exact hkR_min d'.toNat (by omega) hbad
    have hb2R := r3c2_blocksCross_sub3 hmYX hpY_le hinvR hc hSYR hpY_minR hno_midR hpX_bndR huniqR
      hbcR (by omega) hkR_gt (by omega) hsc_R.1
      hx₀_rev_lt hy₀_rev_lt hrel_rev hw_rev hy₀_rev_gap.1 hykR_lt hdR_min hmin_y_rev
    have hb2 := blocks2_reverse hb2R
    rw [PWord.reverse_reverse, ← r4Y'_reverse hpY_le hpY_fm, PWord.reverse_reverse] at hb2
    exact hb2

private theorem r3c2_blocksCross_neg {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hbc : BlocksCross X Y c delta)
    (hdel_neg : delta < 0)
    (honly : ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY), (x : Int) - delta = y →
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) → mY - pY ≤ y ∧ y < pY) :
    Blocks2 X (r4Y' pY Y) c := by
  have hpY_fm : FullMatch1 Y pY := hSY.2.2.1
  let P_y : Nat → Prop := fun y =>
    ∃ (hy : y < mY) (x : Nat) (hx : x < mX), (x : Int) - delta = y ∧
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
  have hex_y : ∃ y : Nat, y ≤ pY - 1 ∧ P_y y := by
    rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
    have hgap := honly x hx y hy hrel hw
    exact ⟨y, by omega, hy, x, hx, hrel, hw⟩
  obtain ⟨y_max, _, ⟨hy_max, x_max, hx_max, hrel_max, hw_max⟩, hmax_m⟩ :=
    r3c2_exists_max_nat_le P_y (pY - 1) hex_y
  have hy_max_gap := honly x_max hx_max y_max hy_max hrel_max hw_max
  by_cases hex_R : ∃ d : Int, (mX : Int) - mY < d ∧ StarCrossShift X Y d ∧ (y_max : Int) + d < mX
  · obtain ⟨d, hd_gt, hsc_d, hyd_lt⟩ := hex_R
    exact r3c2_blocksCross_diff_sign hmYX hbc hsc_d.1 hx_max hy_max hrel_max hw_max hdel_neg hd_gt hyd_lt
  · have hy_max_sc : Y ⟨y_max, hy_max⟩ = .star ∨ Y ⟨y_max, hy_max⟩ = .col c := by
      rcases hw_max with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    obtain ⟨dL, hsc_L, _, hdL_lo, hdL_hi⟩ := r3c2_gap_sc_exists_cross hmYX hinv hc hSY hpY_min hno_mid
      hy_max_gap.1 hy_max_gap.2 hy_max hy_max_sc
    have hdL_neg : dL < 0 := by
      by_cases h0 : 0 ≤ dL
      · by_cases hle : dL ≤ (mX : Int) - mY
        · exact False.elim (hno_mid dL h0 hle hsc_L)
        · exact False.elim (hex_R ⟨dL, by omega, hsc_L, by omega⟩)
      · omega
    have hinvR := rectTwoSidedInv_reverse hinv
    have hSYR := r3c2_starYYShift_reverse hSY
    have hpY_minR : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
      hpY_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
    have hno_midR := r3c2_hno_mid_reverse hno_mid
    have hpX_bndR := r3c2_hpX_bnd_reverse hpX_bnd
    have huniqR := r3c2_huniq_reverse huniq
    have hbcR := blocksCross_reverse hbc
    let delta_rev : Int := (mX : Int) - mY - delta
    let y₀_rev : Nat := mY - 1 - y_max
    let x₀_rev : Nat := mX - 1 - x_max
    have hy₀_rev_lt : y₀_rev < mY := by dsimp [y₀_rev]; omega
    have hx₀_rev_lt : x₀_rev < mX := by dsimp [x₀_rev]; omega
    have hrel_rev : (x₀_rev : Int) - delta_rev = y₀_rev := by dsimp [x₀_rev, y₀_rev, delta_rev]; omega
    have hw_rev : (X.reverse ⟨x₀_rev, hx₀_rev_lt⟩ = .star ∧ Y.reverse ⟨y₀_rev, hy₀_rev_lt⟩ = .col c) ∨
        (X.reverse ⟨x₀_rev, hx₀_rev_lt⟩ = .col c ∧ Y.reverse ⟨y₀_rev, hy₀_rev_lt⟩ = .star) := by
      dsimp [PWord.reverse, x₀_rev, y₀_rev]
      have hx_id : (⟨mX - 1 - (mX - 1 - x_max), by omega⟩ : Fin mX) = ⟨x_max, hx_max⟩ :=
        Fin.ext (by dsimp; omega)
      have hy_id : (⟨mY - 1 - (mY - 1 - y_max), by omega⟩ : Fin mY) = ⟨y_max, hy_max⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hx_id, hy_id]
      exact hw_max
    have hy₀_rev_gap : mY - pY ≤ y₀_rev ∧ y₀_rev < pY := by dsimp [y₀_rev]; omega
    have hmin_y_rev : ∀ (y : Nat) (_ : y < y₀_rev) (_ : 0 ≤ (y : Int) + delta_rev)
        (_ : (y : Int) + delta_rev < mX),
        X.reverse ⟨((y : Int) + delta_rev).toNat, by omega⟩ = Y.reverse ⟨y, by omega⟩ := by
      intro y hy_lt hy_lo hy_hi
      have h1 := (hbcR.1 ((y : Int) + delta_rev).toNat (by omega) y (by omega) (by omega)).2.2
      rcases h1 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · exact heq
      · exfalso
        dsimp [y₀_rev] at hy_lt
        dsimp [delta_rev] at hy_lo hy_hi
        let x' : Nat := mX - 1 - ((y : Int) + delta_rev).toNat
        have hx'_lt : x' < mX := by dsimp [x']; omega
        have hy'_lt : mY - 1 - y < mY := by omega
        have hrel' : (x' : Int) - delta = (mY - 1 - y : Nat) := by
          dsimp [x', delta_rev]; omega
        have hw' : (X ⟨x', hx'_lt⟩ = .star ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .col c) ∨
            (X ⟨x', hx'_lt⟩ = .col c ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .star) := by
          dsimp [PWord.reverse, x'] at hst hcol ⊢
          exact Or.inl ⟨hst, hcol⟩
        have hgap' := honly x' hx'_lt (mY - 1 - y) hy'_lt hrel' hw'
        exact hmax_m (mY - 1 - y) (by omega) (by omega) ⟨hy'_lt, x', hx'_lt, hrel', hw'⟩
      · exfalso
        dsimp [y₀_rev] at hy_lt
        dsimp [delta_rev] at hy_lo hy_hi
        let x' : Nat := mX - 1 - ((y : Int) + delta_rev).toNat
        have hx'_lt : x' < mX := by dsimp [x']; omega
        have hy'_lt : mY - 1 - y < mY := by omega
        have hrel' : (x' : Int) - delta = (mY - 1 - y : Nat) := by
          dsimp [x', delta_rev]; omega
        have hw' : (X ⟨x', hx'_lt⟩ = .star ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .col c) ∨
            (X ⟨x', hx'_lt⟩ = .col c ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .star) := by
          dsimp [PWord.reverse, x'] at hst hcol ⊢
          exact Or.inr ⟨hcol, hst⟩
        have hgap' := honly x' hx'_lt (mY - 1 - y) hy'_lt hrel' hw'
        exact hmax_m (mY - 1 - y) (by omega) (by omega) ⟨hy'_lt, x', hx'_lt, hrel', hw'⟩
    have hclose_sub2 : ∀ d' : Int, delta < d' → d' < 0 → StarCrossShift X Y d' →
        0 ≤ (y_max : Int) + d' → (y_max : Int) + d' < mX → Blocks2 X (r4Y' pY Y) c := by
      intro d' hd'_gt hd'_neg hsc' hy_lo hy_hi
      by_cases hgap_d' : mY - pY ≤ (y_max : Int) + d'
      · exfalso
        refine r3c2_no_dL_dR_gap_deadend_sc hmYX hinv hc hSY hpY_min hno_mid hpX_bnd huniq
          hy_max_gap.1 hy_max_gap.2 hy_max hy_max_sc hd'_neg hsc'.1 hgap_d' hy_hi ?_
        intro d hd_gt hsc_d
        exact Classical.byContradiction fun hlt => hex_R ⟨d, hd_gt, hsc_d, by omega⟩
      · have hs_lt : (d' - delta).toNat < mY - pY := by omega
        let dR_rev : Int := (mX : Int) - mY - d'
        have hsc_rev : StarCrossShift X.reverse Y.reverse dR_rev :=
          (starCrossShift_reverse_iff X Y d').mpr hsc'
        let s : Nat := (delta_rev - dR_rev).toNat
        have hs0 : 0 < s := by dsimp [s, delta_rev, dR_rev]; omega
        have hs_lt' : s < mY - pY := by dsimp [s, delta_rev, dR_rev]; omega
        let k : Nat := y₀_rev / s
        have hdiv := Nat.div_add_mod y₀_rev s
        have hmod_lt : y₀_rev % s < s := Nat.mod_lt y₀_rev hs0
        have hk1 : 1 ≤ k := by
          by_cases hk0 : k = 0
          · have : y₀_rev = y₀_rev % s := by dsimp [k] at hk0; rw [hk0, Nat.mul_zero, Nat.zero_add] at hdiv; exact hdiv.symm
            omega
          · exact Nat.pos_of_ne_zero hk0
        have hk_le : k * s ≤ y₀_rev := by
          dsimp [k]; rw [Nat.mul_comm]; exact Nat.mul_div_le y₀_rev s
        have hk_sub : y₀_rev - k * s < mY - pY := by
          dsimp [k]; rw [Nat.mul_comm] at hdiv; omega
        have hb2R := r3c2_blocksCross_sub2_pair_chain hmYX hpY_le hbcR
          (by omega) (by dsimp [dR_rev]; omega) (by dsimp [dR_rev]; omega)
          hsc_rev.1 hx₀_rev_lt hy₀_rev_lt hrel_rev hw_rev hy₀_rev_gap.1 hmin_y_rev
          ⟨k, hk1, hk_le, hk_sub⟩
        have hb2 := blocks2_reverse hb2R
        rw [PWord.reverse_reverse, ← r4Y'_reverse hpY_le hpY_fm, PWord.reverse_reverse] at hb2
        exact hb2
    by_cases hdL_lt_del : dL < delta
    · by_cases hex_mid : ∃ d : Int, (mX : Int) - mY < d ∧ d < delta_rev ∧
          StarCrossShift X.reverse Y.reverse d ∧ (y₀_rev : Int) + d < mX
      · obtain ⟨d, hd_gt, hd_lt, hsc_d, hyd_lt⟩ := hex_mid
        let d' : Int := (mX : Int) - mY - d
        have hsc' : StarCrossShift X Y d' := by
          have hiff := starCrossShift_reverse_iff X Y d'
          have heq : (mX : Int) - mY - d' = d := by dsimp [d']; omega
          rw [heq] at hiff
          exact hiff.mp hsc_d
        exact hclose_sub2 d' (by dsimp [d', delta_rev] at hd_lt ⊢; omega)
          (by dsimp [d']; omega) hsc' (by dsimp [d', y₀_rev] at hyd_lt ⊢; omega) (by dsimp [d']; omega)
      · let dR_rev0 : Int := (mX : Int) - mY - dL
        have hdR_rev0_gt : delta_rev < dR_rev0 := by dsimp [delta_rev, dR_rev0]; omega
        have hsc_rev0 : StarCrossShift X.reverse Y.reverse dR_rev0 :=
          (starCrossShift_reverse_iff X Y dL).mpr hsc_L
        have hy₀_rev_d0 : (y₀_rev : Int) + dR_rev0 < mX := by dsimp [y₀_rev, dR_rev0]; omega
        let P_dR : Nat → Prop := fun k =>
          (mX : Int) - mY < (k : Int) ∧ StarCrossShift X.reverse Y.reverse k ∧ (y₀_rev : Int) + k < mX
        have hex_dR : ∃ k : Nat, k ≤ mX ∧ P_dR k := by
          refine ⟨dR_rev0.toNat, by omega, ?_⟩
          have hd_eq : (dR_rev0.toNat : Int) = dR_rev0 := by omega
          dsimp [P_dR]
          rw [hd_eq]
          exact ⟨by omega, hsc_rev0, hy₀_rev_d0⟩
        obtain ⟨kR, _, ⟨hkR_gt, hsc_R, hykR_lt⟩, hkR_min⟩ := r3c2_exists_min_nat P_dR mX hex_dR
        have hkR_ne_del : (kR : Int) ≠ delta_rev := by
          intro heq
          have he := hsc_R.1.2 x₀_rev hx₀_rev_lt y₀_rev hy₀_rev_lt (by omega)
          rcases hw_rev with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at he <;> cases he
        have hkR_gt_del : delta_rev < kR := by
          refine Classical.byContradiction fun hle => ?_
          exact hex_mid ⟨kR, hkR_gt, by omega, hsc_R, hykR_lt⟩
        have hdR_min : ∀ d' : Int, (mX : Int) - mY < d' → d' < kR →
            StarCrossShift X.reverse Y.reverse d' → (mX : Int) ≤ (y₀_rev : Int) + d' := by
          intro d' hd'_gt hd'_lt hsc'
          refine Classical.byContradiction fun hlt => ?_
          have hd'_eq : (d'.toNat : Int) = d' := by omega
          have hbad : P_dR d'.toNat := by dsimp [P_dR]; rw [hd'_eq]; exact ⟨hd'_gt, hsc', by omega⟩
          exact hkR_min d'.toNat (by omega) hbad
        have hb2R := r3c2_blocksCross_sub3 hmYX hpY_le hinvR hc hSYR hpY_minR hno_midR hpX_bndR huniqR
          hbcR (by omega) hkR_gt hkR_gt_del hsc_R.1
          hx₀_rev_lt hy₀_rev_lt hrel_rev hw_rev hy₀_rev_gap.1 hykR_lt hdR_min hmin_y_rev
        have hb2 := blocks2_reverse hb2R
        rw [PWord.reverse_reverse, ← r4Y'_reverse hpY_le hpY_fm, PWord.reverse_reverse] at hb2
        exact hb2
    · have hne : dL ≠ delta := by
        intro heq
        subst heq
        have he := hsc_L.1.2 x_max hx_max y_max hy_max hrel_max
        rcases hw_max with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at he <;> cases he
      exact hclose_sub2 dL (by omega) hdL_neg hsc_L hdL_lo hdL_hi

private theorem r3c2_blocksCross_reduce_le {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hbc : BlocksCross X Y c delta)
    (hdel_le : delta ≤ (mX : Int) - mY) :
    Blocks2 X (r4Y' pY Y) c := by
  have hpY_fm : FullMatch1 Y pY := hSY.2.2.1
  by_cases hex_lo : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY), (x : Int) - delta = y ∧
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ y < mY - pY
  · obtain ⟨x, hx, y, hy, hrel, hw, hy_lt⟩ := hex_lo
    refine Or.inr (Or.inr ⟨delta, ?_, x, hx, y, hy_lt, hrel, ?_⟩)
    · intro i hi j hj hrel'
      dsimp [r4Y']
      exact hbc.1 i hi j (by omega) hrel'
    · dsimp [r4Y']
      exact hw
  · by_cases hex_hi : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY), (x : Int) - delta = y ∧
        ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
         (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ pY ≤ y
    · obtain ⟨x, hx, y, hy, hrel, hw, hy_ge⟩ := hex_hi
      refine Or.inr (Or.inr ⟨delta + (pY : Int), ?_, x, hx, y - pY, by omega, by omega, ?_⟩)
      · intro i hi j hj hrel'
        dsimp [r4Y']
        have h1 := hpY_fm j (by omega)
        have hbc1 := hbc.1 i hi (j + pY) (by omega) (by omega)
        rw [h1]
        exact hbc1
      · dsimp [r4Y']
        have h1 := hpY_fm (y - pY) (by omega)
        have hidx : (⟨y - pY + pY, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        rw [h1]
        exact hw
    · have honly : ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY), (x : Int) - delta = y →
          ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
           (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) → mY - pY ≤ y ∧ y < pY := by
        intro x hx y hy hrel hw
        exact ⟨Classical.byContradiction fun hlt => hex_lo ⟨x, hx, y, hy, hrel, hw, by omega⟩,
          Classical.byContradiction fun hge => hex_hi ⟨x, hx, y, hy, hrel, hw, by omega⟩⟩
      by_cases hdel_0 : 0 ≤ delta
      · exact r3c2_blocksCross_nonneg_le hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq
          hbc hdel_0 hdel_le honly
      · exact r3c2_blocksCross_neg hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq
          hbc (by omega) honly

private theorem r3c2_blocksCross_reduce {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hbc : BlocksCross X Y c delta) :
    Blocks2 X (r4Y' pY Y) c := by
  by_cases hdel_le : delta ≤ (mX : Int) - mY
  · exact r3c2_blocksCross_reduce_le hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq hbc hdel_le
  · have hinvR := rectTwoSidedInv_reverse hinv
    have hSYR := r3c2_starYYShift_reverse hSY
    have hpY_minR : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
      hpY_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
    have hno_midR := r3c2_hno_mid_reverse hno_mid
    have hpX_bndR := r3c2_hpX_bnd_reverse hpX_bnd
    have huniqR := r3c2_huniq_reverse huniq
    have hbcR := blocksCross_reverse hbc
    have hb2R := r3c2_blocksCross_reduce_le hmYX hpY_le hinvR hc hSYR hpY_minR hno_midR hpX_bndR
      huniqR hbcR (by omega)
    have hb2 := blocks2_reverse hb2R
    rw [PWord.reverse_reverse, ← r4Y'_reverse hpY_le hSY.2.2.1, PWord.reverse_reverse] at hb2
    exact hb2

/-! ### Part 3: `r3c2_blocks1_Y_reduce` -/

private theorem r3c2_blocks1_Y_gap_u {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {s : Nat} (hs_lt : s < pY) (hby : Blocks1 Y c s)
    {u : Nat} (hu : u + s < mY) (hg1 : mY - pY ≤ u) (hg2 : u < pY) (hus_ge : pY ≤ u + s)
    (huw : (Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, hu⟩ = .col c) ∨
           (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, hu⟩ = .star)) :
    Blocks2 X (r4Y' pY Y) c := by
  have hpY_fm : FullMatch1 Y pY := hSY.2.2.1
  have hu_mY : u < mY := by omega
  have hu_sc : Y ⟨u, hu_mY⟩ = .star ∨ Y ⟨u, hu_mY⟩ = .col c := by
    rcases huw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨d_u, hsc_du, _, hdu_lo, hdu_hi⟩ :=
    r3c2_gap_sc_exists_cross hmYX hinv hc hSY hpY_min hno_mid hg1 hg2 hu_mY hu_sc
  have hfc_du : FullMatchCross X Y d_u := hsc_du.1
  let x_w : Nat := ((u : Int) + d_u).toNat
  have hx_w_lt : x_w < mX := by dsimp [x_w]; omega
  let delta' : Int := d_u + (pY : Int) - s
  refine Or.inr (Or.inr ⟨delta', ?_, x_w, hx_w_lt, u + s - pY, by omega,
    by dsimp [x_w, delta']; omega, ?_⟩)
  · intro i hi j hj hrel
    have hj'_lt : j + pY - s < mY := by omega
    have hrel' : (i : Int) - d_u = (j + pY - s : Nat) := by dsimp [delta'] at hrel; omega
    have h1 := hfc_du.2 i hi (j + pY - s) hj'_lt hrel'
    have h2 := hby.2.2.1 (j + pY - s) (by omega)
    have hidx : (⟨j + pY - s + s, by omega⟩ : Fin mY) = ⟨j + pY, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    have h3 := hpY_fm j (by omega)
    rw [← h1] at h2
    dsimp [r4Y']
    rw [h3]
    exact h2
  · have heqX : X ⟨x_w, hx_w_lt⟩ = Y ⟨u, hu_mY⟩ :=
      hfc_du.2 x_w hx_w_lt u hu_mY (by dsimp [x_w]; omega)
    have heqY : r4Y' pY Y ⟨u + s - pY, by omega⟩ = Y ⟨u + s, hu⟩ := by
      dsimp [r4Y']
      have h := hpY_fm (u + s - pY) (by omega)
      have hidx : (⟨u + s - pY + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h
    rw [heqX, heqY]
    exact huw

private theorem r3c2_gap_pair_isolated {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    {dL dR : Int} (hdL_neg : dL < 0) (hdR_gt : (mX : Int) - mY < dR)
    (hscL : StarCrossShift X Y dL) (hscR : StarCrossShift X Y dR)
    (hhgL : HitsGap mY mX pY (-dL)) (hhgR : HitsGap mY mX pY (-dR))
    {wY wX : Nat} (hwY_lt : wY < mY) (hwY_lo : mY - pY ≤ wY) (hwY_hi : wY < pY)
    (hwY_sc : Y ⟨wY, hwY_lt⟩ = .star ∨ Y ⟨wY, hwY_lt⟩ = .col c)
    (hwX_lt : wX < mX) (hwX_lo : mY - pY ≤ wX) (hwX_hi : wX ≤ mX - 1 - (mY - pY))
    (hmiss : ((wX : Int) = (wY : Int) + dL ∧ (mX : Int) ≤ (wY : Int) + dR ∧ (wX : Int) - dR < 0) ∨
             ((wX : Int) = (wY : Int) + dR ∧ (wY : Int) + dL < 0 ∧ (mY : Int) ≤ (wX : Int) - dL)) :
    False := by
  have hrem := (r3c2_rem_ge hinv.hmin hSY).1
  have hSY_copy := hSY
  rcases hSY_copy with ⟨_, _, hfmY, j_st, hj_st_bnd, hst_j⟩
  have hst2 : Y ⟨j_st + pY, hj_st_bnd⟩ = .star := by
    rw [← hfmY j_st hj_st_bnd]; exact hst_j
  have hjd1 : dstar ≤ j_st ∧ dstar ≤ mY - 1 - j_st := by
    have h1 := hinv.hmin.2 (.inr ⟨j_st, by omega⟩) hst_j
    dsimp [vslotDist2, slotDist] at h1
    omega
  have hjd2 : dstar ≤ j_st + pY ∧ dstar ≤ mY - 1 - (j_st + pY) := by
    have h2 := hinv.hmin.2 (.inr ⟨j_st + pY, hj_st_bnd⟩) hst2
    dsimp [vslotDist2, slotDist] at h2
    omega
  have hfmc_sc : ∀ d : Int, FullMatchCross X Y d →
      ((0 ≤ (wY : Int) + d ∧ (wY : Int) + d < mX) ∨
       (0 ≤ (wX : Int) - d ∧ (wX : Int) - d < mY)) →
      StarCrossShift X Y d := by
    intro d hfc _
    have hnot_mid : d < 0 ∨ (mX : Int) - mY < d := by
      by_cases h0 : 0 ≤ d
      · by_cases hle : d ≤ (mX : Int) - mY
        · exact False.elim (r3c2_no_m_fmc hmYX hSY hno_mid h0 hle hfc)
        · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    rcases hnot_mid with hd_lt | hd_gt
    · let x2 : Nat := ((j_st + pY : Nat) + d).toNat
      have hx2 : x2 < mX := by dsimp [x2]; omega
      have he := hfc.2 x2 hx2 (j_st + pY) hj_st_bnd (by dsimp [x2]; omega)
      exact ⟨hfc, ⟨x2, hx2⟩, ⟨j_st + pY, hj_st_bnd⟩, by dsimp [x2]; omega, he.trans hst2, hst2⟩
    · let x1 : Nat := (j_st + d).toNat
      have hx1 : x1 < mX := by dsimp [x1]; omega
      have he := hfc.2 x1 hx1 j_st (by omega) (by dsimp [x1]; omega)
      exact ⟨hfc, ⟨x1, hx1⟩, ⟨j_st, by omega⟩, by dsimp [x1]; omega, he.trans hst_j, hst_j⟩
  have hstep_closed : ∀ a b : VSlot mX mY,
      FullMatchEdge X Y a b →
      (a = .inr ⟨wY, hwY_lt⟩ ∨ a = .inl ⟨wX, hwX_lt⟩) →
      (b = .inr ⟨wY, hwY_lt⟩ ∨ b = .inl ⟨wX, hwX_lt⟩) := by
    intro a b hedge ha
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · have hp_gt := hpX_bnd p hp0 hfm
      rcases ha with h1 | h1
      · rcases hpair with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1] at h2 <;> cases h2
      · rcases hpair with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1] at h2 <;>
          (have hv := congrArg Fin.val (Sum.inl.inj h2); dsimp at hv; omega)
    · have hp_ge : pY ≤ p := Classical.byContradiction fun hlt => hpY_min p hp0 (by omega) hfm
      rcases ha with h1 | h1
      · rcases hpair with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1] at h2 <;>
          (have hv := congrArg Fin.val (Sum.inr.inj h2); dsimp at hv; omega)
      · rcases hpair with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1] at h2 <;> cases h2
    · rcases ha with h1 | h1
      · rcases hpair with ⟨h2, _⟩ | ⟨h2, rfl⟩
        · rw [h1] at h2; cases h2
        · rw [h1] at h2
          have hj_eq : j.val = wY := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hi_lt := i.isLt
          have hsc := hfmc_sc d hfc (Or.inl ⟨by omega, by omega⟩)
          by_cases h0 : 0 ≤ d
          · by_cases hle : d ≤ (mX : Int) - mY
            · exact False.elim (hno_mid d h0 hle hsc)
            · have hhg_d : HitsGap mY mX pY (-d) := ⟨by omega, by omega⟩
              have hd_eq : d = dR := by
                refine Classical.byContradiction fun hne => ?_
                rcases Int.lt_trichotomy d dR with hlt | heq | hgt
                · exact huniq (-dR) (-d) (by omega)
                    (r3c2_starCrossShift_swap hscR) (r3c2_starCrossShift_swap hsc)
                    hhgR hhg_d (Or.inl ⟨by omega, by omega⟩)
                · exact hne heq
                · exact huniq (-d) (-dR) (by omega)
                    (r3c2_starCrossShift_swap hsc) (r3c2_starCrossShift_swap hscR)
                    hhg_d hhgR (Or.inl ⟨by omega, by omega⟩)
              subst hd_eq
              rcases hmiss with ⟨hrelX, hnoR, _⟩ | ⟨hrelX, _, _⟩
              · omega
              · exact Or.inr (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
          · have hhg_d : HitsGap mY mX pY (-d) := ⟨by omega, by omega⟩
            have hd_eq : d = dL := by
              refine Classical.byContradiction fun hne => ?_
              rcases Int.lt_trichotomy d dL with hlt | heq | hgt
              · exact huniq (-dL) (-d) (by omega)
                  (r3c2_starCrossShift_swap hscL) (r3c2_starCrossShift_swap hsc)
                  hhgL hhg_d (Or.inr (Or.inr ⟨by omega, by omega⟩))
              · exact hne heq
              · exact huniq (-d) (-dL) (by omega)
                  (r3c2_starCrossShift_swap hsc) (r3c2_starCrossShift_swap hscL)
                  hhg_d hhgL (Or.inr (Or.inr ⟨by omega, by omega⟩))
            subst hd_eq
            rcases hmiss with ⟨hrelX, _, _⟩ | ⟨hrelX, hnoL, _⟩
            · exact Or.inr (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
            · omega
      · rcases hpair with ⟨h2, rfl⟩ | ⟨h2, _⟩
        · rw [h1] at h2
          have hi_eq : i.val = wX := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt
          have hsc := hfmc_sc d hfc (Or.inr ⟨by omega, by omega⟩)
          by_cases h0 : 0 ≤ d
          · by_cases hle : d ≤ (mX : Int) - mY
            · exact False.elim (hno_mid d h0 hle hsc)
            · have hhg_d : HitsGap mY mX pY (-d) := ⟨by omega, by omega⟩
              have hd_eq : d = dR := by
                refine Classical.byContradiction fun hne => ?_
                rcases Int.lt_trichotomy d dR with hlt | heq | hgt
                · exact huniq (-dR) (-d) (by omega)
                    (r3c2_starCrossShift_swap hscR) (r3c2_starCrossShift_swap hsc)
                    hhgR hhg_d (Or.inl ⟨by omega, by omega⟩)
                · exact hne heq
                · exact huniq (-d) (-dR) (by omega)
                    (r3c2_starCrossShift_swap hsc) (r3c2_starCrossShift_swap hscR)
                    hhg_d hhgR (Or.inl ⟨by omega, by omega⟩)
              subst hd_eq
              rcases hmiss with ⟨_, _, hnoR⟩ | ⟨hrelX, _, _⟩
              · omega
              · exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
          · have hhg_d : HitsGap mY mX pY (-d) := ⟨by omega, by omega⟩
            have hd_eq : d = dL := by
              refine Classical.byContradiction fun hne => ?_
              rcases Int.lt_trichotomy d dL with hlt | heq | hgt
              · exact huniq (-dL) (-d) (by omega)
                  (r3c2_starCrossShift_swap hscL) (r3c2_starCrossShift_swap hsc)
                  hhgL hhg_d (Or.inr (Or.inr ⟨by omega, by omega⟩))
              · exact hne heq
              · exact huniq (-d) (-dL) (by omega)
                  (r3c2_starCrossShift_swap hsc) (r3c2_starCrossShift_swap hscL)
                  hhg_d hhgL (Or.inr (Or.inr ⟨by omega, by omega⟩))
            subst hd_eq
            rcases hmiss with ⟨hrelX, _, _⟩ | ⟨_, _, hnoL⟩
            · exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
            · omega
        · rw [h1] at h2; cases h2
  have hstep_back : ∀ a b : VSlot mX mY,
      FullMatchEdge X Y a b →
      (b = .inr ⟨wY, hwY_lt⟩ ∨ b = .inl ⟨wX, hwX_lt⟩) →
      (a = .inr ⟨wY, hwY_lt⟩ ∨ a = .inl ⟨wX, hwX_lt⟩) := by
    intro a b hedge hb
    apply hstep_closed b a _ hb
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hip, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hip, Or.inl ⟨rfl, rfl⟩⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjp, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjp, Or.inl ⟨rfl, rfl⟩⟩)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨i, j, d, hfc, hrel, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨i, j, d, hfc, hrel, Or.inl ⟨rfl, rfl⟩⟩)
  rcases hwY_sc with hst | hcol
  · have hsc := hinv.hsconn (.inr ⟨j_st, by omega⟩) (.inr ⟨wY, hwY_lt⟩) hst_j hst
    have hnot : ∀ {a b : VSlot mX mY}, StarConn X Y a b →
        a = .inr ⟨j_st, by omega⟩ →
        b ≠ .inr ⟨wY, hwY_lt⟩ ∧ b ≠ .inl ⟨wX, hwX_lt⟩ := by
      intro a b hc_st
      induction hc_st with
      | refl _ =>
        intro ha
        rw [ha]
        constructor <;> intro heq
        · have hv := congrArg Fin.val (Sum.inr.inj heq); dsimp at hv; omega
        · cases heq
      | @step x y _ hedge _ ih =>
        intro ha
        have ih' := ih ha
        constructor <;> intro hy <;>
          rcases hstep_back x y hedge (by subst hy; first | exact Or.inl rfl | exact Or.inr rfl) with hx | hx
        · exact ih'.1 hx
        · exact ih'.2 hx
        · exact ih'.1 hx
        · exact ih'.2 hx
    exact (hnot hsc rfl).1 rfl
  · have hr := r3c2_reach_of_col hinv hc (.inr ⟨wY, hwY_lt⟩) hcol
    have hnot : ∀ {v : VSlot mX mY}, Reach2 X Y dstar v →
        v ≠ .inr ⟨wY, hwY_lt⟩ ∧ v ≠ .inl ⟨wX, hwX_lt⟩ := by
      intro v hrv
      induction hrv with
      | shell w _ hle =>
        dsimp [vslotDist2, slotDist] at hle
        constructor <;> intro heq <;> subst heq <;> dsimp [vslotDist2, slotDist] at hle <;> omega
      | @step a b _ hedge _ ih =>
        constructor <;> intro hb <;>
          rcases hstep_back a b hedge (by subst hb; first | exact Or.inl rfl | exact Or.inr rfl) with ha | ha
        · exact ih.1 ha
        · exact ih.2 ha
        · exact ih.1 ha
        · exact ih.2 ha
    exact (hnot hr).1 rfl

private theorem r3c2_blocks1_Y_gap_both {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    {s : Nat} (hby : Blocks1 Y c s)
    {u : Nat} (hu : u + s < mY) (hg1 : mY - pY ≤ u) (hus_lt : u + s < pY)
    (huw : (Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, hu⟩ = .col c) ∨
           (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, hu⟩ = .star)) :
    Blocks2 X (r4Y' pY Y) c := by
  have hs0 : 0 < s := hby.1
  have hu_mY : u < mY := by omega
  have hus_ge : mY - pY ≤ u + s := by omega
  have hu_lt : u < pY := by omega
  have hu_sc : Y ⟨u, hu_mY⟩ = .star ∨ Y ⟨u, hu_mY⟩ = .col c := by
    rcases huw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hus_sc : Y ⟨u + s, hu⟩ = .star ∨ Y ⟨u + s, hu⟩ = .col c := by
    rcases huw with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inr h2
    · exact Or.inl h2
  obtain ⟨d_u, hsc_u, hhg_u, hdu_lo, hdu_hi⟩ :=
    r3c2_gap_sc_exists_cross hmYX hinv hc hSY hpY_min hno_mid hg1 hu_lt hu_mY hu_sc
  obtain ⟨d_v, hsc_v, hhg_v, hdv_lo, hdv_hi⟩ :=
    r3c2_gap_sc_exists_cross hmYX hinv hc hSY hpY_min hno_mid hus_ge hus_lt hu hus_sc
  have hnot_mid_u : d_u < 0 ∨ (mX : Int) - mY < d_u := by
    by_cases h0 : 0 ≤ d_u
    · by_cases hle : d_u ≤ (mX : Int) - mY
      · exact False.elim (hno_mid d_u h0 hle hsc_u)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hnot_mid_v : d_v < 0 ∨ (mX : Int) - mY < d_v := by
    by_cases h0 : 0 ≤ d_v
    · by_cases hle : d_v ≤ (mX : Int) - mY
      · exact False.elim (hno_mid d_v h0 hle hsc_v)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hclose_L_L : ∀ dL1 dL2 : Int, dL1 < 0 → dL2 < 0 →
      StarCrossShift X Y dL1 → StarCrossShift X Y dL2 →
      HitsGap mY mX pY (-dL1) → HitsGap mY mX pY (-dL2) →
      0 ≤ (u : Int) + dL1 → (u : Int) + dL1 < mX →
      0 ≤ (u + s : Nat) + dL2 → (u + s : Nat) + dL2 < mX →
      Blocks2 X (r4Y' pY Y) c := by
    intro dL1 dL2 _ _ hsc1 hsc2 hg1' hg2' hu1_lo hu1_hi _ _
    have hd_eq : dL1 = dL2 := by
      refine Classical.byContradiction fun hne => ?_
      rcases Int.lt_trichotomy dL1 dL2 with hlt | heq | hgt
      · exact huniq (-dL2) (-dL1) (by omega)
          (r3c2_starCrossShift_swap hsc2) (r3c2_starCrossShift_swap hsc1) hg2' hg1'
          (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact hne heq
      · exact huniq (-dL1) (-dL2) (by omega)
          (r3c2_starCrossShift_swap hsc1) (r3c2_starCrossShift_swap hsc2) hg1' hg2'
          (Or.inr (Or.inr ⟨by omega, by omega⟩))
    subst hd_eq
    let delta : Int := dL1 - (s : Int)
    let x_w : Nat := ((u : Int) + dL1).toNat
    have hx_w_lt : x_w < mX := by dsimp [x_w]; omega
    have hbc_del : BlocksCross X Y c delta := by
      refine ⟨fun i hi j hj hrel => ?_, x_w, hx_w_lt, u + s, hu,
        by dsimp [x_w, delta]; omega, ?_⟩
      · have hjs_lt : j - s < mY := by omega
        have hjs_ge : s ≤ j := by dsimp [delta] at hrel; omega
        have h1 := hsc1.1.2 i hi (j - s) hjs_lt (by dsimp [delta] at hrel; omega)
        have h2 := hby.2.2.1 (j - s) (by omega)
        have hidx : (⟨j - s + s, by omega⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2
        rw [h1]
        exact h2
      · have h1 := hsc1.1.2 x_w hx_w_lt u hu_mY (by dsimp [x_w]; omega)
        rw [h1]
        exact huw
    exact r3c2_blocksCross_reduce hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq hbc_del
  have hclose_R_R : ∀ dR1 dR2 : Int, (mX : Int) - mY < dR1 → (mX : Int) - mY < dR2 →
      StarCrossShift X Y dR1 → StarCrossShift X Y dR2 →
      HitsGap mY mX pY (-dR1) → HitsGap mY mX pY (-dR2) →
      (u : Int) + dR1 < mX → (u + s : Nat) + dR2 < mX →
      Blocks2 X (r4Y' pY Y) c := by
    intro dR1 dR2 _ _ hsc1 hsc2 hg1' hg2' _ hu2_hi
    have hd_eq : dR1 = dR2 := by
      refine Classical.byContradiction fun hne => ?_
      rcases Int.lt_trichotomy dR1 dR2 with hlt | heq | hgt
      · exact huniq (-dR2) (-dR1) (by omega)
          (r3c2_starCrossShift_swap hsc2) (r3c2_starCrossShift_swap hsc1) hg2' hg1'
          (Or.inl ⟨by omega, by omega⟩)
      · exact hne heq
      · exact huniq (-dR1) (-dR2) (by omega)
          (r3c2_starCrossShift_swap hsc1) (r3c2_starCrossShift_swap hsc2) hg1' hg2'
          (Or.inl ⟨by omega, by omega⟩)
    subst hd_eq
    let delta : Int := dR1 + (s : Int)
    let x_w : Nat := ((u + s : Nat) + dR1).toNat
    have hx_w_lt : x_w < mX := by dsimp [x_w]; omega
    have hbc_del : BlocksCross X Y c delta := by
      refine ⟨fun i hi j hj hrel => ?_, x_w, hx_w_lt, u, hu_mY,
        by dsimp [x_w, delta]; omega, ?_⟩
      · have hjs_lt : j + s < mY := by dsimp [delta] at hrel; omega
        have h1 := hsc1.1.2 i hi (j + s) hjs_lt (by dsimp [delta] at hrel; omega)
        have h2 := hby.2.2.1 j hjs_lt
        rw [h1]
        exact r3c2SymEq_to_blockPair h2.2.1 h2.1 (r3c2SymEq_symm (r3c2SymEq_of_blockPair h2))
      · have h1 := hsc1.1.2 x_w hx_w_lt (u + s) hu (by dsimp [x_w]; omega)
        rw [h1]
        rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr ⟨h2', h1'⟩
        · exact Or.inl ⟨h2', h1'⟩
    exact r3c2_blocksCross_reduce hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq hbc_del
  rcases hnot_mid_u with hdu_neg | hdu_gt <;> rcases hnot_mid_v with hdv_neg | hdv_gt
  · exact hclose_L_L d_u d_v hdu_neg hdv_neg hsc_u hsc_v hhg_u hhg_v hdu_lo hdu_hi hdv_lo hdv_hi
  · let k : Nat := (d_v - d_u + (s : Int)).toNat
    have hk_pos : 0 < k := by dsimp [k]; omega
    have hk_lt_mX : k < mX := by dsimp [k]; omega
    refine Or.inl ⟨k, hk_pos, hk_lt_mX, fun i hi => ?_, ?_⟩
    · let j : Nat := ((i : Int) - d_u).toNat
      have hj_lt : j + s < mY := by dsimp [j, k] at hi ⊢; omega
      have h1 := hsc_u.1.2 i (by omega) j (by omega) (by dsimp [j]; omega)
      have h2 := hby.2.2.1 j hj_lt
      have h3 := hsc_v.1.2 (i + k) hi (j + s) hj_lt (by dsimp [j, k]; omega)
      rw [h1, h3]
      exact h2
    · let x₁ : Nat := ((u : Int) + d_u).toNat
      have hx₁_lt : x₁ + k < mX := by dsimp [x₁, k]; omega
      have h1 := hsc_u.1.2 x₁ (by omega) u hu_mY (by dsimp [x₁]; omega)
      have h2 := hsc_v.1.2 (x₁ + k) hx₁_lt (u + s) hu (by dsimp [x₁, k]; omega)
      refine ⟨x₁, hx₁_lt, ?_⟩
      rw [h1, h2]
      exact huw
  · by_cases hus_du : (u + s : Nat) + d_u < mX
    · exact hclose_R_R d_u d_u hdu_gt hdu_gt hsc_u hsc_u hhg_u hhg_u hdu_hi hus_du
    · by_cases huv_dv : 0 ≤ (u : Int) + d_v
      · exact hclose_L_L d_v d_v hdv_neg hdv_neg hsc_v hsc_v hhg_v hhg_v huv_dv (by omega) hdv_lo hdv_hi
      · have hfmX := r3c2_lr_cross_makes_fm hmYX hdv_neg hdu_gt hsc_v.1 hsc_u.1
        have hp_pos : 0 < (d_u - d_v).toNat := by omega
        have hp_gt := hpX_bnd (d_u - d_v).toNat hp_pos hfmX
        have hxu_hi : mX - (mY - pY) ≤ u + d_u := by
          refine Classical.byContradiction fun hlt_xu => ?_
          let x_u : Nat := ((u : Int) + d_u).toNat
          exact r3c2_gap_pair_isolated (wX := x_u) hmYX hinv hc hSY hpY_min hno_mid hpX_bnd huniq
            hdv_neg hdu_gt hsc_v hsc_u hhg_v hhg_u hu_mY hg1 hu_lt hu_sc
            (by dsimp [x_u]; omega) (by dsimp [x_u]; omega) (by dsimp [x_u]; omega)
            (Or.inr ⟨by dsimp [x_u]; omega, by omega, by dsimp [x_u]; omega⟩)
        have hs_le_dv : (s : Int) ≤ -d_v := by
          refine Classical.byContradiction fun hlt_s => ?_
          let x_v : Nat := ((u + s : Nat) + d_v).toNat
          exact r3c2_gap_pair_isolated (wX := x_v) hmYX hinv hc hSY hpY_min hno_mid hpX_bnd huniq
            hdv_neg hdu_gt hsc_v hsc_u hhg_v hhg_u hu hus_ge hus_lt hus_sc
            (by dsimp [x_v]; omega) (by dsimp [x_v]; omega) (by dsimp [x_v]; omega)
            (Or.inl ⟨by dsimp [x_v]; omega, by omega, by dsimp [x_v]; omega⟩)
        let k : Nat := (d_u - d_v - (s : Int)).toNat
        have hk_pos : 0 < k := by dsimp [k]; omega
        have hk_lt_mX : k < mX := by dsimp [k]; omega
        refine Or.inl ⟨k, hk_pos, hk_lt_mX, fun i hi => ?_, ?_⟩
        · let j : Nat := ((i : Int) - d_v).toNat
          have hjs_ge : s ≤ j := by dsimp [j]; omega
          have hj_lt : j < mY := by dsimp [j, k] at hi ⊢; omega
          have h1 := hsc_v.1.2 i (by omega) j hj_lt (by dsimp [j]; omega)
          have h2 := hby.2.2.1 (j - s) (by omega)
          have hidx : (⟨j - s + s, by omega⟩ : Fin mY) = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at h2
          have h3 := hsc_u.1.2 (i + k) hi (j - s) (by omega) (by dsimp [j, k]; omega)
          rw [h1, h3]
          exact r3c2SymEq_to_blockPair h2.2.1 h2.1 (r3c2SymEq_symm (r3c2SymEq_of_blockPair h2))
        · let x₁ : Nat := ((u + s : Nat) + d_v).toNat
          have hx₁_lt : x₁ + k < mX := by dsimp [x₁, k]; omega
          have h1 := hsc_v.1.2 x₁ (by omega) (u + s) hu (by dsimp [x₁]; omega)
          have h2 := hsc_u.1.2 (x₁ + k) hx₁_lt u hu_mY (by dsimp [x₁, k]; omega)
          refine ⟨x₁, hx₁_lt, ?_⟩
          rw [h1, h2]
          rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inr ⟨h2', h1'⟩
          · exact Or.inl ⟨h2', h1'⟩
  · exact hclose_R_R d_u d_v hdu_gt hdv_gt hsc_u hsc_v hhg_u hhg_v hdu_hi hdv_hi

private theorem r3c2_blocks1_Y_reduce {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    {s : Nat} (hby : Blocks1 Y c s) :
    Blocks2 X (r4Y' pY Y) c := by
  have hpY_fm : FullMatch1 Y pY := hSY.2.2.1
  have hs0 : 0 < s := hby.1
  have hsmY : s < mY := hby.2.1
  by_cases hs_ge : pY ≤ s
  · by_cases hseq : s = pY
    · exfalso
      subst hseq
      rcases hby.2.2.2 with ⟨u, hu, huw⟩
      have hfm := hpY_fm u hu
      rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hfm, h1] at h2; cases h2
      · rw [← hfm, h1] at h2; cases h2
    · refine Or.inr (Or.inl ⟨s - pY, by omega, by omega, fun j hj => ?_, ?_⟩)
      · dsimp [r4Y']
        have h1 := hby.2.2.1 j (by omega)
        have h2 := hpY_fm (j + (s - pY)) (by omega)
        have hidx : (⟨j + (s - pY) + pY, by omega⟩ : Fin mY) = ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact h1
      · rcases hby.2.2.2 with ⟨u, hu, huw⟩
        refine ⟨u, by omega, ?_⟩
        dsimp [r4Y']
        have h2 := hpY_fm (u + (s - pY)) (by omega)
        have hidx : (⟨u + (s - pY) + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact huw
  · have hs_lt : s < pY := by omega
    by_cases hpre : ∃ (u : Nat) (hu : u + s < mY - pY),
        ((Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, by omega⟩ = .col c) ∨
         (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, by omega⟩ = .star))
    · rcases hpre with ⟨u, hu, huw⟩
      exact Or.inr (Or.inl ⟨s, hs0, by omega, fun j hj => hby.2.2.1 j (by omega), u, hu, huw⟩)
    · by_cases hsuf : ∃ (u : Nat) (hu1 : pY ≤ u) (hu2 : u + s < mY),
          ((Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, hu2⟩ = .col c) ∨
           (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, hu2⟩ = .star))
      · rcases hsuf with ⟨u, hu1, hu2, huw⟩
        have hmYp_pos : s < mY - pY := by omega
        refine Or.inr (Or.inl ⟨s, hs0, hmYp_pos, fun j hj => ?_, u - pY, by omega, ?_⟩)
        · dsimp [r4Y']
          have h1 := hpY_fm j (by omega)
          have h2 := hpY_fm (j + s) (by omega)
          rw [h1, h2]
          have hidx : (⟨j + s + pY, by omega⟩ : Fin mY) = ⟨j + pY + s, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hby.2.2.1 (j + pY) (by omega)
        · dsimp [r4Y']
          have h1 := hpY_fm (u - pY) (by omega)
          have h2 := hpY_fm (u - pY + s) (by omega)
          have hidx1 : (⟨u - pY + pY, by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨u - pY + s + pY, by omega⟩ : Fin mY) = ⟨u + s, hu2⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at h1; rw [hidx2] at h2; rw [h1, h2]; exact huw
      · rcases hby.2.2.2 with ⟨u, hu, huw⟩
        by_cases hg_u : mY - pY ≤ u ∧ u < pY
        · by_cases hus_ge : pY ≤ u + s
          · exact r3c2_blocks1_Y_gap_u hmYX hpY_le hinv hc hSY hpY_min hno_mid hs_lt hby hu
              hg_u.1 hg_u.2 hus_ge huw
          · exact r3c2_blocks1_Y_gap_both hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq hby hu
              hg_u.1 (by omega) huw
        · have hu_lt : u < mY - pY := Classical.byContradiction fun hge => by
            by_cases h2 : pY ≤ u
            · exact hsuf ⟨u, h2, hu, huw⟩
            · exact hg_u ⟨by omega, by omega⟩
          have hg_us_1 : mY - pY ≤ u + s := Classical.byContradiction fun h1 => hpre ⟨u, by omega, huw⟩
          by_cases hus_pY : pY ≤ u + s
          · refine Or.inr (Or.inl ⟨pY - s, by omega, by omega, fun j hj => ?_, u + s - pY, by omega, ?_⟩)
            · dsimp [r4Y']
              have h1 := hpY_fm j (by omega)
              have h2 := hby.2.2.1 (j + (pY - s)) (by omega)
              have hidx : (⟨j + (pY - s) + s, by omega⟩ : Fin mY) = ⟨j + pY, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; rw [h1]
              exact r3c2SymEq_to_blockPair h2.2.1 h2.1 (r3c2SymEq_symm (r3c2SymEq_of_blockPair h2))
            · dsimp [r4Y']
              have h1 := hpY_fm (u + s - pY) (by omega)
              have hidx1 : (⟨u + s - pY + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨u + s - pY + (pY - s), by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1] at h1; rw [h1, hidx2]
              rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inr ⟨h2', h1'⟩
              · exact Or.inl ⟨h2', h1'⟩
          · have hinvR := rectTwoSidedInv_reverse hinv
            have hSYR := r3c2_starYYShift_reverse hSY
            have hpY_minR : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
              hpY_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
            have hno_midR := r3c2_hno_mid_reverse hno_mid
            have hbyR : Blocks1 Y.reverse c s := blocks1_reverse hby
            let uR : Nat := mY - 1 - (u + s)
            have huR : uR + s < mY := by dsimp [uR]; omega
            have huR1 : mY - pY ≤ uR := by dsimp [uR]; omega
            have huR2 : uR < pY := by dsimp [uR]; omega
            have huR_us_ge : pY ≤ uR + s := by dsimp [uR]; omega
            have huwR : (Y.reverse ⟨uR, by omega⟩ = .star ∧ Y.reverse ⟨uR + s, huR⟩ = .col c) ∨
                (Y.reverse ⟨uR, by omega⟩ = .col c ∧ Y.reverse ⟨uR + s, huR⟩ = .star) := by
              dsimp [PWord.reverse, uR]
              have hidx1 : (⟨mY - 1 - (mY - 1 - (u + s)), by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨mY - 1 - (mY - 1 - (u + s) + s), by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1, hidx2]
              rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
            have hb2R := r3c2_blocks1_Y_gap_u hmYX hpY_le hinvR hc hSYR hpY_minR hno_midR hs_lt hbyR huR
              huR1 huR2 huR_us_ge huwR
            have hb2 := blocks2_reverse hb2R
            rw [PWord.reverse_reverse, ← r4Y'_reverse hpY_le hpY_fm, PWord.reverse_reverse] at hb2
            exact hb2

/-! ### Part 5: Final `R3_C2` Contraction (`rect_r3_c2_contract_of_r1`) -/

private theorem r3c2_blocks_reduce {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hmYX : mY ≤ mX) (hpY_le : pY ≤ mY)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b)
    (hb : Blocks2 X Y c) :
    Blocks2 X (r4Y' pY Y) c := by
  rcases hb with ⟨s, hbs⟩ | ⟨s, hbs⟩ | ⟨delta, hbc⟩
  · exact Or.inl ⟨s, hbs⟩
  · exact r3c2_blocks1_Y_reduce hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq hbs
  · exact r3c2_blocksCross_reduce hmYX hpY_le hinv hc hSY hpY_min hno_mid hpX_bnd huniq hbc

theorem rect_r4Y_contract_of_no_mid {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p)
    (huniq : ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX pY a → HitsGap mY mX pY b → ¬ SameRegion mY mX a b) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hrem_all := r3c2_rem_ge hinv.hmin hSY
  have hmY'_ge : 2 * dstar + 1 ≤ mY - pY := hrem_all.1
  have hpY_pos : 0 < pY := by have := hSY.1; omega
  have hpY_le : pY ≤ mY := by omega
  let Y' := r4Y' pY Y
  have hmin' := r3c2_min_new hinv.hmin hSY
  have hnq' := r3c2_hnq_new hinv hSY
  have hstarY' : ∃ j : Fin (mY - pY), Y' j = .star := by
    have hSY_copy := hSY
    rcases hSY_copy with ⟨_, _, _, j_st, _, hst_j⟩
    exact ⟨⟨j_st, by omega⟩, hst_j⟩
  have hsconn' : ∀ u v : VSlot mX (mY - pY),
      pairAt X Y' u = .star → pairAt X Y' v = .star → SoftStarConn X Y' u v :=
    r3c2_starConn_transfer hmy hinv hSY hpY_min hno_mid huniq
  have hreach' : ∀ u : VSlot mX (mY - pY),
      (pairAt X Y' u = .col c₀ ∨ pairAt X Y' u = .col c₁ ∨
       pairAt X Y' u = .col c₂ ∨ pairAt X Y' u = .col c₃) →
      SoftReach2 X Y' dstar u := by
    intro u hcol
    cases u with
    | inl i => exact r3c2_reach2_inv hmy hinv hSY hpY_min hno_mid huniq (hinv.hreach (.inl i) hcol)
    | inr j =>
      have hj_lt : j.val < mY - pY := j.isLt
      have hr_in := r3c2_reach2_inv hmy hinv hSY hpY_min hno_mid huniq
        (hinv.hreach (.inr ⟨j.val, by omega⟩) hcol)
      exact (@r3c2_reachProp_lo mX mY q dstar pY X Y ⟨j.val, by omega⟩ hj_lt).mp hr_in
  have hsoft : SoftRectInv X Y' dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := hinv.hmX
      hmY := hmY'_ge
      hmin := hmin'
      hnq := hnq'
      hstarX := hinv.hstarX
      hstarY := hstarY'
      hsconn := hsconn'
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := hreach'
      hb0 := r3c2_blocks_reduce hmy hpY_le hinv (Or.inl rfl) hSY hpY_min hno_mid hpX_bnd huniq hinv.hb0
      hb1 := r3c2_blocks_reduce hmy hpY_le hinv (Or.inr (Or.inl rfl)) hSY hpY_min hno_mid hpX_bnd huniq hinv.hb1
      hb2 := r3c2_blocks_reduce hmy hpY_le hinv (Or.inr (Or.inr (Or.inl rfl))) hSY hpY_min hno_mid hpX_bnd huniq hinv.hb2
      hb3 := r3c2_blocks_reduce hmy hpY_le hinv (Or.inr (Or.inr (Or.inr rfl))) hSY hpY_min hno_mid hpX_bnd huniq hinv.hb3 }
  rcases softRectInv_to_inv_or_false hsoft with hfalse | hinv'
  · exact Or.inl hfalse
  · exact Or.inr ⟨mX, mY - pY, X, Y', by omega, hinv'⟩

private theorem r3c2_blocksCross_reduce_empty_le {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {delta : Int}
    (hregA : pY ≤ mY - pY) (hpY_fm : FullMatch1 Y pY)
    (hbc : BlocksCross X Y c delta) :
    Blocks2 X (r4Y' pY Y) c := by
  rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
  by_cases hy_lo : y < mY - pY
  · refine Or.inr (Or.inr ⟨delta, ?_, x, hx, y, hy_lo, hrel, hw⟩)
    intro i hi j hj hrel'
    exact hbc.1 i hi j (by omega) hrel'
  · have hy_hi : pY ≤ y := by omega
    refine Or.inr (Or.inr ⟨delta + (pY : Int), ?_, x, hx, y - pY, by omega, by omega, ?_⟩)
    · intro i hi j hj hrel'
      dsimp [r4Y']
      have h1 := hpY_fm j (by omega)
      have hbc1 := hbc.1 i hi (j + pY) (by omega) (by omega)
      rw [h1]
      exact hbc1
    · dsimp [r4Y']
      have h1 := hpY_fm (y - pY) (by omega)
      have hidx : (⟨y - pY + pY, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      rw [h1]
      exact hw

private theorem r3c2_blocks1_Y_reduce_empty {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hpY_le : pY ≤ mY) (hregA : pY ≤ mY - pY) (hpY_fm : FullMatch1 Y pY)
    {s : Nat} (hby : Blocks1 Y c s) :
    Blocks2 X (r4Y' pY Y) c := by
  have hs0 : 0 < s := hby.1
  have hsmY : s < mY := hby.2.1
  by_cases hs_ge : pY ≤ s
  · by_cases hseq : s = pY
    · exfalso
      subst hseq
      rcases hby.2.2.2 with ⟨u, hu, huw⟩
      have hfm := hpY_fm u hu
      rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hfm, h1] at h2; cases h2
      · rw [← hfm, h1] at h2; cases h2
    · refine Or.inr (Or.inl ⟨s - pY, by omega, by omega, fun j hj => ?_, ?_⟩)
      · dsimp [r4Y']
        have h1 := hby.2.2.1 j (by omega)
        have h2 := hpY_fm (j + (s - pY)) (by omega)
        have hidx : (⟨j + (s - pY) + pY, by omega⟩ : Fin mY) = ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact h1
      · rcases hby.2.2.2 with ⟨u, hu, huw⟩
        refine ⟨u, by omega, ?_⟩
        dsimp [r4Y']
        have h2 := hpY_fm (u + (s - pY)) (by omega)
        have hidx : (⟨u + (s - pY) + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact huw
  · by_cases hpre : ∃ (u : Nat) (hu : u + s < mY - pY),
        ((Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, by omega⟩ = .col c) ∨
         (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, by omega⟩ = .star))
    · rcases hpre with ⟨u, hu, huw⟩
      exact Or.inr (Or.inl ⟨s, hs0, by omega, fun j hj => hby.2.2.1 j (by omega), u, hu, huw⟩)
    · by_cases hsuf : ∃ (u : Nat) (hu1 : pY ≤ u) (hu2 : u + s < mY),
          ((Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, hu2⟩ = .col c) ∨
           (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, hu2⟩ = .star))
      · rcases hsuf with ⟨u, hu1, hu2, huw⟩
        refine Or.inr (Or.inl ⟨s, hs0, by omega, fun j hj => ?_, u - pY, by omega, ?_⟩)
        · dsimp [r4Y']
          have h1 := hpY_fm j (by omega)
          have h2 := hpY_fm (j + s) (by omega)
          rw [h1, h2]
          have hidx : (⟨j + s + pY, by omega⟩ : Fin mY) = ⟨j + pY + s, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hby.2.2.1 (j + pY) (by omega)
        · dsimp [r4Y']
          have h1 := hpY_fm (u - pY) (by omega)
          have h2 := hpY_fm (u - pY + s) (by omega)
          have hidx1 : (⟨u - pY + pY, by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨u - pY + s + pY, by omega⟩ : Fin mY) = ⟨u + s, hu2⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at h1; rw [hidx2] at h2; rw [h1, h2]; exact huw
      · rcases hby.2.2.2 with ⟨u, hu, huw⟩
        have hu_lt : u < mY - pY := Classical.byContradiction fun hge =>
          hsuf ⟨u, by omega, hu, huw⟩
        have hus_ge : pY ≤ u + s := Classical.byContradiction fun hlt =>
          hpre ⟨u, by omega, huw⟩
        refine Or.inr (Or.inl ⟨pY - s, by omega, by omega, fun j hj => ?_, u + s - pY, by omega, ?_⟩)
        · dsimp [r4Y']
          have h1 := hpY_fm j (by omega)
          have h2 := hby.2.2.1 (j + (pY - s)) (by omega)
          have hidx : (⟨j + (pY - s) + s, by omega⟩ : Fin mY) = ⟨j + pY, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at h2; rw [h1]
          exact r3c2SymEq_to_blockPair h2.2.1 h2.1 (r3c2SymEq_symm (r3c2SymEq_of_blockPair h2))
        · dsimp [r4Y']
          have h1 := hpY_fm (u + s - pY) (by omega)
          have hidx1 : (⟨u + s - pY + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨u + s - pY + (pY - s), by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at h1; rw [h1, hidx2]
          rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inr ⟨h2', h1'⟩
          · exact Or.inl ⟨h2', h1'⟩

theorem rect_r4Y_contract_empty_gap {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hSY : StarYYShift Y dstar pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hregA : pY ≤ mY - pY) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hrem_all := r3c2_rem_ge hinv.hmin hSY
  have hmY'_ge : 2 * dstar + 1 ≤ mY - pY := hrem_all.1
  have hpY_pos : 0 < pY := by have := hSY.1; omega
  have hpY_le : pY ≤ mY := by omega
  have hpY_fm : FullMatch1 Y pY := hSY.2.2.1
  let Y' := r4Y' pY Y
  have hmin' := r3c2_min_new hinv.hmin hSY
  have hnq' := r3c2_hnq_new hinv hSY
  have hstarY' : ∃ j : Fin (mY - pY), Y' j = .star := by
    have hSY_copy := hSY
    rcases hSY_copy with ⟨_, _, _, j_st, _, hst_j⟩
    exact ⟨⟨j_st, by omega⟩, hst_j⟩
  have hsconn' : ∀ u v : VSlot mX (mY - pY),
      pairAt X Y' u = .star → pairAt X Y' v = .star → SoftStarConn X Y' u v :=
    r3c2_starConn_transfer_empty hmy hinv hSY hpY_min hregA
  have hreach' : ∀ u : VSlot mX (mY - pY),
      (pairAt X Y' u = .col c₀ ∨ pairAt X Y' u = .col c₁ ∨
       pairAt X Y' u = .col c₂ ∨ pairAt X Y' u = .col c₃) →
      SoftReach2 X Y' dstar u := by
    intro u hcol
    cases u with
    | inl i => exact r3c2_reach2_inv_empty hmy hinv hSY hpY_min hregA (hinv.hreach (.inl i) hcol)
    | inr j =>
      have hj_lt : j.val < mY - pY := j.isLt
      have hr_in := r3c2_reach2_inv_empty hmy hinv hSY hpY_min hregA
        (hinv.hreach (.inr ⟨j.val, by omega⟩) hcol)
      exact (@r3c2_reachProp_lo mX mY q dstar pY X Y ⟨j.val, by omega⟩ hj_lt).mp hr_in
  have hb_red : ∀ {c : Fin q}, Blocks2 X Y c → Blocks2 X Y' c := by
    intro c hb
    rcases hb with ⟨s, hbs⟩ | ⟨s, hbs⟩ | ⟨delta, hbc⟩
    · exact Or.inl ⟨s, hbs⟩
    · exact r3c2_blocks1_Y_reduce_empty hpY_le hregA hpY_fm hbs
    · exact r3c2_blocksCross_reduce_empty_le hregA hpY_fm hbc
  have hsoft : SoftRectInv X Y' dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := hinv.hmX
      hmY := hmY'_ge
      hmin := hmin'
      hnq := hnq'
      hstarX := hinv.hstarX
      hstarY := hstarY'
      hsconn := hsconn'
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := hreach'
      hb0 := hb_red hinv.hb0
      hb1 := hb_red hinv.hb1
      hb2 := hb_red hinv.hb2
      hb3 := hb_red hinv.hb3 }
  rcases softRectInv_to_inv_or_false hsoft with hfalse | hinv'
  · exact Or.inl hfalse
  · exact Or.inr ⟨mX, mY - pY, X, Y', by omega, hinv'⟩

theorem rect_r3_c2_contract_of_r1 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hR1 : ∀ {mX' mY' q' dstar' : Nat} {X' : PWord mX' q'} {Y' : PWord mY' q'}
      {a₀ a₁ a₂ a₃ : Fin q'},
      RectTwoSidedInv X' Y' dstar' a₀ a₁ a₂ a₃ → mY' ≤ mX' → TriggerR1_CX X' Y' dstar' →
      False ∨ ∃ (m1 m2 : Nat) (U : PWord m1 q') (V : PWord m2 q'),
        m1 + m2 < mX' + mY' ∧ RectTwoSidedInv U V dstar' a₀ a₁ a₂ a₃)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (htrig : TriggerR3_C2 X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  let _ := @hR1
  rcases r3_case_split hinv hmy htrig with hc1 | hr1yx | hc1_rev
  · exact rect_r3_case1_contract hinv hmy hc1
  · rcases r3_refine_min_pair hmy htrig with
      ⟨hno_mid, d₁, d₂, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd⟩
    rcases hr1yx with ⟨pY, hSY, hpY_min, huniq⟩
    have hd2_lt_mX : d₂.toNat < mX := by
      rcases hd2star with ⟨_, i₂, _, hij2, _, _⟩
      have := i₂.isLt
      omega
    by_cases hpY_ge : mY - (mX - d₂.toNat) ≤ pY
    · have hpY_bnd : ∀ p : Nat, 0 < p → FullMatch1 Y p → mY - (mX - d₂.toNat) ≤ p := by
        intro p hp0 hfm
        have hle : pY ≤ p := Classical.byContradiction fun hlt => hpY_min p hp0 (by omega) hfm
        omega
      exact rect_r3_case1_contract hinv hmy
        ⟨d₁, d₂, hno_mid, hd1_M, hd12, hd1star, hd2star, hno_lt, hno_bet, hp_bnd, hpY_bnd⟩
    · have hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - pY) < p := by
        intro p hp0 hfm
        have hp_gt := hp_bnd p hp0 hfm
        omega
      exact rect_r4Y_contract_of_no_mid hinv hmy hSY hpY_min hno_mid hpX_bnd huniq
  · exact rect_r3_case1_contract (rectTwoSidedInv_reverse hinv) hmy hc1_rev

end WordOverlapProofs.Pair
