/-
  Two-sided rectangular multi-star contraction `R1_CX` (`rect_r1_cx_contract`):
    - Contracts `X' = r1X' pX X = fun i => X ⟨i.val, _⟩` (prefix of length `mX - pX`), `Y' = Y`
      whenever all four colours preserve `Blocks2`.
    - Dispatches failed `c3` / both-gap witnesses via minimal period `q₀` of `Y` to
      `rect_r1_e1e2_contract` (from `TwoSidedMultiR1Splice`).

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.TwoSidedMultiR1Splice

namespace WordOverlapProofs.Pair

/-! ### Contraction `R1_CX`: Prefix Reduction, `Reach2`, and `StarConn` Transfer -/

abbrev r1X' {mX q : Nat} (pX : Nat) (X : PWord mX q) : PWord (mX - pX) q :=
  r4Y' pX X

theorem r1X'_reverse {mX pX q : Nat} {X : PWord mX q}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX) :
    (r1X' pX X).reverse = r1X' pX X.reverse :=
  r4Y'_reverse hpX_le hpX_fm

theorem r1_hsfc_L {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q} {d : Int}
    (hpX_le : pX ≤ mX) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r1X' pX X) Y d := by
  intro x hx y hy hrel
  exact hfc.2 x (by omega) y hy hrel

theorem r1_hsfc_R {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q} {d : Int}
    (hpX_fm : FullMatch1 X pX) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r1X' pX X) Y (d - (pX : Int)) := by
  intro x hx y hy hrel
  dsimp [r1X', r4Y']
  have h1 := hpX_fm x (by omega)
  have h2 := hfc.2 (x + pX) (by omega) y hy (by omega)
  exact h1.trans h2

theorem r1_min_new {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hpX_fm : FullMatch1 X pX)
    (hmX' : 2 * dstar + 1 ≤ mX - pX) :
    HasMinStarDist2 (r1X' pX X) Y dstar := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => hinv.hmin.2 (.inr j) hj
  have hge_dstar : ∀ u : VSlot (mX - pX) mY,
      pairAt (r1X' pX X) Y u = .star → dstar ≤ vslotDist2 (mX - pX) mY u := by
    intro u hu
    cases u with
    | inr j => exact hminY j hu
    | inl i =>
      have hi_isLt := i.isLt
      have h1 := hminX ⟨i.val, by omega⟩ hu
      have hX2 : X ⟨i.val + pX, by omega⟩ = .star := (hpX_fm i.val (by omega)).symm.trans hu
      have h2 := hminX ⟨i.val + pX, by omega⟩ hX2
      dsimp [vslotDist2, slotDist] at h1 h2 ⊢; omega
  rcases hinv.hmin.1 with ⟨u, hust, hud⟩
  have hwit : ∃ u' : VSlot (mX - pX) mY,
      pairAt (r1X' pX X) Y u' = .star ∧ vslotDist2 (mX - pX) mY u' ≤ dstar := by
    cases u with
    | inr j =>
      refine ⟨.inr j, hust, ?_⟩
      dsimp [vslotDist2] at hud ⊢; exact Nat.le_of_eq hud
    | inl i =>
      have hi_isLt := i.isLt
      by_cases hi_lt : i.val < mX - pX
      · refine ⟨.inl ⟨i.val, hi_lt⟩, hust, ?_⟩
        dsimp [vslotDist2, slotDist] at hud ⊢; omega
      · by_cases hi_ge : pX ≤ i.val
        · refine ⟨.inl ⟨i.val - pX, by omega⟩, ?_, ?_⟩
          · dsimp [pairAt, r1X', r4Y']
            have h1 := hpX_fm (i.val - pX) (by omega)
            have hidx : (⟨i.val - pX + pX, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
            rw [hidx] at h1; exact h1.trans hust
          · dsimp [vslotDist2, slotDist] at hud ⊢; omega
        · rcases hinv.hmin with _
          have hst_X : slotDist mX i ≤ dstar := by dsimp [vslotDist2] at hud; omega
          dsimp [slotDist] at hst_X
          omega
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩

private def R1ReachProp {mX mY q : Nat} (dstar pX : Nat)
    (X : PWord mX q) (Y : PWord mY q) : VSlot mX mY → Prop
  | .inl i =>
      (∀ hi_lt : i.val < mX - pX, SoftReach2 (r1X' pX X) Y dstar (.inl ⟨i.val, hi_lt⟩)) ∧
      (∀ _ : pX ≤ i.val, SoftReach2 (r1X' pX X) Y dstar (.inl ⟨i.val - pX, by omega⟩)) ∧
      (mX - pX ≤ i.val → i.val < pX →
        ∃ (d : Int) (j : Fin mY), StarCrossShift X Y d ∧ HitsGap mX mY pX d ∧
          (i.val : Int) = (j.val : Int) + d ∧ SoftReach2 (r1X' pX X) Y dstar (.inr j))
  | .inr j => SoftReach2 (r1X' pX X) Y dstar (.inr j)

private theorem r1_step_reach_XX {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpX_pos : 0 < pX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark)
    {i₁ i₂ : Fin mX} {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) (hib : i₂.val = i₁.val + p)
    {a b : VSlot mX mY} (hpair : (a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))
    (iha : R1ReachProp dstar pX X Y a) :
    R1ReachProp dstar pX X Y b := by
  have hXp_fm_pX : FullMatch1 (r1X' pX X) pX := fun i hi => hpX_fm i (by omega)
  have hnqX : ∀ i : Fin (mX - pX), r1X' pX X i ≠ .qmark := fun i => hnq_new (.inl i)
  have hlt_mX : p < mX := by omega
  rcases r4y_Y_to_Yp_fm hpX_pos hpX_fm hpX_min hp0 hlt_mX hfm with hp_eq | ⟨hppX, hpm', hXp_fm⟩ | ⟨hppX, hpm', k, hpk⟩
  · have hi1_lt : i₁.val < mX - pX := by have := i₂.isLt; omega
    have hi2_ge : pX ≤ i₂.val := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := iha.1 hi1_lt
      refine ⟨fun hi2_lt => ?_, fun _ => ?_, fun _ _ => by omega⟩
      · exact SoftReach2.step _ _ h1 (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val, hi2_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩) (hnq_new _)
      · have hidx : (⟨i₁.val, hi1_lt⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [← hidx]
    · have h2 := iha.2.1 hi2_ge
      refine ⟨fun _ => ?_, fun hi1_ge => ?_, fun _ _ => by omega⟩
      · have hidx : (⟨i₂.val - pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩ := Fin.ext (by dsimp; omega)
        rwa [← hidx]
      · exact SoftReach2.step _ _ h2 (Or.inl ⟨⟨i₁.val - pX, by omega⟩, ⟨i₂.val - pX, by omega⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩) (hnq_new _)
  · have hi1_lt : i₁.val < mX - pX := by have := i₂.isLt; omega
    have hi2_ge : pX ≤ i₂.val := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hstep_ge : SoftReach2 (r1X' pX X) Y dstar (.inl ⟨i₂.val - pX, by omega⟩) :=
        SoftReach2.step _ _ (iha.1 hi1_lt) (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val - pX, by omega⟩, p - pX, by omega, hXp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩) (hnq_new _)
      refine ⟨fun hi2_lt => ?_, fun _ => hstep_ge, fun _ _ => by omega⟩
      exact SoftReach2.step _ _ hstep_ge (Or.inl ⟨⟨i₂.val - pX, by omega⟩, ⟨i₂.val, hi2_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩) (hnq_new _)
    · have hstep_lt : SoftReach2 (r1X' pX X) Y dstar (.inl ⟨i₁.val, hi1_lt⟩) :=
        SoftReach2.step _ _ (iha.2.1 hi2_ge) (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val - pX, by omega⟩, p - pX, by omega, hXp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩) (hnq_new _)
      refine ⟨fun _ => hstep_lt, fun hi1_ge => ?_, fun _ _ => by omega⟩
      exact SoftReach2.step _ _ hstep_lt (Or.inl ⟨⟨i₁.val - pX, by omega⟩, ⟨i₁.val, hi1_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩) (hnq_new _)
  · have hpk' : k * pX = p := by rw [Nat.mul_comm]; exact hpk.symm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun hi2_lt => ?_, fun hi2_ge => ?_, fun hg1 hg2 => by omega⟩
      · have hi1_lt : i₁.val < mX - pX := by omega
        have hidx : (⟨i₁.val + k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val, hi2_lt⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]
        exact softReach2_walk_X_r (r1X' pX X) Y hpX_pos hXp_fm_pX hnqX k i₁.val (by omega) (iha.1 hi1_lt)
      · have hi2_isLt := i₂.isLt
        by_cases hi1_lt : i₁.val < mX - pX
        · have hk1 : (k - 1) * pX + pX = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          have hidx : (⟨i₁.val + (k - 1) * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_X_r (r1X' pX X) Y hpX_pos hXp_fm_pX hnqX (k - 1) i₁.val (by omega) (iha.1 hi1_lt)
        · have hi1_ge : pX ≤ i₁.val := by
            have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
            have hi2_lt := i₂.isLt
            omega
          have hidx : (⟨(i₁.val - pX) + k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_X_r (r1X' pX X) Y hpX_pos hXp_fm_pX hnqX k (i₁.val - pX) (by omega) (iha.2.1 hi1_ge)
    · refine ⟨fun hi1_lt => ?_, fun hi1_ge => ?_, fun hg1 hg2 => by omega⟩
      · by_cases hi2_lt : i₂.val < mX - pX
        · have hidx : (⟨i₂.val - k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_X_l (r1X' pX X) Y hpX_pos hXp_fm_pX hnqX k i₂.val (by omega) hi2_lt (iha.1 hi2_lt)
        · have hi2_ge : pX ≤ i₂.val := by
            have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
            omega
          have hk1 : (k - 1) * pX + pX = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          have hidx : (⟨(i₂.val - pX) - (k - 1) * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_X_l (r1X' pX X) Y hpX_pos hXp_fm_pX hnqX (k - 1) (i₂.val - pX) (by omega) (by have := i₂.isLt; omega) (iha.2.1 hi2_ge)
      · have hi2_ge : pX ≤ i₂.val := by
          have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
          have hi2_lt := i₂.isLt
          omega
        have hidx : (⟨(i₂.val - pX) - k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]
        exact softReach2_walk_X_l (r1X' pX X) Y hpX_pos hXp_fm_pX hnqX k (i₂.val - pX) (by omega) (by have := i₂.isLt; omega) (iha.2.1 hi2_ge)

private theorem r1_step_reach_XY {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX) (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark)
    {i : Fin mX} {j : Fin mY} {d : Int} (hfc : FullMatchCross X Y d)
    (hrel : (i.val : Int) - d = (j.val : Int))
    {a b : VSlot mX mY} (hpair : (a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i))
    (iha : R1ReachProp dstar pX X Y a) :
    R1ReachProp dstar pX X Y b := by
  have hnqY : ∀ v : Fin mY, Y v ≠ .qmark := fun v => hnq_new (.inr v)
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hi_lt : i.val < mX - pX
    · exact SoftReach2.step _ _ (iha.1 hi_lt)
        (Or.inr (Or.inr ⟨⟨i.val, hi_lt⟩, j, d, r1_hsfc_L hpX_le hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
        (hnq_new _)
    · by_cases hi_ge : pX ≤ i.val
      · exact SoftReach2.step _ _ (iha.2.1 hi_ge)
          (Or.inr (Or.inr ⟨⟨i.val - pX, by omega⟩, j, d - (pX : Int), r1_hsfc_R hpX_fm hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
          (hnq_new _)
      · have hg1 : mX - pX ≤ i.val := by omega
        have hg2 : i.val < pX := by omega
        rcases iha.2.2 hg1 hg2 with ⟨d₁, j₁, hsc1, hgap1, hrel1, hj1_r⟩
        have hgap2 : HitsGap mX mY pX d := by
          have := j.isLt
          exact ⟨by omega, by omega⟩
        have hsc2 : StarCrossShift X Y d := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap2
        by_cases hdeq : d₁ = d
        · have hj_eq : j₁ = j := Fin.ext (by omega)
          rw [← hj_eq]; exact hj1_r
        · by_cases hd12 : d₁ < d
          · have hdiff := hgap_uniq d₁ d hd12 hsc1 hsc2 hgap1 hgap2
            have hfmY := fullMatchCross_diff_region_makes_fmY hmy hd12 hsc1.1 hfc hdiff
            let p : Nat := (d - d₁).toNat
            have hp0 : 0 < p := by dsimp [p]; omega
            have hidx : (⟨j.val + p, by dsimp [p]; have := j₁.isLt; omega⟩ : Fin mY) = j₁ :=
              Fin.ext (by dsimp [p]; omega)
            rw [← hidx] at hj1_r
            have hidx2 : (⟨j.val + p - 1 * p, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
            have hres := softReach2_walk_Y_l (r1X' pX X) Y hp0 hfmY hnqY 1 (j.val + p) (by omega) (by have := j₁.isLt; omega) hj1_r
            rwa [hidx2] at hres
          · have hd21 : d < d₁ := by omega
            have hdiff := hgap_uniq d d₁ hd21 hsc2 hsc1 hgap2 hgap1
            have hfmY := fullMatchCross_diff_region_makes_fmY hmy hd21 hfc hsc1.1 hdiff
            let p : Nat := (d₁ - d).toNat
            have hp0 : 0 < p := by dsimp [p]; omega
            have hidx : (⟨j₁.val + 1 * p, by dsimp [p]; have := j.isLt; omega⟩ : Fin mY) = j :=
              Fin.ext (by dsimp [p]; omega)
            rw [← hidx]
            exact softReach2_walk_Y_r (r1X' pX X) Y hp0 hfmY hnqY 1 j₁.val (by dsimp [p]; have := j.isLt; omega) hj1_r
  · refine ⟨fun hi_lt => ?_, fun hi_ge => ?_, fun hg1 hg2 => ?_⟩
    · exact SoftReach2.step _ _ iha
        (Or.inr (Or.inr ⟨⟨i.val, hi_lt⟩, j, d, r1_hsfc_L hpX_le hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
        (hnq_new _)
    · exact SoftReach2.step _ _ iha
        (Or.inr (Or.inr ⟨⟨i.val - pX, by omega⟩, j, d - (pX : Int), r1_hsfc_R hpX_fm hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
        (hnq_new _)
    · have hgap : HitsGap mX mY pX d := by
        have := j.isLt
        exact ⟨by omega, by omega⟩
      exact ⟨d, j, fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap, hgap, by omega, iha⟩

private theorem r1_reach2_transfer {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark) :
    ∀ u : VSlot (mX - pX) mY,
      (pairAt (r1X' pX X) Y u = .col c₀ ∨ pairAt (r1X' pX X) Y u = .col c₁ ∨
       pairAt (r1X' pX X) Y u = .col c₂ ∨ pairAt (r1X' pX X) Y u = .col c₃) →
      SoftReach2 (r1X' pX X) Y dstar u := by
  have hreach_prop : ∀ {u : VSlot mX mY}, Reach2 X Y dstar u → R1ReachProp dstar pX X Y u := by
    intro u hr
    induction hr with
    | shell u hnq hud =>
      cases u with
      | inr j => exact SoftReach2.shell (.inr j) (hnq_new (.inr j)) hud
      | inl i =>
        have hi_isLt := i.isLt
        refine ⟨fun hi_lt => ?_, fun hi_ge => ?_, fun hg1 hg2 => ?_⟩
        · refine SoftReach2.shell (.inl ⟨i.val, hi_lt⟩) (hnq_new _) ?_
          dsimp [vslotDist2, slotDist] at hud ⊢; omega
        · refine SoftReach2.shell (.inl ⟨i.val - pX, by omega⟩) (hnq_new _) ?_
          dsimp [vslotDist2, slotDist] at hud ⊢; omega
        · dsimp [vslotDist2, slotDist] at hud; omega
    | step u v _ hedge _ ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · exact r1_step_reach_XX hpX_pos hpX_fm hpX_min hnq_new hp0 hfm hib hpair ih
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · exact r1_step_reach_XY hinv hmy hpX_le hpX_fm hXX hgap_uniq hnq_new hfc hrel hpair ih
  intro u hu
  cases u with
  | inr j => exact hreach_prop (hinv.hreach (.inr j) hu)
  | inl i => exact (hreach_prop (hinv.hreach (.inl ⟨i.val, by omega⟩) hu)).1 i.isLt

private theorem r1_gap_reach_exists_cross {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark)
    {u : Nat} (hg1 : mX - pX ≤ u) (hg2 : u < pX)
    (hreach : Reach2 X Y dstar (.inl ⟨u, by omega⟩)) :
    ∃ (d : Int) (j : Fin mY), StarCrossShift X Y d ∧ HitsGap mX mY pX d ∧
      (u : Int) = (j.val : Int) + d := by
  have hprop : ∀ {w : VSlot mX mY}, Reach2 X Y dstar w → R1ReachProp dstar pX X Y w := by
    intro w hr
    induction hr with
    | shell w _ hud =>
      cases w with
      | inr j => exact SoftReach2.shell (.inr j) (hnq_new (.inr j)) hud
      | inl i =>
        have hi_isLt := i.isLt
        refine ⟨fun hi_lt => SoftReach2.shell (.inl ⟨i.val, hi_lt⟩) (hnq_new _) (by dsimp [vslotDist2, slotDist] at hud ⊢; omega),
          fun hi_ge => SoftReach2.shell (.inl ⟨i.val - pX, by omega⟩) (hnq_new _) (by dsimp [vslotDist2, slotDist] at hud ⊢; omega),
          fun _ _ => by dsimp [vslotDist2, slotDist] at hud; omega⟩
    | step a b _ hedge _ ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · exact r1_step_reach_XX hpX_pos hpX_fm hpX_min hnq_new hp0 hfm hib hpair ih
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · exact r1_step_reach_XY hinv hmy hpX_le hpX_fm hXX hgap_uniq hnq_new hfc hrel hpair ih
  rcases (hprop hreach).2.2 (by dsimp; omega) (by dsimp; omega) with ⟨d, j, hsc, hg, hrel, _⟩
  exact ⟨d, j, hsc, hg, by dsimp at hrel; exact hrel⟩

private def R1StarProp {mX mY q : Nat} (pX : Nat)
    (X : PWord mX q) (Y : PWord mY q) (u₀ : VSlot (mX - pX) mY) : VSlot mX mY → Prop
  | .inl i =>
      (∀ hi_lt : i.val < mX - pX, SoftStarConn (r1X' pX X) Y u₀ (.inl ⟨i.val, hi_lt⟩)) ∧
      (∀ _ : pX ≤ i.val, SoftStarConn (r1X' pX X) Y u₀ (.inl ⟨i.val - pX, by omega⟩)) ∧
      (mX - pX ≤ i.val → i.val < pX →
        ∃ (d : Int) (j : Fin mY), StarCrossShift X Y d ∧ HitsGap mX mY pX d ∧
          (i.val : Int) = (j.val : Int) + d ∧ Y j = .star ∧ SoftStarConn (r1X' pX X) Y u₀ (.inr j))
  | .inr j => SoftStarConn (r1X' pX X) Y u₀ (.inr j)

private theorem r1_starConn_transfer {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hmX' : 2 * dstar + 1 ≤ mX - pX) :
    ∀ u v : VSlot (mX - pX) mY,
      pairAt (r1X' pX X) Y u = .star → pairAt (r1X' pX X) Y v = .star →
      SoftStarConn (r1X' pX X) Y u v := by
  have hXp_fm_pX : FullMatch1 (r1X' pX X) pX := fun i hi => hpX_fm i (by omega)
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  have hinv_star : ∀ (u₀ : VSlot (mX - pX) mY) (hu0 : pairAt (r1X' pX X) Y u₀ = .star)
      {a b : VSlot mX mY}, R1StarProp pX X Y u₀ a → StarConn X Y a b → R1StarProp pX X Y u₀ b := by
    intro u₀ hu0 a b ha hsc
    induction hsc with
    | refl _ => exact ha
    | @step x y hcx hedge hwy ih =>
      have hX_st_ge : ∀ i : Fin mX, pX ≤ i.val → X i = .star →
          r1X' pX X ⟨i.val - pX, by omega⟩ = .star := by
        intro i hi_ge hst
        dsimp [r1X', r4Y']
        have h1 := hpX_fm (i.val - pX) (by omega)
        have hidx : (⟨i.val - pX + pX, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at h1; exact h1.trans hst
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · have hlt_mX : p < mX := by omega
        rcases r4y_Y_to_Yp_fm hpX_pos hpX_fm hpX_min hp0 hlt_mX hfm with hp_eq | ⟨hppX, hpm', hXp_fm⟩ | ⟨hppX, hpm', k, hpk⟩
        · have hi1_lt : i₁.val < mX - pX := by have := i₂.isLt; omega
          have hi2_ge : pX ≤ i₂.val := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨fun hi2_lt => ?_, fun _ => ?_, fun _ _ => by omega⟩
            · exact SoftStarConn.step (ih.1 hi1_lt)
                (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val, hi2_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
                hwy
            · have hidx : (⟨i₁.val, hi1_lt⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]; exact ih.1 hi1_lt
          · refine ⟨fun _ => ?_, fun hi1_ge => ?_, fun _ _ => by omega⟩
            · have hidx : (⟨i₂.val - pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]; exact ih.2.1 hi2_ge
            · exact SoftStarConn.step (ih.2.1 hi2_ge)
                (Or.inl ⟨⟨i₁.val - pX, by omega⟩, ⟨i₂.val - pX, by omega⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                (hX_st_ge i₁ hi1_ge hwy)
        · have hi1_lt : i₁.val < mX - pX := by have := i₂.isLt; omega
          have hi2_ge : pX ≤ i₂.val := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hstep_ge : SoftStarConn (r1X' pX X) Y u₀ (.inl ⟨i₂.val - pX, by omega⟩) :=
              SoftStarConn.step (ih.1 hi1_lt)
                (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val - pX, by omega⟩, p - pX, by omega, hXp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
                (hX_st_ge i₂ hi2_ge hwy)
            refine ⟨fun hi2_lt => ?_, fun _ => hstep_ge, fun _ _ => by omega⟩
            exact SoftStarConn.step hstep_ge
              (Or.inl ⟨⟨i₂.val - pX, by omega⟩, ⟨i₂.val, hi2_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
              hwy
          · have hstep_lt : SoftStarConn (r1X' pX X) Y u₀ (.inl ⟨i₁.val, hi1_lt⟩) :=
              SoftStarConn.step (ih.2.1 hi2_ge)
                (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val - pX, by omega⟩, p - pX, by omega, hXp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                hwy
            refine ⟨fun _ => hstep_lt, fun hi1_ge => ?_, fun _ _ => by omega⟩
            exact SoftStarConn.step hstep_lt
              (Or.inl ⟨⟨i₁.val - pX, by omega⟩, ⟨i₁.val, hi1_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
              (hX_st_ge i₁ hi1_ge hwy)
        · have hpk' : k * pX = p := by rw [Nat.mul_comm]; exact hpk.symm
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hst1 := hstar_at hcx
            refine ⟨fun hi2_lt => ?_, fun hi2_ge => ?_, fun hg1 hg2 => by omega⟩
            · have hi1_lt : i₁.val < mX - pX := by omega
              have hidx : (⟨i₁.val + k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val, hi2_lt⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]
              exact softStarConn_walk_X_r (r1X' pX X) Y hpX_pos hXp_fm_pX u₀ k i₁.val (by omega) hst1 (ih.1 hi1_lt) (by omega)
            · have hi2_isLt := i₂.isLt
              by_cases hi1_lt : i₁.val < mX - pX
              · have hk1 : (k - 1) * pX + pX = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                have hidx : (⟨i₁.val + (k - 1) * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_X_r (r1X' pX X) Y hpX_pos hXp_fm_pX u₀ (k - 1) i₁.val (by omega) hst1 (ih.1 hi1_lt) (by omega)
              · have hi1_ge : pX ≤ i₁.val := by
                  have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                  omega
                have hidx : (⟨(i₁.val - pX) + k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_X_r (r1X' pX X) Y hpX_pos hXp_fm_pX u₀ k (i₁.val - pX) (by omega)
                  (hX_st_ge i₁ hi1_ge hst1) (ih.2.1 hi1_ge) (by omega)
          · have hst2 := hstar_at hcx
            refine ⟨fun hi1_lt => ?_, fun hi1_ge => ?_, fun hg1 hg2 => by omega⟩
            · by_cases hi2_lt : i₂.val < mX - pX
              · have hidx : (⟨i₂.val - k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_X_l (r1X' pX X) Y hpX_pos hXp_fm_pX u₀ k i₂.val (by omega) hi2_lt hst2 (ih.1 hi2_lt)
              · have hi2_ge : pX ≤ i₂.val := by
                  have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                  omega
                have hk1 : (k - 1) * pX + pX = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                have hidx : (⟨(i₂.val - pX) - (k - 1) * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_X_l (r1X' pX X) Y hpX_pos hXp_fm_pX u₀ (k - 1) (i₂.val - pX) (by omega)
                  (by have := i₂.isLt; omega) (hX_st_ge i₂ hi2_ge hst2) (ih.2.1 hi2_ge)
            · have hi2_ge : pX ≤ i₂.val := by
                have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                have hi2_lt := i₂.isLt
                omega
              have hidx : (⟨(i₂.val - pX) - k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]
              exact softStarConn_walk_X_l (r1X' pX X) Y hpX_pos hXp_fm_pX u₀ k (i₂.val - pX) (by omega)
                (by have := i₂.isLt; omega) (hX_st_ge i₂ hi2_ge hst2) (ih.2.1 hi2_ge)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftStarConn.step ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) hwy
        · exact SoftStarConn.step ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) hwy
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hi_lt : i.val < mX - pX
          · exact SoftStarConn.step (ih.1 hi_lt) (Or.inr (Or.inr ⟨⟨i.val, hi_lt⟩, j, d, r1_hsfc_L hpX_le hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩)) hwy
          · by_cases hi_ge : pX ≤ i.val
            · exact SoftStarConn.step (ih.2.1 hi_ge) (Or.inr (Or.inr ⟨⟨i.val - pX, by omega⟩, j, d - (pX : Int), r1_hsfc_R hpX_fm hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hwy
            · have hg1 : mX - pX ≤ i.val := by omega
              have hg2 : i.val < pX := by omega
              rcases ih.2.2 hg1 hg2 with ⟨d₁, j₁, hsc1, hgap1, hrel1, hj1_st, hj1_sc⟩
              have hgap2 : HitsGap mX mY pX d := by have := j.isLt; exact ⟨by omega, by omega⟩
              have hsc2 : StarCrossShift X Y d := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap2
              by_cases hdeq : d₁ = d
              · have hj_eq : j₁ = j := Fin.ext (by omega)
                rw [← hj_eq]; exact hj1_sc
              · by_cases hd12 : d₁ < d
                · have hdiff := hgap_uniq d₁ d hd12 hsc1 hsc2 hgap1 hgap2
                  have hfmY := fullMatchCross_diff_region_makes_fmY hmy hd12 hsc1.1 hfc hdiff
                  let p : Nat := (d - d₁).toNat
                  have hp0 : 0 < p := by dsimp [p]; omega
                  have hidx : (⟨j.val + p, by dsimp [p]; have := j₁.isLt; omega⟩ : Fin mY) = j₁ := Fin.ext (by dsimp [p]; omega)
                  rw [← hidx] at hj1_sc hj1_st
                  have hidx2 : (⟨j.val + p - 1 * p, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
                  have hres := softStarConn_walk_Y_l (r1X' pX X) Y hp0 hfmY u₀ 1 (j.val + p) (by omega) (by have := j₁.isLt; omega) hj1_st hj1_sc
                  rwa [hidx2] at hres
                · have hd21 : d < d₁ := by omega
                  have hdiff := hgap_uniq d d₁ hd21 hsc2 hsc1 hgap2 hgap1
                  have hfmY := fullMatchCross_diff_region_makes_fmY hmy hd21 hfc hsc1.1 hdiff
                  let p : Nat := (d₁ - d).toNat
                  have hp0 : 0 < p := by dsimp [p]; omega
                  have hidx : (⟨j₁.val + 1 * p, by dsimp [p]; have := j.isLt; omega⟩ : Fin mY) = j := Fin.ext (by dsimp [p]; omega)
                  rw [← hidx]
                  exact softStarConn_walk_Y_r (r1X' pX X) Y hp0 hfmY u₀ 1 j₁.val (j₁.isLt) hj1_st hj1_sc (by dsimp [p]; have := j.isLt; omega)
        · refine ⟨fun hi_lt => ?_, fun hi_ge => ?_, fun hg1 hg2 => ?_⟩
          · exact SoftStarConn.step ih (Or.inr (Or.inr ⟨⟨i.val, hi_lt⟩, j, d, r1_hsfc_L hpX_le hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩)) hwy
          · exact SoftStarConn.step ih (Or.inr (Or.inr ⟨⟨i.val - pX, by omega⟩, j, d - (pX : Int), r1_hsfc_R hpX_fm hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hX_st_ge i hi_ge hwy)
          · have hgap : HitsGap mX mY pX d := by have := j.isLt; exact ⟨by omega, by omega⟩
            exact ⟨d, j, fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap, hgap, by omega, hstar_at hcx, ih⟩
  intro u v hu hv
  cases u with
  | inr j =>
    have hinit : R1StarProp pX X Y (.inr j) (.inr j) := SoftStarConn.refl (.inr j) hu
    cases v with
    | inr j' => exact hinv_star (.inr j) hu hinit (hinv.hsconn (.inr j) (.inr j') hu hv)
    | inl i' => exact (hinv_star (.inr j) hu hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val, by omega⟩) hu hv)).1 i'.isLt
  | inl i =>
    have hi_isLt := i.isLt
    have hmX'_pos : 0 < mX - pX := by omega
    have hinit : R1StarProp pX X Y (.inl i) (.inl ⟨i.val, by omega⟩) := by
      refine ⟨fun _ => SoftStarConn.refl (.inl i) hu, fun hge => ?_, fun hg1 hg2 => by dsimp at hg1; omega⟩
      refine SoftStarConn.step (SoftStarConn.refl (.inl i) hu)
        (Or.inl ⟨⟨i.val - pX, by dsimp at hge; omega⟩, i, pX, hpX_pos, hXp_fm_pX, by dsimp at hge ⊢; omega, Or.inr ⟨rfl, rfl⟩⟩) ?_
      dsimp [pairAt, r1X', r4Y']
      have h1 := hpX_fm (i.val - pX) (by dsimp at hge; omega)
      have hidx : (⟨i.val - pX + pX, by dsimp at hge; omega⟩ : Fin mX) = ⟨i.val, by omega⟩ :=
        Fin.ext (by dsimp at hge ⊢; omega)
      rw [hidx] at h1; exact h1.trans hu
    cases v with
    | inr j' => exact hinv_star (.inl i) hu hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inr j') hu hv)
    | inl i' => exact (hinv_star (.inl i) hu hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu hv)).1 i'.isLt

/-! ### `R1_CX`: `Blocks1 X` and `BlocksCross` Reduction Helpers -/

private theorem r1_gap_star_exists_cross {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    {u : Nat} (hg1 : mX - pX ≤ u) (hg2 : u < pX) (hu : u < mX)
    (hst : X ⟨u, hu⟩ = .star) :
    ∃ (d : Int) (j : Fin mY), StarCrossShift X Y d ∧ HitsGap mX mY pX d ∧
      (u : Int) = (j.val : Int) + d := by
  have hwalk : ∀ {w : VSlot mX mY}, StarConn X Y (.inl ⟨u, hu⟩) w →
      w = .inl ⟨u, hu⟩ ∨
      ∃ (d : Int) (j : Fin mY), StarCrossShift X Y d ∧ HitsGap mX mY pX d ∧
        (u : Int) = (j.val : Int) + d := by
    intro w hsc
    induction hsc with
    | refl _ => exact Or.inl rfl
    | @step a b _ hedge hwb ih =>
      rcases ih with rfl | hdone
      · rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
            ⟨_, _, _, _, _, _, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
        · have hp_ge : pX ≤ p := Classical.byContradiction fun hlt => hpX_min p hp0 (by omega) hfm
          rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hi1 := Sum.inl.inj h1; have hi2_lt := i₂.isLt
            have heq1 : i₁.val = u := (congrArg Fin.val hi1).symm
            omega
          · have hi2 := Sum.inl.inj h1
            have heq2 : i₂.val = u := (congrArg Fin.val hi2).symm
            omega
        · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hi := Sum.inl.inj h1
            have heq : i.val = u := (congrArg Fin.val hi).symm
            have hj_lt := j.isLt
            have hgap : HitsGap mX mY pX d := ⟨by omega, by omega⟩
            exact Or.inr ⟨d, j, ⟨hfc, i, j, by omega, by rw [← hi] at *; exact hst, hwb⟩, hgap, by omega⟩
          · exact absurd h1 (by simp)
      · exact Or.inr hdone
  rcases hinv.hstarY with ⟨j₀, hj₀⟩
  rcases hwalk (hinv.hsconn (.inl ⟨u, hu⟩) (.inr j₀) hst hj₀) with hcon | hdone
  · exact absurd hcon (by simp)
  · exact hdone

private theorem r1_blocks1_X_gap_u {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hs_lt : s < pX) (hbx : Blocks1 X c s)
    (u : Nat) (hu : u + s < mX) (hg1 : mX - pX ≤ u) (hg2 : u < pX) (hus_ge : pX ≤ u + s)
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  have hex_cross : ∃ (d_u : Int) (j_w : Fin mY), StarCrossShift X Y d_u ∧ HitsGap mX mY pX d_u ∧
      (u : Int) = (j_w.val : Int) + d_u := by
    rcases huw with ⟨hst_u, _⟩ | ⟨hcol_u, _⟩
    · exact r1_gap_star_exists_cross hinv hpX_min hg1 hg2 (by omega) hst_u
    · have hu_reach : Reach2 X Y dstar (.inl ⟨u, by omega⟩) := by
        apply hinv.hreach (.inl ⟨u, by omega⟩)
        dsimp [pairAt]
        rcases hc with rfl | rfl | rfl | rfl
        · exact Or.inl hcol_u
        · exact Or.inr (Or.inl hcol_u)
        · exact Or.inr (Or.inr (Or.inl hcol_u))
        · exact Or.inr (Or.inr (Or.inr hcol_u))
      exact r1_gap_reach_exists_cross hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new hg1 hg2 hu_reach
  rcases hex_cross with ⟨d_u, j_w, hsc_du, _, hrel_u⟩
  have hj_w_lt : j_w.val < mY := j_w.isLt
  have hfc_du : FullMatchCross X Y d_u := hsc_du.1
  let delta' : Int := d_u + s - (pX : Int)
  refine Or.inr (Or.inr ⟨delta', ?_, u + s - pX, by omega, j_w.val, hj_w_lt, by dsimp [delta']; omega, ?_⟩)
  · intro i hi j hj hrel
    have hi'_lt : i + pX - s < mX := by omega
    have hrel' : (i + pX - s : Nat) - d_u = (j : Int) := by dsimp [delta'] at hrel; omega
    have h1 := hfc_du.2 (i + pX - s) hi'_lt j hj hrel'
    have h2 := hbx.2.2.1 (i + pX - s) (by omega)
    have hidx : (⟨i + pX - s + s, by omega⟩ : Fin mX) = ⟨i + pX, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    have h3 := hpX_fm i (by omega)
    dsimp [r1X', r4Y']
    rw [h3, ← h1]
    exact r4y_blockPair h2
  · have heqY : Y ⟨j_w.val, hj_w_lt⟩ = X ⟨u, by omega⟩ :=
      (hfc_du.2 u (by omega) j_w.val hj_w_lt (by omega)).symm
    have heqX : r1X' pX X ⟨u + s - pX, by omega⟩ = X ⟨u + s, hu⟩ := by
      dsimp [r1X', r4Y']
      have h := hpX_fm (u + s - pX) (by omega)
      have hidx : (⟨u + s - pX + pX, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h; exact h
    rw [heqX, heqY]
    rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r1_blocks1_X_non_both_gap {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hbx : Blocks1 X c s)
    (hnot_both : ¬ (∀ (u : Nat) (hu : u + s < mX),
      ((X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
       (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) →
      mX - pX ≤ u ∧ u + s < pX)) :
    Blocks2 (r1X' pX X) Y c := by
  have hs0 : 0 < s := hbx.1
  have hsmX : s < mX := hbx.2.1
  by_cases hs_ge : pX ≤ s
  · by_cases hseq : s = pX
    · exfalso
      subst hseq
      rcases hbx.2.2.2 with ⟨u, hu, huw⟩
      have hfm := hpX_fm u hu
      rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hfm, h1] at h2; cases h2
      · rw [← hfm, h1] at h2; cases h2
    · refine Or.inl ⟨s - pX, by omega, by omega, fun i hi => ?_, ?_⟩
      · dsimp [r1X', r4Y']
        have h1 := hbx.2.2.1 i (by omega)
        have h2 := hpX_fm (i + (s - pX)) (by omega)
        have hidx : (⟨i + (s - pX) + pX, by omega⟩ : Fin mX) = ⟨i + s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact h1
      · rcases hbx.2.2.2 with ⟨u, hu, huw⟩
        refine ⟨u, by omega, ?_⟩
        dsimp [r1X', r4Y']
        have h2 := hpX_fm (u + (s - pX)) (by omega)
        have hidx : (⟨u + (s - pX) + pX, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact huw
  · have hs_lt : s < pX := by omega
    by_cases hpre : ∃ (u : Nat) (hu : u + s < mX - pX),
        ((X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, by omega⟩ = .col c) ∨
         (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, by omega⟩ = .star))
    · rcases hpre with ⟨u, hu, huw⟩
      exact Or.inl ⟨s, hs0, by omega, fun i hi => hbx.2.2.1 i (by omega), u, hu, huw⟩
    · by_cases hsuf : ∃ (u : Nat) (hu1 : pX ≤ u) (hu2 : u + s < mX),
          ((X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu2⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu2⟩ = .star))
      · rcases hsuf with ⟨u, hu1, hu2, huw⟩
        have hmXp_pos : s < mX - pX := by omega
        refine Or.inl ⟨s, hs0, hmXp_pos, fun i hi => ?_, u - pX, by omega, ?_⟩
        · dsimp [r1X', r4Y']
          have h1 := hpX_fm i (by omega)
          have h2 := hpX_fm (i + s) (by omega)
          rw [h1, h2]
          have hidx : (⟨i + s + pX, by omega⟩ : Fin mX) = ⟨i + pX + s, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hbx.2.2.1 (i + pX) (by omega)
        · dsimp [r1X', r4Y']
          have h1 := hpX_fm (u - pX) (by omega)
          have h2 := hpX_fm (u - pX + s) (by omega)
          have hidx1 : (⟨u - pX + pX, by omega⟩ : Fin mX) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨u - pX + s + pX, by omega⟩ : Fin mX) = ⟨u + s, hu2⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at h1; rw [hidx2] at h2; rw [h1, h2]; exact huw
      · have hex_out : ∃ (u : Nat) (hu : u + s < mX),
            ((X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
             (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) ∧
            ¬ (mX - pX ≤ u ∧ u + s < pX) := by
          apply Classical.byContradiction
          intro hno
          apply hnot_both
          intro u hu huw
          apply Classical.byContradiction
          intro hnot
          exact hno ⟨u, hu, huw, hnot⟩
        rcases hex_out with ⟨u, hu, huw, hnot⟩
        by_cases hg_u : mX - pX ≤ u
        · have hu_lt : u < pX := Classical.byContradiction fun hge => hsuf ⟨u, by omega, hu, huw⟩
          have hus_ge : pX ≤ u + s := Classical.byContradiction fun hlt => hnot ⟨hg_u, by omega⟩
          exact r1_blocks1_X_gap_u hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new
            hc hs_lt hbx u hu hg_u hu_lt hus_ge huw
        · have hu_lt : u < mX - pX := by omega
          have hus_ge : mX - pX ≤ u + s := Classical.byContradiction fun hlt => hpre ⟨u, by omega, huw⟩
          by_cases hus_pX : pX ≤ u + s
          · refine Or.inl ⟨pX - s, by omega, by omega, fun i hi => ?_, u + s - pX, by omega, ?_⟩
            · dsimp [r1X', r4Y']
              have h1 := hpX_fm i (by omega)
              have h2 := hbx.2.2.1 (i + (pX - s)) (by omega)
              have hidx : (⟨i + (pX - s) + s, by omega⟩ : Fin mX) = ⟨i + pX, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; rw [h1]
              exact r4y_blockPair h2
            · dsimp [r1X', r4Y']
              have h1 := hpX_fm (u + s - pX) (by omega)
              have hidx1 : (⟨u + s - pX + pX, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨u + s - pX + (pX - s), by omega⟩ : Fin mX) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1] at h1; rw [h1, hidx2]
              rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inr ⟨h2', h1'⟩
              · exact Or.inl ⟨h2', h1'⟩
          · have huR_us_ge : pX ≤ (mX - 1 - (u + s)) + s := by omega
            have hinvR := rectTwoSidedInv_reverse hinv
            have hpX_fm_R : FullMatch1 X.reverse pX := fullMatch1_reverse_tm hpX_fm
            have hpX_min_R : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X.reverse p := fun p hp0 hplt hfm =>
              hpX_min p hp0 hplt (PWord.reverse_reverse X ▸ fullMatch1_reverse_tm hfm)
            have hXXR : StarXXShift X.reverse dstar pX := starXXShift_reverse hXX
            have hgap_uniq_R : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X.reverse Y.reverse d₁ →
                StarCrossShift X.reverse Y.reverse d₂ → HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ →
                ¬ SameRegion mX mY d₁ d₂ := by
              intro d₁ d₂ hd12 hsc1 hsc2 hg1 hg2 hsame
              have hsc1' := starCrossShift_reverse hsc1
              have hsc2' := starCrossShift_reverse hsc2
              rw [PWord.reverse_reverse, PWord.reverse_reverse] at hsc1' hsc2'
              have hg1' := (hitsGap_reverse_iff mX mY pX ((mX : Int) - mY - d₁)).mp
                (by have heq : (mX : Int) - mY - ((mX : Int) - mY - d₁) = d₁ := by omega
                    rw [heq]; exact hg1)
              have hg2' := (hitsGap_reverse_iff mX mY pX ((mX : Int) - mY - d₂)).mp
                (by have heq : (mX : Int) - mY - ((mX : Int) - mY - d₂) = d₂ := by omega
                    rw [heq]; exact hg2)
              have hsame' : SameRegion mX mY ((mX : Int) - mY - d₂) ((mX : Int) - mY - d₁) := by
                rcases hsame with ⟨h1, h2⟩ | ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
                · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
                · exact Or.inl ⟨by omega, by omega⟩
              exact hgap_uniq ((mX : Int) - mY - d₂) ((mX : Int) - mY - d₁)
                (by omega) hsc2' hsc1' hg2' hg1' hsame'
            have hnqR : ∀ v : VSlot (mX - pX) mY, pairAt (r1X' pX X.reverse) Y.reverse v ≠ .qmark := by
              intro v
              cases v with
              | inl i => exact hinvR.hnq (.inl ⟨i.val, by have := i.isLt; omega⟩)
              | inr j => exact hinvR.hnq (.inr j)
            have hbxR : Blocks1 X.reverse c s := blocks1_reverse hbx
            let uR : Nat := mX - 1 - (u + s)
            have huR : uR + s < mX := by dsimp [uR]; omega
            have huR1 : mX - pX ≤ uR := by dsimp [uR]; omega
            have huR2 : uR < pX := by dsimp [uR]; omega
            have huwR : (X.reverse ⟨uR, by omega⟩ = .star ∧ X.reverse ⟨uR + s, huR⟩ = .col c) ∨
                (X.reverse ⟨uR, by omega⟩ = .col c ∧ X.reverse ⟨uR + s, huR⟩ = .star) := by
              dsimp [PWord.reverse, uR]
              have hidx1 : (⟨mX - 1 - (mX - 1 - (u + s)), by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨mX - 1 - (mX - 1 - (u + s) + s), by omega⟩ : Fin mX) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1, hidx2]
              rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
            have hb2R := r1_blocks1_X_gap_u hinvR hmy hpX_pos hpX_le hpX_fm_R hpX_min_R hXXR hgap_uniq_R
              hmX' hnqR hc hs_lt hbxR uR huR huR1 huR2 huR_us_ge huwR
            have hb2 := blocks2_reverse hb2R
            rw [PWord.reverse_reverse, ← r1X'_reverse hpX_le hpX_fm, PWord.reverse_reverse] at hb2
            exact hb2

theorem r1_blocksCross_of_mid_d {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta d : Int}
    (hbc : BlocksCross X Y c delta) (hfc : FullMatchCross X Y d)
    (hd0 : 0 ≤ d) (hdM : d ≤ (mX : Int) - mY)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hxd_0 : 0 ≤ (x : Int) - d) (hxd_mY : (x : Int) - d < mY) :
    Blocks2 (r1X' pX X) Y c := by
  have htri : delta < d ∨ delta = d ∨ d < delta := by omega
  rcases htri with hlt | heq | hgt
  · let s : Nat := (d - delta).toNat
    have hs0 : 0 < s := by dsimp [s]; omega
    have hsmY : s < mY := by dsimp [s]; omega
    refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
    · let i : Nat := j + d.toNat
      have hi_lt : i < mX := by dsimp [i]; omega
      have h1 := hfc.2 i hi_lt j (by omega) (by dsimp [i]; omega)
      have h2 := hbc.1 i hi_lt (j + s) hj (by dsimp [i, s]; omega)
      exact r4y_blockPair_eqL h1.symm h2
    · let j0 : Nat := ((x : Int) - d).toNat
      have hj0s : j0 + s < mY := by dsimp [j0, s]; omega
      refine ⟨j0, hj0s, ?_⟩
      have h1 := hfc.2 x hx j0 (by omega) (by dsimp [j0]; omega)
      have hidx : (⟨j0 + s, hj0s⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [j0, s]; omega)
      rw [← h1, hidx]
      exact hw
  · subst heq
    have h1 := hfc.2 x hx y hy hrel
    rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1', h2'] at h1; cases h1
    · rw [h1', h2'] at h1; cases h1
  · let s : Nat := (delta - d).toNat
    have hs0 : 0 < s := by dsimp [s]; omega
    have hsmY : s < mY := by dsimp [s]; omega
    refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
    · let i : Nat := (j + s) + d.toNat
      have hi_lt : i < mX := by dsimp [i]; omega
      have h1 := hfc.2 i hi_lt (j + s) hj (by dsimp [i]; omega)
      have h2 := hbc.1 i hi_lt j (by omega) (by dsimp [i, s]; omega)
      exact r4y_blockPair_eqR h1.symm (r4y_blockPair h2)
    · have hys : y + s < mY := by dsimp [s]; omega
      refine ⟨y, hys, ?_⟩
      have h1 := hfc.2 x hx (y + s) hys (by dsimp [s]; omega)
      rw [← h1]
      rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inr ⟨h2', h1'⟩
      · exact Or.inl ⟨h2', h1'⟩

theorem r1_blocksCross_of_neg_d_nonneg_delta {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dL : Int}
    (hmy : mY ≤ mX) (hbc : BlocksCross X Y c delta) (hfc : FullMatchCross X Y dL)
    (hdL : dL < 0) (hdel0 : 0 ≤ delta)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hxd_mY : (x : Int) - dL < mY) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := (delta - dL).toNat
  have hs0 : 0 < s := by dsimp [s]; omega
  have hsmY : s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
  · let i : Nat := j + delta.toNat
    have hi_lt : i < mX := by dsimp [i, s] at hj ⊢; omega
    have h1 := hfc.2 i hi_lt (j + s) hj (by dsimp [i, s]; omega)
    have h2 := hbc.1 i hi_lt j (by omega) (by dsimp [i]; omega)
    exact r4y_blockPair_eqR h1.symm (r4y_blockPair h2)
  · have hys : y + s < mY := by dsimp [s]; omega
    refine ⟨y, hys, ?_⟩
    have h1 := hfc.2 x hx (y + s) hys (by dsimp [s]; omega)
    rw [← h1]
    rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

theorem r1_blocks2_reverse {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hb2R : Blocks2 (r1X' pX X.reverse) Y.reverse c) :
    Blocks2 (r1X' pX X) Y c := by
  have hb2 := blocks2_reverse hb2R
  rw [PWord.reverse_reverse, ← r1X'_reverse hpX_le hpX_fm, PWord.reverse_reverse] at hb2
  exact hb2

theorem r1_blocksCross_direct {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta : Int}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hbc : BlocksCross X Y c delta) :
    Blocks2 (r1X' pX X) Y c ∨
      (∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
        ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
         (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
        mX - pX ≤ x' ∧ x' < pX) := by
  by_cases hpre : ∃ (x : Nat) (hx : x < mX - pX) (y : Nat) (hy : y < mY),
      (x : Int) - delta = y ∧
      ((X ⟨x, by omega⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, by omega⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
  · rcases hpre with ⟨x, hx, y, hy, hrel, hw⟩
    refine Or.inl (Or.inr (Or.inr ⟨delta, fun x' hx' y' hy' hrel' => ?_,
      x, hx, y, hy, hrel, hw⟩))
    exact hbc.1 x' (by omega) y' hy' hrel'
  · by_cases hsuf : ∃ (x : Nat) (_ : pX ≤ x) (hx2 : x < mX) (y : Nat) (hy : y < mY),
        (x : Int) - delta = y ∧
        ((X ⟨x, hx2⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
         (X ⟨x, hx2⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    · rcases hsuf with ⟨x, hx1, hx2, y, hy, hrel, hw⟩
      refine Or.inl (Or.inr (Or.inr ⟨delta - (pX : Int), fun x' hx' y' hy' hrel' => ?_,
        x - pX, by omega, y, hy, by omega, ?_⟩))
      · dsimp [r1X', r4Y']
        rw [hpX_fm x' (by omega)]
        exact hbc.1 (x' + pX) (by omega) y' hy' (by omega)
      · dsimp [r1X', r4Y']
        have h1 := hpX_fm (x - pX) (by omega)
        have hidx : (⟨x - pX + pX, by omega⟩ : Fin mX) = ⟨x, hx2⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        rw [h1]
        exact hw
    · refine Or.inr fun x' hx' y' hy' hrel' hw' =>
        ⟨Classical.byContradiction fun hlt => hpre ⟨x', by omega, y', hy', hrel', hw'⟩,
         Classical.byContradiction fun hge => hsuf ⟨x', by omega, hx', y', hy', hrel', hw'⟩⟩

private theorem r1_exists_min_nat (P : Nat → Prop) :
    ∀ n : Nat, (∃ k : Nat, k ≤ n ∧ P k) → ∃ m : Nat, m ≤ n ∧ P m ∧ ∀ k : Nat, k < m → ¬ P k
  | 0, ⟨k, hk, hPk⟩ => by
    have h0 : k = 0 := by omega
    subst h0
    exact ⟨0, Nat.le_refl 0, hPk, fun _ h => by omega⟩
  | n + 1, ⟨k, hk, hPk⟩ => by
    by_cases hprev : ∃ k' : Nat, k' ≤ n ∧ P k'
    · rcases r1_exists_min_nat P n hprev with ⟨m, hm_le, hmP, hm_min⟩
      exact ⟨m, by omega, hmP, hm_min⟩
    · have hkn : k = n + 1 := Classical.byContradiction fun hne => hprev ⟨k, by omega, hPk⟩
      subst hkn
      exact ⟨n + 1, Nat.le_refl _, hPk, fun k' hk' => fun hPk' => hprev ⟨k', by omega, hPk'⟩⟩

private theorem r1_hnq_new {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {dstar pX : Nat}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hpX_le : pX ≤ mX) :
    ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark := by
  intro u
  cases u with
  | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
  | inr j => exact hinv.hnq (.inr j)

private theorem r1_gap_slot_exists_cross {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {u : Nat} (hg1 : mX - pX ≤ u) (hg2 : u < pX)
    (hx_sym : X ⟨u, by omega⟩ = .star ∨ X ⟨u, by omega⟩ = .col c) :
    ∃ (d : Int) (j : Fin mY), StarCrossShift X Y d ∧ HitsGap mX mY pX d ∧
      (u : Int) = (j.val : Int) + d := by
  rcases hx_sym with hst | hcol
  · exact r1_gap_star_exists_cross hinv hpX_min hg1 hg2 (by omega) hst
  · refine r1_gap_reach_exists_cross hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new hg1 hg2 ?_
    apply hinv.hreach (.inl ⟨u, by omega⟩)
    dsimp [pairAt]
    rw [hcol]
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private theorem r1_no_cross_between_dL_0 {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {dL : Int}
    (hmy : mY ≤ mX)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    {d : Int} (hd_gt : dL < d) (hd_neg : d < 0) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hXX with ⟨_, _, _, i_st, hi_st, hst⟩
  have hgap_L := hgap_dL.2
  have hi_lt : i_st < mX - pX := by omega
  let j_st : Nat := ((i_st : Int) - d).toNat
  have hj_lt : j_st < mY := by dsimp [j_st]; omega
  have hY_st : Y ⟨j_st, hj_lt⟩ = .star :=
    (hfc.2 i_st (by omega) j_st hj_lt (by dsimp [j_st]; omega)).symm.trans hst
  have hsc_d : StarCrossShift X Y d :=
    ⟨hfc, ⟨i_st, by omega⟩, ⟨j_st, hj_lt⟩, by dsimp [j_st]; omega, hst, hY_st⟩
  have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
  exact hgap_uniq dL d hd_gt hsc_dL hsc_d hgap_dL hgap_d (Or.inl ⟨hdL_neg, hd_neg⟩)

private theorem r1_blocksCross_of_nonneg_d_le_wit {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta d₂ : Int}
    (hmy : mY ≤ mX) (hbc : BlocksCross X Y c delta)
    (hdel_neg : delta < 0) (hd2_0 : 0 ≤ d₂) (hfc2 : FullMatchCross X Y d₂)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hd2_le : d₂ ≤ (x : Int)) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := (d₂ - delta).toNat
  have hs0 : 0 < s := by dsimp [s]; omega
  have hsmY : s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
  · let i : Nat := j + d₂.toNat
    have hi_lt : i < mX := by dsimp [i, s] at hj ⊢; omega
    have h1 := hfc2.2 i hi_lt j (by omega) (by dsimp [i]; omega)
    have h2 := hbc.1 i hi_lt (j + s) hj (by dsimp [i, s]; omega)
    exact r4y_blockPair_eqL h1.symm h2
  · let j₀ : Nat := x - d₂.toNat
    have hj0s : j₀ + s < mY := by dsimp [j₀, s]; omega
    refine ⟨j₀, hj0s, ?_⟩
    have h1 := hfc2.2 x hx j₀ (by omega) (by dsimp [j₀]; omega)
    have hidx : (⟨j₀ + s, hj0s⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [j₀, s]; omega)
    rw [← h1, hidx]
    exact hw

private abbrev R1BlockPair {q : Nat} (a b : Sym q) (c : Fin q) : Prop :=
  a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star))

private theorem r1_blocksCross_of_fmY_step {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo p : Nat}
    (_hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    {j_hi : Nat} (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_bnd : bound ≤ p) (hfmY : FullMatch1 Y p)
    (hp_wit : p ≤ j_lo ∨ j_hi + p < mY) :
    Blocks2 (r1X' pX X) Y c := by
  let s' : Nat := p + step
  have hs'_pos : 0 < s' := by dsimp [s']; omega
  have hs'_mY : s' < mY := by
    rcases hp_wit with h1 | h1 <;> dsimp [s'] <;> omega
  refine Or.inr (Or.inl ⟨s', hs'_pos, hs'_mY, fun j hj => ?_, ?_⟩)
  · have hjp_bnd : bound ≤ j + p := by omega
    have hjp_lt : (j + p) + step < mY := by dsimp [s'] at hj; omega
    have hbp := hall (j + p) hjp_bnd hjp_lt
    have h1 := hfmY j (by dsimp [s'] at hj; omega)
    have hidx : (⟨j + p + step, hjp_lt⟩ : Fin mY) = ⟨j + s', hj⟩ := Fin.ext (by dsimp [s']; omega)
    rw [hidx] at hbp
    exact r4y_blockPair_eqL h1 hbp
  · rcases hp_wit with hle | hlt
    · refine ⟨j_lo - p, by dsimp [s']; omega, ?_⟩
      have h1 := hfmY (j_lo - p) (by omega)
      have hidx1 : (⟨j_lo - p + p, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨j_lo - p + s', by dsimp [s']; omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
        Fin.ext (by dsimp [s']; omega)
      rw [hidx1] at h1
      rw [h1, hidx2]
      exact hwY
    · refine ⟨j_lo, by dsimp [s']; omega, ?_⟩
      have h1 := hfmY j_hi (by omega)
      have hidx1 : (⟨j_lo + s', by dsimp [s']; omega⟩ : Fin mY) = ⟨j_hi + p, by omega⟩ :=
        Fin.ext (by dsimp [s']; omega)
      rw [hidx1, ← h1]
      exact hwY

private theorem r1_period_of_prefix {mX q : Nat} {X : PWord mX q} {x t : Nat}
    (hx : x ≤ mX)
    (hper : ∀ (i : Nat) (_ : i + t < x), X ⟨i, by omega⟩ = X ⟨i + t, by omega⟩) :
    ∀ (m i : Nat) (_ : i + m * t < x), X ⟨i, by omega⟩ = X ⟨i + m * t, by omega⟩
  | 0, i, hi => by
    have hidx : (⟨i + 0 * t, by omega⟩ : Fin mX) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
  | m + 1, i, hi => by
    have hmul : (m + 1) * t = m * t + t := Nat.succ_mul m t
    have ih := r1_period_of_prefix hx hper m i (by omega)
    have h1 := hper (i + m * t) (by omega)
    have hidx : (⟨i + m * t + t, by omega⟩ : Fin mX) = ⟨i + (m + 1) * t, by omega⟩ :=
      Fin.ext (by dsimp; rw [hmul]; omega)
    rw [← hidx]
    exact ih.trans h1

private theorem r1_blocksCross_of_fmY_step_shift {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo p : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    {j_hi : Nat} (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hfmY : FullMatch1 Y p)
    (hp_len : p + step + bound ≤ mY) :
    Blocks2 (r1X' pX X) Y c := by
  have hY_mul := r1_period_of_prefix (x := mY) (X := Y) (t := p) (Nat.le_refl mY)
    (fun j hj => hfmY j hj)
  refine Or.inr (Or.inl ⟨step, hs_pos, by omega, fun j hj => ?_, j_lo, by omega, ?_⟩)
  · by_cases hjb : bound ≤ j
    · exact hall j hjb hj
    · have hex : ∃ m : Nat, bound ≤ j + m * p := ⟨bound, by
        have hbp : bound * 1 ≤ bound * p := Nat.mul_le_mul_left bound hp0
        rw [Nat.mul_one] at hbp
        omega⟩
      obtain ⟨m, hm_ge, hm_min⟩ := exists_min_nat hex
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hm_ge; omega
        | succ _ => omega
      have hprev : j + (m - 1) * p < bound := by
        exact Classical.byContradiction fun hge => by
          have := hm_min (m - 1) (by omega)
          omega
      have hsplit : m * p = (m - 1) * p + p := by rw [← Nat.succ_mul]; congr 1; omega
      have hjmp_lt : j + m * p + step < mY := by rw [hsplit]; omega
      have h1 := hY_mul m j (by omega)
      have h2 := hY_mul m (j + step) (by omega)
      have hidx2 : (⟨j + step + m * p, by omega⟩ : Fin mY) = ⟨j + m * p + step, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx2] at h2
      have hpair := hall (j + m * p) hm_ge (by omega)
      rw [h1, h2]
      exact hpair
  · have hidx_hi : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext hj_rel
    rw [hidx_hi]
    exact hwY

private theorem r1_blocksCross_of_fmY_two_p_sub_step {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo p : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    {j_hi : Nat} (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_bnd : bound + step ≤ p) (hfmY : FullMatch1 Y p)
    (hp_jhi : p ≤ j_hi) (hjl_p : j_lo + p < mY) :
    Blocks2 (r1X' pX X) Y c := by
  let s' : Nat := 2 * p - step
  have hs_le_p : step ≤ p := by omega
  have hs'_pos : 0 < s' := by dsimp [s']; omega
  have hs'_lt : s' < mY := by dsimp [s']; omega
  refine Or.inr (Or.inl ⟨s', hs'_pos, hs'_lt, fun j hj => ?_, j_hi - p, by dsimp [s']; omega, ?_⟩)
  · have h1 := hfmY j (by dsimp [s'] at hj; omega)
    have h2 := hfmY (j + p - step) (by dsimp [s'] at hj; omega)
    have hidx2 : (⟨j + p - step + p, by dsimp [s'] at hj; omega⟩ : Fin mY) = ⟨j + s', hj⟩ :=
      Fin.ext (by dsimp [s']; omega)
    rw [hidx2] at h2
    have hpair := hall (j + p - step) (by omega) (by dsimp [s'] at hj; omega)
    have hidxp : (⟨j + p - step + step, by dsimp [s'] at hj; omega⟩ : Fin mY) =
        ⟨j + p, by dsimp [s'] at hj; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxp] at hpair
    rw [h1, ← h2]
    exact ⟨hpair.2.1, hpair.1, by
      rcases hpair.2.2 with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr ⟨hsc.2, hsc.1⟩)
      · exact Or.inr (Or.inl ⟨hcs.2, hcs.1⟩)⟩
  · have h1 := hfmY (j_hi - p) (by omega)
    have hidx1 : (⟨j_hi - p + p, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hfmY j_lo hjl_p
    have hidx2 : (⟨j_hi - p + s', by dsimp [s']; omega⟩ : Fin mY) = ⟨j_lo + p, hjl_p⟩ :=
      Fin.ext (by dsimp [s']; omega)
    rw [hidx2, ← h2, h1]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

private theorem r1_blocksCross_of_lt_dL_lo {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo j_hi : Nat} {dL d₂ : Int}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hbnd_dL : (bound : Int) ≤ -dL) (hd2_lt : d₂ < dL) (hfc2 : FullMatchCross X Y d₂)
    (h0_i0 : 0 ≤ (j_lo : Int) + d₂) (hi0_lt : (j_lo : Int) + d₂ < (mX - pX : Int)) :
    Blocks2 (r1X' pX X) Y c := by
  let d' : Int := d₂ - (step : Int)
  let i₀ : Nat := ((j_lo : Int) + d₂).toNat
  have hi0_fin : i₀ < mX - pX := by dsimp [i₀]; omega
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hi0_fin, j_hi, hj_hi, ?_, ?_⟩)
  · let j' : Nat := j - step
    have hj'_lt : j' < mY := by dsimp [j', d'] at hrel ⊢; omega
    have hj'_b : bound ≤ j' := by dsimp [j', d'] at hrel ⊢; omega
    have h1 := hfc2.2 i (by omega) j' hj'_lt (by dsimp [j', d'] at hrel; omega)
    have hpair := hall j' hj'_b (by dsimp [j', d'] at hrel ⊢; omega)
    have hidx : (⟨j' + step, by dsimp [j', d'] at hrel ⊢; omega⟩ : Fin mY) = ⟨j, hj⟩ :=
      Fin.ext (by dsimp [j', d'] at hrel ⊢; omega)
    rw [hidx] at hpair
    change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
    rw [h1]
    exact hpair
  · dsimp [d', i₀]; omega
  · have h1 := hfc2.2 i₀ (by omega) j_lo (by omega) (by dsimp [i₀]; omega)
    change (X ⟨i₀, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (X ⟨i₀, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    rw [h1]
    exact hwY

private theorem r1_blocksCross_of_lt_dL_hi_direct {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL d₂ : Int}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (_hd2_lt : d₂ < dL) (hfc2 : FullMatchCross X Y d₂)
    (h0_i0 : 0 ≤ (j_hi : Int) + d₂) (hi0_lt : (j_hi : Int) + d₂ < (mX - pX : Int))
    (hmY_safe : ∀ i : Nat, i < mX - pX → ∀ j : Nat, j < mY → (i : Int) - (d₂ + step) = j → (i : Int) - d₂ < mY) :
    Blocks2 (r1X' pX X) Y c := by
  let d' : Int := d₂ + (step : Int)
  let i₀ : Nat := ((j_hi : Int) + d₂).toNat
  have hi0_fin : i₀ < mX - pX := by dsimp [i₀]; omega
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hi0_fin, j_lo, by omega, ?_, ?_⟩)
  · have hid2 : (i : Int) - d₂ < mY := hmY_safe i hi j hj hrel
    have hj_add : j + step < mY := by dsimp [d'] at hrel; omega
    have hj_b : bound ≤ j := by dsimp [d'] at hrel; omega
    have h1 := hfc2.2 i (by omega) (j + step) hj_add (by dsimp [d'] at hrel; omega)
    have hpair := hall j hj_b hj_add
    change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
    rw [h1]
    exact ⟨hpair.2.1, hpair.1, by
      rcases hpair.2.2 with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr ⟨hsc.2, hsc.1⟩)
      · exact Or.inr (Or.inl ⟨hcs.2, hcs.1⟩)⟩
  · dsimp [d', i₀]; omega
  · have h1 := hfc2.2 i₀ (by omega) j_hi hj_hi (by dsimp [i₀]; omega)
    change (X ⟨i₀, by omega⟩ = .star ∧ Y ⟨j_lo, by omega⟩ = .col c) ∨
           (X ⟨i₀, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    rw [h1]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

private theorem r1_min_step_back {x r l : Nat} (_hr : 0 < r) (hx : l ≤ x)
    (hm_ex : ∃ m : Nat, 1 ≤ m ∧ m * r ≤ x ∧ x - m * r < l) :
    ∃ m : Nat, 1 ≤ m ∧ m * r ≤ x ∧ x - m * r < l ∧ l ≤ x - (m - 1) * r ∧
      m * r = (m - 1) * r + r := by
  obtain ⟨m, ⟨hm1, hmr_le, hmr_lt⟩, hm_min⟩ :=
    exists_min_nat (P := fun m => 1 ≤ m ∧ m * r ≤ x ∧ x - m * r < l) hm_ex
  have hprev_ge : l ≤ x - (m - 1) * r := by
    by_cases hm_eq : m = 1
    · subst hm_eq; simpa using hx
    · have hm_ge2 : 2 ≤ m := by omega
      have hnot := mt (hm_min (m - 1)) (by omega)
      have hle' : (m - 1) * r ≤ x := by
        have := Nat.mul_le_mul_right r (show m - 1 ≤ m by omega)
        omega
      exact Classical.byContradiction fun hlt => hnot ⟨by omega, hle', by omega⟩
  have hsplit : m * r = (m - 1) * r + r := by rw [← Nat.succ_mul]; congr 1; omega
  exact ⟨m, hm1, hmr_le, hmr_lt, hprev_ge, hsplit⟩

private theorem r1_blocksCross_of_fmY_r_walk_case2 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hs_pos : 0 < step)
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjl_p : j_lo + p < mY)
    (hm_ex : ∃ m : Nat, 1 ≤ m ∧ m * (p - step) ≤ x ∧ x - m * (p - step) < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  have hr_pos : 0 < p - step := by omega
  obtain ⟨m, hm1, hmr_le, hmr_lt, hprev_ge, hmr_split⟩ := r1_min_step_back hr_pos hx_bnd hm_ex
  have hX_per : ∀ (i' : Nat) (_ : i' + (p - step) < x), X ⟨i', by omega⟩ = X ⟨i' + (p - step), by omega⟩ := by
    intro i' hir
    have h1 := hfcL.2 i' (by omega) (i' + bound) (by omega) (by rw [hbnd_dL]; omega)
    have h2 := hmin_pref (i' + (p - step)) hir
    have h3 := hfmY (i' + bound) (by omega)
    have hidx : (⟨i' + bound + p, by omega⟩ : Fin mY) =
        ⟨i' + (p - step) + bound + step, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h3
    exact h1.trans (h3.trans h2.symm)
  have hX_mul := r1_period_of_prefix (by omega) hX_per
  let d' : Int := dL - ((m * (p - step) : Nat) : Int)
  let i₀ : Nat := x - m * (p - step)
  have hi0_lt : i₀ < mX - pX := hmr_lt
  have hmr_1 : i₀ + (m - 1) * (p - step) = x - (p - step) := by dsimp [i₀]; omega
  have hi0_eq : X ⟨i₀, by omega⟩ = Y ⟨j_hi, hj_hi⟩ := by
    have hper := hX_mul (m - 1) i₀ (by rw [hmr_1]; omega)
    have hidx2 : (⟨i₀ + (m - 1) * (p - step), by omega⟩ : Fin mX) = ⟨x - (p - step), by omega⟩ :=
      Fin.ext hmr_1
    rw [hidx2] at hper
    have hc := hfcL.2 (x - (p - step)) (by omega) (j_hi - p) (by omega) (by rw [hbnd_dL]; omega)
    have hp := hfmY (j_hi - p) (by omega)
    have hidx1 : (⟨j_hi - p + p, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at hp
    exact hper.trans (hc.trans hp)
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hi0_lt, j_lo, by omega, ?_, ?_⟩)
  · have hj_eq : j = i + bound + m * (p - step) := by dsimp [d'] at hrel; omega
    by_cases hlt : i < i₀
    · have himr : i + m * (p - step) < x := by dsimp [i₀] at hlt; omega
      have hper := hX_mul m i himr
      have hc := hfcL.2 (i + m * (p - step)) (by omega) j hj (by rw [hbnd_dL]; omega)
      have hnq := hnqY ⟨j, hj⟩
      change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
      rw [hper, hc]
      exact ⟨hnq, hnq, Or.inl rfl⟩
    · have hieq_or : i = i₀ ∨ i₀ < i := by omega
      rcases hieq_or with rfl | hgt
      · have hj_lo' : j = j_lo := by dsimp [i₀] at hj_eq; omega
        have hidxj : (⟨j, hj⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext hj_lo'
        change R1BlockPair (X ⟨i₀, by omega⟩) (Y ⟨j, hj⟩) c
        rw [hi0_eq, hidxj]
        refine ⟨hnqY ⟨j_hi, hj_hi⟩, hnqY ⟨j_lo, by omega⟩, ?_⟩
        rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · exact Or.inr (Or.inr ⟨hhi, hlo⟩)
        · exact Or.inr (Or.inl ⟨hhi, hlo⟩)
      · have himr1 : i + (m - 1) * (p - step) < x := by dsimp [i₀] at hgt; omega
        have hj_step : j + step < mY := by omega
        have hpair := hall j (by omega) hj_step
        have hp := hfmY (i + (m - 1) * (p - step) + bound) (by omega)
        have hidxp : (⟨i + (m - 1) * (p - step) + bound + p, by omega⟩ : Fin mY) =
            ⟨j + step, hj_step⟩ := Fin.ext (by dsimp; omega)
        rw [hidxp] at hp
        have hc := hfcL.2 (i + (m - 1) * (p - step)) (by omega)
          (i + (m - 1) * (p - step) + bound) (by omega) (by rw [hbnd_dL]; omega)
        have hper := hX_mul (m - 1) i himr1
        change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
        rw [hper, hc, hp]
        exact ⟨hpair.2.1, hpair.1, by
          rcases hpair.2.2 with heq | hsc | hcs
          · exact Or.inl heq.symm
          · exact Or.inr (Or.inr ⟨hsc.2, hsc.1⟩)
          · exact Or.inr (Or.inl ⟨hcs.2, hcs.1⟩)⟩
  · dsimp [d', i₀]; omega
  · change (X ⟨i₀, by omega⟩ = .star ∧ Y ⟨j_lo, by omega⟩ = .col c) ∨
           (X ⟨i₀, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    rw [hi0_eq]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

private theorem r1_c2_xp_ge_pX_absurd {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_lt : p < step) (hfmY : FullMatch1 Y p) (hjl_p : j_lo + p < mY)
    (hxp : pX ≤ x + p) : False := by
  have hp_lt_pX : p < pX := by omega
  have h1 : Y ⟨j_lo, by omega⟩ = Y ⟨j_lo + p, hjl_p⟩ := hfmY j_lo hjl_p
  have h2 : Y ⟨j_lo + p, hjl_p⟩ = X ⟨x + p, by omega⟩ :=
    (hfcL.2 (x + p) (by omega) (j_lo + p) hjl_p (by rw [hbnd_dL]; omega)).symm
  have h3 : X ⟨x + p, by omega⟩ = X ⟨x + p - pX, by omega⟩ := by
    have h := hpX_fm (x + p - pX) (by omega)
    have hidx : (⟨x + p - pX + pX, by omega⟩ : Fin mX) = ⟨x + p, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact h.symm
  have h4 : X ⟨x + p - pX, by omega⟩ = Y ⟨(x + p - pX) + bound + step, by omega⟩ :=
    hmin_pref (x + p - pX) (by omega)
  have h5 : Y ⟨(x + p - pX) + bound + step, by omega⟩ = Y ⟨x + step + bound - pX, by omega⟩ := by
    have h := hfmY (x + step + bound - pX) (by omega)
    have hidx : (⟨x + step + bound - pX + p, by omega⟩ : Fin mY) =
        ⟨(x + p - pX) + bound + step, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact h.symm
  have h6 : Y ⟨x + step + bound - pX, by omega⟩ = X ⟨x + step - pX, by omega⟩ :=
    (hfcL.2 (x + step - pX) (by omega) (x + step + bound - pX) (by omega)
      (by rw [hbnd_dL]; omega)).symm
  have h7 : X ⟨x + step - pX, by omega⟩ = X ⟨x + step, by omega⟩ := by
    have h := hpX_fm (x + step - pX) (by omega)
    have hidx : (⟨x + step - pX + pX, by omega⟩ : Fin mX) = ⟨x + step, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact h
  have h8 : X ⟨x + step, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
    hfcL.2 (x + step) (by omega) j_hi hj_hi (by rw [hbnd_dL]; omega)
  have heq : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
    h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))
  rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · rw [hlo, hhi] at heq; cases heq
  · rw [hlo, hhi] at heq; cases heq

private theorem r1_blocksCross_of_d2p_m1_case2 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL delta d₂ : Int}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int))
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hd2_0 : 0 < d₂) (hd2_le_pX : d₂ ≤ (pX : Int))
    (hfc2 : FullMatchCross X Y d₂) (hd2p_lt : d₂ - (pX : Int) < dL)
    (ht_le : (dL - (d₂ - (pX : Int))).toNat ≤ x)
    (ht_lt : x - (dL - (d₂ - (pX : Int))).toNat < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  let t : Nat := (dL - (d₂ - (pX : Int))).toNat
  let i₀ : Nat := x - t
  let d' : Int := delta - (t : Int)
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, ht_lt, j_hi, hj_hi, by dsimp [i₀, d']; omega, ?_⟩)
  · let j' : Nat := i + pX - d₂.toNat
    have hj'_lt : j' + step < mY := by dsimp [j', d', t] at hrel ⊢; omega
    have hj'_b : bound ≤ j' := by dsimp [j', t] at *; omega
    have hpair := hall j' hj'_b hj'_lt
    have hidx : (⟨j' + step, hj'_lt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext (by dsimp [j', d', t] at hrel ⊢; omega)
    rw [hidx] at hpair
    have hX : r1X' pX X ⟨i, hi⟩ = X ⟨i + pX, by omega⟩ := hpX_fm i (by omega)
    have hXY : X ⟨i + pX, by omega⟩ = Y ⟨j', by omega⟩ :=
      hfc2.2 (i + pX) (by omega) j' (by omega) (by dsimp [j']; omega)
    rw [hX, hXY]
    exact hpair
  · have hX : r1X' pX X ⟨i₀, ht_lt⟩ = X ⟨i₀ + pX, by omega⟩ := hpX_fm i₀ (by omega)
    have hXY : X ⟨i₀ + pX, by omega⟩ = Y ⟨j_lo, by omega⟩ :=
      hfc2.2 (i₀ + pX) (by omega) j_lo (by omega) (by dsimp [i₀, t]; omega)
    rw [hX, hXY]
    exact hwY

private theorem r1_fullMatchEdge_symm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : FullMatchEdge X Y u v) : FullMatchEdge X Y v u := by
  rcases h with ⟨i₁, i₂, p, hp, hfm, heq, h1 | h1⟩ |
    ⟨j₁, j₂, p, hp, hfm, heq, h1 | h1⟩ |
    ⟨i, j, d, hfc, hrel, h1 | h1⟩
  · exact Or.inl ⟨i₁, i₂, p, hp, hfm, heq, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact Or.inl ⟨i₁, i₂, p, hp, hfm, heq, Or.inl ⟨h1.2, h1.1⟩⟩
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp, hfm, heq, Or.inr ⟨h1.2, h1.1⟩⟩)
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp, hfm, heq, Or.inl ⟨h1.2, h1.1⟩⟩)
  · exact Or.inr (Or.inr ⟨i, j, d, hfc, hrel, Or.inr ⟨h1.2, h1.1⟩⟩)
  · exact Or.inr (Or.inr ⟨i, j, d, hfc, hrel, Or.inl ⟨h1.2, h1.1⟩⟩)

private theorem r1_starConn_snd {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : StarConn X Y u v) : pairAt X Y v = .star := by
  induction h with
  | refl hu => exact hu
  | step _ _ hw _ => exact hw

private theorem r1_blocks1_Y_two_step {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo j_hi p : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_eq : p = 2 * step) (hbnd_le : bound ≤ step) (hp_len : p + bound ≤ mY)
    (hfmY : FullMatch1 Y p) :
    Blocks2 (r1X' pX X) Y c := by
  have hs_lt : step < mY := by omega
  refine Or.inr (Or.inl ⟨step, hs_pos, hs_lt, fun j hj => ?_, j_lo, by omega, ?_⟩)
  · by_cases hjb : bound ≤ j
    · exact hall j hjb hj
    · have hj_bnd : j < bound := by omega
      have hj_p : j + p < mY := by omega
      have hper := hfmY j hj_p
      have hpair := hall (j + step) (by omega) (by omega)
      have hidx : (⟨j + step + step, by omega⟩ : Fin mY) = ⟨j + p, hj_p⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, ← hper] at hpair
      refine ⟨hpair.2.1, hpair.1, ?_⟩
      rcases hpair.2.2 with heq | ⟨hs, hc⟩ | ⟨hc, hs⟩
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr ⟨hc, hs⟩)
      · exact Or.inr (Or.inl ⟨hs, hc⟩)
  · have hidx : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hwY

private theorem r1_hno_k_fmY_safe_c2 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hs_pos : 0 < step)
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX) (hmy : mY ≤ mX)
    (hpX_fm : FullMatch1 X pX)
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hfmY : FullMatch1 Y p)
    (hclose : p ∣ step ∨
      (bound ≤ p ∧ (p ≤ j_lo ∨ j_hi + p < mY)) ∨
      (p + step + bound ≤ mY) ∨
      (p = 2 * step ∧ bound ≤ step ∧ p + bound ≤ mY) ∨
      (bound + step ≤ p ∧ p ≤ j_hi ∧ j_lo + p < mY) ∨
      (step < p ∧ j_lo + p < mY ∧ ∃ m : Nat, 1 ≤ m ∧ m * (p - step) ≤ x ∧ x - m * (p - step) < mX - pX) ∨
      (p < step ∧ j_lo + p < mY ∧ pX ≤ x + p)) :
    Blocks2 (r1X' pX X) Y c := by
  rcases hclose with hdvd | ⟨hbp, hpw⟩ | hlen | ⟨h2s, hbs, hpb⟩ | ⟨hbs, hpj, hjlp⟩ | ⟨hsp, hjlp, hmex⟩ | ⟨hps, hjlp, hxp⟩
  · have hstep := fullMatch1_of_dvd hfmY hdvd j_lo (by omega)
    have hidx : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at hstep <;> cases hstep
  · exact r1_blocksCross_of_fmY_step hs_pos hall hj_hi hj_rel hwY hbp hfmY hpw
  · exact r1_blocksCross_of_fmY_step_shift hs_pos hall hj_hi hj_rel hwY hp0 hfmY hlen
  · exact r1_blocks1_Y_two_step hs_pos hall hj_hi hj_rel hwY h2s hbs hpb hfmY
  · exact r1_blocksCross_of_fmY_two_p_sub_step hs_pos hall hj_hi hj_rel hwY hbs hfmY hpj hjlp
  · exact r1_blocksCross_of_fmY_r_walk_case2 hs_pos hnqY hall hj_hi hjlo_eq hj_rel hx_bnd hx_pX hpX_le
      hbnd_dL hfcL hmin_pref hwY hsp hfmY hjlp hmex
  · exact False.elim (r1_c2_xp_ge_pX_absurd hmy hpX_le hpX_fm hbnd_pos hbnd_dL hfcL hx_bnd hx_pX
      hj_hi hjlo_eq hj_rel hmin_pref hwY hps hfmY hjlp hxp)

private theorem r1_hno_k_c2_dgt_ge_pX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL delta d₂ : Int}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int))
    (hbnd_pos : 1 ≤ bound) (hx_ge : mX - pX ≤ x) (_hx_pX : x < pX)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hd2_0 : 0 < d₂) (hfc2 : FullMatchCross X Y d₂)
    (hge_pX : (pX : Int) ≤ (j_lo : Int) + d₂) (hlt_mX : (j_lo : Int) + d₂ < (mX : Int)) :
    Blocks2 (r1X' pX X) Y c := by
  have hd2_le_pX : d₂ ≤ (pX : Int) := by omega
  have hd2p_lt : d₂ - (pX : Int) < dL := by rw [hbnd_dL]; omega
  have ht_le : (dL - (d₂ - (pX : Int))).toNat ≤ x := by rw [hbnd_dL]; omega
  have ht_lt : x - (dL - (d₂ - (pX : Int))).toNat < mX - pX := by rw [hbnd_dL]; omega
  exact r1_blocksCross_of_d2p_m1_case2 hall hj_hi hjlo_eq hj_rel hstep_def hbnd_dL
    hpX_le hpX_fm hwY hd2_0 hd2_le_pX hfc2 hd2p_lt ht_le ht_lt

private theorem r1_hno_k_gap_star_no_lt_dL {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {dL d : Int}
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hd_lt : d < dL) (hfc : FullMatchCross X Y d)
    {i : Nat} (hi_ge : mX - pX ≤ i) (hi_lt : i < pX) (hi_mX : i < mX)
    {j : Nat} (hj_mY : j < mY) (hrel : (i : Int) = (j : Int) + d)
    (hXi : X ⟨i, hi_mX⟩ = .star) (hYj : Y ⟨j, hj_mY⟩ = .star) : False := by
  have hsc_d : StarCrossShift X Y d := ⟨hfc, ⟨i, hi_mX⟩, ⟨j, hj_mY⟩, hrel, hXi, hYj⟩
  have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
  have hsame : SameRegion mX mY d dL := Or.inl ⟨by omega, hdL_neg⟩
  exact hgap_uniq d dL hd_lt hsc_d hsc_dL hgap_d hgap_dL hsame

private theorem r1BlockPair_symm {q : Nat} {a b : Sym q} {c : Fin q}
    (h : R1BlockPair a b c) : R1BlockPair b a c := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with heq | ⟨hs, hc⟩ | ⟨hc, hs⟩
  · exact Or.inl heq.symm
  · exact Or.inr (Or.inr ⟨hc, hs⟩)
  · exact Or.inr (Or.inl ⟨hs, hc⟩)

private theorem r1_hno_k_b2_d_x_and_p_blocks1 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL d : Int}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (_hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX) (hmy : mY ≤ mX)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (_hp0 : 0 < p) (hfmY : FullMatch1 Y p) (hp_jhi : p ≤ j_hi) (hsub_le : j_hi - p ≤ x)
    (hjlo_lt_p : j_lo < p) (_hmY_le_jlp : mY ≤ j_lo + p)
    (hfc : FullMatchCross X Y d) (hd_lt : d < dL)
    (hxd_lt : (x : Int) - d < mY) (hjhi_d : (j_hi : Int) + d < 0) :
    Blocks2 (r1X' pX X) Y c := by
  let j_s : Nat := j_hi - p
  let j_new : Nat := ((x : Int) - d).toNat
  let s : Nat := j_new - j_s
  have hbp : bound + step ≤ p := by omega
  have hs_pos : 0 < s := by dsimp [s, j_new, j_s]; omega
  have hs_lt : s < mY := by dsimp [s, j_new, j_s]; omega
  have hY_js : Y ⟨j_s, by dsimp [j_s]; omega⟩ = .star := by
    have h := hfmY j_s (by dsimp [j_s]; omega)
    have hidx : (⟨j_s + p, by dsimp [j_s]; omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp [j_s]; omega)
    rw [hidx] at h
    rw [h, hwY.2]
  have hY_end : Y ⟨j_s + s, by dsimp [s, j_new, j_s]; omega⟩ = .col c := by
    have hj_eq : j_s + s = j_new := by dsimp [s, j_new, j_s]; omega
    have h1 := hfc.2 x (by omega) (j_s + s) (by dsimp [s, j_new, j_s]; omega)
      (by dsimp [s, j_new, j_s]; omega)
    have h2 := hfcL.2 x (by omega) j_lo (by omega) (by rw [hbnd_dL]; omega)
    rw [← h1, h2, hwY.1]
  refine Or.inr (Or.inl ⟨s, hs_pos, hs_lt, fun j hj => ?_, j_s, by dsimp [s, j_new, j_s] at *; omega, ?_⟩)
  · by_cases hj_eq : j = j_s
    · subst hj_eq
      exact ⟨hnqY ⟨j_s, by dsimp [j_s]; omega⟩, hnqY ⟨j_s + s, hj⟩, Or.inr (Or.inl ⟨hY_js, hY_end⟩)⟩
    · by_cases hj_lt_js : j < j_s
      · have hj_p_lt : j + p < mY := by dsimp [j_s] at hj_lt_js; omega
        have h1 : Y ⟨j, by omega⟩ = Y ⟨j + p, hj_p_lt⟩ := hfmY j hj_p_lt
        let x' : Nat := j + p - bound - step
        have hx'_lt : x' < x := by dsimp [x', j_s] at hj_lt_js ⊢; omega
        have h2 : Y ⟨j + p, hj_p_lt⟩ = X ⟨x', by omega⟩ := by
          have h := hmin_pref x' hx'_lt
          have hidx : (⟨x' + bound + step, by omega⟩ : Fin mY) = ⟨j + p, hj_p_lt⟩ :=
            Fin.ext (by dsimp [x']; omega)
          rw [hidx] at h
          exact h.symm
        have h3 : X ⟨x', by omega⟩ = Y ⟨j + s, hj⟩ :=
          hfc.2 x' (by omega) (j + s) hj (by dsimp [x', s, j_new, j_s]; omega)
        exact ⟨hnqY ⟨j, by omega⟩, hnqY ⟨j + s, hj⟩, Or.inl (h1.trans (h2.trans h3))⟩
      · let k : Nat := j - j_s
        have hk_pos : 1 ≤ k := by dsimp [k]; omega
        have hjp_lt : j + p < mY := by dsimp [s, j_new, j_s] at hj ⊢; omega
        have h1 : Y ⟨j, by omega⟩ = Y ⟨j + p, hjp_lt⟩ := hfmY j hjp_lt
        have hj_lo_k : j_lo + k + step < mY := by dsimp [k, s, j_new, j_s] at hj ⊢; omega
        have hj_hi_k : j + p = j_lo + k + step := by dsimp [k, j_s]; omega
        have h2 : X ⟨x + k, by dsimp [k, s, j_new, j_s] at hj ⊢; omega⟩ = Y ⟨j + s, hj⟩ :=
          hfc.2 (x + k) (by dsimp [k, s, j_new, j_s] at hj ⊢; omega) (j + s) hj
            (by dsimp [k, s, j_new, j_s]; omega)
        have h3 : X ⟨x + k, by dsimp [k, s, j_new, j_s] at hj ⊢; omega⟩ =
            Y ⟨j_lo + k, by omega⟩ :=
          hfcL.2 (x + k) (by dsimp [k, s, j_new, j_s] at hj ⊢; omega) (j_lo + k) (by omega)
            (by rw [hbnd_dL]; omega)
        have hbp := hall (j_lo + k) (by omega) hj_lo_k
        have hidx1 : (⟨j_lo + k + step, hj_lo_k⟩ : Fin mY) = ⟨j + p, hjp_lt⟩ :=
          Fin.ext hj_hi_k.symm
        rw [hidx1, ← h1] at hbp
        rw [← h3, h2] at hbp
        exact r1BlockPair_symm hbp
  · exact Or.inl ⟨hY_js, hY_end⟩

private theorem r1_fullMatchEdge_pairAt_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (he : FullMatchEdge X Y u v) : pairAt X Y u = pairAt X Y v := by
  rcases he with ⟨i₁, i₂, p, _, hfm, heq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨j₁, j₂, p, _, hfm, heq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨i, j, d, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h := hfm i₁.val (by omega)
    have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext heq.symm
    rw [hidx] at h; exact h
  · have h := hfm i₁.val (by omega)
    have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext heq.symm
    rw [hidx] at h; exact h.symm
  · have h := hfm j₁.val (by omega)
    have hidx : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂ := Fin.ext heq.symm
    rw [hidx] at h; exact h
  · have h := hfm j₁.val (by omega)
    have hidx : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂ := Fin.ext heq.symm
    rw [hidx] at h; exact h.symm
  · exact hfc.2 i.val i.isLt j.val j.isLt hrel
  · exact (hfc.2 i.val i.isLt j.val j.isLt hrel).symm

private inductive R1EdgePath {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (P : VSlot mX mY → Prop) (u : VSlot mX mY) : VSlot mX mY → Prop where
  | refl : P u → R1EdgePath X Y P u u
  | step {v w : VSlot mX mY} : R1EdgePath X Y P u v → FullMatchEdge X Y v w →
      P w → R1EdgePath X Y P u w

private theorem r1_edgePath_trans {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {P : VSlot mX mY → Prop} {u v w : VSlot mX mY}
    (huv : R1EdgePath X Y P u v) (hvw : R1EdgePath X Y P v w) :
    R1EdgePath X Y P u w := by
  induction hvw with
  | refl _ => exact huv
  | step _ he hw ih => exact R1EdgePath.step ih he hw

private theorem r1_edgePath_start {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {P : VSlot mX mY → Prop} {u v : VSlot mX mY} (hp : R1EdgePath X Y P u v) : P u := by
  induction hp with
  | refl h => exact h
  | step _ _ _ ih => exact ih

private theorem r1_edgePath_prepend {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {P : VSlot mX mY → Prop} {u v w : VSlot mX mY}
    (hu : P u) (he : FullMatchEdge X Y u v) (hvw : R1EdgePath X Y P v w) :
    R1EdgePath X Y P u w :=
  r1_edgePath_trans (R1EdgePath.step (R1EdgePath.refl hu) he (r1_edgePath_start hvw)) hvw

private theorem r1_reach2_exit_edge {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {w : VSlot mX mY} (hr : Reach2 X Y dstar w)
    (Q : VSlot mX mY → Prop) (hQ_no_sh : ∀ z : VSlot mX mY, Q z → dstar < vslotDist2 mX mY z)
    (hQw : Q w) :
    ∃ v w' : VSlot mX mY, R1EdgePath X Y Q w v ∧ FullMatchEdge X Y v w' ∧ ¬ Q w' ∧
      pairAt X Y v = pairAt X Y w := by
  induction hr with
  | shell u _ hle =>
    have hgt := hQ_no_sh u hQw
    omega
  | step u v _ he _ ih =>
    have hpeq : pairAt X Y u = pairAt X Y v := r1_fullMatchEdge_pairAt_eq he
    by_cases hQu : Q u
    · obtain ⟨v₀, w₀, hpath, he₀, hnotQ, hpa⟩ := ih hQu
      refine ⟨v₀, w₀, r1_edgePath_prepend hQw (r1_fullMatchEdge_symm he) hpath, he₀, hnotQ, ?_⟩
      rw [hpa, hpeq]
    · exact ⟨v, u, R1EdgePath.refl hQw, r1_fullMatchEdge_symm he, hQu, rfl⟩

private theorem r1_edgePath_end {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {P : VSlot mX mY → Prop} {u v : VSlot mX mY} (hp : R1EdgePath X Y P u v) : P v := by
  cases hp with
  | refl h => exact h
  | step _ _ h => exact h

private theorem r1_starConn_exit_edge {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u₀ t : VSlot mX mY} (hsc : StarConn X Y u₀ t)
    (Q : VSlot mX mY → Prop) (hQu0 : Q u₀) (hnotQt : ¬ Q t) :
    ∃ v w' : VSlot mX mY, R1EdgePath X Y Q u₀ v ∧ FullMatchEdge X Y v w' ∧ ¬ Q w' ∧
      pairAt X Y v = .star ∧ pairAt X Y w' = .star := by
  have haux : ∀ {b : VSlot mX mY}, StarConn X Y u₀ b →
      R1EdgePath X Y Q u₀ b ∨
      ∃ v w' : VSlot mX mY, R1EdgePath X Y Q u₀ v ∧ FullMatchEdge X Y v w' ∧ ¬ Q w' ∧
        pairAt X Y v = .star ∧ pairAt X Y w' = .star := by
    intro b hb
    induction hb with
    | refl => exact Or.inl (R1EdgePath.refl hQu0)
    | step h1 he hw ih =>
      rename_i v w
      rcases ih with hp | ⟨v₀, w₀, hp, he₀, hnq, hv₀, hw₀⟩
      · by_cases hQw : Q w
        · exact Or.inl (R1EdgePath.step hp he hQw)
        · exact Or.inr ⟨v, w, hp, he, hQw, r1_starConn_snd h1, hw⟩
      · exact Or.inr ⟨v₀, w₀, hp, he₀, hnq, hv₀, hw₀⟩
  rcases haux hsc with hp | ans
  · exact absurd (r1_edgePath_end hp) hnotQt
  · exact ans

private theorem r1_hno_k_b2_d_hi_gt_bc {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi i₀ : Nat} {d : Int}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hi0_lt : i₀ < mX - pX) (_hd_pos : 0 < d) (hfc : FullMatchCross X Y d)
    (hjd : (j_hi : Int) + d = (i₀ : Int) + pX)
    (hsafe : ∀ (i : Nat) (_hi : i < mX - pX), (j_hi : Nat) + i - i₀ < mY) :
    Blocks2 (r1X' pX X) Y c := by
  let d' : Int := (i₀ : Int) - j_lo
  have hX_i0 : r1X' pX X ⟨i₀, hi0_lt⟩ = .star := by
    have hXp := hpX_fm i₀ (by omega)
    have hXY := hfc.2 (i₀ + pX) (by omega) j_hi hj_hi (by omega)
    change X ⟨i₀, by omega⟩ = .star
    rw [hXp, hXY, hwY.2]
  refine Or.inr (Or.inr ⟨d', fun i hi jj hjj hrel => ?_, i₀, hi0_lt, j_lo, by omega, by dsimp [d']; omega, Or.inl ⟨hX_i0, hwY.1⟩⟩)
  have hi0_lt_x : i₀ < x := by omega
  have hjj_eq : jj = j_lo + i - i₀ := by dsimp [d'] at hrel; omega
  have hjb : bound ≤ jj := by omega
  have hj_add : jj + step < mY := by
    have := hsafe i hi
    omega
  have hpair := hall jj hjb hj_add
  have hXp : r1X' pX X ⟨i, hi⟩ = X ⟨i + pX, by omega⟩ := hpX_fm i (by omega)
  have hXY : X ⟨i + pX, by omega⟩ = Y ⟨jj + step, hj_add⟩ :=
    hfc.2 (i + pX) (by omega) (jj + step) hj_add (by omega)
  rw [hXp, hXY]
  refine ⟨hpair.2.1, hpair.1, ?_⟩
  rcases hpair.2.2 with heq | ⟨hs, hc⟩ | ⟨hc, hs⟩
  · exact Or.inl heq.symm
  · exact Or.inr (Or.inr ⟨hc, hs⟩)
  · exact Or.inr (Or.inl ⟨hs, hc⟩)

private theorem r1_hno_k_b2_d_x_jhi_neg {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL d : Int}
    (hs_pos : 0 < step) (hmy : mY ≤ mX)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hbnd_dL : dL = -(bound : Int))
    (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hy_st : Y ⟨j_hi, hj_hi⟩ = .star)
    (hd_lt : d < dL) (hfc : FullMatchCross X Y d) (hxd_lt : (x : Int) - d < mY)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    (j_hi : Int) + d < 0 := by
  by_cases hneg : (j_hi : Int) + d < 0
  · exact hneg
  · have h0 : 0 ≤ (j_hi : Int) + d := by omega
    by_cases hge_pX : (pX : Int) ≤ (j_hi : Int) + d
    · let r := (dL - d).toNat
      have hr_pos : 0 < r := by dsimp [r]; omega
      have hr_eq : (r : Int) = dL - d := by dsimp [r]; omega
      have h_bstep_lt : bound + step < pX := by omega
      have hr_lt_x : r < x := by omega
      have hper_q : ∀ (j k : Nat) (_ : bound ≤ j) (hk : j + k * r < mY),
          Y ⟨j, by omega⟩ = Y ⟨j + k * r, hk⟩ := by
        intro j k hjb hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hmul : (k + 1) * r = k * r + r := Nat.succ_mul k r
          have hk' : j + k * r + r < mY := by rw [hmul] at hk; omega
          have hjk : j + k * r < mY := by omega
          have h1 := ih hjk
          have hX1 : Y ⟨j + k * r, hjk⟩ = X ⟨j + k * r - bound, by omega⟩ :=
            (hfcL.2 (j + k * r - bound) (by omega) (j + k * r) hjk (by rw [hbnd_dL]; omega)).symm
          have hX2 : X ⟨j + k * r - bound, by omega⟩ = Y ⟨j + k * r + r, hk'⟩ :=
            hfc.2 (j + k * r - bound) (by omega) (j + k * r + r) hk' (by omega)
          have hidx : (⟨j + (k + 1) * r, hk⟩ : Fin mY) = ⟨j + k * r + r, hk'⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          exact h1.trans (hX1.trans hX2)
      let k := x / r
      let u := x % r
      have hcomm : k * r = r * k := Nat.mul_comm k r
      have hdiv : x = k * r + u := by
        have := Nat.div_add_mod x r
        change r * k + u = x at this
        omega
      have hu_lt_r : u < r := Nat.mod_lt x hr_pos
      have hu_lt_x : u < x := by omega
      have hY_lo_eq : Y ⟨j_lo, by omega⟩ = Y ⟨u + bound, by omega⟩ := by
        have h := hper_q (u + bound) k (by omega) (by omega)
        have hidx : (⟨u + bound + k * r, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h
        exact h.symm
      have hY_hi_eq : Y ⟨j_hi, hj_hi⟩ = Y ⟨u + bound + step, by omega⟩ := by
        have h := hper_q (u + bound + step) k (by omega) (by omega)
        have hidx : (⟨u + bound + step + k * r, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h
        exact h.symm
      have hXu : Y ⟨u + bound, by omega⟩ = X ⟨u, by omega⟩ :=
        (hfcL.2 u (by omega) (u + bound) (by omega) (by rw [hbnd_dL]; omega)).symm
      have hmp := hmin_pref u hu_lt_x
      have heq_lohi : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
        hY_lo_eq.trans (hXu.trans (hmp.trans hY_hi_eq.symm))
      rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at heq_lohi <;> cases heq_lohi
    · by_cases hgap : mX - pX ≤ ((j_hi : Int) + d).toNat
      · have hi_lt : ((j_hi : Int) + d).toNat < pX := by omega
        have hi_mX : ((j_hi : Int) + d).toNat < mX := by omega
        have hX_st : X ⟨((j_hi : Int) + d).toNat, hi_mX⟩ = .star := by
          have h := hfc.2 ((j_hi : Int) + d).toNat hi_mX j_hi hj_hi (by omega)
          rw [h, hy_st]
        exact False.elim (r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
          hgap hi_lt hi_mX hj_hi (by omega) hX_st hy_st)
      · have hlt : (j_hi : Int) + d < (mX - pX : Int) := by omega
        have hsafe : ∀ i : Nat, i < mX - pX → ∀ j : Nat, j < mY →
            (i : Int) - (d + step) = j → (i : Int) - d < mY := by
          intro i hi j hj hrel
          omega
        exact False.elim (hnb (r1_blocksCross_of_lt_dL_hi_direct hs_pos hall hj_hi hjlo_eq hj_rel
          hx_ge hwY hd_lt hfc h0 hlt hsafe))

private theorem r1_gap_no_fmX_edge {mX q pX : Nat} {X : PWord mX q}
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    {i : Nat} (hi_ge : mX - pX ≤ i) (hi_lt : i < pX)
    {i₁ i₂ : Fin mX} {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) (heq : i₂.val = i₁.val + p) :
    i₁.val ≠ i ∧ i₂.val ≠ i := by
  have hp_ge : pX ≤ p := Classical.byContradiction fun hlt =>
    hpX_min p hp0 (by omega) hfm
  constructor <;> intro he <;> omega

private theorem r1_hno_k_c2_neg_cross_q_absurd {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi i₁ : Nat} {dL d₁ : Int}
    (hmy : mY ≤ mX) (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hd₁_lt : d₁ < dL) (hfc₁ : FullMatchCross X Y d₁)
    (hi₁_pos : 0 < i₁) (hi₁_lt : i₁ < x) (hi₁_rel : (i₁ : Int) - d₁ = j_lo) : False := by
  let r : Nat := (dL - d₁).toNat
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hr_eq : (r : Int) = dL - d₁ := by dsimp [r]; omega
  have hr_lt_x : r < x := by omega
  have hper_q : ∀ (j k : Nat) (_ : bound ≤ j) (hk : j + k * r < mY),
      Y ⟨j, by omega⟩ = Y ⟨j + k * r, hk⟩ := by
    intro j k hjb hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * r = k * r + r := Nat.succ_mul k r
      have hk' : j + k * r + r < mY := by rw [hmul] at hk; omega
      have hjk : j + k * r < mY := by omega
      have h1 := ih hjk
      have hX1 : Y ⟨j + k * r, hjk⟩ = X ⟨j + k * r - bound, by omega⟩ :=
        (hfcL.2 (j + k * r - bound) (by omega) (j + k * r) hjk (by rw [hbnd_dL]; omega)).symm
      have hX2 : X ⟨j + k * r - bound, by omega⟩ = Y ⟨j + k * r + r, hk'⟩ :=
        hfc₁.2 (j + k * r - bound) (by omega) (j + k * r + r) hk' (by omega)
      have hidx : (⟨j + (k + 1) * r, hk⟩ : Fin mY) = ⟨j + k * r + r, hk'⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact h1.trans (hX1.trans hX2)
  let k := x / r
  let u := x % r
  have hcomm : k * r = r * k := Nat.mul_comm k r
  have hdiv : x = k * r + u := by
    have := Nat.div_add_mod x r
    change r * k + u = x at this
    omega
  have hu_lt_r : u < r := Nat.mod_lt x hr_pos
  have hu_lt_x : u < x := by omega
  have hY_lo_eq : Y ⟨j_lo, by omega⟩ = Y ⟨u + bound, by omega⟩ := by
    have h := hper_q (u + bound) k (by omega) (by omega)
    have hidx : (⟨u + bound + k * r, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact h.symm
  have hY_hi_eq : Y ⟨j_hi, hj_hi⟩ = Y ⟨u + bound + step, by omega⟩ := by
    have h := hper_q (u + bound + step) k (by omega) (by omega)
    have hidx : (⟨u + bound + step + k * r, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact h.symm
  have hXu : Y ⟨u + bound, by omega⟩ = X ⟨u, by omega⟩ :=
    (hfcL.2 u (by omega) (u + bound) (by omega) (by rw [hbnd_dL]; omega)).symm
  have hmp := hmin_pref u hu_lt_x
  have heq_lohi : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
    hY_lo_eq.trans (hXu.trans (hmp.trans hY_hi_eq.symm))
  rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at heq_lohi <;> cases heq_lohi

private theorem r1_hno_k_c2_two_pos_cross_absurd {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (_hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {j₀ j₁ i₁ : Nat} (hj₀ : j₀ < mY) (_hj₁ : j₁ < mY) (hne : j₁ ≠ j₀)
    (_hi₁_ge : mX - pX ≤ i₁) (hi₁_lt : i₁ < pX) (_hi₁_mX : i₁ < mX)
    {d₁ d₂ : Int} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hfc₁ : FullMatchCross X Y d₁) (hfc₂ : FullMatchCross X Y d₂)
    (hrel₁ : (i₁ : Int) - d₁ = j₀) (hrel₂ : (i₁ : Int) - d₂ = j₁)
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j₀ < p ∧ mY ≤ j₀ + p) : False := by
  have hd_ne : d₁ ≠ d₂ := by omega
  by_cases hle_min : min d₁ d₂ ≤ (mX : Int) - mY
  · let p : Nat := if j₁ < j₀ then j₀ - j₁ else j₁ - j₀
    have hp_pos : 0 < p := by dsimp [p]; split <;> omega
    have hp_lt : p < mY := by dsimp [p]; split <;> omega
    have hfmY : FullMatch1 Y p := by
      intro j hj
      by_cases hcmp : d₁ < d₂
      · have hj1_lt : j₁ < j₀ := by omega
        have hp_eq : p = j₀ - j₁ := by dsimp [p]; split <;> omega
        have hp_d : (p : Int) = d₂ - d₁ := by omega
        have hd₁_le : d₁ ≤ (mX : Int) - mY := by omega
        have hi_lt' : j + d₂.toNat < mX := by omega
        have h1 : Y ⟨j, by omega⟩ = X ⟨j + d₂.toNat, hi_lt'⟩ :=
          (hfc₂.2 (j + d₂.toNat) hi_lt' j (by omega) (by omega)).symm
        have h2 : X ⟨j + d₂.toNat, hi_lt'⟩ = Y ⟨j + p, hj⟩ :=
          hfc₁.2 (j + d₂.toNat) hi_lt' (j + p) hj (by omega)
        exact h1.trans h2
      · have hd₂_lt : d₂ < d₁ := by omega
        have hj0_lt : j₀ < j₁ := by omega
        have hp_eq : p = j₁ - j₀ := by dsimp [p]; split <;> omega
        have hp_d : (p : Int) = d₁ - d₂ := by omega
        have hd₂_le : d₂ ≤ (mX : Int) - mY := by omega
        have hi_lt' : j + d₁.toNat < mX := by omega
        have h1 : Y ⟨j, by omega⟩ = X ⟨j + d₁.toNat, hi_lt'⟩ :=
          (hfc₁.2 (j + d₁.toNat) hi_lt' j (by omega) (by omega)).symm
        have h2 : X ⟨j + d₁.toNat, hi_lt'⟩ = Y ⟨j + p, hj⟩ :=
          hfc₂.2 (j + d₁.toNat) hi_lt' (j + p) hj (by omega)
        exact h1.trans h2
    have hbad := hnoY p hp_pos hp_lt hfmY
    dsimp [p] at hbad
    split at hbad <;> omega
  · have hm₁ : (mX : Int) - mY < d₁ := by omega
    have hm₂ : (mX : Int) - mY < d₂ := by omega
    have hd₁_pX : d₁ < (pX : Int) := by omega
    have hd₂_pX : d₂ < (pX : Int) := by omega
    rcases hXX with ⟨_, _, _, i_st, hi_st, hX_st⟩
    have hX_stp : X ⟨i_st + pX, hi_st⟩ = .star := (hpX_fm i_st hi_st).symm.trans hX_st
    have hsc₁ : StarCrossShift X Y d₁ := by
      let j' : Nat := (i_st + pX - d₁.toNat)
      have hj' : j' < mY := by dsimp [j']; omega
      have hY' : Y ⟨j', hj'⟩ = .star :=
        (hfc₁.2 (i_st + pX) hi_st j' hj' (by dsimp [j']; omega)).symm.trans hX_stp
      exact ⟨hfc₁, ⟨i_st + pX, hi_st⟩, ⟨j', hj'⟩, by dsimp [j']; omega, hX_stp, hY'⟩
    have hsc₂ : StarCrossShift X Y d₂ := by
      let j' : Nat := (i_st + pX - d₂.toNat)
      have hj' : j' < mY := by dsimp [j']; omega
      have hY' : Y ⟨j', hj'⟩ = .star :=
        (hfc₂.2 (i_st + pX) hi_st j' hj' (by dsimp [j']; omega)).symm.trans hX_stp
      exact ⟨hfc₂, ⟨i_st + pX, hi_st⟩, ⟨j', hj'⟩, by dsimp [j']; omega, hX_stp, hY'⟩
    have hg₁ : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
    have hg₂ : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
    rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exact hgap_uniq d₁ d₂ hlt hsc₁ hsc₂ hg₁ hg₂ (Or.inr (Or.inr ⟨hm₁, hm₂⟩))
    · exact hd_ne heq
    · exact hgap_uniq d₂ d₁ hgt hsc₂ hsc₁ hg₂ hg₁ (Or.inr (Or.inr ⟨hm₂, hm₁⟩))

private def R1QloC2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (pX x j_lo : Nat)
    (z : VSlot mX mY) : Prop :=
  (∃ hj : j_lo < mY, z = .inr ⟨j_lo, hj⟩) ∨
  (∃ hx : x < mX, z = .inl ⟨x, hx⟩) ∨
  (∃ (i : Nat) (hi : i < mX) (d₁ : Int), z = .inl ⟨i, hi⟩ ∧ mX - pX ≤ i ∧ i < pX ∧
    (x : Int) < d₁ ∧ FullMatchCross X Y d₁ ∧ (i : Int) - d₁ = j_lo)

private theorem r1_hno_k_c2_Qlo_exit {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL : Int}
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c)
    {v w' : VSlot mX mY} (hv : R1QloC2 X Y pX x j_lo v) (he : FullMatchEdge X Y v w')
    (hnw : ¬ R1QloC2 X Y pX x j_lo w') :
    ∃ (d : Int), (∃ hx : x < mX, v = .inl ⟨x, hx⟩) ∧ d < dL ∧ FullMatchCross X Y d ∧
      (x : Int) - d < mY ∧ ∃ hj : ((x : Int) - d).toNat < mY, w' = .inr ⟨((x : Int) - d).toNat, hj⟩ := by
  rcases hv with ⟨hjlo_lt, rfl⟩ | ⟨hx_mX, rfl⟩ | ⟨i₁, hi₁_mX, d₁, rfl, hi₁_ge, hi₁_lt, hd₁_gt, hfc₁, hi₁_rel⟩
  · rcases he with ⟨i₁, i₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · have hj_eq : j₁.val = j_lo := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      have hp_lt : p < mY := by omega
      have hbad := hnoY p hp0 hp_lt hfm
      omega
    · have hj_eq : j₂.val = j_lo := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      have hp_lt : p < mY := by omega
      have hbad := hnoY p hp0 hp_lt hfm
      omega
    · cases h1
    · have hj_eq : j.val = j_lo := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · by_cases hi_gap : i.val < mX - pX
        · exact False.elim (hnb (r1_blocksCross_of_lt_dL_lo hs_pos hall hj_hi hj_rel hwY
            (by rw [hbnd_dL]; omega) hd_lt hfc (by omega) (by omega)))
        · exact False.elim (r1_hno_k_c2_neg_cross_q_absurd hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL
            hmin_pref hwY hd_lt hfc (i₁ := i.val) (by omega) (by omega) (by rw [hj_eq] at hrel; exact hrel))
      · have hix : i.val = x := by omega
        exact False.elim (hnw (Or.inr (Or.inl ⟨by omega, congrArg Sum.inl (Fin.ext hix)⟩)))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · have hd_0 : 0 ≤ d := by omega
          by_cases hd_le : d ≤ (x : Int)
          · exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd_0 hfc
              (by omega) hj_hi (by omega) hw hd_le))
          · by_cases hi_pX : pX ≤ i.val
            · exact False.elim (hnb (r1_hno_k_c2_dgt_ge_pX hall hj_hi hjlo_eq hj_rel hstep_def
                hbnd_dL hbnd_pos hx_ge hx_pX hpX_le hpX_fm hwY (by omega) hfc (by omega) (by omega)))
            · exact False.elim (hnw (Or.inr (Or.inr ⟨i.val, i.isLt, d, rfl, by omega, by omega,
                by omega, hfc, by omega⟩)))
  · rcases he with ⟨i₁, i₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi_eq : i.val = x := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · have hj_eq : ((x : Int) - d).toNat = j.val := by omega
        exact ⟨d, ⟨hx_mX, rfl⟩, hd_lt, hfc, by omega, ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq.symm)⟩⟩
      · have hj_eq : j.val = j_lo := by rw [hbnd_dL] at hrel; omega
        exact False.elim (hnw (Or.inl ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq)⟩))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · have hd_0 : 0 ≤ d := by omega
          have hd_le : d ≤ (x : Int) := by omega
          exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd_0 hfc
            (by omega) hj_hi (by omega) hw hd_le))
    · cases h1
  · rcases he with ⟨ia, ib, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min hi₁_ge hi₁_lt hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min hi₁_ge hi₁_lt hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi_eq : i.val = i₁ := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      have hmY_le_d1 : (mY : Int) ≤ (j_lo : Int) + (d₁ + bound) := by
        let p' : Nat := d₁.toNat + bound
        have hp'0 : 0 < p' := by dsimp [p']; omega
        have hp'_eq : (p' : Int) = d₁ - dL := by dsimp [p']; rw [hbnd_dL]; omega
        have hfm' : FullMatch1 Y p' := by
          intro jj hjj
          have hi_lt' : jj + d₁.toNat < mX := by omega
          have h1' : Y ⟨jj, by omega⟩ = X ⟨jj + d₁.toNat, hi_lt'⟩ :=
            (hfc₁.2 (jj + d₁.toNat) hi_lt' jj (by omega) (by omega)).symm
          have h2' : X ⟨jj + d₁.toNat, hi_lt'⟩ = Y ⟨jj + p', hjj⟩ :=
            hfcL.2 (jj + d₁.toNat) hi_lt' (jj + p') hjj (by rw [hbnd_dL]; omega)
          exact h1'.trans h2'
        by_cases hp'mY : p' < mY
        · have := (hnoY p' hp'0 hp'mY hfm').2
          omega
        · omega
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · omega
      · rw [hbnd_dL] at hrel; omega
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · by_cases hd_0 : d = 0
          · subst hd_0
            have hfm_b : FullMatch1 Y bound := by
              intro jj hjj
              have h1' : Y ⟨jj, by omega⟩ = X ⟨jj, by omega⟩ :=
                (hfc.2 jj (by omega) jj (by omega) (by omega)).symm
              have h2' : X ⟨jj, by omega⟩ = Y ⟨jj + bound, hjj⟩ :=
                hfcL.2 jj (by omega) (jj + bound) hjj (by rw [hbnd_dL]; omega)
              exact h1'.trans h2'
            have := (hnoY bound hbnd_pos (by omega) hfm_b).1
            omega
          · by_cases hj_eq : j.val = j_lo
            · exact False.elim (hnw (Or.inl ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq)⟩))
            · exact False.elim (r1_hno_k_c2_two_pos_cross_absurd hmy hpX_le hpX_fm hXX hgap_uniq
                (by omega) j.isLt hj_eq hi₁_ge hi₁_lt hi₁_mX (by omega) (by omega) hfc₁ hfc
                hi₁_rel (by omega) hnoY)
    · cases h1

private theorem r1_hno_k_c2_b1_jlo_lt_shR {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {step bound x j_lo j_hi : Nat} {dL : Int}
    (hmin : HasMinStarDist2 X Y dstar) (hs_pos : 0 < step)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hy_lo_st : Y ⟨j_lo, by omega⟩ = .star) :
    j_lo < mY - 1 - dstar := by
  by_cases hlt : j_lo < mY - 1 - dstar
  · exact hlt
  · exfalso
    have hs_le : step ≤ dstar := by omega
    have hs_lt_x : step < x := by omega
    have hjlo_lt_mY : x + bound < mY := by omega
    have hper : ∀ (t k : Nat) (htk : t + k * step ≤ x),
        Y ⟨t + bound, by have := Nat.le_trans (Nat.le_add_right t (k * step)) htk; omega⟩ =
        Y ⟨t + bound + k * step, by omega⟩ := by
      intro t k htk
      induction k with
      | zero => simp
      | succ k ih =>
        have hmul : (k + 1) * step = k * step + step := Nat.succ_mul k step
        have htk1 : t + k * step < x := by rw [hmul] at htk; omega
        have h1 := ih (by omega)
        have hX1 : Y ⟨t + bound + k * step, by omega⟩ = X ⟨t + k * step, by omega⟩ :=
          (hfcL.2 (t + k * step) (by omega) (t + bound + k * step) (by omega)
            (by rw [hbnd_dL]; omega)).symm
        have hX2 := hmin_pref (t + k * step) htk1
        have hidx : (⟨t + k * step + bound + step, by omega⟩ : Fin mY) =
            ⟨t + bound + (k + 1) * step, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hX2
        exact h1.trans (hX1.trans hX2)
    let k : Nat := x / step
    let u : Nat := x % step
    have hcomm : k * step = step * k := Nat.mul_comm k step
    have hdiv : x = k * step + u := by
      have := Nat.div_add_mod x step
      change step * k + u = x at this
      omega
    have hu_lt : u < step := Nat.mod_lt x hs_pos
    have hY_eq := hper u k (by omega)
    have hidx : (⟨u + bound + k * step, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hy_lo_st] at hY_eq
    have hXu : X ⟨u, by omega⟩ = Y ⟨u + bound, by omega⟩ :=
      hfcL.2 u (by omega) (u + bound) (by omega) (by rw [hbnd_dL]; omega)
    have hX_st : X ⟨u, by omega⟩ = .star := hXu.trans hY_eq
    have hmin_u := hmin.2 (.inl ⟨u, by omega⟩) hX_st
    dsimp [vslotDist2, slotDist] at hmin_u
    omega

private theorem r1_hno_k_c2_b1_no_jlp_lt {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {bound x j_lo p : Nat} {dL : Int}
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (_hpX_le : pX ≤ mX) (hjlo_eq : j_lo = x + bound)
    (_hp0 : 0 < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hX_st : X ⟨x, by omega⟩ = .star) (hy_lo_st : Y ⟨j_lo, by omega⟩ = .star) : False := by
  let d' : Int := dL - (p : Int)
  have hfc' : FullMatchCross X Y d' := by
    refine ⟨fun _ => by dsimp [d']; rw [hbnd_dL]; omega, fun i hi j hj hrel => ?_⟩
    have hjb : i + bound < mY := by dsimp [d'] at hrel; rw [hbnd_dL] at hrel; omega
    have h1 := hfcL.2 i hi (i + bound) hjb (by rw [hbnd_dL]; omega)
    have h2 := hfmY (i + bound) (by dsimp [d'] at hrel; rw [hbnd_dL] at hrel; omega)
    have hidx : (⟨i + bound + p, by dsimp [d'] at hrel; rw [hbnd_dL] at hrel; omega⟩ : Fin mY) =
        ⟨j, hj⟩ := Fin.ext (by dsimp [d'] at hrel ⊢; rw [hbnd_dL] at hrel; omega)
    rw [hidx] at h2
    exact h1.trans h2
  have hY_jlp : Y ⟨j_lo + p, hjlp⟩ = .star := by
    have h := hfmY j_lo hjlp
    exact h.symm.trans hy_lo_st
  exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL (by dsimp [d']; omega)
    hfc' hx_ge hx_pX (by omega) hjlp (by dsimp [d']; rw [hbnd_dL]; omega) hX_st hY_jlp

private theorem r1_hno_k_c2_b1_noStepY {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0) (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hw : X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hjlo_lt_shR : j_lo < mY - 1 - dstar :=
    r1_hno_k_c2_b1_jlo_lt_shR hinv.hmin hs_pos hj_hi hjlo_eq hj_rel hbnd_dL hfcL
      hx_ge hx_pX hpX_le hmX' hmin_pref hwY.1
  rcases hinv.hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
  have hQ_gt : ∀ z : VSlot mX mY, R1QloC2 X Y pX x j_lo z → dstar < vslotDist2 mX mY z := by
    intro z hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨i₁, _, _, rfl, hi₁_ge, hi₁_lt, _⟩
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
  have hnotQ_u0 : ¬ R1QloC2 X Y pX x j_lo u₀ := fun hQ => by
    have := hQ_gt u₀ hQ
    omega
  have hQ_jlo : R1QloC2 X Y pX x j_lo (.inr ⟨j_lo, by omega⟩) := Or.inl ⟨by omega, rfl⟩
  have hsc := hinv.hsconn (.inr ⟨j_lo, by omega⟩) u₀ hwY.1 hu₀_st
  obtain ⟨v, w', hpath, he, hnw, _, hw'_st⟩ :=
    r1_starConn_exit_edge hsc (R1QloC2 X Y pX x j_lo) hQ_jlo hnotQ_u0
  obtain ⟨d, ⟨hx_mX, rfl⟩, hd_lt, hfc, _, hj', rfl⟩ :=
    r1_hno_k_c2_Qlo_exit hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg hs_pos hall
      hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX
      hmX' hmin_pref (Or.inl hwY) (Or.inl hw) hnoY hnb (r1_edgePath_end hpath) he hnw
  exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
    hx_ge hx_pX hx_mX hj' (by omega) hw.1 hw'_st

private theorem r1_hno_k_c2_b2_noStepY_jhi_lt {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0) (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p)
    (hreach_jlo : Reach2 X Y dstar (.inr ⟨j_lo, by omega⟩))
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    ∃ d : Int, d < dL ∧ FullMatchCross X Y d ∧ (x : Int) - d < mY ∧ (j_hi : Int) + d < 0 ∧
      x + j_hi + 1 < mY ∧ j_hi < mY - 1 - dstar ∧ x + step < pX := by
  have hjhi_dist := hinv.hmin.2 (.inr ⟨j_hi, hj_hi⟩) hwY.2
  have hjhi_le_shR : j_hi ≤ mY - 1 - dstar := by
    dsimp [vslotDist2, slotDist] at hjhi_dist
    omega
  have hjlo_lt_shR : j_lo < mY - 1 - dstar := by omega
  have hQ_gt : ∀ z : VSlot mX mY, R1QloC2 X Y pX x j_lo z → dstar < vslotDist2 mX mY z := by
    intro z hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨i₁, _, _, rfl, hi₁_ge, hi₁_lt, _⟩
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
  have hQ_jlo : R1QloC2 X Y pX x j_lo (.inr ⟨j_lo, by omega⟩) := Or.inl ⟨by omega, rfl⟩
  obtain ⟨v, w', hpath, he, hnw, _⟩ :=
    r1_reach2_exit_edge hreach_jlo (R1QloC2 X Y pX x j_lo) hQ_gt hQ_jlo
  obtain ⟨d, _, hd_lt, hfc, hxd_lt, _⟩ :=
    r1_hno_k_c2_Qlo_exit hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg hs_pos hall
      hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX
      hmX' hmin_pref (Or.inr hwY) (Or.inr hw) hnoY hnb (r1_edgePath_end hpath) he hnw
  have hjhi_d : (j_hi : Int) + d < 0 :=
    r1_hno_k_b2_d_x_jhi_neg hs_pos hmy hall hj_hi hjlo_eq hj_rel hx_ge hbnd_dL hfcL hmin_pref
      hsc_dL hdL_neg hgap_dL hgap_uniq (Or.inr hwY) hwY.2 hd_lt hfc hxd_lt hnb
  exact ⟨d, hd_lt, hfc, hxd_lt, hjhi_d, by omega, by omega, by omega⟩

private def R1TrapHiNoYpC2 {mX mY q : Nat} (_X : PWord mX q) (_Y : PWord mY q)
    (pX x step j_hi : Nat) (v : VSlot mX mY) : Prop :=
  (∃ hj : j_hi < mY, v = .inr ⟨j_hi, hj⟩) ∨
  (∃ hx : x + step < mX, v = .inl ⟨x + step, hx⟩) ∨
  (∃ i₁ : Nat, ∃ hi₁ : i₁ < mX, ∃ d₁ : Int, v = .inl ⟨i₁, hi₁⟩ ∧
    mX - pX ≤ i₁ ∧ i₁ < pX ∧ 0 < d₁ ∧ FullMatchCross _X _Y d₁ ∧ (i₁ : Int) - d₁ = j_hi)

private theorem r1_hno_k_c2_b2_TrapHiNoYp {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (_hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hxj_lt : j_hi + (mX - pX) ≤ mY) (hjhi_lt_shR : j_hi < mY - 1 - dstar) (hx_step_pX : x + step < pX)
    (hnoY_hi : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_hi < p ∧ mY ≤ j_hi + p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  rcases hinv.hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
  have hQ_gt : ∀ z : VSlot mX mY, R1TrapHiNoYpC2 X Y pX x step j_hi z → dstar < vslotDist2 mX mY z := by
    intro z hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨i₁, _, _, rfl, hi₁_ge, hi₁_lt, _⟩
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
  have hnotQ_u0 : ¬ R1TrapHiNoYpC2 X Y pX x step j_hi u₀ := fun hQ => by
    have := hQ_gt u₀ hQ
    omega
  have hQ_jhi : R1TrapHiNoYpC2 X Y pX x step j_hi (.inr ⟨j_hi, hj_hi⟩) := Or.inl ⟨hj_hi, rfl⟩
  have hsc := hinv.hsconn (.inr ⟨j_hi, hj_hi⟩) u₀ hwY.2 hu₀_st
  obtain ⟨v, w', hpath, he, hnw, _, hw'_st⟩ :=
    r1_starConn_exit_edge hsc (R1TrapHiNoYpC2 X Y pX x step j_hi) hQ_jhi hnotQ_u0
  have hv := r1_edgePath_end hpath
  rcases hv with ⟨_, rfl⟩ | ⟨hx_s_mX, rfl⟩ | ⟨i₁, _, d₁, rfl, hi₁_ge, hi₁_lt, hd₁_pos, hfc₁, hi₁_rel⟩
  · rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · have hj_eq : j₁.val = j_hi := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      have hp_lt : p < mY := by omega
      have hbad := hnoY_hi p hp0 hp_lt hfm
      omega
    · have hj_eq : j₂.val = j_hi := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      have hp_lt : p < mY := by omega
      have hbad := hnoY_hi p hp0 hp_lt hfm
      omega
    · cases h1
    · have hj_eq : j.val = j_hi := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · by_cases hi_gap : i.val < mX - pX
        · have h0 : 0 ≤ (j_hi : Int) + d := by omega
          have hlt : (j_hi : Int) + d < (mX - pX : Int) := by omega
          have hsafe : ∀ ii : Nat, ii < mX - pX → ∀ jj : Nat, jj < mY →
              (ii : Int) - (d + step) = jj → (ii : Int) - d < mY := by
            intro ii hii jj hjj hrel'
            omega
          exact False.elim (hnb (r1_blocksCross_of_lt_dL_hi_direct hs_pos hall hj_hi hjlo_eq hj_rel
            hx_ge (Or.inr hwY) hd_lt hfc h0 hlt hsafe))
        · have hi_lt : i.val < pX := by rw [hbnd_dL] at hd_lt; omega
          have hX_st : X ⟨i.val, i.isLt⟩ = .star := by
            have h := hfc.2 i.val i.isLt j_hi hj_hi (by omega)
            rw [h, hwY.2]
          exact False.elim (r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
            (by omega) hi_lt i.isLt hj_hi (by omega) hX_st hwY.2)
      · have hix : i.val = x + step := by rw [hbnd_dL] at hrel; omega
        exact False.elim (hnw (Or.inr (Or.inl ⟨by omega, congrArg Sum.inl (Fin.ext hix)⟩)))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · by_cases hd_0 : d = 0
          · subst hd_0
            have hfm_b : FullMatch1 Y bound := by
              intro jj hjj
              have h1 := (hfc.2 jj (by omega) jj (by omega) (by omega)).symm
              have h2 := hfcL.2 jj (by omega) (jj + bound) hjj (by rw [hbnd_dL]; omega)
              exact h1.trans h2
            have := (hnoY_hi bound hbnd_pos (by omega) hfm_b).1
            omega
          · by_cases hi_pX : pX ≤ i.val
            · let i₀ : Nat := i.val - pX
              have hi0_lt : i₀ < mX - pX := by dsimp [i₀]; omega
              exact False.elim (hnb (r1_hno_k_b2_d_hi_gt_bc hall hj_hi hjlo_eq hj_rel hx_ge
                hpX_le hpX_fm hwY hi0_lt (by omega) hfc (by dsimp [i₀]; omega)
                (fun ii hii => by dsimp [i₀]; omega)))
            · exact False.elim (hnw (Or.inr (Or.inr ⟨i.val, i.isLt, d, rfl, by omega, by omega,
                by omega, hfc, by omega⟩)))
  · have hX_xs_st : X ⟨x + step, hx_s_mX⟩ = .star := by
      have h := hfcL.2 (x + step) hx_s_mX j_hi hj_hi (by rw [hbnd_dL]; omega)
      rw [h, hwY.2]
    rcases he with ⟨ia, ib, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min (by omega : mX - pX ≤ x + step) hx_step_pX hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min (by omega : mX - pX ≤ x + step) hx_step_pX hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi_eq : i.val = x + step := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · exact False.elim (r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
          (by omega) hx_step_pX hx_s_mX j.isLt (by omega) hX_xs_st hw'_st)
      · have hj_eq : j.val = j_hi := by rw [hbnd_dL] at hrel; omega
        exact False.elim (hnw (Or.inl ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq)⟩))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · let p' : Nat := bound + d.toNat
          have hp'0 : 0 < p' := by dsimp [p']; omega
          have hp'_le : p' ≤ j_hi := by dsimp [p']; omega
          have hfm' : FullMatch1 Y p' := by
            intro jj hjj
            have h1 := (hfc.2 (jj + d.toNat) (by dsimp [p'] at hjj; omega) jj (by omega)
              (by omega)).symm
            have h2 := hfcL.2 (jj + d.toNat) (by dsimp [p'] at hjj; omega) (jj + p') hjj
              (by dsimp [p']; rw [hbnd_dL]; omega)
            exact h1.trans h2
          have := (hnoY_hi p' hp'0 (by omega) hfm').1
          omega
    · cases h1
  · have hX_i1_st : X ⟨i₁, by omega⟩ = .star := by
      have h := hfc₁.2 i₁ (by omega) j_hi hj_hi (by omega)
      rw [h, hwY.2]
    rcases he with ⟨ia, ib, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min hi₁_ge hi₁_lt hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min hi₁_ge hi₁_lt hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi_eq : i.val = i₁ := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · exact False.elim (r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
          hi₁_ge hi₁_lt (by omega) j.isLt (by omega) hX_i1_st hw'_st)
      · let p' : Nat := d₁.toNat + bound
        have hp'0 : 0 < p' := by dsimp [p']; omega
        have hj_lt : j_hi + p' < mY := by dsimp [p']; rw [hbnd_dL] at hrel; omega
        have hfm' : FullMatch1 Y p' := by
          intro jj hjj
          have hi_lt' : jj + d₁.toNat < mX := by dsimp [p'] at hjj; omega
          have h1' := (hfc₁.2 (jj + d₁.toNat) hi_lt' jj (by omega) (by omega)).symm
          have h2' := hfcL.2 (jj + d₁.toNat) hi_lt' (jj + p') hjj
            (by dsimp [p']; rw [hbnd_dL]; omega)
          exact h1'.trans h2'
        have := (hnoY_hi p' hp'0 (by omega) hfm').2
        omega
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · by_cases hd_0 : d = 0
          · subst hd_0
            have hfm_b : FullMatch1 Y bound := by
              intro jj hjj
              have h1' := (hfc.2 jj (by omega) jj (by omega) (by omega)).symm
              have h2' := hfcL.2 jj (by omega) (jj + bound) hjj (by rw [hbnd_dL]; omega)
              exact h1'.trans h2'
            have := (hnoY_hi bound hbnd_pos (by omega) hfm_b).1
            omega
          · by_cases hj_eq : j.val = j_hi
            · exact False.elim (hnw (Or.inl ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq)⟩))
            · exact False.elim (r1_hno_k_c2_two_pos_cross_absurd hmy hpX_le hpX_fm hXX hgap_uniq
                hj_hi j.isLt hj_eq hi₁_ge hi₁_lt (by omega) hd₁_pos (by omega) hfc₁ hfc
                hi₁_rel (by omega) hnoY_hi)
    · cases h1

private def R1TrapInYC2 {mY q : Nat} (Y : PWord mY q) (x j_hi : Nat) (d : Int)
    (j : Nat) : Prop :=
  x < j ∧ (j : Int) + d < 0 ∧
  ∀ (δ : Int), -(x : Int) ≤ δ → (δ < (x : Int) ∨ δ < (mY : Int) - ((x : Int) - d)) →
    ∃ (hj2 : ((j : Int) + δ).toNat < mY) (hhi2 : ((j_hi : Int) + δ).toNat < mY),
      0 ≤ (j : Int) + δ ∧ 0 ≤ (j_hi : Int) + δ ∧
      Y ⟨((j : Int) + δ).toNat, hj2⟩ = Y ⟨((j_hi : Int) + δ).toNat, hhi2⟩

private def R1TrapHiCaseAC2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (pX x j_hi : Nat) (dL d : Int) (v : VSlot mX mY) : Prop :=
  (∃ j : Nat, ∃ hj : j < mY, v = .inr ⟨j, hj⟩ ∧ R1TrapInYC2 Y x j_hi d j) ∨
  (∃ i : Nat, ∃ hi : i < mX, v = .inl ⟨i, hi⟩ ∧ mX - pX ≤ i ∧ i < pX ∧ X ⟨i, hi⟩ = .star ∧
    ∃ j : Nat, R1TrapInYC2 Y x j_hi d j ∧
      ((i : Int) - dL = j ∨ ∃ d₁ : Int, 0 < d₁ ∧ FullMatchCross X Y d₁ ∧ (i : Int) - d₁ = j))

private theorem r1_hno_k_c2_b2_TrapHiCaseA_gen {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {dL d : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hxj_lt : x + j_hi + 1 < mY)
    (hd_lt : d < dL) (hfc : FullMatchCross X Y d) (hxd_lt : (x : Int) - d < mY) (hjhi_d : (j_hi : Int) + d < 0)
    (hsub_close : j_hi - 0 > 0 ∧ True → False ∨
      ¬ ∃ p₀ : Nat, 0 < p₀ ∧ p₀ ≤ j_hi ∧ FullMatch1 Y p₀ ∧ j_hi - p₀ ≤ x ∧
        ¬ (j_lo < p₀ ∧ mY ≤ j_lo + p₀))
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hno_sub : ∀ p₀ : Nat, 0 < p₀ → p₀ ≤ j_hi → FullMatch1 Y p₀ → j_hi - p₀ ≤ x →
      j_lo < p₀ ∧ mY ≤ j_lo + p₀ := by
    intro p₀ hp0_pos hp0_le hp0_fm hsub
    refine Classical.byContradiction fun hbad => ?_
    rcases hsub_close ⟨by omega, trivial⟩ with hf | hno
    · exact hf
    · exact hno ⟨p₀, hp0_pos, hp0_le, hp0_fm, hsub, hbad⟩
  by_cases hsub_wit : ∃ p₀ : Nat, 0 < p₀ ∧ p₀ ≤ j_hi ∧ FullMatch1 Y p₀ ∧ j_hi - p₀ ≤ x
  · rcases hsub_wit with ⟨p₀, hp0_pos, hp0_le, hp0_fm, hsub⟩
    have hno_p0 := hno_sub p₀ hp0_pos hp0_le hp0_fm hsub
    exact hnb (r1_hno_k_b2_d_x_and_p_blocks1 (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
      hx_ge hx_pX hpX_le hmy hbnd_dL hfcL hmin_pref hwY hp0_pos hp0_fm hp0_le hsub
      hno_p0.1 hno_p0.2 hfc hd_lt hxd_lt hjhi_d)
  · have htrap_hi : R1TrapInYC2 Y x j_hi d j_hi := by
      refine ⟨by omega, hjhi_d, fun δ hlow hhi => ?_⟩
      have h0 : 0 ≤ (j_hi : Int) + δ := by omega
      have hlt : ((j_hi : Int) + δ).toNat < mY := by
        rcases hhi with h1 | h1 <;> omega
      exact ⟨hlt, hlt, h0, h0, rfl⟩
    have htrap_star : ∀ {j : Nat} (hj : j < mY), R1TrapInYC2 Y x j_hi d j → Y ⟨j, hj⟩ = .star := by
      intro j hj htr
      obtain ⟨hj2, hhi2, _, _, heq⟩ := htr.2.2 0 (by omega) (Or.inl (by omega))
      have h1 : (⟨((j : Int) + 0).toNat, hj2⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext (by simp)
      have h2 : (⟨((j_hi : Int) + 0).toNat, hhi2⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by simp)
      rw [h1, h2] at heq
      exact heq.trans hwY.2
    have hfmY_step_close : ∀ {j j' q' : Nat} (hj : j < mY) (hj' : j' < mY),
        R1TrapInYC2 Y x j_hi d j → 0 < q' → FullMatch1 Y q' →
        (j' = j + q' ∨ j = j' + q') → ¬ R1TrapInYC2 Y x j_hi d j' → False := by
      intro j j' q' hj hj' htr hq'0 hfm' hstep hnot_tr
      have hj_st : Y ⟨j, hj⟩ = .star := htrap_star hj htr
      have hj'_st : Y ⟨j', hj'⟩ = .star := by
        rcases hstep with rfl | rfl
        · exact (hfm' j hj').symm.trans hj_st
        · exact (hfm' j' hj).trans hj_st
      by_cases hj'_d : 0 ≤ (j' : Int) + d
      · have hj_neg := htr.2.1
        have hj'_eq : j' = j + q' := by
          rcases hstep with rfl | rfl
          · rfl
          · exfalso; omega
        by_cases hgap : mX - pX ≤ (j' : Int) + d
        · have hj'_d_pX : (j' : Int) + d < pX := by omega
          let i_st : Nat := ((j' : Int) + d).toNat
          have hi_mX : i_st < mX := by dsimp [i_st]; omega
          have hX_st : X ⟨i_st, hi_mX⟩ = .star :=
            (hfc.2 i_st hi_mX j' hj' (by dsimp [i_st]; omega)).trans hj'_st
          exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
            (by dsimp [i_st]; omega) (by dsimp [i_st]; omega) hi_mX hj' (by dsimp [i_st]; omega)
            hX_st hj'_st
        · let i_st : Nat := ((j' : Int) + d).toNat
          have hi_st_lt : i_st < mX - pX := by dsimp [i_st]; omega
          have hX_ist : r1X' pX X ⟨i_st, hi_st_lt⟩ = .star := by
            change X ⟨i_st, by omega⟩ = .star
            exact (hfc.2 i_st (by omega) j' hj' (by dsimp [i_st]; omega)).trans hj'_st
          let d_bc : Int := (i_st : Int) - j_lo
          apply hnb
          refine Or.inr (Or.inr ⟨d_bc, fun i hi jj hjj hrel => ?_, i_st, hi_st_lt, j_lo, by omega,
            by dsimp [d_bc]; omega, Or.inl ⟨hX_ist, hwY.1⟩⟩)
          have hj_sub : jj = j_lo + i - i_st := by dsimp [d_bc] at hrel; omega
          have hjb : bound ≤ jj := by dsimp [i_st] at *; omega
          have hj_add : jj + step < mY := by dsimp [i_st] at *; omega
          have hpair := hall jj hjb hj_add
          have hX_i : r1X' pX X ⟨i, hi⟩ = X ⟨i, by omega⟩ := rfl
          let δ : Int := (i : Int) - i_st
          have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ, i_st]; omega
          have hδ_hi : δ < (x : Int) := by dsimp [δ, i_st]; omega
          have hj'_d_lt : ((j' : Int) + δ).toNat < mY := by dsimp [δ, i_st]; omega
          have hj'_d_0 : 0 ≤ (j' : Int) + δ := by dsimp [δ, i_st]; omega
          have h_id_eq : X ⟨i, by omega⟩ = Y ⟨((j' : Int) + δ).toNat, hj'_d_lt⟩ :=
            hfc.2 i (by omega) ((j' : Int) + δ).toNat hj'_d_lt (by dsimp [δ, i_st]; omega)
          obtain ⟨hj2, hhi2, hj0, hhi0, hY_tr⟩ := htr.2.2 δ hδ_lo (Or.inl hδ_hi)
          have hY_step : Y ⟨((j' : Int) + δ).toNat, hj'_d_lt⟩ = Y ⟨((j : Int) + δ).toNat, hj2⟩ := by
            have h1 := hfm' ((j : Int) + δ).toNat (by subst hj'_eq; omega)
            have hidx : (⟨((j : Int) + δ).toNat + q', by subst hj'_eq; omega⟩ : Fin mY) =
                ⟨((j' : Int) + δ).toNat, hj'_d_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at h1
            exact h1.symm
          have hidx_hi : (⟨((j_hi : Int) + δ).toNat, hhi2⟩ : Fin mY) = ⟨jj + step, hj_add⟩ :=
            Fin.ext (by dsimp [δ, i_st] at *; omega)
          rw [hidx_hi] at hY_tr
          rw [hX_i, h_id_eq, hY_step, hY_tr]
          exact r1BlockPair_symm hpair
      · have hj'_d_neg : (j' : Int) + d < 0 := by omega
        by_cases hbx : x < j'
        · apply hnot_tr
          refine ⟨hbx, hj'_d_neg, fun δ hδ_lo hδ_hi => ?_⟩
          obtain ⟨hj2, hhi2, hj0, hhi0, hY_tr⟩ := htr.2.2 δ hδ_lo hδ_hi
          have hj'0 : 0 ≤ (j' : Int) + δ := by omega
          have hj'2 : ((j' : Int) + δ).toNat < mY := by
            rcases hδ_hi with h1 | h1 <;> omega
          have hY_step : Y ⟨((j' : Int) + δ).toNat, hj'2⟩ = Y ⟨((j : Int) + δ).toNat, hj2⟩ := by
            rcases hstep with rfl | rfl
            · have h1 := hfm' ((j : Int) + δ).toNat (by omega)
              have hidx : (⟨((j : Int) + δ).toNat + q', by omega⟩ : Fin mY) =
                  ⟨((j + q' : Int) + δ).toNat, hj'2⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h1
              exact h1.symm
            · have h1 := hfm' ((j' : Int) + δ).toNat (by omega)
              have hidx : (⟨((j' : Int) + δ).toNat + q', by omega⟩ : Fin mY) =
                  ⟨((j' + q' : Int) + δ).toNat, hj2⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h1
              exact h1
          exact ⟨hj'2, hhi2, hj'0, hhi0, hY_step.trans hY_tr⟩
        · have hj'_le_x : j' ≤ x := by omega
          have hj_gt := htr.1
          have hj_eq : j = j' + q' := by
            rcases hstep with rfl | rfl
            · exfalso; omega
            · rfl
          let j_new : Nat := ((x : Int) - d).toNat
          let s : Nat := j_new - j'
          have hs_pos : 0 < s := by dsimp [s, j_new]; omega
          have hs_lt : s < mY := by dsimp [s, j_new]; omega
          have hY_end : Y ⟨j' + s, by dsimp [s, j_new]; omega⟩ = .col c := by
            have h1 := hfc.2 x (by omega) (j' + s) (by dsimp [s, j_new]; omega)
              (by dsimp [s, j_new]; omega)
            have h2 := hfcL.2 x (by omega) j_lo (by omega) (by rw [hbnd_dL]; omega)
            rw [← h1, h2, hwY.1]
          apply hnb
          refine Or.inr (Or.inl ⟨s, hs_pos, hs_lt, fun jj hjj => ?_, j', by dsimp [s, j_new] at *; omega,
            Or.inl ⟨hj'_st, hY_end⟩⟩)
          by_cases hjj_eq : jj = j'
          · subst hjj_eq
            exact ⟨hinv.hnq (.inr ⟨jj, hj'⟩), hinv.hnq (.inr ⟨jj + s, hjj⟩), Or.inr (Or.inl ⟨hj'_st, hY_end⟩)⟩
          · by_cases hjj_lt : jj < j'
            · have hjj_q : jj + q' < mY := by omega
              have h1 : Y ⟨jj, by omega⟩ = Y ⟨jj + q', hjj_q⟩ := hfm' jj hjj_q
              let δ : Int := (jj : Int) - j'
              have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ]; omega
              have hδ_hi : δ < (x : Int) := by dsimp [δ]; omega
              obtain ⟨hj2, hhi2, hj0, hhi0, hY_tr⟩ := htr.2.2 δ hδ_lo (Or.inl hδ_hi)
              have hidx1 : (⟨((j : Int) + δ).toNat, hj2⟩ : Fin mY) = ⟨jj + q', hjj_q⟩ :=
                Fin.ext (by dsimp [δ]; omega)
              rw [hidx1] at hY_tr
              let x' : Nat := x + jj - j'
              have hx'_lt : x' < x := by dsimp [x']; omega
              have hmp := hmin_pref x' hx'_lt
              have hidx2 : (⟨((j_hi : Int) + δ).toNat, hhi2⟩ : Fin mY) = ⟨x' + bound + step, by omega⟩ :=
                Fin.ext (by dsimp [δ, x']; omega)
              rw [hidx2] at hY_tr
              have hX_x' : X ⟨x', by omega⟩ = Y ⟨jj + s, hjj⟩ :=
                hfc.2 x' (by omega) (jj + s) hjj (by dsimp [x', s, j_new]; omega)
              exact ⟨hinv.hnq (.inr ⟨jj, by omega⟩), hinv.hnq (.inr ⟨jj + s, hjj⟩),
                Or.inl (h1.trans (hY_tr.trans (hmp.symm.trans hX_x')))⟩
            · let k' : Nat := jj - j'
              have hk'_pos : 1 ≤ k' := by dsimp [k']; omega
              have hj_d := htr.2.1
              have hjj_q : jj + q' < mY := by dsimp [k', s, j_new] at hjj ⊢; omega
              have h1 : Y ⟨jj, by omega⟩ = Y ⟨jj + q', hjj_q⟩ := hfm' jj hjj_q
              have hδ_lo : -(x : Int) ≤ (k' : Int) := by omega
              have hδ_hi : (k' : Int) < (mY : Int) - ((x : Int) - d) := by
                dsimp [k', s, j_new] at hjj ⊢; omega
              obtain ⟨hj2, hhi2, hj0, hhi0, hY_tr⟩ := htr.2.2 (k' : Int) hδ_lo (Or.inr hδ_hi)
              have hidx1 : (⟨((j : Int) + k').toNat, hj2⟩ : Fin mY) = ⟨jj + q', hjj_q⟩ :=
                Fin.ext (by dsimp [k']; omega)
              rw [hidx1] at hY_tr
              have hjb_k : bound ≤ j_lo + k' := by omega
              have hj_add_k : (j_lo + k') + step < mY := by omega
              have hpair := hall (j_lo + k') hjb_k hj_add_k
              have hidx2 : (⟨((j_hi : Int) + k').toNat, hhi2⟩ : Fin mY) = ⟨j_lo + k' + step, hj_add_k⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx2] at hY_tr
              have hX_xk : X ⟨x + k', by omega⟩ = Y ⟨jj + s, hjj⟩ :=
                hfc.2 (x + k') (by omega) (jj + s) hjj (by dsimp [k', s, j_new]; omega)
              have hX_xkL : X ⟨x + k', by omega⟩ = Y ⟨j_lo + k', by omega⟩ :=
                hfcL.2 (x + k') (by omega) (j_lo + k') (by omega) (by rw [hbnd_dL]; omega)
              rw [← hX_xkL, hX_xk] at hpair
              rw [← hY_tr, ← h1] at hpair
              exact r1BlockPair_symm hpair
    rcases hinv.hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
    have hQ_gt : ∀ z : VSlot mX mY, R1TrapHiCaseAC2 X Y pX x j_hi dL d z →
        dstar < vslotDist2 mX mY z := by
      intro z hz
      rcases hz with ⟨j, hj, rfl, htr⟩ | ⟨i, hi, rfl, hi_ge, hi_lt, _⟩
      · have := htr.1; have := htr.2.1; dsimp [vslotDist2, slotDist]; omega
      · dsimp [vslotDist2, slotDist]; omega
    have hnotQ_u0 : ¬ R1TrapHiCaseAC2 X Y pX x j_hi dL d u₀ := fun hQ => by
      have := hQ_gt u₀ hQ
      omega
    have hQ_jhi : R1TrapHiCaseAC2 X Y pX x j_hi dL d (.inr ⟨j_hi, hj_hi⟩) :=
      Or.inl ⟨j_hi, hj_hi, rfl, htrap_hi⟩
    have hsc := hinv.hsconn (.inr ⟨j_hi, hj_hi⟩) u₀ hwY.2 hu₀_st
    obtain ⟨v, w', hpath, he, hnw, _, hw'_st⟩ :=
      r1_starConn_exit_edge hsc (R1TrapHiCaseAC2 X Y pX x j_hi dL d) hQ_jhi hnotQ_u0
    rcases r1_edgePath_end hpath with ⟨j, hj, rfl, htr⟩ | ⟨i, hi, rfl, hi_ge, hi_lt, hX_st, j₀, htr₀, hlink⟩
    · have hj_st : Y ⟨j, hj⟩ = .star := htrap_star hj htr
      rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨j₁, j₂, q', hq'0, hfm', heq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
          ⟨i, j', d', hfc', hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · cases h1
      · cases h1
      · have hj₁_eq : j₁.val = j := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
        subst h2
        exact hfmY_step_close hj j₂.isLt htr hq'0 hfm' (Or.inl (by omega))
          fun htr' => hnw (Or.inl ⟨j₂.val, j₂.isLt, rfl, htr'⟩)
      · have hj₂_eq : j₂.val = j := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
        subst h2
        exact hfmY_step_close hj j₁.isLt htr hq'0 hfm' (Or.inr (by omega))
          fun htr' => hnw (Or.inl ⟨j₁.val, j₁.isLt, rfl, htr'⟩)
      · cases h1
      · have hj_eq : j'.val = j := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
        subst h2
        have hj_mX : j < pX := by have := htr.2.1; omega
        rcases Int.lt_trichotomy d' dL with hd'_lt | rfl | hd'_gt
        · by_cases hi_gap : i.val < mX - pX
          · let i_st : Nat := i.val
            have hi_st_lt : i_st < mX - pX := hi_gap
            have hX_ist : r1X' pX X ⟨i_st, hi_st_lt⟩ = .star := by
              change X ⟨i.val, i.isLt⟩ = .star
              exact (hfc'.2 i.val i.isLt j'.val j'.isLt hrel).trans (by
                have hidx : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj_eq
                rw [hidx]; exact hj_st)
            let d_bc : Int := (i_st : Int) - j_lo
            apply hnb
            refine Or.inr (Or.inr ⟨d_bc, fun i' hi' jj hjj hrel' => ?_, i_st, hi_st_lt, j_lo, by omega,
              by dsimp [d_bc, i_st]; omega, Or.inl ⟨hX_ist, hwY.1⟩⟩)
            have hjj_eq : jj = j_lo + i' - i_st := by dsimp [d_bc] at hrel'; omega
            have hjb : bound ≤ jj := by dsimp [i_st] at *; omega
            have hj_add : jj + step < mY := by dsimp [i_st] at *; omega
            have hpair := hall jj hjb hj_add
            have hX_i' : r1X' pX X ⟨i', hi'⟩ = X ⟨i', by omega⟩ := rfl
            let δ : Int := (i' : Int) - i_st
            have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ, i_st]; omega
            have hδ_hi : δ < (x : Int) := by dsimp [δ, i_st]; omega
            obtain ⟨hj2, hhi2, hj0, hhi0, hY_tr⟩ := htr.2.2 δ hδ_lo (Or.inl hδ_hi)
            have hX_Y : X ⟨i', by omega⟩ = Y ⟨((j : Int) + δ).toNat, hj2⟩ :=
              hfc'.2 i' (by omega) ((j : Int) + δ).toNat hj2 (by dsimp [δ, i_st]; omega)
            have hidx : (⟨((j_hi : Int) + δ).toNat, hhi2⟩ : Fin mY) = ⟨jj + step, hj_add⟩ :=
              Fin.ext (by dsimp [δ, i_st]; omega)
            rw [hidx] at hY_tr
            rw [hX_i', hX_Y, hY_tr]
            exact r1BlockPair_symm hpair
          · have hi_lt : i.val < pX := by rw [hbnd_dL] at hd'_lt; omega
            have hX_i : X ⟨i.val, i.isLt⟩ = .star :=
              (hfc'.2 i.val i.isLt j'.val j'.isLt hrel).trans (by
                have hidx : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj_eq
                rw [hidx]; exact hj_st)
            exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd'_lt hfc'
              (by omega) hi_lt i.isLt hj (by omega) hX_i hj_st
        · by_cases hi_gap : i.val < mX - pX
          · let i_st : Nat := i.val
            have hX_ist : r1X' pX X ⟨i_st, hi_gap⟩ = .star := by
              change X ⟨i.val, i.isLt⟩ = .star
              exact (hfc'.2 i.val i.isLt j'.val j'.isLt hrel).trans (by
                have hidx : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj_eq
                rw [hidx]; exact hj_st)
            let d_bc : Int := (i_st : Int) - j_lo
            apply hnb
            refine Or.inr (Or.inr ⟨d_bc, fun i' hi' jj hjj hrel' => ?_, i_st, hi_gap, j_lo, by omega,
              by dsimp [d_bc, i_st]; omega, Or.inl ⟨hX_ist, hwY.1⟩⟩)
            have hjj_eq : jj = j_lo + i' - i_st := by dsimp [d_bc] at hrel'; omega
            have hjb : bound ≤ jj := by dsimp [i_st] at *; omega
            have hj_add : jj + step < mY := by dsimp [i_st] at *; omega
            have hpair := hall jj hjb hj_add
            have hX_i' : r1X' pX X ⟨i', hi'⟩ = X ⟨i', by omega⟩ := rfl
            let δ : Int := (i' : Int) - i_st
            have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ, i_st]; omega
            have hδ_hi : δ < (x : Int) := by dsimp [δ, i_st]; omega
            obtain ⟨hj2, hhi2, hj0, hhi0, hY_tr⟩ := htr.2.2 δ hδ_lo (Or.inl hδ_hi)
            have hX_Y : X ⟨i', by omega⟩ = Y ⟨((j : Int) + δ).toNat, hj2⟩ :=
              hfcL.2 i' (by omega) ((j : Int) + δ).toNat hj2 (by dsimp [δ, i_st]; rw [hbnd_dL] at hrel ⊢; omega)
            have hidx : (⟨((j_hi : Int) + δ).toNat, hhi2⟩ : Fin mY) = ⟨jj + step, hj_add⟩ :=
              Fin.ext (by dsimp [δ, i_st]; omega)
            rw [hidx] at hY_tr
            rw [hX_i', hX_Y, hY_tr]
            exact r1BlockPair_symm hpair
          · have hi_ge : mX - pX ≤ i.val := by omega
            have hi_lt : i.val < pX := by
              have := htr.2.1; rw [hbnd_dL] at hrel; omega
            have hX_i : X ⟨i.val, i.isLt⟩ = .star :=
              (hfc'.2 i.val i.isLt j'.val j'.isLt hrel).trans (by
                have hidx : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj_eq
                rw [hidx]; exact hj_st)
            exact hnw (Or.inr ⟨i.val, i.isLt, rfl, hi_ge, hi_lt, hX_i, j, htr, Or.inl (by omega)⟩)
        · by_cases hd'_neg : d' < 0
          · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd'_gt hd'_neg hfc'
          · by_cases hd'_0 : d' = 0
            · subst hd'_0
              have hfm_b : FullMatch1 Y bound := by
                intro jj hjj
                have h1 := (hfc'.2 jj (by omega) jj (by omega) (by omega)).symm
                have h2 := hfcL.2 jj (by omega) (jj + bound) hjj (by rw [hbnd_dL]; omega)
                exact h1.trans h2
              exact hnb (r1_blocksCross_of_fmY_step hs_pos hall hj_hi hj_rel (Or.inr hwY)
                (Nat.le_refl bound) hfm_b (Or.inl (by omega)))
            · have hd'_pos : 0 < d' := by omega
              by_cases hi_pX : pX ≤ i.val
              · let i₀ : Nat := i.val - pX
                have hi0_lt : i₀ < mX - pX := by dsimp [i₀]; omega
                have hX_i0 : r1X' pX X ⟨i₀, hi0_lt⟩ = .star := by
                  have hXp := hpX_fm i₀ (by dsimp [i₀]; omega)
                  have hXY := hfc'.2 (i₀ + pX) (by dsimp [i₀]; omega) j'.val j'.isLt (by dsimp [i₀]; omega)
                  change X ⟨i₀, by omega⟩ = .star
                  rw [hXp, hXY]
                  have hidx : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj_eq
                  rw [hidx]; exact hj_st
                let d_bc : Int := (i₀ : Int) - j_lo
                apply hnb
                refine Or.inr (Or.inr ⟨d_bc, fun i' hi' jj hjj hrel' => ?_, i₀, hi0_lt, j_lo, by omega,
                  by dsimp [d_bc, i₀]; omega, Or.inl ⟨hX_i0, hwY.1⟩⟩)
                have hjj_eq : jj = j_lo + i' - i₀ := by dsimp [d_bc] at hrel'; omega
                have hjb : bound ≤ jj := by dsimp [i₀] at *; omega
                have hj_add : jj + step < mY := by dsimp [i₀] at *; omega
                have hpair := hall jj hjb hj_add
                have hXp : r1X' pX X ⟨i', hi'⟩ = X ⟨i' + pX, by omega⟩ := hpX_fm i' (by omega)
                let δ : Int := (i' : Int) - i₀
                have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ, i₀]; omega
                have hδ_hi : δ < (x : Int) := by dsimp [δ, i₀]; omega
                obtain ⟨hj2, hhi2, hj0, hhi0, hY_tr⟩ := htr.2.2 δ hδ_lo (Or.inl hδ_hi)
                have hXY : X ⟨i' + pX, by omega⟩ = Y ⟨((j : Int) + δ).toNat, hj2⟩ :=
                  hfc'.2 (i' + pX) (by omega) ((j : Int) + δ).toNat hj2 (by dsimp [δ, i₀]; omega)
                have hidx : (⟨((j_hi : Int) + δ).toNat, hhi2⟩ : Fin mY) = ⟨jj + step, hj_add⟩ :=
                  Fin.ext (by dsimp [δ, i₀]; omega)
                rw [hidx] at hY_tr
                rw [hXp, hXY, hY_tr]
                exact r1BlockPair_symm hpair
              · have hi_ge : mX - pX ≤ i.val := by have := htr.1; omega
                have hi_lt : i.val < pX := by omega
                have hX_i : X ⟨i.val, i.isLt⟩ = .star :=
                  (hfc'.2 i.val i.isLt j'.val j'.isLt hrel).trans (by
                    have hidx : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj_eq
                    rw [hidx]; exact hj_st)
                exact hnw (Or.inr ⟨i.val, i.isLt, rfl, hi_ge, hi_lt, hX_i, j, htr,
                  Or.inr ⟨d', hd'_pos, hfc', by omega⟩⟩)
    · rcases he with ⟨ia, ib, q', hq'0, hfm', heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨i', j', d₂, hfc₂, hrel₂, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hne := (r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hq'0 hfm' heq).1
        exact hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      · have hne := (r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hq'0 hfm' heq).2
        exact hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      · cases h1
      · cases h1
      · have hi_eq : i'.val = i := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
        subst h2
        have hj₀_lt : j₀ < mY := by have := htr₀.2.1; omega
        rcases Int.lt_trichotomy d₂ dL with hd₂_lt | rfl | hd₂_gt
        · exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd₂_lt hfc₂
            hi_ge hi_lt hi j'.isLt (by omega) hX_st hw'_st
        · rcases hlink with hL | ⟨d₁, hd₁_pos, hfc₁, hrel₁⟩
          · have hj'_eq : j'.val = j₀ := by rw [hbnd_dL] at hrel₂; omega
            exact hnw (Or.inl ⟨j'.val, j'.isLt, rfl, by rw [hj'_eq]; exact htr₀⟩)
          · let q' : Nat := bound + d₁.toNat
            have hq'0 : 0 < q' := by dsimp [q']; omega
            have hfm_q' : FullMatch1 Y q' := by
              intro jj hjj
              have hi_lt' : jj + d₁.toNat < mX := by dsimp [q'] at hjj; omega
              have h1 := (hfc₁.2 (jj + d₁.toNat) hi_lt' jj (by omega) (by omega)).symm
              have h2 := hfcL.2 (jj + d₁.toNat) hi_lt' (jj + q') hjj
                (by dsimp [q']; rw [hbnd_dL]; omega)
              exact h1.trans h2
            exact hfmY_step_close hj₀_lt j'.isLt htr₀ hq'0 hfm_q'
              (Or.inl (by dsimp [q']; rw [hbnd_dL] at hrel₂; omega))
              fun htr' => hnw (Or.inl ⟨j'.val, j'.isLt, rfl, htr'⟩)
        · by_cases hd₂_neg : d₂ < 0
          · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd₂_gt hd₂_neg hfc₂
          · by_cases hd₂_0 : d₂ = 0
            · subst hd₂_0
              have hfm_b : FullMatch1 Y bound := by
                intro jj hjj
                have h1 := (hfc₂.2 jj (by omega) jj (by omega) (by omega)).symm
                have h2 := hfcL.2 jj (by omega) (jj + bound) hjj (by rw [hbnd_dL]; omega)
                exact h1.trans h2
              exact hnb (r1_blocksCross_of_fmY_step hs_pos hall hj_hi hj_rel (Or.inr hwY)
                (Nat.le_refl bound) hfm_b (Or.inl (by omega)))
            · have hd₂_pos : 0 < d₂ := by omega
              rcases hlink with hL | ⟨d₁, hd₁_pos, hfc₁, hrel₁⟩
              · let q' : Nat := bound + d₂.toNat
                have hq'0 : 0 < q' := by dsimp [q']; omega
                have hfm_q' : FullMatch1 Y q' := by
                  intro jj hjj
                  have hi_lt' : jj + d₂.toNat < mX := by dsimp [q'] at hjj; omega
                  have h1 := (hfc₂.2 (jj + d₂.toNat) hi_lt' jj (by omega) (by omega)).symm
                  have h2 := hfcL.2 (jj + d₂.toNat) hi_lt' (jj + q') hjj
                    (by dsimp [q']; rw [hbnd_dL]; omega)
                  exact h1.trans h2
                exact hfmY_step_close hj₀_lt j'.isLt htr₀ hq'0 hfm_q'
                  (Or.inr (by dsimp [q']; rw [hbnd_dL] at hL; omega))
                  fun htr' => hnw (Or.inl ⟨j'.val, j'.isLt, rfl, htr'⟩)
              · by_cases hj'_eq : j'.val = j₀
                · exact hnw (Or.inl ⟨j'.val, j'.isLt, rfl, by rw [hj'_eq]; exact htr₀⟩)
                · by_cases hle_min : min d₁ d₂ ≤ (mX : Int) - mY
                  · let q' : Nat := if j'.val < j₀ then j₀ - j'.val else j'.val - j₀
                    have hq'0 : 0 < q' := by dsimp [q']; split <;> omega
                    have hfm_q' : FullMatch1 Y q' := by
                      intro jj hjj
                      by_cases hcmp : d₁ < d₂
                      · have hj'_lt : j'.val < j₀ := by omega
                        have hq'_eq : q' = j₀ - j'.val := by dsimp [q']; split <;> omega
                        have hhi_lt : jj + d₂.toNat < mX := by omega
                        have h1 := (hfc₂.2 (jj + d₂.toNat) hhi_lt jj (by omega) (by omega)).symm
                        have h2 := hfc₁.2 (jj + d₂.toNat) hhi_lt (jj + q') hjj (by omega)
                        exact h1.trans h2
                      · have hj₀_lt' : j₀ < j'.val := by omega
                        have hq'_eq : q' = j'.val - j₀ := by dsimp [q']; split <;> omega
                        have hhi_lt : jj + d₁.toNat < mX := by omega
                        have h1 := (hfc₁.2 (jj + d₁.toNat) hhi_lt jj (by omega) (by omega)).symm
                        have h2 := hfc₂.2 (jj + d₁.toNat) hhi_lt (jj + q') hjj (by omega)
                        exact h1.trans h2
                    have hstep : j'.val = j₀ + q' ∨ j₀ = j'.val + q' := by
                      dsimp [q']; split
                      · exact Or.inr (by omega)
                      · exact Or.inl (by omega)
                    exact hfmY_step_close hj₀_lt j'.isLt htr₀ hq'0 hfm_q' hstep
                      fun htr' => hnw (Or.inl ⟨j'.val, j'.isLt, rfl, htr'⟩)
                  · have hm₁ : (mX : Int) - mY < d₁ := by omega
                    have hm₂ : (mX : Int) - mY < d₂ := by omega
                    have hd₁_pX : d₁ < (pX : Int) := by omega
                    have hd₂_pX : d₂ < (pX : Int) := by omega
                    rcases hXX with ⟨_, _, _, i_st, hi_st, hX_stp_lo⟩
                    have hX_stp : X ⟨i_st + pX, hi_st⟩ = .star :=
                      (hpX_fm i_st hi_st).symm.trans hX_stp_lo
                    have hsc₁ : StarCrossShift X Y d₁ := by
                      let j_a : Nat := i_st + pX - d₁.toNat
                      have hj_a : j_a < mY := by dsimp [j_a]; omega
                      have hY_a : Y ⟨j_a, hj_a⟩ = .star :=
                        (hfc₁.2 (i_st + pX) hi_st j_a hj_a (by dsimp [j_a]; omega)).symm.trans hX_stp
                      exact ⟨hfc₁, ⟨i_st + pX, hi_st⟩, ⟨j_a, hj_a⟩, by dsimp [j_a]; omega, hX_stp, hY_a⟩
                    have hsc₂ : StarCrossShift X Y d₂ := by
                      let j_a : Nat := i_st + pX - d₂.toNat
                      have hj_a : j_a < mY := by dsimp [j_a]; omega
                      have hY_a : Y ⟨j_a, hj_a⟩ = .star :=
                        (hfc₂.2 (i_st + pX) hi_st j_a hj_a (by dsimp [j_a]; omega)).symm.trans hX_stp
                      exact ⟨hfc₂, ⟨i_st + pX, hi_st⟩, ⟨j_a, hj_a⟩, by dsimp [j_a]; omega, hX_stp, hY_a⟩
                    have hg₁ : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
                    have hg₂ : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
                    rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
                    · exact hgap_uniq d₁ d₂ hlt hsc₁ hsc₂ hg₁ hg₂ (Or.inr (Or.inr ⟨hm₁, hm₂⟩))
                    · omega
                    · exact hgap_uniq d₂ d₁ hgt hsc₂ hsc₁ hg₂ hg₁ (Or.inr (Or.inr ⟨hm₂, hm₁⟩))
      · cases h1

private theorem r1_hno_k_c2_b2_TrapHiCaseA {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {dL d : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hxj_lt : x + j_hi + 1 < mY) (_hjhi_lt_shR : j_hi < mY - 1 - dstar) (_hx_step_pX : x + step < pX)
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p)
    (hd_lt : d < dL) (hfc : FullMatchCross X Y d) (hxd_lt : (x : Int) - d < mY) (hjhi_d : (j_hi : Int) + d < 0)
    (_hp_wit : ∃ p : Nat, 0 < p ∧ p ≤ j_hi ∧ FullMatch1 Y p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False :=
  r1_hno_k_c2_b2_TrapHiCaseA_gen hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall
    hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX' hmin_pref
    hwY hxj_lt hd_lt hfc hxd_lt hjhi_d
    (fun _ => Or.inr (fun ⟨p₀, hp0_pos, hp0_le, hp0_fm, _, hbad⟩ =>
      hbad (hnoY p₀ hp0_pos (by omega) hp0_fm)))
    hnb

private theorem r1_hno_k_c2_b2_noStepY {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0) (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p)
    (hreach_jlo : Reach2 X Y dstar (.inr ⟨j_lo, by omega⟩))
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  obtain ⟨d, hd_lt, hfc, hxd_lt, hjhi_d, hxj_lt, hjhi_lt_shR, hx_step_pX⟩ :=
    r1_hno_k_c2_b2_noStepY_jhi_lt hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg
      hs_pos hall hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
      hx_ge hx_pX hmX' hmin_pref hwY hw hnoY hreach_jlo hnb
  by_cases hp_wit : ∃ p : Nat, 0 < p ∧ p ≤ j_hi ∧ FullMatch1 Y p
  · exact r1_hno_k_c2_b2_TrapHiCaseA hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall
      hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX'
      hmin_pref hwY hxj_lt hjhi_lt_shR hx_step_pX hnoY hd_lt hfc hxd_lt hjhi_d hp_wit hnb
  · refine r1_hno_k_c2_b2_TrapHiNoYp hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall
      hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX'
      hwY (by omega) hjhi_lt_shR hx_step_pX (fun p hp0 hp_lt hfm => ?_) hnb
    have hp_gt : j_hi < p := by
      by_cases hle : p ≤ j_hi
      · exact False.elim (hp_wit ⟨p, hp0, hle, hfm⟩)
      · omega
    have hmY_le := (hnoY p hp0 hp_lt hfm).2
    exact ⟨hp_gt, by omega⟩

private theorem r1_hno_k_c2_open2_bounds {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    mX - pX < p - step ∧ j_hi + (mX - pX) < mY ∧ j_hi < mY - 1 - dstar ∧ x + step < pX := by
  have hmXp_lt : mX - pX < p - step := by
    refine Classical.byContradiction fun hle => ?_
    have hr_pos : 0 < p - step := by omega
    have hrx : p - step ≤ x := by omega
    let m : Nat := x / (p - step)
    have hm1 : 1 ≤ m := Nat.div_pos hrx hr_pos
    have hmr_le : m * (p - step) ≤ x := Nat.div_mul_le_self x (p - step)
    have hdiv := Nat.div_add_mod x (p - step)
    have hcomm : (x / (p - step)) * (p - step) = (p - step) * (x / (p - step)) :=
      Nat.mul_comm (x / (p - step)) (p - step)
    have hmod : x % (p - step) < p - step := Nat.mod_lt x hr_pos
    have hmr_lt : x - m * (p - step) < mX - pX := by dsimp [m]; omega
    exact hnb (r1_blocksCross_of_fmY_r_walk_case2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall
      hj_hi hjlo_eq hj_rel hx_bnd hx_pX hpX_le hbnd_dL hfcL hmin_pref hwY hp_gt hfmY hjlp
      ⟨m, hm1, hmr_le, hmr_lt⟩)
  have hxj_lt : j_hi + (mX - pX) < mY := by omega
  have hd1 := hinv.hd1
  have hjhi_lt_shR : j_hi < mY - 1 - dstar := by omega
  have hx_step_pX : x + step < pX := by
    refine Classical.byContradiction fun hle => ?_
    exact r1_c2_xp_ge_pX_absurd hmy hpX_le hpX_fm hbnd_pos hbnd_dL hfcL hx_bnd hx_pX
      hj_hi hjlo_eq hj_rel hmin_pref hwY (by omega) hfmY hjlp (by omega)
  exact ⟨hmXp_lt, hxj_lt, hjhi_lt_shR, hx_step_pX⟩

private theorem r1_hno_k_c2_caseB_x_lt_p {bound x j_lo p : Nat}
    (hjlo_eq : j_lo = x + bound) (hp0 : 0 < p) (hp_lt : p < bound)
    (hno_mp : ∀ m : Nat, 1 ≤ m → ¬ (bound ≤ m * p ∧ m * p ≤ j_lo)) :
    x < p := by
  refine Classical.byContradiction fun hle => ?_
  have hpx : p ≤ x := by omega
  let m : Nat := (bound + p - 1) / p
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hp0
  have hdiv := Nat.div_add_mod (bound + p - 1) p
  have hcomm : m * p = p * m := Nat.mul_comm m p
  have hmod : (bound + p - 1) % p < p := Nat.mod_lt (bound + p - 1) hp0
  have hmp_ge : bound ≤ m * p := by dsimp [m] at *; omega
  have hmp_le : m * p ≤ j_lo := by dsimp [m] at *; omega
  exact hno_mp m hm1 ⟨hmp_ge, hmp_le⟩

private theorem r1_hno_k_c2_caseB_left_exit {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j j' q' : Nat} {dL : Int}
    (hnqY : ∀ k : Fin mY, Y k ≠ .qmark)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hx_j : x < j) (hj_le : j ≤ j_lo)
    (htr : ∀ δ : Int, -(x : Int) ≤ δ → δ < (mY : Int) - j_hi →
      ∃ (hj2 : ((j : Int) + δ).toNat < mY) (hlo2 : ((j_lo : Int) + δ).toNat < mY),
        0 ≤ (j : Int) + δ ∧ 0 ≤ (j_lo : Int) + δ ∧
        Y ⟨((j : Int) + δ).toNat, hj2⟩ = Y ⟨((j_lo : Int) + δ).toNat, hlo2⟩)
    (hfm' : FullMatch1 Y q') (hj'_eq : j = j' + q') (hj'_le : j' ≤ x) :
    Blocks2 (r1X' pX X) Y c := by
  have hjhi_eq : j_hi = x + bound + step := by omega
  have hj_lt : j < mY := by omega
  let s : Nat := j_hi - j'
  have hs0 : 0 < s := by dsimp [s]; omega
  have hslt : s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs0, hslt, fun jj hjj => ?_, j', by dsimp [s]; omega, ?_⟩)
  · by_cases hj_eq : jj = j'
    · have h1 := hfm' j' (by omega)
      have hidx1 : (⟨j' + q', by omega⟩ : Fin mY) = ⟨j, hj_lt⟩ := Fin.ext hj'_eq.symm
      rw [hidx1] at h1
      obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr 0 (by omega) (by omega)
      have hidxj : (⟨((j : Int) + 0).toNat, hj2⟩ : Fin mY) = ⟨j, hj_lt⟩ := Fin.ext (by simp)
      have hidxlo : (⟨((j_lo : Int) + 0).toNat, hlo2⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext (by simp)
      rw [hidxj, hidxlo] at hY_tr
      have hidx_jj : (⟨jj, by omega⟩ : Fin mY) = ⟨j', by omega⟩ := Fin.ext hj_eq
      have hidx2 : (⟨jj + s, hjj⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp [s]; omega)
      rw [hidx_jj, h1, hY_tr, hidx2]
      refine ⟨hnqY ⟨j_lo, by omega⟩, hnqY ⟨j_hi, hj_hi⟩, ?_⟩
      rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact Or.inr (Or.inl ⟨hlo, hhi⟩)
      · exact Or.inr (Or.inr ⟨hlo, hhi⟩)
    · by_cases hjj_lt : jj < j'
      · have hjq : jj + q' < mY := by omega
        have h1 := hfm' jj hjq
        let δ : Int := (jj : Int) - j'
        have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ]; omega
        have hδ_hi : δ < (mY : Int) - j_hi := by dsimp [δ]; omega
        obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr δ hδ_lo hδ_hi
        have hidxj : (⟨((j : Int) + δ).toNat, hj2⟩ : Fin mY) = ⟨jj + q', hjq⟩ :=
          Fin.ext (by dsimp [δ]; omega)
        rw [hidxj] at hY_tr
        let x' : Nat := x - (j' - jj)
        have hx'_lt : x' < x := by dsimp [x']; omega
        have hmp := hmin_pref x' hx'_lt
        have hfc := hfcL.2 x' (by omega) ((j_lo : Int) + δ).toNat hlo2
          (by rw [hbnd_dL]; dsimp [δ, x']; omega)
        have hidx_hi : (⟨x' + bound + step, by omega⟩ : Fin mY) = ⟨jj + s, hjj⟩ :=
          Fin.ext (by dsimp [x', s]; omega)
        rw [hidx_hi] at hmp
        have heq : Y ⟨jj, by omega⟩ = Y ⟨jj + s, hjj⟩ := h1.trans (hY_tr.trans (hfc.symm.trans hmp))
        exact ⟨hnqY ⟨jj, by omega⟩, hnqY ⟨jj + s, hjj⟩, Or.inl heq⟩
      · let k' : Nat := jj - j'
        have hk'1 : 1 ≤ k' := by dsimp [k']; omega
        have hjq : jj + q' < mY := by dsimp [k', s] at hjj ⊢; omega
        have h1 := hfm' jj hjq
        obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr (k' : Int) (by omega)
          (by dsimp [k', s] at hjj ⊢; omega)
        have hidxj : (⟨((j : Int) + (k' : Int)).toNat, hj2⟩ : Fin mY) = ⟨jj + q', hjq⟩ :=
          Fin.ext (by dsimp [k']; omega)
        rw [hidxj] at hY_tr
        have hjlo_k : bound ≤ j_lo + k' := by omega
        have hjadd : (j_lo + k') + step < mY := by dsimp [k', s] at hjj ⊢; omega
        have hpair := hall (j_lo + k') hjlo_k hjadd
        have hidx1 : (⟨j_lo + k', by omega⟩ : Fin mY) = ⟨((j_lo : Int) + (k' : Int)).toNat, hlo2⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨j_lo + k' + step, hjadd⟩ : Fin mY) = ⟨jj + s, hjj⟩ :=
          Fin.ext (by dsimp [k', s]; omega)
        rw [hidx1, ← hY_tr, ← h1, hidx2] at hpair
        exact hpair
  · have h1 := hfm' j' (by omega)
    have hidx1 : (⟨j' + q', by omega⟩ : Fin mY) = ⟨j, hj_lt⟩ := Fin.ext hj'_eq.symm
    rw [hidx1] at h1
    obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr 0 (by omega) (by omega)
    have hidxj : (⟨((j : Int) + 0).toNat, hj2⟩ : Fin mY) = ⟨j, hj_lt⟩ := Fin.ext (by simp)
    have hidxlo : (⟨((j_lo : Int) + 0).toNat, hlo2⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext (by simp)
    rw [hidxj, hidxlo] at hY_tr
    have hidx2 : (⟨j' + s, by dsimp [s]; omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [h1, hY_tr, hidx2]
    exact hwY

private theorem r1_hno_k_c2_x_lt_p {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hmy : mY ≤ mX)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hfmY : FullMatch1 Y p) :
    x < p := by
  refine Classical.byContradiction fun hle => ?_
  have hpx : p ≤ x := by omega
  let x' : Nat := x - p
  have hx'_lt : x' < x := by dsimp [x']; omega
  have hmp := hmin_pref x' hx'_lt
  have hfc := hfcL.2 x' (by omega) (x' + bound) (by omega) (by rw [hbnd_dL]; omega)
  have hp1 := hfmY (x' + bound) (by omega)
  have hidx1 : (⟨x' + bound + p, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
    Fin.ext (by dsimp [x']; omega)
  rw [hidx1] at hp1
  have hp2 := hfmY (x' + bound + step) (by omega)
  have hidx2 : (⟨x' + bound + step + p, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
    Fin.ext (by dsimp [x']; omega)
  rw [hidx2] at hp2
  have heq : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
    hp1.symm.trans (hfc.symm.trans (hmp.trans hp2))
  rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at heq <;> cases heq

private theorem r1_hno_k_c2_fc_sub_p {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {bound p : Nat} {dL : Int}
    (hp0 : 0 < p) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hfmY : FullMatch1 Y p) :
    FullMatchCross X Y (dL - (p : Int)) := by
  refine ⟨fun _ => by rw [hbnd_dL]; omega, fun i hi j hj hrel => ?_⟩
  have hjb : i + bound < mY := by rw [hbnd_dL] at hrel; omega
  have h1 := hfcL.2 i hi (i + bound) hjb (by rw [hbnd_dL]; omega)
  have hjp : i + bound + p < mY := by rw [hbnd_dL] at hrel; omega
  have h2 := hfmY (i + bound) hjp
  have hidx : (⟨i + bound + p, hjp⟩ : Fin mY) = ⟨j, hj⟩ :=
    Fin.ext (by dsimp; rw [hbnd_dL] at hrel; omega)
  rw [hidx] at h2
  exact h1.trans h2

private theorem r1_hno_k_c2_open1 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hp_lt : p < step) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY) : False := by
  rcases hwY with ⟨hYlo, hYhi⟩ | ⟨_hYlo, hYhi⟩
  · have hXst : X ⟨x, by omega⟩ = .star := by
      rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · rw [hYhi] at h2; cases h2
    exact r1_hno_k_c2_b1_no_jlp_lt hbnd_dL hfcL hsc_dL hdL_neg hgap_dL hgap_uniq
      hx_ge hx_pX hpX_le hjlo_eq hp0 hfmY hjlp hXst hYlo
  · have hxp : x < p := r1_hno_k_c2_x_lt_p hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL hmin_pref
      (Or.inr ⟨_hYlo, hYhi⟩) hp0 hfmY
    have hfc' := r1_hno_k_c2_fc_sub_p hp0 hbnd_dL hfcL hfmY
    let i : Nat := x + step - p
    have hi_ge : mX - pX ≤ i := by dsimp [i]; omega
    have hi_lt : i < pX := by dsimp [i]; omega
    have hi_mX : i < mX := by omega
    have hrel_fc : (i : Int) - (dL - (p : Int)) = (j_hi : Int) := by
      dsimp [i]; rw [hbnd_dL]; omega
    have hrel : (i : Int) = (j_hi : Int) + (dL - (p : Int)) := by omega
    have hXi : X ⟨i, hi_mX⟩ = .star :=
      (hfc'.2 i hi_mX j_hi hj_hi hrel_fc).trans hYhi
    exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL (by omega)
      hfc' hi_ge hi_lt hi_mX hj_hi hrel hXi hYhi

private theorem r1_hno_k_c2_open2_pos_sub {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    (hp0 : 0 < p) (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hp_le_xs : p ≤ x + step)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have ⟨_hmXp_lt, hxj_lt, _hjhi_shR, hx_step_pX⟩ :=
    r1_hno_k_c2_open2_bounds hinv hmy hpX_le hpX_fm hs_pos hall hj_hi hjlo_eq hj_rel
      hbnd_pos hbnd_dL hfcL hx_bnd hx_pX hmX' hmin_pref (Or.inr hwY) hp_gt hfmY hjlp hnb
  have hxp := r1_hno_k_c2_x_lt_p hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL hmin_pref (Or.inr hwY) hp0 hfmY
  have hfc' := r1_hno_k_c2_fc_sub_p hp0 hbnd_dL hfcL hfmY
  let i₀ : Nat := x + step - p
  by_cases hgap : mX - pX ≤ i₀
  · have hi_lt : i₀ < pX := by dsimp [i₀]; omega
    have hi_mX : i₀ < mX := by omega
    have hrel_fc : (i₀ : Int) - (dL - (p : Int)) = (j_hi : Int) := by
      dsimp [i₀]; rw [hbnd_dL]; omega
    have hrel : (i₀ : Int) = (j_hi : Int) + (dL - (p : Int)) := by omega
    have hXi : X ⟨i₀, hi_mX⟩ = .star := (hfc'.2 i₀ hi_mX j_hi hj_hi hrel_fc).trans hwY.2
    exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL (by omega)
      hfc' hgap hi_lt hi_mX hj_hi hrel hXi hwY.2
  · have hi0_lt : i₀ < mX - pX := by omega
    have hX_i0 : r1X' pX X ⟨i₀, hi0_lt⟩ = .star := by
      change X ⟨i₀, by omega⟩ = .star
      exact (hfc'.2 i₀ (by omega) j_hi hj_hi (by dsimp [i₀]; rw [hbnd_dL]; omega)).trans hwY.2
    let d' : Int := -((bound + (p - step) : Nat) : Int)
    apply hnb
    refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hi0_lt, j_lo, by omega,
      by dsimp [d', i₀]; omega, Or.inl ⟨hX_i0, hwY.1⟩⟩)
    have hj_eq : j = i + bound + (p - step) := by dsimp [d'] at hrel; omega
    have hj_step : j + step < mY := by omega
    have hpair := hall j (by omega) hj_step
    have hXY : r1X' pX X ⟨i, hi⟩ = Y ⟨j + step, hj_step⟩ := by
      change X ⟨i, by omega⟩ = Y ⟨j + step, hj_step⟩
      exact hfc'.2 i (by omega) (j + step) hj_step (by rw [hbnd_dL]; omega)
    rw [hXY]
    exact r1BlockPair_symm hpair

private theorem r1_hno_k_c2_open2 {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  rcases hwY with ⟨hYlo, hYhi⟩ | ⟨hYlo, hYhi⟩
  · have hXst : X ⟨x, by omega⟩ = .star := by
      rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · rw [hYhi] at h2; cases h2
    exact r1_hno_k_c2_b1_no_jlp_lt hbnd_dL hfcL hsc_dL hdL_neg hgap_dL hgap_uniq
      hx_ge hx_pX hpX_le hjlo_eq hp0 hfmY hjlp hXst hYlo
  · obtain ⟨_hmXp_lt, hxj_lt_gap, hjhi_lt_shR, hx_step_pX⟩ :=
      r1_hno_k_c2_open2_bounds hinv hmy hpX_le hpX_fm hs_pos hall hj_hi hjlo_eq hj_rel
        hbnd_pos hbnd_dL hfcL hx_ge hx_pX hmX' hmin_pref (Or.inr ⟨hYlo, hYhi⟩) hp_gt hfmY hjlp hnb
    by_cases hp_xs : p ≤ x + step
    · exact r1_hno_k_c2_open2_pos_sub hinv hmy hpX_le hpX_fm hgap_uniq hs_pos hall hj_hi hjlo_eq hj_rel
        hbnd_pos hbnd_dL hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX' hmin_pref ⟨hYlo, hYhi⟩
        hp0 hp_gt hfmY hjlp hp_xs hnb
    · have hxsp : x + step < p := by omega
      by_cases hjhp : j_hi + p < mY
      · exact hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
          hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref (Or.inr ⟨hYlo, hYhi⟩)
          hp0 hfmY (Or.inr (Or.inr (Or.inl (by omega)))))
      · by_cases hsub : ∃ p₀ : Nat, 0 < p₀ ∧ p₀ ≤ j_hi ∧ FullMatch1 Y p₀
        · have hfc' := r1_hno_k_c2_fc_sub_p hp0 hbnd_dL hfcL hfmY
          refine r1_hno_k_c2_b2_TrapHiCaseA_gen hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall
            hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX'
            hmin_pref ⟨hYlo, hYhi⟩ (by omega) (by omega) hfc'
            (by rw [hbnd_dL]; omega) (by rw [hbnd_dL]; omega)
            (fun _ => Or.inr fun ⟨p₀, hp0_pos, hp0_le, hp0_fm, hp0_sub, hbad⟩ => ?_) hnb
          have hbp0 : bound ≤ p₀ := by omega
          by_cases hp0_jlo : p₀ ≤ j_lo
          · exact hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
              hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref (Or.inr ⟨hYlo, hYhi⟩)
              hp0_pos hp0_fm (Or.inr (Or.inl ⟨hbp0, Or.inl hp0_jlo⟩)))
          · by_cases hp0_jlp : j_lo + p₀ < mY
            · exact hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
                hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref (Or.inr ⟨hYlo, hYhi⟩)
                hp0_pos hp0_fm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hp0_le, hp0_jlp⟩))))))
            · exact hbad ⟨by omega, by omega⟩
        · refine r1_hno_k_c2_b2_TrapHiNoYp hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall
            hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX'
            ⟨hYlo, hYhi⟩ (by omega) hjhi_lt_shR hx_step_pX (fun q hq0 hq_lt hq_fm => ?_) hnb
          have hq_gt : j_hi < q := by
            by_cases hle : q ≤ j_hi
            · exact False.elim (hsub ⟨q, hq0, hle, hq_fm⟩)
            · omega
          have hq_mY : mY ≤ j_hi + q := by
            by_cases hlt : j_hi + q < mY
            · exact False.elim (hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall
                hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref
                (Or.inr ⟨hYlo, hYhi⟩) hq0 hq_fm (Or.inr (Or.inr (Or.inl (by omega))))))
            · omega
          exact ⟨hq_gt, hq_mY⟩

private def R1TrapLoC2 {mY q : Nat} (Y : PWord mY q) (x j_lo j : Nat) : Prop :=
  x < j ∧ j ≤ j_lo ∧
  ∀ δ : Int, -(x : Int) ≤ δ → δ < (mY : Int) - j_lo →
    ∃ (hj2 : ((j : Int) + δ).toNat < mY) (hlo2 : ((j_lo : Int) + δ).toNat < mY),
      0 ≤ (j : Int) + δ ∧ 0 ≤ (j_lo : Int) + δ ∧
      Y ⟨((j : Int) + δ).toNat, hj2⟩ = Y ⟨((j_lo : Int) + δ).toNat, hlo2⟩

private theorem r1_hno_k_c2_caseB_trap_lt_bound {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j : Nat} {dL : Int}
    (hx_mX : x ≤ mX) (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hj_lt : j < j_lo) (htr : R1TrapLoC2 Y x j_lo j) : j < bound := by
  refine Classical.byContradiction fun hle => ?_
  have hbj : bound ≤ j := by omega
  have hx_lt : x < j := htr.1
  have hj_le := htr.2.1
  let x₀ : Nat := j - bound
  have hx0_lt : x₀ < x := by dsimp [x₀]; omega
  obtain ⟨hj0, hlo0, _, _, heq0⟩ := htr.2.2 0 (by omega) (by omega)
  have hidx_j0 : (⟨((j : Int) + 0).toNat, hj0⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext (by simp)
  have hidx_lo0 : (⟨((j_lo : Int) + 0).toNat, hlo0⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext (by simp)
  rw [hidx_j0, hidx_lo0] at heq0
  have hfc := hfcL.2 x₀ (by omega) j (by omega) (by dsimp [x₀]; rw [hbnd_dL]; omega)
  have hmp := hmin_pref x₀ hx0_lt
  obtain ⟨hjs, hhis, _, _, heqs⟩ := htr.2.2 (step : Int) (by omega) (by omega)
  have hidx_js : (⟨((j : Int) + (step : Int)).toNat, hjs⟩ : Fin mY) = ⟨x₀ + bound + step, by omega⟩ :=
    Fin.ext (by dsimp [x₀]; omega)
  have hidx_his : (⟨((j_lo : Int) + (step : Int)).toNat, hhis⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx_js, hidx_his] at heqs
  have heq : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
    heq0.symm.trans (hfc.symm.trans (hmp.trans heqs))
  rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at heq <;> cases heq

private theorem r1_hno_k_c2_caseB_trap_step_back {mY q : Nat} {Y : PWord mY q}
    {x j_lo j j' q' : Nat}
    (htr : R1TrapLoC2 Y x j_lo j) (hfm' : FullMatch1 Y q') (hj_eq : j = j' + q') (hx_j' : x < j') :
    R1TrapLoC2 Y x j_lo j' := by
  refine ⟨hx_j', by have := htr.2.1; omega, fun δ hδ_lo hδ_hi => ?_⟩
  obtain ⟨hj2, hlo2, hj0, hlo0, hY_tr⟩ := htr.2.2 δ hδ_lo hδ_hi
  have hj_le := htr.2.1
  have hj'0 : 0 ≤ (j' : Int) + δ := by omega
  have hj'2 : ((j' : Int) + δ).toNat < mY := by omega
  have hj'q : ((j' : Int) + δ).toNat + q' < mY := by omega
  have h1 := hfm' ((j' : Int) + δ).toNat hj'q
  have heq_nat : ((j' : Int) + δ).toNat + q' = ((j : Int) + δ).toNat := by omega
  have hidx : (⟨((j' : Int) + δ).toNat + q', hj'q⟩ : Fin mY) = ⟨((j : Int) + δ).toNat, hj2⟩ :=
    Fin.ext heq_nat
  rw [hidx] at h1
  exact ⟨hj'2, hlo2, hj'0, hlo0, h1.trans hY_tr⟩

private theorem r1_hno_k_c2_caseB_trap_step_fwd {mY q : Nat} {Y : PWord mY q}
    {x j_lo j j' q' : Nat}
    (htr : R1TrapLoC2 Y x j_lo j) (hfm' : FullMatch1 Y q') (hj'_eq : j' = j + q') (hj'_le : j' ≤ j_lo) :
    R1TrapLoC2 Y x j_lo j' := by
  refine ⟨by have := htr.1; omega, hj'_le, fun δ hδ_lo hδ_hi => ?_⟩
  obtain ⟨hj2, hlo2, hj0, hlo0, hY_tr⟩ := htr.2.2 δ hδ_lo hδ_hi
  have hj'0 : 0 ≤ (j' : Int) + δ := by omega
  have hj'2 : ((j' : Int) + δ).toNat < mY := by omega
  have hjq : ((j : Int) + δ).toNat + q' < mY := by omega
  have h1 := hfm' ((j : Int) + δ).toNat hjq
  have heq_nat : ((j : Int) + δ).toNat + q' = ((j' : Int) + δ).toNat := by omega
  have hidx : (⟨((j : Int) + δ).toNat + q', hjq⟩ : Fin mY) = ⟨((j' : Int) + δ).toNat, hj'2⟩ :=
    Fin.ext heq_nat
  rw [hidx] at h1
  exact ⟨hj'2, hlo2, hj'0, hlo0, h1.symm.trans hY_tr⟩

private theorem r1_hno_k_c2_caseB_fwd_past_jlo {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi j j' q' : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hno_jlp_lt : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → mY ≤ j_lo + p)
    (htr : R1TrapLoC2 Y x j_lo j) (hj_lt : j < j_lo)
    (_hq'0 : 0 < q') (hfm' : FullMatch1 Y q') (hj'_eq : j' = j + q') (hj'_lt : j' < mY)
    (hjlo_lt_j' : j_lo < j') (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hx_j := htr.1
  let s : Nat := j_lo - j
  let r : Nat := j' - j_lo
  have hs_pos' : 0 < s := by dsimp [s]; omega
  have hs_lt_bnd : s < bound := by dsimp [s]; omega
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hjlr_lt : j_lo + r < mY := by dsimp [r]; omega
  have hper_r : ∀ (k : Nat), bound ≤ k → (hkr : k + r < mY) → Y ⟨k, by omega⟩ = Y ⟨k + r, hkr⟩ := by
    intro k hk_ge hkr
    let δ : Int := (k : Int) - j_lo
    have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ]; omega
    have hδ_hi : δ < (mY : Int) - j_lo := by dsimp [δ]; omega
    obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr.2.2 δ hδ_lo hδ_hi
    have hidx1 : (⟨((j_lo : Int) + δ).toNat, hlo2⟩ : Fin mY) = ⟨k, by omega⟩ :=
      Fin.ext (by dsimp [δ]; omega)
    have hks : k - s + q' < mY := by dsimp [s, r] at *; omega
    have h1 := hfm' (k - s) hks
    have hidx2 : (⟨((j : Int) + δ).toNat, hj2⟩ : Fin mY) = ⟨k - s, by omega⟩ :=
      Fin.ext (by dsimp [δ, s]; omega)
    have hidx3 : (⟨k - s + q', hks⟩ : Fin mY) = ⟨k + r, hkr⟩ :=
      Fin.ext (by dsimp [s, r]; omega)
    rw [hidx1, hidx2] at hY_tr
    rw [hidx3] at h1
    exact hY_tr.symm.trans h1
  let d : Int := dL - (r : Int)
  have hd_lt : d < dL := by dsimp [d]; omega
  have hfc' : FullMatchCross X Y d := by
    refine ⟨fun _ => by dsimp [d]; rw [hbnd_dL]; omega, fun i hi j₀ hj₀ hrel => ?_⟩
    have hj_b : i + bound < mY := by dsimp [d] at hrel; rw [hbnd_dL] at hrel; omega
    have h1 := hfcL.2 i hi (i + bound) hj_b (by rw [hbnd_dL]; omega)
    have h2 := hper_r (i + bound) (by omega) (by dsimp [d] at hrel; rw [hbnd_dL] at hrel; omega)
    have hidx : (⟨i + bound + r, by dsimp [d] at hrel; rw [hbnd_dL] at hrel; omega⟩ : Fin mY) =
        ⟨j₀, hj₀⟩ := Fin.ext (by dsimp [d] at hrel ⊢; rw [hbnd_dL] at hrel; omega)
    rw [hidx] at h2
    exact h1.trans h2
  rcases hwY with ⟨hYlo, hYhi⟩ | ⟨hYlo, hYhi⟩
  · have hX_st : X ⟨x, by omega⟩ = .star := by
      rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · rw [hYhi] at h2; cases h2
    obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr.2.2 0 (by omega) (by omega)
    have hidx1 : (⟨((j : Int) + 0).toNat, hj2⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext (by simp)
    have hidx2 : (⟨((j_lo : Int) + 0).toNat, hlo2⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext (by simp)
    rw [hidx1, hidx2] at hY_tr
    have h1 := hfm' j (by omega)
    have hidx3 : (⟨j + q', by omega⟩ : Fin mY) = ⟨j_lo + r, hjlr_lt⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hidx3] at h1
    have hY_st : Y ⟨j_lo + r, hjlr_lt⟩ = .star := h1.symm.trans (hY_tr.trans hYlo)
    exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc'
      hx_ge hx_pX (by omega) hjlr_lt (by dsimp [d]; rw [hbnd_dL]; omega) hX_st hY_st
  · have hxd_lt : (x : Int) - d < mY := by dsimp [d]; rw [hbnd_dL]; omega
    have hjhi_d : (j_hi : Int) + d < 0 :=
      r1_hno_k_b2_d_x_jhi_neg hs_pos hmy hall hj_hi hjlo_eq hj_rel hx_ge hbnd_dL hfcL hmin_pref
        hsc_dL hdL_neg hgap_dL hgap_uniq (Or.inr ⟨hYlo, hYhi⟩) hYhi hd_lt hfc' hxd_lt hnb
    refine r1_hno_k_c2_b2_TrapHiCaseA_gen hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall
      hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX' hmin_pref
      ⟨hYlo, hYhi⟩ (by omega) hd_lt hfc' hxd_lt hjhi_d
      (fun _ => Or.inr fun ⟨p₀, hp0_pos, hp0_le, hp0_fm, hp0_sub, hbad⟩ => ?_) hnb
    have hbp0 : bound ≤ p₀ := by omega
    by_cases hp0_jlo : p₀ ≤ j_lo
    · exact hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
        hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref (Or.inr ⟨hYlo, hYhi⟩)
        hp0_pos hp0_fm (Or.inr (Or.inl ⟨hbp0, Or.inl hp0_jlo⟩)))
    · exact hbad ⟨by omega, hno_jlp_lt p₀ hp0_pos (by omega) hp0_fm⟩

private theorem r1_hno_k_c2_caseB_ge_pX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j₀ i : Nat} {d : Int}
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (htr : R1TrapLoC2 Y x j_lo j₀) (hi_ge : pX ≤ i) (hi_lt : i < mX)
    (hfc : FullMatchCross X Y d) (hrel_i : (i : Int) - d = j₀) :
    Blocks2 (r1X' pX X) Y c := by
  let i₀ : Nat := i - pX
  have hi0_lt : i₀ < mX - pX := by dsimp [i₀]; omega
  let d' : Int := (i₀ : Int) - j_hi
  have hj0_le := htr.2.1
  have hj0_gt := htr.1
  refine Or.inr (Or.inr ⟨d', fun i' hi' j hj hrel => ?_, i₀, hi0_lt, j_hi, hj_hi, by dsimp [d']; omega, ?_⟩)
  · let j' : Nat := j - step
    have hj'_eq : (j' : Int) = j_lo + ((i' : Int) - i₀) := by dsimp [j', d'] at hrel ⊢; omega
    have hj'_ge : bound ≤ j' := by dsimp [j', i₀] at hj'_eq ⊢; omega
    have hj'_add : j' + step < mY := by dsimp [j', d'] at hrel ⊢; omega
    have hpair := hall j' hj'_ge hj'_add
    have hidx : (⟨j' + step, hj'_add⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext (by dsimp [j']; omega)
    rw [hidx] at hpair
    let δ : Int := (i' : Int) - i₀
    have hδ_lo : -(x : Int) ≤ δ := by dsimp [δ, i₀]; omega
    have hδ_hi : δ < (mY : Int) - j_lo := by dsimp [δ]; omega
    obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr.2.2 δ hδ_lo hδ_hi
    have hidx_lo : (⟨((j_lo : Int) + δ).toNat, hlo2⟩ : Fin mY) = ⟨j', by omega⟩ :=
      Fin.ext (by dsimp [δ]; omega)
    rw [hidx_lo] at hY_tr
    have hX_per : r1X' pX X ⟨i', hi'⟩ = X ⟨i' + pX, by omega⟩ := hpX_fm i' (by omega)
    have hX_Y : X ⟨i' + pX, by omega⟩ = Y ⟨((j₀ : Int) + δ).toNat, hj2⟩ :=
      hfc.2 (i' + pX) (by omega) ((j₀ : Int) + δ).toNat hj2 (by dsimp [δ, i₀]; omega)
    rw [hX_per, hX_Y, hY_tr]
    exact hpair
  · obtain ⟨hj2, hlo2, _, _, hY_tr⟩ := htr.2.2 0 (by omega) (by omega)
    have hidx_j0 : (⟨((j₀ : Int) + 0).toNat, hj2⟩ : Fin mY) = ⟨j₀, by omega⟩ := Fin.ext (by simp)
    have hidx_lo : (⟨((j_lo : Int) + 0).toNat, hlo2⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext (by simp)
    rw [hidx_j0, hidx_lo] at hY_tr
    have hX_per : r1X' pX X ⟨i₀, hi0_lt⟩ = X ⟨i₀ + pX, by omega⟩ := hpX_fm i₀ (by omega)
    have hX_Y : X ⟨i₀ + pX, by omega⟩ = Y ⟨j₀, by omega⟩ :=
      hfc.2 (i₀ + pX) (by omega) j₀ (by omega) (by dsimp [i₀]; omega)
    rw [hX_per, hX_Y, hY_tr]
    exact hwY

private theorem r1_hno_k_c2_two_pos_cross_gt_diff {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {j₀ j₁ i₁ : Nat} (hj₀ : j₀ < mY) (_hj₁ : j₁ < mY) (hne : j₁ ≠ j₀)
    (_hi₁_ge : mX - pX ≤ i₁) (hi₁_lt : i₁ < pX) (_hi₁_mX : i₁ < mX)
    {d₁ d₂ : Int} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hfc₁ : FullMatchCross X Y d₁) (hfc₂ : FullMatchCross X Y d₂)
    (hrel₁ : (i₁ : Int) - d₁ = j₀) (hrel₂ : (i₁ : Int) - d₂ = j₁)
    (hm₁ : (mX : Int) - mY < d₁) (hm₂ : (mX : Int) - mY < d₂) : False := by
  have hd_ne : d₁ ≠ d₂ := by omega
  have hd₁_pX : d₁ < (pX : Int) := by omega
  have hd₂_pX : d₂ < (pX : Int) := by omega
  rcases hXX with ⟨_, _, _, i_st, hi_st, hX_st⟩
  have hX_stp : X ⟨i_st + pX, hi_st⟩ = .star := (hpX_fm i_st hi_st).symm.trans hX_st
  have hsc₁ : StarCrossShift X Y d₁ := by
    let j' : Nat := i_st + pX - d₁.toNat
    have hj' : j' < mY := by dsimp [j']; omega
    have hY' : Y ⟨j', hj'⟩ = .star :=
      (hfc₁.2 (i_st + pX) hi_st j' hj' (by dsimp [j']; omega)).symm.trans hX_stp
    exact ⟨hfc₁, ⟨i_st + pX, hi_st⟩, ⟨j', hj'⟩, by dsimp [j']; omega, hX_stp, hY'⟩
  have hsc₂ : StarCrossShift X Y d₂ := by
    let j' : Nat := i_st + pX - d₂.toNat
    have hj' : j' < mY := by dsimp [j']; omega
    have hY' : Y ⟨j', hj'⟩ = .star :=
      (hfc₂.2 (i_st + pX) hi_st j' hj' (by dsimp [j']; omega)).symm.trans hX_stp
    exact ⟨hfc₂, ⟨i_st + pX, hi_st⟩, ⟨j', hj'⟩, by dsimp [j']; omega, hX_stp, hY'⟩
  have hg₁ : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
  have hg₂ : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
  rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · exact hgap_uniq d₁ d₂ hlt hsc₁ hsc₂ hg₁ hg₂ (Or.inr (Or.inr ⟨hm₁, hm₂⟩))
  · exact hd_ne heq
  · exact hgap_uniq d₂ d₁ hgt hsc₂ hsc₁ hg₂ hg₁ (Or.inr (Or.inr ⟨hm₂, hm₁⟩))

private def R1QloCaseBC2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (pX x j_lo : Nat)
    (z : VSlot mX mY) : Prop :=
  (∃ j : Nat, ∃ hj : j < mY, z = .inr ⟨j, hj⟩ ∧ R1TrapLoC2 Y x j_lo j) ∨
  (∃ hx : x < mX, z = .inl ⟨x, hx⟩) ∨
  (∃ (i : Nat) (hi : i < mX) (d₁ : Int) (j₀ : Nat), z = .inl ⟨i, hi⟩ ∧ mX - pX ≤ i ∧ i < pX ∧
    (x : Int) < d₁ ∧ FullMatchCross X Y d₁ ∧ (i : Int) - d₁ = j₀ ∧ R1TrapLoC2 Y x j_lo j₀)

private theorem r1_hno_k_c2_QloCaseB_exit {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0) (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hno_jlp_lt : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → mY ≤ j_lo + p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c)
    {v w' : VSlot mX mY} (hv : R1QloCaseBC2 X Y pX x j_lo v) (he : FullMatchEdge X Y v w')
    (hnw : ¬ R1QloCaseBC2 X Y pX x j_lo w') :
    ∃ (d : Int), (∃ hx : x < mX, v = .inl ⟨x, hx⟩) ∧ d < dL ∧ FullMatchCross X Y d ∧
      (x : Int) - d < mY ∧ ∃ hj : ((x : Int) - d).toNat < mY, w' = .inr ⟨((x : Int) - d).toNat, hj⟩ := by
  have hx_mX : x < mX := by omega
  rcases hv with ⟨j, hj, rfl, htr⟩ | ⟨_, rfl⟩ | ⟨i₁, hi₁_mX, d₁, j₀, rfl, hi₁_ge, hi₁_lt, hd₁_gt, hfc₁, hi₁_rel, htr₀⟩
  · rcases he with ⟨i₁, i₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i, j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · have hj₁_eq : j₁.val = j := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      have hj'_eq : j₂.val = j + p := by omega
      by_cases hj₂_le : j₂.val ≤ j_lo
      · exact False.elim (hnw (Or.inl ⟨j₂.val, j₂.isLt, rfl,
          r1_hno_k_c2_caseB_trap_step_fwd htr hfm hj'_eq hj₂_le⟩))
      · by_cases hj_jlo : j = j_lo
        · have := hno_jlp_lt p hp0 (by omega) hfm
          omega
        · have := htr.2.1
          exact False.elim (r1_hno_k_c2_caseB_fwd_past_jlo hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq
            hs_pos hall hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
            hx_ge hx_pX hmX' hmin_pref hwY hw hno_jlp_lt htr (by omega) hp0 hfm hj'_eq j₂.isLt (by omega) hnb)
    · have hj₂_eq : j₂.val = j := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      have hj_eq : j = j₁.val + p := by omega
      by_cases hj₁_le : j₁.val ≤ x
      · exact False.elim (hnb (r1_hno_k_c2_caseB_left_exit (fun jj => hinv.hnq (.inr jj)) hall
          hj_hi hjlo_eq hj_rel hbnd_dL hfcL hx_pX hpX_le hmin_pref hwY htr.1 htr.2.1
          (fun δ h1 h2 => htr.2.2 δ h1 (by omega)) hfm hj_eq hj₁_le))
      · exact False.elim (hnw (Or.inl ⟨j₁.val, j₁.isLt, rfl,
          r1_hno_k_c2_caseB_trap_step_back htr hfm hj_eq (by omega)⟩))
    · cases h1
    · have hj'_eq : j'.val = j := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hj_jlo : j = j_lo
      · subst hj_jlo
        rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
        · by_cases hi_gap : i.val < mX - pX
          · exact False.elim (hnb (r1_blocksCross_of_lt_dL_lo hs_pos hall hj_hi hj_rel hwY
              (by rw [hbnd_dL]; omega) hd_lt hfc (by omega) (by omega)))
          · exact False.elim (r1_hno_k_c2_neg_cross_q_absurd hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL
              hmin_pref hwY hd_lt hfc (i₁ := i.val) (by omega) (by omega) (by omega))
        · have hix : i.val = x := by rw [hbnd_dL] at hrel; omega
          exact False.elim (hnw (Or.inr (Or.inl ⟨hx_mX, congrArg Sum.inl (Fin.ext hix)⟩)))
        · by_cases hd_neg : d < 0
          · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
              hd_gt hd_neg hfc)
          · have hd_0 : 0 ≤ d := by omega
            by_cases hd_le : d ≤ (x : Int)
            · exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd_0 hfc
                (by omega) hj_hi (by omega) hw hd_le))
            · by_cases hi_pX : pX ≤ i.val
              · exact False.elim (hnb (r1_hno_k_c2_dgt_ge_pX hall hj_hi hjlo_eq hj_rel hstep_def
                  hbnd_dL hbnd_pos hx_ge hx_pX hpX_le hpX_fm hwY (by omega) hfc (by omega) (by omega)))
              · exact False.elim (hnw (Or.inr (Or.inr ⟨i.val, i.isLt, d, j, rfl, by omega, by omega,
                  by omega, hfc, by omega, htr⟩)))
      · have hj_lt_jlo : j < j_lo := by have := htr.2.1; omega
        have hj_lt_bnd := r1_hno_k_c2_caseB_trap_lt_bound (by omega) hj_hi hjlo_eq hj_rel hbnd_dL hfcL hmin_pref
          hwY hj_lt_jlo htr
        rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
        · rw [hbnd_dL] at hd_lt; exfalso; omega
        · rw [hbnd_dL] at hrel; exfalso; omega
        · by_cases hd_neg : d < 0
          · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
              hd_gt hd_neg hfc)
          · have hd_0 : 0 ≤ d := by omega
            by_cases hd_le : d ≤ (x : Int)
            · exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd_0 hfc
                (by omega) hj_hi (by omega) hw hd_le))
            · by_cases hi_pX : pX ≤ i.val
              · exact False.elim (hnb (r1_hno_k_c2_caseB_ge_pX hall hj_hi hjlo_eq hj_rel hx_ge
                  hpX_le hpX_fm hwY htr hi_pX i.isLt hfc (by omega)))
              · exact False.elim (hnw (Or.inr (Or.inr ⟨i.val, i.isLt, d, j, rfl, by have := htr.1; omega,
                  by omega, by omega, hfc, by omega, htr⟩)))
  · rcases he with ⟨ia, ib, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi_eq : i.val = x := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · have hj_eq : ((x : Int) - d).toNat = j.val := by omega
        exact ⟨d, ⟨hx_mX, rfl⟩, hd_lt, hfc, by omega, ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq.symm)⟩⟩
      · have hj_eq : j.val = j_lo := by rw [hbnd_dL] at hrel; omega
        have htr_jlo : R1TrapLoC2 Y x j_lo j_lo := ⟨by omega, Nat.le_refl _, fun δ h1 h2 =>
          ⟨by omega, by omega, by omega, by omega, rfl⟩⟩
        exact False.elim (hnw (Or.inl ⟨j_lo, by omega, congrArg Sum.inr (Fin.ext hj_eq), htr_jlo⟩))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · have hd_0 : 0 ≤ d := by omega
          have hd_le : d ≤ (x : Int) := by omega
          exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd_0 hfc
            (by omega) hj_hi (by omega) hw hd_le))
    · cases h1
  · rcases he with ⟨ia, ib, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min hi₁_ge hi₁_lt hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min hi₁_ge hi₁_lt hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi_eq : i.val = i₁ := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      have hi₁_bnd_lt : i₁ + bound < mY → False := by
        intro hib
        let p' : Nat := d₁.toNat + bound
        have hp'0 : 0 < p' := by dsimp [p']; omega
        have hj0p' : j₀ + p' = i₁ + bound := by dsimp [p']; omega
        have hfm' : FullMatch1 Y p' := by
          intro jj hjj
          have hi_lt' : jj + d₁.toNat < mX := by omega
          have h1' : Y ⟨jj, by omega⟩ = X ⟨jj + d₁.toNat, hi_lt'⟩ :=
            (hfc₁.2 (jj + d₁.toNat) hi_lt' jj (by omega) (by omega)).symm
          have h2' : X ⟨jj + d₁.toNat, hi_lt'⟩ = Y ⟨jj + p', hjj⟩ :=
            hfcL.2 (jj + d₁.toNat) hi_lt' (jj + p') hjj (by rw [hbnd_dL]; dsimp [p']; omega)
          exact h1'.trans h2'
        by_cases hj0_jlo : j₀ = j_lo
        · have := hno_jlp_lt p' hp'0 (by omega) hfm'
          omega
        · have hj0_le := htr₀.2.1
          have hj0_gt := htr₀.1
          exact r1_hno_k_c2_caseB_fwd_past_jlo hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq
            hs_pos hall hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
            hx_ge hx_pX hmX' hmin_pref hwY hw hno_jlp_lt htr₀ (by omega) hp'0 hfm' hj0p'.symm
            hib (by omega) hnb
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · exact False.elim (hi₁_bnd_lt (by rw [hbnd_dL] at hd_lt; omega))
      · exact False.elim (hi₁_bnd_lt (by rw [hbnd_dL] at hrel; omega))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · by_cases hd_0 : d = 0
          · subst hd_0
            have hfm_b : FullMatch1 Y bound := by
              intro jj hjj
              have h1' : Y ⟨jj, by omega⟩ = X ⟨jj, by omega⟩ :=
                (hfc.2 jj (by omega) jj (by omega) (by omega)).symm
              have h2' : X ⟨jj, by omega⟩ = Y ⟨jj + bound, hjj⟩ :=
                hfcL.2 jj (by omega) (jj + bound) hjj (by rw [hbnd_dL]; omega)
              exact h1'.trans h2'
            exact False.elim (hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall
              hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref
              hwY hbnd_pos hfm_b (Or.inr (Or.inl ⟨Nat.le_refl _, by omega⟩))))
          · by_cases hj_j0 : j.val = j₀
            · exact False.elim (hnw (Or.inl ⟨j₀, by have := htr₀.2.1; omega,
                congrArg Sum.inr (Fin.ext hj_j0), htr₀⟩))
            · by_cases hle_min : min d₁ d ≤ (mX : Int) - mY
              · have hj0_le := htr₀.2.1
                let p_step : Nat := if j.val < j₀ then j₀ - j.val else j.val - j₀
                have hp_pos : 0 < p_step := by dsimp [p_step]; split <;> omega
                have hp_lt : p_step < mY := by dsimp [p_step]; split <;> omega
                have hfmY : FullMatch1 Y p_step := by
                  intro jj hjj
                  by_cases hcmp : d₁ < d
                  · have hj_lt : j.val < j₀ := by omega
                    have hp_eq : p_step = j₀ - j.val := by dsimp [p_step]; split <;> omega
                    have hi_lt' : jj + d.toNat < mX := by omega
                    have h1' : Y ⟨jj, by omega⟩ = X ⟨jj + d.toNat, hi_lt'⟩ :=
                      (hfc.2 (jj + d.toNat) hi_lt' jj (by omega) (by omega)).symm
                    have h2' : X ⟨jj + d.toNat, hi_lt'⟩ = Y ⟨jj + p_step, hjj⟩ :=
                      hfc₁.2 (jj + d.toNat) hi_lt' (jj + p_step) hjj (by omega)
                    exact h1'.trans h2'
                  · have hj_gt : j₀ < j.val := by omega
                    have hp_eq : p_step = j.val - j₀ := by dsimp [p_step]; split <;> omega
                    have hi_lt' : jj + d₁.toNat < mX := by omega
                    have h1' : Y ⟨jj, by omega⟩ = X ⟨jj + d₁.toNat, hi_lt'⟩ :=
                      (hfc₁.2 (jj + d₁.toNat) hi_lt' jj (by omega) (by omega)).symm
                    have h2' : X ⟨jj + d₁.toNat, hi_lt'⟩ = Y ⟨jj + p_step, hjj⟩ :=
                      hfc.2 (jj + d₁.toNat) hi_lt' (jj + p_step) hjj (by omega)
                    exact h1'.trans h2'
                by_cases hj_lt : j.val < j₀
                · have hp_eq : j₀ = j.val + p_step := by dsimp [p_step]; split <;> omega
                  by_cases hj_x : j.val ≤ x
                  · exact False.elim (hnb (r1_hno_k_c2_caseB_left_exit (fun jj => hinv.hnq (.inr jj)) hall
                      hj_hi hjlo_eq hj_rel hbnd_dL hfcL hx_pX hpX_le hmin_pref hwY htr₀.1 htr₀.2.1
                      (fun δ h1 h2 => htr₀.2.2 δ h1 (by omega)) hfmY hp_eq hj_x))
                  · exact False.elim (hnw (Or.inl ⟨j.val, j.isLt, rfl,
                      r1_hno_k_c2_caseB_trap_step_back htr₀ hfmY hp_eq (by omega)⟩))
                · have hp_eq : j.val = j₀ + p_step := by dsimp [p_step]; split <;> omega
                  by_cases hj_le_lo : j.val ≤ j_lo
                  · exact False.elim (hnw (Or.inl ⟨j.val, j.isLt, rfl,
                      r1_hno_k_c2_caseB_trap_step_fwd htr₀ hfmY hp_eq hj_le_lo⟩))
                  · by_cases hj0_jlo : j₀ = j_lo
                    · have := hno_jlp_lt p_step hp_pos (by omega) hfmY
                      omega
                    · exact False.elim (r1_hno_k_c2_caseB_fwd_past_jlo hinv hmy hpX_le hpX_fm hpX_min hXX
                        hgap_uniq hs_pos hall hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg
                        hgap_dL hx_ge hx_pX hmX' hmin_pref hwY hw hno_jlp_lt htr₀ (by have := htr₀.2.1; omega)
                        hp_pos hfmY hp_eq j.isLt (by omega) hnb)
              · exact False.elim (r1_hno_k_c2_two_pos_cross_gt_diff hpX_le hpX_fm hXX hgap_uniq
                  (by have := htr₀.2.1; omega) j.isLt hj_j0 hi₁_ge hi₁_lt hi₁_mX
                  (by omega) (by omega) hfc₁ hfc hi₁_rel (by omega) (by omega) (by omega))
    · cases h1

private theorem r1_hno_k_c2_caseB {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0) (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hno_jlp_lt : ∀ q : Nat, 0 < q → q < mY → FullMatch1 Y q → mY ≤ j_lo + q)
    (hp0 : 0 < p) (hp_le_jlo : p ≤ j_lo) (hfmY : FullMatch1 Y p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  by_cases hmp : ∃ m : Nat, 1 ≤ m ∧ bound ≤ m * p ∧ m * p ≤ j_lo
  · rcases hmp with ⟨m, hm1, hbm, hmj⟩
    have hmp_pos : 0 < m * p := Nat.mul_pos (by omega) hp0
    have hfm_mp : FullMatch1 Y (m * p) := fun j hj =>
      r1_period_of_prefix (Nat.le_refl mY) (fun i hi => hfmY i hi) m j hj
    exact hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
      hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref hwY
      hmp_pos hfm_mp (Or.inr (Or.inl ⟨hbm, Or.inl hmj⟩)))
  · have hp_lt_bnd : p < bound := by
      refine Classical.byContradiction fun hle => hmp ⟨1, Nat.le_refl _, by omega, by simpa using hp_le_jlo⟩
    have hx_lt_p := r1_hno_k_c2_caseB_x_lt_p hjlo_eq hp0 hp_lt_bnd fun m hm1 => fun h => hmp ⟨m, hm1, h⟩
    have htr_jlo : R1TrapLoC2 Y x j_lo j_lo := ⟨by omega, Nat.le_refl _, fun δ _ _ =>
      ⟨by omega, by omega, by omega, by omega, rfl⟩⟩
    have hQ_jlo : R1QloCaseBC2 X Y pX x j_lo (.inr ⟨j_lo, by omega⟩) :=
      Or.inl ⟨j_lo, by omega, rfl, htr_jlo⟩
    rcases hwY with ⟨hYlo, hYhi⟩ | ⟨hYlo, hYhi⟩
    · have hjlo_lt_shR : j_lo < mY - 1 - dstar :=
        r1_hno_k_c2_b1_jlo_lt_shR hinv.hmin hs_pos hj_hi hjlo_eq hj_rel hbnd_dL hfcL
          hx_ge hx_pX hpX_le hmX' hmin_pref hYlo
      have hQ_gt : ∀ z : VSlot mX mY, R1QloCaseBC2 X Y pX x j_lo z → dstar < vslotDist2 mX mY z := by
        intro z hz
        rcases hz with ⟨j, hj, rfl, htr⟩ | ⟨_, rfl⟩ | ⟨i₁, _, _, _, rfl, hi₁_ge, hi₁_lt, _, _, _, _⟩
        · have := htr.1; have := htr.2.1; dsimp [vslotDist2, slotDist]; omega
        · dsimp [vslotDist2, slotDist]; omega
        · dsimp [vslotDist2, slotDist]; omega
      have hXst : X ⟨x, by omega⟩ = .star := by
        rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · rw [hYhi] at h2; cases h2
      rcases hinv.hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
      have hnotQ_u0 : ¬ R1QloCaseBC2 X Y pX x j_lo u₀ := fun hQ => by
        have := hQ_gt u₀ hQ; omega
      have hsc := hinv.hsconn (.inr ⟨j_lo, by omega⟩) u₀ hYlo hu₀_st
      obtain ⟨v, w', hpath, he, hnw, _, hw'_st⟩ :=
        r1_starConn_exit_edge hsc (R1QloCaseBC2 X Y pX x j_lo) hQ_jlo hnotQ_u0
      obtain ⟨d, ⟨hx_mX, rfl⟩, hd_lt, hfc, _, hj', rfl⟩ :=
        r1_hno_k_c2_QloCaseB_exit hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg hs_pos hall
          hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
          hx_ge hx_pX hmX' hmin_pref (Or.inl ⟨hYlo, hYhi⟩) hw hno_jlp_lt hnb
          (r1_edgePath_end hpath) he hnw
      exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
        hx_ge hx_pX hx_mX hj' (by omega) hXst hw'_st
    · have hjhi_dist := hinv.hmin.2 (.inr ⟨j_hi, hj_hi⟩) hYhi
      have hjlo_lt_shR : j_lo < mY - 1 - dstar := by dsimp [vslotDist2, slotDist] at hjhi_dist; omega
      have hQ_gt : ∀ z : VSlot mX mY, R1QloCaseBC2 X Y pX x j_lo z → dstar < vslotDist2 mX mY z := by
        intro z hz
        rcases hz with ⟨j, hj, rfl, htr⟩ | ⟨_, rfl⟩ | ⟨i₁, _, _, _, rfl, hi₁_ge, hi₁_lt, _, _, _, _⟩
        · have := htr.1; have := htr.2.1; dsimp [vslotDist2, slotDist]; omega
        · dsimp [vslotDist2, slotDist]; omega
        · dsimp [vslotDist2, slotDist]; omega
      have hreach_jlo : Reach2 X Y dstar (.inr ⟨j_lo, by omega⟩) :=
        hinv.hreach (.inr ⟨j_lo, by omega⟩) (by
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hYlo
          · exact Or.inr (Or.inl hYlo)
          · exact Or.inr (Or.inr (Or.inl hYlo))
          · exact Or.inr (Or.inr (Or.inr hYlo)))
      obtain ⟨v, w', hpath, he, hnw, _⟩ :=
        r1_reach2_exit_edge hreach_jlo (R1QloCaseBC2 X Y pX x j_lo) hQ_gt hQ_jlo
      obtain ⟨d, _, hd_lt, hfc, hxd_lt, _⟩ :=
        r1_hno_k_c2_QloCaseB_exit hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg hs_pos hall
          hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
          hx_ge hx_pX hmX' hmin_pref (Or.inr ⟨hYlo, hYhi⟩) hw hno_jlp_lt hnb
          (r1_edgePath_end hpath) he hnw
      have hjhi_d : (j_hi : Int) + d < 0 :=
        r1_hno_k_b2_d_x_jhi_neg hs_pos hmy hall hj_hi hjlo_eq hj_rel hx_ge hbnd_dL hfcL hmin_pref
          hsc_dL hdL_neg hgap_dL hgap_uniq (Or.inr ⟨hYlo, hYhi⟩) hYhi hd_lt hfc hxd_lt hnb
      refine r1_hno_k_c2_b2_TrapHiCaseA_gen hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall
        hj_hi hjlo_eq hj_rel hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX' hmin_pref
        ⟨hYlo, hYhi⟩ (by omega) hd_lt hfc hxd_lt hjhi_d
        (fun _ => Or.inr fun ⟨p₀, hp0_pos, hp0_le, hp0_fm, hp0_sub, hbad⟩ => ?_) hnb
      have hbp0 : bound ≤ p₀ := by omega
      by_cases hp0_jlo : p₀ ≤ j_lo
      · exact hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
          hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref (Or.inr ⟨hYlo, hYhi⟩)
          hp0_pos hp0_fm (Or.inr (Or.inl ⟨hbp0, Or.inl hp0_jlo⟩)))
      · exact hbad ⟨by omega, hno_jlp_lt p₀ hp0_pos (by omega) hp0_fm⟩

private theorem r1_hno_k_c2_absurd {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0) (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta) (hbnd_dL : dL = -(bound : Int)) (hbnd_pos : 1 ≤ bound)
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  by_cases hex_lt : ∃ p : Nat, 0 < p ∧ p < mY ∧ FullMatch1 Y p ∧ j_lo + p < mY
  · rcases hex_lt with ⟨p, hp0, hp_lt, hfmY, hjlp⟩
    rcases Nat.lt_trichotomy p step with hp_lt_s | rfl | hp_gt_s
    · exact r1_hno_k_c2_open1 hmy hpX_le hgap_uniq hj_hi hjlo_eq hj_rel hbnd_pos hbnd_dL
        hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmin_pref hwY hw hp0 hp_lt_s hfmY hjlp
    · exact hnb (r1_hno_k_fmY_safe_c2 hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
        hx_ge hx_pX hpX_le hmy hpX_fm hbnd_pos hbnd_dL hfcL hmin_pref hwY hp0 hfmY
        (Or.inl (Nat.dvd_refl p)))
    · exact r1_hno_k_c2_open2 hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hs_pos hall hj_hi hjlo_eq
        hj_rel hbnd_pos hbnd_dL hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX' hmin_pref hwY hw
        hp0 hp_gt_s hfmY hjlp hnb
  · have hno_jlp_lt : ∀ q : Nat, 0 < q → q < mY → FullMatch1 Y q → mY ≤ j_lo + q := by
      intro q hq0 hq_lt hq_fm
      refine Classical.byContradiction fun hlt => hex_lt ⟨q, hq0, hq_lt, hq_fm, by omega⟩
    by_cases hex_le : ∃ p : Nat, 0 < p ∧ p ≤ j_lo ∧ FullMatch1 Y p
    · rcases hex_le with ⟨p, hp0, hp_le, hfmY⟩
      exact r1_hno_k_c2_caseB hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg hs_pos hall
        hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
        hx_ge hx_pX hmX' hmin_pref hwY hw hc hno_jlp_lt hp0 hp_le hfmY hnb
    · have hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p := by
        intro p hp0 hp_lt hfmY
        refine ⟨Classical.byContradiction fun hle => hex_le ⟨p, hp0, by omega, hfmY⟩,
          hno_jlp_lt p hp0 hp_lt hfmY⟩
      rcases hwY with ⟨hYlo, hYhi⟩ | ⟨hYlo, hYhi⟩
      · have hw1 : X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c := by
          rcases hw with ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact ⟨h1, h2⟩
          · rw [hYhi] at h2; cases h2
        exact r1_hno_k_c2_b1_noStepY hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg
          hs_pos hall hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
          hx_ge hx_pX hmX' hmin_pref ⟨hYlo, hYhi⟩ hw1 hnoY hnb
      · have hw2 : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star := by
          rcases hw with ⟨_, h2⟩ | ⟨h1, h2⟩
          · rw [hYhi] at h2; cases h2
          · exact ⟨h1, h2⟩
        have hreach_jlo : Reach2 X Y dstar (.inr ⟨j_lo, by omega⟩) :=
          hinv.hreach (.inr ⟨j_lo, by omega⟩) (by
            rcases hc with rfl | rfl | rfl | rfl
            · exact Or.inl hYlo
            · exact Or.inr (Or.inl hYlo)
            · exact Or.inr (Or.inr (Or.inl hYlo))
            · exact Or.inr (Or.inr (Or.inr hYlo)))
        exact r1_hno_k_c2_b2_noStepY hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg
          hs_pos hall hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos hfcL hsc_dL hdL_neg hgap_dL
          hx_ge hx_pX hmX' hmin_pref ⟨hYlo, hYhi⟩ hw2 hnoY hreach_jlo hnb

private theorem r1_hno_k_c3_step_walk {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL : Int}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hm_ex : ∃ m : Nat, 1 ≤ m ∧ m * step ≤ x ∧ x - m * step < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  obtain ⟨m, hm1, hmr_le, hmr_lt, hm_prev, hm_mul⟩ :=
    r1_min_step_back (x := x) (r := step) (l := mX - pX) hs_pos hx_ge hm_ex
  have hper_step : ∀ (t k : Nat) (htk : t + k * step < x + step),
      Y ⟨t + bound, by have := Nat.le_add_right t (k * step); omega⟩ =
      Y ⟨t + bound + k * step, by omega⟩ := by
    intro t k htk
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * step = k * step + step := Nat.succ_mul k step
      have htk1 : t + k * step < x := by rw [hmul] at htk; omega
      have h1 := ih (by omega)
      have hmp := hmin_pref (t + k * step) htk1
      have hidx_mp : (⟨t + k * step + bound, by omega⟩ : Fin mY) =
          ⟨t + bound + k * step, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx_mp] at hmp
      have hfc := hfcL.2 (t + k * step) (by omega) (t + k * step + bound + step) (by omega)
        (by rw [hbnd_dL]; omega)
      have hidx : (⟨t + k * step + bound + step, by omega⟩ : Fin mY) =
          ⟨t + bound + (k + 1) * step, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hfc
      exact h1.trans (hmp.symm.trans hfc)
  let i₀ : Nat := x - m * step
  have hi0_lt : i₀ < mX - pX := hmr_lt
  let d' : Int := (i₀ : Int) - (j_hi : Int)
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hi0_lt, j_hi, hj_hi,
    by dsimp [d']; omega, ?_⟩)
  · have hprev_mul_le : (m - 1) * step + step ≤ x := by rw [← hm_mul]; exact hmr_le
    have hmp_i := hmin_pref i (by omega)
    have him_lt : i + m * step < x + step := by rw [hm_mul]; omega
    have hper_i := hper_step i m him_lt
    have hb_j : bound ≤ i + bound + m * step := by omega
    have hadd_j : (i + bound + m * step) + step < mY := by dsimp [d', i₀] at hrel; omega
    have hbp := hall (i + bound + m * step) hb_j hadd_j
    have hidx_r : (⟨i + bound + m * step + step, hadd_j⟩ : Fin mY) = ⟨j, hj⟩ :=
      Fin.ext (by dsimp [d', i₀] at hrel ⊢; omega)
    rw [hidx_r] at hbp
    change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
    rw [hmp_i, hper_i]
    exact hbp
  · have hmp0 := hmin_pref i₀ (by omega)
    have hper0 := hper_step i₀ m (by omega)
    have hidx0 : (⟨i₀ + bound + m * step, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp [i₀]; omega)
    rw [hidx0] at hper0
    change (X ⟨i₀, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (X ⟨i₀, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    rw [hmp0, hper0]
    exact hwY

private theorem r1_hno_k_c3_cross_gap_fmY {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (hXX : StarXXShift X dstar pX) (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {i : Nat} (hg1 : mX - pX ≤ i) (hg2 : i < pX)
    {d₁ d₂ : Int} (hne : d₁ ≠ d₂) (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {j₁ j₂ : Nat} (hj1 : j₁ < mY) (hj2 : j₂ < mY)
    (hr1 : (i : Int) - d₁ = (j₁ : Int)) (hr2 : (i : Int) - d₂ = (j₂ : Int)) :
    FullMatch1 Y (Int.natAbs (d₁ - d₂)) := by
  have hgap1 : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
  have hgap2 : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
  have hsc1 := fullMatchCross_hitsGap_is_star hXX hstarY hfc1 hgap1
  have hsc2 := fullMatchCross_hitsGap_is_star hXX hstarY hfc2 hgap2
  have hmid : ∀ (da db : Int), da < db → FullMatchCross X Y da → FullMatchCross X Y db →
      0 ≤ da → db ≤ (mX : Int) - mY → FullMatch1 Y (db - da).toNat := by
    intro da db hlt ha hb hda0 hdbm v hv
    let p : Nat := (db - da).toNat
    have hp_eq : p = (db - da).toNat := rfl
    let ix : Nat := v + db.toNat
    have hix_lt : ix < mX := by dsimp [ix, p] at hv ⊢; omega
    have h1 := hb.2 ix hix_lt v (by omega) (by dsimp [ix]; omega)
    have h2 := ha.2 ix hix_lt (v + p) hv (by dsimp [ix, p]; omega)
    exact h1.symm.trans h2
  by_cases hlt : d₁ < d₂
  · have hnat : Int.natAbs (d₁ - d₂) = (d₂ - d₁).toNat := by omega
    rw [hnat]
    by_cases hsr : SameRegion mX mY d₁ d₂
    · by_cases hpos : 0 ≤ d₁ ∧ d₂ ≤ (mX : Int) - mY
      · exact hmid d₁ d₂ hlt hfc1 hfc2 hpos.1 hpos.2
      · exfalso
        exact hgap_uniq d₁ d₂ hlt hsc1 hsc2 hgap1 hgap2 hsr
    · exact fullMatchCross_diff_region_makes_fmY hmy hlt hfc1 hfc2 hsr
  · have hgt : d₂ < d₁ := by omega
    have hnat : Int.natAbs (d₁ - d₂) = (d₁ - d₂).toNat := by omega
    rw [hnat]
    by_cases hsr : SameRegion mX mY d₂ d₁
    · by_cases hpos : 0 ≤ d₂ ∧ d₁ ≤ (mX : Int) - mY
      · exact hmid d₂ d₁ hgt hfc2 hfc1 hpos.1 hpos.2
      · exfalso
        exact hgap_uniq d₂ d₁ hgt hsc2 hsc1 hgap2 hgap1 hsr
    · exact fullMatchCross_diff_region_makes_fmY hmy hgt hfc2 hfc1 hsr

private theorem r1_fullMatch1_add_mul {mY q : Nat} {Y : PWord mY q} {p : Nat}
    (hp : FullMatch1 Y p) (k a : Nat) (hak : a + k * p < mY) :
    Y ⟨a, by omega⟩ = Y ⟨a + k * p, hak⟩ := by
  induction k generalizing a with
  | zero => exact congrArg Y (Fin.ext (by dsimp; omega))
  | succ k ih =>
    have hmul : (k + 1) * p = p + k * p := by rw [Nat.succ_mul]; omega
    have h1 := hp a (by omega)
    have h2 := ih (a + p) (by omega)
    have hidx : (⟨a + p + k * p, by omega⟩ : Fin mY) = ⟨a + (k + 1) * p, hak⟩ :=
      Fin.ext (by dsimp; omega)
    exact h1.trans (h2.trans (congrArg Y hidx))

private inductive R1YEq {mY q : Nat} (Y : PWord mY q) : Nat → Nat → Prop
  | refl {a : Nat} (ha : a < mY) : R1YEq Y a a
  | symm {a b : Nat} : R1YEq Y a b → R1YEq Y b a
  | trans {a b c : Nat} : R1YEq Y a b → R1YEq Y b c → R1YEq Y a c
  | step {j p : Nat} (hp0 : 0 < p) (hpmY : p < mY) (hfm : FullMatch1 Y p)
      (hjp : j + p < mY) : R1YEq Y j (j + p)

private theorem r1YEq_lt {mY q : Nat} {Y : PWord mY q} {a b : Nat}
    (h : R1YEq Y a b) : a < mY ∧ b < mY := by
  induction h with
  | refl ha => exact ⟨ha, ha⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | step _ _ _ hjp => exact ⟨by omega, hjp⟩

private theorem r1YEq_sound {mY q : Nat} {Y : PWord mY q} {a b : Nat}
    (h : R1YEq Y a b) : ∀ ha : a < mY, ∀ hb : b < mY, Y ⟨a, ha⟩ = Y ⟨b, hb⟩ := by
  induction h with
  | refl ha =>
    intro ha' hb'
    exact congrArg Y (Fin.ext rfl)
  | symm _ ih =>
    intro ha hb
    exact (ih hb ha).symm
  | @trans x y z hxy hyz ih1 ih2 =>
    intro hx hz
    have hy : y < mY := (r1YEq_lt hxy).2
    exact (ih1 hx hy).trans (ih2 hy hz)
  | @step j p _ _ hfm hjp =>
    intro ha hb
    have h1 := hfm j hjp
    exact (congrArg Y (Fin.ext rfl)).trans (h1.trans (congrArg Y (Fin.ext rfl)))

/-! ### Dual Local-Window Traps `T_lo` and `T_hi` -/

private structure R1TYEq {mY q : Nat} (Y : PWord mY q) (rem j_t j : Nat) : Prop where
  lo_le : rem ≤ j
  hi_le : j + rem ≤ mY
  ryeq : R1YEq Y j_t j
  back : ∀ s : Nat, s < rem → (hs1 : j - s < mY) → (hs2 : j_t - s < mY) →
    Y ⟨j - s, hs1⟩ = Y ⟨j_t - s, hs2⟩
  fwd : ∀ t : Nat, t < rem → (ht1 : j + t < mY) → (ht2 : j_t + t < mY) →
    Y ⟨j + t, ht1⟩ = Y ⟨j_t + t, ht2⟩

private theorem r1TYEq_refl {mY q : Nat} {Y : PWord mY q} {rem j_t : Nat}
    (hrem_pos : 0 < rem) (h1 : rem ≤ j_t) (h2 : j_t + rem ≤ mY) :
    R1TYEq Y rem j_t j_t :=
  ⟨h1, h2, .refl (by omega), fun _ _ _ _ => congrArg Y (Fin.ext rfl),
    fun _ _ _ _ => congrArg Y (Fin.ext rfl)⟩

private theorem r1TYEq_step_fmY {mY q : Nat} {Y : PWord mY q} {rem j_t j j' p : Nat}
    (hrem_pos : 0 < rem)
    (hT : R1TYEq Y rem j_t j) (hp0 : 0 < p) (hpmY : p < mY) (hfm : FullMatch1 Y p)
    (hrel : j' = j + p ∨ j = j' + p) (h1 : rem ≤ j') (h2 : j' + rem ≤ mY) :
    R1TYEq Y rem j_t j' := by
  have hlo := hT.lo_le
  have hhi := hT.hi_le
  have hjt_lt : j_t < mY := (r1YEq_lt hT.ryeq).1
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rcases hrel with rfl | rfl
    · exact .trans hT.ryeq (.step hp0 hpmY hfm (by omega))
    · exact .trans hT.ryeq (.symm (.step hp0 hpmY hfm (by omega)))
  · intro s hs hs1 hs2
    have hb := hT.back s hs (by omega) hs2
    rcases hrel with rfl | rfl
    · have hEq := hfm (j - s) (by omega)
      have hidx : (⟨(j - s) + p, by omega⟩ : Fin mY) = ⟨(j + p) - s, hs1⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hEq
      exact hEq.symm.trans hb
    · have hEq := hfm (j' - s) (by omega)
      have hidx : (⟨(j' - s) + p, by omega⟩ : Fin mY) = ⟨(j' + p) - s, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hEq
      exact hEq.trans hb
  · intro t ht ht1 ht2
    have hf := hT.fwd t ht (by omega) ht2
    rcases hrel with rfl | rfl
    · have hEq := hfm (j + t) (by omega)
      have hidx : (⟨(j + t) + p, by omega⟩ : Fin mY) = ⟨(j + p) + t, ht1⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hEq
      exact hEq.symm.trans hf
    · have hEq := hfm (j' + t) (by omega)
      have hidx : (⟨(j' + t) + p, by omega⟩ : Fin mY) = ⟨(j' + p) + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hEq
      exact hEq.trans hf

private def R1TC3 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (pX rem j_t : Nat) : VSlot mX mY → Prop
  | .inr j => R1TYEq Y rem j_t j.val
  | .inl i => rem ≤ i.val ∧ i.val < pX ∧
      ∃ (j₀ : Nat) (d : Int), R1TYEq Y rem j_t j₀ ∧ FullMatchCross X Y d ∧
        (i.val : Int) - d = (j₀ : Int)

private theorem r1_hno_k_c3_Tlo_cross_lt_mXp {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j i : Nat} {d : Int}
    (hpX_le : pX ≤ mX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hT : R1TYEq Y (mX - pX) j_lo j)
    (hfc : FullMatchCross X Y d) (hi_lt : i < mX - pX) (hrel : (i : Int) - d = (j : Int)) :
    BlocksCross (r1X' pX X) Y c ((i : Int) - (j_hi : Int)) := by
  have hlo := hT.lo_le
  have hhi := hT.hi_le
  refine ⟨?_, ?_⟩
  · intro k hk y hy hrel'
    by_cases hik : i ≤ k
    · let t : Nat := k - i
      have ht_lt : t < mX - pX := by dsimp [t]; omega
      have hjt_lt : j + t < mY := by omega
      have hjlot_lt : j_lo + t < mY := by dsimp [t]; omega
      have h1 := hfc.2 k (by omega) (j + t) hjt_lt (by dsimp [t]; omega)
      have h2 := hT.fwd t ht_lt hjt_lt hjlot_lt
      have h3 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [t]; omega)
      rw [hidx] at h3
      have hX_eq : (r1X' pX X) ⟨k, hk⟩ = Y ⟨j_lo + t, hjlot_lt⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨k, hk⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact h3
    · let s : Nat := i - k
      have hs_lt : s < mX - pX := by dsimp [s]; omega
      have hjs_lt : j - s < mY := by omega
      have hjlos_lt : j_lo - s < mY := by omega
      have h1 := hfc.2 k (by omega) (j - s) hjs_lt (by dsimp [s]; omega)
      have h2 := hT.back s hs_lt hjs_lt hjlos_lt
      have h3 := hall (j_lo - s) (by omega) (by omega)
      have hidx : (⟨j_lo - s + step, by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [s]; omega)
      rw [hidx] at h3
      have hX_eq : (r1X' pX X) ⟨k, hk⟩ = Y ⟨j_lo - s, hjlos_lt⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨k, hk⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact h3
  · refine ⟨i, hi_lt, j_hi, hj_hi, by omega, ?_⟩
    have h1 := hfc.2 i (by omega) j (by omega) hrel
    have h2 := hT.back 0 (by omega) (by omega) (by omega)
    have hidx1 : (⟨j - 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
    have hidx2 : (⟨j_lo - 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
    rw [hidx1, hidx2] at h2
    have hX_eq : (r1X' pX X) ⟨i, hi_lt⟩ = Y ⟨j_lo, by omega⟩ := h1.trans h2
    rw [hX_eq]
    exact hwY

private theorem r1_hno_k_c3_Tlo_cross_ge_pX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j i : Nat} {d : Int}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hT : R1TYEq Y (mX - pX) j_lo j)
    (hfc : FullMatchCross X Y d) (hi_ge : pX ≤ i) (hi_mX : i < mX) (hrel : (i : Int) - d = (j : Int)) :
    BlocksCross (r1X' pX X) Y c (((i - pX : Nat) : Int) - (j_hi : Int)) := by
  have hlo := hT.lo_le
  have hhi := hT.hi_le
  let i₀ : Nat := i - pX
  let δ : Int := (i₀ : Int) - (j_hi : Int)
  refine ⟨?_, ?_⟩
  · intro i' hi' y hy hrel'
    by_cases hi'0 : i' < i₀
    · let s₀ : Nat := i₀ - i'
      have hs0_lt : s₀ < mX - pX := by dsimp [s₀, i₀]; omega
      have hjs_lt : j - s₀ < mY := by omega
      have hjlos_lt : j_lo - s₀ < mY := by omega
      have h1 := hpX_fm i' (by dsimp [i₀] at hi'0; omega)
      have h2 := hfc.2 (i' + pX) (by dsimp [i₀] at hi'0; omega) (j - s₀) hjs_lt
        (by dsimp [s₀, i₀]; omega)
      have h3 := hT.back s₀ hs0_lt hjs_lt hjlos_lt
      have h4 := hall (j_lo - s₀) (by omega) (by dsimp [s₀, δ] at *; omega)
      have hidx4 : (⟨j_lo - s₀ + step, by dsimp [s₀, δ] at *; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [s₀, δ] at *; omega)
      rw [hidx4] at h4
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_lo - s₀, hjlos_lt⟩ := h1.trans (h2.trans h3)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact h4
    · let t : Nat := i' - i₀
      have ht_lt : t < mX - pX := by dsimp [t, i₀]; omega
      have hjt_lt : j + t < mY := by omega
      have hjlot_lt : j_lo + t < mY := by dsimp [t, δ] at *; omega
      have h1 := hpX_fm i' (by omega)
      have h2 := hfc.2 (i' + pX) (by omega) (j + t) hjt_lt (by dsimp [t, i₀]; omega)
      have h3 := hT.fwd t ht_lt hjt_lt hjlot_lt
      have h4 := hall (j_lo + t) (by omega) (by dsimp [t, δ] at *; omega)
      have hidx4 : (⟨j_lo + t + step, by dsimp [t, δ] at *; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [t, δ] at *; omega)
      rw [hidx4] at h4
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_lo + t, hjlot_lt⟩ := h1.trans (h2.trans h3)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact h4
  · refine ⟨i₀, by dsimp [i₀]; omega, j_hi, hj_hi,
      by change ((i₀ : Int) - ((i₀ : Int) - (j_hi : Int)) = (j_hi : Int)); omega, ?_⟩
    have h1 := hpX_fm i₀ (by dsimp [i₀]; omega)
    have hidx1 : (⟨i₀ + pX, by dsimp [i₀]; omega⟩ : Fin mX) = ⟨i, hi_mX⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hidx1] at h1
    have h2 := hfc.2 i hi_mX j (by omega) hrel
    have h3 := hT.back 0 (by omega) (by omega) (by omega)
    have hidx3a : (⟨j - 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
    have hidx3b : (⟨j_lo - 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
    rw [hidx3a, hidx3b] at h3
    have hX_eq : (r1X' pX X) ⟨i₀, by dsimp [i₀]; omega⟩ = Y ⟨j_lo, by omega⟩ := h1.trans (h2.trans h3)
    rw [hX_eq]
    exact hwY

private theorem r1_hno_k_c3_Thi_cross_lt_mXp {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j i : Nat} {d : Int}
    (hpX_le : pX ≤ mX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hjhi_rem : j_hi + (mX - pX) ≤ mY)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hT : R1TYEq Y (mX - pX) j_hi j)
    (hfc : FullMatchCross X Y d) (hi_lt : i < mX - pX) (hrel : (i : Int) - d = (j : Int)) :
    BlocksCross (r1X' pX X) Y c ((i : Int) - (j_lo : Int)) := by
  have hlo := hT.lo_le
  have hhi := hT.hi_le
  refine ⟨?_, ?_⟩
  · intro k hk y hy hrel'
    by_cases hik : i ≤ k
    · let t : Nat := k - i
      have ht_lt : t < mX - pX := by dsimp [t]; omega
      have hjt_lt : j + t < mY := by omega
      have hjhit_lt : j_hi + t < mY := by dsimp [t]; omega
      have h1 := hfc.2 k (by omega) (j + t) hjt_lt (by dsimp [t]; omega)
      have h2 := hT.fwd t ht_lt hjt_lt hjhit_lt
      have h3 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx1 : (⟨j_lo + t, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [t]; omega)
      have hidx2 : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨j_hi + t, hjhit_lt⟩ :=
        Fin.ext (by dsimp [t]; omega)
      rw [hidx1, hidx2] at h3
      have hX_eq : (r1X' pX X) ⟨k, hk⟩ = Y ⟨j_hi + t, hjhit_lt⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨k, hk⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h3
    · let s : Nat := i - k
      have hs_lt : s < mX - pX := by dsimp [s]; omega
      have hjs_lt : j - s < mY := by omega
      have hjhis_lt : j_hi - s < mY := by omega
      have h1 := hfc.2 k (by omega) (j - s) hjs_lt (by dsimp [s]; omega)
      have h2 := hT.back s hs_lt hjs_lt hjhis_lt
      have h3 := hall (j_lo - s) (by omega) (by omega)
      have hidx1 : (⟨j_lo - s, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [s]; omega)
      have hidx2 : (⟨j_lo - s + step, by omega⟩ : Fin mY) = ⟨j_hi - s, hjhis_lt⟩ :=
        Fin.ext (by dsimp [s]; omega)
      rw [hidx1, hidx2] at h3
      have hX_eq : (r1X' pX X) ⟨k, hk⟩ = Y ⟨j_hi - s, hjhis_lt⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨k, hk⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h3
  · refine ⟨i, hi_lt, j_lo, by omega, by omega, ?_⟩
    have h1 := hfc.2 i (by omega) j (by omega) hrel
    have h2 := hT.back 0 (by omega) (by omega) (by omega)
    have hidx1 : (⟨j - 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
    have hidx2 : (⟨j_hi - 0, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext rfl
    rw [hidx1, hidx2] at h2
    have hX_eq : (r1X' pX X) ⟨i, hi_lt⟩ = Y ⟨j_hi, hj_hi⟩ := h1.trans h2
    rw [hX_eq]
    rcases hwY with ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩
    · exact Or.inr ⟨hhi', hlo'⟩
    · exact Or.inl ⟨hhi', hlo'⟩

private theorem r1_hno_k_c3_Thi_cross_ge_pX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j i : Nat} {d : Int}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hjhi_rem : j_hi + (mX - pX) ≤ mY)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hT : R1TYEq Y (mX - pX) j_hi j)
    (hfc : FullMatchCross X Y d) (hi_ge : pX ≤ i) (hi_mX : i < mX) (hrel : (i : Int) - d = (j : Int)) :
    BlocksCross (r1X' pX X) Y c (((i - pX : Nat) : Int) - (j_lo : Int)) := by
  have hlo := hT.lo_le
  have hhi := hT.hi_le
  let i₀ : Nat := i - pX
  let δ : Int := (i₀ : Int) - (j_lo : Int)
  refine ⟨?_, ?_⟩
  · intro i' hi' y hy hrel'
    by_cases hi'0 : i' < i₀
    · let s₀ : Nat := i₀ - i'
      have hs0_lt : s₀ < mX - pX := by dsimp [s₀, i₀]; omega
      have hjs_lt : j - s₀ < mY := by omega
      have hjhis_lt : j_hi - s₀ < mY := by omega
      have h1 := hpX_fm i' (by dsimp [i₀] at hi'0; omega)
      have h2 := hfc.2 (i' + pX) (by dsimp [i₀] at hi'0; omega) (j - s₀) hjs_lt
        (by dsimp [s₀, i₀]; omega)
      have h3 := hT.back s₀ hs0_lt hjs_lt hjhis_lt
      have h4 := hall (j_lo - s₀) (by omega) (by omega)
      have hidx1 : (⟨j_lo - s₀, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [s₀, δ] at *; omega)
      have hidx2 : (⟨j_lo - s₀ + step, by omega⟩ : Fin mY) = ⟨j_hi - s₀, hjhis_lt⟩ :=
        Fin.ext (by dsimp [s₀]; omega)
      rw [hidx1, hidx2] at h4
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_hi - s₀, hjhis_lt⟩ := h1.trans (h2.trans h3)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h4
    · let t : Nat := i' - i₀
      have ht_lt : t < mX - pX := by dsimp [t, i₀]; omega
      have hjt_lt : j + t < mY := by omega
      have hjhit_lt : j_hi + t < mY := by dsimp [t]; omega
      have h1 := hpX_fm i' (by omega)
      have h2 := hfc.2 (i' + pX) (by omega) (j + t) hjt_lt (by dsimp [t, i₀]; omega)
      have h3 := hT.fwd t ht_lt hjt_lt hjhit_lt
      have h4 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx1 : (⟨j_lo + t, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp [t, δ] at *; omega)
      have hidx2 : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨j_hi + t, hjhit_lt⟩ :=
        Fin.ext (by dsimp [t]; omega)
      rw [hidx1, hidx2] at h4
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_hi + t, hjhit_lt⟩ := h1.trans (h2.trans h3)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h4
  · refine ⟨i₀, by dsimp [i₀]; omega, j_lo, by omega,
      by change ((i₀ : Int) - ((i₀ : Int) - (j_lo : Int)) = (j_lo : Int)); omega, ?_⟩
    have h1 := hpX_fm i₀ (by dsimp [i₀]; omega)
    have hidx1 : (⟨i₀ + pX, by dsimp [i₀]; omega⟩ : Fin mX) = ⟨i, hi_mX⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hidx1] at h1
    have h2 := hfc.2 i hi_mX j (by omega) hrel
    have h3 := hT.back 0 (by omega) (by omega) (by omega)
    have hidx3a : (⟨j - 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
    have hidx3b : (⟨j_hi - 0, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext rfl
    rw [hidx3a, hidx3b] at h3
    have hX_eq : (r1X' pX X) ⟨i₀, by dsimp [i₀]; omega⟩ = Y ⟨j_hi, hj_hi⟩ := h1.trans (h2.trans h3)
    rw [hX_eq]
    rcases hwY with ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩
    · exact Or.inr ⟨hhi', hlo'⟩
    · exact Or.inl ⟨hhi', hlo'⟩

private theorem r1_hno_k_c3_T_exit_edge {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j_t : Nat}
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hstarY : ∃ js : Fin mY, Y js = .star)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hjt_cases : j_t = j_lo ∨ (j_t = j_hi ∧ j_hi + (mX - pX) ≤ mY))
    (hrem_pos : 0 < mX - pX)
    {v w' : VSlot mX mY} (hv : R1TC3 X Y pX (mX - pX) j_t v)
    (he : FullMatchEdge X Y v w') (hnw : ¬ R1TC3 X Y pX (mX - pX) j_t w') :
    Blocks2 (r1X' pX X) Y c ∨
    ∃ (j₀ v_ex q_ex : Nat), R1TYEq Y (mX - pX) j_t j₀ ∧
      0 < q_ex ∧ q_ex < mY ∧ FullMatch1 Y q_ex ∧
      (v_ex + q_ex = j₀ ∨ j₀ + q_ex = v_ex) ∧ R1YEq Y j_t v_ex ∧
      (v_ex < mX - pX ∨ mY - (mX - pX) < v_ex) := by
  let rem := mX - pX
  have hrem_p : 0 < rem := hrem_pos
  cases v with
  | inr j =>
    have hv_lo := hv.lo_le
    have hv_hi := hv.hi_le
    rcases he with ⟨i₁, i₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i, j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · have hj1 : j₁.val = j.val := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hwin : rem ≤ j₂.val ∧ j₂.val + rem ≤ mY
      · exact False.elim (hnw (r1TYEq_step_fmY hrem_p hv hp0 (by omega) hfm (Or.inl (by omega)) hwin.1 hwin.2))
      · refine Or.inr ⟨j.val, j₂.val, p, hv, hp0, by omega, hfm, Or.inr (by omega), ?_, by omega⟩
        have hstep : R1YEq Y j.val j₂.val := by
          have hs := R1YEq.step (Y := Y) hp0 (by omega) hfm (show j.val + p < mY by omega)
          have heq' : j.val + p = j₂.val := by omega
          rwa [heq'] at hs
        exact .trans hv.ryeq hstep
    · have hj2 : j₂.val = j.val := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hwin : rem ≤ j₁.val ∧ j₁.val + rem ≤ mY
      · exact False.elim (hnw (r1TYEq_step_fmY hrem_p hv hp0 (by omega) hfm (Or.inr (by omega)) hwin.1 hwin.2))
      · refine Or.inr ⟨j.val, j₁.val, p, hv, hp0, by omega, hfm, Or.inl (by omega), ?_, by omega⟩
        have hstep : R1YEq Y j₁.val j.val := by
          have hs := R1YEq.step (Y := Y) hp0 (by omega) hfm (show j₁.val + p < mY by omega)
          have heq' : j₁.val + p = j.val := by omega
          rwa [heq'] at hs
        exact .trans hv.ryeq (.symm hstep)
    · cases h1
    · have hj' : j'.val = j.val := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hi_lt : i.val < rem
      · rcases hjt_cases with rfl | ⟨rfl, hjhi_rem⟩
        · exact Or.inl (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Tlo_cross_lt_mXp hpX_le hall hj_hi hjlo_eq hj_rel
            hx_ge hwY hv hfc hi_lt (by omega)⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Thi_cross_lt_mXp hpX_le hall hj_hi hjlo_eq hj_rel
            hx_ge hjhi_rem hwY hv hfc hi_lt (by omega)⟩))
      · by_cases hi_ge : pX ≤ i.val
        · rcases hjt_cases with rfl | ⟨rfl, hjhi_rem⟩
          · exact Or.inl (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Tlo_cross_ge_pX hpX_le hpX_fm hall hj_hi hjlo_eq hj_rel
              hx_ge hwY hv hfc hi_ge i.isLt (by omega)⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Thi_cross_ge_pX hpX_le hpX_fm hall hj_hi hjlo_eq hj_rel
              hx_ge hjhi_rem hwY hv hfc hi_ge i.isLt (by omega)⟩))
        · exact False.elim (hnw ⟨by omega, by omega, j.val, d, hv, hfc, by omega⟩)
  | inl i =>
    rcases hv with ⟨hi_ge, hi_lt, j₀, d₁, hTj0, hfc1, hrel1⟩
    have hj0_lo := hTj0.lo_le
    have hj0_hi := hTj0.hi_le
    rcases he with ⟨i₁, i₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i', j', d₂, hfc2, hrel2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi' : i'.val = i.val := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      by_cases hd_eq : d₁ = d₂
      · have hj'_eq : j'.val = j₀ := by subst hd_eq; omega
        exact False.elim (hnw (by
          have hidx : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j₀, by omega⟩ := Fin.ext hj'_eq
          simpa [R1TC3, hj'_eq] using hTj0))
      · let q_ex := Int.natAbs (d₁ - d₂)
        have hq0 : 0 < q_ex := by dsimp [q_ex]; omega
        have hqmY : q_ex < mY := by dsimp [q_ex]; omega
        have hfm_ex : FullMatch1 Y q_ex :=
          r1_hno_k_c3_cross_gap_fmY hmy hXX hstarY hgap_uniq hi_ge hi_lt hd_eq hfc1 hfc2
            (by omega) j'.isLt hrel1 (by omega)
        have hrel_j : j'.val + q_ex = j₀ ∨ j₀ + q_ex = j'.val := by dsimp [q_ex]; omega
        by_cases hwin : rem ≤ j'.val ∧ j'.val + rem ≤ mY
        · exact False.elim (hnw (r1TYEq_step_fmY hrem_p hTj0 hq0 hqmY hfm_ex
            (by rcases hrel_j with h | h; exact Or.inr h.symm; exact Or.inl h.symm) hwin.1 hwin.2))
        · refine Or.inr ⟨j₀, j'.val, q_ex, hTj0, hq0, hqmY, hfm_ex, hrel_j, ?_, by omega⟩
          rcases hrel_j with h | h
          · have hstep : R1YEq Y j'.val j₀ := by
              have hs := R1YEq.step (Y := Y) (j := j'.val) hq0 hqmY hfm_ex (by omega)
              rwa [h] at hs
            exact .trans hTj0.ryeq (.symm hstep)
          · have hstep : R1YEq Y j₀ j'.val := by
              have hs := R1YEq.step (Y := Y) (j := j₀) hq0 hqmY hfm_ex (by omega)
              rwa [h] at hs
            exact .trans hTj0.ryeq hstep
    · cases h1

private theorem r1_hno_k_c3_T_exit_star {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j_t : Nat}
    (hd1 : 1 ≤ dstar)
    (hmin : HasMinStarDist2 X Y dstar) (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX) (hstarY : ∃ js : Fin mY, Y js = .star)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hjt_cases : j_t = j_lo ∨ (j_t = j_hi ∧ j_hi + (mX - pX) ≤ mY))
    (hjt_lt : j_t < mY) (hjt_rem : mX - pX ≤ j_t ∧ j_t + (mX - pX) ≤ mY)
    (hjt_st : Y ⟨j_t, hjt_lt⟩ = .star) :
    Blocks2 (r1X' pX X) Y c ∨
    ∃ (j₀ v_ex q_ex : Nat), R1TYEq Y (mX - pX) j_t j₀ ∧
      0 < q_ex ∧ q_ex < mY ∧ FullMatch1 Y q_ex ∧
      (v_ex + q_ex = j₀ ∨ j₀ + q_ex = v_ex) ∧ R1YEq Y j_t v_ex ∧
      (v_ex < mX - pX ∨ mY - (mX - pX) < v_ex) := by
  let rem := mX - pX
  have hQ_dist : ∀ z : VSlot mX mY, R1TC3 X Y pX rem j_t z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inl i =>
      rcases hz with ⟨hi1, hi2, _⟩
      dsimp [vslotDist2, slotDist]; omega
    | inr j =>
      have hlo : mX - pX ≤ j.val := hz.lo_le
      have hhi : j.val + (mX - pX) ≤ mY := hz.hi_le
      dsimp [vslotDist2, slotDist]; omega
  rcases hmin.1 with ⟨u₀, hu0_st, hu0_dist⟩
  have hnotQ_u0 : ¬ R1TC3 X Y pX rem j_t u₀ := fun hQ => by
    have := hQ_dist u₀ hQ
    omega
  have hQ_jt : R1TC3 X Y pX rem j_t (.inr ⟨j_t, hjt_lt⟩) := r1TYEq_refl (by omega) hjt_rem.1 hjt_rem.2
  have hsc := hsconn (.inr ⟨j_t, hjt_lt⟩) u₀ hjt_st hu0_st
  obtain ⟨v, w', hpath, he, hnw, _, _⟩ :=
    r1_starConn_exit_edge hsc (R1TC3 X Y pX rem j_t) hQ_jt hnotQ_u0
  exact r1_hno_k_c3_T_exit_edge hmy hpX_le hpX_fm hpX_min hXX hstarY hgap_uniq hall
    hj_hi hjlo_eq hj_rel hx_ge hwY hjt_cases (by omega) (r1_edgePath_end hpath) he hnw

private theorem r1_hno_k_c3_T_exit_col {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi j_t : Nat}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hjt_cases : j_t = j_lo ∨ (j_t = j_hi ∧ j_hi + (mX - pX) ≤ mY))
    (hjt_lt : j_t < mY) (hjt_rem : mX - pX ≤ j_t ∧ j_t + (mX - pX) ≤ mY)
    (hjt_col : Y ⟨j_t, hjt_lt⟩ = .col c) :
    Blocks2 (r1X' pX X) Y c ∨
    ∃ (j₀ v_ex q_ex : Nat), R1TYEq Y (mX - pX) j_t j₀ ∧
      0 < q_ex ∧ q_ex < mY ∧ FullMatch1 Y q_ex ∧
      (v_ex + q_ex = j₀ ∨ j₀ + q_ex = v_ex) ∧ R1YEq Y j_t v_ex ∧
      (v_ex < mX - pX ∨ mY - (mX - pX) < v_ex) := by
  let rem := mX - pX
  have hd1 := hinv.hd1
  have hQ_dist : ∀ z : VSlot mX mY, R1TC3 X Y pX rem j_t z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inl i =>
      rcases hz with ⟨hi1, hi2, _⟩
      dsimp [vslotDist2, slotDist]; omega
    | inr j =>
      have hlo : mX - pX ≤ j.val := hz.lo_le
      have hhi : j.val + (mX - pX) ≤ mY := hz.hi_le
      dsimp [vslotDist2, slotDist]; omega
  have hreach_jt : Reach2 X Y dstar (.inr ⟨j_t, hjt_lt⟩) :=
    hinv.hreach (.inr ⟨j_t, hjt_lt⟩) (by
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl hjt_col
      · exact Or.inr (Or.inl hjt_col)
      · exact Or.inr (Or.inr (Or.inl hjt_col))
      · exact Or.inr (Or.inr (Or.inr hjt_col)))
  have hQ_jt : R1TC3 X Y pX rem j_t (.inr ⟨j_t, hjt_lt⟩) := r1TYEq_refl (by omega) hjt_rem.1 hjt_rem.2
  obtain ⟨v, w', hpath, he, hnw, _⟩ :=
    r1_reach2_exit_edge hreach_jt (R1TC3 X Y pX rem j_t) hQ_dist hQ_jt
  exact r1_hno_k_c3_T_exit_edge hmy hpX_le hpX_fm hpX_min hXX hinv.hstarY hgap_uniq hall
    hj_hi hjlo_eq hj_rel hx_ge hwY hjt_cases (by omega) (r1_edgePath_end hpath) he hnw

private theorem r1_hno_k_c3_T_exit {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi j_t : Nat}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hjt_cases : j_t = j_lo ∨ (j_t = j_hi ∧ j_hi + (mX - pX) ≤ mY))
    (hjt_lt : j_t < mY) (hjt_rem : mX - pX ≤ j_t ∧ j_t + (mX - pX) ≤ mY) :
    Blocks2 (r1X' pX X) Y c ∨
    ∃ (j₀ v_ex q_ex : Nat), R1TYEq Y (mX - pX) j_t j₀ ∧
      0 < q_ex ∧ q_ex < mY ∧ FullMatch1 Y q_ex ∧
      (v_ex + q_ex = j₀ ∨ j₀ + q_ex = v_ex) ∧ R1YEq Y j_t v_ex ∧
      (v_ex < mX - pX ∨ mY - (mX - pX) < v_ex) := by
  rcases hjt_cases with rfl | ⟨rfl, hjhi_rem⟩
  · rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact r1_hno_k_c3_T_exit_star hinv.hd1 hinv.hmin hinv.hsconn hmy hpX_le hpX_fm hpX_min hXX hmX'
        hinv.hstarY hgap_uniq hall hj_hi hjlo_eq hj_rel hx_ge (Or.inl ⟨hlo, hhi⟩) (Or.inl rfl)
        hjt_lt hjt_rem hlo
    · exact r1_hno_k_c3_T_exit_col hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hall hj_hi
        hjlo_eq hj_rel hx_ge (Or.inr ⟨hlo, hhi⟩) hc (Or.inl rfl) hjt_lt hjt_rem hlo
  · rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact r1_hno_k_c3_T_exit_col hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hall hj_hi
        hjlo_eq hj_rel hx_ge (Or.inl ⟨hlo, hhi⟩) hc (Or.inr ⟨rfl, hjhi_rem⟩) hjt_lt hjt_rem hhi
    · exact r1_hno_k_c3_T_exit_star hinv.hd1 hinv.hmin hinv.hsconn hmy hpX_le hpX_fm hpX_min hXX hmX'
        hinv.hstarY hgap_uniq hall hj_hi hjlo_eq hj_rel hx_ge (Or.inr ⟨hlo, hhi⟩) (Or.inr ⟨rfl, hjhi_rem⟩)
        hjt_lt hjt_rem hhi

private def R1TLockC3 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (pX j_t : Nat) : VSlot mX mY → Prop
  | .inr j => j.val = j_t
  | .inl i => mX - pX ≤ i.val ∧ i.val < pX ∧
      ∃ d : Int, FullMatchCross X Y d ∧ (i.val : Int) - d = (j_t : Int)

private theorem r1_hno_k_c3_T_locked_absurd {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi j_t q₀ : Nat}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hjt_cases : j_t = j_lo ∨ (j_t = j_hi ∧ j_hi + (mX - pX) ≤ mY))
    (hjt_lt : j_t < mY) (hjt_rem : mX - pX ≤ j_t ∧ j_t + (mX - pX) ≤ mY)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hjt_lt_q0 : j_t < q₀) (hmY_le : mY ≤ j_t + q₀)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  let rem := mX - pX
  have hd1 := hinv.hd1
  have hQ_dist : ∀ z : VSlot mX mY, R1TLockC3 X Y pX j_t z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inl i => rcases hz with ⟨_, _, _⟩; dsimp [vslotDist2, slotDist]; omega
    | inr j =>
      have hj_eq : j.val = j_t := hz
      have hlo := hjt_rem.1
      have hhi := hjt_rem.2
      dsimp [vslotDist2, slotDist]
      omega
  have hexit : ∃ v w' : VSlot mX mY,
      R1TLockC3 X Y pX j_t v ∧ FullMatchEdge X Y v w' ∧ ¬ R1TLockC3 X Y pX j_t w' := by
    have hsym_jt : Y ⟨j_t, hjt_lt⟩ = .star ∨ Y ⟨j_t, hjt_lt⟩ = .col c := by
      rcases hjt_cases with rfl | ⟨rfl, _⟩
      · rcases hwY with ⟨hlo, _⟩ | ⟨hlo, _⟩
        · exact Or.inl hlo
        · exact Or.inr hlo
      · rcases hwY with ⟨_, hhi⟩ | ⟨_, hhi⟩
        · exact Or.inr hhi
        · exact Or.inl hhi
    have hQ_jt : R1TLockC3 X Y pX j_t (.inr ⟨j_t, hjt_lt⟩) := rfl
    rcases hsym_jt with hst | hcol
    · rcases hinv.hmin.1 with ⟨u₀, hu0_st, hu0_dist⟩
      have hnotQ_u0 : ¬ R1TLockC3 X Y pX j_t u₀ := fun hQ => by
        have := hQ_dist u₀ hQ
        omega
      have hsc := hinv.hsconn (.inr ⟨j_t, hjt_lt⟩) u₀ hst hu0_st
      obtain ⟨v, w', hpath, he, hnw, _, _⟩ :=
        r1_starConn_exit_edge hsc (R1TLockC3 X Y pX j_t) hQ_jt hnotQ_u0
      exact ⟨v, w', r1_edgePath_end hpath, he, hnw⟩
    · have hreach_jt : Reach2 X Y dstar (.inr ⟨j_t, hjt_lt⟩) :=
        hinv.hreach (.inr ⟨j_t, hjt_lt⟩) (by
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hcol
          · exact Or.inr (Or.inl hcol)
          · exact Or.inr (Or.inr (Or.inl hcol))
          · exact Or.inr (Or.inr (Or.inr hcol)))
      obtain ⟨v, w', hpath, he, hnw, _⟩ :=
        r1_reach2_exit_edge hreach_jt (R1TLockC3 X Y pX j_t) hQ_dist hQ_jt
      exact ⟨v, w', r1_edgePath_end hpath, he, hnw⟩
  rcases hexit with ⟨v, w', hv, he, hnw⟩
  have hTjt : R1TYEq Y rem j_t j_t := r1TYEq_refl (by omega) hjt_rem.1 hjt_rem.2
  cases v with
  | inr j =>
    have hj_eq : j.val = j_t := hv
    rcases he with ⟨i₁, i₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i', j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · subst h2
      have hj1_eq : j₁.val = j_t := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm.trans hj_eq
      have hp_q0 : q₀ ≤ p := Classical.byContradiction fun hlt =>
        hq0_min p hp0 (by omega) hfm
      omega
    · subst h2
      have hj2_eq : j₂.val = j_t := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm.trans hj_eq
      have hp_q0 : q₀ ≤ p := Classical.byContradiction fun hlt =>
        hq0_min p hp0 (by omega) hfm
      omega
    · cases h1
    · have hj'_eq : j'.val = j_t := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm.trans hj_eq
      subst h2
      by_cases hi_lt : i'.val < rem
      · rcases hjt_cases with rfl | ⟨rfl, hjhi_rem⟩
        · exact hnb (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Tlo_cross_lt_mXp hpX_le hall hj_hi hjlo_eq hj_rel
            hx_ge hwY hTjt hfc hi_lt (by omega)⟩))
        · exact hnb (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Thi_cross_lt_mXp hpX_le hall hj_hi hjlo_eq hj_rel
            hx_ge hjhi_rem hwY hTjt hfc hi_lt (by omega)⟩))
      · by_cases hi_ge : pX ≤ i'.val
        · rcases hjt_cases with rfl | ⟨rfl, hjhi_rem⟩
          · exact hnb (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Tlo_cross_ge_pX hpX_le hpX_fm hall hj_hi hjlo_eq hj_rel
              hx_ge hwY hTjt hfc hi_ge i'.isLt (by omega)⟩))
          · exact hnb (Or.inr (Or.inr ⟨_, r1_hno_k_c3_Thi_cross_ge_pX hpX_le hpX_fm hall hj_hi hjlo_eq hj_rel
              hx_ge hjhi_rem hwY hTjt hfc hi_ge i'.isLt (by omega)⟩))
        · exact hnw ⟨by omega, by omega, d, hfc, by omega⟩
  | inl i =>
    rcases hv with ⟨hi_ge, hi_lt, d₁, hfc1, hrel1⟩
    rcases he with ⟨i₁, i₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i', j', d₂, hfc2, hrel2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact absurd (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm (r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hp0 hfm heq).1
    · exact absurd (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm (r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hp0 hfm heq).2
    · cases h1
    · cases h1
    · have hi' : i'.val = i.val := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      by_cases hd_eq : d₁ = d₂
      · exact hnw (show j'.val = j_t by subst hd_eq; omega)
      · let q_ex := Int.natAbs (d₁ - d₂)
        have hq0 : 0 < q_ex := by dsimp [q_ex]; omega
        have hqmY : q_ex < mY := by dsimp [q_ex]; omega
        have hfm_ex : FullMatch1 Y q_ex :=
          r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hi_ge hi_lt hd_eq hfc1 hfc2
            hjt_lt j'.isLt hrel1 (by omega)
        have hp_q0 : q₀ ≤ q_ex := Classical.byContradiction fun hlt =>
          hq0_min q_ex hq0 (by omega) hfm_ex
        dsimp [q_ex] at hp_q0
        omega
    · cases h1

private theorem r1YEq_of_mod_q0 {mY q : Nat} {Y : PWord mY q} {q₀ : Nat}
    (hq0_pos : 0 < q₀) (hq0_lt : q₀ < mY) (hq0_fm : FullMatch1 Y q₀)
    (a b : Nat) (ha : a < mY) (hb : b < mY) (hmod : a % q₀ = b % q₀) :
    R1YEq Y a b := by
  have h_red : ∀ (x : Nat) (hx : x < mY), R1YEq Y (x % q₀) x := by
    intro x hx
    let k := x / q₀
    let r := x % q₀
    have hk_add : r + k * q₀ = x := by
      dsimp [r, k]
      have hdiv := Nat.div_add_mod x q₀
      rw [Nat.mul_comm] at hdiv
      omega
    have hr_lt : r < q₀ := Nat.mod_lt x hq0_pos
    have h_step : ∀ m : Nat, r + m * q₀ < mY → R1YEq Y r (r + m * q₀) := by
      intro m
      induction m with
      | zero => intro _; simpa using R1YEq.refl (by omega)
      | succ m ih =>
        intro hm
        have hmul : (m + 1) * q₀ = m * q₀ + q₀ := Nat.succ_mul m q₀
        have hprev := ih (by rw [hmul] at hm; omega)
        have hstep1 : R1YEq Y (r + m * q₀) (r + m * q₀ + q₀) :=
          R1YEq.step hq0_pos hq0_lt hq0_fm (by rw [hmul] at hm; omega)
        have hres := hprev.trans hstep1
        have hidx : r + (m + 1) * q₀ = r + m * q₀ + q₀ := by rw [hmul]; omega
        rwa [hidx]
    have hx_eq := h_step k (by rw [hk_add]; exact hx)
    have hidx : r + k * q₀ = x := hk_add
    rwa [hidx] at hx_eq
  have ha_eq := h_red a ha
  have hb_eq := h_red b hb
  rw [hmod] at ha_eq
  exact ha_eq.symm.trans hb_eq

/-- Collapsed word identifying `.col c` with `.star` in `Y`. -/
private def r1Z {mY q : Nat} (Y : PWord mY q) (c : Fin q) (j : Fin mY) : Sym q :=
  if Y j = .col c then .star else Y j

private theorem r1Z_eq_iff_r1BlockPair {mY q : Nat} {Y : PWord mY q} {c : Fin q}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark) (a b : Fin mY) :
    R1BlockPair (Y a) (Y b) c ↔ r1Z Y c a = r1Z Y c b := by
  constructor
  · intro h
    rcases h with ⟨_, _, heq | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · dsimp [r1Z]; rw [heq]
    · dsimp [r1Z]; simp [h1, h2]
    · dsimp [r1Z]; simp [h1, h2]
  · intro hz
    refine ⟨hnqY a, hnqY b, ?_⟩
    dsimp [r1Z] at hz
    by_cases ha : Y a = .col c <;> by_cases hb : Y b = .col c
    · exact Or.inl (ha.trans hb.symm)
    · simp only [ha, hb, ↓reduceIte] at hz
      exact Or.inr (Or.inr ⟨ha, hz.symm⟩)
    · simp only [ha, hb, ↓reduceIte] at hz
      exact Or.inr (Or.inl ⟨hz, hb⟩)
    · simp only [ha, hb, ↓reduceIte] at hz
      exact Or.inl hz

private def R1ZRel {mY q : Nat} (Y : PWord mY q) (c : Fin q) (a b : Nat) : Prop :=
  if ha : a < mY then
    if hb : b < mY then r1Z Y c ⟨a, ha⟩ = r1Z Y c ⟨b, hb⟩ else False
  else a = b

private theorem r1ZRel_refl {mY q : Nat} {Y : PWord mY q} {c : Fin q} (a : Nat) :
    R1ZRel Y c a a := by
  dsimp [R1ZRel]
  by_cases ha : a < mY <;> simp [ha]

private theorem r1ZRel_symm {mY q : Nat} {Y : PWord mY q} {c : Fin q} {a b : Nat}
    (h : R1ZRel Y c a b) : R1ZRel Y c b a := by
  dsimp [R1ZRel] at h ⊢
  by_cases ha : a < mY <;> by_cases hb : b < mY
  · simp only [ha, hb, ↓reduceDIte] at h ⊢; exact h.symm
  · simp only [ha, hb, ↓reduceDIte] at h
  · simp only [ha, ↓reduceDIte] at h; omega
  · simp only [ha, hb, ↓reduceDIte] at h ⊢; exact h.symm

private theorem r1ZRel_trans {mY q : Nat} {Y : PWord mY q} {c : Fin q} {a b d : Nat}
    (h1 : R1ZRel Y c a b) (h2 : R1ZRel Y c b d) : R1ZRel Y c a d := by
  dsimp [R1ZRel] at h1 h2 ⊢
  by_cases ha : a < mY <;> by_cases hb : b < mY <;> by_cases hd : d < mY
  · simp only [ha, hb, hd, ↓reduceDIte] at h1 h2 ⊢; exact h1.trans h2
  · simp only [hb, hd, ↓reduceDIte] at h2
  · simp only [ha, hb, ↓reduceDIte] at h1
  · simp only [ha, hb, ↓reduceDIte] at h1
  · simp only [ha, ↓reduceDIte] at h1; omega
  · simp only [ha, ↓reduceDIte] at h1; omega
  · simp only [hb, ↓reduceDIte] at h2; omega
  · simp only [ha, hb, ↓reduceDIte] at h1 h2 ⊢; exact h1.trans h2

private theorem r1ZRel_of_r1BlockPair {mY q : Nat} {Y : PWord mY q} {c : Fin q}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark) {a b : Nat} (ha : a < mY) (hb : b < mY)
    (hbp : R1BlockPair (Y ⟨a, ha⟩) (Y ⟨b, hb⟩) c) : R1ZRel Y c a b := by
  dsimp [R1ZRel]
  simp only [ha, hb, ↓reduceDIte]
  exact (r1Z_eq_iff_r1BlockPair hnqY _ _).1 hbp

private theorem r1ZRel_to_r1BlockPair {mY q : Nat} {Y : PWord mY q} {c : Fin q}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark) {a b : Nat} (ha : a < mY) (hb : b < mY)
    (hz : R1ZRel Y c a b) : R1BlockPair (Y ⟨a, ha⟩) (Y ⟨b, hb⟩) c := by
  dsimp [R1ZRel] at hz
  simp only [ha, hb, ↓reduceDIte] at hz
  exact (r1Z_eq_iff_r1BlockPair hnqY _ _).2 hz

private theorem r1ZRel_of_r1YEq {mY q : Nat} {Y : PWord mY q} {c : Fin q}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark) {a b : Nat} (h : R1YEq Y a b) : R1ZRel Y c a b := by
  have ⟨ha, hb⟩ := r1YEq_lt h
  exact r1ZRel_of_r1BlockPair hnqY ha hb ⟨hnqY _, hnqY _, Or.inl (r1YEq_sound h ha hb)⟩

private theorem r1_hno_k_c3_blocksCross_r1X_of_r1Z {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {bound x : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hx_ge : mX - pX ≤ x) (hx_mX : x ≤ mX) (hx_mY : x + bound < mY)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (d : Int)
    (hmatch : ∀ (u : Nat) (_hu : u < mX - pX) (j : Nat) (_hj : j < mY),
      (u : Int) - d = j → R1ZRel Y c (bound + u) j)
    (u₀ : Nat) (hu0 : u₀ < mX - pX) (j₀ : Nat) (hj0 : j₀ < mY) (hrel0 : (u₀ : Int) - d = j₀)
    (hw0 : (Y ⟨bound + u₀, by omega⟩ = .star ∧ Y ⟨j₀, hj0⟩ = .col c) ∨
           (Y ⟨bound + u₀, by omega⟩ = .col c ∧ Y ⟨j₀, hj0⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  refine Or.inr (Or.inr ⟨d, fun u hu j hj hrel => ?_, u₀, hu0, j₀, hj0, hrel0, ?_⟩)
  · have hmp := hmin_pref u (by omega)
    have hidx : (⟨u + bound, by omega⟩ : Fin mY) = ⟨bound + u, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hmp
    change R1BlockPair (X ⟨u, by omega⟩) (Y ⟨j, hj⟩) c
    rw [hmp]
    exact r1ZRel_to_r1BlockPair hnqY (by omega) hj (hmatch u hu j hj hrel)
  · have hmp := hmin_pref u₀ (by omega)
    have hidx : (⟨u₀ + bound, by omega⟩ : Fin mY) = ⟨bound + u₀, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hmp
    change (X ⟨u₀, by omega⟩ = .star ∧ Y ⟨j₀, hj0⟩ = .col c) ∨
           (X ⟨u₀, by omega⟩ = .col c ∧ Y ⟨j₀, hj0⟩ = .star)
    rw [hmp]
    exact hw0

private theorem r1_hno_k_c3_q0_lt_step_mod_absurd {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {step bound x j_lo j_hi q₀ : Nat} {dL : Int}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_mX : x ≤ mX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_pos : 0 < q₀) (hq0_lt : q₀ < mY)
    (hq0_lt_step : q₀ < step) (hq0_fm : FullMatch1 Y q₀)
    (hmod_lt : x % (step - q₀) < mX - pX)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  let s' := step - q₀
  have hs'_def : s' = step - q₀ := rfl
  have hs'_pos : 0 < s' := by dsimp [s']; omega
  obtain ⟨u₀, m, hu0_eq, _hm_eq, hdiv, hu0_lt⟩ :
      ∃ u₀ m, u₀ = x % s' ∧ m = x / s' ∧ m * s' + u₀ = x ∧ u₀ < s' :=
    ⟨x % s', x / s', rfl, rfl, by rw [Nat.mul_comm]; exact Nat.div_add_mod x s', Nat.mod_lt x hs'_pos⟩
  have hY_step : ∀ (t : Nat) (ht : t < x),
      Y ⟨bound + t, by omega⟩ = Y ⟨bound + t + s', by omega⟩ := by
    intro t ht
    have hmp := hmin_pref t ht
    have hidx : (⟨t + bound, by omega⟩ : Fin mY) = ⟨bound + t, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hmp
    have hfc := hfcL.2 t (by omega) (bound + t + step) (by omega) (by rw [hbnd_dL]; omega)
    have hq := hq0_fm (bound + t + s') (by rw [hs'_def]; omega)
    have hidx2 : (⟨bound + t + s' + q₀, by rw [hs'_def]; omega⟩ : Fin mY) = ⟨bound + t + step, by omega⟩ :=
      Fin.ext (by dsimp; rw [hs'_def]; omega)
    rw [hidx2] at hq
    exact hmp.symm.trans (hfc.trans hq.symm)
  have hY_walk : ∀ (k : Nat) (hk : k ≤ m) (hkm : bound + u₀ + k * s' < mY),
      Y ⟨bound + u₀, by omega⟩ = Y ⟨bound + u₀ + k * s', hkm⟩ := by
    intro k hk hkm
    induction k with
    | zero =>
      have hidx : (⟨bound + u₀ + 0 * s', hkm⟩ : Fin mY) = ⟨bound + u₀, by omega⟩ :=
        Fin.ext (by dsimp; simp)
      rw [hidx]
    | succ k ih =>
      have hmul : (k + 1) * s' = k * s' + s' := Nat.succ_mul k s'
      have hk_le : (k + 1) * s' ≤ m * s' := Nat.mul_le_mul_right s' hk
      rw [hmul] at hk_le
      have hprev := ih (by omega) (by omega)
      have hst := hY_step (u₀ + k * s') (by omega)
      have hidx1 : (⟨bound + (u₀ + k * s'), by omega⟩ : Fin mY) = ⟨bound + u₀ + k * s', by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨bound + (u₀ + k * s') + s', by omega⟩ : Fin mY) =
          ⟨bound + u₀ + (k + 1) * s', hkm⟩ := Fin.ext (by dsimp; rw [hmul]; omega)
      rw [hidx1, hidx2] at hst
      exact hprev.trans hst
  have hYu0 : Y ⟨bound + u₀, by omega⟩ = Y ⟨j_lo, by omega⟩ := by
    have hm_le : bound + u₀ + m * s' < mY := by omega
    have h := hY_walk m (Nat.le_refl m) hm_le
    have hidx : (⟨bound + u₀ + m * s', hm_le⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at h
  have hz_step : ∀ (k : Nat) (hk : bound ≤ k) (hkm : k + step < mY),
      R1ZRel Y c k (k + s') := by
    intro k hk hkm
    have hbp := r1ZRel_of_r1BlockPair hnqY (by omega) hkm (hall k hk hkm)
    have hq : R1ZRel Y c (k + s') (k + step) := by
      have h1 := r1ZRel_of_r1YEq (c := c) hnqY (R1YEq.step hq0_pos hq0_lt hq0_fm
        (show k + s' + q₀ < mY by rw [hs'_def]; omega))
      have hidx : k + s' + q₀ = k + step := by rw [hs'_def]; omega
      rwa [hidx] at h1
    exact r1ZRel_trans hbp (r1ZRel_symm hq)
  let d : Int := -((j_hi - u₀ : Nat) : Int)
  apply hnb
  refine r1_hno_k_c3_blocksCross_r1X_of_r1Z hnqY hx_ge hx_mX (by omega) hmin_pref d ?_ u₀ (by rw [hu0_eq, hs'_def]; exact hmod_lt)
    j_hi hj_hi (by dsimp [d]; omega) ?_
  · intro u hu j hj hrel
    have hj_eq : j = j_hi - u₀ + u := by dsimp [d] at hrel; omega
    have hj_bound : bound + m * s' + u + step = j := by
      rw [hj_eq]; omega
    have hz_walk : ∀ (k : Nat) (hk : k ≤ m) (hkm : bound + u + k * s' < mY),
        R1ZRel Y c (bound + u) (bound + u + k * s') := by
      intro k hk hkm
      induction k with
      | zero => simpa using r1ZRel_refl (bound + u)
      | succ k ih =>
        have hmul : (k + 1) * s' = k * s' + s' := Nat.succ_mul k s'
        have hk_le : (k + 1) * s' ≤ m * s' := Nat.mul_le_mul_right s' hk
        rw [hmul] at hk_le
        have hprev := ih (by omega) (by omega)
        have hkm_step : bound + u + k * s' + step < mY := by
          have : bound + u + k * s' + step = bound + u + (k * s' + s') + q₀ := by rw [hs'_def]; omega
          omega
        have hst := hz_step (bound + u + k * s') (by omega) hkm_step
        have hidx : bound + u + k * s' + s' = bound + u + (k + 1) * s' := by rw [hmul]; omega
        rw [hidx] at hst
        exact r1ZRel_trans hprev hst
    have hm_u_lt : bound + u + m * s' < mY := by omega
    have h1 := hz_walk m (Nat.le_refl m) hm_u_lt
    have hidx_km : bound + u + m * s' = bound + m * s' + u := by omega
    have h1' : R1ZRel Y c (bound + u) (bound + m * s' + u) := by rwa [hidx_km] at h1
    have hm_mu_lt : bound + m * s' + u < mY := by omega
    have hbp := r1ZRel_of_r1BlockPair hnqY hm_mu_lt (by rw [hj_bound]; exact hj)
      (hall (bound + m * s' + u) (by omega) (by rw [hj_bound]; exact hj))
    have hidx : bound + m * s' + u + step = j := hj_bound
    rw [hidx] at hbp
    exact r1ZRel_trans h1' hbp
  · rw [hYu0]
    exact hwY

private theorem r1_hno_k_c3_kq0_lt_step_mod_absurd {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {step bound x j_lo j_hi q₀ k : Nat} {dL : Int}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_mX : x ≤ mX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_pos : 0 < q₀) (hk1 : 1 ≤ k) (hkq_lt_step : k * q₀ < step) (hq0_fm : FullMatch1 Y q₀)
    (hmod_lt : x % (step - k * q₀) < mX - pX)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hk_pos : 0 < k * q₀ := Nat.mul_pos (by omega) hq0_pos
  have hk_mY : k * q₀ < mY := by omega
  have hkq_fm : FullMatch1 Y (k * q₀) := by
    intro u hu
    have h := r1_fullMatch1_add_mul hq0_fm k u hu
    have hidx : (⟨u + k * q₀, hu⟩ : Fin mY) = ⟨u + k * q₀, hu⟩ := rfl
    exact h
  exact r1_hno_k_c3_q0_lt_step_mod_absurd hnqY hall hj_hi hjlo_eq hj_rel hbnd_dL hfcL
    hx_ge hx_mX hmin_pref hwY hk_pos hk_mY hkq_lt_step hkq_fm hmod_lt hnb

private theorem r1_hno_k_c3_step_le_rem_absurd {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL : Int}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hk : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hs_le : step ≤ mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  let m : Nat := x / step
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hs_pos
  have hdiv : m * step + x % step = x := by
    dsimp [m]; rw [Nat.mul_comm]; exact Nat.div_add_mod x step
  have hmod : x % step < step := Nat.mod_lt x hs_pos
  exact r1_hno_k_c3_step_walk hs_pos hall hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le
    hbnd_dL hfcL hmin_pref hwY ⟨m, hm1, by omega, by omega⟩

private theorem r1_hno_k_c3_left_exit {mY q : Nat} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j' q' : Nat}
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hfm' : FullMatch1 Y q') (hq'_pos : 0 < q') (hj_eq : j_lo = j' + q') (hj'_le : j' ≤ x) :
    Blocks1 Y c (j_hi - j') := by
  let s : Nat := j_hi - j'
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hs_lt : s < mY := by dsimp [s]; omega
  refine ⟨hs_pos, hs_lt, ?_, ?_⟩
  · intro k hk
    have hk' : k + (j_hi - j') < mY := hk
    by_cases hkj' : k < j'
    · let s₀ : Nat := j' - k
      have hk_q : k + q' < mY := by omega
      have h1 := hfm' k hk_q
      have hidx1 : (⟨k + q', hk_q⟩ : Fin mY) = ⟨j_lo - s₀, by dsimp [s₀]; omega⟩ :=
        Fin.ext (by dsimp [s₀]; omega)
      rw [hidx1] at h1
      have h3 := hall (j_lo - s₀) (by dsimp [s₀]; omega) (by dsimp [s₀]; omega)
      have hidx2 : (⟨j_lo - s₀ + step, by dsimp [s₀]; omega⟩ : Fin mY) = ⟨k + s, hk⟩ :=
        Fin.ext (by dsimp [s₀, s]; omega)
      rw [hidx2] at h3
      change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s, hk⟩) c
      rw [h1]
      exact h3
    · let t : Nat := k - j'
      have hk_q : k + q' < mY := by omega
      have h1 := hfm' k hk_q
      have hidx1 : (⟨k + q', hk_q⟩ : Fin mY) = ⟨j_lo + t, by dsimp [t]; omega⟩ :=
        Fin.ext (by dsimp [t]; omega)
      rw [hidx1] at h1
      have h3 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx2 : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨k + s, hk⟩ :=
        Fin.ext (by dsimp [t, s]; omega)
      rw [hidx2] at h3
      change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s, hk⟩) c
      rw [h1]
      exact h3
  · refine ⟨j', by change j' + s < mY; omega, ?_⟩
    have h1 := hfm' j' (by omega)
    have hidx1 : (⟨j' + q', by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext hj_eq.symm
    rw [hidx1] at h1
    have hidx2 : (⟨j' + s, by change j' + s < mY; omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [h1, hidx2]
    exact hwY

private theorem r1_hno_k_c3_left_exit_mod {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi q₀ : Nat}
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_pos : 0 < q₀) (hq0_fm : FullMatch1 Y q₀)
    (hq0_le : q₀ ≤ j_lo) (hmod_le : j_lo % q₀ ≤ x) :
    Blocks2 (r1X' pX X) Y c := by
  let k : Nat := j_lo / q₀
  let j' : Nat := j_lo % q₀
  have hk_pos : 0 < k := Nat.div_pos hq0_le hq0_pos
  have hdiv : k * q₀ + j' = j_lo := by
    dsimp [k, j']; rw [Nat.mul_comm]; exact Nat.div_add_mod j_lo q₀
  have hfm_mul : FullMatch1 Y (k * q₀) := fun a ha => r1_fullMatch1_add_mul hq0_fm k a ha
  exact Or.inr (Or.inl ⟨_, r1_hno_k_c3_left_exit hall hj_hi hjlo_eq hj_rel hwY hfm_mul
    (Nat.mul_pos hk_pos hq0_pos) (by omega) hmod_le⟩)

/-! ### Nondivisible Case 3 Helpers -/

private theorem r1_hno_k_c3_rem_lt_q0 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi q₀ : Nat} {dL : Int}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_mX : x ≤ mX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_pos : 0 < q₀) (hq0_fm : FullMatch1 Y q₀) (hndvd : ¬ (q₀ ∣ step))
    (hrem_lt_step : mX - pX < step) (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    mX - pX < q₀ := by
  refine Classical.byContradiction fun hle => ?_
  have hq0_le_rem : q₀ ≤ mX - pX := by omega
  let k : Nat := step / q₀
  have hk_pos : 1 ≤ k := Nat.div_pos (by omega) hq0_pos
  have hdiv : k * q₀ + step % q₀ = step := by
    dsimp [k]; rw [Nat.mul_comm]; exact Nat.div_add_mod step q₀
  have hmod_pos : 0 < step % q₀ := by
    refine Nat.pos_of_ne_zero fun h0 => hndvd ?_
    exact Nat.dvd_of_mod_eq_zero h0
  have hmod_lt_q0 : step % q₀ < q₀ := Nat.mod_lt step hq0_pos
  have hkq_lt_step : k * q₀ < step := by omega
  have hsub_lt_rem : step - k * q₀ < mX - pX := by omega
  have hx_mod_lt : x % (step - k * q₀) < mX - pX :=
    Nat.lt_trans (Nat.mod_lt x (by omega)) hsub_lt_rem
  exact r1_hno_k_c3_kq0_lt_step_mod_absurd hnqY hall hj_hi hjlo_eq hj_rel hbnd_dL hfcL
    hx_ge hx_mX hmin_pref hwY hq0_pos hk_pos hkq_lt_step hq0_fm hx_mod_lt hnb

private theorem r1_hno_k_c3_not_q0_dvd_step {mY q step q₀ j_lo j_hi : Nat}
    {Y : PWord mY q} {c : Fin q}
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_pos : 0 < q₀) (hq0_lt : q₀ < mY) (hq0_fm : FullMatch1 Y q₀) :
    ¬ (q₀ ∣ step) := by
  intro hdvd
  have hmod : j_lo % q₀ = j_hi % q₀ := by
    rcases hdvd with ⟨t, ht⟩
    have h1 : j_hi = j_lo + t * q₀ := by rw [← hj_rel, ht, Nat.mul_comm]
    rw [h1, Nat.add_mul_mod_self_right]
  have hy := r1YEq_of_mod_q0 hq0_pos hq0_lt hq0_fm j_lo j_hi (by omega) hj_hi hmod
  have heq := r1YEq_sound hy (by omega) hj_hi
  rcases hwY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> cases heq

/-! ### Part 6: `c3` Contraction, `BlocksCross`/`Blocks1` Reduction, and Public `rect_r1_cx_contract` -/

private theorem r1_starYYShift_of_star_witness {mY q dstar q₀ : Nat} {Y : PWord mY q}
    (hminY : ∀ j : Fin mY, Y j ≠ .star ∨ dstar ≤ slotDist mY j)
    (hq0_pos : 0 < q₀) (_hq0_lt : q₀ < mY) (hq0_fm : FullMatch1 Y q₀)
    (j_st : Nat) (hj_st : j_st + q₀ < mY) (hst : Y ⟨j_st, by omega⟩ = .star) :
    StarYYShift Y dstar q₀ := by
  have hst2 : Y ⟨j_st + q₀, hj_st⟩ = .star := (hq0_fm j_st hj_st).symm.trans hst
  have h1 : dstar ≤ slotDist mY ⟨j_st, by omega⟩ := by
    rcases hminY ⟨j_st, by omega⟩ with hne | hd
    · exact absurd hst hne
    · exact hd
  have h2 : dstar ≤ slotDist mY ⟨j_st + q₀, hj_st⟩ := by
    rcases hminY ⟨j_st + q₀, hj_st⟩ with hne | hd
    · exact absurd hst2 hne
    · exact hd
  dsimp [slotDist] at h1 h2
  have hq0_ge : dstar + 1 ≤ q₀ := by
    refine Classical.byContradiction fun hlt => ?_
    have hmod_lt : j_st % q₀ < dstar := Nat.lt_of_lt_of_le (Nat.mod_lt j_st hq0_pos) (by omega)
    have hdiv : (j_st / q₀) * q₀ + j_st % q₀ = j_st := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j_st q₀
    have hmod_st : Y ⟨j_st % q₀, by omega⟩ = .star := by
      have h := r1_fullMatch1_add_mul hq0_fm (j_st / q₀) (j_st % q₀) (by omega)
      have hidx : (⟨j_st % q₀ + (j_st / q₀) * q₀, by omega⟩ : Fin mY) = ⟨j_st, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h.trans hst
    rcases hminY ⟨j_st % q₀, by omega⟩ with hne | hd
    · exact hne hmod_st
    · dsimp [slotDist] at hd; omega
  exact ⟨hq0_ge, by omega, hq0_fm, j_st, hj_st, hst⟩

private theorem r1_hno_k_c3_contract {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {step bound x j_lo j_hi : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step) (hbnd_pos : 1 ≤ bound)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY,
      R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hrem_lt_step : mX - pX < step := Classical.byContradiction fun hle =>
    hnb (r1_hno_k_c3_step_le_rem_absurd hs_pos hall hj_hi hjlo_eq hj_rel
      hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref hwY (by omega))
  have hjlo_rem : mX - pX ≤ j_lo ∧ j_lo + (mX - pX) ≤ mY := by omega
  have hnqY : ∀ j : Fin mY, Y j ≠ .qmark := fun j => hinv.hnq (.inr j)
  have hminY : ∀ j : Fin mY, Y j ≠ .star ∨ dstar ≤ slotDist mY j := fun j =>
    Classical.or_iff_not_imp_left.mpr fun hst => hinv.hmin.2 (.inr j) (Classical.not_not.mp hst)
  have hex_fmY : ∃ p : Nat, p ≤ mY ∧ (0 < p ∧ p < mY ∧ FullMatch1 Y p) := by
    rcases r1_hno_k_c3_T_exit hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hall hj_hi
        hjlo_eq hj_rel hx_ge hwY hc (Or.inl rfl) (by omega) hjlo_rem with hbl |
        ⟨_, _, q_ex, _, hq_pos, hq_lt, hq_fm, _⟩
    · exact False.elim (hnb hbl)
    · exact ⟨q_ex, by omega, hq_pos, hq_lt, hq_fm⟩
  obtain ⟨q₀, _, ⟨hq0_pos, hq0_lt, hq0_fm⟩, hq0_min_raw⟩ :=
    r1_exists_min_nat (fun p => 0 < p ∧ p < mY ∧ FullMatch1 Y p) mY hex_fmY
  have hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p := fun p hp0 hplt hfm =>
    hq0_min_raw p hplt ⟨hp0, by omega, hfm⟩
  have hndvd : ¬ (q₀ ∣ step) :=
    r1_hno_k_c3_not_q0_dvd_step hj_hi hj_rel hwY hq0_pos hq0_lt hq0_fm
  have hrem_lt_q0 : mX - pX < q₀ :=
    r1_hno_k_c3_rem_lt_q0 hnqY hall hj_hi hjlo_eq hj_rel hbnd_dL hfcL
      hx_ge (by omega) hmin_pref hwY hq0_pos hq0_fm hndvd hrem_lt_step hnb
  by_cases h_jlo_q0 : j_lo + q₀ < mY
  · have hpX_rem_lt : mX - pX < mY - q₀ := by omega
    have hXX_copy := hXX
    rcases hXX_copy with ⟨_, _, _, i_st, hi_st, hXi_st⟩
    have hi_st_lt : i_st < x := by omega
    have hj_st_lt : i_st + bound + q₀ < mY := by omega
    have hYj_st : Y ⟨i_st + bound, by omega⟩ = .star := (hmin_pref i_st hi_st_lt).symm.trans hXi_st
    have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
      (i_st + bound) hj_st_lt hYj_st
    exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
  · by_cases hq0_le_jlo : q₀ ≤ j_lo
    · have hmod_ge : mX - pX ≤ j_lo % q₀ := Classical.byContradiction fun hlt =>
        hnb (r1_hno_k_c3_left_exit_mod hall hj_hi hjlo_eq hj_rel hwY hq0_pos hq0_fm
          hq0_le_jlo (by omega))
      have hdiv : (j_lo / q₀) * q₀ + j_lo % q₀ = j_lo := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod j_lo q₀
      have hk_pos : 1 ≤ j_lo / q₀ := Nat.div_pos hq0_le_jlo hq0_pos
      have hkq0_ge : q₀ ≤ (j_lo / q₀) * q₀ := by
        calc q₀ = 1 * q₀ := (Nat.one_mul q₀).symm
          _ ≤ (j_lo / q₀) * q₀ := Nat.mul_le_mul_right q₀ hk_pos
      have hpX_rem_lt : mX - pX < mY - q₀ := by omega
      have hSY : StarYYShift Y dstar q₀ := by
        rcases hwY with ⟨hlo, _⟩ | ⟨_, hhi⟩
        · have h1 := hq0_fm (j_lo - q₀) (by omega)
          have hidx : (⟨j_lo - q₀ + q₀, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          exact r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
            (j_lo - q₀) (by omega) (h1.trans hlo)
        · have h1 := hq0_fm (j_hi - q₀) (by omega)
          have hidx : (⟨j_hi - q₀ + q₀, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          exact r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
            (j_hi - q₀) (by omega) (h1.trans hhi)
      exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
    · exact False.elim (r1_hno_k_c3_T_locked_absurd hinv hmy hpX_le hpX_fm hpX_min hXX hmX'
        hgap_uniq hall hj_hi hjlo_eq hj_rel hx_ge hwY hc (Or.inl rfl) (by omega) hjlo_rem
        hq0_min (by omega) (by omega) hnb)

private theorem r1_blocksCross_neg_contract {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (honly : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
      ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
       (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
      mX - pX ≤ x' ∧ x' < pX)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hpX_pos : 0 < pX := by have := hinv.hd1; have := hXX.1; omega
  have hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark :=
    r1_hnq_new hinv hpX_le
  let P : Nat → Prop := fun x' => ∃ (hx' : x' < mX) (y' : Nat) (hy' : y' < mY),
    (x' : Int) - delta = (y' : Int) ∧
      ((X ⟨x', hx'⟩ = .star ∧ Y ⟨y', hy'⟩ = .col c) ∨
       (X ⟨x', hx'⟩ = .col c ∧ Y ⟨y', hy'⟩ = .star))
  have hexP : ∃ k : Nat, k ≤ mX ∧ P k := by
    rcases hbc.2 with ⟨x₀, hx0, y₀, hy0, hrel0, hw0⟩
    exact ⟨x₀, by omega, hx0, y₀, hy0, hrel0, hw0⟩
  obtain ⟨x, _, ⟨hx_mX, y, hy_mY, hrel_x, hw⟩, hx_min⟩ := r1_exists_min_nat P mX hexP
  obtain ⟨hx_ge, hx_pX⟩ := honly x hx_mX y hy_mY hrel_x hw
  have hx_sym : X ⟨x, hx_mX⟩ = .star ∨ X ⟨x, hx_mX⟩ = .col c := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨dL, j_L, hsc_dL, hgap_dL, hrel_dL⟩ :=
    r1_gap_slot_exists_cross hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new
      hc hx_ge hx_pX hx_sym
  have hfcL : FullMatchCross X Y dL := hsc_dL.1
  by_cases hdL_neg : dL < 0
  · have hne : dL ≠ delta := by
      intro heq
      subst dL
      have hj_eq : j_L = ⟨y, hy_mY⟩ := Fin.ext (by dsimp; omega)
      have h1 := hfcL.2 x hx_mX y hy_mY hrel_x
      rw [← hj_eq] at h1
      rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [hj_eq] at h1; rw [h1', h2'] at h1; cases h1
      · rw [hj_eq] at h1; rw [h1', h2'] at h1; cases h1
    rcases Int.lt_trichotomy delta dL with h_c2 | heq | h_c3
    · let bound : Nat := (-dL).toNat
      let step : Nat := (dL - delta).toNat
      let j_lo : Nat := x + bound
      let j_hi : Nat := y
      have hbnd_pos : 1 ≤ bound := by dsimp [bound]; omega
      have hs_pos : 0 < step := by dsimp [step]; omega
      have hbnd_dL : dL = -(bound : Int) := by dsimp [bound]; omega
      have hstep_def : (step : Int) = dL - delta := by dsimp [step]; omega
      have hjlo_eq : j_lo = x + bound := rfl
      have hj_rel : j_lo + step = j_hi := by dsimp [j_lo, j_hi, bound, step]; omega
      have hj_lo_lt : j_lo < mY := by
        have := j_L.isLt
        have : j_lo = j_L.val := by dsimp [j_lo, bound]; omega
        omega
      have hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
          R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c := by
        intro j hjb hj
        have hi_lt : j - bound < mX := by omega
        have h1 := hfcL.2 (j - bound) hi_lt j (by omega) (by rw [hbnd_dL]; omega)
        have h2 := hbc.1 (j - bound) hi_lt (j + step) hj (by rw [hbnd_dL] at hstep_def; omega)
        rw [← h1]; exact h2
      have hmin_pref : ∀ (x' : Nat) (_ : x' < x),
          X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩ := by
        intro x' hx'
        have hbp := (hbc.1 x' (by omega) (x' + bound + step) (by omega)
          (by rw [hbnd_dL] at hstep_def; omega)).2.2
        rcases hbp with heq | hsc | hcs
        · exact heq
        · exfalso; exact hx_min x' hx' ⟨by omega, x' + bound + step, by omega,
            by rw [hbnd_dL] at hstep_def; omega, Or.inl hsc⟩
        · exfalso; exact hx_min x' hx' ⟨by omega, x' + bound + step, by omega,
            by rw [hbnd_dL] at hstep_def; omega, Or.inr hcs⟩
      have hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hy_mY⟩ = .col c) ∨
                 (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hy_mY⟩ = .star) := by
        have h1 := hfcL.2 x hx_mX j_lo hj_lo_lt (by rw [hbnd_dL]; dsimp [j_lo]; omega)
        rw [← h1]; exact hw
      exact False.elim (r1_hno_k_c2_absurd hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq
        hbc hdel_neg hs_pos hall hy_mY hjlo_eq hj_rel hstep_def hbnd_dL hbnd_pos
        hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX' hmin_pref hwY hw hc hnb)
    · exact False.elim (hne heq.symm)
    · let bound : Nat := (-delta).toNat
      let step : Nat := (delta - dL).toNat
      let j_lo : Nat := y
      let j_hi : Nat := j_lo + step
      have hbnd_pos : 1 ≤ bound := by dsimp [bound]; omega
      have hs_pos : 0 < step := by dsimp [step]; omega
      have hbnd_dL : dL = -((bound + step : Nat) : Int) := by dsimp [bound, step]; omega
      have hjlo_eq : j_lo = x + bound := by dsimp [j_lo, bound]; omega
      have hj_rel : j_lo + step = j_hi := rfl
      have hj_hi_lt : j_hi < mY := by
        have := j_L.isLt
        have : j_hi = j_L.val := by dsimp [j_hi, j_lo, step]; omega
        omega
      have hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY,
          R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c := by
        intro k hkb hk
        have hi_lt : k - bound < mX := by omega
        have h1 := hbc.1 (k - bound) hi_lt k (by omega) (by dsimp [bound]; omega)
        have h2 := hfcL.2 (k - bound) hi_lt (k + step) hk (by rw [hbnd_dL]; omega)
        rw [h2] at h1
        exact r1BlockPair_symm h1
      have hmin_pref : ∀ (x' : Nat) (_ : x' < x),
          X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩ := by
        intro x' hx'
        have hbp := (hbc.1 x' (by omega) (x' + bound) (by omega) (by dsimp [bound]; omega)).2.2
        rcases hbp with heq | hsc | hcs
        · exact heq
        · exfalso; exact hx_min x' hx' ⟨by omega, x' + bound, by omega,
            by dsimp [bound]; omega, Or.inl hsc⟩
        · exfalso; exact hx_min x' hx' ⟨by omega, x' + bound, by omega,
            by dsimp [bound]; omega, Or.inr hcs⟩
      have hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi_lt⟩ = .col c) ∨
                 (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi_lt⟩ = .star) := by
        have h1 := hfcL.2 x hx_mX j_hi hj_hi_lt (by rw [hbnd_dL]; dsimp [j_hi, j_lo, step]; omega)
        rw [← h1]
        rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr ⟨h2', h1'⟩
        · exact Or.inl ⟨h2', h1'⟩
      exact r1_hno_k_c3_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
        hs_pos hbnd_pos hall hj_hi_lt hjlo_eq hj_rel hbnd_dL hfcL hx_ge hx_pX
        hmin_pref hwY hc hnb
  · by_cases hdL_M : dL ≤ (mX : Int) - mY
    · exact False.elim (hnb (r1_blocksCross_of_mid_d hbc hfcL (by omega) hdL_M
        hx_mX hy_mY hrel_x hw (by omega) (by omega)))
    · have hinvR := rectTwoSidedInv_reverse hinv
      have hpX_fmR : FullMatch1 X.reverse pX := fullMatch1_reverse_tm hpX_fm
      have hbcR : BlocksCross X.reverse Y.reverse c ((mX : Int) - mY - delta) :=
        blocksCross_reverse hbc
      have hfcLR : FullMatchCross X.reverse Y.reverse ((mX : Int) - mY - dL) :=
        fullMatchCross_reverseTm hfcL
      let xR : Nat := mX - 1 - x
      let yR : Nat := mY - 1 - y
      have hwR : (X.reverse ⟨xR, by omega⟩ = .star ∧ Y.reverse ⟨yR, by omega⟩ = .col c) ∨
                 (X.reverse ⟨xR, by omega⟩ = .col c ∧ Y.reverse ⟨yR, by omega⟩ = .star) := by
        dsimp [PWord.reverse, xR, yR]
        have hidx1 : (⟨mX - 1 - (mX - 1 - x), by omega⟩ : Fin mX) = ⟨x, hx_mX⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨mY - 1 - (mY - 1 - y), by omega⟩ : Fin mY) = ⟨y, hy_mY⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]; exact hw
      have hb2R : Blocks2 (r1X' pX X.reverse) Y.reverse c :=
        r1_blocksCross_of_neg_d_nonneg_delta hmy hbcR hfcLR
        (by omega) (by omega) (x := xR) (y := yR) (by dsimp [xR]; omega) (by dsimp [yR]; omega)
        (by dsimp [xR, yR]; omega) hwR (by dsimp [xR]; omega)
      exact False.elim (hnb (r1_blocks2_reverse hpX_le hpX_fm hb2R))

private theorem r1_blocksCross_contract {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbc : BlocksCross X Y c delta)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hpX_pos : 0 < pX := by have := hinv.hd1; have := hXX.1; omega
  have hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark :=
    r1_hnq_new hinv hpX_le
  rcases r1_blocksCross_direct hpX_le hpX_fm hbc with hb2 | honly
  · exact False.elim (hnb hb2)
  · by_cases hdel_neg : delta < 0
    · exact r1_blocksCross_neg_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
        hc hbc hdel_neg honly hnb
    · by_cases hdel_M : delta ≤ (mX : Int) - mY
      · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
        obtain ⟨hx_ge, hx_pX⟩ := honly x hx y hy hrel hw
        have hx_sym : X ⟨x, hx⟩ = .star ∨ X ⟨x, hx⟩ = .col c := by
          rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        obtain ⟨d, j, hsc, _, hrel_d⟩ :=
          r1_gap_slot_exists_cross hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new
            hc hx_ge hx_pX hx_sym
        by_cases hd_neg : d < 0
        · exact False.elim (hnb (r1_blocksCross_of_neg_d_nonneg_delta hmy hbc hsc.1
            hd_neg (by omega) hx hy hrel hw (by omega)))
        · by_cases hd_M : d ≤ (mX : Int) - mY
          · exact False.elim (hnb (r1_blocksCross_of_mid_d hbc hsc.1 (by omega) hd_M
              hx hy hrel hw (by omega) (by omega)))
          · have hinvR := rectTwoSidedInv_reverse hinv
            have hpX_fmR : FullMatch1 X.reverse pX := fullMatch1_reverse_tm hpX_fm
            have hbcR := blocksCross_reverse hbc
            have hfcR := fullMatchCross_reverseTm hsc.1
            let xR : Nat := mX - 1 - x
            let yR : Nat := mY - 1 - y
            have hwR : (X.reverse ⟨xR, by omega⟩ = .star ∧ Y.reverse ⟨yR, by omega⟩ = .col c) ∨
                       (X.reverse ⟨xR, by omega⟩ = .col c ∧ Y.reverse ⟨yR, by omega⟩ = .star) := by
              dsimp [PWord.reverse, xR, yR]
              have hidx1 : (⟨mX - 1 - (mX - 1 - x), by omega⟩ : Fin mX) = ⟨x, hx⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx2 : (⟨mY - 1 - (mY - 1 - y), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx1, hidx2]; exact hw
            have hb2R : Blocks2 (r1X' pX X.reverse) Y.reverse c :=
              r1_blocksCross_of_neg_d_nonneg_delta hmy hbcR hfcR
              (by omega) (by omega) (x := xR) (y := yR) (by dsimp [xR]; omega) (by dsimp [yR]; omega)
              (by dsimp [xR, yR]; omega) hwR (by dsimp [xR]; omega)
            exact False.elim (hnb (r1_blocks2_reverse hpX_le hpX_fm hb2R))
      · have hinvR := rectTwoSidedInv_reverse hinv
        have hpX_fmR : FullMatch1 X.reverse pX := fullMatch1_reverse_tm hpX_fm
        have hpX_minR : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X.reverse p := fun p hp0 hplt hfm =>
          hpX_min p hp0 hplt (PWord.reverse_reverse X ▸ fullMatch1_reverse_tm hfm)
        have hXXR : StarXXShift X.reverse dstar pX := starXXShift_reverse hXX
        have hgap_uniqR : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X.reverse Y.reverse d₁ →
            StarCrossShift X.reverse Y.reverse d₂ → HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ →
            ¬ SameRegion mX mY d₁ d₂ := by
          intro d₁ d₂ hd12 hsc1 hsc2 hg1 hg2 hsame
          have hsc1' := starCrossShift_reverse hsc1
          have hsc2' := starCrossShift_reverse hsc2
          rw [PWord.reverse_reverse, PWord.reverse_reverse] at hsc1' hsc2'
          have hg1' := (hitsGap_reverse_iff mX mY pX ((mX : Int) - mY - d₁)).mp
            (by have heq : (mX : Int) - mY - ((mX : Int) - mY - d₁) = d₁ := by omega
                rw [heq]; exact hg1)
          have hg2' := (hitsGap_reverse_iff mX mY pX ((mX : Int) - mY - d₂)).mp
            (by have heq : (mX : Int) - mY - ((mX : Int) - mY - d₂) = d₂ := by omega
                rw [heq]; exact hg2)
          have hsame' : SameRegion mX mY ((mX : Int) - mY - d₂) ((mX : Int) - mY - d₁) := by
            rcases hsame with ⟨h1, h2⟩ | ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
            · exact Or.inl ⟨by omega, by omega⟩
          exact hgap_uniq ((mX : Int) - mY - d₂) ((mX : Int) - mY - d₁)
            (by omega) hsc2' hsc1' hg2' hg1' hsame'
        have hbcR := blocksCross_reverse hbc
        have honlyR : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY),
            (x' : Int) - ((mX : Int) - mY - delta) = y' →
            ((X.reverse ⟨x', by omega⟩ = .star ∧ Y.reverse ⟨y', by omega⟩ = .col c) ∨
             (X.reverse ⟨x', by omega⟩ = .col c ∧ Y.reverse ⟨y', by omega⟩ = .star)) →
            mX - pX ≤ x' ∧ x' < pX := by
          intro x' hx' y' hy' hrel' hw'
          have h := honly (mX - 1 - x') (by omega) (mY - 1 - y') (by omega) (by omega) hw'
          omega
        have hnbR : ¬ Blocks2 (r1X' pX X.reverse) Y.reverse c := fun hb2R =>
          hnb (r1_blocks2_reverse hpX_le hpX_fm hb2R)
        exact r1_blocksCross_neg_contract hinvR hmy hpX_le hpX_fmR hpX_minR hXXR hmX' hgap_uniqR
          hc hbcR (by omega) honlyR hnbR

private theorem r1_both_gap_minimal_q0 {mY q : Nat} {Y : PWord mY q} {P : Nat}
    (hP_pos : 0 < P) (hP_lt : P < mY) (hP_fm : FullMatch1 Y P) :
    ∃ q₀ : Nat, 0 < q₀ ∧ q₀ ≤ P ∧ q₀ < mY ∧ FullMatch1 Y q₀ ∧
      (∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p) := by
  obtain ⟨q₀, hq0_le, ⟨hq0_pos, hq0_lt, hq0_fm⟩, hq0_min_raw⟩ :=
    r1_exists_min_nat (fun p => 0 < p ∧ p < mY ∧ FullMatch1 Y p) P
      ⟨P, Nat.le_refl P, hP_pos, hP_lt, hP_fm⟩
  exact ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm,
    fun p hp0 hplt hfm => hq0_min_raw p hplt ⟨hp0, by omega, hfm⟩⟩

private theorem r1_both_gap_walk_mod_star {mX q pX s : Nat} {X : PWord mX q} {c : Fin q}
    (hbx : Blocks1 X c s)
    (hboth : ∀ (u' : Nat) (hu' : u' + s < mX),
      ((X ⟨u', by omega⟩ = .star ∧ X ⟨u' + s, hu'⟩ = .col c) ∨
       (X ⟨u', by omega⟩ = .col c ∧ X ⟨u' + s, hu'⟩ = .star)) →
      mX - pX ≤ u' ∧ u' + s < pX)
    {i_st : Nat} (hi_lt : i_st < mX - pX) (hX_st : X ⟨i_st, by omega⟩ = .star) :
    X ⟨i_st % s, by have := Nat.mod_le i_st s; omega⟩ = .star ∧
    ∀ (_k : Nat) (hk : i_st % s + s < mX), i_st % s < mX - pX →
      X ⟨i_st % s + s, hk⟩ = .star := by
  have hs0 : 0 < s := hbx.1
  have hmod_le : i_st % s ≤ i_st := Nat.mod_le i_st s
  have hmod_lt : i_st % s < mX - pX := by omega
  have hwalk : ∀ (k : Nat) (hk : i_st % s + k * s ≤ i_st),
      X ⟨i_st % s + k * s, by omega⟩ = X ⟨i_st % s, by omega⟩ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * s = k * s + s := Nat.succ_mul k s
      have hk1 : i_st % s + k * s ≤ i_st := by rw [hmul] at hk; omega
      have hprev := ih hk1
      have hbp := (hbx.2.2.1 (i_st % s + k * s) (by rw [hmul] at hk; omega)).2.2
      have heq_step : X ⟨i_st % s + k * s, by omega⟩ =
          X ⟨i_st % s + (k + 1) * s, by omega⟩ := by
        have hidx : (⟨i_st % s + k * s + s, by rw [hmul] at hk; omega⟩ : Fin mX) =
            ⟨i_st % s + (k + 1) * s, by omega⟩ := Fin.ext (by dsimp; rw [hmul]; omega)
        rcases hbp with heq | hsc | hcs
        · exact hidx ▸ heq
        · exfalso; have hb := hboth (i_st % s + k * s) (by rw [hmul] at hk; omega) (Or.inl hsc); omega
        · exfalso; have hb := hboth (i_st % s + k * s) (by rw [hmul] at hk; omega) (Or.inr hcs); omega
      exact heq_step.symm.trans hprev
  have hdiv : (i_st / s) * s + i_st % s = i_st := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i_st s
  have hmod_st : X ⟨i_st % s, by omega⟩ = .star := by
    have h := hwalk (i_st / s) (by omega)
    have hidx : (⟨i_st % s + (i_st / s) * s, by omega⟩ : Fin mX) = ⟨i_st, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hX_st] at h
    exact h.symm
  refine ⟨hmod_st, fun _ hk _ => ?_⟩
  have hbp := (hbx.2.2.1 (i_st % s) hk).2.2
  rcases hbp with heq | hsc | hcs
  · exact heq.symm.trans hmod_st
  · exfalso; have hb := hboth (i_st % s) hk (Or.inl hsc); omega
  · exfalso; have hb := hboth (i_st % s) hk (Or.inr hcs); omega

private theorem r1_both_gap_blocksCross_of_d_ge0 {mX mY q dstar pX s : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbx : Blocks1 X c s) {u : Nat} (hu : u + s < mX)
    (huw : X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c)
    {d_u : Int} {j_u : Fin mY} (hfc_du : FullMatchCross X Y d_u)
    (hrel_u : (u : Int) = (j_u.val : Int) + d_u) (hd0 : 0 ≤ d_u)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hs0 : 0 < s := hbx.1
  have hj_u_lt := j_u.isLt
  have hbc : BlocksCross X Y c (d_u + (s : Int)) := by
    refine ⟨fun i hi j hj hrel => ?_, u + s, hu, j_u.val, hj_u_lt, by omega, ?_⟩
    · have hi_ge_s : s ≤ i := by omega
      have h1 := hfc_du.2 (i - s) (by omega) j hj (by omega)
      have h2 := hbx.2.2.1 (i - s) (by omega)
      have hidx : (⟨i - s + s, by omega⟩ : Fin mX) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h2
      rw [h1] at h2
      exact r1BlockPair_symm h2
    · have h1 := hfc_du.2 u (by omega) j_u.val hj_u_lt (by omega)
      rw [← h1]
      exact Or.inr ⟨huw.2, huw.1⟩
  exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hc hbc hnb

private theorem r1_both_gap_blocksCross_of_dv_le_M {mX mY q dstar pX s : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbx : Blocks1 X c s) {u : Nat} (hu : u + s < mX)
    (huw : X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c)
    {d_v : Int} {j_v : Fin mY} (hfc_dv : FullMatchCross X Y d_v)
    (hrel_v : (u + s : Int) = (j_v.val : Int) + d_v) (hdM : d_v ≤ (mX : Int) - mY)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hj_v_lt := j_v.isLt
  have hbc : BlocksCross X Y c (d_v - (s : Int)) := by
    refine ⟨fun i hi j hj hrel => ?_, u, by omega, j_v.val, hj_v_lt, by omega, ?_⟩
    · have his_lt : i + s < mX := by omega
      have h1 := hfc_dv.2 (i + s) his_lt j hj (by omega)
      have h2 := hbx.2.2.1 i his_lt
      rw [h1] at h2
      exact h2
    · have h1 := hfc_dv.2 (u + s) hu j_v.val hj_v_lt (by omega)
      rw [← h1]
      exact Or.inl huw
  exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hc hbc hnb

private theorem r1_both_gap_dv_lt_s_contract {mX mY q dstar pX s u : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {d_u d_v : Int} {j_u j_v : Fin mY}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbx : Blocks1 X c s)
    (hboth : ∀ (u' : Nat) (hu' : u' + s < mX),
      ((X ⟨u', by omega⟩ = .star ∧ X ⟨u' + s, hu'⟩ = .col c) ∨
       (X ⟨u', by omega⟩ = .col c ∧ X ⟨u' + s, hu'⟩ = .star)) →
      mX - pX ≤ u' ∧ u' + s < pX)
    (hu : u + s < mX) (hu_ge : mX - pX ≤ u) (hus_lt : u + s < pX)
    (huw : X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c)
    (hdu_neg : d_u < 0) (hsc_du : StarCrossShift X Y d_u) (hgap_du : HitsGap mX mY pX d_u)
    (hrel_u : (u : Int) = (j_u.val : Int) + d_u)
    (hdv_gt : (mX : Int) - mY < d_v) (hsc_dv : StarCrossShift X Y d_v) (hgap_dv : HitsGap mX mY pX d_v)
    (hrel_v : (u + s : Int) = (j_v.val : Int) + d_v)
    (hp_le_dvdu : pX ≤ (d_v - d_u).toNat)
    (hmY_le_usdu : (mY : Int) ≤ (u + s : Int) - d_u)
    (hdv_lt_s : d_v < (s : Int))
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hd1 := hinv.hd1
  have hj_u_lt := j_u.isLt
  have hj_v_lt := j_v.isLt
  have hjv_gt_rem : mX - pX < j_v.val := by omega
  have hjv_lt_shR : j_v.val < mY - 1 - dstar := by
    have := hXX.2.1; omega
  have hju_gt_jv : j_v.val < j_u.val := by omega
  have hj_uv_diff : mX - pX < j_u.val - j_v.val := by omega
  have hminY : ∀ j : Fin mY, Y j ≠ .star ∨ dstar ≤ slotDist mY j := fun j =>
    Classical.or_iff_not_imp_left.mpr fun hst => hinv.hmin.2 (.inr j) (Classical.not_not.mp hst)
  have hYj_u : Y j_u = .star := (hsc_du.1.2 u (by omega) j_u.val hj_u_lt (by omega)).symm.trans huw.1
  have hYj_v : Y j_v = .col c := (hsc_dv.1.2 (u + s) hu j_v.val hj_v_lt (by omega)).symm.trans huw.2
  have hXX_copy := hXX
  rcases hXX_copy with ⟨_, hpX_bnd, _, i_st, hi_st, hXi_st⟩
  have hi_st_lt : i_st < mX - pX := by omega
  obtain ⟨hmod_st, hmod_add_st⟩ := r1_both_gap_walk_mod_star hbx hboth hi_st_lt hXi_st
  let i_st' : Nat := i_st % s
  have hist'_lt_rem : i_st' < mX - pX := Nat.lt_of_le_of_lt (Nat.mod_le i_st s) hi_st_lt
  have hX_ists : X ⟨i_st' + s, by omega⟩ = .star := hmod_add_st 0 (by omega) hist'_lt_rem
  let j_st2 : Nat := (((i_st' + s : Nat) : Int) - d_v).toNat
  have hj_st2_int : (j_st2 : Int) = (i_st' + s : Nat) - d_v := by
    dsimp [j_st2]; omega
  have hj_st2_lt_jv : j_st2 < j_v.val := by omega
  have hY_jst2 : Y ⟨j_st2, by omega⟩ = .star :=
    (hsc_dv.1.2 (i_st' + s) (by omega) j_st2 (by omega) (by omega)).symm.trans hX_ists
  let R1ReachJv : VSlot mX mY → Prop
    | .inr j => j = j_v
    | .inl i => i.val = u + s ∨
        ∃ d' : Int, 0 ≤ d' ∧ d' ≤ (mX : Int) - mY ∧ FullMatchCross X Y d' ∧
          (i.val : Int) = (j_v.val : Int) + d'
  have hQ_dist : ∀ z : VSlot mX mY, R1ReachJv z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inr j =>
      rw [hz]; dsimp [vslotDist2, slotDist]; omega
    | inl i =>
      rcases hz with heq | ⟨d', hd'0, hd'M, _, hrel'⟩
      · dsimp [vslotDist2, slotDist]; omega
      · dsimp [vslotDist2, slotDist]; omega
  have hreach_jv : Reach2 X Y dstar (.inr j_v) := hinv.hreach (.inr j_v) (by
    dsimp [pairAt]; rw [hYj_v]
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨v, w', hpath, he, hnw, _⟩ := r1_reach2_exit_edge hreach_jv R1ReachJv hQ_dist rfl
  have hv := r1_edgePath_end hpath
  cases v with
  | inl i =>
    have hi_gap : mX - pX ≤ i.val ∧ i.val < pX := by
      rcases hv with heq | ⟨d', hd'0, hd'M, _, hrel'⟩
      · omega
      · omega
    rcases he with ⟨ia, ib, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i', j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact False.elim ((r1_gap_no_fmX_edge hpX_min hi_gap.1 hi_gap.2 hp0 hfm heq).1
        (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · exact False.elim ((r1_gap_no_fmX_edge hpX_min hi_gap.1 hi_gap.2 hp0 hfm heq).2
        (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi'_eq : i'.val = i.val := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      have hj'_lt := j'.isLt
      have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
      have hsc_d : StarCrossShift X Y d := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap_d
      by_cases hd_neg : d < 0
      · have hd_eq : d = d_u := Classical.byContradiction fun hne => by
          rcases Int.lt_trichotomy d d_u with hlt | heq | hgt
          · exact hgap_uniq d d_u hlt hsc_d hsc_du hgap_d hgap_du (Or.inl ⟨hd_neg, hdu_neg⟩)
          · exact hne heq
          · exact hgap_uniq d_u d hgt hsc_du hsc_d hgap_du hgap_d (Or.inl ⟨hdu_neg, hd_neg⟩)
        subst d
        rcases hv with heq_us | ⟨d', hd'0, hd'M, hfc', hrel'⟩
        · omega
        · let P' : Nat := (d' - d_u).toNat
          have hP'_pos : 0 < P' := by dsimp [P']; omega
          have hP'_lt : j_v.val + P' < mY := by dsimp [P']; omega
          have hfm_P' : FullMatch1 Y P' := by
            intro j hj
            have h1' := hfc'.2 (j + d'.toNat) (by omega) j (by omega) (by omega)
            have h2' := hfc.2 (j + d'.toNat) (by omega) (j + P') hj (by dsimp [P']; omega)
            exact h1'.symm.trans h2'
          obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
            r1_both_gap_minimal_q0 hP'_pos (by omega) hfm_P'
          have hpX_rem_lt : mX - pX < mY - q₀ := by omega
          have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
            j_st2 (by omega) hY_jst2
          exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
      · by_cases hd_M : d ≤ (mX : Int) - mY
        · rcases hv with heq_us | ⟨d', hd'0, hd'M, hfc', hrel'⟩
          · have hbc_d : BlocksCross X Y c (d - (s : Int)) := by
              refine ⟨fun a ha b hb hrel_ab => ?_, u, by omega, j'.val, hj'_lt, by omega, ?_⟩
              · have has_lt : a + s < mX := by omega
                have h1' := hfc.2 (a + s) has_lt b hb (by omega)
                have h2' := hbx.2.2.1 a has_lt
                rw [h1'] at h2'; exact h2'
              · have h1' := hfc.2 (u + s) hu j'.val hj'_lt (by omega)
                rw [← h1']; exact Or.inl huw
            exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
              hc hbc_d hnb
          · have hd_eq : d = d' := Classical.byContradiction fun hne => by
              have hgap_d' : HitsGap mX mY pX d' := ⟨by omega, by omega⟩
              have hsc_d' : StarCrossShift X Y d' := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc' hgap_d'
              rcases Int.lt_trichotomy d d' with hlt | heq | hgt
              · exact hgap_uniq d d' hlt hsc_d hsc_d' hgap_d hgap_d'
                  (Or.inr (Or.inl ⟨by omega, hd_M, hd'0, hd'M⟩))
              · exact hne heq
              · exact hgap_uniq d' d hgt hsc_d' hsc_d hgap_d' hgap_d
                  (Or.inr (Or.inl ⟨hd'0, hd'M, by omega, hd_M⟩))
            subst d
            have hj'_eq : j' = j_v := Fin.ext (by omega)
            exact False.elim (hnw (by change R1ReachJv (.inr j'); exact hj'_eq))
        · have hd_eq : d = d_v := Classical.byContradiction fun hne => by
            rcases Int.lt_trichotomy d d_v with hlt | heq | hgt
            · exact hgap_uniq d d_v hlt hsc_d hsc_dv hgap_d hgap_dv (Or.inr (Or.inr ⟨by omega, hdv_gt⟩))
            · exact hne heq
            · exact hgap_uniq d_v d hgt hsc_dv hsc_d hgap_dv hgap_d (Or.inr (Or.inr ⟨hdv_gt, by omega⟩))
          subst d
          rcases hv with heq_us | ⟨d', hd'0, hd'M, hfc', hrel'⟩
          · have hj'_eq : j' = j_v := Fin.ext (by omega)
            exact False.elim (hnw (by change R1ReachJv (.inr j'); exact hj'_eq))
          · let P'' : Nat := (d_v - d').toNat
            have hP''_pos : 0 < P'' := by dsimp [P'']; omega
            have hP''_le_jv : P'' ≤ j_v.val := by dsimp [P'']; omega
            have hfm_P'' : FullMatch1 Y P'' := by
              intro j hj
              have h1' := hfc.2 (j + d'.toNat + P'') (by dsimp [P'']; omega) j (by omega) (by dsimp [P'']; omega)
              have h2' := hfc'.2 (j + d'.toNat + P'') (by dsimp [P'']; omega) (j + P'') hj (by dsimp [P'']; omega)
              exact h1'.symm.trans h2'
            obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
              r1_both_gap_minimal_q0 hP''_pos (by omega) hfm_P''
            have hpX_rem_lt : mX - pX < mY - q₀ := by omega
            have h1' := hq0_fm (j_u.val - q₀) (by omega)
            have hidx : (⟨j_u.val - q₀ + q₀, by omega⟩ : Fin mY) = j_u := Fin.ext (by dsimp; omega)
            rw [hidx] at h1'
            have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
              (j_u.val - q₀) (by omega) (h1'.trans hYj_u)
            exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
    · cases h1
  | inr j =>
    have hj_eq : j = j_v := hv
    subst j
    rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, q, hq_pos, hfm, heq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i', j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · subst h2
      have hj1_eq : j₁ = j_v := (Sum.inr.inj h1).symm
      rw [hj1_eq] at heq
      obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
        r1_both_gap_minimal_q0 hq_pos (by omega) hfm
      have hpX_rem_lt : mX - pX < mY - q₀ := by omega
      have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
        j_st2 (by omega) hY_jst2
      exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
    · subst h2
      have hj2_eq : j₂ = j_v := (Sum.inr.inj h1).symm
      rw [hj2_eq] at heq
      obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
        r1_both_gap_minimal_q0 hq_pos (by omega) hfm
      have hpX_rem_lt : mX - pX < mY - q₀ := by omega
      have h1' := hq0_fm (j_u.val - q₀) (by omega)
      have hidx : (⟨j_u.val - q₀ + q₀, by omega⟩ : Fin mY) = j_u := Fin.ext (by dsimp; omega)
      rw [hidx] at h1'
      have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
        (j_u.val - q₀) (by omega) (h1'.trans hYj_u)
      exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
    · cases h1
    · have hj'_eq : j' = j_v := (Sum.inr.inj h1).symm
      subst j'
      subst h2
      have hi'_lt := i'.isLt
      by_cases hd_neg : d < 0
      · exfalso
        have hdu_lt_d : d_u < d := by omega
        have hsc_du_copy := hsc_du
        rcases hsc_du_copy with ⟨_, i₁, j₁, hrel1, _, hYj1⟩
        have hj1_lt := j₁.isLt
        have hi1_lt : (j₁.val : Int) + d < mX := by omega
        have h0_i1 : 0 ≤ (j₁.val : Int) + d := by omega
        let x1 : Nat := ((j₁.val : Int) + d).toNat
        have hX_x1 : X ⟨x1, by dsimp [x1]; omega⟩ = .star :=
          (hfc.2 x1 (by dsimp [x1]; omega) j₁.val hj1_lt (by dsimp [x1]; omega)).trans hYj1
        have hsc_d : StarCrossShift X Y d := ⟨hfc, ⟨x1, by dsimp [x1]; omega⟩, j₁, by dsimp [x1]; omega, hX_x1, hYj1⟩
        have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
        exact hgap_uniq d_u d hdu_lt_d hsc_du hsc_d hgap_du hgap_d (Or.inl ⟨hdu_neg, hd_neg⟩)
      · by_cases hd_M : d ≤ (mX : Int) - mY
        · exact False.elim (hnw (Or.inr ⟨d, by omega, hd_M, hfc, by omega⟩))
        · exfalso
          by_cases hd_lt_dv : d < d_v
          · have hsc_dv_copy := hsc_dv
            rcases hsc_dv_copy with ⟨_, i₂, j₂, hrel2, _, hYj2⟩
            have hi2_lt := i₂.isLt
            have hj2_lt := j₂.isLt
            let x2 : Nat := ((j₂.val : Int) + d).toNat
            have hX_x2 : X ⟨x2, by dsimp [x2]; omega⟩ = .star :=
              (hfc.2 x2 (by dsimp [x2]; omega) j₂.val hj2_lt (by dsimp [x2]; omega)).trans hYj2
            have hsc_d : StarCrossShift X Y d := ⟨hfc, ⟨x2, by dsimp [x2]; omega⟩, j₂, by dsimp [x2]; omega, hX_x2, hYj2⟩
            have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
            exact hgap_uniq d d_v hd_lt_dv hsc_d hsc_dv hgap_d hgap_dv (Or.inr (Or.inr ⟨by omega, hdv_gt⟩))
          · by_cases hdeq : d = d_v
            · subst d
              have hi'_eq : i'.val = u + s := by omega
              exact hnw (Or.inl hi'_eq)
            · have hdv_lt_d : d_v < d := by omega
              have hd_lt_pX : d < (pX : Int) := by omega
              have hX_ip : X ⟨i_st + pX, hi_st⟩ = .star := (hpX_fm i_st hi_st).symm.trans hXi_st
              let j_ip : Nat := (((i_st + pX : Nat) : Int) - d).toNat
              have hjip_lt : j_ip < mY := by dsimp [j_ip]; omega
              have hY_jip : Y ⟨j_ip, hjip_lt⟩ = .star :=
                (hfc.2 (i_st + pX) hi_st j_ip hjip_lt (by dsimp [j_ip]; omega)).symm.trans hX_ip
              have hsc_d : StarCrossShift X Y d := ⟨hfc, ⟨i_st + pX, hi_st⟩, ⟨j_ip, hjip_lt⟩,
                by dsimp [j_ip]; omega, hX_ip, hY_jip⟩
              have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
              exact hgap_uniq d_v d hdv_lt_d hsc_dv hsc_d hgap_dv hgap_d (Or.inr (Or.inr ⟨hdv_gt, by omega⟩))

private theorem r1_both_gap_rem_lt_mus_contract {mX mY q dstar pX s u : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {d_u d_v : Int} {j_u j_v : Fin mY}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (_hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (_hbx : Blocks1 X c s)
    (hu : u + s < mX) (hu_ge : mX - pX ≤ u) (hus_lt : u + s < pX)
    (huw : X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c)
    (hdu_neg : d_u < 0) (hsc_du : StarCrossShift X Y d_u) (hgap_du : HitsGap mX mY pX d_u)
    (hrel_u : (u : Int) = (j_u.val : Int) + d_u)
    (hdv_gt : (mX : Int) - mY < d_v) (hsc_dv : StarCrossShift X Y d_v) (hgap_dv : HitsGap mX mY pX d_v)
    (hrel_v : (u + s : Int) = (j_v.val : Int) + d_v)
    (hp_le_dvdu : pX ≤ (d_v - d_u).toNat)
    (hmY_le_usdu : (mY : Int) ≤ (u + s : Int) - d_u)
    (hmX_lt : (mX : Int) < (mY : Int) + d_u + (s : Int))
    (hmid_only : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → FullMatchCross X Y d →
      (u : Int) < d ∧ d + (mY : Int) ≤ (u + s : Int))
    (_hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hd1 := hinv.hd1
  have hj_u_lt := j_u.isLt
  have hju_gt_rem : mX - pX < j_u.val := by omega
  have hju_lt_shR : j_u.val < mY - 1 - dstar := by
    have := hXX.2.1; omega
  have hminY : ∀ j : Fin mY, Y j ≠ .star ∨ dstar ≤ slotDist mY j := fun j =>
    Classical.or_iff_not_imp_left.mpr fun hst => hinv.hmin.2 (.inr j) (Classical.not_not.mp hst)
  have hYj_u : Y j_u = .star := (hsc_du.1.2 u (by omega) j_u.val hj_u_lt (by omega)).symm.trans huw.1
  let R1StarJu : VSlot mX mY → Prop
    | .inr j => j = j_u
    | .inl i => i.val = u ∨
        ∃ d' : Int, 0 ≤ d' ∧ d' ≤ (mX : Int) - mY ∧ FullMatchCross X Y d' ∧
          (i.val : Int) = (j_u.val : Int) + d'
  have hQ_dist : ∀ z : VSlot mX mY, R1StarJu z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inr j =>
      rw [hz]; dsimp [vslotDist2, slotDist]; omega
    | inl i =>
      rcases hz with heq | ⟨d', hd'0, hd'M, hfc', hrel'⟩
      · dsimp [vslotDist2, slotDist]; omega
      · have hmid := hmid_only d' hd'0 hd'M hfc'
        dsimp [vslotDist2, slotDist]; omega
  rcases hinv.hmin.1 with ⟨u₀, hu0_st, hu0_dist⟩
  have hnotQ_u0 : ¬ R1StarJu u₀ := fun hQ => by
    have := hQ_dist u₀ hQ; omega
  have hQ_ju : R1StarJu (.inr j_u) := rfl
  have hsc_ju := hinv.hsconn (.inr j_u) u₀ hYj_u hu0_st
  obtain ⟨v, w', hpath, he, hnw, _, _⟩ := r1_starConn_exit_edge hsc_ju R1StarJu hQ_ju hnotQ_u0
  have hv := r1_edgePath_end hpath
  cases v with
  | inl i =>
    have hi_gap : mX - pX ≤ i.val ∧ i.val < pX := by
      rcases hv with heq | ⟨d', hd'0, hd'M, hfc', hrel'⟩
      · omega
      · have hmid := hmid_only d' hd'0 hd'M hfc'; omega
    rcases he with ⟨_, _, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i', j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact False.elim ((r1_gap_no_fmX_edge hpX_min hi_gap.1 hi_gap.2 hp0 hfm heq).1
        (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · exact False.elim ((r1_gap_no_fmX_edge hpX_min hi_gap.1 hi_gap.2 hp0 hfm heq).2
        (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi'_eq : i'.val = i.val := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      have hj'_lt := j'.isLt
      have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
      have hsc_d : StarCrossShift X Y d := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap_d
      by_cases hd_neg : d < 0
      · have hd_eq : d = d_u := Classical.byContradiction fun hne => by
          rcases Int.lt_trichotomy d d_u with hlt | heq | hgt
          · exact hgap_uniq d d_u hlt hsc_d hsc_du hgap_d hgap_du (Or.inl ⟨hd_neg, hdu_neg⟩)
          · exact hne heq
          · exact hgap_uniq d_u d hgt hsc_du hsc_d hgap_du hgap_d (Or.inl ⟨hdu_neg, hd_neg⟩)
        subst d
        rcases hv with heq_u | ⟨d', hd'0, hd'M, hfc', hrel'⟩
        · have hj'_eq : j' = j_u := Fin.ext (by omega)
          exact False.elim (hnw (by change R1StarJu (.inr j'); exact hj'_eq))
        · have hmid := hmid_only d' hd'0 hd'M hfc'
          let P₁ : Nat := (d' - d_u).toNat
          have hP₁_pos : 0 < P₁ := by dsimp [P₁]; omega
          have hP₁_lt : j_u.val + P₁ < mY := by dsimp [P₁]; omega
          have hfm_P₁ : FullMatch1 Y P₁ := by
            intro j hj
            have h1' := hfc'.2 (j + d'.toNat) (by omega) j (by omega) (by omega)
            have h2' := hfc.2 (j + d'.toNat) (by omega) (j + P₁) hj (by dsimp [P₁]; omega)
            exact h1'.symm.trans h2'
          obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
            r1_both_gap_minimal_q0 hP₁_pos (by omega) hfm_P₁
          have hpX_rem_lt : mX - pX < mY - q₀ := by omega
          have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
            j_u.val (by omega) hYj_u
          exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
      · by_cases hd_M : d ≤ (mX : Int) - mY
        · rcases hv with heq_u | ⟨d', hd'0, hd'M, hfc', hrel'⟩
          · have hmid := hmid_only d (by omega) hd_M hfc; omega
          · have hd_eq : d = d' := Classical.byContradiction fun hne => by
              have hmid := hmid_only d' hd'0 hd'M hfc'
              have hgap_d' : HitsGap mX mY pX d' := ⟨by omega, by omega⟩
              have hsc_d' : StarCrossShift X Y d' := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc' hgap_d'
              rcases Int.lt_trichotomy d d' with hlt | heq | hgt
              · exact hgap_uniq d d' hlt hsc_d hsc_d' hgap_d hgap_d'
                  (Or.inr (Or.inl ⟨by omega, hd_M, hd'0, hd'M⟩))
              · exact hne heq
              · exact hgap_uniq d' d hgt hsc_d' hsc_d hgap_d' hgap_d
                  (Or.inr (Or.inl ⟨hd'0, hd'M, by omega, hd_M⟩))
            subst d
            have hj'_eq : j' = j_u := Fin.ext (by omega)
            exact False.elim (hnw (by change R1StarJu (.inr j'); exact hj'_eq))
        · have hd_eq : d = d_v := Classical.byContradiction fun hne => by
            rcases Int.lt_trichotomy d d_v with hlt | heq | hgt
            · exact hgap_uniq d d_v hlt hsc_d hsc_dv hgap_d hgap_dv (Or.inr (Or.inr ⟨by omega, hdv_gt⟩))
            · exact hne heq
            · exact hgap_uniq d_v d hgt hsc_dv hsc_d hgap_dv hgap_d (Or.inr (Or.inr ⟨hdv_gt, by omega⟩))
          subst d
          rcases hv with heq_u | ⟨d', hd'0, hd'M, hfc', hrel'⟩
          · omega
          · have hmid := hmid_only d' hd'0 hd'M hfc'
            let P₂ : Nat := (d_v - d').toNat
            have hP₂_pos : 0 < P₂ := by dsimp [P₂]; omega
            have hP₂_le_ju : P₂ ≤ j_u.val := by dsimp [P₂]; omega
            have hfm_P₂ : FullMatch1 Y P₂ := by
              intro j hj
              have h1' := hfc.2 (j + d'.toNat + P₂) (by dsimp [P₂]; omega) j (by omega) (by dsimp [P₂]; omega)
              have h2' := hfc'.2 (j + d'.toNat + P₂) (by dsimp [P₂]; omega) (j + P₂) hj (by dsimp [P₂]; omega)
              exact h1'.symm.trans h2'
            obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
              r1_both_gap_minimal_q0 hP₂_pos (by omega) hfm_P₂
            have hpX_rem_lt : mX - pX < mY - q₀ := by omega
            have h1' := hq0_fm (j_u.val - q₀) (by omega)
            have hidx : (⟨j_u.val - q₀ + q₀, by omega⟩ : Fin mY) = j_u := Fin.ext (by dsimp; omega)
            rw [hidx] at h1'
            have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
              (j_u.val - q₀) (by omega) (h1'.trans hYj_u)
            exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
    · cases h1
  | inr j =>
    have hj_eq : j = j_u := hv
    subst j
    rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, q, hq_pos, hfm, heq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i', j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · subst h2
      have hj1_eq : j₁ = j_u := (Sum.inr.inj h1).symm
      rw [hj1_eq] at heq
      obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
        r1_both_gap_minimal_q0 hq_pos (by omega) hfm
      have hpX_rem_lt : mX - pX < mY - q₀ := by omega
      have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
        j_u.val (by omega) hYj_u
      exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
    · subst h2
      have hj2_eq : j₂ = j_u := (Sum.inr.inj h1).symm
      rw [hj2_eq] at heq
      obtain ⟨q₀, hq0_pos, hq0_le, hq0_lt, hq0_fm, hq0_min⟩ :=
        r1_both_gap_minimal_q0 hq_pos (by omega) hfm
      have hpX_rem_lt : mX - pX < mY - q₀ := by omega
      have h1' := hq0_fm (j_u.val - q₀) (by omega)
      have hidx : (⟨j_u.val - q₀ + q₀, by omega⟩ : Fin mY) = j_u := Fin.ext (by dsimp; omega)
      rw [hidx] at h1'
      have hSY := r1_starYYShift_of_star_witness hminY hq0_pos hq0_lt hq0_fm
        (j_u.val - q₀) (by omega) (h1'.trans hYj_u)
      exact rect_r1_e1e2_contract hinv hmy hXX hpX_min hgap_uniq hSY hq0_min hpX_rem_lt
    · cases h1
    · have hj'_eq : j' = j_u := (Sum.inr.inj h1).symm
      subst j'
      subst h2
      have hi'_lt := i'.isLt
      by_cases hd_neg : d < 0
      · exfalso
        by_cases hdeq : d = d_u
        · subst d
          have hi'_eq : i'.val = u := by omega
          exact hnw (Or.inl hi'_eq)
        · have hX_i' : X i' = .star := (hfc.2 i'.val hi'_lt j_u.val hj_u_lt hrel).trans hYj_u
          have hsc_d : StarCrossShift X Y d := ⟨hfc, i', j_u, by omega, hX_i', hYj_u⟩
          by_cases hd_lt_du : d < d_u
          · have hnot_hg : ¬ HitsGap mX mY pX d := fun hhg =>
              hgap_uniq d d_u hd_lt_du hsc_d hsc_du hhg hgap_du (Or.inl ⟨hd_neg, hdu_neg⟩)
            have hhg1 : d ≤ (pX : Int) - 1 := by omega
            have hmYd : d + (mY : Int) - 1 < (mX : Int) - pX := by
              refine Classical.byContradiction fun hge => hnot_hg ⟨hhg1, by omega⟩
            omega
          · have hdu_lt_d : d_u < d := by omega
            have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
            exact hgap_uniq d_u d hdu_lt_d hsc_du hsc_d hgap_du hgap_d (Or.inl ⟨hdu_neg, hd_neg⟩)
      · by_cases hd_M : d ≤ (mX : Int) - mY
        · exact False.elim (hnw (Or.inr ⟨d, by omega, hd_M, hfc, by omega⟩))
        · exfalso
          have hfc_dvdu : FullMatch1 X (d - d_u).toNat := by
            intro a ha
            have ha1 : 0 ≤ (a : Int) - d_u := by omega
            have ha2 : (a : Int) - d_u < mY := by omega
            have ha_j : ((a : Int) - d_u).toNat < mY := by omega
            have h1' := hsc_du.1.2 a (by omega) ((a : Int) - d_u).toNat ha_j (by omega)
            have h2' := hfc.2 (a + (d - d_u).toNat) (by omega) ((a : Int) - d_u).toNat ha_j (by omega)
            exact h1'.trans h2'.symm
          have hp_le : pX ≤ (d - d_u).toNat := Classical.byContradiction fun hlt =>
            hpX_min (d - d_u).toNat (by omega) (by omega) hfc_dvdu
          omega

private theorem r1_blocks1_X_both_gap_star_contract {mX mY q dstar pX s u : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbx : Blocks1 X c s)
    (hboth : ∀ (u' : Nat) (hu' : u' + s < mX),
      ((X ⟨u', by omega⟩ = .star ∧ X ⟨u' + s, hu'⟩ = .col c) ∨
       (X ⟨u', by omega⟩ = .col c ∧ X ⟨u' + s, hu'⟩ = .star)) →
      mX - pX ≤ u' ∧ u' + s < pX)
    (hu : u + s < mX) (hu_ge : mX - pX ≤ u) (hus_lt : u + s < pX)
    (huw : X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hpX_pos : 0 < pX := by have := hinv.hd1; have := hXX.1; omega
  have hnq_new : ∀ z : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y z ≠ .qmark :=
    r1_hnq_new hinv hpX_le
  have hs0 : 0 < s := hbx.1
  obtain ⟨d_u, j_u, hsc_du, hgap_du, hrel_u⟩ :=
    r1_gap_slot_exists_cross hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new
      hc hu_ge (by omega) (Or.inl huw.1)
  obtain ⟨d_v, j_v, hsc_dv, hgap_dv, hrel_v⟩ :=
    r1_gap_slot_exists_cross hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new
      hc (by omega) hus_lt (Or.inr huw.2)
  by_cases hdu_0 : 0 ≤ d_u
  · exact r1_both_gap_blocksCross_of_d_ge0 hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
      hc hbx hu huw hsc_du.1 hrel_u hdu_0 hnb
  · by_cases hdv_M : d_v ≤ (mX : Int) - mY
    · exact r1_both_gap_blocksCross_of_dv_le_M hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
        hc hbx hu huw hsc_dv.1 hrel_v hdv_M hnb
    · have hdu_neg : d_u < 0 := by omega
      have hdv_gt : (mX : Int) - mY < d_v := by omega
      by_cases husdu_lt : (u + s : Int) - d_u < mY
      · have hj'_0 : 0 ≤ (u + s : Int) - d_u := by omega
        let j' : Nat := ((u + s : Int) - d_u).toNat
        have hbc : BlocksCross X Y c (d_u - (s : Int)) := by
          refine ⟨fun i hi j hj hrel => ?_, u, by omega, j', by dsimp [j']; omega,
            by dsimp [j']; omega, ?_⟩
          · have his_lt : i + s < mX := by omega
            have h1 := hsc_du.1.2 (i + s) his_lt j hj (by omega)
            have h2 := hbx.2.2.1 i his_lt
            rw [h1] at h2; exact h2
          · have h1 := hsc_du.1.2 (u + s) hu j' (by dsimp [j']; omega) (by dsimp [j']; omega)
            rw [← h1]; exact Or.inl huw
        exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hc hbc hnb
      · by_cases hudv_0 : 0 ≤ (u : Int) - d_v
        · have hj'_lt : (u : Int) - d_v < mY := by have := j_v.isLt; omega
          let j' : Nat := ((u : Int) - d_v).toNat
          have hbc : BlocksCross X Y c (d_v + (s : Int)) := by
            refine ⟨fun i hi j hj hrel => ?_, u + s, hu, j', by dsimp [j']; omega,
              by dsimp [j']; omega, ?_⟩
            · have hi_ge_s : s ≤ i := by omega
              have h1 := hsc_dv.1.2 (i - s) (by omega) j hj (by omega)
              have h2 := hbx.2.2.1 (i - s) (by omega)
              have hidx : (⟨i - s + s, by omega⟩ : Fin mX) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; rw [h1] at h2; exact r1BlockPair_symm h2
            · have h1 := hsc_dv.1.2 u (by omega) j' (by dsimp [j']; omega) (by dsimp [j']; omega)
              rw [← h1]; exact Or.inr ⟨huw.2, huw.1⟩
          exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hc hbc hnb
        · have hmY_le_usdu : (mY : Int) ≤ (u + s : Int) - d_u := by omega
          have hu_lt_dv : (u : Int) < d_v := by omega
          have hfc_dvdu : FullMatch1 X (d_v - d_u).toNat := by
            intro i hi
            have hi1 : 0 ≤ (i : Int) - d_u := by omega
            have hi2 : (i : Int) - d_u < mY := by omega
            let j' : Nat := ((i : Int) - d_u).toNat
            have h1 := hsc_du.1.2 i (by omega) j' (by dsimp [j']; omega) (by dsimp [j']; omega)
            have h2 := hsc_dv.1.2 (i + (d_v - d_u).toNat) (by omega) j' (by dsimp [j']; omega)
              (by dsimp [j']; omega)
            exact h1.trans h2.symm
          have hp_le_dvdu : pX ≤ (d_v - d_u).toNat := Classical.byContradiction fun hlt =>
            hpX_min (d_v - d_u).toNat (by omega) (by omega) hfc_dvdu
          by_cases hdv_lt_s : d_v < (s : Int)
          · exact r1_both_gap_dv_lt_s_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
              hc hbx hboth hu hu_ge hus_lt huw hdu_neg hsc_du hgap_du hrel_u
              hdv_gt hsc_dv hgap_dv hrel_v hp_le_dvdu hmY_le_usdu hdv_lt_s hnb
          · have hs_le_dv : (s : Int) ≤ d_v := by omega
            by_cases hmX_lt : (mX : Int) < (mY : Int) + d_u + (s : Int)
            · by_cases hex_mid : ∃ d : Int, 0 ≤ d ∧ d ≤ (mX : Int) - mY ∧ FullMatchCross X Y d ∧
                  (d ≤ (u : Int) ∨ (u + s : Int) < d + (mY : Int))
              · rcases hex_mid with ⟨d, hd0, hdM, hfc, hdu | husd⟩
                · have hbc_d : BlocksCross X Y c (d + (s : Int)) := by
                    refine ⟨fun a ha b hb hrel_ab => ?_, u + s, hu, ((u : Int) - d).toNat, by omega, by omega, ?_⟩
                    · have has_ge : s ≤ a := by omega
                      have h1 := hfc.2 (a - s) (by omega) b hb (by omega)
                      have h2 := hbx.2.2.1 (a - s) (by omega)
                      have hidx : (⟨a - s + s, by omega⟩ : Fin mX) = ⟨a, ha⟩ := Fin.ext (by dsimp; omega)
                      rw [hidx] at h2; rw [h1] at h2; exact r1BlockPair_symm h2
                    · have h1 := hfc.2 u (by omega) ((u : Int) - d).toNat (by omega) (by omega)
                      rw [← h1]; exact Or.inr ⟨huw.2, huw.1⟩
                  exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
                    hc hbc_d hnb
                · have hbc_d : BlocksCross X Y c (d - (s : Int)) := by
                    refine ⟨fun a ha b hb hrel_ab => ?_, u, by omega, ((u + s : Int) - d).toNat, by omega, by omega, ?_⟩
                    · have has_lt : a + s < mX := by omega
                      have h1 := hfc.2 (a + s) has_lt b hb (by omega)
                      have h2 := hbx.2.2.1 a has_lt
                      rw [h1] at h2; exact h2
                    · have h1 := hfc.2 (u + s) hu ((u + s : Int) - d).toNat (by omega) (by omega)
                      rw [← h1]; exact Or.inl huw
                  exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
                    hc hbc_d hnb
              · have hmid_only : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → FullMatchCross X Y d →
                    (u : Int) < d ∧ d + (mY : Int) ≤ (u + s : Int) := by
                  intro d hd0 hdM hfc
                  refine ⟨Classical.byContradiction fun hle => hex_mid ⟨d, hd0, hdM, hfc, Or.inl (by omega)⟩,
                    Classical.byContradiction fun hlt => hex_mid ⟨d, hd0, hdM, hfc, Or.inr (by omega)⟩⟩
                exact r1_both_gap_rem_lt_mus_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
                  hc hbx hu hu_ge hus_lt huw hdu_neg hsc_du hgap_du hrel_u
                  hdv_gt hsc_dv hgap_dv hrel_v hp_le_dvdu hmY_le_usdu hmX_lt hmid_only hnb
            · have hmY_du_s_le : (mY : Int) + d_u + (s : Int) ≤ (mX : Int) := by omega
              let k : Nat := j_u.val - j_v.val
              have hj_u_lt := j_u.isLt
              have hj_v_lt := j_v.isLt
              have hk_pos : 0 < k := by dsimp [k]; omega
              have hk_lt : k < mY := by dsimp [k]; omega
              have hby : Blocks1 Y c k := by
                refine ⟨hk_pos, hk_lt, fun j hj => ?_, j_v.val, by dsimp [k] at *; omega, ?_⟩
                · let i : Nat := j + d_v.toNat - s
                  have hi_s : i + s < mX := by dsimp [i, k] at hj ⊢; omega
                  have hbp := hbx.2.2.1 i hi_s
                  have h1 := hsc_dv.1.2 (i + s) hi_s j (by omega) (by dsimp [i]; omega)
                  have h2 := hsc_du.1.2 i (by omega) (j + k) hj (by dsimp [i, k]; omega)
                  rw [← h2, ← h1]
                  exact r1BlockPair_symm hbp
                · have h1 := hsc_dv.1.2 (u + s) hu j_v.val hj_v_lt (by omega)
                  have h2 := hsc_du.1.2 u (by omega) j_u.val hj_u_lt (by omega)
                  have hidx : (⟨j_v.val + k, by dsimp [k]; omega⟩ : Fin mY) = j_u :=
                    Fin.ext (by dsimp [k]; omega)
                  rw [hidx, ← h1, ← h2]
                  exact Or.inr ⟨huw.2, huw.1⟩
              exact False.elim (hnb (Or.inr (Or.inl ⟨k, hby⟩)))

private theorem r1_blocks1_X_contract {mX mY q dstar pX s : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbx : Blocks1 X c s)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  have hpX_pos : 0 < pX := by have := hinv.hd1; have := hXX.1; omega
  have hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark :=
    r1_hnq_new hinv hpX_le
  by_cases hnot_both : ¬ (∀ (u : Nat) (hu : u + s < mX),
      ((X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
       (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) →
      mX - pX ≤ u ∧ u + s < pX)
  · exact False.elim (hnb (r1_blocks1_X_non_both_gap hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX
      hgap_uniq hmX' hnq_new hc hbx hnot_both))
  · have hboth : ∀ (u : Nat) (hu : u + s < mX),
        ((X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
         (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) →
        mX - pX ≤ u ∧ u + s < pX :=
      Classical.not_not.mp hnot_both
    rcases hbx.2.2.2 with ⟨u, hu, huw⟩
    obtain ⟨hu_ge, hus_lt⟩ := hboth u hu huw
    rcases huw with hsc | hcs
    · exact r1_blocks1_X_both_gap_star_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
        hc hbx hboth hu hu_ge hus_lt hsc hnb
    · have hinvR := rectTwoSidedInv_reverse hinv
      have hpX_fmR : FullMatch1 X.reverse pX := fullMatch1_reverse_tm hpX_fm
      have hpX_minR : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X.reverse p := fun p hp0 hplt hfm =>
        hpX_min p hp0 hplt (PWord.reverse_reverse X ▸ fullMatch1_reverse_tm hfm)
      have hXXR : StarXXShift X.reverse dstar pX := starXXShift_reverse hXX
      have hgap_uniqR : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X.reverse Y.reverse d₁ →
          StarCrossShift X.reverse Y.reverse d₂ → HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ →
          ¬ SameRegion mX mY d₁ d₂ := by
        intro d₁ d₂ hd12 hsc1 hsc2 hg1 hg2 hsame
        have hsc1' := starCrossShift_reverse hsc1
        have hsc2' := starCrossShift_reverse hsc2
        rw [PWord.reverse_reverse, PWord.reverse_reverse] at hsc1' hsc2'
        have hg1' := (hitsGap_reverse_iff mX mY pX ((mX : Int) - mY - d₁)).mp
          (by have heq : (mX : Int) - mY - ((mX : Int) - mY - d₁) = d₁ := by omega
              rw [heq]; exact hg1)
        have hg2' := (hitsGap_reverse_iff mX mY pX ((mX : Int) - mY - d₂)).mp
          (by have heq : (mX : Int) - mY - ((mX : Int) - mY - d₂) = d₂ := by omega
              rw [heq]; exact hg2)
        have hsame' : SameRegion mX mY ((mX : Int) - mY - d₂) ((mX : Int) - mY - d₁) := by
          rcases hsame with ⟨h1, h2⟩ | ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
          · exact Or.inl ⟨by omega, by omega⟩
        exact hgap_uniq ((mX : Int) - mY - d₂) ((mX : Int) - mY - d₁)
          (by omega) hsc2' hsc1' hg2' hg1' hsame'
      have hbxR : Blocks1 X.reverse c s := blocks1_reverse hbx
      have hbothR : ∀ (u' : Nat) (hu' : u' + s < mX),
          ((X.reverse ⟨u', by omega⟩ = .star ∧ X.reverse ⟨u' + s, hu'⟩ = .col c) ∨
           (X.reverse ⟨u', by omega⟩ = .col c ∧ X.reverse ⟨u' + s, hu'⟩ = .star)) →
          mX - pX ≤ u' ∧ u' + s < pX := by
        intro u' hu' hw'
        have hw0 : (X ⟨mX - 1 - (u' + s), by omega⟩ = .star ∧ X ⟨mX - 1 - (u' + s) + s, by omega⟩ = .col c) ∨
            (X ⟨mX - 1 - (u' + s), by omega⟩ = .col c ∧ X ⟨mX - 1 - (u' + s) + s, by omega⟩ = .star) := by
          dsimp [PWord.reverse] at hw'
          have hidx : (⟨mX - 1 - (u' + s) + s, by omega⟩ : Fin mX) = ⟨mX - 1 - u', by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          rcases hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        have hb := hboth (mX - 1 - (u' + s)) (by omega) hw0
        omega
      let uR : Nat := mX - 1 - (u + s)
      have huR : uR + s < mX := by dsimp [uR]; omega
      have huwR : X.reverse ⟨uR, by omega⟩ = .star ∧ X.reverse ⟨uR + s, huR⟩ = .col c := by
        dsimp [PWord.reverse, uR]
        have hidx1 : (⟨mX - 1 - (mX - 1 - (u + s)), by omega⟩ : Fin mX) = ⟨u + s, hu⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨mX - 1 - (mX - 1 - (u + s) + s), by omega⟩ : Fin mX) = ⟨u, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
        exact ⟨hcs.2, hcs.1⟩
      have hnbR : ¬ Blocks2 (r1X' pX X.reverse) Y.reverse c := fun hb2R =>
        hnb (r1_blocks2_reverse hpX_le hpX_fm hb2R)
      exact r1_blocks1_X_both_gap_star_contract hinvR hmy hpX_le hpX_fmR hpX_minR hXXR hmX' hgap_uniqR
        hc hbxR hbothR huR (by dsimp [uR]; omega) (by dsimp [uR]; omega) huwR hnbR

private theorem r1_blocks2_reduce_or_contract {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks2 X Y c) :
    Blocks2 (r1X' pX X) Y c ∨
      (False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
        mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃) := by
  by_cases hb_new : Blocks2 (r1X' pX X) Y c
  · exact Or.inl hb_new
  · right
    rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
    · exact r1_blocks1_X_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hc hbx hb_new
    · exact False.elim (hb_new (Or.inr (Or.inl ⟨s, hby⟩)))
    · exact r1_blocksCross_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hc hbc hb_new

/-- **`R1_CX`**: prefix truncation of `X` (`r1X' pX X`) or simultaneous splice / `c3` collapse. -/
theorem rect_r1_cx_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (htrig : TriggerR1_CX X Y dstar) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨pX, hXX, hpX_min, hgap_uniq⟩
  have hd1 := hinv.hd1
  have hXX_copy := hXX
  rcases hXX_copy with ⟨hpX_ge, hpX_bnd, hpX_fm, i_st, hi_st, hXi_st⟩
  have hpX_pos : 0 < pX := by omega
  have hpX_le : pX ≤ mX := by omega
  have hmX' : 2 * dstar + 1 ≤ mX - pX := by
    have := hinv.hmX
    omega
  rcases r1_blocks2_reduce_or_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
      (Or.inl rfl) hinv.hb0 with hb0' | hc0
  · rcases r1_blocks2_reduce_or_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
        (Or.inr (Or.inl rfl)) hinv.hb1 with hb1' | hc1
    · rcases r1_blocks2_reduce_or_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
          (Or.inr (Or.inr (Or.inl rfl))) hinv.hb2 with hb2' | hc2
      · rcases r1_blocks2_reduce_or_contract hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq
            (Or.inr (Or.inr (Or.inr rfl))) hinv.hb3 with hb3' | hc3
        · have hnq_new := r1_hnq_new hinv hpX_le
          have hsoft : SoftRectInv (r1X' pX X) Y dstar c₀ c₁ c₂ c₃ :=
            { hd1 := hinv.hd1
              hmX := hmX'
              hmY := hinv.hmY
              hmin := r1_min_new hinv hpX_fm hmX'
              hnq := hnq_new
              hstarX := ⟨⟨i_st, by omega⟩, hXi_st⟩
              hstarY := hinv.hstarY
              hsconn := r1_starConn_transfer hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX'
              h01 := hinv.h01
              h02 := hinv.h02
              h03 := hinv.h03
              h12 := hinv.h12
              h13 := hinv.h13
              h23 := hinv.h23
              hreach := r1_reach2_transfer hinv hmy hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new
              hb0 := hb0'
              hb1 := hb1'
              hb2 := hb2'
              hb3 := hb3' }
          rcases softRectInv_to_inv_or_false hsoft with hfalse | hinv'
          · exact Or.inl hfalse
          · exact Or.inr ⟨mX - pX, mY, r1X' pX X, Y, by omega, hinv'⟩
        · exact hc3
      · exact hc2
    · exact hc1
  · exact hc0

end WordOverlapProofs.Pair
