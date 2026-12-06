/-
  Two-sided rectangular multi-star contraction `R1_CX`:
    `X' = r1X' pX X = fun i => X ⟨i.val, _⟩` (prefix of length `mX - pX`), `Y' = Y`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.TwoSidedMulti

namespace WordOverlapProofs.Pair

/-! ### Contraction `R1_CX`: Prefix Reduction, `Reach2`, and `StarConn` Transfer -/

abbrev r1X' {mX q : Nat} (pX : Nat) (X : PWord mX q) : PWord (mX - pX) q :=
  r4Y' pX X

theorem r1X'_reverse {mX pX q : Nat} {X : PWord mX q}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX) :
    (r1X' pX X).reverse = r1X' pX X.reverse :=
  r4Y'_reverse hpX_le hpX_fm

theorem triggerR1_cx_reverse {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (h : TriggerR1_CX X Y dstar) :
    TriggerR1_CX X.reverse Y.reverse dstar := by
  rcases h with ⟨pX, hXX, hpX_min, hgap_uniq⟩
  refine ⟨pX, starXXShift_reverse hXX, ?_, ?_⟩
  · intro p hp0 hplt hfm
    exact hpX_min p hp0 hplt (PWord.reverse_reverse X ▸ fullMatch1_reverse_tm hfm)
  · intro d₁ d₂ hd12 hsc1 hsc2 hg1 hg2 hsame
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

private theorem r1_blocksCross_diff_sign_Y {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta d : Int}
    (hbc : BlocksCross X Y c delta) (hfc : FullMatchCross X Y d)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hx_st : X ⟨x, hx⟩ = .star) (hy_col : Y ⟨y, hy⟩ = .col c)
    (hx_d_0 : 0 ≤ (x : Int) - d) (hx_d_mY : (x : Int) - d < mY)
    (hcase : (0 ≤ d ∧ delta ≤ (mX : Int) - mY ∧ delta < d) ∨
             (0 ≤ delta ∧ delta ≤ (mX : Int) - mY ∧ d < delta)) :
    Blocks2 (r1X' pX X) Y c := by
  rcases hcase with ⟨hd0, hdelM, hlt⟩ | ⟨hdel0, hdelM, hlt⟩
  · let s : Nat := (d - delta).toNat
    have hs0 : 0 < s := by dsimp [s]; omega
    have hsmY : s < mY := by dsimp [s]; omega
    refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
    · let i : Nat := (j : Int).toNat + d.toNat
      have hi_lt : i < mX := by dsimp [i, s] at hj ⊢; omega
      have h1 := hfc.2 i hi_lt j (by omega) (by dsimp [i]; omega)
      have h2 := hbc.1 i hi_lt (j + s) hj (by dsimp [i, s]; omega)
      exact r4y_blockPair_eqL h1.symm h2
    · refine ⟨((x : Int) - d).toNat, by dsimp [s]; omega, Or.inl ⟨?_, ?_⟩⟩
      · have h1 := hfc.2 x hx ((x : Int) - d).toNat (by omega) (by omega)
        exact h1.symm.trans hx_st
      · have hidx : (⟨((x : Int) - d).toNat + s, by dsimp [s]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [s]; omega)
        rw [hidx]; exact hy_col
  · let s : Nat := (delta - d).toNat
    have hs0 : 0 < s := by dsimp [s]; omega
    have hsmY : s < mY := by dsimp [s]; omega
    refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
    · let i : Nat := (j : Int).toNat + delta.toNat
      have hi_lt : i < mX := by dsimp [i, s] at hj ⊢; omega
      have h1 := hfc.2 i hi_lt (j + s) hj (by dsimp [i, s]; omega)
      have h2 := hbc.1 i hi_lt j (by omega) (by dsimp [i]; omega)
      exact r4y_blockPair_eqR h1.symm (r4y_blockPair h2)
    · refine ⟨y, by dsimp [s]; omega, Or.inr ⟨hy_col, ?_⟩⟩
      · have hidx : (⟨y + s, by dsimp [s]; omega⟩ : Fin mY) = ⟨((x : Int) - d).toNat, by omega⟩ :=
          Fin.ext (by dsimp [s]; omega)
        rw [hidx]
        have h1 := hfc.2 x hx ((x : Int) - d).toNat (by omega) (by omega)
        exact h1.symm.trans hx_st

private theorem r1_blocksCross_sub3_L {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dL : Int}
    (hpX_le : pX ≤ mX) (_hmy : mY ≤ mX)
    (hbc : BlocksCross X Y c delta)
    (hdL_lt : dL < 0) (hdl_lt_del : dL < delta) (hdel_lt : delta < 0)
    (hfc_dL : FullMatchCross X Y dL)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (_hx_dL_mY : (x : Int) - dL < mY)
    (hy_dL_0 : 0 ≤ (y : Int) + dL) (hy_dL_lt : (y : Int) + dL < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := (delta - dL).toNat
  have hs_pos : 0 < s := by dsimp [s]; omega
  let d2 : Int := 2 * dL - delta
  refine Or.inr (Or.inr ⟨d2, ?_, ((y : Int) + dL).toNat, by omega, ((x : Int) - dL).toNat, by omega,
    by dsimp [d2]; omega, ?_⟩)
  · intro i hi j hj hrel'
    have hjd_lt : i - dL < mY := by dsimp [d2] at hrel'; omega
    let ji : Nat := ((i : Int) - dL).toNat
    have hji_lt : ji < mY := by dsimp [ji]; omega
    have h1 := hfc_dL.2 i (by omega) ji hji_lt (by dsimp [ji]; omega)
    have his_lt : i + s < mX := by dsimp [s, d2] at hrel' ⊢; omega
    have h2 := hbc.1 (i + s) his_lt ji hji_lt (by dsimp [ji, s]; omega)
    have h3 := hfc_dL.2 (i + s) his_lt j hj (by dsimp [s, d2] at hrel' ⊢; omega)
    dsimp [r1X', r4Y']
    rw [h1]
    exact r4y_blockPair_eqR h3.symm (r4y_blockPair h2)
  · dsimp [r1X', r4Y']
    have h1 := hfc_dL.2 ((y : Int) + dL).toNat (by omega) y hy (by omega)
    have h2 := hfc_dL.2 x hx ((x : Int) - dL).toNat (by omega) (by omega)
    rw [h1, ← h2]
    rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

private theorem r1_blocksCross_sub2_L_chain {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dL : Int}
    (hpX_le : pX ≤ mX) (hmy : mY ≤ mX)
    (hbc : BlocksCross X Y c delta)
    (honly : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
      ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
       (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
      mX - pX ≤ x' ∧ x' < pX)
    (hdL_lt : dL < 0) (hdel_lt : delta < dL)
    (hfc_dL : FullMatchCross X Y dL)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (_hx_dL_mY : (x : Int) - dL < mY)
    (ha_0 : (dL - delta : Int) ≤ x) (ha_lt : (x : Int) - (dL - delta) < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  let a : Nat := (dL - delta).toNat
  have ha_pos : 0 < a := by dsimp [a]; omega
  let d2 : Int := 2 * delta - dL
  refine Or.inr (Or.inr ⟨d2, ?_, x - a, by dsimp [a]; omega, y, hy,
    by dsimp [a, d2]; omega, ?_⟩)
  · intro i hi j hj hrel'
    have hjd_lt : (i : Int) - delta < mY := by dsimp [d2] at hrel'; omega
    let ji : Nat := ((i : Int) - delta).toNat
    have hji_lt : ji < mY := by dsimp [ji]; omega
    have h_eq1 : X ⟨i, by omega⟩ = Y ⟨ji, hji_lt⟩ := by
      have hbp := (hbc.1 i (by omega) ji hji_lt (by dsimp [ji]; omega)).2.2
      rcases hbp with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · exact heq
      · exfalso; have hbad := honly i (by omega) ji hji_lt (by dsimp [ji]; omega) (Or.inl ⟨hst, hcol⟩); omega
      · exfalso; have hbad := honly i (by omega) ji hji_lt (by dsimp [ji]; omega) (Or.inr ⟨hcol, hst⟩); omega
    have h2 := hfc_dL.2 (i + a) (by dsimp [a, d2] at hrel' ⊢; omega) ji hji_lt (by dsimp [ji, a]; omega)
    have h3 := hbc.1 (i + a) (by dsimp [a, d2] at hrel' ⊢; omega) j hj (by dsimp [a, d2] at hrel' ⊢; omega)
    dsimp [r1X', r4Y']
    rw [h_eq1, ← h2]
    exact h3
  · dsimp [r1X', r4Y']
    let jd : Nat := ((x : Int) - dL).toNat
    have hjd_lt : jd < mY := by dsimp [jd]; omega
    have h_eq1 : X ⟨x - a, by dsimp [a]; omega⟩ = Y ⟨jd, hjd_lt⟩ := by
      have hbp := (hbc.1 (x - a) (by dsimp [a]; omega) jd hjd_lt (by dsimp [jd, a]; omega)).2.2
      rcases hbp with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · exact heq
      · exfalso; have hbad := honly (x - a) (by dsimp [a]; omega) jd hjd_lt (by dsimp [jd, a]; omega) (Or.inl ⟨hst, hcol⟩); omega
      · exfalso; have hbad := honly (x - a) (by dsimp [a]; omega) jd hjd_lt (by dsimp [jd, a]; omega) (Or.inr ⟨hcol, hst⟩); omega
    have h2 := hfc_dL.2 x hx jd hjd_lt (by dsimp [jd]; omega)
    rw [h_eq1, ← h2]
    exact hw

theorem r1_blockPair_trans {q : Nat} {c : Fin q} {a b d : Sym q}
    (h1 : a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)))
    (h2 : b ≠ .qmark ∧ d ≠ .qmark ∧ (b = d ∨ (b = .star ∧ d = .col c) ∨ (b = .col c ∧ d = .star))) :
    a ≠ .qmark ∧ d ≠ .qmark ∧ (a = d ∨ (a = .star ∧ d = .col c) ∨ (a = .col c ∧ d = .star)) := by
  rcases h1 with ⟨ha, _, hab⟩
  rcases h2 with ⟨_, hd, hbd⟩
  refine ⟨ha, hd, ?_⟩
  rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbd
  · rcases hbd with rfl | ⟨hcon, _⟩ | ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases hcon
    · exact Or.inl rfl
  · rcases hbd with rfl | ⟨_, rfl⟩ | ⟨hcon, _⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · cases hcon

theorem r1_blocksCross_sub3_L_pair_chain {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dL : Int}
    (hmy : mY ≤ mX)
    (hbc : BlocksCross X Y c delta)
    (hdL_lt : dL < 0) (hdl_lt_del : dL < delta)
    (hfc_dL : FullMatchCross X Y dL) :
    ∀ k : Nat, 1 ≤ k →
      ∀ (i : Nat) (hi : i < mX - pX) (j : Nat) (hj : j < mY),
        (i : Int) - (dL - ((k * (delta - dL).toNat : Nat) : Int)) = j →
        r1X' pX X ⟨i, hi⟩ ≠ .qmark ∧ Y ⟨j, hj⟩ ≠ .qmark ∧
          (r1X' pX X ⟨i, hi⟩ = Y ⟨j, hj⟩ ∨
            (r1X' pX X ⟨i, hi⟩ = .star ∧ Y ⟨j, hj⟩ = .col c) ∨
            (r1X' pX X ⟨i, hi⟩ = .col c ∧ Y ⟨j, hj⟩ = .star)) := by
  let s : Nat := (delta - dL).toNat
  have hs_pos : 0 < s := by dsimp [s]; omega
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro i hi j hj hrel
    cases k with
    | zero =>
      let ji : Nat := ((i : Int) - dL).toNat
      have hji_lt : ji < mY := by dsimp [ji, s] at hrel ⊢; omega
      have h1 := hfc_dL.2 i (by omega) ji hji_lt (by dsimp [ji]; omega)
      have his_lt : i + s < mX := by dsimp [s] at hrel ⊢; omega
      have h2 := hbc.1 (i + s) his_lt ji hji_lt (by dsimp [ji, s]; omega)
      have h3 := hfc_dL.2 (i + s) his_lt j hj (by dsimp [s] at hrel ⊢; omega)
      dsimp [r1X', r4Y']
      rw [h1]
      exact r4y_blockPair_eqR h3.symm (r4y_blockPair h2)
    | succ k' =>
      let M : Nat := (k' + 1) * s
      have hM : (k' + 1 + 1) * (delta - dL).toNat = M + s := Nat.succ_mul (k' + 1) s
      rw [hM, Int.natCast_add] at hrel
      let jk : Nat := j - s
      have hj_ge_s : s ≤ j := by dsimp [s] at hrel ⊢; omega
      have hjk_lt : jk < mY := by dsimp [jk]; omega
      have hrel_k : (i : Int) - (dL - (M : Int)) = jk := by
        dsimp [jk, s] at hrel ⊢; omega
      have h_ih := ih (by omega) i hi jk hjk_lt hrel_k
      let xmid : Nat := ((jk : Int) + delta).toNat
      have hxmid_lt : xmid < mX := by dsimp [xmid, jk, s] at hrel ⊢; omega
      have h2 := hbc.1 xmid hxmid_lt jk hjk_lt (by dsimp [xmid, jk, s] at hrel ⊢; omega)
      have h3 := hfc_dL.2 xmid hxmid_lt j hj (by dsimp [xmid, jk, s] at hrel ⊢; omega)
      have hY_step : Y ⟨jk, hjk_lt⟩ ≠ .qmark ∧ Y ⟨j, hj⟩ ≠ .qmark ∧
          (Y ⟨jk, hjk_lt⟩ = Y ⟨j, hj⟩ ∨
            (Y ⟨jk, hjk_lt⟩ = .star ∧ Y ⟨j, hj⟩ = .col c) ∨
            (Y ⟨jk, hjk_lt⟩ = .col c ∧ Y ⟨j, hj⟩ = .star)) :=
        r4y_blockPair_eqR h3.symm (r4y_blockPair h2)
      exact r1_blockPair_trans h_ih hY_step

theorem r1_blocksCross_sub2_L_pair_chain {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dL : Int}
    (hpX_le : pX ≤ mX) (hmy : mY ≤ mX)
    (hbc : BlocksCross X Y c delta)
    (honly : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
      ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
       (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
      mX - pX ≤ x' ∧ x' < pX)
    (hdL_lt : dL < 0) (hdel_lt : delta < dL)
    (hfc_dL : FullMatchCross X Y dL) :
    ∀ k : Nat, 1 ≤ k →
      ∀ (i : Nat) (hi : i < mX - pX) (j : Nat) (hj : j < mY),
        (i : Int) - (delta - ((k * (dL - delta).toNat : Nat) : Int)) = j →
        r1X' pX X ⟨i, hi⟩ ≠ .qmark ∧ Y ⟨j, hj⟩ ≠ .qmark ∧
          (r1X' pX X ⟨i, hi⟩ = Y ⟨j, hj⟩ ∨
            (r1X' pX X ⟨i, hi⟩ = .star ∧ Y ⟨j, hj⟩ = .col c) ∨
            (r1X' pX X ⟨i, hi⟩ = .col c ∧ Y ⟨j, hj⟩ = .star)) := by
  let a : Nat := (dL - delta).toNat
  have ha_pos : 0 < a := by dsimp [a]; omega
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro i hi j hj hrel
    cases k with
    | zero =>
      let ji : Nat := ((i : Int) - delta).toNat
      have hji_lt : ji < mY := by dsimp [ji, a] at hrel ⊢; omega
      have h_eq1 : X ⟨i, by omega⟩ = Y ⟨ji, hji_lt⟩ := by
        have hbp := (hbc.1 i (by omega) ji hji_lt (by dsimp [ji]; omega)).2.2
        rcases hbp with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact heq
        · exfalso; have hbad := honly i (by omega) ji hji_lt (by dsimp [ji]; omega) (Or.inl ⟨hst, hcol⟩); omega
        · exfalso; have hbad := honly i (by omega) ji hji_lt (by dsimp [ji]; omega) (Or.inr ⟨hcol, hst⟩); omega
      have h2 := hfc_dL.2 (i + a) (by dsimp [a] at hrel ⊢; omega) ji hji_lt (by dsimp [ji, a]; omega)
      have h3 := hbc.1 (i + a) (by dsimp [a] at hrel ⊢; omega) j hj (by dsimp [a] at hrel ⊢; omega)
      dsimp [r1X', r4Y']
      rw [h_eq1, ← h2]
      exact h3
    | succ k' =>
      let M : Nat := (k' + 1) * a
      have hM : (k' + 1 + 1) * (dL - delta).toNat = M + a := Nat.succ_mul (k' + 1) a
      rw [hM, Int.natCast_add] at hrel
      let jk : Nat := j - a
      have hj_ge_a : a ≤ j := by dsimp [a] at hrel ⊢; omega
      have hjk_lt : jk < mY := by dsimp [jk]; omega
      have hrel_k : (i : Int) - (delta - (M : Int)) = jk := by
        dsimp [jk, a] at hrel ⊢; omega
      have h_ih := ih (by omega) i hi jk hjk_lt hrel_k
      let xmid : Nat := ((jk : Int) + dL).toNat
      have hxmid_lt : xmid < mX := by dsimp [xmid, jk, a] at hrel ⊢; omega
      have h1 := hfc_dL.2 xmid hxmid_lt jk hjk_lt (by dsimp [xmid, jk, a] at hrel ⊢; omega)
      have h2 := hbc.1 xmid hxmid_lt j hj (by dsimp [xmid, jk, a] at hrel ⊢; omega)
      have hY_step : Y ⟨jk, hjk_lt⟩ ≠ .qmark ∧ Y ⟨j, hj⟩ ≠ .qmark ∧
          (Y ⟨jk, hjk_lt⟩ = Y ⟨j, hj⟩ ∨
            (Y ⟨jk, hjk_lt⟩ = .star ∧ Y ⟨j, hj⟩ = .col c) ∨
            (Y ⟨jk, hjk_lt⟩ = .col c ∧ Y ⟨j, hj⟩ = .star)) :=
        r4y_blockPair_eqL h1.symm h2
      exact r1_blockPair_trans h_ih hY_step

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

theorem r1_blocksCross_sub2_L_of_min {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dL : Int}
    (hpX_le : pX ≤ mX) (hmy : mY ≤ mX)
    (hbc : BlocksCross X Y c delta)
    (honly : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
      ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
       (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
      mX - pX ≤ x' ∧ x' < pX)
    (hdL_lt : dL < 0) (hdel_lt : delta < dL)
    (hfc_dL : FullMatchCross X Y dL)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (_hx_dL_mY : (x : Int) - dL < mY)
    (hmin_x : ∀ (x' : Nat) (_ : x' < x) (y' : Nat) (hy' : y' < mY), (x' : Int) - delta = y' →
      ¬ ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', hy'⟩ = .col c) ∨
         (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', hy'⟩ = .star)))
    {k : Nat} (hk1 : 1 ≤ k) (hka_le : k * (dL - delta).toNat ≤ x)
    (hka_lt : x - k * (dL - delta).toNat < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  let a : Nat := (dL - delta).toNat
  have ha_pos : 0 < a := by dsimp [a]; omega
  have hwalk_eq : ∀ m : Nat, m * a ≤ x → X ⟨x - m * a, by omega⟩ = X ⟨x, hx⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      have hidx : (⟨x - 0 * a, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
    | succ m ih =>
      intro hm_le
      have hmul : (m + 1) * a = m * a + a := Nat.succ_mul m a
      have hm_le' : m * a ≤ x := by rw [hmul] at hm_le; omega
      let xm : Nat := x - m * a
      let xm1 : Nat := x - (m + 1) * a
      have h_step : xm1 + a = xm := by dsimp [xm1, xm]; rw [hmul]; omega
      have hxm_lt : xm < mX := by dsimp [xm]; omega
      have hxm1_lt : xm1 < x := by dsimp [xm] at *; omega
      let jv : Nat := ((xm : Int) - dL).toNat
      have hjv_lt : jv < mY := by dsimp [jv, xm]; omega
      have h1 := hfc_dL.2 xm hxm_lt jv hjv_lt (by dsimp [jv]; omega)
      have hbp := (hbc.1 xm1 (by omega) jv hjv_lt (by dsimp [jv, a] at *; omega)).2.2
      have heq_bp : X ⟨xm1, by omega⟩ = Y ⟨jv, hjv_lt⟩ := by
        rcases hbp with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact heq
        · exfalso; exact hmin_x xm1 hxm1_lt jv hjv_lt
            (by dsimp [jv, a] at *; omega) (Or.inl ⟨hst, hcol⟩)
        · exfalso; exact hmin_x xm1 hxm1_lt jv hjv_lt
            (by dsimp [jv, a] at *; omega) (Or.inr ⟨hcol, hst⟩)
      exact heq_bp.trans (h1.symm.trans (ih hm_le'))
  have hchain := r1_blocksCross_sub2_L_pair_chain hpX_le hmy hbc honly hdL_lt hdel_lt hfc_dL k hk1
  refine Or.inr (Or.inr ⟨delta - ((k * a : Nat) : Int), hchain, x - k * a, hka_lt, y, hy,
    by dsimp [a]; omega, ?_⟩)
  dsimp [r1X', r4Y']
  rw [hwalk_eq k hka_le]
  exact hw

theorem r1_blocksCross_sub3_L_of_min {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta dL : Int}
    (_hpX_le : pX ≤ mX) (hmy : mY ≤ mX)
    (hbc : BlocksCross X Y c delta)
    (hdL_lt : dL < 0) (hdl_lt_del : dL < delta)
    (hfc_dL : FullMatchCross X Y dL)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (_hx_dL_mY : (x : Int) - dL < mY)
    (hmin_x : ∀ (x' : Nat) (_ : x' < x) (y' : Nat) (hy' : y' < mY), (x' : Int) - delta = y' →
      ¬ ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', hy'⟩ = .col c) ∨
         (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', hy'⟩ = .star)))
    {k : Nat} (hk1 : 1 ≤ k) (hks_le : k * (delta - dL).toNat ≤ x)
    (hks_lt : x - k * (delta - dL).toNat < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := (delta - dL).toNat
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hwalk_eq : ∀ m : Nat, 1 ≤ m → m * s ≤ x → X ⟨x - m * s, by omega⟩ = Y ⟨y, hy⟩ := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hm_le
      cases m with
      | zero =>
        have hidx : (⟨x - (0 + 1) * s, by omega⟩ : Fin mX) = ⟨x - s, by omega⟩ :=
          Fin.ext (by dsimp; rw [Nat.one_mul])
        rw [hidx]
        exact hfc_dL.2 (x - s) (by omega) y hy (by dsimp [s]; omega)
      | succ m' =>
        let k0 : Nat := m' + 1
        have hmul : (m' + 1 + 1) * s = k0 * s + s := Nat.succ_mul (m' + 1) s
        have hm'_le : k0 * s ≤ x := by rw [hmul] at hm_le; omega
        let xm : Nat := x - k0 * s
        let xm1 : Nat := x - (m' + 1 + 1) * s
        have h_step : xm1 + s = xm := by dsimp [xm1, xm]; rw [hmul]; omega
        have hxm_lt_x : xm < x := by
          have h1s : 1 * s ≤ k0 * s := Nat.mul_le_mul_right s (by dsimp [k0]; omega)
          rw [Nat.one_mul] at h1s
          dsimp [xm]; omega
        have hxm_ge_s : s ≤ xm := by dsimp [xm]; rw [hmul] at hm_le; omega
        let jy : Nat := ((xm : Int) - delta).toNat
        have hjy_lt : jy < mY := by dsimp [jy, xm]; omega
        have hbp := (hbc.1 xm (by dsimp [xm]; omega) jy hjy_lt (by
          dsimp [jy, s] at hxm_ge_s ⊢; omega)).2.2
        have heq_bp : X ⟨xm, by dsimp [xm]; omega⟩ = Y ⟨jy, hjy_lt⟩ := by
          rcases hbp with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · exact heq
          · exfalso; exact hmin_x xm hxm_lt_x jy hjy_lt
              (by dsimp [jy, s] at hxm_ge_s ⊢; omega) (Or.inl ⟨hst, hcol⟩)
          · exfalso; exact hmin_x xm hxm_lt_x jy hjy_lt
              (by dsimp [jy, s] at hxm_ge_s ⊢; omega) (Or.inr ⟨hcol, hst⟩)
        have h1 := hfc_dL.2 xm1 (by omega) jy hjy_lt (by
          dsimp [jy, s] at hxm_ge_s ⊢; omega)
        have hih := ih (by omega) hm'_le
        exact h1.trans (heq_bp.symm.trans hih)
  have hchain := r1_blocksCross_sub3_L_pair_chain (pX := pX) hmy hbc hdL_lt hdl_lt_del hfc_dL k hk1
  let y_new : Nat := ((x : Int) - dL).toNat
  have hy_new_lt : y_new < mY := by dsimp [y_new]; omega
  refine Or.inr (Or.inr ⟨dL - ((k * s : Nat) : Int), hchain, x - k * s, hks_lt, y_new, hy_new_lt,
    by dsimp [y_new, s]; omega, ?_⟩)
  dsimp [r1X', r4Y']
  have hX_new := hwalk_eq k hk1 hks_le
  have hY_new := hfc_dL.2 x hx y_new hy_new_lt (by dsimp [y_new]; omega)
  rw [hX_new, ← hY_new]
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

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

private theorem r1_exists_max_nat_le (P : Nat → Prop) (bound : Nat) :
    ∀ d : Nat, d ≤ bound → P (bound - d) →
      ∃ m : Nat, m ≤ bound ∧ P m ∧ ∀ k : Nat, m < k → k ≤ bound → ¬ P k
  | 0, _, h0 => ⟨bound, Nat.le_refl bound, by simpa using h0, fun _ hk1 hk2 => by omega⟩
  | d + 1, hdb, hsub => by
    by_cases hprev : ∃ k : Nat, bound - d ≤ k ∧ k ≤ bound ∧ P k
    · rcases hprev with ⟨k, hk1, hk2, hkP⟩
      let d' : Nat := bound - k
      have hd' : d' ≤ d := by dsimp [d']; omega
      have hk_eq : k = bound - d' := by dsimp [d']; omega
      rw [hk_eq] at hkP
      rcases r1_exists_max_nat_le P bound d' (by omega) hkP with ⟨m, hm1, hm2, hm3⟩
      exact ⟨m, hm1, hm2, hm3⟩
    · refine ⟨bound - (d + 1), by omega, hsub, fun k hk1 hk2 => ?_⟩
      exact fun hkP => hprev ⟨k, by omega, hk2, hkP⟩

private theorem r1_exists_max_nat_le_wit (P : Nat → Prop) (bound n0 : Nat)
    (hnb : n0 ≤ bound) (hn : P n0) :
    ∃ m : Nat, m ≤ bound ∧ P m ∧ ∀ k : Nat, m < k → k ≤ bound → ¬ P k := by
  have heq : n0 = bound - (bound - n0) := by omega
  rw [heq] at hn
  exact r1_exists_max_nat_le P bound (bound - n0) (by omega) hn

private theorem r1_hnq_new {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {dstar pX : Nat}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hpX_le : pX ≤ mX) :
    ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark := by
  intro u
  cases u with
  | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
  | inr j => exact hinv.hnq (.inr j)

private theorem find_adj_col_star_r1 {m q : Nat} {W : PWord m q} {c : Fin q}
    (hall : ∀ i : Fin m, W i = .star ∨ W i = .col c)
    (h0 : ∃ hm : 0 < m, W ⟨0, hm⟩ = .col c) :
    ∀ n : Nat, (hn : n < m) → W ⟨n, hn⟩ = .star →
      ∃ k : Nat, ∃ hk : k + 1 < m, W ⟨k, by omega⟩ = .col c ∧ W ⟨k + 1, hk⟩ = .star
  | 0, hn, hst => by
    rcases h0 with ⟨_, hcol⟩
    rw [hcol] at hst; cases hst
  | n + 1, hn, hst => by
    rcases hall ⟨n, by omega⟩ with hst' | hcol
    · exact find_adj_col_star_r1 hall h0 n (by omega) hst'
    · exact ⟨n, hn, hcol, hst⟩

theorem r1_blocks1_X_only_star_col {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hpX_fm : FullMatch1 X pX) (hXX : StarXXShift X dstar pX)
    (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hall : ∀ i : Fin (mX - pX), r1X' pX X i = .star ∨ r1X' pX X i = .col c) :
    Blocks1 (r1X' pX X) c 1 := by
  have hd1 := hinv.hd1
  have hpX_le : pX ≤ mX := by rcases hXX with ⟨_, _, _, _⟩; omega
  have hmX'_pos : 0 < mX - pX := by omega
  have hmin_new := r1_min_new hinv hpX_fm hmX'
  have hx0_ne : r1X' pX X ⟨0, hmX'_pos⟩ ≠ .star := by
    intro hst
    have h := hmin_new.2 (.inl ⟨0, hmX'_pos⟩) hst
    dsimp [vslotDist2, slotDist] at h
    omega
  have hx0 : r1X' pX X ⟨0, hmX'_pos⟩ = .col c := by
    rcases hall ⟨0, hmX'_pos⟩ with hst | hcol
    · exact absurd hst hx0_ne
    · exact hcol
  have hnq := r1_hnq_new hinv hpX_le
  refine ⟨by omega, by omega, fun j hj => ?_, ?_⟩
  · have hnq1 : r1X' pX X ⟨j, by omega⟩ ≠ .qmark := hnq (.inl ⟨j, by omega⟩)
    have hnq2 : r1X' pX X ⟨j + 1, hj⟩ ≠ .qmark := hnq (.inl ⟨j + 1, hj⟩)
    rcases hall ⟨j, by omega⟩ with h1 | h1 <;> rcases hall ⟨j + 1, hj⟩ with h2 | h2
    · exact ⟨hnq1, hnq2, Or.inl (h1.trans h2.symm)⟩
    · exact ⟨hnq1, hnq2, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨hnq1, hnq2, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨hnq1, hnq2, Or.inl (h1.trans h2.symm)⟩
  · rcases hXX with ⟨_, _, _, i_st, hi_st, hst⟩
    have hi_lt : i_st < mX - pX := by omega
    have hst' : r1X' pX X ⟨i_st, hi_lt⟩ = .star := hst
    rcases find_adj_col_star_r1 hall ⟨hmX'_pos, hx0⟩ i_st hi_lt hst' with ⟨k, hk, hcol, hst''⟩
    exact ⟨k, hk, Or.inr ⟨hcol, hst''⟩⟩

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

private theorem r1_fmY_of_pos_cross {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {dL d₂ : Int} (hmy : mY ≤ mX) (hdL_neg : dL < 0) (hfcL : FullMatchCross X Y dL)
    (hd2_pos : 0 < d₂) (hfc2 : FullMatchCross X Y d₂) :
    FullMatch1 Y (d₂ - dL).toNat := by
  intro j hj
  have h1 := hfc2.2 (j + d₂.toNat) (by omega) j (by omega) (by omega)
  have h2 := hfcL.2 (j + d₂.toNat) (by omega) (j + (d₂ - dL).toNat) hj (by omega)
  exact h1.symm.trans h2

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

private theorem r1_blocksCross_of_fmY_r_walk_case3 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hs_pos : 0 < step)
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjl_p : j_lo + p < mY)
    (hm_ex : ∃ m : Nat, 1 ≤ m ∧ m * (p - step) ≤ x ∧ x - m * (p - step) < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  have hr_pos : 0 < p - step := by omega
  obtain ⟨m, hm1, hmr_le, hmr_lt, hprev_ge, hmr_split⟩ := r1_min_step_back hr_pos hx_bnd hm_ex
  have hX_per : ∀ (i' : Nat) (_ : i' + (p - step) < x), X ⟨i', by omega⟩ = X ⟨i' + (p - step), by omega⟩ := by
    intro i' hir
    have h1 := hmin_pref i' (by omega)
    have h2 := hfcL.2 (i' + (p - step)) (by omega) (i' + bound + p) (by omega)
      (by rw [hbnd_dL]; omega)
    have h3 := hfmY (i' + bound) (by omega)
    exact h1.trans (h3.trans h2.symm)
  have hX_mul := r1_period_of_prefix (by omega) hX_per
  let i₀ : Nat := x - m * (p - step)
  let d' : Int := (i₀ : Int) - ((j_lo + p : Nat) : Int)
  have hmr_1 : i₀ + (m - 1) * (p - step) = x - (p - step) := by dsimp [i₀]; omega
  have hi0_eq : X ⟨i₀, by omega⟩ = Y ⟨j_hi, hj_hi⟩ := by
    have hper := hX_mul (m - 1) i₀ (by rw [hmr_1]; omega)
    have hidx2 : (⟨i₀ + (m - 1) * (p - step), by omega⟩ : Fin mX) = ⟨x - (p - step), by omega⟩ :=
      Fin.ext hmr_1
    rw [hidx2] at hper
    have h1 := hmin_pref (x - (p - step)) (by omega)
    have hidx1 : (⟨x - (p - step) + bound, by omega⟩ : Fin mY) = ⟨j_hi - p, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have hp := hfmY (j_hi - p) (by omega)
    have hidxp : (⟨j_hi - p + p, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxp] at hp
    exact hper.trans (h1.trans hp)
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hmr_lt, j_lo + p, hjl_p, ?_, ?_⟩)
  · have hj_eq : j = i + m * (p - step) + bound + p := by dsimp [d', i₀] at hrel; omega
    by_cases hlt : i < i₀
    · have himr : i + m * (p - step) < x := by dsimp [i₀] at hlt; omega
      have hper := hX_mul m i himr
      have h1 := hmin_pref (i + m * (p - step)) himr
      have hp := hfmY (i + m * (p - step) + bound) (by omega)
      have hidxp : (⟨i + m * (p - step) + bound + p, by omega⟩ : Fin mY) = ⟨j, hj⟩ :=
        Fin.ext hj_eq.symm
      rw [hidxp] at hp
      have hnq := hnqY ⟨j, hj⟩
      change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
      rw [hper, h1, hp]
      exact ⟨hnq, hnq, Or.inl rfl⟩
    · have hieq_or : i = i₀ ∨ i₀ < i := by omega
      rcases hieq_or with rfl | hgt
      · have hj_eq' : j = j_lo + p := by dsimp [i₀] at hj_eq; omega
        have hp := hfmY j_lo hjl_p
        have hidxj : (⟨j, hj⟩ : Fin mY) = ⟨j_lo + p, hjl_p⟩ := Fin.ext hj_eq'
        change R1BlockPair (X ⟨i₀, by omega⟩) (Y ⟨j, hj⟩) c
        rw [hi0_eq, hidxj, ← hp]
        refine ⟨hnqY ⟨j_hi, hj_hi⟩, hnqY ⟨j_lo, by omega⟩, ?_⟩
        rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · exact Or.inr (Or.inr ⟨hhi, hlo⟩)
        · exact Or.inr (Or.inl ⟨hhi, hlo⟩)
      · have himr1 : i + (m - 1) * (p - step) < x := by dsimp [i₀] at hgt; omega
        have hjp : j - p + step < mY := by omega
        have hpair := hall (j - p) (by omega) hjp
        have hp1 := hfmY (j - p) (by omega)
        have hidx1 : (⟨j - p + p, by omega⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hp1
        have hp2 := hfmY (i + (m - 1) * (p - step) + bound) (by omega)
        have hidx2 : (⟨i + (m - 1) * (p - step) + bound + p, by omega⟩ : Fin mY) =
            ⟨j - p + step, hjp⟩ := Fin.ext (by dsimp; omega)
        rw [hidx2] at hp2
        have h1 := hmin_pref (i + (m - 1) * (p - step)) himr1
        have hper := hX_mul (m - 1) i himr1
        change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
        rw [hper, h1, hp2, ← hp1]
        exact ⟨hpair.2.1, hpair.1, by
          rcases hpair.2.2 with heq | hsc | hcs
          · exact Or.inl heq.symm
          · exact Or.inr (Or.inr ⟨hsc.2, hsc.1⟩)
          · exact Or.inr (Or.inl ⟨hcs.2, hcs.1⟩)⟩
  · dsimp [d']; omega
  · have hp := hfmY j_lo hjl_p
    change (X ⟨i₀, by omega⟩ = .star ∧ Y ⟨j_lo + p, hjl_p⟩ = .col c) ∨
           (X ⟨i₀, by omega⟩ = .col c ∧ Y ⟨j_lo + p, hjl_p⟩ = .star)
    rw [hi0_eq, ← hp]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

private theorem r1_blocksCross_of_fmY_r2_walk_case3 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hs_pos : 0 < step)
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_lt : p < step) (hfmY : FullMatch1 Y p)
    (hm_ex : ∃ m : Nat, 1 ≤ m ∧ m * (step - p) ≤ x ∧ x - m * (step - p) < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  have hr_pos : 0 < step - p := by omega
  obtain ⟨m, hm1, hmr_le, hmr_lt, hprev_ge, hmr_split⟩ := r1_min_step_back hr_pos hx_bnd hm_ex
  have hX_per : ∀ (i' : Nat) (_ : i' + (step - p) < x), X ⟨i', by omega⟩ = X ⟨i' + (step - p), by omega⟩ := by
    intro i' hir
    have h1 := hfcL.2 i' (by omega) (i' + bound + step) (by omega) (by rw [hbnd_dL]; omega)
    have h2 := hmin_pref (i' + (step - p)) hir
    have h3 := hfmY (i' + (step - p) + bound) (by omega)
    have hidx : (⟨i' + (step - p) + bound + p, by omega⟩ : Fin mY) =
        ⟨i' + bound + step, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h3
    exact h1.trans (h3.symm.trans h2.symm)
  have hX_mul := r1_period_of_prefix (by omega) hX_per
  let i₀ : Nat := x - m * (step - p)
  let d' : Int := dL - ((m * (step - p) : Nat) : Int)
  have hmr_1 : i₀ + (m - 1) * (step - p) = x - (step - p) := by dsimp [i₀]; omega
  have hi0_eq : X ⟨i₀, by omega⟩ = Y ⟨j_lo, by omega⟩ := by
    have hper := hX_mul (m - 1) i₀ (by rw [hmr_1]; omega)
    have hidx2 : (⟨i₀ + (m - 1) * (step - p), by omega⟩ : Fin mX) = ⟨x - (step - p), by omega⟩ :=
      Fin.ext hmr_1
    rw [hidx2] at hper
    have hc := hfcL.2 (x - (step - p)) (by omega) (j_lo + p) (by omega)
      (by rw [hbnd_dL]; omega)
    have hp := hfmY j_lo (by omega)
    exact hper.trans (hc.trans hp.symm)
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hmr_lt, j_hi, hj_hi, ?_, ?_⟩)
  · have hj_eq : j = i + m * (step - p) + bound + step := by dsimp [d'] at hrel; omega
    by_cases hlt : i < i₀
    · have himr : i + m * (step - p) < x := by dsimp [i₀] at hlt; omega
      have hper := hX_mul m i himr
      have hc := hfcL.2 (i + m * (step - p)) (by omega) j hj (by rw [hbnd_dL]; omega)
      have hnq := hnqY ⟨j, hj⟩
      change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
      rw [hper, hc]
      exact ⟨hnq, hnq, Or.inl rfl⟩
    · have hieq_or : i = i₀ ∨ i₀ < i := by omega
      rcases hieq_or with rfl | hgt
      · have hj_hi' : j = j_hi := by dsimp [i₀] at hj_eq; omega
        have hidxj : (⟨j, hj⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext hj_hi'
        change R1BlockPair (X ⟨i₀, by omega⟩) (Y ⟨j, hj⟩) c
        rw [hi0_eq, hidxj]
        exact ⟨hnqY ⟨j_lo, by omega⟩, hnqY ⟨j_hi, hj_hi⟩, Or.inr hwY⟩
      · have himr1 : i + (m - 1) * (step - p) < x := by dsimp [i₀] at hgt; omega
        have hjs_b : bound ≤ j - step := by omega
        have hjs_add : (j - step) + step < mY := by omega
        have hpair := hall (j - step) hjs_b hjs_add
        have hidx1 : (⟨(j - step) + step, hjs_add⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hpair
        have hp := hfmY (j - step) (by omega)
        have hidxp : (⟨j - step + p, by omega⟩ : Fin mY) =
            ⟨i + (m - 1) * (step - p) + bound + step, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidxp] at hp
        have hc := hfcL.2 (i + (m - 1) * (step - p)) (by omega) (i + (m - 1) * (step - p) + bound + step)
          (by omega) (by rw [hbnd_dL]; omega)
        have hper := hX_mul (m - 1) i himr1
        change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
        rw [hper, hc, ← hp]
        exact hpair
  · dsimp [d', i₀]; omega
  · change (X ⟨i₀, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (X ⟨i₀, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    rw [hi0_eq]
    exact hwY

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

private theorem r1_blocksCross_of_d2p_lt_delta_case3 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {d₂ : Int}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hd2_0 : 0 < d₂) (hd2_le_pX : d₂ ≤ (pX : Int))
    (hfc2 : FullMatchCross X Y d₂)
    (h0_i0 : 0 ≤ (j_lo : Int) + (d₂ - (pX : Int)))
    (hi0_lt : (j_lo : Int) + (d₂ - (pX : Int)) < (mX - pX : Int)) :
    Blocks2 (r1X' pX X) Y c := by
  let i₀ : Nat := ((j_lo : Int) + (d₂ - (pX : Int))).toNat
  let d' : Int := d₂ - (pX : Int) - (step : Int)
  have hi0_fin : i₀ < mX - pX := by dsimp [i₀]; omega
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hi0_fin, j_hi, hj_hi, by dsimp [i₀, d']; omega, ?_⟩)
  · let j' : Nat := i + pX - d₂.toNat
    have hj'_lt : j' + step < mY := by dsimp [j', d'] at hrel ⊢; omega
    have hj'_b : bound ≤ j' := by dsimp [j'] at *; omega
    have hpair := hall j' hj'_b hj'_lt
    have hidx : (⟨j' + step, hj'_lt⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext (by dsimp [j', d'] at hrel ⊢; omega)
    rw [hidx] at hpair
    have hX : r1X' pX X ⟨i, hi⟩ = X ⟨i + pX, by omega⟩ := hpX_fm i (by omega)
    have hXY : X ⟨i + pX, by omega⟩ = Y ⟨j', by omega⟩ :=
      hfc2.2 (i + pX) (by omega) j' (by omega) (by dsimp [j']; omega)
    rw [hX, hXY]
    exact hpair
  · have hX : r1X' pX X ⟨i₀, hi0_fin⟩ = X ⟨i₀ + pX, by omega⟩ := hpX_fm i₀ (by omega)
    have hXY : X ⟨i₀ + pX, by omega⟩ = Y ⟨j_lo, by omega⟩ :=
      hfc2.2 (i₀ + pX) (by omega) j_lo (by omega) (by dsimp [i₀]; omega)
    rw [hX, hXY]
    exact hwY

private theorem r1_blocksCross_of_d2p_m1_case3 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL d₂ : Int}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hd2_0 : 0 < d₂) (_hd2_le_pX : d₂ ≤ (pX : Int)) (hmXd2 : mX - d₂.toNat ≤ mY)
    (hfc2 : FullMatchCross X Y d₂) (hd2p_lt : d₂ - (pX : Int) < dL)
    (ht_le : (dL - (d₂ - (pX : Int))).toNat ≤ x)
    (ht_lt : x - (dL - (d₂ - (pX : Int))).toNat < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  let t : Nat := (dL - (d₂ - (pX : Int))).toNat
  let i₀ : Nat := x - t
  let d' : Int := d₂ - (pX : Int) + (step : Int)
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, ht_lt, j_lo, by omega, by dsimp [i₀, d', t]; omega, ?_⟩)
  · have hj_add : j + step < mY := by dsimp [d'] at hrel; omega
    have hj_b : bound ≤ j := by dsimp [d', t] at *; omega
    have hpair := hall j hj_b hj_add
    have hX : r1X' pX X ⟨i, hi⟩ = X ⟨i + pX, by omega⟩ := hpX_fm i (by omega)
    have hXY : X ⟨i + pX, by omega⟩ = Y ⟨j + step, hj_add⟩ :=
      hfc2.2 (i + pX) (by omega) (j + step) hj_add (by dsimp [d'] at hrel; omega)
    rw [hX, hXY]
    exact ⟨hpair.2.1, hpair.1, by
      rcases hpair.2.2 with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr ⟨hsc.2, hsc.1⟩)
      · exact Or.inr (Or.inl ⟨hcs.2, hcs.1⟩)⟩
  · have hX : r1X' pX X ⟨i₀, ht_lt⟩ = X ⟨i₀ + pX, by omega⟩ := hpX_fm i₀ (by omega)
    have hXY : X ⟨i₀ + pX, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
      hfc2.2 (i₀ + pX) (by omega) j_hi hj_hi (by dsimp [i₀, t]; omega)
    rw [hX, hXY]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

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

private theorem r1_starConn_fst {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : StarConn X Y u v) : pairAt X Y u = .star := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

private theorem r1_starConn_snd {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : StarConn X Y u v) : pairAt X Y v = .star := by
  induction h with
  | refl hu => exact hu
  | step _ _ hw _ => exact hw

private theorem r1_starConn_trans {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v w : VSlot mX mY} (huv : StarConn X Y u v) (hvw : StarConn X Y v w) :
    StarConn X Y u w := by
  induction hvw with
  | refl => exact huv
  | step _ he hw ih => exact StarConn.step ih he hw

private theorem r1_starConn_symm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : StarConn X Y u v) : StarConn X Y v u := by
  induction h with
  | refl hu => exact StarConn.refl _ hu
  | step h1 he hw ih =>
    have hv : pairAt X Y _ = .star := r1_starConn_snd h1
    exact r1_starConn_trans (StarConn.step (StarConn.refl _ hw) (r1_fullMatchEdge_symm he) hv) ih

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

private theorem r1_gap_lo_lt_step_of_hno_k {gap_lo x step : Nat}
    (hx_ge : gap_lo ≤ x) (hs_pos : 0 < step)
    (hno_k : ∀ k : Nat, 1 ≤ k → k * step ≤ x → gap_lo ≤ x - k * step) :
    gap_lo < step := by
  by_cases hxs : x < step
  · omega
  · have hle : step ≤ x := by omega
    let k : Nat := x / step
    have hk1 : 1 ≤ k := Nat.div_pos hle hs_pos
    have hmul : k * step ≤ x := Nat.div_mul_le_self x step
    have hdiv := Nat.div_add_mod x step
    have hcomm : (x / step) * step = step * (x / step) := Nat.mul_comm (x / step) step
    have hrem : x - k * step = x % step := by dsimp [k]; omega
    have hmod : x % step < step := Nat.mod_lt x hs_pos
    have hge := hno_k k hk1 hmul
    omega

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

private theorem r1_hno_k_fmY_safe_c3 {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hs_pos : 0 < step)
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hfmY : FullMatch1 Y p)
    (hclose : p ∣ step ∨
      (bound ≤ p ∧ (p ≤ j_lo ∨ j_hi + p < mY)) ∨
      (p + step + bound ≤ mY) ∨
      (p = 2 * step ∧ bound ≤ step ∧ p + bound ≤ mY) ∨
      (bound + step ≤ p ∧ p ≤ j_hi ∧ j_lo + p < mY) ∨
      (step < p ∧ j_lo + p < mY ∧ ∃ m : Nat, 1 ≤ m ∧ m * (p - step) ≤ x ∧ x - m * (p - step) < mX - pX) ∨
      (p < step ∧ ∃ m : Nat, 1 ≤ m ∧ m * (step - p) ≤ x ∧ x - m * (step - p) < mX - pX)) :
    Blocks2 (r1X' pX X) Y c := by
  rcases hclose with hdvd | ⟨hbp, hpw⟩ | hlen | ⟨h2s, hbs, hpb⟩ | ⟨hbs, hpj, hjlp⟩ | ⟨hsp, hjlp, hmex⟩ | ⟨hps, hmex⟩
  · have hstep := fullMatch1_of_dvd hfmY hdvd j_lo (by omega)
    have hidx : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at hstep <;> cases hstep
  · exact r1_blocksCross_of_fmY_step hs_pos hall hj_hi hj_rel hwY hbp hfmY hpw
  · exact r1_blocksCross_of_fmY_step_shift hs_pos hall hj_hi hj_rel hwY hp0 hfmY hlen
  · exact r1_blocks1_Y_two_step hs_pos hall hj_hi hj_rel hwY h2s hbs hpb hfmY
  · exact r1_blocksCross_of_fmY_two_p_sub_step hs_pos hall hj_hi hj_rel hwY hbs hfmY hpj hjlp
  · exact r1_blocksCross_of_fmY_r_walk_case3 hs_pos hnqY hall hj_hi hjlo_eq hj_rel hx_bnd hx_pX hpX_le
      hbnd_dL hfcL hmin_pref hwY hsp hfmY hjlp hmex
  · exact r1_blocksCross_of_fmY_r2_walk_case3 hs_pos hnqY hall hj_hi hjlo_eq hj_rel hx_bnd hx_pX hpX_le
      hbnd_dL hfcL hmin_pref hwY hps hfmY hmex

private theorem r1_hno_k_cross_safe_c2 {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL d₂ : Int}
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_def : (step : Int) = dL - delta)
    (hbnd_dL : dL = -(bound : Int))
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x)
    (hrel : (x : Int) - delta = j_hi)
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hfc2 : FullMatchCross X Y d₂)
    (hclose : (dL < d₂ ∧ d₂ < 0) ∨
      (0 ≤ d₂ ∧ d₂ ≤ (x : Int)) ∨
      (d₂ < dL ∧ 0 ≤ (j_lo : Int) + d₂ ∧ (j_lo : Int) + d₂ < (mX - pX : Int)) ∨
      (d₂ < dL ∧ 0 ≤ (j_hi : Int) + d₂ ∧ (j_hi : Int) + d₂ < (mX - pX : Int) ∧
        ∀ i : Nat, i < mX - pX → ∀ j : Nat, j < mY → (i : Int) - (d₂ + step) = j → (i : Int) - d₂ < mY) ∨
      (0 < d₂ ∧ d₂ ≤ (pX : Int) ∧ d₂ - (pX : Int) < dL ∧
        (dL - (d₂ - (pX : Int))).toNat ≤ x ∧
        x - (dL - (d₂ - (pX : Int))).toNat < mX - pX)) :
    Blocks2 (r1X' pX X) Y c := by
  rcases hclose with ⟨hdL_lt, hd2_neg⟩ | ⟨hd2_0, hd2_le⟩ | ⟨hd2_lt, h0, hlt⟩ | ⟨hd2_lt, h0, hlt, hsafe⟩ |
    ⟨hd2_0, hd2_pX, hd2p_lt, ht_le, ht_lt⟩
  · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hdL_lt hd2_neg hfc2)
  · exact r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd2_0 hfc2 (by omega) hj_hi hrel hw hd2_le
  · exact r1_blocksCross_of_lt_dL_lo hs_pos hall hj_hi hj_rel hwY (by rw [hbnd_dL]; omega) hd2_lt hfc2 h0 hlt
  · exact r1_blocksCross_of_lt_dL_hi_direct hs_pos hall hj_hi hjlo_eq hj_rel hx_ge hwY hd2_lt hfc2 h0 hlt hsafe
  · exact r1_blocksCross_of_d2p_m1_case2 hall hj_hi hjlo_eq hj_rel hstep_def hbnd_dL hpX_le hpX_fm hwY
      hd2_0 hd2_pX hfc2 hd2p_lt ht_le ht_lt

private theorem r1_hno_k_cross_safe_c3 {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {delta dL d₂ : Int}
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x)
    (hrel : (x : Int) - delta = j_lo)
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_lo, by omega⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star))
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hfc2 : FullMatchCross X Y d₂)
    (hclose : (dL < d₂ ∧ d₂ < 0) ∨
      (0 ≤ d₂ ∧ d₂ ≤ (x : Int)) ∨
      (d₂ < dL ∧ 0 ≤ (j_lo : Int) + d₂ ∧ (j_lo : Int) + d₂ < (mX - pX : Int)) ∨
      (d₂ < dL ∧ 0 ≤ (j_hi : Int) + d₂ ∧ (j_hi : Int) + d₂ < (mX - pX : Int) ∧
        ∀ i : Nat, i < mX - pX → ∀ j : Nat, j < mY → (i : Int) - (d₂ + step) = j → (i : Int) - d₂ < mY) ∨
      (0 < d₂ ∧ d₂ ≤ (pX : Int) ∧ 0 ≤ (j_lo : Int) + (d₂ - (pX : Int)) ∧
        (j_lo : Int) + (d₂ - (pX : Int)) < (mX - pX : Int)) ∨
      (0 < d₂ ∧ d₂ ≤ (pX : Int) ∧ mX - d₂.toNat ≤ mY ∧ d₂ - (pX : Int) < dL ∧
        (dL - (d₂ - (pX : Int))).toNat ≤ x ∧
        x - (dL - (d₂ - (pX : Int))).toNat < mX - pX)) :
    Blocks2 (r1X' pX X) Y c := by
  rcases hclose with ⟨hdL_lt, hd2_neg⟩ | ⟨hd2_0, hd2_le⟩ | ⟨hd2_lt, h0, hlt⟩ | ⟨hd2_lt, h0, hlt, hsafe⟩ |
    ⟨hd2_0, hd2_pX, h0_i0, hi0_lt⟩ | ⟨hd2_0, hd2_pX, hmXd2, hd2p_lt, ht_le, ht_lt⟩
  · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hdL_lt hd2_neg hfc2)
  · exact r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd2_0 hfc2 (by omega) (by omega) hrel hw hd2_le
  · exact r1_blocksCross_of_lt_dL_lo hs_pos hall hj_hi hj_rel hwY (by rw [hbnd_dL]; omega) hd2_lt hfc2 h0 hlt
  · exact r1_blocksCross_of_lt_dL_hi_direct hs_pos hall hj_hi hjlo_eq hj_rel hx_ge hwY hd2_lt hfc2 h0 hlt hsafe
  · exact r1_blocksCross_of_d2p_lt_delta_case3 hall hj_hi hjlo_eq hj_rel hx_ge hpX_le hpX_fm hwY
      hd2_0 hd2_pX hfc2 h0_i0 hi0_lt
  · exact r1_blocksCross_of_d2p_m1_case3 hall hj_hi hjlo_eq hj_rel hbnd_dL hpX_le hpX_fm hwY
      hd2_0 hd2_pX hmXd2 hfc2 hd2p_lt ht_le ht_lt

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

private theorem r1_hno_k_c3_dgt_ge_pX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {d₂ : Int}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_pos : 1 ≤ bound) (hx_ge : mX - pX ≤ x)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hd2_0 : 0 < d₂) (hfc2 : FullMatchCross X Y d₂)
    (hge_pX : (pX : Int) ≤ (j_lo : Int) + d₂) (hlt_mX : (j_lo : Int) + d₂ < (mX : Int)) :
    Blocks2 (r1X' pX X) Y c := by
  have hd2_le_pX : d₂ ≤ (pX : Int) := by omega
  exact r1_blocksCross_of_d2p_lt_delta_case3 hall hj_hi hjlo_eq hj_rel hx_ge hpX_le hpX_fm hwY
    hd2_0 hd2_le_pX hfc2 (by omega) (by omega)

private theorem r1_hno_k_fmY_jhi_add_absurd {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo j_hi p : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hbnd_le : bound ≤ j_lo)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hfmY : FullMatch1 Y p) (hjhp : j_hi + p < mY) :
    Blocks2 (r1X' pX X) Y c :=
  r1_blocksCross_of_fmY_step_shift hs_pos hall hj_hi hj_rel hwY hp0 hfmY (by omega)

private theorem r1_hno_k_fmY_jhi_sub_gap_no_jlo {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (_hp0 : 0 < p) (hfmY : FullMatch1 Y p)
    (hp_jhi : p ≤ j_hi) (hsub_gap : j_hi - p < mX - pX)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    j_lo < p ∧ mY ≤ j_lo + p := by
  have hbp : bound + step ≤ p := by omega
  have hjlo_lt : j_lo < p :=
    Classical.byContradiction fun hle =>
      hnb (r1_blocksCross_of_fmY_step hs_pos hall hj_hi hj_rel hwY (by omega) hfmY (Or.inl (by omega)))
  have hmY_le : mY ≤ j_lo + p :=
    Classical.byContradiction fun hlt =>
      hnb (r1_blocksCross_of_fmY_two_p_sub_step hs_pos hall hj_hi hj_rel hwY hbp hfmY hp_jhi (by omega))
  exact ⟨hjlo_lt, hmY_le⟩

private theorem r1_hno_k_fmY_back_no_shell {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p k : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : 2 * dstar + 1 ≤ mX - pX) (hx_bnd : mX - pX ≤ x)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hfmY : FullMatch1 Y p) (_hk1 : 1 ≤ k) (hkp_le : k * p ≤ j_lo) (hsh : j_lo - k * p ≤ dstar) :
    Blocks2 (r1X' pX X) Y c := by
  have hfm_kp : FullMatch1 Y (k * p) := fun j hj =>
    r1_period_of_prefix (Nat.le_refl mY) (fun i hi => hfmY i hi) k j hj
  have hbp : bound ≤ k * p := by omega
  exact r1_blocksCross_of_fmY_step hs_pos hall hj_hi hj_rel hwY hbp hfm_kp (Or.inl hkp_le)

private theorem r1_hno_k_c2_xp_step_no_shR {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hs_pos : 0 < step) (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX) (hmy : mY ≤ mX)
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hxspX : pX + dstar ≤ x + step)
    (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY) (hshR : mY - 1 - dstar ≤ j_lo + p)
    (hyst : j_hi ≤ mY - 1 - dstar) :
    Blocks2 (r1X' pX X) Y c := by
  have hp_ge_step : step ≤ p := by omega
  have hp_ne : p ≠ step := by
    intro heq
    subst heq
    have hEq := hfmY j_lo hjlp
    have hidx : (⟨j_lo + p, hjlp⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hEq
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at hEq <;> cases hEq
  have hp_gt : step < p := by omega
  have hr_lt : p - step < mX - pX := by omega
  have hr_pos : 0 < p - step := by omega
  let r : Nat := p - step
  let m : Nat := x / r
  have hm1 : 1 ≤ m := by
    have hrx : r ≤ x := by omega
    exact Nat.div_pos hrx hr_pos
  have hmr_le : m * r ≤ x := Nat.div_mul_le_self x r
  have hdiv := Nat.div_add_mod x r
  have hcomm : (x / r) * r = r * (x / r) := Nat.mul_comm (x / r) r
  have hrem : x - m * r = x % r := by dsimp [m]; omega
  have hmod : x % r < r := Nat.mod_lt x hr_pos
  have hmr_lt : x - m * (p - step) < mX - pX := by
    change x - m * r < mX - pX
    omega
  exact r1_blocksCross_of_fmY_r_walk_case2 hs_pos hnqY hall hj_hi hjlo_eq hj_rel hx_bnd hx_pX hpX_le
    hbnd_dL hfcL hmin_pref hwY hp_gt hfmY hjlp ⟨m, hm1, hmr_le, hmr_lt⟩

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

private theorem r1_hno_k_bc_of_branch1_bridge {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j i₀ : Nat} {d : Int}
    (hall : ∀ j' : Nat, bound ≤ j' → ∀ hj' : j' + step < mY, R1BlockPair (Y ⟨j', by omega⟩) (Y ⟨j' + step, hj'⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hi0_lt : i₀ < mX - pX) (hj_lt : j < mY)
    (hfc : FullMatchCross X Y d)
    (hper_Y : ∀ (a b : Nat) (ha : a < mY) (hb : b < mY), ((a : Int) - b) = ((j : Int) - j_lo) → Y ⟨a, ha⟩ = Y ⟨b, hb⟩)
    (hbridge : (d < 0 ∧ (j : Int) + d = i₀ ∧
        ∀ (i : Nat) (_hi : i < mX - pX) (jj : Nat) (_hjj : jj < mY),
          (i : Int) - ((i₀ : Int) - j_hi) = jj → (i : Int) - d < mY) ∨
      (0 < d ∧ (j : Int) + d = (i₀ : Int) + pX ∧
        ∀ (i : Nat) (_hi : i < mX - pX) (jj : Nat) (_hjj : jj < mY),
          (i : Int) - ((i₀ : Int) - j_hi) = jj → 0 ≤ (j : Int) + i - i₀ ∧ (j : Int) + i - i₀ < mY)) :
    Blocks2 (r1X' pX X) Y c := by
  let d' : Int := (i₀ : Int) - j_hi
  have hX_i0 : r1X' pX X ⟨i₀, hi0_lt⟩ = .star := by
    rcases hbridge with ⟨hd_neg, hjd, _⟩ | ⟨hd_pos, hjd, _⟩
    · have hXY := hfc.2 i₀ (by omega) j hj_lt (by omega)
      have hj_eq : Y ⟨j, hj_lt⟩ = Y ⟨j_lo, by omega⟩ := hper_Y j j_lo hj_lt (by omega) (by omega)
      change X ⟨i₀, by omega⟩ = .star
      rw [hXY, hj_eq, hwY.1]
    · have hXp := hpX_fm i₀ (by omega)
      have hXY := hfc.2 (i₀ + pX) (by omega) j hj_lt (by omega)
      have hj_eq : Y ⟨j, hj_lt⟩ = Y ⟨j_lo, by omega⟩ := hper_Y j j_lo hj_lt (by omega) (by omega)
      change X ⟨i₀, by omega⟩ = .star
      rw [hXp, hXY, hj_eq, hwY.1]
  refine Or.inr (Or.inr ⟨d', fun i hi jj hjj hrel => ?_, i₀, hi0_lt, j_hi, hj_hi, by dsimp [d']; omega, Or.inl ⟨hX_i0, hwY.2⟩⟩)
  have hi0_lt_x : i₀ < x := by omega
  have hj_sub_eq : ((j_lo + i - i₀ : Nat) : Int) = (j_lo : Int) + i - i₀ := by omega
  have hjb_ge : bound ≤ j_lo + i - i₀ := by dsimp [d'] at hrel; omega
  have hj_add : (j_lo + i - i₀) + step < mY := by dsimp [d'] at hrel; omega
  have hpair := hall (j_lo + i - i₀) hjb_ge hj_add
  have hidx_jj : (⟨(j_lo + i - i₀) + step, hj_add⟩ : Fin mY) = ⟨jj, hjj⟩ :=
    Fin.ext (by dsimp [d'] at hrel ⊢; omega)
  rw [hidx_jj] at hpair
  rcases hbridge with ⟨hd_neg, hjd, hsafe⟩ | ⟨hd_pos, hjd, hsafe⟩
  · have h_id_lt : (i : Int) - d < mY := hsafe i hi jj hjj hrel
    let j' : Nat := ((i : Int) - d).toNat
    have hj'_lt : j' < mY := by dsimp [j']; omega
    have hXY : r1X' pX X ⟨i, hi⟩ = Y ⟨j', hj'_lt⟩ := by
      change X ⟨i, by omega⟩ = Y ⟨j', hj'_lt⟩
      exact hfc.2 i (by omega) j' hj'_lt (by dsimp [j']; omega)
    have hY_eq : Y ⟨j', hj'_lt⟩ = Y ⟨j_lo + i - i₀, by omega⟩ :=
      hper_Y j' (j_lo + i - i₀) hj'_lt (by omega) (by dsimp [j', d'] at hrel ⊢; omega)
    rw [hXY, hY_eq]
    exact hpair
  · obtain ⟨h0_j, hlt_j⟩ := hsafe i hi jj hjj hrel
    let j' : Nat := ((j : Int) + i - i₀).toNat
    have hj'_lt : j' < mY := by dsimp [j']; omega
    have hXp : r1X' pX X ⟨i, hi⟩ = X ⟨i + pX, by omega⟩ := hpX_fm i (by omega)
    have hXY : X ⟨i + pX, by omega⟩ = Y ⟨j', hj'_lt⟩ :=
      hfc.2 (i + pX) (by omega) j' hj'_lt (by dsimp [j']; omega)
    have hY_eq : Y ⟨j', hj'_lt⟩ = Y ⟨j_lo + i - i₀, by omega⟩ :=
      hper_Y j' (j_lo + i - i₀) hj'_lt (by omega) (by dsimp [j', d'] at hrel ⊢; omega)
    rw [hXp, hXY, hY_eq]
    exact hpair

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

private theorem r1_edgePath_pairAt_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {P : VSlot mX mY → Prop} {u v : VSlot mX mY} (hp : R1EdgePath X Y P u v) :
    pairAt X Y u = pairAt X Y v := by
  induction hp with
  | refl => rfl
  | step _ he _ ih => exact ih.trans (r1_fullMatchEdge_pairAt_eq he)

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

private theorem r1_blocksCross_of_sc_window {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q}
    (hmX'_2 : 2 ≤ mX - pX) (hpX_le : pX ≤ mX)
    (hX_sc : ∀ (i : Nat), (hi : i < mX - pX) → X ⟨i, by omega⟩ = .star ∨ X ⟨i, by omega⟩ = .col c)
    {L R k₀ : Nat} (hLR : L ≤ R) (hRmY : R < mY)
    (hk0_ge : 1 ≤ k₀) (hk0_L : L ≤ k₀ - 1) (hk0_R : k₀ + 1 ≤ R)
    (hR_cov : k₀ + (mX - pX) - 1 ≤ R ∨ R = mY - 1)
    (hY_sc : ∀ (j : Nat), L ≤ j → (hjR : j ≤ R) → Y ⟨j, by omega⟩ = .star ∨ Y ⟨j, by omega⟩ = .col c)
    (hne : Y ⟨k₀, by omega⟩ ≠ Y ⟨k₀ + 1, by omega⟩) :
    Blocks2 (r1X' pX X) Y c := by
  have hsc_pair : ∀ (a b : Sym q), (a = .star ∨ a = .col c) → (b = .star ∨ b = .col c) →
      R1BlockPair a b c := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨by simp, by simp, Or.inl rfl⟩
    · exact ⟨by simp, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨by simp, by simp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨by simp, by simp, Or.inl rfl⟩
  let d₁ : Int := -(k₀ : Int)
  let d₂ : Int := -((k₀ - 1 : Nat) : Int)
  have hbc_or_fm : ∀ (d : Int), (∀ i : Nat, i < mX - pX → 0 ≤ (i : Int) - d → (i : Int) - d < mY →
        L ≤ ((i : Int) - d).toNat ∧ ((i : Int) - d).toNat ≤ R) →
      (∀ (i : Nat) (hi : i < mX - pX) (j : Nat) (hj : j < mY), (i : Int) - d = j →
        r1X' pX X ⟨i, hi⟩ = Y ⟨j, hj⟩) ∨
      Blocks2 (r1X' pX X) Y c := by
    intro d hwin
    by_cases hfm : ∀ (i : Nat) (hi : i < mX - pX) (j : Nat) (hj : j < mY), (i : Int) - d = j →
        r1X' pX X ⟨i, hi⟩ = Y ⟨j, hj⟩
    · exact Or.inl hfm
    · right
      have hex : ∃ (i : Nat) (hi : i < mX - pX) (j : Nat) (hj : j < mY),
          (i : Int) - d = j ∧ r1X' pX X ⟨i, hi⟩ ≠ Y ⟨j, hj⟩ := by
        exact Classical.byContradiction fun hne_ex =>
          hfm fun i hi j hj hrel => Classical.byContradiction fun hneq =>
            hne_ex ⟨i, hi, j, hj, hrel, hneq⟩
      obtain ⟨i_w, hi_w, j_w, hj_w, hrel_w, hne_w⟩ := hex
      have hsc_X : r1X' pX X ⟨i_w, hi_w⟩ = .star ∨ r1X' pX X ⟨i_w, hi_w⟩ = .col c :=
        hX_sc i_w hi_w
      have hwin_w := hwin i_w hi_w (by omega) (by omega)
      have hjw_eq : ((i_w : Int) - d).toNat = j_w := by omega
      have hsc_Y : Y ⟨j_w, hj_w⟩ = .star ∨ Y ⟨j_w, hj_w⟩ = .col c := by
        have h := hY_sc ((i_w : Int) - d).toNat hwin_w.1 hwin_w.2
        have hidx : (⟨((i_w : Int) - d).toNat, by omega⟩ : Fin mY) = ⟨j_w, hj_w⟩ := Fin.ext hjw_eq
        rwa [hidx] at h
      have hw_pair : (r1X' pX X ⟨i_w, hi_w⟩ = .star ∧ Y ⟨j_w, hj_w⟩ = .col c) ∨
          (r1X' pX X ⟨i_w, hi_w⟩ = .col c ∧ Y ⟨j_w, hj_w⟩ = .star) := by
        rcases hsc_X with h1 | h1 <;> rcases hsc_Y with h2 | h2
        · exact False.elim (hne_w (h1.trans h2.symm))
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact False.elim (hne_w (h1.trans h2.symm))
      refine Or.inr (Or.inr ⟨d, fun i hi j hj hrel => ?_, i_w, hi_w, j_w, hj_w, hrel_w, hw_pair⟩)
      have hwin_i := hwin i hi (by omega) (by omega)
      have hj_eq : ((i : Int) - d).toNat = j := by omega
      have hsc_Yi : Y ⟨j, hj⟩ = .star ∨ Y ⟨j, hj⟩ = .col c := by
        have h := hY_sc ((i : Int) - d).toNat hwin_i.1 hwin_i.2
        have hidx : (⟨((i : Int) - d).toNat, by omega⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj_eq
        rwa [hidx] at h
      change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
      exact hsc_pair _ _ (hX_sc i hi) hsc_Yi
  have hwin₁ : ∀ i : Nat, i < mX - pX → 0 ≤ (i : Int) - d₁ → (i : Int) - d₁ < mY →
      L ≤ ((i : Int) - d₁).toNat ∧ ((i : Int) - d₁).toNat ≤ R := by
    intro i hi h0 hlt
    dsimp [d₁] at h0 hlt ⊢
    rcases hR_cov with hcov | rfl <;> omega
  rcases hbc_or_fm d₁ hwin₁ with hfm₁ | hbc₁
  · have hwin₂ : ∀ i : Nat, i < mX - pX → 0 ≤ (i : Int) - d₂ → (i : Int) - d₂ < mY →
        L ≤ ((i : Int) - d₂).toNat ∧ ((i : Int) - d₂).toNat ≤ R := by
      intro i hi h0 hlt
      dsimp [d₂] at h0 hlt ⊢
      rcases hR_cov with hcov | rfl <;> omega
    rcases hbc_or_fm d₂ hwin₂ with hfm₂ | hbc₂
    · exfalso
      have heq1 : r1X' pX X ⟨1, by omega⟩ = Y ⟨k₀ + 1, by omega⟩ :=
        hfm₁ 1 (by omega) (k₀ + 1) (by omega) (by dsimp [d₁]; omega)
      have heq2 : r1X' pX X ⟨1, by omega⟩ = Y ⟨k₀, by omega⟩ :=
        hfm₂ 1 (by omega) k₀ (by omega) (by dsimp [d₂]; omega)
      exact hne (heq2.symm.trans heq1)
    · exact hbc₂
  · exact hbc₁

private theorem r1_hno_k_c2_open1_A {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hnqX : ∀ i : Fin (mX - pX), r1X' pX X i ≠ .qmark)
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -(bound : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound + step, by omega⟩)
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_lt : p < step) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hm_ex : ∃ m : Nat, 1 ≤ m ∧ m * (step - p) ≤ x ∧ x - m * (step - p) < mX - pX) :
    Blocks2 (r1X' pX X) Y c := by
  have hr_pos : 0 < step - p := by omega
  obtain ⟨m, hm1, hmr_le, hmr_lt, hprev_ge, hmr_split⟩ := r1_min_step_back hr_pos hx_bnd hm_ex
  have hX_per : ∀ (i' : Nat) (_ : i' + (step - p) < x), X ⟨i', by omega⟩ = X ⟨i' + (step - p), by omega⟩ := by
    intro i' hir
    have h1 := hmin_pref i' (by omega)
    have h2 := hfmY (i' + (step - p) + bound) (by omega)
    have hidx : (⟨i' + (step - p) + bound + p, by omega⟩ : Fin mY) =
        ⟨i' + bound + step, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    have h3 := hfcL.2 (i' + (step - p)) (by omega) (i' + (step - p) + bound) (by omega)
      (by rw [hbnd_dL]; omega)
    exact h1.trans (h2.symm.trans h3.symm)
  have hX_mul := r1_period_of_prefix (by omega) hX_per
  have hX_step_x : X ⟨x - (step - p), by omega⟩ = X ⟨x, by omega⟩ := by
    have h1 := hmin_pref (x - (step - p)) (by omega)
    have hidx : (⟨x - (step - p) + bound + step, by omega⟩ : Fin mY) =
        ⟨j_lo + p, hjlp⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    have h2 := (hfmY j_lo hjlp).symm
    have h3 := (hfcL.2 x (by omega) j_lo (by omega) (by rw [hbnd_dL]; omega)).symm
    exact h1.trans (h2.trans h3)
  let i₀ : Nat := x - m * (step - p)
  have hi0_lt : i₀ < mX - pX := hmr_lt
  have hi0_mul : i₀ + m * (step - p) = x := by
    dsimp [i₀]; exact Nat.sub_add_cancel hmr_le
  have hmr_1 : i₀ + (m - 1) * (step - p) = x - (step - p) := by
    dsimp [i₀]; omega
  have hmul_sum : i₀ + (m - 1) * (step - p) + (step - p) = x := by
    rw [Nat.add_assoc, ← hmr_split]; exact hi0_mul
  have hi0_eq : X ⟨i₀, by omega⟩ = X ⟨x, by omega⟩ := by
    have hper := hX_mul (m - 1) i₀ (by rw [hmr_1]; omega)
    have hidx : (⟨i₀ + (m - 1) * (step - p), by omega⟩ : Fin mX) =
        ⟨x - (step - p), by omega⟩ := Fin.ext hmr_1
    rw [hidx] at hper
    exact hper.trans hX_step_x
  let d' : Int := (i₀ : Int) - (j_hi : Int)
  have hw_pair : (r1X' pX X ⟨i₀, hi0_lt⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
      (r1X' pX X ⟨i₀, hi0_lt⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star) := by
    change (X ⟨i₀, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (X ⟨i₀, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star)
    rw [hi0_eq]
    exact hw
  refine Or.inr (Or.inr ⟨d', fun i hi j hj hrel => ?_, i₀, hi0_lt, j_hi, hj_hi, by dsimp [d']; omega, hw_pair⟩)
  by_cases hi_eq : i = i₀
  · subst hi_eq
    have hj_eq : j = j_hi := by dsimp [d'] at hrel; omega
    have hidx : (⟨j, hj⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext hj_eq
    change R1BlockPair (r1X' pX X ⟨i₀, hi⟩) (Y ⟨j, hj⟩) c
    rw [hidx]
    refine ⟨hnqX ⟨i₀, hi⟩, hnqY ⟨j_hi, hj_hi⟩, ?_⟩
    rcases hw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · by_cases hi_lt : i < i₀
    · have himr : i + m * (step - p) < x := by omega
      have hper := hX_mul m i himr
      have hmp := hmin_pref (i + m * (step - p)) himr
      have hj_eq_x : i + m * (step - p) + bound + step = j := by
        dsimp [d'] at hrel; omega
      have hidx : (⟨i + m * (step - p) + bound + step, by omega⟩ : Fin mY) = ⟨j, hj⟩ :=
        Fin.ext hj_eq_x
      rw [hidx] at hmp
      change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
      rw [hper, hmp]
      exact ⟨hnqY ⟨j, hj⟩, hnqY ⟨j, hj⟩, Or.inl rfl⟩
    · have hi_gt : i₀ < i := by omega
      have himr1 : i + (m - 1) * (step - p) < x := by
        dsimp [i₀] at hi_gt hprev_ge ⊢; omega
      have hper := hX_mul (m - 1) i himr1
      have hmp := hmin_pref (i + (m - 1) * (step - p)) himr1
      have hj_sub_eq : i + (m - 1) * (step - p) + bound + step = j - step + p := by
        dsimp [d'] at hrel; omega
      have hjp_lt : j - step + p < mY := by dsimp [d'] at hrel; omega
      have hidx1 : (⟨i + (m - 1) * (step - p) + bound + step, by omega⟩ : Fin mY) =
          ⟨j - step + p, hjp_lt⟩ := Fin.ext hj_sub_eq
      rw [hidx1] at hmp
      have hY_p := (hfmY (j - step) hjp_lt).symm
      have hj_step_bnd : bound ≤ j - step := by dsimp [d'] at hrel; omega
      have hj_step_lt : (j - step) + step < mY := by dsimp [d'] at hrel; omega
      have hpair := hall (j - step) hj_step_bnd hj_step_lt
      have hstep_le_j : step ≤ j := by dsimp [d'] at hrel; omega
      have hidx2 : (⟨j - step + step, hj_step_lt⟩ : Fin mY) = ⟨j, hj⟩ :=
        Fin.ext (Nat.sub_add_cancel hstep_le_j)
      rw [hidx2] at hpair
      change R1BlockPair (X ⟨i, by omega⟩) (Y ⟨j, hj⟩) c
      rw [hper, hmp, hY_p]
      exact hpair

private theorem r1_prefix_suffix_period_diff {m q p r : Nat} {W : PWord m q}
    (hfp : FullMatch1 W p) (hfr : FullMatch1 W r) (hpr : p < r) :
    (∀ i : Nat, (hi : i + (r - p) < m - p) → W ⟨i, by omega⟩ = W ⟨i + (r - p), by omega⟩) ∧
    (∀ i : Nat, p ≤ i → (hi : i + (r - p) < m) → W ⟨i, by omega⟩ = W ⟨i + (r - p), by omega⟩) := by
  refine ⟨fun i hi => ?_, fun i hpi hi => ?_⟩
  · have h1 := hfr i (by omega)
    have h2 := hfp (i + (r - p)) (by omega)
    have hidx : (⟨i + (r - p) + p, by omega⟩ : Fin m) = ⟨i + r, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    exact h1.trans h2.symm
  · have h1 := hfp (i - p) (by omega)
    have hidx1 : (⟨i - p + p, by omega⟩ : Fin m) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hfr (i - p) (by omega)
    have hidx2 : (⟨i - p + r, by omega⟩ : Fin m) = ⟨i + (r - p), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx2] at h2
    exact h1.symm.trans h2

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

private theorem r1_hno_k_c2_subC_of_ends {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo j_hi p : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_gt : step < p) (hp_jhi : p ≤ j_hi) (hfmY : FullMatch1 Y p)
    (hlo : ∀ k : Nat, k < bound → (hk : k + (p - step) < mY) →
      R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + (p - step), hk⟩) c)
    (hhi : ∀ k : Nat, mY - p ≤ k → (hk : k + (p - step) < mY) →
      R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + (p - step), hk⟩) c) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := p - step
  have hs0 : 0 < s := by dsimp [s]; omega
  have hslt : s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs0, hslt, fun k hk => ?_, j_hi - p, by dsimp [s]; omega, ?_⟩)
  · by_cases hkb : k < bound
    · exact hlo k hkb hk
    · by_cases hkp : k + p < mY
      · have h1 := hfmY k hkp
        have hpair := hall (k + s) (by dsimp [s]; omega) (by dsimp [s] at hk ⊢; omega)
        have hidx : (⟨k + s + step, by dsimp [s] at hk ⊢; omega⟩ : Fin mY) = ⟨k + p, hkp⟩ :=
          Fin.ext (by dsimp [s]; omega)
        rw [hidx, ← h1] at hpair
        exact r1BlockPair_symm hpair
      · exact hhi k (by omega) hk
  · have h1 := hfmY (j_hi - p) (by omega)
    have hidx1 : (⟨j_hi - p + p, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨j_hi - p + s, by dsimp [s]; omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx1] at h1
    rw [hidx2, h1]
    rcases hwY with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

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

private theorem r1_blocksCross_of_fmY_mul_p_sub_step {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo j_hi p m : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hm1 : 1 ≤ m) (hbp : bound + step ≤ m * p) (hpj : m * p ≤ j_hi) :
    Blocks2 (r1X' pX X) Y c := by
  have hfm_mp : FullMatch1 Y (m * p) := fun j hj =>
    r1_period_of_prefix (Nat.le_refl mY) (fun i hi => hfmY i hi) m j hj
  have hmul : (m + 1) * p = m * p + p := Nat.succ_mul m p
  let s' : Nat := (m + 1) * p - step
  have hmp_ge_p : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
  have hs'_pos : 0 < s' := by dsimp [s']; rw [hmul]; omega
  have hs'_lt : s' < mY := by dsimp [s']; rw [hmul]; omega
  refine Or.inr (Or.inl ⟨s', hs'_pos, hs'_lt, fun j hj => ?_, j_hi - m * p, by dsimp [s']; rw [hmul]; omega, ?_⟩)
  · have hjm_lt : j + m * p < mY := by dsimp [s'] at hj; rw [hmul] at hj; omega
    have h1 := hfm_mp j hjm_lt
    have hjs_ge : bound ≤ j + m * p - step := by omega
    have hjs_add : (j + m * p - step) + step < mY := by omega
    have hpair := hall (j + m * p - step) hjs_ge hjs_add
    have hidx1 : (⟨j + m * p - step + step, hjs_add⟩ : Fin mY) = ⟨j + m * p, hjm_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at hpair
    have hjsp : (j + m * p - step) + p < mY := by dsimp [s'] at hj; rw [hmul] at hj; omega
    have h2 := hfmY (j + m * p - step) hjsp
    have hidx2 : (⟨j + m * p - step + p, hjsp⟩ : Fin mY) = ⟨j + s', hj⟩ :=
      Fin.ext (by dsimp [s']; rw [hmul]; omega)
    rw [hidx2] at h2
    rw [h1, ← h2]
    exact r1BlockPair_symm hpair
  · have h1 := hfm_mp (j_hi - m * p) (by omega)
    have hidx1 : (⟨j_hi - m * p + m * p, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hfmY j_lo hjlp
    have hidx2 : (⟨j_hi - m * p + s', by dsimp [s']; rw [hmul]; omega⟩ : Fin mY) = ⟨j_lo + p, hjlp⟩ :=
      Fin.ext (by dsimp [s']; rw [hmul]; omega)
    rw [hidx2, ← h2, h1]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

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

private theorem r1_hno_k_c3_x_lt_p {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_mX : x ≤ mX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hfmY : FullMatch1 Y p) : x < p := by
  by_cases hxp : x < p
  · exact hxp
  · exfalso
    have hpx : p ≤ x := by omega
    have hxp_lt : x - p < x := by omega
    have h1 := hmin_pref (x - p) hxp_lt
    have h2 := hfcL.2 (x - p) (by omega) (x - p + bound + step) (by omega) (by rw [hbnd_dL]; omega)
    have h3 := hfmY (x - p + bound) (by omega)
    have hidx3 : (⟨x - p + bound + p, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx3] at h3
    have h4 := hfmY (x - p + bound + step) (by omega)
    have hidx4 : (⟨x - p + bound + step + p, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx4] at h4
    have heq : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ := h3.symm.trans (h1.symm.trans (h2.trans h4))
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at heq <;> cases heq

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

private theorem r1_hno_k_c3_neg_cross_q_absurd {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat} {dL d : Int}
    (hmy : mY ≤ mX) (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hd_lt : d < dL) (hfc : FullMatchCross X Y d)
    {i₁ : Nat} (hi₁_lt : i₁ < x) (hi₁_rel : (i₁ : Int) - d = j_lo) : False := by
  let r : Nat := (dL - d).toNat
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hr_eq : i₁ + step + r = x := by dsimp [r]; rw [hbnd_dL]; omega
  have hper_r : ∀ (t k : Nat) (htk : t + k * r ≤ x),
      Y ⟨t + bound + step, by omega⟩ = Y ⟨t + bound + step + k * r, by omega⟩ := by
    intro t k htk
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * r = k * r + r := Nat.succ_mul k r
      have htk1 : t + k * r < x := by rw [hmul] at htk; omega
      have h1 := ih (by omega)
      have hX1 := hfcL.2 (t + k * r) (by omega) (t + bound + step + k * r) (by omega)
        (by rw [hbnd_dL]; omega)
      have hX2 := hfc.2 (t + k * r) (by omega) (t + bound + step + (k + 1) * r) (by omega)
        (by rw [hmul]; dsimp [r]; rw [hbnd_dL]; omega)
      exact h1.trans (hX1.symm.trans hX2)
  let k : Nat := (x - step) / r
  let u : Nat := (x - step) % r
  have hcomm : k * r = r * k := Nat.mul_comm k r
  have hdiv : x - step = k * r + u := by
    have := Nat.div_add_mod (x - step) r
    change r * k + u = x - step at this
    omega
  have hu_lt : u < r := Nat.mod_lt (x - step) hr_pos
  have hY_lo := hper_r u k (by omega)
  have hidx_lo : (⟨u + bound + step + k * r, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx_lo] at hY_lo
  have hmp_us := hmin_pref (u + step) (by omega)
  have hfc_us := hfcL.2 (u + step) (by omega) (u + step + bound + step) (by omega)
    (by rw [hbnd_dL]; omega)
  have hY_hi := hper_r (u + step) k (by omega)
  have hidx_us1 : (⟨u + step + bound, by omega⟩ : Fin mY) = ⟨u + bound + step, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hidx_us2 : (⟨u + step + bound + step, by omega⟩ : Fin mY) = ⟨u + step + bound + step, by omega⟩ :=
    rfl
  have hidx_hi : (⟨u + step + bound + step + k * r, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx_hi] at hY_hi
  rw [hidx_us1] at hmp_us
  have heq : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
    hY_lo.symm.trans (hmp_us.symm.trans (hfc_us.trans hY_hi))
  rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [hlo, hhi] at heq <;> cases heq

private theorem r1_hno_k_c3_no_jhp_lt {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hs_pos : 0 < step) (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_bnd : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp0 : 0 < p) (hfmY : FullMatch1 Y p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : mY ≤ j_hi + p := by
  by_cases hjhp : j_hi + p < mY
  · exact False.elim (hnb (r1_hno_k_fmY_safe_c3 hs_pos hnqY hall hj_hi hjlo_eq hj_rel
      hx_bnd hx_pX hpX_le hbnd_dL hfcL hmin_pref hwY hp0 hfmY
      (Or.inr (Or.inr (Or.inl (by omega))))))
  · omega

private theorem r1_hno_k_c3_b1_jlo_lt_shR {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {step bound x j_lo j_hi : Nat} {dL : Int}
    (hmin : HasMinStarDist2 X Y dstar) (hs_pos : 0 < step)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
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
        have hX1 := hmin_pref (t + k * step) htk1
        have hidx_mp : (⟨t + k * step + bound, by omega⟩ : Fin mY) =
            ⟨t + bound + k * step, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_mp] at hX1
        have hX2 := hfcL.2 (t + k * step) (by omega) (t + k * step + bound + step) (by omega)
          (by rw [hbnd_dL]; omega)
        have hidx : (⟨t + k * step + bound + step, by omega⟩ : Fin mY) =
            ⟨t + bound + (k + 1) * step, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hX2
        exact h1.trans (hX1.symm.trans hX2)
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
    have hXu : X ⟨u, by omega⟩ = Y ⟨u + bound, by omega⟩ := hmin_pref u (by omega)
    have hX_st : X ⟨u, by omega⟩ = .star := hXu.trans hY_eq
    have hmin_u := hmin.2 (.inl ⟨u, by omega⟩) hX_st
    dsimp [vslotDist2, slotDist] at hmin_u
    omega

private def R1QloC3 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (pX step x j_lo : Nat)
    (z : VSlot mX mY) : Prop :=
  (∃ hj : j_lo < mY, z = .inr ⟨j_lo, hj⟩) ∨
  (∃ hxs : x - step < mX, step ≤ x ∧ mX - pX ≤ x - step ∧ z = .inl ⟨x - step, hxs⟩) ∨
  (∃ (i : Nat) (hi : i < mX) (d₁ : Int), z = .inl ⟨i, hi⟩ ∧ mX - pX ≤ i ∧ i < pX ∧
    (x : Int) < d₁ ∧ FullMatchCross X Y d₁ ∧ (i : Int) - d₁ = j_lo)

private theorem r1_hno_k_c3_Qlo_exit {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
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
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hw : (X ⟨x, by omega⟩ = .star ∧ Y ⟨j_lo, by omega⟩ = .col c) ∨
          (X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star))
    (hrel_x : (x : Int) - delta = j_lo)
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c)
    {v w' : VSlot mX mY} (hv : R1QloC3 X Y pX step x j_lo v) (he : FullMatchEdge X Y v w')
    (hnw : ¬ R1QloC3 X Y pX step x j_lo w') :
    ∃ (d : Int), (∃ hxs : x - step < mX, step ≤ x ∧ mX - pX ≤ x - step ∧ v = .inl ⟨x - step, hxs⟩) ∧
      d < dL ∧ FullMatchCross X Y d ∧
      ((x - step : Nat) : Int) - d < mY ∧
      ∃ hj : (((x - step : Nat) : Int) - d).toNat < mY,
        w' = .inr ⟨(((x - step : Nat) : Int) - d).toNat, hj⟩ := by
  rcases hv with ⟨hjlo_lt, rfl⟩ | ⟨hxs_mX, hstep_le, hxs_ge, rfl⟩ |
      ⟨i₁, hi₁_mX, d₁, rfl, hi₁_ge, hi₁_lt, hd₁_gt, hfc₁, hi₁_rel⟩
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
        · exact False.elim (r1_hno_k_c3_neg_cross_q_absurd hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL
            hmin_pref hwY hd_lt hfc (i₁ := i.val) (by omega) (by rw [hj_eq] at hrel; exact hrel))
      · have hs_le : step ≤ x := by rw [hbnd_dL] at hrel; omega
        have hi_eq : i.val = x - step := by rw [hbnd_dL] at hrel; omega
        by_cases hxs_gap : x - step < mX - pX
        · exact False.elim (hnb (r1_hno_k_c3_step_walk hs_pos hall hj_hi hjlo_eq hj_rel hx_ge hx_pX
            hpX_le hbnd_dL hfcL hmin_pref hwY ⟨1, by omega, by simpa using hs_le, by simpa using hxs_gap⟩))
        · exact False.elim (hnw (Or.inr (Or.inl ⟨by omega, hs_le, by omega,
            congrArg Sum.inl (Fin.ext hi_eq)⟩)))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · have hd_0 : 0 ≤ d := by omega
          by_cases hd_le : d ≤ (x : Int)
          · exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd_0 hfc
              (by omega) (by omega) hrel_x hw hd_le))
          · by_cases hi_pX : pX ≤ i.val
            · exact False.elim (hnb (r1_hno_k_c3_dgt_ge_pX hall hj_hi hjlo_eq hj_rel hbnd_pos hx_ge
                hpX_le hpX_fm hwY (by omega) hfc (by omega) (by omega)))
            · exact False.elim (hnw (Or.inr (Or.inr ⟨i.val, i.isLt, d, rfl, by omega, by omega,
                by omega, hfc, by omega⟩)))
  · rcases he with ⟨ia, ib, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := (r1_gap_no_fmX_edge hpX_min hxs_ge (by omega) hp0 hfm heq).1
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · have hne := (r1_gap_no_fmX_edge hpX_min hxs_ge (by omega) hp0 hfm heq).2
      exact False.elim (hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
    · cases h1
    · cases h1
    · have hi_eq : i.val = x - step := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      subst h2
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · have hj_eq : (((x - step : Nat) : Int) - d).toNat = j.val := by omega
        exact ⟨d, ⟨hxs_mX, hstep_le, hxs_ge, rfl⟩, hd_lt, hfc, by omega,
          ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq.symm)⟩⟩
      · have hj_eq : j.val = j_lo := by rw [hbnd_dL] at hrel; omega
        exact False.elim (hnw (Or.inl ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq)⟩))
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · have hd_0 : 0 ≤ d := by omega
          have hd_le : d ≤ (x : Int) := by omega
          exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg hd_0 hfc
            (by omega) (by omega) hrel_x hw hd_le))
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
      have hmY_le_d1 : (mY : Int) ≤ (j_lo : Int) + (d₁ + (bound + step)) := by
        let p' : Nat := d₁.toNat + bound + step
        have hp'0 : 0 < p' := by dsimp [p']; omega
        have hfm' : FullMatch1 Y p' := by
          intro jj hjj
          have hi_lt' : jj + d₁.toNat < mX := by omega
          have h1' : Y ⟨jj, by omega⟩ = X ⟨jj + d₁.toNat, hi_lt'⟩ :=
            (hfc₁.2 (jj + d₁.toNat) hi_lt' jj (by omega) (by omega)).symm
          have h2' : X ⟨jj + d₁.toNat, hi_lt'⟩ = Y ⟨jj + p', hjj⟩ :=
            hfcL.2 (jj + d₁.toNat) hi_lt' (jj + p') hjj (by dsimp [p']; rw [hbnd_dL]; omega)
          exact h1'.trans h2'
        by_cases hp'mY : p' < mY
        · have := (hnoY p' hp'0 hp'mY hfm').2
          dsimp [p'] at this; omega
        · dsimp [p'] at hp'mY; omega
      rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
      · omega
      · rw [hbnd_dL] at hrel; omega
      · by_cases hd_neg : d < 0
        · exact False.elim (r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
            hd_gt hd_neg hfc)
        · by_cases hd_le : d ≤ (x : Int)
          · exact False.elim (hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
              (by omega) (by omega) hrel_x hw hd_le))
          · by_cases hj_eq : j.val = j_lo
            · exact False.elim (hnw (Or.inl ⟨by omega, congrArg Sum.inr (Fin.ext hj_eq)⟩))
            · exact False.elim (r1_hno_k_c2_two_pos_cross_absurd hmy hpX_le hpX_fm hXX hgap_uniq
                (by omega) j.isLt hj_eq hi₁_ge hi₁_lt hi₁_mX (by omega) (by omega) hfc₁ hfc
                hi₁_rel (by omega) hnoY)
    · cases h1

private theorem r1_hno_k_c3_b1_noStepY {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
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
    (hbnd_pos : 1 ≤ bound) (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0)
    (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = j_lo)
    (hnoY : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → j_lo < p ∧ mY ≤ j_lo + p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hjlo_lt_shR : j_lo < mY - 1 - dstar :=
    r1_hno_k_c3_b1_jlo_lt_shR hinv.hmin hs_pos hj_hi hjlo_eq hj_rel hbnd_dL hfcL
      hx_ge hx_pX hpX_le hmX' hmin_pref hwY.1
  rcases hinv.hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
  have hQ_gt : ∀ z : VSlot mX mY, R1QloC3 X Y pX step x j_lo z → dstar < vslotDist2 mX mY z := by
    intro z hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨i₁, _, _, rfl, hi₁_ge, hi₁_lt, _⟩
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
    · dsimp [vslotDist2, slotDist]; omega
  have hnotQ_u0 : ¬ R1QloC3 X Y pX step x j_lo u₀ := fun hQ => by
    have := hQ_gt u₀ hQ
    omega
  have hQ_jlo : R1QloC3 X Y pX step x j_lo (.inr ⟨j_lo, by omega⟩) := Or.inl ⟨by omega, rfl⟩
  have hsc := hinv.hsconn (.inr ⟨j_lo, by omega⟩) u₀ hwY.1 hu₀_st
  obtain ⟨v, w', hpath, he, hnw, _, hw'_st⟩ :=
    r1_starConn_exit_edge hsc (R1QloC3 X Y pX step x j_lo) hQ_jlo hnotQ_u0
  obtain ⟨d, ⟨hxs_mX, hs_le, hxs_ge, rfl⟩, hd_lt, hfc, _, hj', rfl⟩ :=
    r1_hno_k_c3_Qlo_exit hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg hs_pos hall
      hj_hi hjlo_eq hj_rel hbnd_pos hbnd_dL hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX
      hmin_pref (Or.inl hwY) (Or.inr hw) hrel_x hnoY hnb (r1_edgePath_end hpath) he hnw
  have hX_xs : X ⟨x - step, hxs_mX⟩ = .star := by
    have h1 := hfcL.2 (x - step) hxs_mX j_lo (by omega) (by rw [hbnd_dL]; omega)
    exact h1.trans hwY.1
  exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
    hxs_ge (by omega) hxs_mX hj' (by omega) hX_xs hw'_st

private def R1TrapLoC3 {mY q : Nat} (Y : PWord mY q) (x j_lo j : Nat) : Prop :=
  j ≤ j_lo ∧ x ≤ j ∧
    (∀ t : Nat, (ht1 : j + t < mY) → (ht2 : j_lo + t < mY) →
      Y ⟨j + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) ∧
    (∀ s : Nat, s ≤ x → (hs1 : j - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩)

private theorem r1_hno_k_c3_caseB_trap_lt_bound {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j : Nat} {dL : Int}
    (hx_mX : x ≤ mX) (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hj_lt : j < j_lo) (htr : R1TrapLoC3 Y x j_lo j) : j < bound := by
  refine Classical.byContradiction fun hle => ?_
  have hbj : bound ≤ j := by omega
  have hx_le : x ≤ j := htr.2.1
  let x₀ : Nat := j - bound
  have hx0_lt : x₀ < x := by dsimp [x₀]; omega
  have heq0 := htr.2.2.1 0 (by omega) (by omega)
  have hidx_j0 : (⟨j + 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
  have hidx_lo0 : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
  rw [hidx_j0, hidx_lo0] at heq0
  have hmp := hmin_pref x₀ hx0_lt
  have hfc := hfcL.2 x₀ (by omega) (j + step) (by omega) (by dsimp [x₀]; rw [hbnd_dL]; omega)
  have heqs := htr.2.2.1 step (by omega) (by omega)
  have hidx_js : (⟨j + step, by omega⟩ : Fin mY) = ⟨j + step, by omega⟩ := rfl
  have hidx_his : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext hj_rel
  rw [hidx_his] at heqs
  have hidx_mp : (⟨x₀ + bound, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext (by dsimp [x₀]; omega)
  rw [hidx_mp] at hmp
  have hbad : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ :=
    heq0.symm.trans (hmp.symm.trans (hfc.trans heqs))
  rw [hwY.1, hwY.2] at hbad
  cases hbad

private theorem r1_hno_k_c3_caseB_trap_step_back {mY q : Nat} {Y : PWord mY q}
    {x j_lo j j' q' : Nat}
    (htr : R1TrapLoC3 Y x j_lo j) (hfm' : FullMatch1 Y q') (hj_eq : j = j' + q') (hx_j' : x ≤ j') :
    R1TrapLoC3 Y x j_lo j' := by
  have hj_le := htr.1
  refine ⟨by omega, hx_j', ?_, ?_⟩
  · intro t ht1 ht2
    by_cases htq : t < q'
    · have h1 := hfm' (j' + t) (by omega)
      have hidx : (⟨j' + t + q', by omega⟩ : Fin mY) = ⟨j + t, by omega⟩ :=
        Fin.ext (show j' + t + q' = j + t by omega)
      rw [hidx] at h1
      exact h1.trans (htr.2.2.1 t (by omega) ht2)
    · have h1 := htr.2.2.1 (t - q') (by omega) (by omega)
      have h2 := hfm' (j_lo + (t - q')) (by omega)
      have hidx1 : (⟨j' + t, ht1⟩ : Fin mY) = ⟨j + (t - q'), by omega⟩ :=
        Fin.ext (show j' + t = j + (t - q') by omega)
      have hidx2 : (⟨j_lo + (t - q') + q', by omega⟩ : Fin mY) = ⟨j_lo + t, ht2⟩ :=
        Fin.ext (show j_lo + (t - q') + q' = j_lo + t by omega)
      rw [hidx2] at h2
      rw [hidx1]
      exact h1.trans h2
  · intro s hsx hs1 hs2
    have h1 := hfm' (j' - s) (by omega)
    have hidx : (⟨j' - s + q', by omega⟩ : Fin mY) = ⟨j - s, by omega⟩ :=
      Fin.ext (show j' - s + q' = j - s by omega)
    rw [hidx] at h1
    exact h1.trans (htr.2.2.2 s hsx (by omega) hs2)

private theorem r1_hno_k_c3_caseB_trap_step_fwd {mY q : Nat} {Y : PWord mY q}
    {x j_lo j j' q' : Nat}
    (htr : R1TrapLoC3 Y x j_lo j) (hfm' : FullMatch1 Y q') (hj'_eq : j' = j + q') (hj'_le : j' ≤ j_lo) :
    R1TrapLoC3 Y x j_lo j' := by
  have hj_le := htr.1
  have hx_j := htr.2.1
  refine ⟨hj'_le, by omega, ?_, ?_⟩
  · intro t ht1 ht2
    have h1 := hfm' (j + t) (by omega)
    have hidx : (⟨j + t + q', by omega⟩ : Fin mY) = ⟨j' + t, ht1⟩ :=
      Fin.ext (show j + t + q' = j' + t by omega)
    rw [hidx] at h1
    exact h1.symm.trans (htr.2.2.1 t (by omega) ht2)
  · intro s hsx hs1 hs2
    have h1 := hfm' (j - s) (by omega)
    have hidx : (⟨j - s + q', by omega⟩ : Fin mY) = ⟨j' - s, hs1⟩ :=
      Fin.ext (show j - s + q' = j' - s by omega)
    rw [hidx] at h1
    exact h1.symm.trans (htr.2.2.2 s hsx (by omega) hs2)

private theorem r1_hno_k_c3_caseB_left_exit {mY q : Nat} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j j' q' : Nat}
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hx_j : x < j) (hj_lt_hi : j < j_hi)
    (hfwd : ∀ t : Nat, (ht1 : j + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
      Y ⟨j + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩)
    (hback : ∀ s : Nat, s ≤ x → (hs1 : j - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩)
    (hfm' : FullMatch1 Y q') (hj_eq : j = j' + q') (hj'_le : j' ≤ x) :
    Blocks1 Y c (j_hi - j') := by
  let s : Nat := j_hi - j'
  refine ⟨by change 0 < j_hi - j'; omega, by change j_hi - j' < mY; omega, ?_, ?_⟩
  · intro k hk
    have hk' : k + (j_hi - j') < mY := hk
    by_cases hkj' : k < j'
    · let s₀ : Nat := j' - k
      have hs0_le : s₀ ≤ x := by dsimp [s₀]; omega
      have hk_q : k + q' < mY := by omega
      have h1 := hfm' k hk_q
      have hidx1 : (⟨k + q', hk_q⟩ : Fin mY) = ⟨j - s₀, by dsimp [s₀]; omega⟩ :=
        Fin.ext (show k + q' = j - s₀ by dsimp [s₀]; omega)
      rw [hidx1] at h1
      have h2 := hback s₀ hs0_le (by dsimp [s₀]; omega) (by dsimp [s₀]; omega)
      have h3 := hall (j_lo - s₀) (by dsimp [s₀]; omega) (by dsimp [s₀]; omega)
      have hidx2 : (⟨j_lo - s₀ + step, by dsimp [s₀]; omega⟩ : Fin mY) = ⟨k + s, hk⟩ :=
        Fin.ext (show j_lo - s₀ + step = k + s by dsimp [s₀, s]; omega)
      rw [hidx2] at h3
      have hY_eq : Y ⟨k, by omega⟩ = Y ⟨j_lo - s₀, by dsimp [s₀]; omega⟩ := h1.trans h2
      change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s, hk⟩) c
      rw [hY_eq]
      exact h3
    · let t : Nat := k - j'
      have hk_q : k + q' < mY := by omega
      have h1 := hfm' k hk_q
      have hidx1 : (⟨k + q', hk_q⟩ : Fin mY) = ⟨j + t, by dsimp [t]; omega⟩ :=
        Fin.ext (show k + q' = j + t by dsimp [t]; omega)
      rw [hidx1] at h1
      have h2 := hfwd t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [t]; omega)
      have h3 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx2 : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨k + s, hk⟩ :=
        Fin.ext (show j_lo + t + step = k + s by dsimp [t, s]; omega)
      rw [hidx2] at h3
      have hY_eq : Y ⟨k, by omega⟩ = Y ⟨j_lo + t, by dsimp [t]; omega⟩ := h1.trans h2
      change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s, hk⟩) c
      rw [hY_eq]
      exact h3
  · refine ⟨j', by change j' + (j_hi - j') < mY; omega, Or.inl ⟨?_, ?_⟩⟩
    · have h1 := hfm' j' (by omega)
      have hidx1 : (⟨j' + q', by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext hj_eq.symm
      rw [hidx1] at h1
      have h2 := hback 0 (Nat.zero_le x) (by omega) (by omega)
      have hidx2 : (⟨j - 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
      have hidx3 : (⟨j_lo - 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
      rw [hidx2, hidx3] at h2
      exact h1.trans (h2.trans hwY.1)
    · have hidx : (⟨j' + s, by change j' + (j_hi - j') < mY; omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
        Fin.ext (show j' + s = j_hi by dsimp [s]; omega)
      rw [hidx]
      exact hwY.2

private theorem r1_hno_k_c3_caseB_ge_pX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j₀ i : Nat} {d : Int}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hfc : FullMatchCross X Y d) (hi_ge : pX ≤ i) (hi_mX : i < mX)
    (hrel : (i : Int) - d = (j₀ : Int)) (hx_j0 : x ≤ j₀) (hj0_lt_hi : j₀ < j_hi)
    (hfwd : ∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
      Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩)
    (hback : ∀ s : Nat, s ≤ x → (hs1 : j₀ - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j₀ - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩) :
    BlocksCross (r1X' pX X) Y c (((i - pX : Nat) : Int) - (j_hi : Int)) := by
  let i₀ : Nat := i - pX
  let δ : Int := (i₀ : Int) - (j_hi : Int)
  refine ⟨?_, ?_⟩
  · intro i' hi' k hk hrel'
    by_cases hi'0 : i' < i₀
    · let s₀ : Nat := i₀ - i'
      have hs0_le : s₀ ≤ x := by dsimp [s₀, i₀]; omega
      have h1 := hpX_fm i' (by dsimp [i₀] at hi'0; omega)
      have h2 := hfc.2 (i' + pX) (by dsimp [i₀] at hi'0; omega) (j₀ - s₀) (by omega)
        (by dsimp [s₀, i₀]; omega)
      have h3 := hback s₀ hs0_le (by omega) (by omega)
      have h4 := hall (j_lo - s₀) (by omega) (by dsimp [s₀, δ] at *; omega)
      have hidx4 : (⟨j_lo - s₀ + step, by dsimp [s₀, δ] at *; omega⟩ : Fin mY) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp [s₀, δ] at *; omega)
      rw [hidx4] at h4
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_lo - s₀, by omega⟩ := h1.trans (h2.trans h3)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨k, hk⟩) c
      rw [hX_eq]
      exact h4
    · let t : Nat := i' - i₀
      have h1 := hpX_fm i' (by omega)
      have h2 := hfc.2 (i' + pX) (by omega) (j₀ + t) (by dsimp [t, δ] at *; omega)
        (by dsimp [t, i₀]; omega)
      have h3 := hfwd t (by dsimp [t, δ] at *; omega) (by dsimp [t, δ] at *; omega)
        (by dsimp [t, δ] at *; omega)
      have h4 := hall (j_lo + t) (by omega) (by dsimp [t, δ] at *; omega)
      have hidx4 : (⟨j_lo + t + step, by dsimp [t, δ] at *; omega⟩ : Fin mY) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp [t, δ] at *; omega)
      rw [hidx4] at h4
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_lo + t, by dsimp [t, δ] at *; omega⟩ :=
        h1.trans (h2.trans h3)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨k, hk⟩) c
      rw [hX_eq]
      exact h4
  · refine ⟨i₀, by change i - pX < mX - pX; omega, j_hi, hj_hi,
      by change ((i₀ : Int) - ((i₀ : Int) - (j_hi : Int)) = (j_hi : Int)); omega, Or.inl ⟨?_, hwY.2⟩⟩
    have h1 := hpX_fm i₀ (by dsimp [i₀]; omega)
    have hidx1 : (⟨i₀ + pX, by dsimp [i₀]; omega⟩ : Fin mX) = ⟨i, hi_mX⟩ :=
      Fin.ext (by dsimp [i₀]; omega)
    rw [hidx1] at h1
    have h2 := hfc.2 i hi_mX j₀ (by omega) hrel
    have h3 := hback 0 (Nat.zero_le x) (by omega) (by omega)
    have hidx3a : (⟨j₀ - 0, by omega⟩ : Fin mY) = ⟨j₀, by omega⟩ := Fin.ext rfl
    have hidx3b : (⟨j_lo - 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
    rw [hidx3a, hidx3b] at h3
    exact h1.trans (h2.trans (h3.trans hwY.1))

private def R1TrapMidC3 {mY q : Nat} (Y : PWord mY q) (x j_lo j_hi j : Nat) : Prop :=
  j_lo < j ∧ j < j_hi ∧
    (∀ t : Nat, (ht1 : j + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
      Y ⟨j + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) ∧
    (∀ s : Nat, s ≤ x → (hs1 : j - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩)

private theorem r1_hno_k_c3_b1_fwd_lt_step_dist {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} {step bound x j_lo j_hi j' : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hpX_le : pX ≤ mX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hjlo_st : Y ⟨j_lo, by omega⟩ = .star) (hm_tr : R1TrapMidC3 Y x j_lo j_hi j') :
    dstar < step - (j' - j_lo) ∧ step - (j' - j_lo) ≤ mY - 1 - j' := by
  have hjlo_lt := hm_tr.1
  have hj'_hi := hm_tr.2.1
  let r : Nat := j' - j_lo
  let g : Nat := step - r
  have hg_pos : 0 < g := by dsimp [g, r]; omega
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hd_lt : dstar < g := by
    refine Classical.byContradiction fun hle => ?_
    have hg_le : g ≤ dstar := by omega
    have hg_lt_x : g < x := by omega
    have hmul_st : ∀ k : Nat, 1 ≤ k → k * g ≤ x →
        ∀ hlt : x - k * g < mX, X ⟨x - k * g, hlt⟩ = .star := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro _ hkg hlt
        by_cases hk0 : k = 0
        · subst hk0
          have hfc := hfcL.2 (x - 1 * g) hlt j' (by omega)
            (by rw [hbnd_dL]; dsimp [g, r]; omega)
          have h0 := hm_tr.2.2.2 0 (Nat.zero_le x) (by omega) (by omega)
          have hidx1 : (⟨j' - 0, by omega⟩ : Fin mY) = ⟨j', by omega⟩ := Fin.ext rfl
          have hidx2 : (⟨j_lo - 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
          rw [hidx1, hidx2] at h0
          exact hfc.trans (h0.trans hjlo_st)
        · have hk1 : 1 ≤ k := by omega
          have hk_mul : k * g ≤ x := Nat.le_trans (by
            have : k * g + g = (k + 1) * g := (Nat.succ_mul k g).symm
            omega) hkg
          have hprev := ih hk1 hk_mul (by omega)
          have hxkg_lt : x - k * g < x := by
            have : 0 < k * g := Nat.mul_pos hk1 hg_pos
            omega
          have hmp := hmin_pref (x - k * g) hxkg_lt
          have hb := hm_tr.2.2.2 (k * g) hk_mul (by omega) (by omega)
          have hidx_mp : (⟨x - k * g + bound, by omega⟩ : Fin mY) = ⟨j_lo - k * g, by omega⟩ :=
            Fin.ext (show x - k * g + bound = j_lo - k * g by omega)
          rw [hidx_mp] at hmp
          have hfc := hfcL.2 (x - (k + 1) * g) hlt (j' - k * g) (by omega) (by
            rw [hbnd_dL]
            have hstep_eq : (k + 1) * g = k * g + g := Nat.succ_mul k g
            dsimp [g, r] at *; omega)
          exact hfc.trans (hb.trans (hmp.symm.trans hprev))
    let m : Nat := x / g
    have hm1 : 1 ≤ m := Nat.div_pos (by omega) hg_pos
    let i₀ : Nat := x % g
    have hdiv : m * g + i₀ = x := by
      dsimp [m, i₀]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod x g
    have hm_le : m * g ≤ x := by omega
    have hi0_eq : i₀ = x - m * g := by omega
    have hi0_lt : i₀ < g := Nat.mod_lt x hg_pos
    have hX_i0 : X ⟨i₀, by omega⟩ = .star := by
      have := hmul_st m hm1 hm_le (by omega)
      have hidx : (⟨x - m * g, by omega⟩ : Fin mX) = ⟨i₀, by omega⟩ := Fin.ext hi0_eq.symm
      rw [hidx] at this
      exact this
    have hdist := hinv.hmin.2 (.inl ⟨i₀, by omega⟩) hX_i0
    dsimp [vslotDist2, slotDist] at hdist
    omega
  exact ⟨hd_lt, by omega⟩

private theorem r1_hno_k_c3_caseB_lt_mXp {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j i : Nat} {d : Int}
    (hpX_le : pX ≤ mX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hfc : FullMatchCross X Y d) (hi_lt : i < mX - pX)
    (hrel : (i : Int) - d = (j : Int)) (hx_j : x ≤ j) (hj_lt_hi : j < j_hi)
    (hfwd : ∀ t : Nat, (ht1 : j + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
      Y ⟨j + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩)
    (hback : ∀ s : Nat, s ≤ x → (hs1 : j - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩) :
    BlocksCross (r1X' pX X) Y c ((i : Int) - (j_hi : Int)) := by
  refine ⟨?_, ?_⟩
  · intro k hk y hy hrel'
    by_cases hik : i ≤ k
    · let t : Nat := k - i
      have hy_eq : y = j_hi + t := by dsimp [t]; omega
      have h1 := hfc.2 k (by omega) (j + t) (by dsimp [t]; omega) (by dsimp [t]; omega)
      have h2 := hfwd t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [t]; omega)
      have h3 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (show j_lo + t + step = y by dsimp [t]; omega)
      rw [hidx] at h3
      have hX_eq : (r1X' pX X) ⟨k, hk⟩ = Y ⟨j_lo + t, by dsimp [t]; omega⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨k, hk⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact h3
    · let s : Nat := i - k
      have hs_le : s ≤ x := by dsimp [s]; omega
      have hy_eq : y = j_hi - s := by dsimp [s]; omega
      have h1 := hfc.2 k (by omega) (j - s) (by dsimp [s]; omega) (by dsimp [s]; omega)
      have h2 := hback s hs_le (by dsimp [s]; omega) (by dsimp [s]; omega)
      have h3 := hall (j_lo - s) (by dsimp [s]; omega) (by dsimp [s]; omega)
      have hidx : (⟨j_lo - s + step, by dsimp [s]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [s]; omega)
      rw [hidx] at h3
      have hX_eq : (r1X' pX X) ⟨k, hk⟩ = Y ⟨j_lo - s, by dsimp [s]; omega⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨k, hk⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact h3
  · refine ⟨i, hi_lt, j_hi, hj_hi, by omega, Or.inl ⟨?_, hwY.2⟩⟩
    have h1 := hfc.2 i (by omega) j (by omega) hrel
    have h2 := hback 0 (Nat.zero_le x) (by omega) (by omega)
    have hidx1 : (⟨j - 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
    have hidx2 : (⟨j_lo - 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
    rw [hidx1, hidx2] at h2
    exact h1.trans (h2.trans hwY.1)

private theorem r1_hno_k_c3_b1_open2_bounds {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {step bound x j_lo j_hi p : Nat} {dL : Int}
    (hmy : mY ≤ mX)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hjlo_st : Y ⟨j_lo, by omega⟩ = .star)
    (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hno_c6 : ¬ (∃ m : Nat, 1 ≤ m ∧ m * (p - step) ≤ x ∧ x - m * (p - step) < mX - pX)) :
    mX - pX < p - step ∧ j_hi + (mX - pX) < mY ∧ j_hi < mY - 1 - dstar ∧
      (∀ (i : Nat) (_ : i < x), X ⟨i, by omega⟩ = X ⟨i + (p - step), by omega⟩) ∧
      X ⟨x + (p - step), by omega⟩ = .star := by
  let q' : Nat := p - step
  have hq0 : 0 < q' := by dsimp [q']; omega
  have hmXp_lt : mX - pX < q' := by
    refine Classical.byContradiction fun hle => ?_
    have hqm : q' ≤ mX - pX := by omega
    let m : Nat := x / q'
    have hm1 : 1 ≤ m := Nat.div_pos (by omega) hq0
    have hdiv : m * q' + x % q' = x := by
      dsimp [m]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod x q'
    have hmod : x % q' < q' := Nat.mod_lt x hq0
    have hdiv' : m * (p - step) + x % (p - step) = x := hdiv
    have hmod' : x % (p - step) < p - step := hmod
    exact hno_c6 ⟨m, hm1, by omega, by omega⟩
  have h1 : j_hi + (mX - pX) < mY := by dsimp [q'] at hmXp_lt; omega
  have h2 : j_hi < mY - 1 - dstar := by omega
  have h3 : ∀ (i : Nat) (_ : i < x), X ⟨i, by omega⟩ = X ⟨i + q', by omega⟩ := by
    intro i hi
    have hmp := hmin_pref i hi
    have hfm := hfmY (i + bound) (by omega)
    have hfc := hfcL.2 (i + q') (by omega) (i + bound + p) (by omega)
      (by rw [hbnd_dL]; dsimp [q']; omega)
    exact hmp.trans (hfm.trans hfc.symm)
  have h4 : X ⟨x + q', by omega⟩ = .star := by
    have hfc := hfcL.2 (x + q') (by omega) (j_lo + p) hjlp
      (by rw [hbnd_dL]; dsimp [q']; omega)
    have hfm := hfmY j_lo hjlp
    exact hfc.trans (hfm.symm.trans hjlo_st)
  exact ⟨hmXp_lt, h1, h2, h3, h4⟩

private theorem r1_hno_k_c3_b1_open2_pos_pX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi i : Nat} {d : Int}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hxj_lt : j_hi + (mX - pX) < mY)
    (hfc : FullMatchCross X Y d) (hi_ge : pX ≤ i) (hi_mX : i < mX)
    (hrel : (j_hi : Int) + d = (i : Int)) :
    BlocksCross (r1X' pX X) Y c (((i - pX : Nat) : Int) - (j_lo : Int)) := by
  let i₀ : Nat := i - pX
  let δ : Int := (i₀ : Int) - (j_lo : Int)
  refine ⟨?_, ?_⟩
  · intro i' hi' y hy hrel'
    by_cases hi'0 : i' < i₀
    · let s : Nat := i₀ - i'
      have h1 := hpX_fm i' (by dsimp [i₀] at hi'0; omega)
      have h2 := hfc.2 (i' + pX) (by dsimp [i₀] at hi'0; omega) (j_hi - s) (by dsimp [s]; omega)
        (by dsimp [s, i₀]; omega)
      have h3 := hall (j_lo - s) (by dsimp [s]; omega) (by dsimp [s]; omega)
      have hidx : (⟨j_lo - s, by dsimp [s]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [s, δ] at *; omega)
      have hidx2 : (⟨j_lo - s + step, by dsimp [s]; omega⟩ : Fin mY) = ⟨j_hi - s, by dsimp [s]; omega⟩ :=
        Fin.ext (by dsimp [s]; omega)
      rw [hidx, hidx2] at h3
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_hi - s, by dsimp [s]; omega⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h3
    · let t : Nat := i' - i₀
      have h1 := hpX_fm i' (by omega)
      have h2 := hfc.2 (i' + pX) (by omega) (j_hi + t) (by dsimp [t]; omega)
        (by dsimp [t, i₀]; omega)
      have h3 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx : (⟨j_lo + t, by dsimp [t]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [t, δ] at *; omega)
      have hidx2 : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨j_hi + t, by dsimp [t]; omega⟩ :=
        Fin.ext (by dsimp [t]; omega)
      rw [hidx, hidx2] at h3
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_hi + t, by dsimp [t]; omega⟩ := h1.trans h2
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h3
  · refine ⟨i₀, by dsimp [i₀]; omega, j_lo, by omega, by change (i₀ : Int) - ((i₀ : Int) - j_lo) = j_lo; omega,
      Or.inr ⟨?_, hwY.1⟩⟩
    have h1 := hpX_fm i₀ (by dsimp [i₀]; omega)
    have hidx : (⟨i₀ + pX, by dsimp [i₀]; omega⟩ : Fin mX) = ⟨i, hi_mX⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hidx] at h1
    have h2 := hfc.2 i hi_mX j_hi hj_hi (by omega)
    exact h1.trans (h2.trans hwY.2)

private theorem r1_hno_k_c3_b1_open2_neg_cross {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p : Nat} {d : Int}
    (hmy : mY ≤ mX) (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hX_per : ∀ (i : Nat) (_ : i < x), X ⟨i, by omega⟩ = X ⟨i + (p - step), by omega⟩)
    (hfc : FullMatchCross X Y d)
    {i₁ : Nat} (hi1_mX : i₁ < mX) (hi1_lt : i₁ < x) (hrel : (j_hi : Int) + d = (i₁ : Int)) :
    False := by
  have hi1_ps : i₁ + (p - step) < mX := by omega
  have h1 := hX_per i₁ hi1_lt
  have h2 := hfc.2 i₁ hi1_mX j_hi hj_hi (by omega)
  have h3 := hfc.2 (i₁ + (p - step)) hi1_ps (j_lo + p) hjlp (by omega)
  have h4 := hfmY j_lo hjlp
  have hbad : Y ⟨j_hi, hj_hi⟩ = Y ⟨j_lo, by omega⟩ :=
    h2.symm.trans (h1.trans (h3.trans h4.symm))
  rw [hwY.2, hwY.1] at hbad
  cases hbad

private theorem r1_hno_k_c3_caseB_j_eq_x_absurd {mY q : Nat} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi : Nat}
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hstep_pos : 0 < step) (hbound_pos : 0 < bound)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hnoY : ¬ ∃ q' : Nat, Blocks1 Y c q')
    (hfwd : ∀ t : Nat, (ht1 : x + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
      Y ⟨x + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩)
    (hback : ∀ s : Nat, s ≤ x → (hs1 : x - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨x - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩) :
    False := by
  have hbnd_pos : 0 < bound + step := by omega
  have hbnd_lt : bound + step < mY := by omega
  apply hnoY
  refine ⟨bound + step, hbnd_pos, hbnd_lt, ?_, ?_⟩
  · intro k hk
    have hY_eq : Y ⟨k, by omega⟩ = Y ⟨k + bound, by omega⟩ := by
      by_cases hkx : k ≤ x
      · let s : Nat := x - k
        have hs := hback s (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega)
        have hidx1 : (⟨x - s, by dsimp [s]; omega⟩ : Fin mY) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp [s]; omega)
        have hidx2 : (⟨j_lo - s, by dsimp [s]; omega⟩ : Fin mY) = ⟨k + bound, by omega⟩ :=
          Fin.ext (by dsimp [s]; omega)
        rwa [hidx1, hidx2] at hs
      · let t : Nat := k - x
        have ht := hfwd t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [t]; omega)
        have hidx1 : (⟨x + t, by dsimp [t]; omega⟩ : Fin mY) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp [t]; omega)
        have hidx2 : (⟨j_lo + t, by dsimp [t]; omega⟩ : Fin mY) = ⟨k + bound, by omega⟩ :=
          Fin.ext (by dsimp [t]; omega)
        rwa [hidx1, hidx2] at ht
    have hhall := hall (k + bound) (by omega) (by omega)
    have hidx3 : (⟨k + bound + step, by omega⟩ : Fin mY) = ⟨k + (bound + step), hk⟩ :=
      Fin.ext (show k + bound + step = k + (bound + step) by omega)
    rw [hidx3] at hhall
    change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + (bound + step), hk⟩) c
    rw [hY_eq]
    exact hhall
  · refine ⟨x, by omega, Or.inl ?_⟩
    refine ⟨?_, ?_⟩
    · have h0 := hfwd 0 (by omega) (by omega) (by omega)
      have hidx1 : (⟨x + 0, by omega⟩ : Fin mY) = ⟨x, by omega⟩ := Fin.ext rfl
      have hidx2 : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
      rw [hidx1, hidx2] at h0
      exact h0.trans hwY.1
    · have hidx : (⟨x + (bound + step), by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
        Fin.ext (show x + (bound + step) = j_hi by omega)
      rw [hidx]
      exact hwY.2

private theorem r1_hno_k_c3_caseB_back_lt_x_absurd {mY q : Nat} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j j' q₂ : Nat}
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hnoY : ¬ ∃ q' : Nat, Blocks1 Y c q')
    (hfm : FullMatch1 Y q₂) (hq2_pos : 0 < q₂)
    (hx_j : x ≤ j) (hj_lt_hi : j < j_hi)
    (hfwd : ∀ t : Nat, (ht1 : j + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
      Y ⟨j + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩)
    (hback : ∀ s : Nat, s ≤ x → (hs1 : j - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩)
    (hjq2 : j' + q₂ = j) (hj'_lt : j' < x) :
    False := by
  let s_step : Nat := j_hi - j'
  have hs_pos : 0 < s_step := by dsimp [s_step]; omega
  have hs_lt : s_step < mY := by dsimp [s_step]; omega
  apply hnoY
  refine ⟨s_step, hs_pos, hs_lt, ?_, ?_⟩
  · intro k hk
    have hk_q2 : k + q₂ < mY := by dsimp [s_step] at hk; omega
    have h1 := hfm k hk_q2
    by_cases hjk : j ≤ k + q₂
    · let t : Nat := k + q₂ - j
      have h2 := hfwd t (by dsimp [t]; omega) (by dsimp [t, s_step] at hk ⊢; omega)
        (by dsimp [t, s_step] at hk ⊢; omega)
      have h3 := hall (j_lo + t) (by dsimp [t]; omega) (by dsimp [t, s_step] at hk ⊢; omega)
      have hidx1 : (⟨j + t, by dsimp [t]; omega⟩ : Fin mY) = ⟨k + q₂, hk_q2⟩ :=
        Fin.ext (show j + t = k + q₂ by dsimp [t]; omega)
      have hidx2 : (⟨j_lo + t + step, by dsimp [t, s_step] at hk ⊢; omega⟩ : Fin mY) = ⟨k + s_step, hk⟩ :=
        Fin.ext (show j_lo + t + step = k + s_step by dsimp [t, s_step]; omega)
      rw [hidx1] at h2
      rw [hidx2] at h3
      change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s_step, hk⟩) c
      rw [h1.trans h2]
      exact h3
    · let s : Nat := j - (k + q₂)
      have hs_le : s ≤ x := by dsimp [s]; omega
      have h2 := hback s hs_le (by dsimp [s]; omega) (by dsimp [s]; omega)
      have h3 := hall (j_lo - s) (by dsimp [s]; omega) (by dsimp [s, s_step] at hk ⊢; omega)
      have hidx1 : (⟨j - s, by dsimp [s]; omega⟩ : Fin mY) = ⟨k + q₂, hk_q2⟩ :=
        Fin.ext (show j - s = k + q₂ by dsimp [s]; omega)
      have hidx2 : (⟨j_lo - s + step, by dsimp [s, s_step] at hk ⊢; omega⟩ : Fin mY) = ⟨k + s_step, hk⟩ :=
        Fin.ext (show j_lo - s + step = k + s_step by dsimp [s, s_step]; omega)
      rw [hidx1] at h2
      rw [hidx2] at h3
      change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s_step, hk⟩) c
      rw [h1.trans h2]
      exact h3
  · refine ⟨j', by dsimp [s_step]; omega, Or.inl ?_⟩
    refine ⟨?_, ?_⟩
    · have h1 := hfm j' (by omega)
      have hidx1 : (⟨j' + q₂, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext hjq2
      rw [hidx1] at h1
      have h2 := hfwd 0 (by omega) (by omega) (by omega)
      have hidx2 : (⟨j + 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
      have hidx3 : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
      rw [hidx2, hidx3] at h2
      exact h1.trans (h2.trans hwY.1)
    · have hidx : (⟨j' + s_step, by dsimp [s_step]; omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
        Fin.ext (show j' + s_step = j_hi by dsimp [s_step]; omega)
      rw [hidx]
      exact hwY.2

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

private theorem r1BlockPair_refl {q : Nat} {a : Sym q} {c : Fin q}
    (ha : a ≠ .qmark) : R1BlockPair a a c :=
  ⟨ha, ha, Or.inl rfl⟩

private theorem r1BlockPair_trans {q : Nat} {a b d : Sym q} {c : Fin q}
    (h1 : R1BlockPair a b c) (h2 : R1BlockPair b d c) : R1BlockPair a d c := by
  refine ⟨h1.1, h2.2.1, ?_⟩
  rcases h1.2.2 with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact h2.2.2
  · rcases h2.2.2 with rfl | ⟨hb', hd⟩ | ⟨hb', hd⟩
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · rw [hb] at hb'; cases hb'
    · exact Or.inl (ha.trans hd.symm)
  · rcases h2.2.2 with rfl | ⟨hb', hd⟩ | ⟨hb', hd⟩
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inl (ha.trans hd.symm)
    · rw [hb] at hb'; cases hb'

private theorem r1_hno_k_c3_b1_fwd_past_jlo_step_le_x {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j₀ j' q₂ : Nat} {dL : Int}
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step) (hs_le_x : step ≤ x)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hx_lt : x < pX) (hpX_le : pX ≤ mX)
    (hdL_neg : dL < 0) (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hgap_dL : HitsGap mX mY pX dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hx_j0 : x < j₀) (hj0_hi : j₀ < j_hi)
    (hfwd : ∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
      Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩)
    (hback : ∀ s : Nat, s ≤ x → (hs1 : j₀ - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j₀ - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩)
    (hfm' : FullMatch1 Y q₂) (hrel_j : j₀ + q₂ = j') (hj'_hi : j_hi < j') (hj'_mY : j' < mY)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False := by
  by_cases hxs_gap : x - step < mX - pX
  · exact hnb (r1_hno_k_c3_step_walk hs_pos hall hj_hi hjlo_eq hj_rel hx_ge hx_lt hpX_le
      hbnd_dL hfcL hmin_pref (Or.inl hwY) ⟨1, by omega, by simpa using hs_le_x, by simpa using hxs_gap⟩)
  · have hxs_ge : mX - pX ≤ x - step := by omega
    let r : Nat := j' - j_lo
    have hr_pos : step < r := by dsimp [r]; omega
    let d : Int := dL - (r : Int)
    have hd_lt : d < dL := by dsimp [d]; omega
    have hfc : FullMatchCross X Y d := by
      refine ⟨?_, fun i hi j hj hrel => ?_⟩
      · dsimp [d]; rw [hbnd_dL]; omega
      · have hj_eq : j = i + bound + step + r := by dsimp [d] at hrel; rw [hbnd_dL] at hrel; omega
        have hj_base : i + bound + step < mY := by omega
        have h1 := hfcL.2 i hi (i + bound + step) hj_base (by rw [hbnd_dL]; omega)
        by_cases hi_lt : i < x - step
        · let s : Nat := x - step - i
          have hs_le : s ≤ x := by dsimp [s]; omega
          have hj0_s : j₀ - s < mY := by dsimp [s]; omega
          have hjlo_s : j_lo - s < mY := by dsimp [s]; omega
          have h2 := hback s hs_le hj0_s hjlo_s
          have hj0s_q2 : j₀ - s + q₂ < mY := by dsimp [s, r] at *; omega
          have h3 := hfm' (j₀ - s) hj0s_q2
          have hidx2 : (⟨j_lo - s, hjlo_s⟩ : Fin mY) = ⟨i + bound + step, hj_base⟩ :=
            Fin.ext (show j_lo - s = i + bound + step by dsimp [s]; omega)
          have hidx3 : (⟨j₀ - s + q₂, hj0s_q2⟩ : Fin mY) = ⟨j, hj⟩ :=
            Fin.ext (show j₀ - s + q₂ = j by dsimp [s, r] at *; omega)
          rw [hidx2] at h2
          rw [hidx3] at h3
          exact h1.trans (h2.symm.trans h3)
        · let t : Nat := i - (x - step)
          have ht1 : j₀ + t < mY := by dsimp [t, r] at *; omega
          have ht2 : j_lo + t < mY := by dsimp [t, r] at *; omega
          have ht3 : j_hi + t < mY := by dsimp [t, r] at *; omega
          have h2 := hfwd t ht1 ht2 ht3
          have hj0t_q2 : j₀ + t + q₂ < mY := by dsimp [t, r] at *; omega
          have h3 := hfm' (j₀ + t) hj0t_q2
          have hidx2 : (⟨j_lo + t, ht2⟩ : Fin mY) = ⟨i + bound + step, hj_base⟩ :=
            Fin.ext (show j_lo + t = i + bound + step by dsimp [t]; omega)
          have hidx3 : (⟨j₀ + t + q₂, hj0t_q2⟩ : Fin mY) = ⟨j, hj⟩ :=
            Fin.ext (show j₀ + t + q₂ = j by dsimp [t, r] at *; omega)
          rw [hidx2] at h2
          rw [hidx3] at h3
          exact h1.trans (h2.symm.trans h3)
    have hj0_st : Y ⟨j₀, by omega⟩ = .star := by
      have h0 := hback 0 (Nat.zero_le x) (by omega) (by omega)
      have hidx1 : (⟨j₀ - 0, by omega⟩ : Fin mY) = ⟨j₀, by omega⟩ := Fin.ext rfl
      have hidx2 : (⟨j_lo - 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
      rw [hidx1, hidx2] at h0
      exact h0.trans hwY.1
    have hj'_st : Y ⟨j', hj'_mY⟩ = .star := by
      have h1 := hfm' j₀ (by omega)
      have hidx : (⟨j₀ + q₂, by omega⟩ : Fin mY) = ⟨j', hj'_mY⟩ :=
        Fin.ext (show j₀ + q₂ = j' by omega)
      rw [hidx] at h1
      exact h1.symm.trans hj0_st
    have hxs_st : X ⟨x - step, by omega⟩ = .star := by
      have h1 := hfcL.2 (x - step) (by omega) j_lo (by omega) (by rw [hbnd_dL]; omega)
      exact h1.trans hwY.1
    exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
      hxs_ge (by omega) (by omega) hj'_mY (by dsimp [d, r]; rw [hbnd_dL]; omega) hxs_st hj'_st

private theorem r1_hno_k_c3_b1_all_star_c_blocks1 {mY q : Nat} {Y : PWord mY q}
    {c : Fin q} {j_lo j_hi : Nat}
    (hj_lo : j_lo < j_hi) (hj_hi : j_hi < mY)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hall_sc : ∀ j : Fin mY, Y j = .star ∨ Y j = .col c) :
    ∃ p : Nat, Blocks1 Y c p := by
  have hj_lo_mY : j_lo < mY := Nat.lt_trans hj_lo hj_hi
  have hex_diff : ∃ (k : Nat) (hk : k + 1 < mY), Y ⟨k, by omega⟩ ≠ Y ⟨k + 1, hk⟩ := by
    refine Classical.byContradiction fun hno => ?_
    have hconst : ∀ (t : Nat) (ht : j_lo + t < mY), Y ⟨j_lo + t, ht⟩ = Y ⟨j_lo, hj_lo_mY⟩ := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 : Y ⟨j_lo + t, by omega⟩ = Y ⟨j_lo + t + 1, ht⟩ :=
          Classical.byContradiction fun hne => hno ⟨j_lo + t, ht, hne⟩
        exact h2.symm.trans h1
    have heq := hconst (j_hi - j_lo) (by omega)
    have hidx : (⟨j_lo + (j_hi - j_lo), by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at heq
    have hbad : Y ⟨j_hi, hj_hi⟩ = Y ⟨j_lo, hj_lo_mY⟩ := heq
    rw [hwY.1, hwY.2] at hbad
    cases hbad
  rcases hex_diff with ⟨k₀, hk0, hne⟩
  refine ⟨1, by omega, by omega, fun k hk => ?_, k₀, hk0, ?_⟩
  · rcases hall_sc ⟨k, by omega⟩ with h1 | h1 <;>
      rcases hall_sc ⟨k + 1, hk⟩ with h2 | h2
    · exact ⟨(by rw [h1]; intro h; cases h), (by rw [h2]; intro h; cases h), Or.inl (h1.trans h2.symm)⟩
    · exact ⟨(by rw [h1]; intro h; cases h), (by rw [h2]; intro h; cases h), Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨(by rw [h1]; intro h; cases h), (by rw [h2]; intro h; cases h), Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨(by rw [h1]; intro h; cases h), (by rw [h2]; intro h; cases h), Or.inl (h1.trans h2.symm)⟩
  · rcases hall_sc ⟨k₀, by omega⟩ with h1 | h1 <;>
      rcases hall_sc ⟨k₀ + 1, hk0⟩ with h2 | h2
    · exact False.elim (hne (h1.trans h2.symm))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact False.elim (hne (h1.trans h2.symm))

private def R1TrapHiNoYpC3 {mX mY q : Nat} (_X : PWord mX q) (_Y : PWord mY q)
    (pX x j_hi : Nat) : VSlot mX mY → Prop
  | .inr j => j.val = j_hi
  | .inl i => i.val = x ∨
      (mX - pX ≤ i.val ∧ i.val < pX ∧
        ∃ d₁ : Int, (x : Int) < d₁ ∧ FullMatchCross _X _Y d₁ ∧ (i.val : Int) - d₁ = (j_hi : Int))

private theorem r1_hno_k_c3_b1_open2_TrapHiNoYp {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ q' : Nat, 0 < q' → q' < pX → ¬ FullMatch1 X q')
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY, R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = (j_lo : Int))
    (hp0 : 0 < p) (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hnoY_hi : ∀ q' : Nat, 0 < q' → q' ≤ j_hi → ¬ FullMatch1 Y q')
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hno_c6 : ¬ (∃ m : Nat, 1 ≤ m ∧ m * (p - step) ≤ x ∧ x - m * (p - step) < mX - pX) :=
    fun hm_ex => hnb (r1_hno_k_fmY_safe_c3 hs_pos (fun jj => hinv.hnq (.inr jj)) hall
      hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
      hp0 hfmY (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp_gt, hjlp, hm_ex⟩)))))))
  obtain ⟨hmXp_lt, hxj_lt, hjhi_lt_shR, hX_per, _hX_st⟩ :=
    r1_hno_k_c3_b1_open2_bounds hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL hx_ge hmX' hmin_pref hwY.1
      hp_gt hfmY hjlp hno_c6
  have hd1 := hinv.hd1
  have hQ_gt : ∀ z : VSlot mX mY, R1TrapHiNoYpC3 X Y pX x j_hi z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inr j =>
      change j.val = j_hi at hz
      dsimp [vslotDist2, slotDist]; omega
    | inl i =>
      rcases hz with rfl | ⟨hi1, hi2, _⟩ <;> dsimp [vslotDist2, slotDist] <;> omega
  have hreach_jhi : Reach2 X Y dstar (.inr ⟨j_hi, hj_hi⟩) :=
    hinv.hreach (.inr ⟨j_hi, hj_hi⟩) (by
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl hwY.2
      · exact Or.inr (Or.inl hwY.2)
      · exact Or.inr (Or.inr (Or.inl hwY.2))
      · exact Or.inr (Or.inr (Or.inr hwY.2)))
  obtain ⟨v, w', hpath, he, hnw, _⟩ :=
    r1_reach2_exit_edge hreach_jhi (R1TrapHiNoYpC3 X Y pX x j_hi) hQ_gt rfl
  have hv := r1_edgePath_end hpath
  cases v with
  | inr j₀ =>
    have hj0_eq : j₀.val = j_hi := hv
    rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, q', hq'_pos, hfm', heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · have hj_eq : j₁.val = j_hi := by rw [← hj0_eq]; exact (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      have hmY_le := r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
        hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
        hq'_pos hfm' hnb
      omega
    · have hj_eq : j₂.val = j_hi := by rw [← hj0_eq]; exact (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      exact hnoY_hi q' hq'_pos (by omega) hfm'
    · cases h1
    · have hj_eq : j.val = j_hi := by rw [← hj0_eq]; exact (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hi_lt_x : i.val < x
      · exact r1_hno_k_c3_b1_open2_neg_cross hmy hj_hi hjlo_eq hj_rel hwY hp_gt hfmY hjlp
          hX_per hfc i.isLt hi_lt_x (by omega)
      · by_cases hi_eq_x : i.val = x
        · exact hnw (Or.inl hi_eq_x)
        · by_cases hi_pX : pX ≤ i.val
          · exact hnb (Or.inr (Or.inr ⟨_, r1_hno_k_c3_b1_open2_pos_pX hpX_le hpX_fm hall hj_hi hjlo_eq hj_rel
              hx_ge hwY hxj_lt hfc hi_pX i.isLt (by omega)⟩))
          · have hx_lt_i : x < i.val := by omega
            have hd_gt : dL < d := by rw [hbnd_dL]; omega
            by_cases hd_neg : d < 0
            · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd_gt hd_neg hfc
            · by_cases hd_le : d ≤ (x : Int)
              · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
                  (by omega) (by omega) hrel_x (Or.inr hw) hd_le)
              · exact hnw (Or.inr ⟨by omega, by omega, d, by omega, hfc, by omega⟩)
  | inl i₀ =>
    rcases hv with hi0_eq_x | ⟨hi0_ge, hi0_lt, d₁, hd1_gt, hfc₁, hi0_rel⟩
    · rcases he with ⟨ia, ib, q', hq'_pos, hfm', heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hq'_pos hfm' heq).1
        exact hne (by rw [← hi0_eq_x]; exact (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
      · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hq'_pos hfm' heq).2
        exact hne (by rw [← hi0_eq_x]; exact (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
      · cases h1
      · cases h1
      · have hi_eq : i.val = x := by rw [← hi0_eq_x]; exact (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
        subst h2
        rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
        · have hfm_q' := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hx_ge hx_pX
            (by omega) hfc hfcL j.isLt hj_hi (by rw [← hi_eq]; exact hrel) (by rw [hbnd_dL]; omega)
          let q' : Nat := Int.natAbs (d - dL)
          have hq'0 : 0 < q' := by dsimp [q']; omega
          have hmY_le := r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
            hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
            hq'0 hfm_q' hnb
          dsimp [q'] at hmY_le; rw [hbnd_dL] at hmY_le; have := j.isLt; omega
        · have hj_eq : j.val = j_hi := by rw [hbnd_dL] at hrel; omega
          exact hnw hj_eq
        · by_cases hd_neg : d < 0
          · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd_gt hd_neg hfc
          · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
              (by omega) (by omega) hrel_x (Or.inr hw) (by omega))
      · cases h1
    · rcases he with ⟨ia, ib, q', hq'_pos, hfm', heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hne := (r1_gap_no_fmX_edge hpX_min hi0_ge hi0_lt hq'_pos hfm' heq).1
        exact hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      · have hne := (r1_gap_no_fmX_edge hpX_min hi0_ge hi0_lt hq'_pos hfm' heq).2
        exact hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      · cases h1
      · cases h1
      · have hi_eq : i.val = i₀.val := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
        subst h2
        rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
        · have hfm_q' := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hi0_ge hi0_lt
            (by omega) hfc hfc₁ j.isLt hj_hi (by rw [← hi_eq]; exact hrel) hi0_rel
          let q' : Nat := Int.natAbs (d - d₁)
          have hq'0 : 0 < q' := by dsimp [q']; omega
          have hmY_le := r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
            hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
            hq'0 hfm_q' hnb
          dsimp [q'] at hmY_le; have := j.isLt; omega
        · have hfm_q' := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hi0_ge hi0_lt
            (by omega) hfc₁ hfcL hj_hi j.isLt hi0_rel (by rw [← hi_eq]; exact hrel)
          let q' : Nat := Int.natAbs (d₁ - d)
          have hq'0 : 0 < q' := by dsimp [q']; rw [hbnd_dL]; omega
          have hmY_le := r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
            hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
            hq'0 hfm_q' hnb
          dsimp [q'] at hmY_le; rw [hbnd_dL] at hmY_le; have := j.isLt; omega
        · by_cases hd_neg : d < 0
          · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd_gt hd_neg hfc
          · by_cases hd_le : d ≤ (x : Int)
            · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
                (by omega) (by omega) hrel_x (Or.inr hw) hd_le)
            · by_cases hdeq : d = d₁
              · exact hnw (show j.val = j_hi by omega)
              · have hfm_q' := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hi0_ge hi0_lt
                  hdeq hfc hfc₁ j.isLt hj_hi (by rw [← hi_eq]; exact hrel) hi0_rel
                let q' : Nat := Int.natAbs (d - d₁)
                have hq'0 : 0 < q' := by dsimp [q']; omega
                by_cases hd_lt1 : d < d₁
                · have hmY_le := r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
                    hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
                    hq'0 hfm_q' hnb
                  dsimp [q'] at hmY_le; have := j.isLt; omega
                · exact hnoY_hi q' hq'0 (by dsimp [q']; omega) hfm_q'
      · cases h1

private def R1QloAllC3 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (pX _step bound x j_lo _j_hi : Nat) (dL : Int) : VSlot mX mY → Prop
  | .inr j => j.val = j_lo ∨
      (x < j.val ∧ j.val < bound ∧
        (∀ t : Nat, (ht1 : j.val + t < mY) → (ht2 : j_lo + t < mY) →
          Y ⟨j.val + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) ∧
        (∀ s : Nat, s ≤ x → (hs1 : j.val - s < mY) → (hs2 : j_lo - s < mY) →
          Y ⟨j.val - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩))
  | .inl i => mX - pX ≤ i.val ∧ i.val < pX ∧
      ∃ (j₀ : Nat) (d : Int),
        (j₀ = j_lo ∨
          (x < j₀ ∧ j₀ < bound ∧
            (∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) →
              Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) ∧
            (∀ s : Nat, s ≤ x → (hs1 : j₀ - s < mY) → (hs2 : j_lo - s < mY) →
              Y ⟨j₀ - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩))) ∧
        (d = dL ∨ dL < d) ∧ FullMatchCross X Y d ∧ (i.val : Int) - d = (j₀ : Int)

private theorem r1_hno_k_c3_b1_QloAll_of_fwd {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {dL delta : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX) (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hx_lt : x < pX) (hstep_pos : 0 < step)
    (hdL_neg : dL < 0) (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hgap_dL : HitsGap mX mY pX dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = (j_lo : Int))
    (hmid_absurd : ∀ {j' : Nat}, j_lo < j' → j' < j_hi →
      (∀ t : Nat, (ht1 : j' + t < mY) → (ht2 : j_lo + t < mY) →
        Y ⟨j' + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) →
      (∀ s : Nat, s ≤ x → (hs1 : j' - s < mY) → (hs2 : j_lo - s < mY) →
        Y ⟨j' - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩) →
      False)
    (hfwd_past : ∀ (j₀ j' q₂ : Nat), (j₀ = j_lo ∨ (x < j₀ ∧ j₀ < bound)) →
      (∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
        Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) →
      (∀ s : Nat, s ≤ x → (hs1 : j₀ - s < mY) → (hs2 : j_lo - s < mY) →
        Y ⟨j₀ - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩) →
      FullMatch1 Y q₂ → j₀ + q₂ = j' → j_hi < j' → j' < mY → False)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False := by
  have hnoY : ¬ ∃ p : Nat, Blocks1 Y c p := fun ⟨p, hp⟩ => hnb (Or.inr (Or.inl ⟨p, hp⟩))
  have hnoCr : ∀ δ : Int, ¬ BlocksCross (r1X' pX X) Y c δ := fun δ hδ => hnb (Or.inr (Or.inr ⟨δ, hδ⟩))
  have hbound_pos : 0 < bound := by omega
  have hjlo_lt_shR : j_lo < mY - 1 - dstar :=
    r1_hno_k_c3_b1_jlo_lt_shR hinv.hmin hstep_pos hj_hi hjlo_eq hj_rel hbnd_dL hfcL
      hx_ge hx_lt hpX_le hmX' hmin_pref hwY.1
  have hQ_dist : ∀ z : VSlot mX mY, R1QloAllC3 X Y pX step bound x j_lo j_hi dL z →
      dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inl i =>
      rcases hz with ⟨hi1, hi2, _⟩
      dsimp [vslotDist2, slotDist]; omega
    | inr j =>
      rcases hz with hj_eq | hlo
      · dsimp [vslotDist2, slotDist]; omega
      · rcases hlo with ⟨hj_gt, hj_bnd, _⟩
        dsimp [vslotDist2, slotDist]; omega
  rcases hinv.hmin.1 with ⟨u₀, hu0_st, hu0_dist⟩
  have hnotQ_u0 : ¬ R1QloAllC3 X Y pX step bound x j_lo j_hi dL u₀ := fun hQ => by
    have := hQ_dist u₀ hQ
    omega
  have hQ_jlo : R1QloAllC3 X Y pX step bound x j_lo j_hi dL (.inr ⟨j_lo, by omega⟩) := Or.inl rfl
  have hsc := hinv.hsconn (.inr ⟨j_lo, by omega⟩) u₀ hwY.1 hu0_st
  obtain ⟨v, w', hpath, he, hnw, _, hw'_st⟩ :=
    r1_starConn_exit_edge hsc (R1QloAllC3 X Y pX step bound x j_lo j_hi dL) hQ_jlo hnotQ_u0
  have hv := r1_edgePath_end hpath
  have hj_trap : ∀ {j₀ : Nat},
      (j₀ = j_lo ∨
        (x < j₀ ∧ j₀ < bound ∧
          (∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) →
            Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) ∧
          (∀ s : Nat, s ≤ x → (hs1 : j₀ - s < mY) → (hs2 : j_lo - s < mY) →
            Y ⟨j₀ - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩))) →
      ∀ {j' q' : Nat} (hj'_mY : j' < mY), 0 < q' → FullMatch1 Y q' →
        (j' + q' = j₀ ∨ j₀ + q' = j') →
        R1QloAllC3 X Y pX step bound x j_lo j_hi dL (.inr ⟨j', hj'_mY⟩) := by
    intro j₀ hj0_ok j' q' hj'_mY hq'_pos hfm' hrel_j
    have hj0_gt_x : x < j₀ := by
      rcases hj0_ok with rfl | hlo
      · omega
      · exact hlo.1
    have hj0_mY : j₀ < mY := by
      rcases hj0_ok with rfl | hlo <;> omega
    have hj0_lt_hi : j₀ < j_hi := by
      rcases hj0_ok with rfl | hlo <;> omega
    have hj0_fwd_no3 : ∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) →
        Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩ := by
      rcases hj0_ok with rfl | hlo
      · intro t ht1 ht2; rfl
      · exact hlo.2.2.1
    have hj0_fwd : ∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
        Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩ :=
      fun t ht1 ht2 _ => hj0_fwd_no3 t ht1 ht2
    have hj0_back : ∀ s : Nat, s ≤ x → (hs1 : j₀ - s < mY) → (hs2 : j_lo - s < mY) →
        Y ⟨j₀ - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩ := by
      rcases hj0_ok with rfl | hlo
      · exact fun _ _ _ _ => rfl
      · exact hlo.2.2.2
    rcases hrel_j with hback_j | hfwd_j
    · by_cases hj'_lt_x : j' < x
      · exact absurd (r1_hno_k_c3_caseB_back_lt_x_absurd hall hj_hi hjlo_eq hj_rel hwY hnoY hfm' hq'_pos
          (by omega) hj0_lt_hi hj0_fwd hj0_back hback_j hj'_lt_x) False.elim
      · have hfwd_j'_no3 : ∀ t : Nat, (ht1 : j' + t < mY) → (ht2 : j_lo + t < mY) →
            Y ⟨j' + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩ := by
          intro t ht1 ht2
          have h1 := hfm' (j' + t) (by omega)
          have h2 := hj0_fwd_no3 t (by omega) ht2
          have hidx : (⟨j' + t + q', by omega⟩ : Fin mY) = ⟨j₀ + t, by omega⟩ :=
            Fin.ext (show j' + t + q' = j₀ + t by omega)
          rw [hidx] at h1
          exact h1.trans h2
        have hfwd_j'_hi : ∀ t : Nat, (ht1 : j' + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
            Y ⟨j' + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩ :=
          fun t ht1 ht2 _ => hfwd_j'_no3 t ht1 ht2
        have hback_j' : ∀ s : Nat, s ≤ x → (hs1 : j' - s < mY) → (hs2 : j_lo - s < mY) →
            Y ⟨j' - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩ := by
          intro s hs hs1 hs2
          have h1 := hfm' (j' - s) (by omega)
          have h2 := hj0_back s hs (by omega) hs2
          have hidx : (⟨j' - s + q', by omega⟩ : Fin mY) = ⟨j₀ - s, by omega⟩ :=
            Fin.ext (show j' - s + q' = j₀ - s by omega)
          rw [hidx] at h1
          exact h1.trans h2
        by_cases hj'_eq_x : j' = x
        · have hfwd_x : ∀ t : Nat, (ht1 : x + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
              Y ⟨x + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩ := by
            intro t ht1 ht2 _
            have hidx : (⟨x + t, ht1⟩ : Fin mY) = ⟨j' + t, by omega⟩ :=
              Fin.ext (show x + t = j' + t by omega)
            rw [hidx]; exact hfwd_j'_no3 t (by omega) ht2
          have hback_x : ∀ s : Nat, s ≤ x → (hs1 : x - s < mY) → (hs2 : j_lo - s < mY) →
              Y ⟨x - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩ := by
            intro s hs hs1 hs2
            have hidx : (⟨x - s, hs1⟩ : Fin mY) = ⟨j' - s, by omega⟩ :=
              Fin.ext (show x - s = j' - s by omega)
            rw [hidx]; exact hback_j' s hs (by omega) hs2
          exact absurd (r1_hno_k_c3_caseB_j_eq_x_absurd hall hj_hi hjlo_eq hj_rel hstep_pos hbound_pos hwY hnoY
            hfwd_x hback_x) False.elim
        · have hxb : x < j' := by omega
          by_cases hj'_lt_lo : j' < j_lo
          · have hj'_bnd : j' < bound :=
              r1_hno_k_c3_caseB_trap_lt_bound (by omega) hj_hi hjlo_eq hj_rel
                hbnd_dL hfcL hmin_pref hwY hj'_lt_lo ⟨by omega, by omega, hfwd_j'_no3, hback_j'⟩
            exact Or.inr ⟨hxb, hj'_bnd, hfwd_j'_no3, hback_j'⟩
          · by_cases hj'_eq_lo : j' = j_lo
            · exact Or.inl hj'_eq_lo
            · by_cases hj'_lt_hi : j' < j_hi
              · exact absurd (hmid_absurd (by omega) hj'_lt_hi hfwd_j'_no3 hback_j') False.elim
              · by_cases hj'_eq_hi : j' = j_hi
                · have h1 := hfm' j' (by omega)
                  have hidx1 : (⟨j' + q', by omega⟩ : Fin mY) = ⟨j₀, hj0_mY⟩ :=
                    Fin.ext (show j' + q' = j₀ by omega)
                  rw [hidx1] at h1
                  have h2 := hj0_fwd_no3 0 (by omega) (by omega)
                  have hidx2 : (⟨j₀ + 0, by omega⟩ : Fin mY) = ⟨j₀, hj0_mY⟩ := Fin.ext rfl
                  have hidx3 : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
                  rw [hidx2, hidx3] at h2
                  have hidx_hi : (⟨j', by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext hj'_eq_hi
                  rw [hidx_hi, hwY.2] at h1
                  have hbad := h1.trans (h2.trans hwY.1)
                  cases hbad
                · omega
    · have hfwd_j'_no3 : ∀ t : Nat, (ht1 : j' + t < mY) → (ht2 : j_lo + t < mY) →
          Y ⟨j' + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩ := by
        intro t ht1 ht2
        have h1 := hfm' (j₀ + t) (by omega)
        have h2 := hj0_fwd_no3 t (by omega) ht2
        have hidx : (⟨j₀ + t + q', by omega⟩ : Fin mY) = ⟨j' + t, ht1⟩ :=
          Fin.ext (show j₀ + t + q' = j' + t by omega)
        rw [hidx] at h1
        exact h1.symm.trans h2
      have hback_j' : ∀ s : Nat, s ≤ x → (hs1 : j' - s < mY) → (hs2 : j_lo - s < mY) →
          Y ⟨j' - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩ := by
        intro s hs hs1 hs2
        have h1 := hfm' (j₀ - s) (by omega)
        have h2 := hj0_back s hs (by omega) hs2
        have hidx : (⟨j₀ - s + q', by omega⟩ : Fin mY) = ⟨j' - s, hs1⟩ :=
          Fin.ext (show j₀ - s + q' = j' - s by omega)
        rw [hidx] at h1
        exact h1.symm.trans h2
      by_cases hj'_lt_lo : j' < j_lo
      · have hxj' : x < j' := by omega
        have hj'_bnd : j' < bound :=
          r1_hno_k_c3_caseB_trap_lt_bound (by omega) hj_hi hjlo_eq hj_rel
            hbnd_dL hfcL hmin_pref hwY hj'_lt_lo ⟨by omega, by omega, hfwd_j'_no3, hback_j'⟩
        exact Or.inr ⟨hxj', hj'_bnd, hfwd_j'_no3, hback_j'⟩
      · by_cases hj'_eq_lo : j' = j_lo
        · exact Or.inl hj'_eq_lo
        · by_cases hj'_lt_hi : j' < j_hi
          · exact absurd (hmid_absurd (by omega) hj'_lt_hi hfwd_j'_no3 hback_j') False.elim
          · by_cases hj'_eq_hi : j' = j_hi
            · exfalso
              have h1 := hfm' j₀ (by omega)
              have hidx1 : (⟨j₀ + q', by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
                Fin.ext (show j₀ + q' = j_hi by omega)
              rw [hidx1] at h1
              have h2 := hj0_fwd_no3 0 (by omega) (by omega)
              have hidx2 : (⟨j₀ + 0, by omega⟩ : Fin mY) = ⟨j₀, by omega⟩ := Fin.ext rfl
              have hidx3 : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
              rw [hidx2, hidx3] at h2
              have hbad : Y ⟨j_lo, by omega⟩ = Y ⟨j_hi, hj_hi⟩ := h2.symm.trans h1
              rw [hwY.1, hwY.2] at hbad
              cases hbad
            · have hj0_or : j₀ = j_lo ∨ (x < j₀ ∧ j₀ < bound) := by
                rcases hj0_ok with rfl | hlo
                · exact Or.inl rfl
                · exact Or.inr ⟨hlo.1, hlo.2.1⟩
              exact absurd (hfwd_past j₀ j' q' hj0_or hj0_fwd hj0_back hfm' hfwd_j (by omega) hj'_mY)
                False.elim
  rcases he with ⟨i₁, i₂, q', hq'_pos, hfm', hib, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, q', hq'_pos, hfm', hjb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, d, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hi_ge : mX - pX ≤ i₁.val := hv.1
    have hi_lt : i₁.val < pX := hv.2.1
    have hq'_ge : pX ≤ q' := Classical.byContradiction fun hlt => hpX_min q' hq'_pos (by omega) hfm'
    have := i₂.isLt; omega
  · have hi_ge : mX - pX ≤ i₂.val := hv.1
    have hi_lt : i₂.val < pX := hv.2.1
    have hq'_ge : pX ≤ q' := Classical.byContradiction fun hlt => hpX_min q' hq'_pos (by omega) hfm'
    omega
  · exact hnw (hj_trap hv j₂.isLt hq'_pos hfm' (Or.inr hjb.symm))
  · exact hnw (hj_trap hv j₁.isLt hq'_pos hfm' (Or.inl hjb.symm))
  · have hg1_i : mX - pX ≤ i.val := hv.1
    have hg2_i : i.val < pX := hv.2.1
    rcases hv.2.2 with ⟨j₀, d₁, hj0_ok, hd1_or, hfc1, hrel1⟩
    have hj0_mY : j₀ < mY := by
      rcases hj0_ok with rfl | hlo <;> omega
    have hj0_st : Y ⟨j₀, hj0_mY⟩ = .star := by
      rcases hj0_ok with rfl | hlo
      · exact hwY.1
      · have h0 := hlo.2.2.1 0 (by omega) (by omega)
        have hidx1 : (⟨j₀ + 0, by omega⟩ : Fin mY) = ⟨j₀, hj0_mY⟩ := Fin.ext rfl
        have hidx2 : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
        rw [hidx1, hidx2] at h0
        exact h0.trans hwY.1
    by_cases hdeq : d₁ = d
    · have hj_eq : j.val = j₀ := by omega
      exact hnw (by change j.val = j_lo ∨ _; rw [hj_eq]; exact hj0_ok)
    · by_cases hd_lt : d < dL
      · have hXi_st : X i = .star := (hfc1.2 i.val i.isLt j₀ hj0_mY hrel1).trans hj0_st
        exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
          hg1_i hg2_i i.isLt j.isLt (by omega) hXi_st hw'_st
      · by_cases hd_neg : d < 0
        · by_cases hd_eq : d = dL
          · have hd1_gt : dL < d₁ := by
              rcases hd1_or with rfl | hlt
              · exact absurd hd_eq.symm hdeq
              · exact hlt
            have hfmY := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hg1_i hg2_i
              (Ne.symm hdeq) hfc hfc1 j.isLt hj0_mY hrel hrel1
            exact hnw (hj_trap hj0_ok j.isLt (by omega) hfmY
              (Or.inr (by omega)))
          · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL (by omega) hd_neg hfc
        · by_cases hd_le : d ≤ (x : Int)
          · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
              (by omega) (by omega) hrel_x (Or.inr hw) hd_le)
          · have hfmY := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hg1_i hg2_i hdeq hfc1 hfc
              hj0_mY j.isLt hrel1 hrel
            by_cases hlt : d₁ < d
            · exact hnw (hj_trap hj0_ok j.isLt (by omega) hfmY
                (Or.inl (by omega)))
            · exact hnw (hj_trap hj0_ok j.isLt (by omega) hfmY
                (Or.inr (by omega)))
  · have hj_mY := j.isLt
    have hj_ge_x : x < j.val := by
      rcases hv with h | hlo
      · omega
      · exact hlo.1
    have hj_lt_hi : j.val < j_hi := by
      rcases hv with h | hlo <;> omega
    have hj_fwd : ∀ t : Nat, (ht1 : j.val + t < mY) → (ht2 : j_lo + t < mY) → (ht3 : j_hi + t < mY) →
        Y ⟨j.val + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩ := by
      rcases hv with h | hlo
      · intro t ht1 ht2 _; congr 1; exact Fin.ext (show j.val + t = j_lo + t by omega)
      · intro t ht1 ht2 _; exact hlo.2.2.1 t ht1 ht2
    have hj_back : ∀ s : Nat, s ≤ x → (hs1 : j.val - s < mY) → (hs2 : j_lo - s < mY) →
        Y ⟨j.val - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩ := by
      rcases hv with h | hlo
      · intro s _ hs1 hs2; congr 1; exact Fin.ext (show j.val - s = j_lo - s by omega)
      · exact hlo.2.2.2
    by_cases hi_lt : i.val < mX - pX
    · exact hnoCr _ (r1_hno_k_c3_caseB_lt_mXp hpX_le hall hj_hi hjlo_eq hj_rel hx_ge hwY hfc hi_lt
        hrel (by omega) hj_lt_hi hj_fwd hj_back)
    · by_cases hi_ge : pX ≤ i.val
      · exact hnoCr _ (r1_hno_k_c3_caseB_ge_pX hpX_le hpX_fm hall hj_hi hjlo_eq hj_rel hx_ge hwY hfc hi_ge
          i.isLt hrel (by omega) hj_lt_hi hj_fwd hj_back)
      · by_cases hd_lt : d < dL
        · have hYj_st : Y j = .star := by
            have h0 := hj_fwd 0 (by omega) (by omega) (by omega)
            have hidx1 : (⟨j.val + 0, by omega⟩ : Fin mY) = j := Fin.ext rfl
            have hidx2 : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
            rw [hidx1, hidx2] at h0
            exact h0.trans hwY.1
          exact r1_hno_k_gap_star_no_lt_dL hgap_uniq hsc_dL hdL_neg hgap_dL hd_lt hfc
            (by omega) (by omega) i.isLt j.isLt (by omega) hw'_st hYj_st
        · by_cases hd_eq : d = dL
          · exact hnw ⟨by omega, by omega, j.val, d, hv, Or.inl hd_eq, hfc, hrel⟩
          · by_cases hd_neg : d < 0
            · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL (by omega) hd_neg hfc
            · by_cases hd_le : d ≤ (x : Int)
              · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
                  (by omega) (by omega) hrel_x (Or.inr hw) hd_le)
              · exact hnw ⟨by omega, by omega, j.val, d, hv, Or.inr (by omega), hfc, hrel⟩

private theorem r1_hno_k_c3_b1_QloAll_step_le_x {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi : Nat} {dL delta : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX) (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hx_lt : x < pX) (hstep_pos : 0 < step) (hs_le_x : step ≤ x)
    (hdL_neg : dL < 0) (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hfcL : FullMatchCross X Y dL) (hsc_dL : StarCrossShift X Y dL) (hgap_dL : HitsGap mX mY pX dL)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = (j_lo : Int))
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    False :=
  have hmid_absurd : ∀ {j' : Nat}, j_lo < j' → j' < j_hi →
      (∀ t : Nat, (ht1 : j' + t < mY) → (ht2 : j_lo + t < mY) →
        Y ⟨j' + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩) →
      (∀ s : Nat, s ≤ x → (hs1 : j' - s < mY) → (hs2 : j_lo - s < mY) →
        Y ⟨j' - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩) →
      False := by
    intro j' hj'_gt hj'_lt hfwd' hback'
    let r : Nat := j' - j_lo
    let t : Nat := step - r
    have hr_pos : 0 < r := by dsimp [r]; omega
    have hr_lt : r < step := by dsimp [r]; omega
    have hr_le : r ≤ x := by omega
    have h1 := hback' r hr_le (by dsimp [r]; omega) (by dsimp [r]; omega)
    have hidx1 : (⟨j' - r, by dsimp [r]; omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hidx1, hwY.1] at h1
    have h2 := hfwd' t (by dsimp [t, r]; omega) (by dsimp [t, r]; omega)
    have hidx2 : (⟨j' + t, by dsimp [t, r]; omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp [t, r]; omega)
    rw [hidx2, hwY.2] at h2
    have hxp := hmin_pref (x - r) (by dsimp [r]; omega)
    have hidx_p : (⟨x - r + bound, by dsimp [r]; omega⟩ : Fin mY) = ⟨j_lo - r, by dsimp [r]; omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hidx_p] at hxp
    have hfc_r := hfcL.2 (x - r) (by dsimp [r]; omega) (j_lo + t) (by dsimp [t, r]; omega)
      (by rw [hbnd_dL]; dsimp [t, r]; omega)
    have hbad : (Sym.star : Sym q) = .col c := h1.trans (hxp.symm.trans (hfc_r.trans h2.symm))
    cases hbad
  r1_hno_k_c3_b1_QloAll_of_fwd hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hall hj_hi hjlo_eq
    hj_rel hx_ge hx_lt hstep_pos hdL_neg hbnd_dL hfcL hsc_dL hgap_dL hmin_pref hwY hbc hdel_neg hw hrel_x
    hmid_absurd
    (fun j₀ j' q₂ hj0_or hfwd hback hfm' hrel_j hj'_hi hj'_mY => by
      have hj0_gt : x < j₀ := by rcases hj0_or with rfl | hlo <;> omega
      have hj0_hi : j₀ < j_hi := by rcases hj0_or with rfl | hlo <;> omega
      exact r1_hno_k_c3_b1_fwd_past_jlo_step_le_x hgap_uniq hstep_pos hs_le_x hall hj_hi hjlo_eq hj_rel
        hx_ge hx_lt hpX_le hdL_neg hbnd_dL hfcL hsc_dL hgap_dL hmin_pref hwY hj0_gt hj0_hi hfwd hback
        hfm' hrel_j hj'_hi hj'_mY hnb) hnb

private theorem r1_hno_k_c3_b1_open2_two_step_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo j_hi p : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hbound_le : bound ≤ j_lo) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (h2s : p = 2 * step) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY) :
    Blocks2 (r1X' pX X) Y c := by
  refine Or.inr (Or.inl ⟨step, hs_pos, by omega, ?_, ⟨j_lo, by omega, ?_⟩⟩)
  · intro k hk
    have hstrong : ∀ (d k' : Nat), d = bound - k' → ∀ hk' : k' + step < mY,
        R1BlockPair (Y ⟨k', by omega⟩) (Y ⟨k' + step, hk'⟩) c := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro k' hd hk'
        by_cases hbk : bound ≤ k'
        · exact hall k' hbk hk'
        · have hk_lt : k' < bound := by omega
          have hk2s : k' + p < mY := by omega
          have heq_k := hfmY k' hk2s
          have hidx_kp : (⟨k' + p, hk2s⟩ : Fin mY) = ⟨k' + 2 * step, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx_kp] at heq_k
          by_cases hbk1 : bound ≤ k' + step
          · have hpair := hall (k' + step) hbk1 (by omega)
            have hidx_k2s : (⟨(k' + step) + step, by omega⟩ : Fin mY) = ⟨k' + 2 * step, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx_k2s, ← heq_k] at hpair
            rcases hpair with ⟨h1, h2, hrel⟩
            refine ⟨h2, h1, ?_⟩
            rcases hrel with h | ⟨h, h'⟩ | ⟨h, h'⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨h', h⟩)
            · exact Or.inr (Or.inl ⟨h', h⟩)
          · have hk1_lt : k' + step < bound := by omega
            have hk3s : (k' + 2 * step) + step < mY := by omega
            have hstep2 := ih (bound - (k' + 2 * step)) (by omega) (k' + 2 * step) rfl hk3s
            have hk_p : k' + step + p < mY := by omega
            have heq_ks := hfmY (k' + step) hk_p
            have hidx_ksp : (⟨k' + step + p, hk_p⟩ : Fin mY) = ⟨k' + 2 * step + step, hk3s⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx_ksp] at heq_ks
            rw [heq_k, heq_ks]
            exact hstep2
    exact hstrong (bound - k) k rfl hk
  · have hidx_hi : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx_hi]
    exact hwY

private theorem r1_hno_k_c3_b1_open2_sub_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound j_lo j_hi p q' : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp_gt : step < p) (hfmY : FullMatch1 Y p) (hjlp : j_lo + p < mY)
    (hq_bnd : bound + step ≤ q') (hq_hi : q' ≤ j_hi) (hq_fm : FullMatch1 Y q') :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := p + q' - step
  have hs0 : 0 < s := by dsimp [s]; omega
  have hsmY : s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs0, hsmY, ?_, ⟨j_hi - q', by dsimp [s]; omega, ?_⟩⟩)
  · intro k hk
    have hks : k + s = (k + q' - step) + p := by dsimp [s]; omega
    have hkq_lt : k + q' < mY := by dsimp [s] at hk; omega
    have heq1 := hfmY (k + q' - step) (by omega)
    have hidx1 : (⟨k + q' - step + p, by omega⟩ : Fin mY) = ⟨k + s, hk⟩ := Fin.ext hks.symm
    rw [hidx1] at heq1
    have heq2 := hq_fm k hkq_lt
    have hpair := hall (k + q' - step) (by omega) (by omega)
    have hidx2 : (⟨k + q' - step + step, by omega⟩ : Fin mY) = ⟨k + q', hkq_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2, ← heq2, heq1] at hpair
    rcases hpair with ⟨h1, h2, hrel⟩
    refine ⟨h2, h1, ?_⟩
    rcases hrel with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h', h⟩)
    · exact Or.inr (Or.inl ⟨h', h⟩)
  · have hkw1 : (j_hi - q') + q' = j_hi := by omega
    have hkw2 : (j_hi - q') + s = j_lo + p := by dsimp [s]; omega
    have h1 := hq_fm (j_hi - q') (by omega)
    have hidx1 : (⟨(j_hi - q') + q', by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext hkw1
    rw [hidx1] at h1
    have h2 := hfmY j_lo hjlp
    have hidx2 : (⟨(j_hi - q') + s, by omega⟩ : Fin mY) = ⟨j_lo + p, hjlp⟩ := Fin.ext hkw2
    rw [hidx2, h1, ← h2]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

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

private theorem r1_y_diff_of_periods_L {mY q : Nat} {Y : PWord mY q} {q₀ q₁ : Nat}
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁) (hlt : q₀ < q₁)
    (u k : Nat) (huk : u + k * (q₁ - q₀) + q₀ < mY) :
    Y ⟨u, by omega⟩ = Y ⟨u + k * (q₁ - q₀), by omega⟩ := by
  induction k generalizing u with
  | zero => exact congrArg Y (Fin.ext (by dsimp; omega))
  | succ k ih =>
    have hmul : (k + 1) * (q₁ - q₀) = (q₁ - q₀) + k * (q₁ - q₀) := by rw [Nat.succ_mul]; omega
    have h1 := hq1 u (by omega)
    have h2 := hq0 (u + (q₁ - q₀)) (by omega)
    have hidx : (⟨u + (q₁ - q₀) + q₀, by omega⟩ : Fin mY) = ⟨u + q₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    have hstep := h1.trans h2.symm
    have h3 := ih (u + (q₁ - q₀)) (by omega)
    have hidx2 : (⟨u + (q₁ - q₀) + k * (q₁ - q₀), by omega⟩ : Fin mY) =
        ⟨u + (k + 1) * (q₁ - q₀), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact hstep.trans (h3.trans (congrArg Y hidx2))

private inductive R1YSim (mY bound step q₀ q₁ : Nat) : Nat → Nat → Prop
  | refl {a : Nat} (ha : a < mY) : R1YSim mY bound step q₀ q₁ a a
  | symm {a b : Nat} : R1YSim mY bound step q₀ q₁ a b → R1YSim mY bound step q₀ q₁ b a
  | trans {a b c : Nat} : R1YSim mY bound step q₀ q₁ a b → R1YSim mY bound step q₀ q₁ b c →
      R1YSim mY bound step q₀ q₁ a c
  | q0 {k : Nat} (hk : k + q₀ < mY) : R1YSim mY bound step q₀ q₁ k (k + q₀)
  | q1 {k : Nat} (hk : k + q₁ < mY) : R1YSim mY bound step q₀ q₁ k (k + q₁)
  | hall {k : Nat} (hbk : bound ≤ k) (hk : k + step < mY) :
      R1YSim mY bound step q₀ q₁ k (k + step)

private theorem r1YSim_lt {mY bound step q₀ q₁ a b : Nat}
    (h : R1YSim mY bound step q₀ q₁ a b) : a < mY ∧ b < mY := by
  induction h with
  | refl ha => exact ⟨ha, ha⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | q0 hk => exact ⟨by omega, hk⟩
  | q1 hk => exact ⟨by omega, hk⟩
  | hall _ hk => exact ⟨by omega, hk⟩

private theorem r1YSim_sound {mY q : Nat} {Y : PWord mY q} {c : Fin q}
    {bound step q₀ q₁ : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    {a b : Nat} (h : R1YSim mY bound step q₀ q₁ a b) :
    ∀ ha : a < mY, ∀ hb : b < mY, R1BlockPair (Y ⟨a, ha⟩) (Y ⟨b, hb⟩) c := by
  induction h with
  | refl ha =>
    intro ha' hb'
    have hidx : (⟨_, hb'⟩ : Fin mY) = ⟨_, ha'⟩ := Fin.ext rfl
    rw [hidx]
    exact ⟨hnqY _, hnqY _, Or.inl rfl⟩
  | symm _ ih =>
    intro ha hb
    exact r1BlockPair_symm (ih hb ha)
  | @trans x y z hxy hyz ih1 ih2 =>
    intro hx hz
    have hy : y < mY := (r1YSim_lt hxy).2
    exact r1_blockPair_trans (ih1 hx hy) (ih2 hy hz)
  | @q0 k hk =>
    intro ha hb
    have heq := hq0 k hk
    have h1 : Y ⟨k, ha⟩ = Y ⟨k + q₀, hb⟩ := heq
    rw [h1]
    exact ⟨hnqY _, hnqY _, Or.inl rfl⟩
  | @q1 k hk =>
    intro ha hb
    have heq := hq1 k hk
    have h1 : Y ⟨k, ha⟩ = Y ⟨k + q₁, hb⟩ := heq
    rw [h1]
    exact ⟨hnqY _, hnqY _, Or.inl rfl⟩
  | @hall k hbk hk =>
    intro ha hb
    exact hall k hbk hk

private theorem r1YSim_all_star_c_blocks1 {mY q : Nat} {Y : PWord mY q} {c : Fin q}
    {bound step q₀ q₁ j_lo j_hi : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_lo : j_lo < j_hi) (hj_hi : j_hi < mY)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hreach : ∀ j : Nat, j < mY → R1YSim mY bound step q₀ q₁ j_lo j) :
    ∃ p : Nat, Blocks1 Y c p := by
  have hall_sc : ∀ j : Fin mY, Y j = .star ∨ Y j = .col c := by
    intro j
    have hbp := r1YSim_sound hnqY hq0 hq1 hall (hreach j.val j.isLt) (by omega) j.isLt
    have hidx : (⟨j.val, j.isLt⟩ : Fin mY) = j := Fin.ext rfl
    rw [hidx] at hbp
    rcases hwY with ⟨hlo, _⟩ | ⟨hlo, _⟩
    · rw [hlo] at hbp
      rcases hbp.2.2 with heq | ⟨_, hc⟩ | ⟨hbad, _⟩
      · exact Or.inl heq.symm
      · exact Or.inr hc
      · cases hbad
    · rw [hlo] at hbp
      rcases hbp.2.2 with heq | ⟨hbad, _⟩ | ⟨_, hs⟩
      · exact Or.inr heq.symm
      · cases hbad
      · exact Or.inl hs
  rcases hwY with hw1 | ⟨hlo, hhi⟩
  · exact r1_hno_k_c3_b1_all_star_c_blocks1 hj_lo hj_hi hw1 hall_sc
  · have ⟨k, hk, hdiff⟩ : ∃ (k : Nat) (hk : k + 1 < mY), Y ⟨k, by omega⟩ ≠ Y ⟨k + 1, hk⟩ := by
      refine Classical.byContradiction fun hno => ?_
      have hconst : ∀ (t : Nat) (ht : j_lo + t < mY), Y ⟨j_lo + t, ht⟩ = Y ⟨j_lo, by omega⟩ := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          have h1 := ih (by omega)
          have h2 : Y ⟨j_lo + t, by omega⟩ = Y ⟨j_lo + t + 1, ht⟩ :=
            Classical.byContradiction fun hne => hno ⟨j_lo + t, ht, hne⟩
          exact h2.symm.trans h1
      have hbad := hconst (j_hi - j_lo) (by omega)
      have hidx : (⟨j_lo + (j_hi - j_lo), by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hhi, hlo] at hbad
      cases hbad
    refine ⟨1, by omega, by omega, ?_, ⟨k, hk, ?_⟩⟩
    · intro j hj
      refine ⟨hnqY _, hnqY _, ?_⟩
      rcases hall_sc ⟨j, by omega⟩ with hj_st | hj_c <;>
        rcases hall_sc ⟨j + 1, hj⟩ with h1_st | h1_c
      · exact Or.inl (hj_st.trans h1_st.symm)
      · exact Or.inr (Or.inl ⟨hj_st, h1_c⟩)
      · exact Or.inr (Or.inr ⟨hj_c, h1_st⟩)
      · exact Or.inl (hj_c.trans h1_c.symm)
    · rcases hall_sc ⟨k, by omega⟩ with hk_st | hk_c <;>
        rcases hall_sc ⟨k + 1, hk⟩ with h1_st | h1_c
      · exact absurd (hk_st.trans h1_st.symm) hdiff
      · exact Or.inl ⟨hk_st, h1_c⟩
      · exact Or.inr ⟨hk_c, h1_st⟩
      · exact absurd (hk_c.trans h1_c.symm) hdiff

private theorem r1_hno_k_c3_open2_exitA_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound x j_lo j_hi p₁ q₀ k : Nat}
    (hs_pos : 0 < step) (hbnd_pos : 1 ≤ bound)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp1_gt : step < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hq0_fm : FullMatch1 Y q₀) (_hk1 : 1 ≤ k) (hk_le : k * q₀ ≤ j_hi)
    (hk_exit : j_hi - k * q₀ ≤ x) :
    Blocks2 (r1X' pX X) Y c := by
  have hbnd_le : bound + step ≤ k * q₀ := by omega
  let s : Nat := k * q₀ - step + p₁
  have hs_pos' : 0 < s := by dsimp [s]; omega
  have hs_mY : (j_hi - k * q₀) + s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', by omega, ?_, ⟨j_hi - k * q₀, hs_mY, ?_⟩⟩)
  · intro a ha
    have ha_kq : a + k * q₀ < mY := by dsimp [s] at ha; omega
    have h1 := r1_fullMatch1_add_mul hq0_fm k a ha_kq
    have h2 := hall (a + k * q₀ - step) (by omega) (by omega)
    have hidx2 : (⟨a + k * q₀ - step + step, by omega⟩ : Fin mY) = ⟨a + k * q₀, ha_kq⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h2
    have h3 := hp1_fm (a + k * q₀ - step) (by dsimp [s] at ha; omega)
    have hidx3 : (⟨a + k * q₀ - step + p₁, by dsimp [s] at ha; omega⟩ : Fin mY) = ⟨a + s, ha⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx3] at h3
    change R1BlockPair (Y ⟨a, by omega⟩) (Y ⟨a + s, ha⟩) c
    rw [h1, ← h3]
    exact r1BlockPair_symm h2
  · have h1 := r1_fullMatch1_add_mul hq0_fm k (j_hi - k * q₀) (by omega)
    have hidx1 : (⟨j_hi - k * q₀ + k * q₀, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hp1_fm j_lo hjlp
    have hidx2 : (⟨j_hi - k * q₀ + s, hs_mY⟩ : Fin mY) = ⟨j_lo + p₁, hjlp⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx2, h1, ← h2]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

private theorem r1_hno_k_c3_open2_q1pstep_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound j_lo j_hi q₀ q₁ : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_lt : q₀ < q₁) (hq0_fm : FullMatch1 Y q₀) (hq1_fm : FullMatch1 Y q₁)
    (hbnd_q0 : bound ≤ q₀) (hq0_jlo : q₀ ≤ j_lo) (hjhi_lt : j_hi - q₀ + q₁ < mY) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := q₁ + step
  have hs_pos' : 0 < s := by dsimp [s]; omega
  have hw_mY : (j_lo - q₀) + s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', by omega, ?_, ⟨j_lo - q₀, hw_mY, ?_⟩⟩)
  · intro k hk
    have hk_q0 : k + q₀ < mY := by dsimp [s] at hk; omega
    have h1 := hq0_fm k hk_q0
    have h2 := hall (k + q₀) (by omega) (by dsimp [s] at hk; omega)
    have h3 := hq0_fm (k + step) (by dsimp [s] at hk; omega)
    have hidx3 : (⟨k + step + q₀, by dsimp [s] at hk; omega⟩ : Fin mY) = ⟨k + q₀ + step, by dsimp [s] at hk; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx3] at h3
    have h4 := hq1_fm (k + step) (by dsimp [s] at hk; omega)
    have hidx4 : (⟨k + step + q₁, by dsimp [s] at hk; omega⟩ : Fin mY) = ⟨k + s, hk⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx4] at h4
    change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s, hk⟩) c
    rw [h1, ← h4, h3]
    exact h2
  · have h1 := hq0_fm (j_lo - q₀) (by omega)
    have hidx1 : (⟨j_lo - q₀ + q₀, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hq0_fm (j_hi - q₀) (by omega)
    have hidx2 : (⟨j_hi - q₀ + q₀, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h2
    have h3 := hq1_fm (j_hi - q₀) hjhi_lt
    have hidx3 : (⟨j_hi - q₀ + q₁, hjhi_lt⟩ : Fin mY) = ⟨j_lo - q₀ + s, hw_mY⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx3] at h3
    rw [h1, ← h3, h2]
    exact hwY

private theorem r1_hno_k_c3_open2_2d_step_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound j_lo j_hi q₀ q₁ : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_lt : q₀ < q₁) (hq0_fm : FullMatch1 Y q₀) (hq1_fm : FullMatch1 Y q₁)
    (hd_bnd : bound ≤ q₁ - q₀) (hq_step : 2 * q₀ < q₁ + step)
    (hjlo_ge : q₁ ≤ j_lo + q₀) (hjhi_lt : j_hi - q₀ + q₁ < mY) :
    Blocks2 (r1X' pX X) Y c := by
  let d : Nat := q₁ - q₀
  let s : Nat := 2 * d + step
  have hs_pos' : 0 < s := by dsimp [s, d]; omega
  have hw_mY : (j_lo + q₀ - q₁) + s < mY := by dsimp [s, d]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', by omega, ?_, ⟨j_lo + q₀ - q₁, hw_mY, ?_⟩⟩)
  · intro k hk
    have hk_q1 : k + q₁ < mY := by dsimp [s, d] at hk; omega
    have h1 := hq1_fm k hk_q1
    have hk_d_q0 : k + d + q₀ = k + q₁ := by dsimp [d]; omega
    have h2 := hq0_fm (k + d) (by dsimp [d]; omega)
    have hidx2 : (⟨k + d + q₀, by dsimp [d]; omega⟩ : Fin mY) = ⟨k + q₁, hk_q1⟩ :=
      Fin.ext hk_d_q0
    rw [hidx2] at h2
    have h3 := hall (k + d) (by dsimp [d]; omega) (by dsimp [s, d] at hk; omega)
    have h4 := hq0_fm (k + d + step - q₀) (by dsimp [s, d] at hk; omega)
    have hidx4 : (⟨k + d + step - q₀ + q₀, by dsimp [s, d] at hk; omega⟩ : Fin mY) =
        ⟨k + d + step, by dsimp [s, d] at hk; omega⟩ :=
      Fin.ext (by dsimp [d]; omega)
    rw [hidx4] at h4
    have h5 := hq1_fm (k + d + step - q₀) (by dsimp [s, d] at hk; omega)
    have hidx5 : (⟨k + d + step - q₀ + q₁, by dsimp [s, d] at hk; omega⟩ : Fin mY) = ⟨k + s, hk⟩ :=
      Fin.ext (by dsimp [s, d]; omega)
    rw [hidx5] at h5
    change R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + s, hk⟩) c
    rw [h1, ← h2, ← h5, h4]
    exact h3
  · have h1 := hq1_fm (j_lo + q₀ - q₁) (by omega)
    have hidx1 : (⟨j_lo + q₀ - q₁ + q₁, by omega⟩ : Fin mY) = ⟨j_lo + q₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hq0_fm j_lo (by omega)
    have h3 := hq0_fm (j_hi - q₀) (by omega)
    have hidx3 : (⟨j_hi - q₀ + q₀, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx3] at h3
    have h4 := hq1_fm (j_hi - q₀) hjhi_lt
    have hidx4 : (⟨j_hi - q₀ + q₁, hjhi_lt⟩ : Fin mY) = ⟨j_lo + q₀ - q₁ + s, hw_mY⟩ :=
      Fin.ext (by dsimp [s, d]; omega)
    rw [hidx4] at h4
    rw [h1, ← h2, ← h4, h3]
    exact hwY

private theorem r1_hno_k_c3_C1_exitA_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound x j₀ j_lo j_hi jp q₀ k m : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_j0 : x < j₀) (hj0_bnd : j₀ < bound)
    (hfwd : ∀ t : Nat, (ht1 : j₀ + t < mY) → (ht2 : j_lo + t < mY) →
      Y ⟨j₀ + t, ht1⟩ = Y ⟨j_lo + t, ht2⟩)
    (hback : ∀ s : Nat, s ≤ x → (hs1 : j₀ - s < mY) → (hs2 : j_lo - s < mY) →
      Y ⟨j₀ - s, hs1⟩ = Y ⟨j_lo - s, hs2⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_fm : FullMatch1 Y q₀) (_hk1 : 1 ≤ k) (hjp_lt : jp < mY) (hjp_gt : j_hi < jp)
    (hjp_eq : j₀ + k * q₀ = jp)
    (_hm1 : 1 ≤ m) (hm_le : m * q₀ ≤ j_hi) (hm_exit : j_hi - m * q₀ ≤ x) :
    Blocks2 (r1X' pX X) Y c := by
  have hmq_ge : bound + step ≤ m * q₀ := by omega
  let s : Nat := jp - j_hi + m * q₀
  have hs_pos' : 0 < s := by dsimp [s]; omega
  have hw_mY : (j_hi - m * q₀) + s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', by omega, ?_, ⟨j_hi - m * q₀, hw_mY, ?_⟩⟩)
  · intro u hu
    have hu_mq : u + m * q₀ < mY := by dsimp [s] at hu; omega
    have h1 := r1_fullMatch1_add_mul hq0_fm m u hu_mq
    have h2 := hall (u + m * q₀ - step) (by omega) (by omega)
    have hidx2 : (⟨u + m * q₀ - step + step, by omega⟩ : Fin mY) = ⟨u + m * q₀, hu_mq⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h2
    let v : Nat := (u + m * q₀ - step) + j₀ - j_lo
    have hv_rel : v + j_lo = (u + m * q₀ - step) + j₀ := by dsimp [v]; omega
    have hv_eq : Y ⟨v, by dsimp [v]; omega⟩ = Y ⟨u + m * q₀ - step, by omega⟩ := by
      by_cases hle : j_lo ≤ u + m * q₀ - step
      · let t : Nat := u + m * q₀ - step - j_lo
        have ht := hfwd t (by dsimp [t, v]; omega) (by dsimp [t]; omega)
        have hidx_a : (⟨j₀ + t, by dsimp [t, v]; omega⟩ : Fin mY) = ⟨v, by dsimp [v]; omega⟩ :=
          Fin.ext (by dsimp [t, v]; omega)
        have hidx_b : (⟨j_lo + t, by dsimp [t]; omega⟩ : Fin mY) = ⟨u + m * q₀ - step, by omega⟩ :=
          Fin.ext (by dsimp [t]; omega)
        rwa [hidx_a, hidx_b] at ht
      · let s' : Nat := j_lo - (u + m * q₀ - step)
        have hs'_le : s' ≤ x := by dsimp [s']; omega
        have hb := hback s' hs'_le (by dsimp [s', v]; omega) (by dsimp [s']; omega)
        have hidx_a : (⟨j₀ - s', by dsimp [s', v]; omega⟩ : Fin mY) = ⟨v, by dsimp [v]; omega⟩ :=
          Fin.ext (by dsimp [s', v]; omega)
        have hidx_b : (⟨j_lo - s', by dsimp [s']; omega⟩ : Fin mY) = ⟨u + m * q₀ - step, by omega⟩ :=
          Fin.ext (by dsimp [s']; omega)
        rwa [hidx_a, hidx_b] at hb
    have hvk_eq : v + k * q₀ = u + s := by dsimp [s] at *; omega
    have h3 := r1_fullMatch1_add_mul hq0_fm k v (by rw [hvk_eq]; exact hu)
    have hidx3 : (⟨v + k * q₀, by rw [hvk_eq]; exact hu⟩ : Fin mY) = ⟨u + s, hu⟩ :=
      Fin.ext hvk_eq
    rw [hidx3] at h3
    change R1BlockPair (Y ⟨u, by omega⟩) (Y ⟨u + s, hu⟩) c
    rw [h1, ← h3, hv_eq]
    exact r1BlockPair_symm h2
  · have h1 := r1_fullMatch1_add_mul hq0_fm m (j_hi - m * q₀) (by omega)
    have hidx1 : (⟨j_hi - m * q₀ + m * q₀, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := r1_fullMatch1_add_mul hq0_fm k j₀ (by omega)
    have hidx2 : (⟨j₀ + k * q₀, by omega⟩ : Fin mY) = ⟨jp, hjp_lt⟩ := Fin.ext hjp_eq
    rw [hidx2] at h2
    have h3 := hfwd 0 (by omega) (by omega)
    have hidx_j0 : (⟨j₀ + 0, by omega⟩ : Fin mY) = ⟨j₀, by omega⟩ := Fin.ext rfl
    have hidx_jlo : (⟨j_lo + 0, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ := Fin.ext rfl
    rw [hidx_j0, hidx_jlo] at h3
    have hidx_jp : (⟨j_hi - m * q₀ + s, hw_mY⟩ : Fin mY) = ⟨jp, hjp_lt⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx_jp, h1, ← h2, h3]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

private theorem r1_hno_k_c3_b1_open2_pos_pX_of_match {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi j i : Nat} {d : Int}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY,
      R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hx_ge : mX - pX ≤ x) (hx_j : x < j)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hxj_lt : j_hi + (mX - pX) < mY) (hj_mXp : j + (mX - pX) < mY)
    (hfwd_mXp : ∀ t : Nat, t < mX - pX → ∀ (h1 : j + t < mY) (h2 : j_hi + t < mY),
      Y ⟨j + t, h1⟩ = Y ⟨j_hi + t, h2⟩)
    (hback_x : ∀ s : Nat, s ≤ x → ∀ (h1 : j - s < mY) (h2 : j_hi - s < mY),
      Y ⟨j - s, h1⟩ = Y ⟨j_hi - s, h2⟩)
    (hfc : FullMatchCross X Y d) (hi_ge : pX ≤ i) (hi_mX : i < mX)
    (hrel : (i : Int) - d = (j : Int)) :
    BlocksCross (r1X' pX X) Y c (((i - pX : Nat) : Int) - (j_lo : Int)) := by
  let i₀ : Nat := i - pX
  let δ : Int := (i₀ : Int) - (j_lo : Int)
  refine ⟨?_, ?_⟩
  · intro i' hi' y hy hrel'
    by_cases hi'0 : i' < i₀
    · let s : Nat := i₀ - i'
      have hs_le : s ≤ x := by dsimp [s, i₀]; omega
      have h1 := hpX_fm i' (by dsimp [i₀] at hi'0; omega)
      have h2 := hfc.2 (i' + pX) (by dsimp [i₀] at hi'0; omega) (j - s) (by dsimp [s]; omega)
        (by dsimp [s, i₀]; omega)
      have h2b := hback_x s hs_le (by dsimp [s]; omega) (by dsimp [s]; omega)
      have h3 := hall (j_lo - s) (by dsimp [s]; omega) (by dsimp [s]; omega)
      have hidx : (⟨j_lo - s, by dsimp [s]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [s, δ] at *; omega)
      have hidx2 : (⟨j_lo - s + step, by dsimp [s]; omega⟩ : Fin mY) = ⟨j_hi - s, by dsimp [s]; omega⟩ :=
        Fin.ext (by dsimp [s]; omega)
      rw [hidx, hidx2] at h3
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_hi - s, by dsimp [s]; omega⟩ := h1.trans (h2.trans h2b)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h3
    · let t : Nat := i' - i₀
      have ht_lt : t < mX - pX := by dsimp [t, i₀]; omega
      have h1 := hpX_fm i' (by omega)
      have h2 := hfc.2 (i' + pX) (by omega) (j + t) (by dsimp [t]; omega)
        (by dsimp [t, i₀]; omega)
      have h2b := hfwd_mXp t ht_lt (by dsimp [t]; omega) (by dsimp [t]; omega)
      have h3 := hall (j_lo + t) (by omega) (by dsimp [t]; omega)
      have hidx : (⟨j_lo + t, by dsimp [t]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext (by dsimp [t, δ] at *; omega)
      have hidx2 : (⟨j_lo + t + step, by dsimp [t]; omega⟩ : Fin mY) = ⟨j_hi + t, by dsimp [t]; omega⟩ :=
        Fin.ext (by dsimp [t]; omega)
      rw [hidx, hidx2] at h3
      have hX_eq : (r1X' pX X) ⟨i', hi'⟩ = Y ⟨j_hi + t, by dsimp [t]; omega⟩ := h1.trans (h2.trans h2b)
      change R1BlockPair ((r1X' pX X) ⟨i', hi'⟩) (Y ⟨y, hy⟩) c
      rw [hX_eq]
      exact r1BlockPair_symm h3
  · refine ⟨i₀, by dsimp [i₀]; omega, j_lo, by omega, by change (i₀ : Int) - ((i₀ : Int) - j_lo) = j_lo; omega,
      Or.inr ⟨?_, hwY.1⟩⟩
    have h1 := hpX_fm i₀ (by dsimp [i₀]; omega)
    have hidx : (⟨i₀ + pX, by dsimp [i₀]; omega⟩ : Fin mX) = ⟨i, hi_mX⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hidx] at h1
    have h2 := hfc.2 i hi_mX j (by omega) hrel
    have h2b := hfwd_mXp 0 (by omega) (by omega) hj_hi
    have hidx_j : (⟨j + 0, by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext rfl
    have hidx_hi : (⟨j_hi + 0, hj_hi⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext rfl
    rw [hidx_j, hidx_hi] at h2b
    exact h1.trans (h2.trans (h2b.trans hwY.2))

private def R1OrbHiDivC3 {mX mY q : Nat} (_X : PWord mX q) (_Y : PWord mY q)
    (pX x j_hi q₀ : Nat) (dL : Int) : VSlot mX mY → Prop
  | .inr j => ∃ k : Nat, j.val + k * q₀ = j_hi ∧ x < j.val
  | .inl i => i.val = x ∨
      (x < i.val ∧ i.val < pX ∧
        ∃ (j₀ : Nat) (d : Int), (∃ k : Nat, j₀ + k * q₀ = j_hi ∧ x < j₀) ∧
          dL < d ∧ FullMatchCross _X _Y d ∧ (i.val : Int) - d = (j₀ : Int))

private theorem r1_hno_k_c3_b1_open2_orb_hi_exits {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p₁ q₀ : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ q' : Nat, 0 < q' → q' < pX → ¬ FullMatch1 X q')
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hs_pos : 0 < step) (hbnd_pos : 1 ≤ bound)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = (j_lo : Int))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp1_gt : step < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hq0_pos : 0 < q₀) (hq0_fm : FullMatch1 Y q₀)
    (hq0_min : ∀ q' : Nat, 0 < q' → q' < q₀ → ¬ FullMatch1 Y q')
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    ∃ (j_w k q' : Nat),
      x < j_w ∧ j_w + k * q₀ = j_hi ∧ 0 < q' ∧ q' < mY ∧ FullMatch1 Y q' ∧ ¬ (q₀ ∣ q') ∧
        ((1 ≤ k ∧ j_w + q' < mY) ∨ (k = 0 ∧ q' ≤ j_hi)) := by
  have hno_c6 : ¬ (∃ m : Nat, 1 ≤ m ∧ m * (p₁ - step) ≤ x ∧ x - m * (p₁ - step) < mX - pX) :=
    fun hm_ex => hnb (r1_hno_k_fmY_safe_c3 hs_pos (fun jj => hinv.hnq (.inr jj)) hall
      hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
      (by omega) hp1_fm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1_gt, hjlp, hm_ex⟩)))))))
  obtain ⟨hmXp_lt, hxj_lt, hjhi_lt_shR, hX_per, _hX_st⟩ :=
    r1_hno_k_c3_b1_open2_bounds hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL hx_ge hmX' hmin_pref hwY.1
      hp1_gt hp1_fm hjlp hno_c6
  have hmY_le_q0 : mY ≤ j_hi + q₀ :=
    r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
      hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
      hq0_pos hq0_fm hnb
  have hQ_gt : ∀ z : VSlot mX mY, R1OrbHiDivC3 X Y pX x j_hi q₀ dL z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inr j =>
      rcases hz with ⟨k, hjk, hjx⟩
      have hj_le : j.val ≤ j_hi := by omega
      dsimp [vslotDist2, slotDist]; omega
    | inl i =>
      rcases hz with rfl | ⟨hi1, hi2, _⟩ <;> dsimp [vslotDist2, slotDist] <;> omega
  have hreach_jhi : Reach2 X Y dstar (.inr ⟨j_hi, hj_hi⟩) :=
    hinv.hreach (.inr ⟨j_hi, hj_hi⟩) (by
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl hwY.2
      · exact Or.inr (Or.inl hwY.2)
      · exact Or.inr (Or.inr (Or.inl hwY.2))
      · exact Or.inr (Or.inr (Or.inr hwY.2)))
  obtain ⟨v, w', hpath, he, hnw, _⟩ :=
    r1_reach2_exit_edge hreach_jhi (R1OrbHiDivC3 X Y pX x j_hi q₀ dL) hQ_gt
      ⟨0, by dsimp; simp, by dsimp; omega⟩
  have hv := r1_edgePath_end hpath
  have h_k0_absurd : ∀ {q' : Nat}, 0 < q' → FullMatch1 Y q' → ¬ (q₀ ∣ q') →
      ∀ (k : Nat), 1 ≤ k → k * q₀ + q' ≤ j_hi → False := by
    intro q' hq'_pos hfm' hnd k hk1 hkq_le
    let g := Nat.gcd q₀ q'
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q' hq0_pos
    have hg_le : g ≤ q₀ := Nat.le_of_dvd hq0_pos (Nat.gcd_dvd_left q₀ q')
    have hg_lt : g < q₀ := by
      refine Nat.lt_of_le_of_ne hg_le fun heq => hnd ?_
      rw [← heq]
      exact Nat.gcd_dvd_right q₀ q'
    have hq0_le_k : q₀ ≤ k * q₀ := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right q₀ hk1
    have hfw := fullMatch1_fine_wilf hq0_fm hfm' hq0_pos hq'_pos (by omega)
    exact hq0_min g hg_pos hg_lt hfw
  cases v with
  | inr j =>
    rcases hv with ⟨k, hjk, hjx⟩
    rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, q', hq'_pos, hfm', heq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i, j', d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · cases h1
    · cases h1
    · have hj_eq : j₁.val = j.val := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hdvd : q₀ ∣ q'
      · exfalso
        obtain ⟨m, hm⟩ := hdvd
        rw [Nat.mul_comm] at hm
        have hm_pos : 1 ≤ m := by
          rcases m with _ | m
          · simp at hm; omega
          · omega
        have hj2_eq : j₂.val = j.val + m * q₀ := by rw [heq, hj_eq, hm]
        have hj2_lt : j₂.val < mY := j₂.isLt
        by_cases hmk : m ≤ k
        · refine hnw ⟨k - m, ?_, by omega⟩
          have hmul_sub : k * q₀ = m * q₀ + (k - m) * q₀ := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hmk]
          omega
        · have hmk1 : 1 ≤ m - k := by omega
          have hmul_sub : m * q₀ = k * q₀ + (m - k) * q₀ := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.not_le.mp hmk))]
          have hj2_ge : j_hi + q₀ ≤ j₂.val := by
            have : q₀ ≤ (m - k) * q₀ := Nat.le_mul_of_pos_left q₀ hmk1
            omega
          omega
      · have hmY_le_q' : mY ≤ j_hi + q' :=
          r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
            hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
            hq'_pos hfm' hnb
        have hjq_lt : j.val + q' < mY := by omega
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hjk; omega
          · omega
        exact ⟨j.val, k, q', hjx, hjk, hq'_pos, by omega, hfm', hdvd, Or.inl ⟨hk1, hjq_lt⟩⟩
    · have hj_eq : j₂.val = j.val := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hdvd : q₀ ∣ q'
      · exfalso
        obtain ⟨m, hm⟩ := hdvd
        rw [Nat.mul_comm] at hm
        have hm_pos : 1 ≤ m := by
          rcases m with _ | m
          · simp at hm; omega
          · omega
        have hj1_eq : j₁.val + (k + m) * q₀ = j_hi := by
          rw [Nat.add_mul, ← hm]
          omega
        by_cases hj1_gt : x < j₁.val
        · exact hnw ⟨k + m, hj1_eq, hj1_gt⟩
        · have hkm1 : 1 ≤ k + m := by omega
          have hkm_le : (k + m) * q₀ ≤ j_hi := by omega
          exact hnb (r1_hno_k_c3_open2_exitA_blocks1 hs_pos hbnd_pos hall hj_hi hjlo_eq hj_rel
            (Or.inl hwY) hp1_gt hp1_fm hjlp hq0_fm hkm1 hkm_le (by omega))
      · have hk0 : k = 0 := by
          refine Classical.byContradiction fun hne => ?_
          exact h_k0_absurd hq'_pos hfm' hdvd k (by omega) (by omega)
        have hq'_le : q' ≤ j_hi := by subst hk0; simp at hjk; omega
        exact ⟨j.val, k, q', hjx, hjk, hq'_pos, by omega, hfm', hdvd, Or.inr ⟨hk0, hq'_le⟩⟩
    · cases h1
    · exfalso
      have hj_eq : j'.val = j.val := (Fin.val_eq_of_eq (Sum.inr.inj h1)).symm
      subst h2
      by_cases hi_lt_x : i.val < x
      · have h_j_p1 : j.val + (p₁ - step) < mY := by omega
        have h_i_p1 : i.val + (p₁ - step) < mX := by omega
        have h_jk_p1 : j.val + (p₁ - step) + k * q₀ = j_lo + p₁ := by omega
        have h1_X := hX_per i.val hi_lt_x
        have h2_X := hfc.2 i.val i.isLt j'.val j'.isLt hrel
        have hidx_j : (⟨j'.val, j'.isLt⟩ : Fin mY) = ⟨j.val, j.isLt⟩ := Fin.ext hj_eq
        rw [hidx_j] at h2_X
        have h3_X := hfc.2 (i.val + (p₁ - step)) h_i_p1 (j.val + (p₁ - step)) h_j_p1
          (by rw [← hj_eq]; omega)
        have h4_Y := r1_fullMatch1_add_mul hq0_fm k (j.val + (p₁ - step)) (by rw [h_jk_p1]; exact hjlp)
        have hidx_lp : (⟨j.val + (p₁ - step) + k * q₀, by rw [h_jk_p1]; exact hjlp⟩ : Fin mY) =
            ⟨j_lo + p₁, hjlp⟩ := Fin.ext h_jk_p1
        rw [hidx_lp] at h4_Y
        have h5_Y := hp1_fm j_lo hjlp
        have h6_Y := r1_fullMatch1_add_mul hq0_fm k j.val (by omega)
        have hidx_hi : (⟨j.val + k * q₀, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext hjk
        rw [hidx_hi] at h6_Y
        have hbad : Y ⟨j_hi, hj_hi⟩ = Y ⟨j_lo, by omega⟩ :=
          h6_Y.symm.trans (h2_X.symm.trans (h1_X.trans (h3_X.trans (h4_Y.trans h5_Y.symm))))
        rw [hwY.2, hwY.1] at hbad
        cases hbad
      · by_cases hi_eq_x : i.val = x
        · have hj_le : j.val ≤ j_hi := by omega
          by_cases hd_eq : d = dL
          · exact hnw (Or.inl hi_eq_x)
          · have hd_gt : dL < d := by rw [hbnd_dL]; omega
            have hd_neg : d < 0 := by omega
            exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd_gt hd_neg hfc
        · by_cases hi_pX : pX ≤ i.val
          · have hfwd_mXp : ∀ t : Nat, t < mX - pX → ∀ (h1 : j.val + t < mY) (h2 : j_hi + t < mY),
                Y ⟨j.val + t, h1⟩ = Y ⟨j_hi + t, h2⟩ := by
              intro t ht h1 h2
              have h_eq := r1_fullMatch1_add_mul hq0_fm k (j.val + t) (by omega)
              have hidx : (⟨j.val + t + k * q₀, by omega⟩ : Fin mY) = ⟨j_hi + t, h2⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hidx] at h_eq
            have hback_x : ∀ s : Nat, s ≤ x → ∀ (h1 : j.val - s < mY) (h2 : j_hi - s < mY),
                Y ⟨j.val - s, h1⟩ = Y ⟨j_hi - s, h2⟩ := by
              intro s hs h1 h2
              have h_eq := r1_fullMatch1_add_mul hq0_fm k (j.val - s) (by omega)
              have hidx : (⟨j.val - s + k * q₀, by omega⟩ : Fin mY) = ⟨j_hi - s, h2⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hidx] at h_eq
            exact hnb (Or.inr (Or.inr ⟨_, r1_hno_k_c3_b1_open2_pos_pX_of_match hpX_le hpX_fm hall
              hj_hi hjlo_eq hj_rel hx_ge hjx hwY hxj_lt (by omega) hfwd_mXp hback_x hfc hi_pX i.isLt
              (by rw [← hj_eq]; exact hrel)⟩))
          · have hx_lt_i : x < i.val := by omega
            have hj_le : j.val ≤ j_hi := by omega
            have hd_gt : dL < d := by rw [hbnd_dL]; omega
            by_cases hd_neg : d < 0
            · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd_gt hd_neg hfc
            · by_cases hd_le : d ≤ (x : Int)
              · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
                  (by omega) (by omega) hrel_x (Or.inr hw) hd_le)
              · exact hnw (Or.inr ⟨hx_lt_i, by omega, j.val, d, ⟨k, hjk, hjx⟩, hd_gt, hfc,
                  by rw [← hj_eq]; exact hrel⟩)
  | inl i₀ =>
    rcases hv with hi0_eq_x | ⟨hi0_ge, hi0_lt, j₀, d₁, ⟨k, hjk, hj0x⟩, hd1_gt, hfc₁, hi0_rel⟩
    · exfalso
      rcases he with ⟨ia, ib, q', hq'_pos, hfm', heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hq'_pos hfm' heq).1
        exact hne (by rw [← hi0_eq_x]; exact (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
      · have hne := (r1_gap_no_fmX_edge hpX_min hx_ge hx_pX hq'_pos hfm' heq).2
        exact hne (by rw [← hi0_eq_x]; exact (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm)
      · cases h1
      · cases h1
      · have hi_eq : i.val = x := by rw [← hi0_eq_x]; exact (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
        subst h2
        rcases Int.lt_trichotomy d dL with hd_lt | rfl | hd_gt
        · have hfm_q' := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq hx_ge hx_pX
            (by omega) hfc hfcL j.isLt hj_hi (by rw [← hi_eq]; exact hrel) (by rw [hbnd_dL]; omega)
          let q' : Nat := Int.natAbs (d - dL)
          have hq'0 : 0 < q' := by dsimp [q']; omega
          have hmY_le := r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
            hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
            hq'0 hfm_q' hnb
          dsimp [q'] at hmY_le; rw [hbnd_dL] at hmY_le; have := j.isLt; omega
        · have hj_eq : j.val = j_hi := by rw [hbnd_dL] at hrel; omega
          exact hnw ⟨0, by omega, by omega⟩
        · by_cases hd_neg : d < 0
          · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd_gt hd_neg hfc
          · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
              (by omega) (by omega) hrel_x (Or.inr hw) (by omega))
      · cases h1
    · rcases he with ⟨ia, ib, q', hq'_pos, hfm', heq, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨i, j, d, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exfalso
        have hne := (r1_gap_no_fmX_edge hpX_min (by omega) hi0_lt hq'_pos hfm' heq).1
        exact hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      · exfalso
        have hne := (r1_gap_no_fmX_edge hpX_min (by omega) hi0_lt hq'_pos hfm' heq).2
        exact hne (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
      · cases h1
      · cases h1
      · have hi_eq : i.val = i₀.val := (Fin.val_eq_of_eq (Sum.inl.inj h1)).symm
        subst h2
        have hj0_mY : j₀ < mY := by omega
        by_cases hdeq : d = d₁
        · exact absurd (hnw ⟨k, by omega, by omega⟩) False.elim
        · have hfm_q' := r1_hno_k_c3_cross_gap_fmY hmy hXX hinv.hstarY hgap_uniq (by omega) hi0_lt
            hdeq hfc hfc₁ j.isLt hj0_mY (by rw [← hi_eq]; exact hrel) hi0_rel
          let q' : Nat := Int.natAbs (d - d₁)
          have hq'0 : 0 < q' := by dsimp [q']; omega
          by_cases hdvd : q₀ ∣ q'
          · exfalso
            obtain ⟨m, hm⟩ := hdvd
            rw [Nat.mul_comm] at hm
            have hm_pos : 1 ≤ m := by
              rcases m with _ | m
              · simp at hm; omega
              · omega
            by_cases hdd : d < d₁
            · have hj_eq : j.val = j₀ + m * q₀ := by dsimp [q'] at hm; omega
              have hj_lt : j.val < mY := j.isLt
              by_cases hmk : m ≤ k
              · refine hnw ⟨k - m, ?_, by omega⟩
                have hmul_sub : k * q₀ = m * q₀ + (k - m) * q₀ := by
                  rw [← Nat.add_mul, Nat.add_sub_cancel' hmk]
                omega
              · have hmk1 : 1 ≤ m - k := by omega
                have hmul_sub : m * q₀ = k * q₀ + (m - k) * q₀ := by
                  rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.not_le.mp hmk))]
                have hj_ge : j_hi + q₀ ≤ j.val := by
                  have : q₀ ≤ (m - k) * q₀ := Nat.le_mul_of_pos_left q₀ hmk1
                  omega
                omega
            · have hd1_nonneg : 0 ≤ d₁ := by
                refine Classical.byContradiction fun hlt => ?_
                exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL hd1_gt (by omega) hfc₁
              have hd1_gt_x : (x : Int) < d₁ := by
                refine Classical.byContradiction fun hle => ?_
                exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc₁
                  (by omega) (by omega) hrel_x (Or.inr hw) (by omega))
              have hj_eq : j.val + (k + m) * q₀ = j_hi := by
                rw [Nat.add_mul, ← hm]
                dsimp [q']; omega
              by_cases hj_gt : x < j.val
              · exact hnw ⟨k + m, hj_eq, hj_gt⟩
              · have hkm1 : 1 ≤ k + m := by omega
                have hkm_le : (k + m) * q₀ ≤ j_hi := by omega
                exact hnb (r1_hno_k_c3_open2_exitA_blocks1 hs_pos hbnd_pos hall hj_hi hjlo_eq hj_rel
                  (Or.inl hwY) hp1_gt hp1_fm hjlp hq0_fm hkm1 hkm_le (by omega))
          · by_cases hdd : d < d₁
            · have hmY_le_q' : mY ≤ j_hi + q' :=
                r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall
                  hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY)
                  hq'0 hfm_q' hnb
              have hj_eq : j.val = j₀ + q' := by dsimp [q']; omega
              have hj0_q' : j₀ + q' < mY := by omega
              have hk1 : 1 ≤ k := by
                rcases k with _ | k
                · simp at hjk; omega
                · omega
              exact ⟨j₀, k, q', hj0x, hjk, hq'0, by omega, hfm_q', hdvd, Or.inl ⟨hk1, hj0_q'⟩⟩
            · have hj_eq : j.val + q' = j₀ := by dsimp [q']; omega
              have hk0 : k = 0 := by
                refine Classical.byContradiction fun hne => ?_
                exact h_k0_absurd hq'0 hfm_q' hdvd k (by omega) (by omega)
              have hq'_le : q' ≤ j_hi := by subst hk0; simp at hjk; omega
              exact ⟨j₀, k, q', hj0x, hjk, hq'0, by omega, hfm_q', hdvd, Or.inr ⟨hk0, hq'_le⟩⟩
      · cases h1

private theorem r1_hno_k_c3_b1_open2_div_absurd {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p₁ q₀ : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ q' : Nat, 0 < q' → q' < pX → ¬ FullMatch1 X q')
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hs_pos : 0 < step) (hbnd_pos : 1 ≤ bound)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = (j_lo : Int))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp1_gt : step < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hq0_pos : 0 < q₀) (hq0_mY : q₀ < mY) (hq0_fm : FullMatch1 Y q₀)
    (hdiv_all : ∀ q' : Nat, 0 < q' → q' < mY → FullMatch1 Y q' → q₀ ∣ q')
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hq0_min : ∀ q' : Nat, 0 < q' → q' < q₀ → ¬ FullMatch1 Y q' := fun q' hq0 hql hfm => by
    have hd := hdiv_all q' hq0 (by omega) hfm
    have := Nat.le_of_dvd hq0 hd
    omega
  obtain ⟨_, _, q', _, _, hq'_pos, hq'_mY, hfm', hnd, _⟩ :=
    r1_hno_k_c3_b1_open2_orb_hi_exits hinv hmy hpX_le hpX_fm hpX_min hXX hgap_uniq hbc hdel_neg
      hs_pos hbnd_pos hall hj_hi hjlo_eq hj_rel hbnd_dL hfcL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hmX'
      hmin_pref hwY hw hrel_x hc hp1_gt hp1_fm hjlp hq0_pos hq0_fm hq0_min hnb
  exact hnd (hdiv_all q' hq'_pos hq'_mY hfm')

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

private theorem r1_hno_k_c3_open2_exitA_gen_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound x j_lo j_hi p₁ q' : Nat}
    (hs_pos : 0 < step) (hbnd_pos : 1 ≤ bound)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp1_gt : step < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hq'_fm : FullMatch1 Y q') (hq'_le : q' ≤ j_hi) (hq'_exit : j_hi - q' ≤ x) :
    Blocks2 (r1X' pX X) Y c := by
  have hbnd_le : bound + step ≤ q' := by omega
  let s : Nat := q' - step + p₁
  have hs_pos' : 0 < s := by dsimp [s]; omega
  have hs_mY : (j_hi - q') + s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', by omega, ?_, ⟨j_hi - q', hs_mY, ?_⟩⟩)
  · intro a ha
    have ha_q : a + q' < mY := by dsimp [s] at ha; omega
    have h1 := hq'_fm a ha_q
    have h2 := hall (a + q' - step) (by omega) (by omega)
    have hidx2 : (⟨a + q' - step + step, by omega⟩ : Fin mY) = ⟨a + q', ha_q⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h2
    have h3 := hp1_fm (a + q' - step) (by dsimp [s] at ha; omega)
    have hidx3 : (⟨a + q' - step + p₁, by dsimp [s] at ha; omega⟩ : Fin mY) = ⟨a + s, ha⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx3] at h3
    change R1BlockPair (Y ⟨a, by omega⟩) (Y ⟨a + s, ha⟩) c
    rw [h1, ← h3]
    exact r1BlockPair_symm h2
  · have h1 := hq'_fm (j_hi - q') (by omega)
    have hidx1 : (⟨j_hi - q' + q', by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hp1_fm j_lo hjlp
    have hidx2 : (⟨j_hi - q' + s, hs_mY⟩ : Fin mY) = ⟨j_lo + p₁, hjlp⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx2, h1, ← h2]
    rcases hwY with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inr ⟨hhi, hlo⟩
    · exact Or.inl ⟨hhi, hlo⟩

private theorem r1_hno_k_c3_open2_kq0pstep_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound j_lo j_hi q₀ k : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_fm : FullMatch1 Y q₀) (_hk1 : 1 ≤ k) (hbnd_kq : bound ≤ k * q₀) (hkq_le : k * q₀ ≤ j_lo) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := k * q₀ + step
  have hs_pos' : 0 < s := by dsimp [s]; omega
  have hw_mY : (j_lo - k * q₀) + s < mY := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', by omega, ?_, ⟨j_lo - k * q₀, hw_mY, ?_⟩⟩)
  · intro u hu
    have hu_kq : u + k * q₀ < mY := by dsimp [s] at hu; omega
    have h1 := r1_fullMatch1_add_mul hq0_fm k u hu_kq
    have h2 := hall (u + k * q₀) (by omega) (by dsimp [s] at hu; omega)
    have hidx2 : (⟨u + k * q₀ + step, by dsimp [s] at hu; omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx2] at h2
    change R1BlockPair (Y ⟨u, by omega⟩) (Y ⟨u + s, hu⟩) c
    rw [h1]
    exact h2
  · have h1 := r1_fullMatch1_add_mul hq0_fm k (j_lo - k * q₀) (by omega)
    have hidx1 : (⟨j_lo - k * q₀ + k * q₀, by omega⟩ : Fin mY) = ⟨j_lo, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have hidx2 : (⟨j_lo - k * q₀ + s, hw_mY⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ :=
      Fin.ext (by dsimp [s]; omega)
    rw [hidx2, h1]
    exact hwY

private theorem r1_hno_k_c3_open2_q0pq1mstep_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound q₀ q₁ w : Nat}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hq0_fm : FullMatch1 Y q₀) (hq1_fm : FullMatch1 Y q₁)
    (hstep_q0 : step ≤ q₀) (hbnd_step : bound + step ≤ q₁)
    (hs_pos : 0 < q₀ + q₁ - step) (hs_lt : q₀ + q₁ - step < mY)
    (hw_lt : w + (q₀ + q₁ - step) < mY)
    (hw_pair : (Y ⟨w, by omega⟩ = .star ∧ Y ⟨w + (q₀ + q₁ - step), hw_lt⟩ = .col c) ∨
               (Y ⟨w, by omega⟩ = .col c ∧ Y ⟨w + (q₀ + q₁ - step), hw_lt⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := q₀ + q₁ - step
  refine Or.inr (Or.inl ⟨s, hs_pos, hs_lt, ?_, ⟨w, hw_lt, hw_pair⟩⟩)
  intro u hu
  have hu_q1 : u + q₁ < mY := by dsimp [s] at hu; omega
  have h1 := hq1_fm u hu_q1
  have h2 := hall (u + q₁ - step) (by omega) (by dsimp [s] at hu; omega)
  have hidx2 : (⟨u + q₁ - step + step, by omega⟩ : Fin mY) = ⟨u + q₁, hu_q1⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx2] at h2
  have h3 := hq0_fm (u + q₁ - step) (by dsimp [s] at hu; omega)
  have hidx3 : (⟨u + q₁ - step + q₀, by dsimp [s] at hu; omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
    Fin.ext (by dsimp [s]; omega)
  rw [hidx3] at h3
  change R1BlockPair (Y ⟨u, by omega⟩) (Y ⟨u + s, hu⟩) c
  rw [h1, ← h3]
  exact r1BlockPair_symm h2

private theorem r1_hno_k_c3_open2_step_p1mq0_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound q₀ p₁ w : Nat}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hq0_fm : FullMatch1 Y q₀) (hp1_fm : FullMatch1 Y p₁)
    (hq0_step : q₀ ≤ step) (hbnd_q0 : bound + q₀ ≤ p₁)
    (hs_pos : 0 < step + p₁ - q₀) (hs_lt : step + p₁ - q₀ < mY)
    (hw_lt : w + (step + p₁ - q₀) < mY)
    (hw_pair : (Y ⟨w, by omega⟩ = .star ∧ Y ⟨w + (step + p₁ - q₀), hw_lt⟩ = .col c) ∨
               (Y ⟨w, by omega⟩ = .col c ∧ Y ⟨w + (step + p₁ - q₀), hw_lt⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := step + p₁ - q₀
  refine Or.inr (Or.inl ⟨s, hs_pos, hs_lt, ?_, ⟨w, hw_lt, hw_pair⟩⟩)
  intro u hu
  have hu_p1 : u + p₁ < mY := by dsimp [s] at hu; omega
  have h1 := hp1_fm u hu_p1
  have h2 := hq0_fm (u + p₁ - q₀) (by dsimp [s] at hu; omega)
  have hidx2 : (⟨u + p₁ - q₀ + q₀, by dsimp [s] at hu; omega⟩ : Fin mY) = ⟨u + p₁, hu_p1⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx2] at h2
  have h3 := hall (u + p₁ - q₀) (by omega) (by dsimp [s] at hu; omega)
  have hidx3 : (⟨u + p₁ - q₀ + step, by dsimp [s] at hu; omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
    Fin.ext (by dsimp [s]; omega)
  rw [hidx3] at h3
  change R1BlockPair (Y ⟨u, by omega⟩) (Y ⟨u + s, hu⟩) c
  rw [h1, ← h2]
  exact h3

private theorem r1_hno_k_c3_open2_md_step_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound q₀ q₁ m w : Nat}
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hq0_fm : FullMatch1 Y q₀) (hq1_fm : FullMatch1 Y q₁)
    (hq_lt : q₀ < q₁) (hq0_step : q₀ ≤ step) (hbnd_md : bound ≤ m * (q₁ - q₀))
    (hs_pos : 0 < m * (q₁ - q₀) + step) (hs_lt : m * (q₁ - q₀) + step < mY)
    (hw_lt : w + (m * (q₁ - q₀) + step) < mY)
    (hw_pair : (Y ⟨w, by omega⟩ = .star ∧ Y ⟨w + (m * (q₁ - q₀) + step), hw_lt⟩ = .col c) ∨
               (Y ⟨w, by omega⟩ = .col c ∧ Y ⟨w + (m * (q₁ - q₀) + step), hw_lt⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := m * (q₁ - q₀) + step
  refine Or.inr (Or.inl ⟨s, hs_pos, hs_lt, ?_, ⟨w, hw_lt, hw_pair⟩⟩)
  intro u hu
  have h1 := r1_y_diff_of_periods_L hq0_fm hq1_fm hq_lt u m (by dsimp [s] at hu; omega)
  have h2 := hall (u + m * (q₁ - q₀)) (by omega) (by dsimp [s] at hu; omega)
  have hidx2 : (⟨u + m * (q₁ - q₀) + step, by dsimp [s] at hu; omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
    Fin.ext (by dsimp [s]; omega)
  rw [hidx2] at h2
  change R1BlockPair (Y ⟨u, by omega⟩) (Y ⟨u + s, hu⟩) c
  rw [h1]
  exact h2

private theorem r1_hno_k_c3_open2_bc_m1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {bound x : Nat}
    (hmY : 0 < mY) (hmXp : 0 < mX - pX) (hx_ge : mX - pX ≤ x) (hx_mX : x ≤ mX)
    (hjlo_mY : x + bound < mY)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hbnd_mY : bound < mY)
    (hpair : (Y ⟨bound, hbnd_mY⟩ = .col c ∧ Y ⟨mY - 1, by omega⟩ = .star) ∨
             (Y ⟨bound, hbnd_mY⟩ = .star ∧ Y ⟨mY - 1, by omega⟩ = .col c)) :
    Blocks2 (r1X' pX X) Y c := by
  let δ : Int := -((mY - 1 : Nat) : Int)
  refine Or.inr (Or.inr ⟨δ, ?_, ?_⟩)
  · intro i hi j hj hrel
    have hi0 : i = 0 := by dsimp [δ] at hrel; omega
    have hj_eq : j = mY - 1 := by dsimp [δ] at hrel; omega
    have hX0 : (r1X' pX X) ⟨i, hi⟩ = Y ⟨bound, hbnd_mY⟩ := by
      have hidx : (⟨i, hi⟩ : Fin (mX - pX)) = ⟨0, hmXp⟩ := Fin.ext hi0
      rw [hidx]
      have h2 := hmin_pref 0 (by omega)
      have hidx_b : (⟨0 + bound, by omega⟩ : Fin mY) = ⟨bound, hbnd_mY⟩ := Fin.ext (by simp)
      exact h2.trans (congrArg Y hidx_b)
    have hYj : Y ⟨j, hj⟩ = Y ⟨mY - 1, by omega⟩ := congrArg Y (Fin.ext hj_eq)
    rw [hX0, hYj]
    rcases hpair with ⟨hc, hs⟩ | ⟨hs, hc⟩
    · refine ⟨?_, ?_, Or.inr (Or.inr ⟨hc, hs⟩)⟩ <;> simp [hc, hs]
    · refine ⟨?_, ?_, Or.inr (Or.inl ⟨hs, hc⟩)⟩ <;> simp [hs, hc]
  · refine ⟨0, hmXp, mY - 1, by omega, by dsimp [δ]; omega, ?_⟩
    have hX0 : (r1X' pX X) ⟨0, hmXp⟩ = Y ⟨bound, hbnd_mY⟩ := by
      have h2 := hmin_pref 0 (by omega)
      have hidx_b : (⟨0 + bound, by omega⟩ : Fin mY) = ⟨bound, hbnd_mY⟩ := Fin.ext (by simp)
      exact h2.trans (congrArg Y hidx_b)
    rw [hX0]
    rcases hpair with ⟨hc, hs⟩ | ⟨hs, hc⟩
    · exact Or.inr ⟨hc, hs⟩
    · exact Or.inl ⟨hs, hc⟩

private theorem r1_hno_k_c3_open2_bc_m2 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound x j_lo q₀ q₁ : Nat}
    (hmY : 2 ≤ mY) (hmXp : 0 < mX - pX) (hx_ge : mX - pX ≤ x) (hx_mX : x ≤ mX)
    (hjlo_mY : x + bound < mY) (hj_lo : j_lo < mY)
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hbnd_mY : bound < mY)
    (hpair : (Y ⟨bound, hbnd_mY⟩ = .star ∧ Y ⟨mY - 2, by omega⟩ = .col c ∧
              Y ⟨mY - 1, by omega⟩ = .star) ∨
             (Y ⟨bound, hbnd_mY⟩ = .col c ∧ Y ⟨mY - 2, by omega⟩ = .star ∧
              Y ⟨mY - 1, by omega⟩ = .col c))
    (hsim1 : 1 < mX - pX → R1YSim mY bound step q₀ q₁ (bound + 1) j_lo ∧
             (Y ⟨j_lo, hj_lo⟩ = .star ∨ Y ⟨j_lo, hj_lo⟩ = .col c)) :
    Blocks2 (r1X' pX X) Y c := by
  let δ : Int := -((mY - 2 : Nat) : Int)
  refine Or.inr (Or.inr ⟨δ, ?_, ?_⟩)
  · intro i hi j hj hrel
    by_cases hi0 : i = 0
    · have hj_eq : j = mY - 2 := by dsimp [δ] at hrel; omega
      have hX0 : (r1X' pX X) ⟨i, hi⟩ = Y ⟨bound, hbnd_mY⟩ := by
        have hidx : (⟨i, hi⟩ : Fin (mX - pX)) = ⟨0, hmXp⟩ := Fin.ext hi0
        rw [hidx]
        have h2 := hmin_pref 0 (by omega)
        have hidx_b : (⟨0 + bound, by omega⟩ : Fin mY) = ⟨bound, hbnd_mY⟩ := Fin.ext (by simp)
        exact h2.trans (congrArg Y hidx_b)
      have hYj : Y ⟨j, hj⟩ = Y ⟨mY - 2, by omega⟩ := congrArg Y (Fin.ext hj_eq)
      rw [hX0, hYj]
      rcases hpair with ⟨hs, hc, _⟩ | ⟨hc, hs, _⟩
      · refine ⟨?_, ?_, Or.inr (Or.inl ⟨hs, hc⟩)⟩ <;> simp [hs, hc]
      · refine ⟨?_, ?_, Or.inr (Or.inr ⟨hc, hs⟩)⟩ <;> simp [hc, hs]
    · have hi1 : i = 1 := by dsimp [δ] at hrel; omega
      have h1lt : 1 < mX - pX := by omega
      have hj_eq : j = mY - 1 := by dsimp [δ] at hrel; omega
      have hX1 : (r1X' pX X) ⟨i, hi⟩ = Y ⟨bound + 1, by omega⟩ := by
        have hidx : (⟨i, hi⟩ : Fin (mX - pX)) = ⟨1, h1lt⟩ := Fin.ext hi1
        rw [hidx]
        have h2 := hmin_pref 1 (by omega)
        have hidx_b : (⟨1 + bound, by omega⟩ : Fin mY) = ⟨bound + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact h2.trans (congrArg Y hidx_b)
      have hYj : Y ⟨j, hj⟩ = Y ⟨mY - 1, by omega⟩ := congrArg Y (Fin.ext hj_eq)
      rw [hX1, hYj]
      have hbp_sim : R1BlockPair (Y ⟨bound + 1, by omega⟩) (Y ⟨j_lo, hj_lo⟩) c :=
        r1YSim_sound hnqY hq0 hq1 hall (hsim1 h1lt).1 (by omega) hj_lo
      have hsc_b1 : Y ⟨bound + 1, by omega⟩ = .star ∨ Y ⟨bound + 1, by omega⟩ = .col c := by
        rcases (hsim1 h1lt).2 with hjst | hjc
        · rw [hjst] at hbp_sim
          rcases hbp_sim.2.2 with heq | ⟨_, hbad⟩ | ⟨hc, _⟩
          · exact Or.inl heq
          · cases hbad
          · exact Or.inr hc
        · rw [hjc] at hbp_sim
          rcases hbp_sim.2.2 with heq | ⟨hs', _⟩ | ⟨_, hbad⟩
          · exact Or.inr heq
          · exact Or.inl hs'
          · cases hbad
      rcases hpair with ⟨_, _, h1st⟩ | ⟨_, _, h1c⟩
      · rw [h1st]
        rcases hsc_b1 with hst | hc
        · exact ⟨by simp [hst], by simp, Or.inl (by simp [hst])⟩
        · exact ⟨by simp [hc], by simp, Or.inr (Or.inr ⟨hc, rfl⟩)⟩
      · rw [h1c]
        rcases hsc_b1 with hst | hc
        · exact ⟨by simp [hst], by simp, Or.inr (Or.inl ⟨hst, rfl⟩)⟩
        · exact ⟨by simp [hc], by simp, Or.inl (by simp [hc])⟩
  · refine ⟨0, hmXp, mY - 2, by omega, by dsimp [δ]; omega, ?_⟩
    have hX0 : (r1X' pX X) ⟨0, hmXp⟩ = Y ⟨bound, hbnd_mY⟩ := by
      have h2 := hmin_pref 0 (by omega)
      have hidx_b : (⟨0 + bound, by omega⟩ : Fin mY) = ⟨bound, hbnd_mY⟩ := Fin.ext (by simp)
      exact h2.trans (congrArg Y hidx_b)
    rw [hX0]
    rcases hpair with ⟨hs, hc, _⟩ | ⟨hc, hs, _⟩
    · exact Or.inl ⟨hs, hc⟩
    · exact Or.inr ⟨hc, hs⟩

private theorem r1_hno_k_c3_open2_nondiv_fw {mY q : Nat} {Y : PWord mY q} {q₀ q_ex : Nat}
    (hq0_pos : 0 < q₀) (hq0_fm : FullMatch1 Y q₀)
    (hq0_min : ∀ q' : Nat, 0 < q' → q' < q₀ → ¬ FullMatch1 Y q')
    (hqex_pos : 0 < q_ex) (hqex_mY : q_ex < mY) (hqex_fm : FullMatch1 Y q_ex)
    (hqex_nd : ¬ (q₀ ∣ q_ex)) :
    ∃ q₁ : Nat, q₀ < q₁ ∧ q₁ ≤ q_ex ∧ q₁ < mY ∧ FullMatch1 Y q₁ ∧ ¬ (q₀ ∣ q₁) ∧
      (∀ q' : Nat, 0 < q' → q' < q₁ → FullMatch1 Y q' → q₀ ∣ q') ∧
      mY < q₀ + q₁ - Nat.gcd q₀ q₁ := by
  let P : Nat → Prop := fun q' => 0 < q' ∧ q' < mY ∧ FullMatch1 Y q' ∧ ¬ (q₀ ∣ q')
  obtain ⟨q₁, hq1_le, hq1_P, hq1_min⟩ :=
    r1_exists_min_nat P q_ex ⟨q_ex, Nat.le_refl _, hqex_pos, hqex_mY, hqex_fm, hqex_nd⟩
  have hq1_pos := hq1_P.1
  have hq1_mY := hq1_P.2.1
  have hq1_fm := hq1_P.2.2.1
  have hq1_nd := hq1_P.2.2.2
  have hq0_lt : q₀ < q₁ := by
    by_cases hlt : q₁ < q₀
    · exact absurd hq1_fm (hq0_min q₁ hq1_pos hlt)
    · by_cases heq : q₁ = q₀
      · subst heq; exact absurd (Nat.dvd_refl q₁) hq1_nd
      · omega
  have hmin_div : ∀ q' : Nat, 0 < q' → q' < q₁ → FullMatch1 Y q' → q₀ ∣ q' := by
    intro q' hq'0 hq'lt hfm'
    refine Classical.byContradiction fun hnd => ?_
    exact hq1_min q' hq'lt ⟨hq'0, by omega, hfm', hnd⟩
  have hmY_lt : mY < q₀ + q₁ - Nat.gcd q₀ q₁ := by
    refine Classical.byContradiction fun hle => ?_
    let g := Nat.gcd q₀ q₁
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₁ hq0_pos
    have hg_le : g ≤ q₀ := Nat.le_of_dvd hq0_pos (Nat.gcd_dvd_left q₀ q₁)
    have hg_lt : g < q₀ := by
      refine Nat.lt_of_le_of_ne hg_le fun heq => hq1_nd ?_
      rw [← heq]
      exact Nat.gcd_dvd_right q₀ q₁
    exact hq0_min g hg_pos hg_lt (fullMatch1_fine_wilf hq0_fm hq1_fm hq0_pos hq1_pos (by omega))
  exact ⟨q₁, hq0_lt, hq1_le, hq1_mY, hq1_fm, hq1_nd, hmin_div, hmY_lt⟩

private theorem r1_hno_k_c3_open2_kq0pstep_any_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound q₀ k w : Nat}
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hq0_fm : FullMatch1 Y q₀) (_hk1 : 1 ≤ k) (hbnd_kq : bound ≤ k * q₀)
    (hs_lt : k * q₀ + step < mY) (hw_lt : w + (k * q₀ + step) < mY)
    (hw_pair : (Y ⟨w, by omega⟩ = .star ∧ Y ⟨w + (k * q₀ + step), hw_lt⟩ = .col c) ∨
               (Y ⟨w, by omega⟩ = .col c ∧ Y ⟨w + (k * q₀ + step), hw_lt⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := k * q₀ + step
  have hs_pos' : 0 < s := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', hs_lt, ?_, ⟨w, hw_lt, hw_pair⟩⟩)
  intro u hu
  have hu_kq : u + k * q₀ < mY := by dsimp [s] at hu; omega
  have h1 := r1_fullMatch1_add_mul hq0_fm k u hu_kq
  have h2 := hall (u + k * q₀) (by omega) (by dsimp [s] at hu; omega)
  have hidx2 : (⟨u + k * q₀ + step, by dsimp [s] at hu; omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
    Fin.ext (by dsimp [s]; omega)
  rw [hidx2] at h2
  change R1BlockPair (Y ⟨u, by omega⟩) (Y ⟨u + s, hu⟩) c
  rw [h1]
  exact h2

private theorem r1YSim_add_mul_diff_L {mY q₀ q₁ : Nat} (bound step : Nat) (hlt : q₀ < q₁)
    (u k : Nat) (huk : u + k * (q₁ - q₀) + q₀ < mY) :
    R1YSim mY bound step q₀ q₁ u (u + k * (q₁ - q₀)) := by
  induction k generalizing u with
  | zero => simpa using R1YSim.refl (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁) (by omega)
  | succ k ih =>
    have hmul : (k + 1) * (q₁ - q₀) = (q₁ - q₀) + k * (q₁ - q₀) := by rw [Nat.succ_mul]; omega
    have h1 : R1YSim mY bound step q₀ q₁ u (u + q₁) := .q1 (by omega)
    have h2 : R1YSim mY bound step q₀ q₁ (u + (q₁ - q₀)) (u + q₁) := by
      have heq : (u + (q₁ - q₀)) + q₀ = u + q₁ := by omega
      have hq := R1YSim.q0 (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁)
        (k := u + (q₁ - q₀)) (by omega)
      rwa [heq] at hq
    have hstep := h1.trans h2.symm
    have h3 := ih (u + (q₁ - q₀)) (by omega)
    have heq2 : u + (q₁ - q₀) + k * (q₁ - q₀) = u + (k + 1) * (q₁ - q₀) := by omega
    rw [heq2] at h3
    exact hstep.trans h3

private theorem r1YSim_add_mul_diff_R {mY q₀ q₁ : Nat} (bound step : Nat) (hlt : q₀ < q₁)
    (u k : Nat) (hq0_u : q₀ ≤ u) (huk : u + k * (q₁ - q₀) < mY) :
    R1YSim mY bound step q₀ q₁ u (u + k * (q₁ - q₀)) := by
  induction k generalizing u with
  | zero => simpa using R1YSim.refl (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁) (by omega)
  | succ k ih =>
    have hmul : (k + 1) * (q₁ - q₀) = (q₁ - q₀) + k * (q₁ - q₀) := by rw [Nat.succ_mul]; omega
    have h1 : R1YSim mY bound step q₀ q₁ (u - q₀) u := by
      have heq : (u - q₀) + q₀ = u := by omega
      have hq := R1YSim.q0 (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁)
        (k := u - q₀) (by omega)
      rwa [heq] at hq
    have h2 : R1YSim mY bound step q₀ q₁ (u - q₀) (u + (q₁ - q₀)) := by
      have heq : (u - q₀) + q₁ = u + (q₁ - q₀) := by omega
      have hq := R1YSim.q1 (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁)
        (k := u - q₀) (by omega)
      rwa [heq] at hq
    have hstep := h1.symm.trans h2
    have h3 := ih (u + (q₁ - q₀)) (by omega) (by omega)
    have heq2 : u + (q₁ - q₀) + k * (q₁ - q₀) = u + (k + 1) * (q₁ - q₀) := by omega
    rw [heq2] at h3
    exact hstep.trans h3

private theorem r1_hno_k_c3_open2_md_step_sim_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound q₀ q₁ m w : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hq0_fm : FullMatch1 Y q₀) (hq1_fm : FullMatch1 Y q₁)
    (hq_lt : q₀ < q₁) (hbnd_md : bound ≤ m * (q₁ - q₀))
    (hs_lt : m * (q₁ - q₀) + step < mY)
    (hfit1 : m * (q₁ - q₀) + q₀ + bound ≤ mY)
    (hfit2 : m * (q₁ - q₀) + 2 * q₀ ≤ mY + step)
    (hw_lt : w + (m * (q₁ - q₀) + step) < mY)
    (hw_pair : (Y ⟨w, by omega⟩ = .star ∧ Y ⟨w + (m * (q₁ - q₀) + step), hw_lt⟩ = .col c) ∨
               (Y ⟨w, by omega⟩ = .col c ∧ Y ⟨w + (m * (q₁ - q₀) + step), hw_lt⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  let s : Nat := m * (q₁ - q₀) + step
  have hs_pos' : 0 < s := by dsimp [s]; omega
  refine Or.inr (Or.inl ⟨s, hs_pos', hs_lt, ?_, ⟨w, hw_lt, hw_pair⟩⟩)
  intro u hu
  have hsim : R1YSim mY bound step q₀ q₁ u (u + s) := by
    by_cases hL : u + m * (q₁ - q₀) + q₀ < mY
    · have h1 := r1YSim_add_mul_diff_L bound step hq_lt u m hL
      have h2 : R1YSim mY bound step q₀ q₁ (u + m * (q₁ - q₀)) (u + s) := by
        have heq : u + m * (q₁ - q₀) + step = u + s := by dsimp [s]; omega
        have hq := R1YSim.hall (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁)
          (k := u + m * (q₁ - q₀)) (by omega) (by rw [heq]; exact hu)
        rwa [heq] at hq
      exact h1.trans h2
    · have hb_u : bound ≤ u := by dsimp [s] at *; omega
      have hq_us : q₀ ≤ u + step := by dsimp [s] at *; omega
      have h1 : R1YSim mY bound step q₀ q₁ u (u + step) :=
        .hall hb_u (by dsimp [s] at hu; omega)
      have hus_lt : u + step + m * (q₁ - q₀) < mY := by dsimp [s] at hu; omega
      have h2 := r1YSim_add_mul_diff_R bound step hq_lt (u + step) m hq_us hus_lt
      have heq : u + step + m * (q₁ - q₀) = u + s := by dsimp [s]; omega
      rw [heq] at h2
      exact h1.trans h2
  exact r1YSim_sound hnqY hq0_fm hq1_fm hall hsim (by omega) hu

private theorem r1_hno_k_c3_open2_mY_sub_1_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hmY : 2 ≤ mY) (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hpair : (Y ⟨0, by omega⟩ = .star ∧ Y ⟨mY - 1, by omega⟩ = .col c) ∨
             (Y ⟨0, by omega⟩ = .col c ∧ Y ⟨mY - 1, by omega⟩ = .star)) :
    Blocks2 (r1X' pX X) Y c := by
  refine Or.inr (Or.inl ⟨mY - 1, by omega, by omega, ?_, ⟨0, by omega, ?_⟩⟩)
  · intro k hk
    have hk0 : k = 0 := by omega
    have hidx1 : (⟨k, by omega⟩ : Fin mY) = ⟨0, by omega⟩ := Fin.ext hk0
    have hidx2 : (⟨k + (mY - 1), hk⟩ : Fin mY) = ⟨mY - 1, by omega⟩ :=
      Fin.ext (by simp [hk0])
    rw [hidx1, hidx2]
    rcases hpair with ⟨hs, hc⟩ | ⟨hc, hs⟩
    · refine ⟨hnqY _, hnqY _, Or.inr (Or.inl ⟨hs, hc⟩)⟩
    · refine ⟨hnqY _, hnqY _, Or.inr (Or.inr ⟨hc, hs⟩)⟩
  · have hidx2 : (⟨0 + (mY - 1), by omega⟩ : Fin mY) = ⟨mY - 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx2]
    exact hpair

private theorem r1_hno_k_c3_open2_mxp1_eler_absurd {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {bound x j_lo j_hi : Nat}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXp : mX - pX = 1) (hx_ge : mX - pX ≤ x) (hx_lt : x < pX) (hpX_le : pX ≤ mX)
    (hpX_fm : FullMatch1 X pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hj_lo_lt : j_lo < mY) (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : Y ⟨j_lo, hj_lo_lt⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    Y ⟨0, by omega⟩ ≠ .col c ∧ Y ⟨mY - 1, by omega⟩ ≠ .col c := by
  have hdstar0 : dstar = 0 := by omega
  have hmY2 : 2 ≤ mY := by omega
  have hx0_eq : X ⟨0, by omega⟩ = Y ⟨bound, by omega⟩ := by
    have h := hmin_pref 0 (by omega)
    have hidx : (⟨0 + bound, by omega⟩ : Fin mY) = ⟨bound, by omega⟩ := Fin.ext (by simp)
    exact h.trans (congrArg Y hidx)
  have hxm1_eq : X ⟨mX - 1, by omega⟩ = Y ⟨bound, by omega⟩ := by
    have h1 := hpX_fm 0 (by omega)
    have hidx : (⟨0 + pX, by omega⟩ : Fin mX) = ⟨mX - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx] at h1
    exact h1.symm.trans hx0_eq
  have hYb_ne_st : Y ⟨bound, by omega⟩ ≠ .star := fun hst => by
    apply hnb
    refine Or.inr (Or.inr ⟨-((j_hi : Nat) : Int), ?_, ?_⟩)
    · intro i hi j hj hrel
      have hi0 : i = 0 := by omega
      have hj_eq : j = j_hi := by omega
      have hXi : (r1X' pX X) ⟨i, hi⟩ = .star := by
        have hidx : (⟨i, hi⟩ : Fin (mX - pX)) = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
        rw [hidx]; change X ⟨0, by omega⟩ = .star; exact hx0_eq.trans hst
      have hYj : Y ⟨j, hj⟩ = .col c := (congrArg Y (Fin.ext (by simp [hj_eq]))).trans hwY.2
      rw [hXi, hYj]
      refine ⟨by simp, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · refine ⟨0, by omega, j_hi, hj_hi, by omega, Or.inl ⟨?_, hwY.2⟩⟩
      change X ⟨0, by omega⟩ = .star; exact hx0_eq.trans hst
  have hYb_ne_c : Y ⟨bound, by omega⟩ ≠ .col c := fun hc => by
    apply hnb
    refine Or.inr (Or.inr ⟨-((j_lo : Nat) : Int), ?_, ?_⟩)
    · intro i hi j hj hrel
      have hi0 : i = 0 := by omega
      have hj_eq : j = j_lo := by omega
      have hXi : (r1X' pX X) ⟨i, hi⟩ = .col c := by
        have hidx : (⟨i, hi⟩ : Fin (mX - pX)) = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
        rw [hidx]; change X ⟨0, by omega⟩ = .col c; exact hx0_eq.trans hc
      have hYj : Y ⟨j, hj⟩ = .star := (congrArg Y (Fin.ext (by simp [hj_eq]))).trans hwY.1
      rw [hXi, hYj]
      refine ⟨by simp, by simp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · refine ⟨0, by omega, j_lo, hj_lo_lt, by omega, Or.inr ⟨?_, hwY.1⟩⟩
      change X ⟨0, by omega⟩ = .col c; exact hx0_eq.trans hc
  obtain ⟨u₀, hu0_st, hu0_dist⟩ := hinv.hmin.1
  have hYend_st : Y ⟨0, by omega⟩ = .star ∨ Y ⟨mY - 1, by omega⟩ = .star := by
    cases u₀ with
    | inl i =>
      have hi0 : i.val = 0 ∨ i.val = mX - 1 := by
        dsimp [vslotDist2, slotDist] at hu0_dist; omega
      rcases hi0 with hi0 | him1
      · have hbad : Y ⟨bound, by omega⟩ = .star :=
          hx0_eq.symm.trans ((congrArg X (Fin.ext (by simp [hi0]))).symm.trans hu0_st)
        exact absurd hbad hYb_ne_st
      · have hbad : Y ⟨bound, by omega⟩ = .star :=
          hxm1_eq.symm.trans ((congrArg X (Fin.ext (by simp [him1]))).symm.trans hu0_st)
        exact absurd hbad hYb_ne_st
    | inr j =>
      have hj0 : j.val = 0 ∨ j.val = mY - 1 := by
        dsimp [vslotDist2, slotDist] at hu0_dist; omega
      rcases hj0 with hj0 | hjm1
      · exact Or.inl ((congrArg Y (Fin.ext (by simp [hj0]))).symm.trans hu0_st)
      · exact Or.inr ((congrArg Y (Fin.ext (by simp [hjm1]))).symm.trans hu0_st)
  refine ⟨fun hY0_c => ?_, fun hYm1_c => ?_⟩
  · rcases hYend_st with hY0_st | hYm1_st
    · rw [hY0_c] at hY0_st; cases hY0_st
    · exact hnb (r1_hno_k_c3_open2_mY_sub_1_blocks1 hmY2 (fun jj => hinv.hnq (.inr jj))
        (Or.inr ⟨hY0_c, hYm1_st⟩))
  · rcases hYend_st with hY0_st | hYm1_st
    · exact hnb (r1_hno_k_c3_open2_mY_sub_1_blocks1 hmY2 (fun jj => hinv.hnq (.inr jj))
        (Or.inl ⟨hY0_st, hYm1_c⟩))
    · rw [hYm1_c] at hYm1_st; cases hYm1_st

private theorem r1_gcd_sub_self_right {p q : Nat} (hle : p ≤ q) :
    Nat.gcd p (q - p) = Nat.gcd p q := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left p (q - p)
    · have h1 := Nat.gcd_dvd_left p (q - p)
      have h2 := Nat.gcd_dvd_right p (q - p)
      have h3 := Nat.dvd_add h1 h2
      have hq : p + (q - p) = q := by omega
      rwa [hq] at h3
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left p q
    · exact Nat.dvd_sub (Nat.gcd_dvd_right p q) (Nat.gcd_dvd_left p q)

private theorem r1_rel_add_mul {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {d : Nat} (hd : ∀ j, j + d < m → R j (j + d)) :
    ∀ k j, j + k * d < m → R j (j + k * d) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simpa using hrefl j (by omega)
  | succ k ih =>
    intro j hj
    have hmul : (k + 1) * d = k * d + d := Nat.succ_mul k d
    have h1 := ih j (by rw [hmul] at hj; omega)
    have h2 := hd (j + k * d) (by rw [hmul] at hj; omega)
    have heq : j + k * d + d = j + (k + 1) * d := by rw [hmul]; omega
    rw [heq] at h2
    exact htrans _ _ _ h1 h2

private theorem r1_rel_add_dvd {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {d p : Nat} (hd : ∀ j, j + d < m → R j (j + d)) (hdvd : d ∣ p) :
    ∀ j, j + p < m → R j (j + p) := by
  rcases hdvd with ⟨k, rfl⟩
  intro j hj
  have h := r1_rel_add_mul R hrefl htrans hd k j (by simpa [Nat.mul_comm] using hj)
  simpa [Nat.mul_comm] using h

private theorem r1_rel_fine_wilf_step {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a)
    (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {p q : Nat}
    (hp : ∀ j, j + p < m → R j (j + p))
    (hq : ∀ j, j + q < m → R j (j + q))
    (hp0 : 0 < p) (hlt : p < q) (hlen : p + q - Nat.gcd p q ≤ m)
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
  have hd_dvd_sub : d ∣ (q - p) := Nat.dvd_sub hd_dvd_q hd_dvd_p
  have hd_le_sub : d ≤ q - p := Nat.le_of_dvd (by omega) hd_dvd_sub
  have h2p_le : 2 * p ≤ m := by omega
  let R' : Nat → Nat → Prop := fun a b => R (a + p) (b + p)
  have hR'p : ∀ j, j + p < m - p → R' j (j + p) := by
    intro j hj
    exact hp (j + p) (by omega)
  have hR'q : ∀ j, j + (q - p) < m - p → R' j (j + (q - p)) := by
    intro j hj
    have h1 := hp j (by omega)
    have h2 := hq j (by omega)
    have heq : j + (q - p) + p = j + q := by omega
    show R (j + p) (j + (q - p) + p)
    rw [heq]
    exact htrans _ _ _ (hsymm _ _ h1) h2
  have hgcd_sub : Nat.gcd p (q - p) = d := r1_gcd_sub_self_right (by omega)
  have hlen_sub : p + (q - p) - Nat.gcd p (q - p) ≤ m - p := by
    change p + (q - p) - Nat.gcd p (q - p) ≤ m - p
    rw [hgcd_sub]; omega
  have hR'd : ∀ j, j + d < m - p → R' j (j + d) := by
    rw [← hgcd_sub]
    exact ih (m - p) R'
      (fun a ha => hrefl (a + p) (by omega))
      (fun a b h => hsymm _ _ h)
      (fun a b c h1 h2 => htrans _ _ _ h1 h2)
      p (q - p) (by omega) hR'p hR'q hp0 (by omega) hlen_sub
  intro j hj
  by_cases hjp : p ≤ j
  · have h1 := hR'd (j - p) (by omega)
    have ha : j - p + p = j := by omega
    have hb : j - p + d + p = j + d := by omega
    dsimp [R'] at h1
    rwa [ha, hb] at h1
  · by_cases hdj : p ≤ d + j
    · have h1 := hp j (by omega)
      have hd_dvd_pd : d ∣ (p - d) := Nat.dvd_sub hd_dvd_p (Nat.dvd_refl d)
      have hR'pd := r1_rel_add_dvd R'
        (fun a ha => hrefl (a + p) (by omega))
        (fun a b c hab hbc => htrans _ _ _ hab hbc)
        hR'd hd_dvd_pd
      have h2 := hR'pd (d + j - p) (by omega)
      have ha : d + j - p + p = j + d := by omega
      have hb : d + j - p + (p - d) + p = j + p := by omega
      dsimp [R'] at h2
      rw [ha, hb] at h2
      exact htrans _ _ _ h1 (hsymm _ _ h2)
    · have h1 := hp j (by omega)
      have h2 := hR'd j (by omega)
      have h3 := hp (j + d) (by omega)
      dsimp [R'] at h2
      exact htrans _ _ _ h1 (htrans _ _ _ h2 (hsymm _ _ h3))

private theorem r1_rel_fine_wilf_aux :
    ∀ (s m : Nat) (R : Nat → Nat → Prop),
      (∀ a, a < m → R a a) →
      (∀ a b, R a b → R b a) →
      (∀ a b c, R a b → R b c → R a c) →
      ∀ (p q : Nat), p + q ≤ s →
      (∀ j, j + p < m → R j (j + p)) →
      (∀ j, j + q < m → R j (j + q)) →
      0 < p → 0 < q → p + q - Nat.gcd p q ≤ m →
      ∀ j, j + Nat.gcd p q < m → R j (j + Nat.gcd p q) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m R hrefl hsymm htrans p q hs hp hq hp0 hq0 hlen
    by_cases heq : p = q
    · subst heq
      simpa [Nat.gcd_self] using hp
    · by_cases hlt : p < q
      · exact r1_rel_fine_wilf_step R hrefl hsymm htrans hp hq hp0 hlt hlen fun m' R' hr' hs' ht' p' q' hlt' =>
          ih (p' + q') (by omega) m' R' hr' hs' ht' p' q' (Nat.le_refl _)
      · have hgt : q < p := by omega
        have hcomm : Nat.gcd q p = Nat.gcd p q := Nat.gcd_comm q p
        have hlen' : q + p - Nat.gcd q p ≤ m := by
          simpa [hcomm, Nat.add_comm] using hlen
        rw [← hcomm]
        exact r1_rel_fine_wilf_step R hrefl hsymm htrans hq hp hq0 hgt hlen' fun m' R' hr' hs' ht' p' q' hlt' =>
          ih (p' + q') (by omega) m' R' hr' hs' ht' p' q' (Nat.le_refl _)

private theorem r1_rel_fine_wilf {m : Nat} (R : Nat → Nat → Prop)
    (hrefl : ∀ a, a < m → R a a)
    (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {p q : Nat}
    (hp : ∀ j, j + p < m → R j (j + p))
    (hq : ∀ j, j + q < m → R j (j + q))
    (hp0 : 0 < p) (hq0 : 0 < q) (hlen : p + q - Nat.gcd p q ≤ m) :
    ∀ j, j + Nat.gcd p q < m → R j (j + Nat.gcd p q) :=
  r1_rel_fine_wilf_aux (p + q) m R hrefl hsymm htrans p q (Nat.le_refl _) hp hq hp0 hq0 hlen

private theorem r1_rel_fine_wilf_mod {m : Nat} (R : Nat → Nat → Prop)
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
    r1_rel_fine_wilf R hrefl hsymm htrans hp hq hp0 hq0 hlen
  have hle : ∀ a b, a ≤ b → b < m → a % d = b % d → R a b := by
    intro a b hab hb hmod
    have ha_div := Nat.div_add_mod a d
    have hb_div := Nat.div_add_mod b d
    have hdiff : b - a = (b / d - a / d) * d := by
      rw [Nat.mul_sub_right_distrib]
      have h1 : d * (a / d) = (a / d) * d := Nat.mul_comm _ _
      have h2 : d * (b / d) = (b / d) * d := Nat.mul_comm _ _
      omega
    have hmul := r1_rel_add_mul R hrefl htrans hd_rel (b / d - a / d) a (by rw [← hdiff]; omega)
    have heq : a + (b / d - a / d) * d = b := by rw [← hdiff]; omega
    rwa [heq] at hmul
  intro a b ha hb hmod
  by_cases hab : a ≤ b
  · exact hle a b hab hb hmod
  · exact hsymm _ _ (hle b a (by omega) ha hmod.symm)

private theorem r1YSim_add_mul_period {mY bound step q₀ q₁ : Nat}
    (u k : Nat) (huk : u + k * q₀ < mY) :
    R1YSim mY bound step q₀ q₁ u (u + k * q₀) := by
  induction k generalizing u with
  | zero => simpa using R1YSim.refl (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁) (by omega)
  | succ k ih =>
    have hmul : (k + 1) * q₀ = q₀ + k * q₀ := by rw [Nat.succ_mul]; omega
    have h1 : R1YSim mY bound step q₀ q₁ u (u + q₀) := .q0 (by rw [hmul] at huk; omega)
    have h2 := ih (u + q₀) (by rw [hmul] at huk; omega)
    have heq : u + q₀ + k * q₀ = u + (k + 1) * q₀ := by rw [hmul]; omega
    rw [heq] at h2
    exact h1.trans h2

private theorem r1YSim_shift_ge_bound {mY bound step q₀ q₁ : Nat}
    (hq0_pos : 0 < q₀) (hbnd_q0 : bound + q₀ < mY) {u : Nat} (hub : u < bound) :
    ∃ k : Nat, bound ≤ u + k * q₀ ∧ u + k * q₀ < bound + q₀ ∧
      R1YSim mY bound step q₀ q₁ u (u + k * q₀) := by
  have hex : ∃ k : Nat, k ≤ bound ∧ bound ≤ u + k * q₀ := ⟨bound, Nat.le_refl _, by
    have : bound ≤ bound * q₀ := Nat.le_mul_of_pos_right bound hq0_pos
    omega⟩
  obtain ⟨k, _, hk_ge, hk_min⟩ := r1_exists_min_nat (fun k => bound ≤ u + k * q₀) bound hex
  have hk_pos : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk_ge; omega
    · omega
  have hkm1 : u + (k - 1) * q₀ < bound :=
    Nat.lt_of_not_le fun hge => hk_min (k - 1) (by omega) hge
  have hk_lt : u + k * q₀ < bound + q₀ := by
    have hmul : k * q₀ = (k - 1) * q₀ + q₀ := by
      have h1 : (k - 1).succ * q₀ = (k - 1) * q₀ + q₀ := Nat.succ_mul (k - 1) q₀
      have hkeq : (k - 1).succ = k := by omega
      rwa [hkeq] at h1
    omega
  exact ⟨k, hk_ge, hk_lt, r1YSim_add_mul_period u k (by omega)⟩

private theorem r1_hno_k_c3_open2_step_le_x_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound x j_lo j_hi p₁ q₀ : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hs_pos : 0 < step) (hs_le_x : step ≤ x)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp1_pos : 0 < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hq0_pos : 0 < q₀) (hq0_fm : FullMatch1 Y q₀)
    (hq0_min : ∀ q' : Nat, 0 < q' → q' < q₀ → ¬ FullMatch1 Y q') :
    Blocks2 (r1X' pX X) Y c := by
  have hq0_le_p1 : q₀ ≤ p₁ := Nat.le_of_not_lt fun hlt => hq0_min p₁ hp1_pos hlt hp1_fm
  have hfit : bound + q₀ + step ≤ mY := by omega
  refine Or.inr (Or.inl ⟨step, hs_pos, by omega, ?_, ⟨j_lo, by omega, ?_⟩⟩)
  · intro u hu
    have hsim : R1YSim mY bound step q₀ p₁ u (u + step) := by
      by_cases hbu : bound ≤ u
      · exact .hall hbu hu
      · obtain ⟨k, hk_ge, hk_lt, h1⟩ :=
          r1YSim_shift_ge_bound (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := p₁)
            hq0_pos (by omega) (Nat.lt_of_not_le hbu)
        have h2 : R1YSim mY bound step q₀ p₁ (u + k * q₀) (u + k * q₀ + step) :=
          .hall hk_ge (by omega)
        have h3 : R1YSim mY bound step q₀ p₁ (u + step) (u + step + k * q₀) :=
          r1YSim_add_mul_period (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := p₁)
            (u + step) k (by omega)
        have heq : u + k * q₀ + step = u + step + k * q₀ := by omega
        rw [heq] at h2
        exact h1.trans (h2.trans h3.symm)
    have hbp := r1YSim_sound hnqY hq0_fm hp1_fm hall hsim (by omega) hu
    exact ⟨hbp.1, hbp.2.1, hbp.2.2⟩
  · have hidx : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hwY

private theorem r1_hno_k_c3_open2_fine_wilf_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound j_lo j_hi q₀ q₁ : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hq0_pos : 0 < q₀) (hq0_fm : FullMatch1 Y q₀) (hq1_fm : FullMatch1 Y q₁)
    (hbnd_q0 : bound + q₀ < mY) (hbnd_step : bound + step < mY)
    (hlen : q₀ + step - Nat.gcd q₀ step ≤ mY - bound) :
    Blocks2 (r1X' pX X) Y c := by
  let g := Nat.gcd q₀ step
  let R : Nat → Nat → Prop := fun a b => R1YSim mY bound step q₀ q₁ (bound + a) (bound + b)
  have hR_mod : ∀ a b, a < mY - bound → b < mY - bound → a % g = b % g → R a b :=
    r1_rel_fine_wilf_mod R
      (fun a ha => .refl (by omega))
      (fun a b h => .symm h)
      (fun a b c h1 h2 => .trans h1 h2)
      (fun j hj => by
        have heq : bound + (j + q₀) = (bound + j) + q₀ := by omega
        dsimp [R]; rw [heq]; exact .q0 (by omega))
      (fun j hj => by
        have heq : bound + (j + step) = (bound + j) + step := by omega
        dsimp [R]; rw [heq]; exact .hall (by omega) (by omega))
      hq0_pos hs_pos hlen
  refine Or.inr (Or.inl ⟨step, hs_pos, by omega, ?_, ⟨j_lo, by omega, ?_⟩⟩)
  · intro u hu
    have hsim : R1YSim mY bound step q₀ q₁ u (u + step) := by
      by_cases hbu : bound ≤ u
      · exact .hall hbu hu
      · obtain ⟨k₁, hk1_ge, hk1_lt, h1⟩ :=
          r1YSim_shift_ge_bound (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁)
            hq0_pos hbnd_q0 (Nat.lt_of_not_le hbu)
        rcases Nat.gcd_dvd_left q₀ step with ⟨a, ha⟩
        rcases Nat.gcd_dvd_right q₀ step with ⟨b, hb⟩
        have ha' : q₀ = a * g := by dsimp [g]; rw [Nat.mul_comm]; exact ha
        have hb' : step = b * g := by dsimp [g]; rw [Nat.mul_comm]; exact hb
        by_cases hbus : bound ≤ u + step
        · have hw_mod : (u + k₁ * q₀ - bound) % g = (u + step - bound) % g := by
            have hk1q : k₁ * q₀ = (k₁ * a) * g := by rw [ha', Nat.mul_assoc]
            have h1e : u + k₁ * q₀ - bound + step = (u + step - bound) + (k₁ * a) * g := by
              rw [← hk1q]; omega
            have h3e : u + k₁ * q₀ - bound + step = (u + k₁ * q₀ - bound) + b * g := by
              rw [← hb']
            have hm1 : (u + k₁ * q₀ - bound + step) % g = (u + step - bound) % g := by
              rw [h1e, Nat.add_mul_mod_self_right]
            have hm2 : (u + k₁ * q₀ - bound + step) % g = (u + k₁ * q₀ - bound) % g := by
              rw [h3e, Nat.add_mul_mod_self_right]
            rw [← hm2, hm1]
          have hmid := hR_mod (u + k₁ * q₀ - bound) (u + step - bound) (by omega) (by omega) hw_mod
          dsimp [R] at hmid
          have ha1 : bound + (u + k₁ * q₀ - bound) = u + k₁ * q₀ := by omega
          have hb1 : bound + (u + step - bound) = u + step := by omega
          rw [ha1, hb1] at hmid
          exact h1.trans hmid
        · obtain ⟨k₂, hk2_ge, hk2_lt, h2⟩ :=
            r1YSim_shift_ge_bound (mY := mY) (bound := bound) (step := step) (q₀ := q₀) (q₁ := q₁)
              hq0_pos hbnd_q0 (Nat.lt_of_not_le hbus)
          have hw_mod : (u + k₁ * q₀ - bound) % g = ((u + step) + k₂ * q₀ - bound) % g := by
            have hk1q : k₁ * q₀ = (k₁ * a) * g := by rw [ha', Nat.mul_assoc]
            have hk2q : k₂ * q₀ = (k₂ * a) * g := by rw [ha', Nat.mul_assoc]
            have h1e : u + k₁ * q₀ - bound + (step + k₂ * q₀) =
                ((u + step) + k₂ * q₀ - bound) + (k₁ * a) * g := by
              rw [← hk1q]; omega
            have h2e : u + k₁ * q₀ - bound + (step + k₂ * q₀) =
                (u + k₁ * q₀ - bound) + (b + k₂ * a) * g := by
              have hsg : step + k₂ * q₀ = (b + k₂ * a) * g := by
                rw [Nat.add_mul, ← hb', ← hk2q]
              rw [hsg]
            have hm1 : (u + k₁ * q₀ - bound + (step + k₂ * q₀)) % g =
                ((u + step) + k₂ * q₀ - bound) % g := by
              rw [h1e, Nat.add_mul_mod_self_right]
            have hm2 : (u + k₁ * q₀ - bound + (step + k₂ * q₀)) % g =
                (u + k₁ * q₀ - bound) % g := by
              rw [h2e, Nat.add_mul_mod_self_right]
            rw [← hm2, hm1]
          have hmid := hR_mod (u + k₁ * q₀ - bound) ((u + step) + k₂ * q₀ - bound)
            (by omega) (by omega) hw_mod
          dsimp [R] at hmid
          have ha1 : bound + (u + k₁ * q₀ - bound) = u + k₁ * q₀ := by omega
          have hb1 : bound + ((u + step) + k₂ * q₀ - bound) = (u + step) + k₂ * q₀ := by omega
          rw [ha1, hb1] at hmid
          exact h1.trans (hmid.trans h2.symm)
    have hbp := r1YSim_sound hnqY hq0_fm hq1_fm hall hsim (by omega) hu
    exact ⟨hbp.1, hbp.2.1, hbp.2.2⟩
  · have hidx : (⟨j_lo + step, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hwY

private theorem r1_hno_k_c3_gap_cross_y_eq {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {dL : Int}
    (hmy : mY ≤ mX)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    {i j₁ j₂ : Nat} (hi_ge : mX - pX ≤ i) (hi_lt : i < pX)
    (hj₁ : j₁ < mY) (hj₂ : j₂ < mY) {d₁ d₂ : Int}
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hrel1 : (i : Int) - d₁ = (j₁ : Int)) (hrel2 : (i : Int) - d₂ = (j₂ : Int)) :
    R1YEq Y j₁ j₂ := by
  have hneg_eq : ∀ (d : Int) (j : Nat), d < 0 → FullMatchCross X Y d →
      j < mY → (i : Int) - d = (j : Int) → d = dL := by
    intro d j hd_neg hfc hj hrel
    apply Classical.byContradiction
    intro hne
    by_cases hgap : HitsGap mX mY pX d
    · obtain ⟨_, _, _, i_st, hi_st_lt, hX_st⟩ := hXX
      have hi_st_lt_gap : i_st < mX - pX := by omega
      have hjst_lt : (i_st : Int) - d < (mY : Int) := by omega
      have hjst_nonneg : 0 ≤ (i_st : Int) - d := by omega
      let j_st : Nat := ((i_st : Int) - d).toNat
      have hjst_mY : j_st < mY := by omega
      have hrel_st : (i_st : Int) - d = (j_st : Int) := by omega
      have hY_st : Y ⟨j_st, hjst_mY⟩ = .star :=
        (hfc.2 i_st (by omega) j_st hjst_mY hrel_st).symm.trans hX_st
      have hsc_d : StarCrossShift X Y d :=
        ⟨hfc, ⟨i_st, by omega⟩, ⟨j_st, hjst_mY⟩, by dsimp; omega, hX_st, hY_st⟩
      have hsame : SameRegion mX mY d dL := Or.inl ⟨hd_neg, hdL_neg⟩
      rcases Int.lt_trichotomy d dL with hlt | heq | hgt
      · exact hgap_uniq d dL hlt hsc_d hsc_dL hgap hgap_dL hsame
      · exact hne heq
      · exact hgap_uniq dL d hgt hsc_dL hsc_d hgap_dL hgap (Or.inl ⟨hdL_neg, hd_neg⟩)
    · have hpX_pos : 1 ≤ pX := by have := hXX.1; omega
      have hnot2 : ¬ (mX - pX : Int) ≤ d + (mY : Int) - 1 := by
        intro h2
        exact hgap ⟨by omega, h2⟩
      omega
  have hlt_case : ∀ (d₁ d₂ : Int) (j₁ j₂ : Nat), d₁ < d₂ →
      FullMatchCross X Y d₁ → FullMatchCross X Y d₂ →
      j₁ < mY → j₂ < mY → (i : Int) - d₁ = (j₁ : Int) → (i : Int) - d₂ = (j₂ : Int) →
      R1YEq Y j₁ j₂ := by
    intro d₁ d₂ j₁' j₂' hd12 hfc1' hfc2' hj1' hj2' hrel1' hrel2'
    have hfm : FullMatch1 Y (d₂ - d₁).toNat := by
      by_cases hsame : SameRegion mX mY d₁ d₂
      · rcases hsame with ⟨hd1n, hd2n⟩ | ⟨hd1_0, hd1_le, hd2_0, hd2_le⟩ | ⟨hd1_gt, hd2_gt⟩
        · have he1 := hneg_eq d₁ j₁' hd1n hfc1' hj1' hrel1'
          have he2 := hneg_eq d₂ j₂' hd2n hfc2' hj2' hrel2'
          omega
        · intro u hu
          let iu : Nat := ((u : Int) + d₂).toNat
          have hiu_mX : iu < mX := by omega
          have hrel_u2 : (iu : Int) - d₂ = (u : Int) := by omega
          have hrel_u1 : (iu : Int) - d₁ = ((u + (d₂ - d₁).toNat : Nat) : Int) := by omega
          have he2 := hfc2'.2 iu hiu_mX u (by omega) hrel_u2
          have he1 := hfc1'.2 iu hiu_mX (u + (d₂ - d₁).toNat) hu hrel_u1
          exact he2.symm.trans he1
        · have hsc_reg3 : ∀ (d : Int) (j : Nat), (mX : Int) - mY < d → FullMatchCross X Y d →
              j < mY → (i : Int) - d = (j : Int) → StarCrossShift X Y d ∧ HitsGap mX mY pX d := by
            intro d j hd_gt hfc hj hrel
            have hgap : HitsGap mX mY pX d := ⟨by omega, by omega⟩
            obtain ⟨hd1_pX, _, hpX_fm, i_st, hi_st_lt, hX_st⟩ := hXX
            have hX_st2 : X ⟨i_st + pX, hi_st_lt⟩ = .star := by
              have hfm_i := hpX_fm i_st hi_st_lt
              have hidx : (⟨i_st, by omega⟩ : Fin mX) = ⟨i_st, by omega⟩ := rfl
              exact hfm_i.symm.trans hX_st
            have hi_st_pX : i_st < mX - pX := by omega
            have hjst_pos : 0 ≤ (i_st + pX : Int) - d := by omega
            have hjst_mY_int : (i_st + pX : Int) - d < (mY : Int) := by omega
            let j_st : Nat := ((i_st + pX : Int) - d).toNat
            have hjst_mY : j_st < mY := by omega
            have hrel_st : ((i_st + pX : Nat) : Int) - d = (j_st : Int) := by omega
            have hY_st : Y ⟨j_st, hjst_mY⟩ = .star :=
              (hfc.2 (i_st + pX) hi_st_lt j_st hjst_mY hrel_st).symm.trans hX_st2
            exact ⟨⟨hfc, ⟨i_st + pX, hi_st_lt⟩, ⟨j_st, hjst_mY⟩, by dsimp; omega, hX_st2, hY_st⟩, hgap⟩
          obtain ⟨hsc1, hgp1⟩ := hsc_reg3 d₁ j₁' hd1_gt hfc1' hj1' hrel1'
          obtain ⟨hsc2, hgp2⟩ := hsc_reg3 d₂ j₂' hd2_gt hfc2' hj2' hrel2'
          exact False.elim (hgap_uniq d₁ d₂ hd12 hsc1 hsc2 hgp1 hgp2 (Or.inr (Or.inr ⟨hd1_gt, hd2_gt⟩)))
      · exact fullMatchCross_diff_region_makes_fmY hmy hd12 hfc1' hfc2' hsame
    have hp0 : 0 < (d₂ - d₁).toNat := by omega
    have hpmY : (d₂ - d₁).toNat < mY := by omega
    have hj_add : j₂' + (d₂ - d₁).toNat = j₁' := by omega
    have hst := R1YEq.step hp0 hpmY hfm (j := j₂') (by omega)
    have hst' : R1YEq Y j₂' j₁' := by
      have heq := hj_add
      rwa [heq] at hst
    exact hst'.symm
  by_cases heq : d₁ = d₂
  · subst heq
    have hjeq : j₁ = j₂ := by omega
    subst hjeq
    exact .refl hj₁
  · rcases Int.lt_trichotomy d₁ d₂ with hlt | h_eq | hgt
    · exact hlt_case d₁ d₂ j₁ j₂ hlt hfc1 hfc2 hj₁ hj₂ hrel1 hrel2
    · exact absurd h_eq heq
    · exact (hlt_case d₂ d₁ j₂ j₁ hgt hfc2 hfc1 hj₂ hj₁ hrel2 hrel1).symm

private def R1OrbFullC3 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar pX j₀ : Nat) (z : VSlot mX mY) : Prop :=
  match z with
  | .inr j => dstar < j.val ∧ j.val < mY - 1 - dstar ∧ R1YEq Y j.val j₀
  | .inl i => mX - pX ≤ i.val ∧ i.val < pX ∧
      ∃ (j : Nat) (d : Int), j < mY ∧ R1YEq Y j j₀ ∧ FullMatchCross X Y d ∧ (i.val : Int) - d = (j : Int)

private theorem r1_hno_k_c3_orb_full_step_exit {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {j₀ : Nat} {dL : Int}
    (hmy : mY ≤ mX) (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    {v w' : VSlot mX mY} (hv_Q : R1OrbFullC3 X Y dstar pX j₀ v)
    (he : FullMatchEdge X Y v w') (hnqw : ¬ R1OrbFullC3 X Y dstar pX j₀ w') :
    (∃ j_w : Nat, (j_w ≤ dstar ∨ mY - 1 - dstar ≤ j_w) ∧ j_w < mY ∧ R1YEq Y j_w j₀) ∨
    (∃ (j i : Nat) (d : Int), j < mY ∧ i < mX ∧ (i < mX - pX ∨ pX ≤ i) ∧
      R1YEq Y j j₀ ∧ FullMatchCross X Y d ∧ (i : Int) - d = (j : Int)) := by
  cases v with
  | inr j =>
    rcases hv_Q with ⟨_, _, hj_eq⟩
    rcases he with ⟨i₁, i₂, p, _, _, _, ⟨huv, _⟩ | ⟨huv, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjp, ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩⟩ |
        ⟨i, j', d, hfc, hrel, ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩⟩
    · cases huv
    · cases huv
    · cases huv1; cases huv2
      have hpmY : p < mY := by omega
      have hst := R1YEq.step hp0 hpmY hfm (j := j.val) (by omega)
      have hj2_eq : R1YEq Y j₂.val j₀ := by
        have hstep : R1YEq Y j₂.val j.val := by
          have heq : j.val + p = j₂.val := by omega
          rw [← heq]; exact hst.symm
        exact hstep.trans hj_eq
      have hbound : j₂.val ≤ dstar ∨ mY - 1 - dstar ≤ j₂.val :=
        Classical.byContradiction fun hnot => hnqw ⟨by omega, by omega, hj2_eq⟩
      exact Or.inl ⟨j₂.val, hbound, j₂.isLt, hj2_eq⟩
    · cases huv1; cases huv2
      have hpmY : p < mY := by omega
      have hst := R1YEq.step hp0 hpmY hfm (j := j₁.val) (by omega)
      have hj1_eq : R1YEq Y j₁.val j₀ := by
        have hstep : R1YEq Y j₁.val j.val := by
          have heq : j₁.val + p = j.val := by omega
          rw [← heq]; exact hst
        exact hstep.trans hj_eq
      have hbound : j₁.val ≤ dstar ∨ mY - 1 - dstar ≤ j₁.val :=
        Classical.byContradiction fun hnot => hnqw ⟨by omega, by omega, hj1_eq⟩
      exact Or.inl ⟨j₁.val, hbound, j₁.isLt, hj1_eq⟩
    · cases huv1
    · cases huv1; cases huv2
      have hi_out : i.val < mX - pX ∨ pX ≤ i.val :=
        Classical.byContradiction fun hnot =>
          hnqw ⟨by omega, by omega, j.val, d, j.isLt, hj_eq, hfc, hrel⟩
      exact Or.inr ⟨j.val, i.val, d, j.isLt, i.isLt, hi_out, hj_eq, hfc, hrel⟩
  | inl i =>
    rcases hv_Q with ⟨hi_ge, hi_lt, j₁, d₁, hj1_mY, hj1_eq, hfc1, hrel1⟩
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hip, ⟨huv1, _⟩ | ⟨huv1, _⟩⟩ |
        ⟨j₁', j₂', p, _, _, _, ⟨huv, _⟩ | ⟨huv, _⟩⟩ |
        ⟨i', j₂, d₂, hfc2, hrel2, ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩⟩
    · cases huv1
      have hno := r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hp0 hfm hip
      exact False.elim (hno.1 rfl)
    · cases huv1
      have hno := r1_gap_no_fmX_edge hpX_min hi_ge hi_lt hp0 hfm hip
      exact False.elim (hno.2 rfl)
    · cases huv
    · cases huv
    · cases huv1; cases huv2
      have hj2_eq1 : R1YEq Y j₁ j₂.val :=
        r1_hno_k_c3_gap_cross_y_eq hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
          hi_ge hi_lt hj1_mY j₂.isLt hfc1 hfc2 hrel1 hrel2
      have hj2_eq : R1YEq Y j₂.val j₀ := hj2_eq1.symm.trans hj1_eq
      have hbound : j₂.val ≤ dstar ∨ mY - 1 - dstar ≤ j₂.val :=
        Classical.byContradiction fun hnot => hnqw ⟨by omega, by omega, hj2_eq⟩
      exact Or.inl ⟨j₂.val, hbound, j₂.isLt, hj2_eq⟩
    · cases huv1

private theorem r1_hno_k_c3_orb_full_exits {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {j₀ : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hj0_lt : j₀ < mY) (hj0_lo : dstar < j₀) (hj0_hi : j₀ < mY - 1 - dstar)
    (hj0_col : Y ⟨j₀, hj0_lt⟩ = .col c) (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) :
    (∃ j_w : Nat, (j_w ≤ dstar ∨ mY - 1 - dstar ≤ j_w) ∧ j_w < mY ∧ R1YEq Y j_w j₀) ∨
    (∃ (j i : Nat) (d : Int), j < mY ∧ i < mX ∧ (i < mX - pX ∨ pX ≤ i) ∧
      R1YEq Y j j₀ ∧ FullMatchCross X Y d ∧ (i : Int) - d = (j : Int)) := by
  have hQ_gt : ∀ z : VSlot mX mY, R1OrbFullC3 X Y dstar pX j₀ z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inr j =>
      rcases hz with ⟨h1, h2, _⟩
      dsimp [vslotDist2, slotDist]; omega
    | inl i =>
      rcases hz with ⟨hi1, hi2, _⟩
      have hpX_ub : pX ≤ mX - 2 * dstar - 1 := hXX.2.1
      dsimp [vslotDist2, slotDist]; omega
  have hw_Q : R1OrbFullC3 X Y dstar pX j₀ (.inr ⟨j₀, hj0_lt⟩) :=
    ⟨hj0_lo, hj0_hi, .refl hj0_lt⟩
  have hreach_j0 : Reach2 X Y dstar (.inr ⟨j₀, hj0_lt⟩) := by
    apply hinv.hreach (.inr ⟨j₀, hj0_lt⟩)
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl hj0_col
    · exact Or.inr (Or.inl hj0_col)
    · exact Or.inr (Or.inr (Or.inl hj0_col))
    · exact Or.inr (Or.inr (Or.inr hj0_col))
  obtain ⟨v, w', hpath, he, hnqw, _⟩ :=
    r1_reach2_exit_edge hreach_j0 (R1OrbFullC3 X Y dstar pX j₀) hQ_gt hw_Q
  have hv_Q := r1_edgePath_end hpath
  exact r1_hno_k_c3_orb_full_step_exit hmy hpX_min hXX hgap_uniq hsc_dL hdL_neg hgap_dL
    hv_Q he hnqw

private theorem r1_hno_k_c3_orb_star_exits {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    {j₀ : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hj0_lt : j₀ < mY) (hj0_lo : dstar < j₀) (hj0_hi : j₀ < mY - 1 - dstar)
    (hj0_st : Y ⟨j₀, hj0_lt⟩ = .star) :
    (∃ j_w : Nat, (j_w = dstar ∨ j_w = mY - 1 - dstar) ∧ j_w < mY ∧ R1YEq Y j_w j₀) ∨
    (∃ (j i : Nat) (d : Int), j < mY ∧ i < mX ∧ (i < mX - pX ∨ pX ≤ i) ∧
      R1YEq Y j j₀ ∧ StarCrossShift X Y d ∧ (i : Int) - d = (j : Int)) := by
  have hQ_gt : ∀ z : VSlot mX mY, R1OrbFullC3 X Y dstar pX j₀ z → dstar < vslotDist2 mX mY z := by
    intro z hz
    cases z with
    | inr j =>
      rcases hz with ⟨h1, h2, _⟩
      dsimp [vslotDist2, slotDist]; omega
    | inl i =>
      rcases hz with ⟨hi1, hi2, _⟩
      have hpX_ub : pX ≤ mX - 2 * dstar - 1 := hXX.2.1
      dsimp [vslotDist2, slotDist]; omega
  have hw_Q : R1OrbFullC3 X Y dstar pX j₀ (.inr ⟨j₀, hj0_lt⟩) :=
    ⟨hj0_lo, hj0_hi, .refl hj0_lt⟩
  obtain ⟨t, ht_st, ht_dist⟩ := hinv.hmin.1
  have hsc := hinv.hsconn (.inr ⟨j₀, hj0_lt⟩) t hj0_st ht_st
  have hnotQt : ¬ R1OrbFullC3 X Y dstar pX j₀ t := fun hQt => by
    have := hQ_gt t hQt; omega
  obtain ⟨v, w', hpath, he, hnqw, _, _⟩ :=
    r1_starConn_exit_edge hsc (R1OrbFullC3 X Y dstar pX j₀) hw_Q hnotQt
  have hv_Q := r1_edgePath_end hpath
  rcases r1_hno_k_c3_orb_full_step_exit hmy hpX_min hXX hgap_uniq hsc_dL hdL_neg hgap_dL
      hv_Q he hnqw with ⟨j_w, hbd, hjw_lt, hjw_eq⟩ | ⟨j, i, d, hj, hi, hio, hjeq, hfc, hrel⟩
  · have hYw_st : Y ⟨j_w, hjw_lt⟩ = .star :=
      (r1YEq_sound hjw_eq hjw_lt hj0_lt).trans hj0_st
    have hdist_ge : dstar ≤ vslotDist2 mX mY (.inr ⟨j_w, hjw_lt⟩) :=
      hinv.hmin.2 (.inr ⟨j_w, hjw_lt⟩) hYw_st
    dsimp [vslotDist2, slotDist] at hdist_ge
    rcases hbd with h1 | h2
    · exact Or.inl ⟨j_w, Or.inl (by omega), hjw_lt, hjw_eq⟩
    · exact Or.inl ⟨j_w, Or.inr (by omega), hjw_lt, hjw_eq⟩
  · have hYj_st : Y ⟨j, hj⟩ = .star :=
      (r1YEq_sound hjeq hj hj0_lt).trans hj0_st
    have hXi_st : X ⟨i, hi⟩ = .star :=
      (hfc.2 i hi j hj hrel).trans hYj_st
    exact Or.inr ⟨j, i, d, hj, hi, hio, hjeq,
      ⟨hfc, ⟨i, hi⟩, ⟨j, hj⟩, by dsimp; omega, hXi_st, hYj_st⟩, hrel⟩

private theorem r1_hno_k_c3_b1_ec_jhi_absurd {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {step bound x j_lo j_hi p₁ i : Nat} {delta dL d : Int}
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY,
      R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int))
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = (j_lo : Int))
    (hp1_gt : step < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hxj_lt : j_hi + (mX - pX) < mY)
    (hX_per : ∀ (u : Nat) (_ : u < x), X ⟨u, by omega⟩ = X ⟨u + (p₁ - step), by omega⟩)
    (hi_mX : i < mX) (hio : i < mX - pX ∨ pX ≤ i)
    (hfc : FullMatchCross X Y d) (hrel : (i : Int) - d = (j_hi : Int))
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  by_cases hd_lt : d < dL
  · rcases hio with hi_gap | hi_pX
    · exact r1_hno_k_c3_b1_open2_neg_cross hmy hj_hi hjlo_eq hj_rel hwY hp1_gt hp1_fm hjlp
        hX_per hfc hi_mX (by omega) (by omega)
    · rw [hbnd_dL] at hd_lt; omega
  · by_cases hd_eq : d = dL
    · rw [hd_eq, hbnd_dL] at hrel; omega
    · by_cases hd_neg : d < 0
      · exact r1_no_cross_between_dL_0 hmy hXX hgap_uniq hsc_dL hdL_neg hgap_dL
          (by omega) hd_neg hfc
      · by_cases hd_le : d ≤ (x : Int)
        · exact hnb (r1_blocksCross_of_nonneg_d_le_wit hmy hbc hdel_neg (by omega) hfc
            (by omega) (by omega) hrel_x (Or.inr hw) hd_le)
        · rcases hio with hi_gap | hi_pX
          · omega
          · exact hnb (Or.inr (Or.inr ⟨_, r1_hno_k_c3_b1_open2_pos_pX hpX_le hpX_fm hall hj_hi hjlo_eq hj_rel
              hx_ge hwY hxj_lt hfc hi_pX hi_mX (by omega)⟩))

private theorem r1_hno_k_c3_b1_open2_q0_le_x_blocks1 {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {step bound x j_lo j_hi p₁ q₀ : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hs_pos : 0 < step)
    (hall : ∀ j : Nat, bound ≤ j → ∀ hj : j + step < mY,
      R1BlockPair (Y ⟨j, by omega⟩) (Y ⟨j + step, hj⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hp1_gt : step < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hq0_pos : 0 < q₀) (hq0_fm : FullMatch1 Y q₀) (hq0_le : q₀ ≤ x) :
    Blocks2 (r1X' pX X) Y c := by
  have hg_pos : 0 < Nat.gcd q₀ step := Nat.gcd_pos_of_pos_left step hq0_pos
  have hlen : q₀ + step - Nat.gcd q₀ step ≤ mY - bound := by omega
  exact r1_hno_k_c3_open2_fine_wilf_blocks1 hnqY hs_pos hall hj_hi hj_rel hwY
    hq0_pos hq0_fm hp1_fm (by omega) (by omega) hlen

private theorem r1_hno_k_c3_b1_open2_jhi_lt_q0_absurd {mX mY q dstar pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi p₁ q₀ : Nat} {delta dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ q' : Nat, 0 < q' → q' < pX → ¬ FullMatch1 X q')
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hbc : BlocksCross X Y c delta) (hdel_neg : delta < 0)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY,
      R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hsc_dL : StarCrossShift X Y dL) (hdL_neg : dL < 0) (hgap_dL : HitsGap mX mY pX dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hmin_pref : ∀ (u : Nat) (_ : u < x), X ⟨u, by omega⟩ = Y ⟨u + bound, by omega⟩)
    (hwY : Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c)
    (hw : X ⟨x, by omega⟩ = .col c ∧ Y ⟨j_lo, by omega⟩ = .star)
    (hrel_x : (x : Int) - delta = (j_lo : Int))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp1_gt : step < p₁) (hp1_fm : FullMatch1 Y p₁) (hjlp : j_lo + p₁ < mY)
    (hq0_min : ∀ q' : Nat, 0 < q' → q' < q₀ → ¬ FullMatch1 Y q')
    (hjhi_lt_q0 : j_hi < q₀)
    (hno_c6 : ¬ (∃ m : Nat, 1 ≤ m ∧ m * (p₁ - step) ≤ x ∧ x - m * (p₁ - step) < mX - pX))
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  obtain ⟨_, hxj_lt, hjhi_shR, hX_per, _⟩ :=
    r1_hno_k_c3_b1_open2_bounds hmy hj_hi hjlo_eq hj_rel hbnd_dL hfcL hx_ge hmX'
      hmin_pref hwY.1 hp1_gt hp1_fm hjlp hno_c6
  have hs_pos : 0 < step := by
    by_cases h0 : step = 0
    · exfalso
      have hidx : (⟨j_lo, by omega⟩ : Fin mY) = ⟨j_hi, hj_hi⟩ := Fin.ext (show j_lo = j_hi by omega)
      have hbad := hwY.1
      rw [hidx, hwY.2] at hbad; cases hbad
    · omega
  have hjhi_lo : dstar < j_hi := by omega
  have hyeq_iff : ∀ a b : Nat, R1YEq Y a b → (a = j_hi ↔ b = j_hi) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | @step j p hp0 _ hfm hjp =>
      have hq0_le : q₀ ≤ p := Nat.le_of_not_lt fun hlt => hq0_min p hp0 hlt hfm
      have hno_fwd : mY ≤ j_hi + p :=
        r1_hno_k_c3_no_jhp_lt hs_pos (fun jj => hinv.hnq (.inr jj)) hall hj_hi hjlo_eq hj_rel
          hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref (Or.inl hwY) hp0 hfm hnb
      constructor <;> intro h <;> omega
  rcases r1_hno_k_c3_orb_full_exits hinv hmy hpX_min hXX hmX' hgap_uniq hsc_dL hdL_neg hgap_dL
      hj_hi hjhi_lo hjhi_shR hwY.2 hc with
    ⟨j_w, hbd, _, hyeq⟩ | ⟨j, i, d, _, hi_mX, hio, hyeq, hfc, hrel⟩
  · have heq : j_w = j_hi := (hyeq_iff j_w j_hi hyeq).mpr rfl
    omega
  · have heq : j = j_hi := (hyeq_iff j j_hi hyeq).mpr rfl
    exact r1_hno_k_c3_b1_ec_jhi_absurd hmy hpX_le hpX_fm hXX hgap_uniq hbc hdel_neg hall hj_hi
      hjlo_eq hj_rel hbnd_dL hsc_dL hdL_neg hgap_dL hx_ge hx_pX hwY hw hrel_x hp1_gt hp1_fm
      hjlp hxj_lt hX_per hi_mX hio hfc (by omega) hnb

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

private theorem r1_y_diff_of_periods_R {mY q : Nat} {Y : PWord mY q} {q₀ q₁ : Nat}
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁) (hlt : q₀ < q₁)
    (u k : Nat) (hlo : q₀ ≤ u) (hu : u < mY) (huk : k * (q₁ - q₀) ≤ u - q₀) :
    Y ⟨u, hu⟩ = Y ⟨u - k * (q₁ - q₀), by omega⟩ := by
  induction k generalizing u with
  | zero => exact congrArg Y (Fin.ext (by dsimp; omega))
  | succ k ih =>
    have hmul : (k + 1) * (q₁ - q₀) = (q₁ - q₀) + k * (q₁ - q₀) := by rw [Nat.succ_mul]; omega
    have hu1 : q₁ ≤ u := by omega
    have h1 := hq1 (u - q₁) (by omega)
    have h2 := hq0 (u - q₁) (by omega)
    have hidx1 : (⟨u - q₁ + q₁, by omega⟩ : Fin mY) = ⟨u, hu⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨u - q₁ + q₀, by omega⟩ : Fin mY) = ⟨u - (q₁ - q₀), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    rw [hidx2] at h2
    have hstep := h1.symm.trans h2
    have h3 := ih (u - (q₁ - q₀)) (by omega) (by omega) (by omega)
    have hidx3 : (⟨u - (q₁ - q₀) - k * (q₁ - q₀), by omega⟩ : Fin mY) =
        ⟨u - (k + 1) * (q₁ - q₀), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact hstep.trans (h3.trans (congrArg Y hidx3))

private theorem r1_y_eq_mod_d_L {mY q : Nat} {Y : PWord mY q} {q₀ q₁ : Nat}
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁) (hlt : q₀ < q₁) (hq1_mY : q₁ < mY)
    (a : Nat) (haq : a + q₀ < mY) (ha : a < mY) :
    Y ⟨a, ha⟩ = Y ⟨a % (q₁ - q₀), by
      have hd : 0 < q₁ - q₀ := by omega
      have hmod := Nat.mod_lt a hd
      omega⟩ := by
  have hd : 0 < q₁ - q₀ := by omega
  have hmod : a % (q₁ - q₀) < q₁ - q₀ := Nat.mod_lt a hd
  have hdiv : (a / (q₁ - q₀)) * (q₁ - q₀) + a % (q₁ - q₀) = a := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod a (q₁ - q₀)
  have hdiff := r1_y_diff_of_periods_L hq0 hq1 hlt (a % (q₁ - q₀)) (a / (q₁ - q₀)) (by omega)
  have hidx : (⟨a % (q₁ - q₀) + (a / (q₁ - q₀)) * (q₁ - q₀), by omega⟩ : Fin mY) = ⟨a, ha⟩ :=
    Fin.ext (by dsimp; omega)
  exact (hidx ▸ hdiff).symm

private theorem r1_y_eq_mod_d_R {mY q : Nat} {Y : PWord mY q} {q₀ q₁ : Nat}
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁) (hlt : q₀ < q₁) (hq1_mY : q₁ < mY)
    (b : Nat) (hbq : q₀ ≤ b) (hb : b < mY) :
    Y ⟨b, hb⟩ = Y ⟨(b - q₀) % (q₁ - q₀), by
      have hd : 0 < q₁ - q₀ := by omega
      have hmod := Nat.mod_lt (b - q₀) hd
      omega⟩ := by
  have hd : 0 < q₁ - q₀ := by omega
  have hmod : (b - q₀) % (q₁ - q₀) < q₁ - q₀ := Nat.mod_lt (b - q₀) hd
  have hdiv : ((b - q₀) / (q₁ - q₀)) * (q₁ - q₀) + (b - q₀) % (q₁ - q₀) = b - q₀ := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (b - q₀) (q₁ - q₀)
  have hdiff := r1_y_diff_of_periods_R hq0 hq1 hlt b ((b - q₀) / (q₁ - q₀)) hbq hb (by omega)
  have hidx : (⟨b - ((b - q₀) / (q₁ - q₀)) * (q₁ - q₀), by omega⟩ : Fin mY) =
      ⟨(b - q₀) % (q₁ - q₀) + q₀, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h1 : Y ⟨b, hb⟩ = Y ⟨(b - q₀) % (q₁ - q₀) + q₀, by omega⟩ := hdiff.trans (congrArg Y hidx)
  have h2 := hq0 ((b - q₀) % (q₁ - q₀)) (by omega)
  exact h1.trans (h2.symm.trans (congrArg Y (Fin.ext rfl)))

private theorem r1_y_eq_mod_d_overlap {mY q : Nat} {Y : PWord mY q} {q₀ q₁ : Nat}
    (hq0 : FullMatch1 Y q₀) (hq1 : FullMatch1 Y q₁) (hlt : q₀ < q₁) (hq1_mY : q₁ < mY)
    (u : Nat) (hu_lo : q₀ ≤ u) (hu_hi : u + q₀ < mY) :
    Y ⟨u % (q₁ - q₀), by
      have hd : 0 < q₁ - q₀ := by omega
      have hmod := Nat.mod_lt u hd
      omega⟩ =
    Y ⟨(u - q₀) % (q₁ - q₀), by
      have hd : 0 < q₁ - q₀ := by omega
      have hmod := Nat.mod_lt (u - q₀) hd
      omega⟩ :=
  (r1_y_eq_mod_d_L hq0 hq1 hlt hq1_mY u hu_hi (by omega)).symm.trans
    (r1_y_eq_mod_d_R hq0 hq1 hlt hq1_mY u hu_lo (by omega))

private theorem r1_y_ne_star_prefix {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (j : Nat) (hj_d : j < dstar) (hj_lt : j < mY) : Y ⟨j, hj_lt⟩ ≠ .star := by
  intro hst
  have hd : vslotDist2 mX mY (.inr ⟨j, hj_lt⟩) < dstar := by
    dsimp [vslotDist2, slotDist]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hj_d
  have hgt := hinv.hmin.2 (.inr ⟨j, hj_lt⟩) hst
  omega

private theorem r1_y_ne_star_suffix {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (j : Nat) (hj_d : mY - dstar ≤ j) (hj_lt : j < mY) : Y ⟨j, hj_lt⟩ ≠ .star := by
  intro hst
  have hd : vslotDist2 mX mY (.inr ⟨j, hj_lt⟩) < dstar := by
    dsimp [vslotDist2, slotDist]
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hgt := hinv.hmin.2 (.inr ⟨j, hj_lt⟩) hst
  omega

private theorem r1_y_ne_star_bound {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} {x bound : Nat}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hx_mX : x ≤ mX) (hx_mY : x + bound ≤ mY)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hdx : dstar ≤ x) (u : Nat) (hu_d : u < dstar) : Y ⟨u + bound, by omega⟩ ≠ .star := by
  have hu_x : u < x := by omega
  rw [← hmin_pref u hu_x]
  intro hst
  have hd : vslotDist2 mX mY (.inl ⟨u, by omega⟩) < dstar := by
    dsimp [vslotDist2, slotDist]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hu_d
  have hgt := hinv.hmin.2 (.inl ⟨u, by omega⟩) hst
  omega

private theorem r1_dvd_sub_of_mod_eq {d a b : Nat} (hle : b ≤ a) (h : a % d = b % d) : d ∣ a - b := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.mod_zero] at h
    exact ⟨0, by omega⟩
  · have ha : d * (a / d) + a % d = a := Nat.div_add_mod a d
    have hb : d * (b / d) + b % d = b := Nat.div_add_mod b d
    have hdiv : b / d ≤ a / d := Nat.div_le_div_right hle
    refine ⟨a / d - b / d, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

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

private theorem r1YEq_mod_of_div {mY q : Nat} {Y : PWord mY q} {q₀ a b : Nat}
    (hdiv_all : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → q₀ ∣ p)
    (h : R1YEq Y a b) : a % q₀ = b % q₀ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @step j p hp0 hpmY hfm _ =>
    obtain ⟨k, hk⟩ := hdiv_all p hp0 hpmY hfm
    rw [hk, Nat.add_mul_mod_self_left]

private theorem r1_hno_k_c3_caseB_div_absurd {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi q₀ : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step) (hbnd_pos : 1 ≤ bound)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hno_k : ∀ k : Nat, 1 ≤ k → k * step ≤ x → mX - pX ≤ x - k * step)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hno_open : ∀ p : Nat, step < p → FullMatch1 Y p → mY ≤ j_lo + p)
    (hq0_fm : FullMatch1 Y q₀)
    (hdiv_all : ∀ p : Nat, 0 < p → p < mY → FullMatch1 Y p → q₀ ∣ p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) : False := by
  have hnqY : ∀ j : Fin mY, Y j ≠ .qmark := fun j => hinv.hnq (.inr j)
  have hrem_step : mX - pX < step := r1_gap_lo_lt_step_of_hno_k hx_ge hs_pos hno_k
  have hjlo_rem : mX - pX ≤ j_lo ∧ j_lo + (mX - pX) ≤ mY := by omega
  rcases r1_hno_k_c3_T_exit hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hall hj_hi
      hjlo_eq hj_rel hx_ge hwY hc (Or.inl rfl) (by omega) hjlo_rem with hbl |
      ⟨j₀, v_ex, q_ex, _, _, _, _, _, hryeq_ex, hex_out⟩
  · exact hnb hbl
  · have hv_lt : v_ex < mY := (r1YEq_lt hryeq_ex).2
    have hmod_eq : j_lo % q₀ = v_ex % q₀ := r1YEq_mod_of_div hdiv_all hryeq_ex
    rcases hex_out with hv_lo | hv_hi
    · let p : Nat := j_lo - v_ex
      have hp0 : 0 < p := by dsimp [p]; omega
      have hpmY : p < mY := by dsimp [p]; omega
      have hdvd : q₀ ∣ p := r1_dvd_sub_of_mod_eq (by omega) hmod_eq
      have hfm : FullMatch1 Y p := fullMatch1_of_dvd hq0_fm hdvd
      exact hnb (r1_hno_k_fmY_safe_c3 hs_pos hnqY hall hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le
        hbnd_dL hfcL hmin_pref hwY hp0 hfm (Or.inr (Or.inl ⟨by dsimp [p]; omega, Or.inl (by dsimp [p]; omega)⟩)))
    · let p : Nat := v_ex - j_lo
      have hp0 : 0 < p := by dsimp [p]; omega
      have hpmY : p < mY := by dsimp [p]; omega
      have hdvd : q₀ ∣ p := r1_dvd_sub_of_mod_eq (by omega) hmod_eq.symm
      have hfm : FullMatch1 Y p := fullMatch1_of_dvd hq0_fm hdvd
      by_cases hgt : step < p
      · have hle := hno_open p hgt hfm
        dsimp [p] at hle
        omega
      · have hne : p ≠ step := fun heq => hnb (r1_hno_k_fmY_safe_c3 hs_pos hnqY hall hj_hi hjlo_eq hj_rel
          hx_ge hx_pX hpX_le hbnd_dL hfcL hmin_pref hwY hp0 hfm (Or.inl (heq ▸ Nat.dvd_refl step)))
        have hp_lt : p < step := by omega
        let d : Nat := step - p
        have hd_pos : 0 < d := by dsimp [d]; omega
        have hd_rem : d < mX - pX := by dsimp [d, p]; omega
        let m : Nat := x / d
        have hm1 : 1 ≤ m := Nat.div_pos (by omega) hd_pos
        have hmul : m * d ≤ x := Nat.div_mul_le_self x d
        have hdiv : m * d + x % d = x := by
          dsimp [m]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod x d
        have hmod : x % d < d := Nat.mod_lt x hd_pos
        exact hnb (r1_hno_k_fmY_safe_c3 hs_pos hnqY hall hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le
          hbnd_dL hfcL hmin_pref hwY hp0 hfm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hp_lt, m, hm1, hmul, by dsimp [m, d] at *; omega⟩)))))))

/-- Interval-shift relation: `R (a + u) (b + u)` holds for all `u < L`.
    Note `R1IV R a b 0` is vacuously true, making total overlap/FW lemmas branch-free. -/
private def R1IV (R : Nat → Nat → Prop) (a b L : Nat) : Prop :=
  ∀ u : Nat, u < L → R (a + u) (b + u)

private theorem r1IV_symm {R : Nat → Nat → Prop}
    (hsymm : ∀ {x y : Nat}, R x y → R y x) {a b L : Nat} (h : R1IV R a b L) :
    R1IV R b a L :=
  fun u hu => hsymm (h u hu)

private theorem r1IV_slice {R : Nat → Nat → Prop} {a b L : Nat}
    (h : R1IV R a b L) (off len : Nat) (hle : off + len ≤ L) :
    R1IV R (a + off) (b + off) len := fun u hu => by
  have ha : (a + off) + u = a + (off + u) := Nat.add_assoc a off u
  have hb : (b + off) + u = b + (off + u) := Nat.add_assoc b off u
  rw [ha, hb]
  exact h (off + u) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu off) hle)

private theorem r1IV_apply {R : Nat → Nat → Prop} {a b L : Nat}
    (h : R1IV R a b L) {k : Nat} (hak : a ≤ k) (hkL : k < a + L) :
    R k (b + (k - a)) := by
  have h1 := h (k - a) (by omega)
  have hka : a + (k - a) = k := by omega
  rwa [hka] at h1

private theorem r1IV_ov {R : Nat → Nat → Prop}
    (hsymm : ∀ {x y : Nat}, R x y → R y x)
    (htrans : ∀ {x y z : Nat}, R x y → R y z → R x z)
    {s₁ o₁ l₁ s₂ o₂ l₂ : Nat} (h₁ : R1IV R s₁ o₁ l₁) (h₂ : R1IV R s₂ o₂ l₂) :
    R1IV R (o₁ + (max s₁ s₂ - s₁)) (o₂ + (max s₁ s₂ - s₂))
      (min (s₁ + l₁) (s₂ + l₂) - max s₁ s₂) := by
  intro u hu
  let lo := max s₁ s₂
  have hlo1 : s₁ ≤ lo := Nat.le_max_left s₁ s₂
  have hlo2 : s₂ ≤ lo := Nat.le_max_right s₁ s₂
  have hu1 : (lo - s₁) + u < l₁ := by dsimp [lo] at *; omega
  have hu2 : (lo - s₂) + u < l₂ := by dsimp [lo] at *; omega
  have r1 := hsymm (h₁ ((lo - s₁) + u) hu1)
  have r2 := h₂ ((lo - s₂) + u) hu2
  have hs1 : s₁ + (lo - s₁ + u) = s₂ + (lo - s₂ + u) := by dsimp [lo]; omega
  have ho1 : o₁ + (lo - s₁ + u) = o₁ + (lo - s₁) + u := (Nat.add_assoc o₁ (lo - s₁) u).symm
  have ho2 : o₂ + (lo - s₂ + u) = o₂ + (lo - s₂) + u := (Nat.add_assoc o₂ (lo - s₂) u).symm
  rw [ho1, hs1] at r1
  rw [ho2] at r2
  exact htrans r1 r2

private theorem r1IV_merge {R : Nat → Nat → Prop} {a₁ a₂ d L₁ L₂ : Nat}
    (h₁ : R1IV R a₁ (a₁ + d) L₁) (h₂ : R1IV R a₂ (a₂ + d) L₂)
    (hle : a₁ ≤ a₂) (hov : a₂ ≤ a₁ + L₁) :
    R1IV R a₁ (a₁ + d) (max L₁ (a₂ + L₂ - a₁)) := by
  intro u hu
  by_cases hu1 : u < L₁
  · exact h₁ u hu1
  · have hu2 : a₁ + u - a₂ < L₂ := by omega
    have hstep := h₂ (a₁ + u - a₂) hu2
    have ha : a₂ + (a₁ + u - a₂) = a₁ + u := by omega
    have hb : a₂ + d + (a₁ + u - a₂) = a₁ + d + u := by omega
    rwa [ha, hb] at hstep

private theorem r1IV_add_mul {R : Nat → Nat → Prop}
    (hrefl : ∀ x : Nat, R x x)
    (htrans : ∀ {x y z : Nat}, R x y → R y z → R x z)
    {a d L : Nat} (h : R1IV R a (a + d) L) (t k : Nat)
    (hat : a ≤ t) (htk : t + k * d < a + L + d) :
    R t (t + k * d) := by
  induction k with
  | zero => simpa using hrefl t
  | succ k ih =>
    have hmul : (k + 1) * d = k * d + d := Nat.succ_mul k d
    have h1 := ih (by rw [hmul] at htk; omega)
    have hlt : t + k * d - a < L := by rw [hmul] at htk; omega
    have h2 := h (t + k * d - a) hlt
    have ha : a + (t + k * d - a) = t + k * d := by omega
    have hb : a + d + (t + k * d - a) = t + (k + 1) * d := by rw [hmul]; omega
    rw [ha, hb] at h2
    exact htrans h1 h2

private theorem r1IV_fw {R : Nat → Nat → Prop}
    (hrefl : ∀ x : Nat, R x x)
    (hsymm : ∀ {x y : Nat}, R x y → R y x)
    (htrans : ∀ {x y z : Nat}, R x y → R y z → R x z)
    {a₁ d₁ L₁ a₂ d₂ L₂ : Nat}
    (hd1 : 0 < d₁) (hd2 : 0 < d₂) (hL1 : 0 < L₁) (hL2 : 0 < L₂)
    (h₁ : R1IV R a₁ (a₁ + d₁) L₁) (h₂ : R1IV R a₂ (a₂ + d₂) L₂)
    (hlen : d₁ + d₂ - Nat.gcd d₁ d₂ ≤ min (a₁ + L₁ + d₁) (a₂ + L₂ + d₂) - max a₁ a₂) :
    R1IV R (max a₁ a₂) (max a₁ a₂ + Nat.gcd d₁ d₂)
      (min (a₁ + L₁ + d₁) (a₂ + L₂ + d₂) - max a₁ a₂ - Nat.gcd d₁ d₂) := by
  let lo := max a₁ a₂
  let hi := min (a₁ + L₁ + d₁) (a₂ + L₂ + d₂)
  let m := hi - lo
  let g := Nat.gcd d₁ d₂
  let R' : Nat → Nat → Prop := fun i j => R (lo + i) (lo + j)
  have hrefl' : ∀ i, R' i i := fun i => hrefl (lo + i)
  have hsymm' : ∀ i j, R' i j → R' j i := fun _ _ h => hsymm h
  have htrans' : ∀ i j k, R' i j → R' j k → R' i k := fun _ _ _ hxy hyz => htrans hxy hyz
  have hp1 : ∀ i, i + d₁ < m → R' i (i + d₁) := by
    intro i hi_lt
    have h_in : lo + i - a₁ < L₁ := by dsimp [lo, hi, m] at *; omega
    have hr := h₁ (lo + i - a₁) h_in
    have ha : a₁ + (lo + i - a₁) = lo + i := by dsimp [lo] at *; omega
    have hb : a₁ + d₁ + (lo + i - a₁) = lo + (i + d₁) := by dsimp [lo] at *; omega
    dsimp [R']; rwa [ha, hb] at hr
  have hp2 : ∀ i, i + d₂ < m → R' i (i + d₂) := by
    intro i hi_lt
    have h_in : lo + i - a₂ < L₂ := by dsimp [lo, hi, m] at *; omega
    have hr := h₂ (lo + i - a₂) h_in
    have ha : a₂ + (lo + i - a₂) = lo + i := by dsimp [lo] at *; omega
    have hb : a₂ + d₂ + (lo + i - a₂) = lo + (i + d₂) := by dsimp [lo] at *; omega
    dsimp [R']; rwa [ha, hb] at hr
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd1
  intro u hu
  have hu_m : u < m := by omega
  have hug_m : u + g < m := by omega
  have hmod : u % g = (u + g) % g := (Nat.add_mod_right u g).symm
  have hres := r1_rel_fine_wilf_mod R' (fun i _ => hrefl (lo + i)) (fun _ _ h => hsymm h)
    (fun _ _ _ h1 h2 => htrans h1 h2) hp1 hp2 hd1 hd2 hlen u (u + g) hu_m hug_m hmod
  dsimp [R'] at hres
  have hrhs : lo + (u + g) = lo + g + u := by omega
  rwa [hrhs] at hres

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

private theorem r1YEq_to_r1IV {mY q : Nat} {Y : PWord mY q} {p : Nat}
    (hp0 : 0 < p) (hp_lt : p < mY) (hfm : FullMatch1 Y p) :
    R1IV (R1YEq Y) 0 p (mY - p) := fun u hu => by
  have hu0 : 0 + u = u := Nat.zero_add u
  have hup : p + u = u + p := Nat.add_comm p u
  rw [hu0, hup]
  exact R1YEq.step hp0 hp_lt hfm (by omega)

/-- General similarity equivalence on `Fin mY` indices of `Y`, closed under both `R1YEq` and
    `R1BlockPair _ _ c` steps. -/
private inductive R1YSimEq {mY q : Nat} (Y : PWord mY q) (c : Fin q) : Nat → Nat → Prop
  | refl {a : Nat} (ha : a < mY) : R1YSimEq Y c a a
  | symm {a b : Nat} : R1YSimEq Y c a b → R1YSimEq Y c b a
  | trans {a b d : Nat} : R1YSimEq Y c a b → R1YSimEq Y c b d → R1YSimEq Y c a d
  | eq {a b : Nat} : R1YEq Y a b → R1YSimEq Y c a b
  | bp {a b : Nat} (ha : a < mY) (hb : b < mY)
      (h : R1BlockPair (Y ⟨a, ha⟩) (Y ⟨b, hb⟩) c) : R1YSimEq Y c a b

private theorem r1YSimEq_lt {mY q : Nat} {Y : PWord mY q} {c : Fin q} {a b : Nat}
    (h : R1YSimEq Y c a b) : a < mY ∧ b < mY := by
  induction h with
  | refl ha => exact ⟨ha, ha⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | eq heq => exact r1YEq_lt heq
  | bp ha hb _ => exact ⟨ha, hb⟩

private theorem r1YSimEq_sound {mY q : Nat} {Y : PWord mY q} {c : Fin q} {a b : Nat}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (h : R1YSimEq Y c a b) :
    ∀ (ha : a < mY) (hb : b < mY), R1BlockPair (Y ⟨a, ha⟩) (Y ⟨b, hb⟩) c := by
  induction h with
  | refl ha =>
    intro ha' hb'
    exact ⟨hnqY ⟨_, ha'⟩, hnqY ⟨_, hb'⟩, Or.inl rfl⟩
  | symm h ih =>
    intro hb ha
    rcases ih ha hb with ⟨h1, h2, hrel⟩
    refine ⟨h2, h1, ?_⟩
    rcases hrel with heq | ⟨hs, hc⟩ | ⟨hc, hs⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨hc, hs⟩)
    · exact Or.inr (Or.inl ⟨hs, hc⟩)
  | trans h1 h2 ih1 ih2 =>
    intro ha hd
    have hb : _ := (r1YSimEq_lt h1).2
    exact r1_blockPair_trans (ih1 ha hb) (ih2 hb hd)
  | eq heq =>
    intro ha hb
    exact ⟨hnqY ⟨_, ha⟩, hnqY ⟨_, hb⟩, Or.inl (r1YEq_sound heq ha hb)⟩
  | bp ha hb hbp =>
    intro ha' hb'
    exact hbp

private theorem r1YSimEq_to_r1IV_of_r1YEq {mY q : Nat} {Y : PWord mY q} {c : Fin q} {a b L : Nat}
    (h : R1IV (R1YEq Y) a b L) : R1IV (R1YSimEq Y c) a b L :=
  fun u hu => R1YSimEq.eq (h u hu)

private theorem r1YSimEq_hall_r1IV {mY q step bound : Nat} {Y : PWord mY q} {c : Fin q}
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY,
      R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c) :
    R1IV (R1YSimEq Y c) bound (bound + step) (mY - bound - step) := fun u hu => by
  have hbp := hall (bound + u) (by omega) (by omega)
  have hidx : bound + step + u = (bound + u) + step := by omega
  rw [hidx]
  exact R1YSimEq.bp (by omega) (by omega) hbp

private theorem r1YSimEq_blocks1_of_shift {mY q s : Nat} {Y : PWord mY q} {c : Fin q}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hs_pos : 0 < s) (hs_lt : s < mY)
    (hall_sim : R1IV (R1YSimEq Y c) 0 s (mY - s))
    (w : Nat) (hw : w + s < mY)
    (hpair : (Y ⟨w, by omega⟩ = .star ∧ Y ⟨w + s, hw⟩ = .col c) ∨
             (Y ⟨w, by omega⟩ = .col c ∧ Y ⟨w + s, hw⟩ = .star)) :
    Blocks1 Y c s := by
  refine ⟨hs_pos, hs_lt, fun j hj => ?_, w, hw, hpair⟩
  have hsim := hall_sim j (by omega)
  have hj0 : 0 + j = j := Nat.zero_add j
  have hjs : s + j = j + s := Nat.add_comm s j
  rw [hj0, hjs] at hsim
  exact r1YSimEq_sound hnqY hsim (by omega) hj

private theorem r1YSimEq_col_of_eq_star {mY q j_st a : Nat} {Y : PWord mY q} {c : Fin q}
    (hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hj_st : j_st < mY) (ha : a < mY)
    (hst : Y ⟨j_st, hj_st⟩ = .star) (hsim : R1YSimEq Y c j_st a) (hne : Y ⟨a, ha⟩ ≠ .star) :
    Y ⟨a, ha⟩ = .col c := by
  rcases r1YSimEq_sound hnqY hsim hj_st ha with ⟨_, _, heq | ⟨_, h2⟩ | ⟨h1, _⟩⟩
  · exfalso; exact hne (heq.symm.trans hst)
  · exact h2
  · exfalso; rw [hst] at h1; cases h1

private theorem r1YEq_nonstar_absurd {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} {step bound x j_st z : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_mX : x ≤ mX) (hx_mY : x + bound + step ≤ mY)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hdstar_le_x : dstar ≤ x)
    (hj_st_lt : j_st < mY) (hj_st_star : Y ⟨j_st, hj_st_lt⟩ = .star)
    (hz_lt : z < mY) (heq : R1YEq Y j_st z)
    (hz_ns : z < dstar ∨ mY - dstar ≤ z ∨ (bound ≤ z ∧ z < bound + dstar) ∨
      (bound + step ≤ z ∧ z < bound + step + dstar)) : False := by
  have hy_st : Y ⟨z, hz_lt⟩ = .star := (r1YEq_sound heq hj_st_lt hz_lt).symm.trans hj_st_star
  rcases hz_ns with hz1 | hz2 | ⟨hz3a, hz3b⟩ | ⟨hz4a, hz4b⟩
  · exact r1_y_ne_star_prefix hinv z hz1 hz_lt hy_st
  · exact r1_y_ne_star_suffix hinv z hz2 hz_lt hy_st
  · have hns := r1_y_ne_star_bound hinv hx_mX (by omega) hmin_pref hdstar_le_x (z - bound) (by omega)
    have hidx : (⟨z - bound + bound, by omega⟩ : Fin mY) = ⟨z, hz_lt⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hy_st] at hns
    exact hns rfl
  · have hfc := hfcL.2 (z - bound - step) (by omega) z hz_lt (by rw [hbnd_dL]; omega)
    have hmp := hmin_pref (z - bound - step) (by omega)
    have hns := r1_y_ne_star_bound hinv hx_mX (by omega) hmin_pref hdstar_le_x (z - bound - step) (by omega)
    rw [← hmp, hfc, hy_st] at hns
    exact hns rfl

private theorem r1_hno_k_c3_T_exit_valid {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q} {step bound x j_lo j_hi j_t q₀ q₁ : Nat} {dL : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX) (hmX' : 2 * dstar + 1 ≤ mX - pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_pos : 0 < step)
    (hall : ∀ k : Nat, bound ≤ k → ∀ hk : k + step < mY, R1BlockPair (Y ⟨k, by omega⟩) (Y ⟨k + step, hk⟩) c)
    (hj_hi : j_hi < mY) (hjlo_eq : j_lo = x + bound) (hj_rel : j_lo + step = j_hi)
    (hbnd_dL : dL = -((bound + step : Nat) : Int)) (hfcL : FullMatchCross X Y dL)
    (hx_ge : mX - pX ≤ x) (hx_pX : x < pX)
    (hmin_pref : ∀ (x' : Nat) (_ : x' < x), X ⟨x', by omega⟩ = Y ⟨x' + bound, by omega⟩)
    (hwY : (Y ⟨j_lo, by omega⟩ = .star ∧ Y ⟨j_hi, hj_hi⟩ = .col c) ∨
           (Y ⟨j_lo, by omega⟩ = .col c ∧ Y ⟨j_hi, hj_hi⟩ = .star))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hjt_cases : j_t = j_lo ∨ (j_t = j_hi ∧ j_hi + (mX - pX) ≤ mY))
    (hjt_lt : j_t < mY) (hjt_rem : mX - pX ≤ j_t ∧ j_t + (mX - pX) ≤ mY)
    (hq0_pos : 0 < q₀) (_hq0_lt : q₀ < mY) (hq0_fm : FullMatch1 Y q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hq1_min_ndvd : ∀ p : Nat, 0 < p → p < q₁ → FullMatch1 Y p → q₀ ∣ p)
    (hnb : ¬ Blocks2 (r1X' pX X) Y c) :
    ∃ (j₀ v_ex q_ex : Nat), R1TYEq Y (mX - pX) j_t j₀ ∧
      0 < q_ex ∧ q_ex < mY ∧ FullMatch1 Y q_ex ∧
      (v_ex + q_ex = j₀ ∨ j₀ + q_ex = v_ex) ∧ R1YEq Y j_t v_ex ∧
      (v_ex < mX - pX ∨ mY - (mX - pX) < v_ex) ∧
      x < q_ex ∧
      (q₀ ∣ q_ex ∨ (q₁ ≤ q_ex ∧ mY < q₀ + q_ex - Nat.gcd q₀ q_ex)) ∧
      (step < q_ex → j_lo + q_ex < mY → mX - pX < q_ex - step) := by
  rcases r1_hno_k_c3_T_exit hinv hmy hpX_le hpX_fm hpX_min hXX hmX' hgap_uniq hall hj_hi
      hjlo_eq hj_rel hx_ge hwY hc hjt_cases hjt_lt hjt_rem with hb2 | hex
  · exact False.elim (hnb hb2)
  · rcases hex with ⟨j₀, v_ex, q_ex, hty, hq_pos, hq_lt, hq_fm, hrel_ex, hyeq_ex, hv_out⟩
    have hx_lt_qex : x < q_ex :=
      r1_hno_k_c3_x_lt_p hj_hi hjlo_eq hj_rel hbnd_dL hfcL (by omega) hmin_pref hwY hq_pos hq_fm
    have hdiv_or_fw : q₀ ∣ q_ex ∨ (q₁ ≤ q_ex ∧ mY < q₀ + q_ex - Nat.gcd q₀ q_ex) := by
      by_cases hdvd : q₀ ∣ q_ex
      · exact Or.inl hdvd
      · refine Or.inr ⟨?_, ?_⟩
        · exact Classical.byContradiction fun hlt => hdvd (hq1_min_ndvd q_ex hq_pos (by omega) hq_fm)
        · refine Classical.byContradiction fun hge => ?_
          have hlen : q₀ + q_ex - Nat.gcd q₀ q_ex ≤ mY := by omega
          have hg_pos : 0 < Nat.gcd q₀ q_ex := Nat.gcd_pos_of_pos_left q_ex hq0_pos
          have hg_lt : Nat.gcd q₀ q_ex < q₀ := by
            have hd_le : Nat.gcd q₀ q_ex ≤ q₀ := Nat.gcd_le_left q_ex hq0_pos
            have hd_dvd : Nat.gcd q₀ q_ex ∣ q_ex := Nat.gcd_dvd_right q₀ q_ex
            by_cases heq : Nat.gcd q₀ q_ex = q₀
            · rw [heq] at hd_dvd; exact False.elim (hdvd hd_dvd)
            · omega
          let val : Nat → Option (Sym q) := fun i =>
            if h : i < mY then some (Y ⟨i, h⟩) else none
          let R_val : Nat → Nat → Prop := fun a b => val a = val b
          have hval_eq : ∀ (i : Nat) (hi : i < mY), val i = some (Y ⟨i, hi⟩) := by
            intro i hi; dsimp [val]; split; rfl; omega
          have hfm_g : FullMatch1 Y (Nat.gcd q₀ q_ex) := by
            intro j hj
            have hp0 : ∀ i, i + q₀ < mY → R_val i (i + q₀) := by
              intro i hi
              dsimp [R_val]
              rw [hval_eq i (by omega), hval_eq (i + q₀) hi]
              exact congrArg some (hq0_fm i hi)
            have hp1 : ∀ i, i + q_ex < mY → R_val i (i + q_ex) := by
              intro i hi
              dsimp [R_val]
              rw [hval_eq i (by omega), hval_eq (i + q_ex) hi]
              exact congrArg some (hq_fm i hi)
            have hmod : j % Nat.gcd q₀ q_ex = (j + Nat.gcd q₀ q_ex) % Nat.gcd q₀ q_ex :=
              (Nat.add_mod_right j (Nat.gcd q₀ q_ex)).symm
            have hres := r1_rel_fine_wilf_mod R_val (fun _ _ => rfl) (fun _ _ h => h.symm)
              (fun _ _ _ h1 h2 => h1.trans h2) hp0 hp1 hq0_pos hq_pos hlen
              j (j + Nat.gcd q₀ q_ex) (by omega) hj hmod
            dsimp [R_val] at hres
            rw [hval_eq j (by omega), hval_eq (j + Nat.gcd q₀ q_ex) hj] at hres
            exact Option.some.inj hres
          exact False.elim (hq0_min _ hg_pos hg_lt hfm_g)
    have hstep_c6 : step < q_ex → j_lo + q_ex < mY → mX - pX < q_ex - step := by
      intro hst_lt hjlp
      refine Classical.byContradiction fun hle => ?_
      let d := q_ex - step
      have hd_pos : 0 < d := by dsimp [d]; omega
      have hd_le : d ≤ mX - pX := by dsimp [d]; omega
      let m := x / d
      have hm1 : 1 ≤ m := Nat.div_pos (by omega) hd_pos
      have hmul : m * d ≤ x := Nat.div_mul_le_self x d
      have hdiv : m * d + x % d = x := by
        dsimp [m]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod x d
      have hmod : x % d < d := Nat.mod_lt x hd_pos
      have hnqY : ∀ jj : Fin mY, Y jj ≠ .qmark := fun jj => hinv.hnq (.inr jj)
      exact hnb (r1_hno_k_fmY_safe_c3 hs_pos hnqY hall hj_hi hjlo_eq hj_rel hx_ge hx_pX hpX_le
        hbnd_dL hfcL hmin_pref hwY hq_pos hq_fm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hst_lt, hjlp, m, hm1, hmul, by dsimp [m, d] at *; omega⟩)))))))
    exact ⟨j₀, v_ex, q_ex, hty, hq_pos, hq_lt, hq_fm, hrel_ex, hyeq_ex, hv_out,
      hx_lt_qex, hdiv_or_fw, hstep_c6⟩


end WordOverlapProofs.Pair
