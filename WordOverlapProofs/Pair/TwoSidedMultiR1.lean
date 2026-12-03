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

end WordOverlapProofs.Pair
