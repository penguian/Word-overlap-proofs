/-
  Two-sided rectangular multi-star contraction `R1_CX` (`rect_r1_cx_contract`):
    - Contracts `X' = r1X' pX X = fun i => X ⟨i.val, _⟩` (prefix of length `mX - pX`), `Y' = Y`
      for arbitrary `(mX, mY)` (no `mY ≤ mX` hypothesis).
    - Preserves `Blocks2` for every colour via the universal 1-colour transfer theorem
      `r1_blocks2_transfer` (universal star-window propagation along `Reach2` to the
      left/right extremal star boundary shell, then realignment onto `(r1X' pX X, Y)`).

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
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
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
            have hfmY := fullMatchCross_diff_region_makes_fmY hd12 hsc1.1 hfc hdiff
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
            have hfmY := fullMatchCross_diff_region_makes_fmY hd21 hfc hsc1.1 hdiff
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
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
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
      · exact r1_step_reach_XY hinv hpX_le hpX_fm hXX hgap_uniq hnq_new hfc hrel hpair ih
  intro u hu
  cases u with
  | inr j => exact hreach_prop (hinv.hreach (.inr j) hu)
  | inl i => exact (hreach_prop (hinv.hreach (.inl ⟨i.val, by omega⟩) hu)).1 i.isLt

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
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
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
                  have hfmY := fullMatchCross_diff_region_makes_fmY hd12 hsc1.1 hfc hdiff
                  let p : Nat := (d - d₁).toNat
                  have hp0 : 0 < p := by dsimp [p]; omega
                  have hidx : (⟨j.val + p, by dsimp [p]; have := j₁.isLt; omega⟩ : Fin mY) = j₁ := Fin.ext (by dsimp [p]; omega)
                  rw [← hidx] at hj1_sc hj1_st
                  have hidx2 : (⟨j.val + p - 1 * p, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
                  have hres := softStarConn_walk_Y_l (r1X' pX X) Y hp0 hfmY u₀ 1 (j.val + p) (by omega) (by have := j₁.isLt; omega) hj1_st hj1_sc
                  rwa [hidx2] at hres
                · have hd21 : d < d₁ := by omega
                  have hdiff := hgap_uniq d d₁ hd21 hsc2 hsc1 hgap2 hgap1
                  have hfmY := fullMatchCross_diff_region_makes_fmY hd21 hfc hsc1.1 hdiff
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

private theorem r1_hnq_new {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {dstar pX : Nat}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hpX_le : pX ≤ mX) :
    ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark := by
  intro u
  cases u with
  | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
  | inr j => exact hinv.hnq (.inr j)

/-! ### Universal 1-Colour `Blocks2` Transfer (`r1_blocks2_transfer`) -/

private def leftLen (mX mY : Nat) : VSlot mX mY → Nat
  | .inl i => i.val
  | .inr j => j.val

private def rightLen (mX mY : Nat) : VSlot mX mY → Nat
  | .inl i => mX - 1 - i.val
  | .inr j => mY - 1 - j.val

private def shiftLeft {mX mY : Nat} (u : VSlot mX mY) (k : Nat) (hk : k ≤ leftLen mX mY u) :
    VSlot mX mY :=
  match u with
  | .inl i => .inl ⟨i.val - k, by dsimp [leftLen] at hk; omega⟩
  | .inr j => .inr ⟨j.val - k, by dsimp [leftLen] at hk; omega⟩

private def shiftRight {mX mY : Nat} (u : VSlot mX mY) (k : Nat) (hk : k ≤ rightLen mX mY u) :
    VSlot mX mY :=
  match u with
  | .inl i => .inl ⟨i.val + k, by dsimp [rightLen] at hk; omega⟩
  | .inr j => .inr ⟨j.val + k, by dsimp [rightLen] at hk; omega⟩

private theorem shiftLeft_zero {mX mY : Nat} (u : VSlot mX mY) (h : 0 ≤ leftLen mX mY u) :
    shiftLeft u 0 h = u := by
  cases u <;> simp [shiftLeft]

private theorem shiftRight_zero {mX mY : Nat} (u : VSlot mX mY) (h : 0 ≤ rightLen mX mY u) :
    shiftRight u 0 h = u := by
  cases u <;> simp [shiftRight]

private def R1BP {q : Nat} (a b : Sym q) (c : Fin q) : Prop :=
  a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)

private theorem r1BP_symm {q : Nat} {a b : Sym q} {c : Fin q} (h : R1BP a b c) : R1BP b a c := by
  rcases h with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl heq.symm
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

private theorem fullMatchEdge_pairAt_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (he : FullMatchEdge X Y u v) : pairAt X Y u = pairAt X Y v := by
  rcases he with ⟨i₁, i₂, p, _, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, _, hfm, hj, hpair⟩ |
      ⟨i, j, d, hfc, hrel, hpair⟩
  · have h := hfm i₁.val (by omega)
    have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
    rw [hidx] at h
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · have h := hfm j₁.val (by omega)
    have hidx : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂ := Fin.ext (by dsimp; omega)
    rw [hidx] at h
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · have h := hfc.2 i.val i.isLt j.val j.isLt hrel
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm

private theorem fullMatchEdge_shiftLeft {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (he : FullMatchEdge X Y u v) {k : Nat}
    (hu : k ≤ leftLen mX mY u) (hv : k ≤ leftLen mX mY v) :
    pairAt X Y (shiftLeft u k hu) = pairAt X Y (shiftLeft v k hv) := by
  rcases he with ⟨i₁, i₂, p, _, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, _, hfm, hj, hpair⟩ |
      ⟨i, j, d, hfc, hrel, hpair⟩
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [shiftLeft, pairAt, leftLen] at hu hv ⊢
      have h := hfm (i₁.val - k) (by omega)
      have hidx : (⟨i₁.val - k + p, by omega⟩ : Fin mX) = ⟨i₂.val - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    · dsimp [shiftLeft, pairAt, leftLen] at hu hv ⊢
      have h := hfm (i₁.val - k) (by omega)
      have hidx : (⟨i₁.val - k + p, by omega⟩ : Fin mX) = ⟨i₂.val - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h.symm
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [shiftLeft, pairAt, leftLen] at hu hv ⊢
      have h := hfm (j₁.val - k) (by omega)
      have hidx : (⟨j₁.val - k + p, by omega⟩ : Fin mY) = ⟨j₂.val - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    · dsimp [shiftLeft, pairAt, leftLen] at hu hv ⊢
      have h := hfm (j₁.val - k) (by omega)
      have hidx : (⟨j₁.val - k + p, by omega⟩ : Fin mY) = ⟨j₂.val - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h.symm
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [shiftLeft, pairAt, leftLen] at hu hv ⊢
      exact hfc.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)
    · dsimp [shiftLeft, pairAt, leftLen] at hu hv ⊢
      exact (hfc.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).symm

private theorem fullMatchEdge_shiftRight {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (he : FullMatchEdge X Y u v) {k : Nat}
    (hu : k ≤ rightLen mX mY u) (hv : k ≤ rightLen mX mY v) :
    pairAt X Y (shiftRight u k hu) = pairAt X Y (shiftRight v k hv) := by
  rcases he with ⟨i₁, i₂, p, _, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, _, hfm, hj, hpair⟩ |
      ⟨i, j, d, hfc, hrel, hpair⟩
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [shiftRight, pairAt, rightLen] at hu hv ⊢
      have h := hfm (i₁.val + k) (by omega)
      have hidx : (⟨i₁.val + k + p, by omega⟩ : Fin mX) = ⟨i₂.val + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    · dsimp [shiftRight, pairAt, rightLen] at hu hv ⊢
      have h := hfm (i₁.val + k) (by omega)
      have hidx : (⟨i₁.val + k + p, by omega⟩ : Fin mX) = ⟨i₂.val + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h.symm
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [shiftRight, pairAt, rightLen] at hu hv ⊢
      have h := hfm (j₁.val + k) (by omega)
      have hidx : (⟨j₁.val + k + p, by omega⟩ : Fin mY) = ⟨j₂.val + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    · dsimp [shiftRight, pairAt, rightLen] at hu hv ⊢
      have h := hfm (j₁.val + k) (by omega)
      have hidx : (⟨j₁.val + k + p, by omega⟩ : Fin mY) = ⟨j₂.val + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h.symm
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [shiftRight, pairAt, rightLen] at hu hv ⊢
      exact hfc.2 (i.val + k) (by omega) (j.val + k) (by omega) (by omega)
    · dsimp [shiftRight, pairAt, rightLen] at hu hv ⊢
      exact (hfc.2 (i.val + k) (by omega) (j.val + k) (by omega) (by omega)).symm

private theorem r1_starConn_dst_star {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (hsc : StarConn X Y u v) : pairAt X Y v = .star := by
  induction hsc with
  | refl h => exact h
  | step _ _ h => exact h

private theorem starConn_shiftLeft {mX mY q L_S : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hminL : ∀ w : VSlot mX mY, pairAt X Y w = .star → L_S ≤ leftLen mX mY w)
    {u v : VSlot mX mY} (hsc : StarConn X Y u v) {k : Nat} (hk : k ≤ L_S)
    (hu : k ≤ leftLen mX mY u) (hv : k ≤ leftLen mX mY v) :
    pairAt X Y (shiftLeft u k hu) = pairAt X Y (shiftLeft v k hv) := by
  induction hsc with
  | refl _ => rfl
  | @step b c hcb he hwc ih =>
    have hb_st := r1_starConn_dst_star hcb
    have hb : k ≤ leftLen mX mY b := Nat.le_trans hk (hminL b hb_st)
    exact (ih hb).trans (fullMatchEdge_shiftLeft he hb hv)

private theorem starConn_shiftRight {mX mY q R_S : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hminR : ∀ w : VSlot mX mY, pairAt X Y w = .star → R_S ≤ rightLen mX mY w)
    {u v : VSlot mX mY} (hsc : StarConn X Y u v) {k : Nat} (hk : k ≤ R_S)
    (hu : k ≤ rightLen mX mY u) (hv : k ≤ rightLen mX mY v) :
    pairAt X Y (shiftRight u k hu) = pairAt X Y (shiftRight v k hv) := by
  induction hsc with
  | refl _ => rfl
  | @step b c hcb he hwc ih =>
    have hb_st := r1_starConn_dst_star hcb
    have hb : k ≤ rightLen mX mY b := Nat.le_trans hk (hminR b hb_st)
    exact (ih hb).trans (fullMatchEdge_shiftRight he hb hv)

private def WinLR {mX mY q L_S R_S : Nat} (X : PWord mX q) (Y : PWord mY q)
    (s_L s_R : VSlot mX mY) (hsL : L_S ≤ leftLen mX mY s_L) (hsR : R_S ≤ rightLen mX mY s_R)
    (c : Fin q) (u : VSlot mX mY) : Prop :=
  pairAt X Y u = .col c ∧
  (∀ (k : Nat) (hkL : k ≤ L_S) (hku : k ≤ leftLen mX mY u),
    R1BP (pairAt X Y (shiftLeft s_L k (Nat.le_trans hkL hsL)))
         (pairAt X Y (shiftLeft u k hku)) c) ∧
  (∀ (k : Nat) (hkR : k ≤ R_S) (hku : k ≤ rightLen mX mY u),
    R1BP (pairAt X Y (shiftRight s_R k (Nat.le_trans hkR hsR)))
         (pairAt X Y (shiftRight u k hku)) c)

private theorem blocks2_exists_winLR {mX mY q L_S R_S : Nat} {X : PWord mX q} {Y : PWord mY q}
    {s_L s_R : VSlot mX mY} (hsL_st : pairAt X Y s_L = .star) (hsR_st : pairAt X Y s_R = .star)
    (hsL : L_S ≤ leftLen mX mY s_L) (hsR : R_S ≤ rightLen mX mY s_R)
    (hminL : ∀ w : VSlot mX mY, pairAt X Y w = .star → L_S ≤ leftLen mX mY w)
    (hminR : ∀ w : VSlot mX mY, pairAt X Y w = .star → R_S ≤ rightLen mX mY w)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c : Fin q} (hb : Blocks2 X Y c) :
    ∃ u : VSlot mX mY, WinLR X Y s_L s_R hsL hsR c u := by
  have mk_win : ∀ (w u : VSlot mX mY), pairAt X Y w = .star → pairAt X Y u = .col c →
      (∀ (k : Nat) (hkw : k ≤ leftLen mX mY w) (hku : k ≤ leftLen mX mY u),
        R1BP (pairAt X Y (shiftLeft w k hkw)) (pairAt X Y (shiftLeft u k hku)) c) →
      (∀ (k : Nat) (hkw : k ≤ rightLen mX mY w) (hku : k ≤ rightLen mX mY u),
        R1BP (pairAt X Y (shiftRight w k hkw)) (pairAt X Y (shiftRight u k hku)) c) →
      WinLR X Y s_L s_R hsL hsR c u := by
    intro w u hw_st hu_c hL hR
    refine ⟨hu_c, fun k hkL hku => ?_, fun k hkR hku => ?_⟩
    · have hkw : k ≤ leftLen mX mY w := Nat.le_trans hkL (hminL w hw_st)
      rw [starConn_shiftLeft hminL (hsconn s_L w hsL_st hw_st) hkL (Nat.le_trans hkL hsL) hkw]
      exact hL k hkw hku
    · have hkw : k ≤ rightLen mX mY w := Nat.le_trans hkR (hminR w hw_st)
      rw [starConn_shiftRight hminR (hsconn s_R w hsR_st hw_st) hkR (Nat.le_trans hkR hsR) hkw]
      exact hR k hkw hku
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · rcases hbx.2.2.2 with ⟨j, hj, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
    · refine ⟨.inl ⟨j + s, hj⟩, mk_win (.inl ⟨j, by omega⟩) (.inl ⟨j + s, hj⟩) hst hc ?_ ?_⟩
      · intro k hkw hku; dsimp [shiftLeft, pairAt, leftLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hbx (j := j - k) (by omega)
        have hidx : (⟨j - k + s, by omega⟩ : Fin mX) = ⟨j + s - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at hr
      · intro k hkw hku; dsimp [shiftRight, pairAt, rightLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hbx (j := j + k) (by omega)
        have hidx : (⟨j + k + s, by omega⟩ : Fin mX) = ⟨j + s + k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at hr
    · refine ⟨.inl ⟨j, by omega⟩, mk_win (.inl ⟨j + s, hj⟩) (.inl ⟨j, by omega⟩) hst hc ?_ ?_⟩
      · intro k hkw hku; dsimp [shiftLeft, pairAt, leftLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hbx (j := j - k) (by omega)
        have hidx : (⟨j - k + s, by omega⟩ : Fin mX) = ⟨j + s - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hr; exact r1BP_symm hr
      · intro k hkw hku; dsimp [shiftRight, pairAt, rightLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hbx (j := j + k) (by omega)
        have hidx : (⟨j + k + s, by omega⟩ : Fin mX) = ⟨j + s + k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hr; exact r1BP_symm hr
  · rcases hby.2.2.2 with ⟨j, hj, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
    · refine ⟨.inr ⟨j + s, hj⟩, mk_win (.inr ⟨j, by omega⟩) (.inr ⟨j + s, hj⟩) hst hc ?_ ?_⟩
      · intro k hkw hku; dsimp [shiftLeft, pairAt, leftLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hby (j := j - k) (by omega)
        have hidx : (⟨j - k + s, by omega⟩ : Fin mY) = ⟨j + s - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at hr
      · intro k hkw hku; dsimp [shiftRight, pairAt, rightLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hby (j := j + k) (by omega)
        have hidx : (⟨j + k + s, by omega⟩ : Fin mY) = ⟨j + s + k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at hr
    · refine ⟨.inr ⟨j, by omega⟩, mk_win (.inr ⟨j + s, hj⟩) (.inr ⟨j, by omega⟩) hst hc ?_ ?_⟩
      · intro k hkw hku; dsimp [shiftLeft, pairAt, leftLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hby (j := j - k) (by omega)
        have hidx : (⟨j - k + s, by omega⟩ : Fin mY) = ⟨j + s - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hr; exact r1BP_symm hr
      · intro k hkw hku; dsimp [shiftRight, pairAt, rightLen] at hkw hku ⊢
        have hr := blocks1_pair_rel hby (j := j + k) (by omega)
        have hidx : (⟨j + k + s, by omega⟩ : Fin mY) = ⟨j + s + k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hr; exact r1BP_symm hr
  · rcases hbc.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
    · refine ⟨.inr ⟨y, hy⟩, mk_win (.inl ⟨x, hx⟩) (.inr ⟨y, hy⟩) hst hc ?_ ?_⟩
      · intro k hkw hku; dsimp [shiftLeft, pairAt, leftLen] at hkw hku ⊢
        exact (hbc.1 (x - k) (by omega) (y - k) (by omega) (by omega)).2.2
      · intro k hkw hku; dsimp [shiftRight, pairAt, rightLen] at hkw hku ⊢
        exact (hbc.1 (x + k) (by omega) (y + k) (by omega) (by omega)).2.2
    · refine ⟨.inl ⟨x, hx⟩, mk_win (.inr ⟨y, hy⟩) (.inl ⟨x, hx⟩) hst hc ?_ ?_⟩
      · intro k hkw hku; dsimp [shiftLeft, pairAt, leftLen] at hkw hku ⊢
        exact r1BP_symm (hbc.1 (x - k) (by omega) (y - k) (by omega) (by omega)).2.2
      · intro k hkw hku; dsimp [shiftRight, pairAt, rightLen] at hkw hku ⊢
        exact r1BP_symm (hbc.1 (x + k) (by omega) (y + k) (by omega) (by omega)).2.2

private theorem reach2_winLR_to_boundary {mX mY q dstar L_S R_S : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {s_L s_R : VSlot mX mY} (hsL : L_S ≤ leftLen mX mY s_L) (hsR : R_S ≤ rightLen mX mY s_R)
    (hdL : dstar ≤ L_S) (hdR : dstar ≤ R_S) {c : Fin q}
    {u : VSlot mX mY} (hr : Reach2 X Y dstar u) (hW : WinLR X Y s_L s_R hsL hsR c u) :
    ∃ v : VSlot mX mY, WinLR X Y s_L s_R hsL hsR c v ∧
      (leftLen mX mY v ≤ L_S ∨ rightLen mX mY v ≤ R_S) := by
  induction hr with
  | shell u _ hle =>
    refine ⟨u, hW, ?_⟩
    cases u with
    | inl i => dsimp [vslotDist2, slotDist, leftLen, rightLen] at hle ⊢; omega
    | inr j => dsimp [vslotDist2, slotDist, leftLen, rightLen] at hle ⊢; omega
  | step a b _ he _ ih =>
    by_cases hbd : leftLen mX mY b ≤ L_S ∨ rightLen mX mY b ≤ R_S
    · exact ⟨b, hW, hbd⟩
    · have hLb : L_S < leftLen mX mY b := by omega
      have hRb : R_S < rightLen mX mY b := by omega
      refine ih ⟨(fullMatchEdge_pairAt_eq he).trans hW.1, fun k hkL hka => ?_, fun k hkR hka => ?_⟩
      · have hkb : k ≤ leftLen mX mY b := by omega
        rw [fullMatchEdge_shiftLeft he hka hkb]
        exact hW.2.1 k hkL hkb
      · have hkb : k ≤ rightLen mX mY b := by omega
        rw [fullMatchEdge_shiftRight he hka hkb]
        exact hW.2.2 k hkR hkb

private def inLeft {mX mY : Nat} (pX : Nat) : VSlot mX mY → Prop
  | .inl i => i.val < mX - pX
  | .inr _ => True

private def inRight {mX mY : Nat} (pX : Nat) : VSlot mX mY → Prop
  | .inl i => pX ≤ i.val
  | .inr _ => True

private def projL {mX mY : Nat} (pX : Nat) (u : VSlot mX mY) (hu : inLeft pX u) :
    VSlot (mX - pX) mY :=
  match u with
  | .inl i => .inl ⟨i.val, hu⟩
  | .inr j => .inr j

private def projR {mX mY : Nat} (pX : Nat) (u : VSlot mX mY) (hu : inRight pX u) :
    VSlot (mX - pX) mY :=
  match u with
  | .inl i => .inl ⟨i.val - pX, by dsimp [inRight] at hu; omega⟩
  | .inr j => .inr j

private theorem pairAt_projL {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (u : VSlot mX mY) (hu : inLeft pX u) :
    pairAt (r1X' pX X) Y (projL pX u hu) = pairAt X Y u := by
  cases u <;> rfl

private theorem pairAt_projR {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpX_fm : FullMatch1 X pX) (u : VSlot mX mY) (hu : inRight pX u) :
    pairAt (r1X' pX X) Y (projR pX u hu) = pairAt X Y u := by
  cases u with
  | inr j => rfl
  | inl i =>
    dsimp [projR, pairAt, r1X', r4Y']
    dsimp [inRight] at hu
    have h := hpX_fm (i.val - pX) (by omega)
    have hidx : (⟨i.val - pX + pX, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
    rwa [hidx] at h

private theorem leftLen_projL {mX mY pX : Nat} (u : VSlot mX mY) (hu : inLeft pX u) :
    leftLen (mX - pX) mY (projL pX u hu) = leftLen mX mY u := by
  cases u <;> rfl

private theorem rightLen_projL_le {mX mY pX : Nat} (u : VSlot mX mY) (hu : inLeft pX u) :
    rightLen (mX - pX) mY (projL pX u hu) ≤ rightLen mX mY u := by
  cases u with
  | inl i => dsimp [projL, rightLen]; omega
  | inr j => exact Nat.le_refl _

private theorem rightLen_projR {mX mY pX : Nat} (u : VSlot mX mY) (hu : inRight pX u) :
    rightLen (mX - pX) mY (projR pX u hu) = rightLen mX mY u := by
  cases u with
  | inl i => dsimp [projR, rightLen]; dsimp [inRight] at hu; omega
  | inr j => rfl

private theorem leftLen_projR_le {mX mY pX : Nat} (u : VSlot mX mY) (hu : inRight pX u) :
    leftLen (mX - pX) mY (projR pX u hu) ≤ leftLen mX mY u := by
  cases u with
  | inl i => dsimp [projR, leftLen]; omega
  | inr j => exact Nat.le_refl _

private theorem pairAt_projL_shiftLeft {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (u : VSlot mX mY) (hu : inLeft pX u) {k : Nat}
    (hk' : k ≤ leftLen (mX - pX) mY (projL pX u hu)) (hk : k ≤ leftLen mX mY u) :
    pairAt (r1X' pX X) Y (shiftLeft (projL pX u hu) k hk') =
      pairAt X Y (shiftLeft u k hk) := by
  cases u <;> rfl

private theorem pairAt_projL_shiftRight {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (u : VSlot mX mY) (hu : inLeft pX u) {k : Nat}
    (hk' : k ≤ rightLen (mX - pX) mY (projL pX u hu)) (hk : k ≤ rightLen mX mY u) :
    pairAt (r1X' pX X) Y (shiftRight (projL pX u hu) k hk') =
      pairAt X Y (shiftRight u k hk) := by
  cases u <;> rfl

private theorem pairAt_projR_shiftLeft {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpX_fm : FullMatch1 X pX) (u : VSlot mX mY) (hu : inRight pX u) {k : Nat}
    (hk' : k ≤ leftLen (mX - pX) mY (projR pX u hu)) (hk : k ≤ leftLen mX mY u) :
    pairAt (r1X' pX X) Y (shiftLeft (projR pX u hu) k hk') =
      pairAt X Y (shiftLeft u k hk) := by
  cases u with
  | inr j => rfl
  | inl i =>
    dsimp [projR, shiftLeft, pairAt, r1X', r4Y'] at hk' ⊢
    dsimp [projR, leftLen] at hk'
    dsimp [inRight] at hu
    have h := hpX_fm (i.val - pX - k) (by omega)
    have hidx : (⟨i.val - pX - k + pX, by omega⟩ : Fin mX) = ⟨i.val - k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at h

private theorem pairAt_projR_shiftRight {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpX_fm : FullMatch1 X pX) (u : VSlot mX mY) (hu : inRight pX u) {k : Nat}
    (hk' : k ≤ rightLen (mX - pX) mY (projR pX u hu)) (hk : k ≤ rightLen mX mY u) :
    pairAt (r1X' pX X) Y (shiftRight (projR pX u hu) k hk') =
      pairAt X Y (shiftRight u k hk) := by
  cases u with
  | inr j => rfl
  | inl i =>
    dsimp [projR, shiftRight, pairAt, r1X', r4Y'] at hk' ⊢
    dsimp [projR, rightLen] at hk'
    dsimp [inRight] at hu
    have h := hpX_fm (i.val - pX + k) (by omega)
    have hidx : (⟨i.val - pX + k + pX, by omega⟩ : Fin mX) = ⟨i.val + k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at h

private theorem align_makes_blocks2 {mX' mY q : Nat} {X' : PWord mX' q} {Y : PWord mY q}
    {c : Fin q} (hnq : ∀ u : VSlot mX' mY, pairAt X' Y u ≠ .qmark)
    {a b : VSlot mX' mY} (ha : pairAt X' Y a = .star) (hb : pairAt X' Y b = .col c)
    (hL : ∀ (k : Nat) (hka : k ≤ leftLen mX' mY a) (hkb : k ≤ leftLen mX' mY b),
      R1BP (pairAt X' Y (shiftLeft a k hka)) (pairAt X' Y (shiftLeft b k hkb)) c)
    (hR : ∀ (k : Nat) (hka : k ≤ rightLen mX' mY a) (hkb : k ≤ rightLen mX' mY b),
      R1BP (pairAt X' Y (shiftRight a k hka)) (pairAt X' Y (shiftRight b k hkb)) c) :
    Blocks2 X' Y c := by
  cases a with
  | inl ia =>
    cases b with
    | inl ib =>
      have hne : ia.val ≠ ib.val := by
        intro heq; have : ia = ib := Fin.ext heq; subst this
        dsimp [pairAt] at ha hb; rw [ha] at hb; cases hb
      by_cases hlt : ia.val < ib.val
      · let s := ib.val - ia.val
        refine Or.inl ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun j hj => ?_, ?_⟩
        · refine ⟨hnq (.inl ⟨j, by omega⟩), hnq (.inl ⟨j + s, hj⟩), ?_⟩
          by_cases hja : j ≤ ia.val
          · have hr := hL (ia.val - j) (by dsimp [leftLen]; omega) (by dsimp [leftLen, s] at *; omega)
            dsimp [shiftLeft, pairAt] at hr
            have hi1 : (⟨ia.val - (ia.val - j), by omega⟩ : Fin mX') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hi2 : (⟨ib.val - (ia.val - j), by omega⟩ : Fin mX') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rwa [hi1, hi2] at hr
          · have hr := hR (j - ia.val) (by dsimp [rightLen]; omega) (by dsimp [rightLen, s] at *; omega)
            dsimp [shiftRight, pairAt] at hr
            have hi1 : (⟨ia.val + (j - ia.val), by omega⟩ : Fin mX') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hi2 : (⟨ib.val + (j - ia.val), by omega⟩ : Fin mX') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rwa [hi1, hi2] at hr
        · refine ⟨ia.val, by dsimp [s]; omega, Or.inl ⟨ha, ?_⟩⟩
          have hidx : (⟨ia.val + s, by dsimp [s]; omega⟩ : Fin mX') = ib :=
            Fin.ext (by dsimp [s]; omega)
          rw [hidx]; exact hb
      · let s := ia.val - ib.val
        refine Or.inl ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun j hj => ?_, ?_⟩
        · refine ⟨hnq (.inl ⟨j, by omega⟩), hnq (.inl ⟨j + s, hj⟩), ?_⟩
          by_cases hjb : j ≤ ib.val
          · have hr := hL (ib.val - j) (by dsimp [leftLen, s] at *; omega) (by dsimp [leftLen]; omega)
            dsimp [shiftLeft, pairAt] at hr
            have hi1 : (⟨ia.val - (ib.val - j), by omega⟩ : Fin mX') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            have hi2 : (⟨ib.val - (ib.val - j), by omega⟩ : Fin mX') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hr; exact r1BP_symm hr
          · have hr := hR (j - ib.val) (by dsimp [rightLen, s] at *; omega) (by dsimp [rightLen]; omega)
            dsimp [shiftRight, pairAt] at hr
            have hi1 : (⟨ia.val + (j - ib.val), by omega⟩ : Fin mX') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            have hi2 : (⟨ib.val + (j - ib.val), by omega⟩ : Fin mX') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hr; exact r1BP_symm hr
        · refine ⟨ib.val, by dsimp [s]; omega, Or.inr ⟨hb, ?_⟩⟩
          have hidx : (⟨ib.val + s, by dsimp [s]; omega⟩ : Fin mX') = ia :=
            Fin.ext (by dsimp [s]; omega)
          rw [hidx]; exact ha
    | inr jb =>
      let d : Int := (ia.val : Int) - (jb.val : Int)
      refine Or.inr (Or.inr ⟨d, fun x hx y hy hrel => ?_, ia.val, ia.isLt, jb.val, jb.isLt, by dsimp [d]; omega, Or.inl ⟨ha, hb⟩⟩)
      refine ⟨hnq (.inl ⟨x, hx⟩), hnq (.inr ⟨y, hy⟩), ?_⟩
      by_cases hxa : x ≤ ia.val
      · have hr := hL (ia.val - x) (by dsimp [leftLen]; omega) (by dsimp [leftLen, d] at *; omega)
        dsimp [shiftLeft, pairAt] at hr
        have hi1 : (⟨ia.val - (ia.val - x), by omega⟩ : Fin mX') = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        have hi2 : (⟨jb.val - (ia.val - x), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [d] at *; omega)
        rwa [hi1, hi2] at hr
      · have hr := hR (x - ia.val) (by dsimp [rightLen]; omega) (by dsimp [rightLen, d] at *; omega)
        dsimp [shiftRight, pairAt] at hr
        have hi1 : (⟨ia.val + (x - ia.val), by omega⟩ : Fin mX') = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        have hi2 : (⟨jb.val + (x - ia.val), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [d] at *; omega)
        rwa [hi1, hi2] at hr
  | inr ja =>
    cases b with
    | inl ib =>
      let d : Int := (ib.val : Int) - (ja.val : Int)
      refine Or.inr (Or.inr ⟨d, fun x hx y hy hrel => ?_, ib.val, ib.isLt, ja.val, ja.isLt, by dsimp [d]; omega, Or.inr ⟨hb, ha⟩⟩)
      refine ⟨hnq (.inl ⟨x, hx⟩), hnq (.inr ⟨y, hy⟩), ?_⟩
      by_cases hxb : x ≤ ib.val
      · have hr := hL (ib.val - x) (by dsimp [leftLen, d] at *; omega) (by dsimp [leftLen]; omega)
        dsimp [shiftLeft, pairAt] at hr
        have hi1 : (⟨ja.val - (ib.val - x), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [d] at *; omega)
        have hi2 : (⟨ib.val - (ib.val - x), by omega⟩ : Fin mX') = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi1, hi2] at hr; exact r1BP_symm hr
      · have hr := hR (x - ib.val) (by dsimp [rightLen, d] at *; omega) (by dsimp [rightLen]; omega)
        dsimp [shiftRight, pairAt] at hr
        have hi1 : (⟨ja.val + (x - ib.val), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [d] at *; omega)
        have hi2 : (⟨ib.val + (x - ib.val), by omega⟩ : Fin mX') = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi1, hi2] at hr; exact r1BP_symm hr
    | inr jb =>
      have hne : ja.val ≠ jb.val := by
        intro heq; have : ja = jb := Fin.ext heq; subst this
        dsimp [pairAt] at ha hb; rw [ha] at hb; cases hb
      by_cases hlt : ja.val < jb.val
      · let s := jb.val - ja.val
        refine Or.inr (Or.inl ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun j hj => ?_, ?_⟩)
        · refine ⟨hnq (.inr ⟨j, by omega⟩), hnq (.inr ⟨j + s, hj⟩), ?_⟩
          by_cases hja : j ≤ ja.val
          · have hr := hL (ja.val - j) (by dsimp [leftLen]; omega) (by dsimp [leftLen, s] at *; omega)
            dsimp [shiftLeft, pairAt] at hr
            have hi1 : (⟨ja.val - (ja.val - j), by omega⟩ : Fin mY) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hi2 : (⟨jb.val - (ja.val - j), by omega⟩ : Fin mY) = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rwa [hi1, hi2] at hr
          · have hr := hR (j - ja.val) (by dsimp [rightLen]; omega) (by dsimp [rightLen, s] at *; omega)
            dsimp [shiftRight, pairAt] at hr
            have hi1 : (⟨ja.val + (j - ja.val), by omega⟩ : Fin mY) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hi2 : (⟨jb.val + (j - ja.val), by omega⟩ : Fin mY) = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rwa [hi1, hi2] at hr
        · refine ⟨ja.val, by dsimp [s]; omega, Or.inl ⟨ha, ?_⟩⟩
          have hidx : (⟨ja.val + s, by dsimp [s]; omega⟩ : Fin mY) = jb :=
            Fin.ext (by dsimp [s]; omega)
          rw [hidx]; exact hb
      · let s := ja.val - jb.val
        refine Or.inr (Or.inl ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun j hj => ?_, ?_⟩)
        · refine ⟨hnq (.inr ⟨j, by omega⟩), hnq (.inr ⟨j + s, hj⟩), ?_⟩
          by_cases hjb : j ≤ jb.val
          · have hr := hL (jb.val - j) (by dsimp [leftLen, s] at *; omega) (by dsimp [leftLen]; omega)
            dsimp [shiftLeft, pairAt] at hr
            have hi1 : (⟨ja.val - (jb.val - j), by omega⟩ : Fin mY) = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            have hi2 : (⟨jb.val - (jb.val - j), by omega⟩ : Fin mY) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hr; exact r1BP_symm hr
          · have hr := hR (j - jb.val) (by dsimp [rightLen, s] at *; omega) (by dsimp [rightLen]; omega)
            dsimp [shiftRight, pairAt] at hr
            have hi1 : (⟨ja.val + (j - jb.val), by omega⟩ : Fin mY) = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            have hi2 : (⟨jb.val + (j - jb.val), by omega⟩ : Fin mY) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hr; exact r1BP_symm hr
        · refine ⟨jb.val, by dsimp [s]; omega, Or.inr ⟨hb, ?_⟩⟩
          have hidx : (⟨jb.val + s, by dsimp [s]; omega⟩ : Fin mY) = ja :=
            Fin.ext (by dsimp [s]; omega)
          rw [hidx]; exact ha

/-- Universal 1-colour `Blocks2` transfer under prefix truncation `r1X' pX X`. -/
private theorem r1_blocks2_transfer {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hstarX' : ∃ i : Fin (mX - pX), X ⟨i.val, by omega⟩ = .star)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq_new : ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c : Fin q}
    (hreach_c : ∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u)
    (hb : Blocks2 X Y c) :
    Blocks2 (r1X' pX X) Y c := by
  rcases hstarX' with ⟨i0, hi0_st⟩
  have hPL : ∃ k : Nat, ∃ w : VSlot mX mY, pairAt X Y w = .star ∧ leftLen mX mY w = k :=
    ⟨i0.val, .inl ⟨i0.val, by omega⟩, hi0_st, rfl⟩
  have hPR : ∃ k : Nat, ∃ w : VSlot mX mY, pairAt X Y w = .star ∧ rightLen mX mY w = k := by
    have hi0_lt := i0.isLt
    have hst_R : X ⟨i0.val + pX, by omega⟩ = .star := (hpX_fm i0.val (by omega)).symm.trans hi0_st
    exact ⟨mX - 1 - (i0.val + pX), .inl ⟨i0.val + pX, by omega⟩, hst_R, rfl⟩
  rcases exists_min_nat hPL with ⟨L_S, ⟨s_L, hsL_st, hsL_eq⟩, hL_least⟩
  rcases exists_min_nat hPR with ⟨R_S, ⟨s_R, hsR_st, hsR_eq⟩, hR_least⟩
  have hminL : ∀ w : VSlot mX mY, pairAt X Y w = .star → L_S ≤ leftLen mX mY w :=
    fun w hw => hL_least (leftLen mX mY w) ⟨w, hw, rfl⟩
  have hminR : ∀ w : VSlot mX mY, pairAt X Y w = .star → R_S ≤ rightLen mX mY w :=
    fun w hw => hR_least (rightLen mX mY w) ⟨w, hw, rfl⟩
  have hLS_lt : L_S < mX - pX := by
    have := hminL (.inl ⟨i0.val, by omega⟩) hi0_st
    dsimp [leftLen] at this
    have := i0.isLt; omega
  have hRS_lt : R_S < mX - pX := by
    have hi0_lt := i0.isLt
    have hst_R : X ⟨i0.val + pX, by omega⟩ = .star := (hpX_fm i0.val (by omega)).symm.trans hi0_st
    have := hminR (.inl ⟨i0.val + pX, by omega⟩) hst_R
    dsimp [rightLen] at this
    omega
  have hdL : dstar ≤ L_S := by
    have h := hmin.2 s_L hsL_st
    cases s_L with
    | inl i => dsimp [vslotDist2, slotDist] at h; dsimp [leftLen] at hsL_eq; omega
    | inr j => dsimp [vslotDist2, slotDist] at h; dsimp [leftLen] at hsL_eq; omega
  have hdR : dstar ≤ R_S := by
    have h := hmin.2 s_R hsR_st
    cases s_R with
    | inl i => dsimp [vslotDist2, slotDist] at h; dsimp [rightLen] at hsR_eq; omega
    | inr j => dsimp [vslotDist2, slotDist] at h; dsimp [rightLen] at hsR_eq; omega
  have hsL_ge : L_S ≤ leftLen mX mY s_L := Nat.le_of_eq hsL_eq.symm
  have hsR_ge : R_S ≤ rightLen mX mY s_R := Nat.le_of_eq hsR_eq.symm
  have hsL_in : inLeft pX s_L := by
    cases s_L with
    | inl i => dsimp [inLeft]; dsimp [leftLen] at hsL_eq; omega
    | inr _ => trivial
  have hsR_in : inRight pX s_R := by
    cases s_R with
    | inl i => dsimp [inRight]; dsimp [rightLen] at hsR_eq; omega
    | inr _ => trivial
  rcases blocks2_exists_winLR hsL_st hsR_st hsL_ge hsR_ge hminL hminR hsconn hb with ⟨u, hWu⟩
  rcases reach2_winLR_to_boundary hsL_ge hsR_ge hdL hdR (hreach_c u hWu.1) hWu with
    ⟨v, hWv, hv_bd⟩
  rcases hv_bd with hvL | hvR
  · have hv_in : inLeft pX v := by
      cases v with
      | inl i => dsimp [inLeft]; dsimp [leftLen] at hvL; omega
      | inr _ => trivial
    refine align_makes_blocks2 hnq_new
      (a := projR pX s_R hsR_in) (b := projL pX v hv_in)
      (by rw [pairAt_projR hpX_fm]; exact hsR_st)
      (by rw [pairAt_projL]; exact hWv.1) ?_ ?_
    · intro k hka hkb
      have hk_L : k ≤ L_S := by rw [leftLen_projL] at hkb; omega
      have hksR : k ≤ leftLen mX mY s_R := Nat.le_trans hka (leftLen_projR_le s_R hsR_in)
      have hkv : k ≤ leftLen mX mY v := by rwa [leftLen_projL] at hkb
      rw [pairAt_projR_shiftLeft hpX_fm s_R hsR_in hka hksR,
          pairAt_projL_shiftLeft v hv_in hkb hkv]
      rw [starConn_shiftLeft hminL (hsconn s_R s_L hsR_st hsL_st) hk_L hksR (Nat.le_trans hk_L hsL_ge)]
      exact hWv.2.1 k hk_L hkv
    · intro k hka hkb
      have hk_R : k ≤ R_S := by rw [rightLen_projR] at hka; omega
      have hksR : k ≤ rightLen mX mY s_R := by rwa [rightLen_projR] at hka
      have hkv : k ≤ rightLen mX mY v := Nat.le_trans hkb (rightLen_projL_le v hv_in)
      rw [pairAt_projR_shiftRight hpX_fm s_R hsR_in hka hksR,
          pairAt_projL_shiftRight v hv_in hkb hkv]
      exact hWv.2.2 k hk_R hkv
  · have hv_in : inRight pX v := by
      cases v with
      | inl i => dsimp [inRight]; dsimp [rightLen] at hvR; omega
      | inr _ => trivial
    refine align_makes_blocks2 hnq_new
      (a := projL pX s_L hsL_in) (b := projR pX v hv_in)
      (by rw [pairAt_projL]; exact hsL_st)
      (by rw [pairAt_projR hpX_fm]; exact hWv.1) ?_ ?_
    · intro k hka hkb
      have hk_L : k ≤ L_S := by rw [leftLen_projL] at hka; omega
      have hksL : k ≤ leftLen mX mY s_L := by rwa [leftLen_projL] at hka
      have hkv : k ≤ leftLen mX mY v := Nat.le_trans hkb (leftLen_projR_le v hv_in)
      rw [pairAt_projL_shiftLeft s_L hsL_in hka hksL,
          pairAt_projR_shiftLeft hpX_fm v hv_in hkb hkv]
      exact hWv.2.1 k hk_L hkv
    · intro k hka hkb
      have hk_R : k ≤ R_S := by rw [rightLen_projR] at hkb; omega
      have hksL : k ≤ rightLen mX mY s_L := Nat.le_trans hka (rightLen_projL_le s_L hsL_in)
      have hkv : k ≤ rightLen mX mY v := by rwa [rightLen_projR] at hkb
      rw [pairAt_projL_shiftRight s_L hsL_in hka hksL,
          pairAt_projR_shiftRight hpX_fm v hv_in hkb hkv]
      rw [starConn_shiftRight hminR (hsconn s_L s_R hsL_st hsR_st) hk_R hksL (Nat.le_trans hk_R hsR_ge)]
      exact hWv.2.2 k hk_R hkv

/-- **`R1_CX`**: prefix truncation of `X` (`r1X' pX X`) for arbitrary `(mX, mY)`. -/
theorem rect_r1_cx_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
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
  have hstarX' : ∃ i : Fin (mX - pX), X ⟨i.val, by omega⟩ = .star := ⟨⟨i_st, by omega⟩, hXi_st⟩
  have hnq_new := r1_hnq_new hinv hpX_le
  have hsoft : SoftRectInv (r1X' pX X) Y dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := hmX'
      hmY := hinv.hmY
      hmin := r1_min_new hinv hpX_fm hmX'
      hnq := hnq_new
      hstarX := hstarX'
      hstarY := hinv.hstarY
      hsconn := r1_starConn_transfer hinv hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX'
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := r1_reach2_transfer hinv hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hmX' hnq_new
      hb0 := r1_blocks2_transfer hpX_le hpX_fm hstarX' hinv.hmin hnq_new hinv.hsconn
        (fun u hu => hinv.hreach u (Or.inl hu)) hinv.hb0
      hb1 := r1_blocks2_transfer hpX_le hpX_fm hstarX' hinv.hmin hnq_new hinv.hsconn
        (fun u hu => hinv.hreach u (Or.inr (Or.inl hu))) hinv.hb1
      hb2 := r1_blocks2_transfer hpX_le hpX_fm hstarX' hinv.hmin hnq_new hinv.hsconn
        (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))) hinv.hb2
      hb3 := r1_blocks2_transfer hpX_le hpX_fm hstarX' hinv.hmin hnq_new hinv.hsconn
        (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hsoft with hfalse | hinv'
  · exact Or.inl hfalse
  · exact Or.inr ⟨mX - pX, mY, r1X' pX X, Y, by omega, hinv'⟩

end WordOverlapProofs.Pair
