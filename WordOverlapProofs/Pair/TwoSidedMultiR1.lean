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

private def R1Prop {mX mY q : Nat} (pX : Nat)
    (X : PWord mX q) (Y : PWord mY q) (P : VSlot (mX - pX) mY → Prop) : VSlot mX mY → Prop
  | .inl i =>
      (∀ hi_lt : i.val < mX - pX, P (.inl ⟨i.val, hi_lt⟩)) ∧
      (∀ _ : pX ≤ i.val, P (.inl ⟨i.val - pX, by omega⟩)) ∧
      (mX - pX ≤ i.val → i.val < pX →
        ∃ (d : Int) (j : Fin mY), StarCrossShift X Y d ∧ HitsGap mX mY pX d ∧
          (i.val : Int) = (j.val : Int) + d ∧ P (.inr j))
  | .inr j => P (.inr j)

private theorem r1_step_XX {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {P : VSlot (mX - pX) mY → Prop}
    (hP : ∀ {u v}, P u → SoftEdge (r1X' pX X) Y u v → P v)
    (hpX_pos : 0 < pX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    {i₁ i₂ : Fin mX} {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) (hib : i₂.val = i₁.val + p)
    {a b : VSlot mX mY} (hpair : (a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))
    (iha : R1Prop pX X Y P a) :
    R1Prop pX X Y P b := by
  have hXp_fm_pX : FullMatch1 (r1X' pX X) pX := fun i hi => hpX_fm i (by omega)
  have hlt_mX : p < mX := by omega
  rcases fullMatch1_prefix_decomp hpX_pos hpX_fm hpX_min hp0 hlt_mX hfm with
      hp_eq | ⟨hppX, hpm', hXp_fm⟩ | ⟨hppX, hpm', k, hpk⟩
  · have hi1_lt : i₁.val < mX - pX := by have := i₂.isLt; omega
    have hi2_ge : pX ≤ i₂.val := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun hi2_lt => ?_, fun _ => ?_, fun _ _ => by omega⟩
      · exact hP (iha.1 hi1_lt) (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val, hi2_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · have hidx : (⟨i₁.val, hi1_lt⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]; exact iha.1 hi1_lt
    · refine ⟨fun _ => ?_, fun hi1_ge => ?_, fun _ _ => by omega⟩
      · have hidx : (⟨i₂.val - pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]; exact iha.2.1 hi2_ge
      · exact hP (iha.2.1 hi2_ge) (Or.inl ⟨⟨i₁.val - pX, by omega⟩, ⟨i₂.val - pX, by omega⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
  · have hi1_lt : i₁.val < mX - pX := by have := i₂.isLt; omega
    have hi2_ge : pX ≤ i₂.val := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hstep_ge : P (.inl ⟨i₂.val - pX, by omega⟩) :=
        hP (iha.1 hi1_lt) (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val - pX, by omega⟩, p - pX, by omega, hXp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      refine ⟨fun hi2_lt => ?_, fun _ => hstep_ge, fun _ _ => by omega⟩
      exact hP hstep_ge (Or.inl ⟨⟨i₂.val - pX, by omega⟩, ⟨i₂.val, hi2_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    · have hstep_lt : P (.inl ⟨i₁.val, hi1_lt⟩) :=
        hP (iha.2.1 hi2_ge) (Or.inl ⟨⟨i₁.val, hi1_lt⟩, ⟨i₂.val - pX, by omega⟩, p - pX, by omega, hXp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
      refine ⟨fun _ => hstep_lt, fun hi1_ge => ?_, fun _ _ => by omega⟩
      exact hP hstep_lt (Or.inl ⟨⟨i₁.val - pX, by omega⟩, ⟨i₁.val, hi1_lt⟩, pX, hpX_pos, hXp_fm_pX, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
  · have hpk' : k * pX = p := by rw [Nat.mul_comm]; exact hpk.symm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun hi2_lt => ?_, fun hi2_ge => ?_, fun _ _ => by omega⟩
      · have hi1_lt : i₁.val < mX - pX := by omega
        rw [← (Fin.ext (by dsimp; omega) : (⟨i₁.val + k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val, hi2_lt⟩)]
        exact softEdge_walk_X_r (r1X' pX X) Y P hP hpX_pos hXp_fm_pX k i₁.val (by omega) (iha.1 hi1_lt)
      · have hi2_isLt := i₂.isLt
        by_cases hi1_lt : i₁.val < mX - pX
        · have hk1 : (k - 1) * pX + pX = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          rw [← (Fin.ext (by dsimp; omega) : (⟨i₁.val + (k - 1) * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩)]
          exact softEdge_walk_X_r (r1X' pX X) Y P hP hpX_pos hXp_fm_pX (k - 1) i₁.val (by omega) (iha.1 hi1_lt)
        · have hi1_ge : pX ≤ i₁.val := by
            have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
            omega
          rw [← (Fin.ext (by dsimp; omega) : (⟨(i₁.val - pX) + k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₂.val - pX, by omega⟩)]
          exact softEdge_walk_X_r (r1X' pX X) Y P hP hpX_pos hXp_fm_pX k (i₁.val - pX) (by omega) (iha.2.1 hi1_ge)
    · refine ⟨fun hi1_lt => ?_, fun hi1_ge => ?_, fun _ _ => by omega⟩
      · by_cases hi2_lt : i₂.val < mX - pX
        · rw [← (Fin.ext (by dsimp; omega) : (⟨i₂.val - k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩)]
          exact softEdge_walk_X_l (r1X' pX X) Y P hP hpX_pos hXp_fm_pX k i₂.val (by omega) hi2_lt (iha.1 hi2_lt)
        · have hi2_ge : pX ≤ i₂.val := by
            have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
            omega
          have hk1 : (k - 1) * pX + pX = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          rw [← (Fin.ext (by dsimp; omega) : (⟨(i₂.val - pX) - (k - 1) * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val, hi1_lt⟩)]
          exact softEdge_walk_X_l (r1X' pX X) Y P hP hpX_pos hXp_fm_pX (k - 1) (i₂.val - pX) (by omega) (by have := i₂.isLt; omega) (iha.2.1 hi2_ge)
      · have hi2_ge : pX ≤ i₂.val := by
          have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
          have := i₂.isLt; omega
        rw [← (Fin.ext (by dsimp; omega) : (⟨(i₂.val - pX) - k * pX, by omega⟩ : Fin (mX - pX)) = ⟨i₁.val - pX, by omega⟩)]
        exact softEdge_walk_X_l (r1X' pX X) Y P hP hpX_pos hXp_fm_pX k (i₂.val - pX) (by omega) (by have := i₂.isLt; omega) (iha.2.1 hi2_ge)

private theorem r1_step_XY {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    {P : VSlot (mX - pX) mY → Prop}
    (hP : ∀ {u v}, P u → SoftEdge (r1X' pX X) Y u v → P v)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX) (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {i : Fin mX} {j : Fin mY} {d : Int} (hfc : FullMatchCross X Y d)
    (hrel : (i.val : Int) - d = (j.val : Int))
    {a b : VSlot mX mY} (hpair : (a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i))
    (iha : R1Prop pX X Y P a) :
    R1Prop pX X Y P b := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hi_lt : i.val < mX - pX
    · exact hP (iha.1 hi_lt)
        (Or.inr (Or.inr ⟨⟨i.val, hi_lt⟩, j, d, r1_hsfc_L hpX_le hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
    · by_cases hi_ge : pX ≤ i.val
      · exact hP (iha.2.1 hi_ge)
          (Or.inr (Or.inr ⟨⟨i.val - pX, by omega⟩, j, d - (pX : Int), r1_hsfc_R hpX_fm hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
      · rcases iha.2.2 (by omega) (by omega) with ⟨d₁, j₁, hsc1, hgap1, hrel1, hj1_p⟩
        have hgap2 : HitsGap mX mY pX d := by have := j.isLt; exact ⟨by omega, by omega⟩
        have hsc2 : StarCrossShift X Y d := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap2
        by_cases hdeq : d₁ = d
        · rw [← (Fin.ext (by omega) : j₁ = j)]; exact hj1_p
        · by_cases hd12 : d₁ < d
          · have hdiff := hgap_uniq d₁ d hd12 hsc1 hsc2 hgap1 hgap2
            have hfmY := fullMatchCross_diff_region_makes_fmY hd12 hsc1.1 hfc hdiff
            let p : Nat := (d - d₁).toNat
            rw [← (Fin.ext (by dsimp [p]; omega) : (⟨j.val + p, by dsimp [p]; have := j₁.isLt; omega⟩ : Fin mY) = j₁)] at hj1_p
            have hres := softEdge_walk_Y_l (r1X' pX X) Y P hP (by omega) hfmY 1 (j.val + p) (by omega) (by have := j₁.isLt; omega) hj1_p
            rwa [(Fin.ext (by simp) : (⟨j.val + p - 1 * p, by omega⟩ : Fin mY) = j)] at hres
          · have hd21 : d < d₁ := by omega
            have hdiff := hgap_uniq d d₁ hd21 hsc2 hsc1 hgap2 hgap1
            have hfmY := fullMatchCross_diff_region_makes_fmY hd21 hfc hsc1.1 hdiff
            let p : Nat := (d₁ - d).toNat
            rw [← (Fin.ext (by simp [p]; omega) : (⟨j₁.val + 1 * p, by dsimp [p]; have := j.isLt; omega⟩ : Fin mY) = j)]
            exact softEdge_walk_Y_r (r1X' pX X) Y P hP (by omega) hfmY 1 j₁.val (by omega) hj1_p
  · refine ⟨fun hi_lt => ?_, fun hi_ge => ?_, fun _ _ => ?_⟩
    · exact hP iha (Or.inr (Or.inr ⟨⟨i.val, hi_lt⟩, j, d, r1_hsfc_L hpX_le hfc, by exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
    · exact hP iha (Or.inr (Or.inr ⟨⟨i.val - pX, by omega⟩, j, d - (pX : Int), r1_hsfc_R hpX_fm hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
    · have hgap : HitsGap mX mY pX d := by have := j.isLt; exact ⟨by omega, by omega⟩
      exact ⟨d, j, fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc hgap, hgap, by omega, iha⟩

private theorem r1_step_prop {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    {P : VSlot (mX - pX) mY → Prop}
    (hP : ∀ {u v}, P u → SoftEdge (r1X' pX X) Y u v → P v)
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {a b : VSlot mX mY} (hedge : FullMatchEdge X Y a b)
    (iha : R1Prop pX X Y P a) :
    R1Prop pX X Y P b := by
  rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
  · exact r1_step_XX hP hpX_pos hpX_fm hpX_min hp0 hfm hib hpair iha
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hP iha (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩))
    · exact hP iha (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩))
  · exact r1_step_XY hP hinv hpX_le hpX_fm hXX hgap_uniq hfc hrel hpair iha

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
  have hreach_prop : ∀ {u : VSlot mX mY}, Reach2 X Y dstar u →
      R1Prop pX X Y (SoftReach2 (r1X' pX X) Y dstar) u := by
    intro u hr
    induction hr with
    | shell u _ hud =>
      cases u with
      | inr j => exact SoftReach2.shell (.inr j) (hnq_new (.inr j)) hud
      | inl i =>
        have hi_isLt := i.isLt
        refine ⟨fun hi_lt => ?_, fun hi_ge => ?_, fun _ _ => ?_⟩
        · exact SoftReach2.shell (.inl ⟨i.val, hi_lt⟩) (hnq_new _) (by dsimp [vslotDist2, slotDist] at hud ⊢; omega)
        · exact SoftReach2.shell (.inl ⟨i.val - pX, by omega⟩) (hnq_new _) (by dsimp [vslotDist2, slotDist] at hud ⊢; omega)
        · dsimp [vslotDist2, slotDist] at hud; omega
    | step _ _ _ hedge _ ih =>
      exact r1_step_prop (softReach2_step_of_softEdge hnq_new) hinv hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hedge ih
  intro u hu
  cases u with
  | inr j => exact hreach_prop (hinv.hreach (.inr j) hu)
  | inl i => exact (hreach_prop (hinv.hreach (.inl ⟨i.val, by omega⟩) hu)).1 i.isLt

private theorem r1_starConn_transfer {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hpX_pos : 0 < pX) (hpX_le : pX ≤ mX) (hpX_fm : FullMatch1 X pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hXX : StarXXShift X dstar pX)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (_hmX' : 2 * dstar + 1 ≤ mX - pX) :
    ∀ u v : VSlot (mX - pX) mY,
      pairAt (r1X' pX X) Y u = .star → pairAt (r1X' pX X) Y v = .star →
      SoftStarConn (r1X' pX X) Y u v := by
  have hXp_fm_pX : FullMatch1 (r1X' pX X) pX := fun i hi => hpX_fm i (by omega)
  have hinv_star : ∀ (u₀ : VSlot (mX - pX) mY) {a b : VSlot mX mY},
      R1Prop pX X Y (SoftStarConn (r1X' pX X) Y u₀) a → StarConn X Y a b →
      R1Prop pX X Y (SoftStarConn (r1X' pX X) Y u₀) b := by
    intro u₀ a b ha hsc
    induction hsc with
    | refl _ => exact ha
    | step _ hedge _ ih =>
      exact r1_step_prop softStarConn_step_of_softEdge hinv hpX_pos hpX_le hpX_fm hpX_min hXX hgap_uniq hedge ih
  intro u v hu hv
  cases u with
  | inr j =>
    have hinit : R1Prop pX X Y (SoftStarConn (r1X' pX X) Y (.inr j)) (.inr j) := SoftStarConn.refl (.inr j) hu
    cases v with
    | inr j' => exact hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inr j') hu hv)
    | inl i' => exact (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val, by omega⟩) hu hv)).1 i'.isLt
  | inl i =>
    have hi_isLt := i.isLt
    have hinit : R1Prop pX X Y (SoftStarConn (r1X' pX X) Y (.inl i)) (.inl ⟨i.val, by omega⟩) :=
      ⟨fun _ => SoftStarConn.refl (.inl i) hu,
       fun hge => softStarConn_step_of_softEdge (SoftStarConn.refl (.inl i) hu)
         (Or.inl ⟨⟨i.val - pX, by dsimp at hge; omega⟩, i, pX, hpX_pos, hXp_fm_pX, by dsimp at hge ⊢; omega, Or.inr ⟨rfl, rfl⟩⟩),
       fun hg1 _ => by dsimp at hg1; omega⟩
    cases v with
    | inr j' => exact hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inr j') hu hv)
    | inl i' => exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu hv)).1 i'.isLt

private theorem r1_hnq_new {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {dstar pX : Nat}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hpX_le : pX ≤ mX) :
    ∀ u : VSlot (mX - pX) mY, pairAt (r1X' pX X) Y u ≠ .qmark := by
  intro u
  cases u with
  | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
  | inr j => exact hinv.hnq (.inr j)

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
  have hstarM : ∃ sL sR : VSlot mX mY,
      pairAt X Y sL = .star ∧ pairAt X Y sR = .star ∧
      leftLen mX mY sL + rightLen mX mY sR + 1 ≤ min (mX - pX) mY := by
    by_cases h : mX - pX ≤ mY
    · exact ⟨.inl ⟨i_st, by omega⟩, .inl ⟨i_st + pX, hi_st⟩, hXi_st,
        (hpX_fm i_st hi_st).symm.trans hXi_st,
        by dsimp [leftLen, rightLen]; omega⟩
    · rcases hinv.hstarY with ⟨j_st, hYj_st⟩
      exact ⟨.inr j_st, .inr j_st, hYj_st, hYj_st,
        by dsimp [leftLen, rightLen]; have := j_st.isLt; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u) →
      Blocks2 X Y c → Blocks2 (r1X' pX X) Y c :=
    fun hrc hb => universal_blocks2_transfer
      (A_X := mX - pX) (B_X := mX - pX) (A_Y := mY) (B_Y := mY) (M := min (mX - pX) mY)
      hinv.hmin hnq_new hinv.hsconn
      (Nat.le_refl _) (by omega) (fun _ _ => rfl)
      (Nat.le_refl _) (by omega) (fun k hk => by
        have h := hpX_fm (mX - pX - 1 - k) (by omega)
        have hidx : (⟨mX - pX - 1 - k + pX, by omega⟩ : Fin mX) = ⟨mX - 1 - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at h)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      hstarM hrc hb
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
      hb0 := hb_reduce (fun u hu => hinv.hreach u (Or.inl hu)) hinv.hb0
      hb1 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inl hu))) hinv.hb1
      hb2 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))) hinv.hb2
      hb3 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hsoft with hfalse | hinv'
  · exact Or.inl hfalse
  · exact Or.inr ⟨mX - pX, mY, r1X' pX X, Y, by omega, hinv'⟩

end WordOverlapProofs.Pair
