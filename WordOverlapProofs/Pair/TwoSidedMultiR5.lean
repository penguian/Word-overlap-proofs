import WordOverlapProofs.Pair.TwoSidedMulti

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

theorem r5_fmY_q0 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hfc0 : FullMatchCross X Y d₀) (hfc1 : FullMatchCross X Y d₁) :
    FullMatch1 Y (d₁.toNat - d₀.toNat) := by
  intro j hj
  have hxq : j + d₁.toNat < mX := by omega
  have h1 := hfc1.2 (j + d₁.toNat) hxq j (by omega) (by omega)
  have h0 := hfc0.2 (j + d₁.toNat) hxq (j + (d₁.toNat - d₀.toNat)) hj (by omega)
  exact h1.symm.trans h0

theorem r5_no_cross_between {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (_hd1_lt : d₁.toNat < mX)
    (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    {d : Int} (hd_gt : d₀ < d) (hd_lt : d < d₁) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hd1star with ⟨_, i₁, j₁, hij, _, hj₁⟩
  let x₀ : Nat := j₁.val + d.toNat
  have hi1_lt := i₁.isLt
  have hx0_lt : x₀ < mX := by dsimp [x₀]; omega
  have heq := hfc.2 x₀ hx0_lt j₁.val j₁.isLt (by dsimp [x₀]; omega)
  exact hno_bet d hd_gt hd_lt ⟨hfc, ⟨x₀, hx0_lt⟩, j₁, by dsimp [x₀]; omega, heq.trans hj₁, hj₁⟩

theorem r5_gap_unreachable {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd1_M : (mX : Int) - mY < d₁) (hd1_lt : d₁.toNat < mX)
    (hrem : 2 * dstar + 1 ≤ mX - d₁.toNat)
    (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {i : Fin mX} (hg1 : d₀.toNat + mY ≤ i.val) (hg2 : i.val < d₁.toNat) :
    ¬ Reach2 X Y dstar (.inl i) := by
  have hmY := hinv.hmY
  intro hr
  have hwalk : ∀ {w : VSlot mX mY}, Reach2 X Y dstar w →
      match w with
      | .inl x => ¬ (d₀.toNat + mY ≤ x.val ∧ x.val < d₁.toNat)
      | .inr _ => True := by
    intro w hrw
    induction hrw with
    | shell u _ hud =>
      cases u with
      | inr _ => trivial
      | inl x =>
        intro ⟨hx1, hx2⟩
        have hx_lt := x.isLt
        dsimp [vslotDist2, slotDist] at hud
        omega
    | step a b _ hedge _ ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨_, _, _, _, _, _, hpair⟩ | ⟨i', j', d, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro ⟨h1, _⟩; have := i₂.isLt; omega
        · intro ⟨_, h2⟩; have := i₂.isLt; omega
      · rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · trivial
        · intro ⟨h1, h2⟩
          have hj_lt := j'.isLt
          exact r5_no_cross_between hd0_0 hd1_lt hd1star hno_bet (by omega) (by omega) hfc
  exact hwalk hr ⟨hg1, hg2⟩

theorem r5_gap_nostar {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd1_M : (mX : Int) - mY < d₁) (hd1_lt : d₁.toNat < mX)
    (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    (i : Fin mX) (hg1 : d₀.toNat + mY ≤ i.val) (hg2 : i.val < d₁.toNat) :
    X i ≠ .star := by
  intro hi_st
  have hwalk : ∀ {w : VSlot mX mY}, StarConn X Y (.inl i) w →
      w = .inl i ∨
      ∃ d : Int, d₀ < d ∧ d < d₁ ∧ FullMatchCross X Y d := by
    intro w hsc
    induction hsc with
    | refl _ => exact Or.inl rfl
    | @step a b _ hedge _ ih =>
      rcases ih with rfl | hbad
      · rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
            ⟨_, _, _, _, _, _, hpair⟩ | ⟨i', j', d, hfc, hrel, hpair⟩
        · have hpb := hp_bnd p hp0 hfm
          rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hi1 := Sum.inl.inj h1; have heq : i₁.val = i.val := (congrArg Fin.val hi1).symm
            have hi2_lt := i₂.isLt; omega
          · have hi2 := Sum.inl.inj h1; have heq : i₂.val = i.val := (congrArg Fin.val hi2).symm
            have hi2_lt := i₂.isLt; omega
        · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hi' := Sum.inl.inj h1; have heq : i'.val = i.val := (congrArg Fin.val hi').symm
            have hj_lt := j'.isLt
            exact Or.inr ⟨d, by omega, by omega, hfc⟩
          · exact absurd h1 (by simp)
      · exact Or.inr hbad
  rcases hinv.hstarY with ⟨j₀, hj₀⟩
  rcases hwalk (hinv.hsconn (.inl i) (.inr j₀) hi_st hj₀) with hcon | ⟨d, hd1, hd2, hfc⟩
  · exact absurd hcon (by simp)
  · exact r5_no_cross_between hd0_0 hd1_lt hd1star hno_bet hd1 hd2 hfc

theorem r5_fmY_of_lt_d0 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY)
    (hd_lt : d < d₀) (hfc0 : FullMatchCross X Y d₀) (hfc : FullMatchCross X Y d) :
    FullMatch1 Y (d₀ - d).toNat := by
  intro z hz
  let x : Nat := z + d₀.toNat
  have hx_lt : x < mX := by dsimp [x]; omega
  have h0 := hfc0.2 x hx_lt z (by omega) (by dsimp [x]; omega)
  have hd := hfc.2 x hx_lt (z + (d₀ - d).toNat) hz (by dsimp [x]; omega)
  exact h0.symm.trans hd

theorem r5_min_new {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁) :
    HasMinStarDist2 (r5X' (d₁.toNat - d₀.toNat) X) Y dstar := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  have hrem := r5_rem_ge hmin hd0_0 hd01 hd1_M hd1star
  have hge_dstar : ∀ u : VSlot (mX - q0) mY,
      pairAt (r5X' q0 X) Y u = .star → dstar ≤ vslotDist2 (mX - q0) mY u := by
    intro u hust
    cases u with
    | inr j =>
      exact hmin.2 (.inr j) hust
    | inl i =>
      dsimp [pairAt, r5X', r4Y'] at hust
      have hi_lt := i.isLt
      have hx_dist := hmin.2 (.inl ⟨i.val, by omega⟩) hust
      dsimp [vslotDist2, slotDist] at hx_dist ⊢
      have hleft : dstar ≤ i.val := by omega
      have hright : dstar ≤ (mX - q0) - 1 - i.val := by
        by_cases hid0 : i.val < d0N
        · omega
        · have hy_lt : i.val - d0N < mY := by omega
          have hiq_lt : i.val + q0 < mX := by omega
          have hy_eq := hd0star.1.2 i.val (by omega) (i.val - d0N) hy_lt (by dsimp [d0N]; omega)
          have hx_eq := hd1star.1.2 (i.val + q0) hiq_lt (i.val - d0N) hy_lt (by dsimp [d0N, d1N, q0]; omega)
          have hiq_st : X ⟨i.val + q0, hiq_lt⟩ = .star := by
            rw [hx_eq, ← hy_eq]; exact hust
          have hx_dist2 := hmin.2 (.inl ⟨i.val + q0, hiq_lt⟩) hiq_st
          dsimp [vslotDist2, slotDist] at hx_dist2
          omega
      omega
  rcases hmin.1 with ⟨u₀, hu0st, hu0dist⟩
  have hwit : ∃ u' : VSlot (mX - q0) mY,
      pairAt (r5X' q0 X) Y u' = .star ∧ vslotDist2 (mX - q0) mY u' ≤ dstar := by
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
      · by_cases hi2 : i.val < d1N
        · omega
        · have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 (i := i.val) (by omega) hi_lt
          refine ⟨.inl ⟨i.val - q0, hsf.1⟩, ?_, ?_⟩
          · dsimp [pairAt]
            change r5X' q0 X ⟨i.val - (d₁.toNat - d₀.toNat), _⟩ = .star
            rw [hsf.2]; exact hu0st
          · dsimp [vslotDist2, slotDist]; omega
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩

theorem r5_fmX_transfer {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hfc0 : FullMatchCross X Y d₀) (hfc1 : FullMatchCross X Y d₁)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    0 < p - (d₁.toNat - d₀.toNat) ∧
      FullMatch1 (r5X' (d₁.toNat - d₀.toNat) X) (p - (d₁.toNat - d₀.toNat)) := by
  have hpb := hp_bnd p hp0 hfm
  let q0 := d₁.toNat - d₀.toNat
  refine ⟨by omega, ?_⟩
  intro i hi
  have hip : i + p < mX := by omega
  have hi_ge : d₁.toNat ≤ i + p := by omega
  have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hfc0 hfc1 hi_ge hip
  have heq := hfm i hip
  have hidx : (⟨i + p - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨i + (p - q0), hi⟩ :=
    Fin.ext (by dsimp [q0]; omega)
  have heq' : r5X' q0 X ⟨i + (p - q0), hi⟩ = X ⟨i + p, hip⟩ := by
    rw [← hidx]; exact hsf.2
  dsimp [r5X', r4Y']
  exact heq.trans heq'.symm

theorem r5_fmc_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {q0 : Nat} {d : Int} (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r5X' q0 X) Y d := by
  intro x hx y hy hrel
  dsimp [r5X', r4Y']
  exact hfc.2 x (by omega) y hy hrel

theorem r5_fmc_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hfc0 : FullMatchCross X Y d₀) (hfc1 : FullMatchCross X Y d₁)
    {d : Int} (hd : d₁ ≤ d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r5X' (d₁.toNat - d₀.toNat) X) Y (d - ((d₁.toNat - d₀.toNat : Nat) : Int)) := by
  intro x hx y hy hrel
  let q0 := d₁.toNat - d₀.toNat
  have hxq_ge : d₁.toNat ≤ x + q0 := by dsimp [q0]; omega
  have hxq_lt : x + q0 < mX := by dsimp [q0] at *; omega
  have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hfc0 hfc1 hxq_ge hxq_lt
  have hidx : (⟨x + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x, hx⟩ :=
    Fin.ext (by dsimp [q0]; omega)
  have heq_r : r5X' q0 X ⟨x, hx⟩ = X ⟨x + q0, hxq_lt⟩ := by
    rw [← hidx]; exact hsf.2
  exact heq_r.trans (hfc.2 (x + q0) hxq_lt y hy (by dsimp [q0]; omega))

private theorem r5_softReach_L_to_R {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hrem_lt : mX - d₁.toNat < mY)
    (hfc0 : FullMatchCross X Y d₀) (hfc1 : FullMatchCross X Y d₁)
    {i : Nat} (hi_ge : d₁.toNat ≤ i) (hi_lt : i < mX - (d₁.toNat - d₀.toNat))
    (hr : SoftReach2 (r5X' (d₁.toNat - d₀.toNat) X) Y dstar (.inl ⟨i, hi_lt⟩)) :
    SoftReach2 (r5X' (d₁.toNat - d₀.toNat) X) Y dstar (.inl ⟨i - (d₁.toNat - d₀.toNat), by omega⟩) := by
  let q0 := d₁.toNat - d₀.toNat
  have hy0_lt : i - d₀.toNat < mY := by omega
  have hy1_lt : i - d₁.toNat < mY := by omega
  have hnqY : ∀ j : Fin mY, pairAt (r5X' q0 X) Y (.inr j) ≠ .qmark := fun j => hnq (.inr j)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r5X' q0 X) Y (.inl k) ≠ .qmark := fun k =>
    hnq (.inl ⟨k.val, by omega⟩)
  have h1 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i - d₀.toNat, hy0_lt⟩) := by
    refine .step (.inl ⟨i, hi_lt⟩) (.inr ⟨i - d₀.toNat, hy0_lt⟩) hr ?_ (hnqY _)
    exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, d₀,
      r5_fmc_L hfc0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
  have h2 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i - d₁.toNat, hy1_lt⟩) := by
    refine .step (.inr ⟨i - d₀.toNat, hy0_lt⟩) (.inr ⟨i - d₁.toNat, hy1_lt⟩) h1 ?_ (hnqY _)
    exact Or.inr (Or.inl ⟨⟨i - d₁.toNat, hy1_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, q0,
      by dsimp [q0]; omega, r5_fmY_q0 hd0_0 hd01 hd1_M hfc0 hfc1,
      by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
  refine .step (.inr ⟨i - d₁.toNat, hy1_lt⟩) (.inl ⟨i - q0, by omega⟩) h2 ?_ (hnqX _)
  exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₁.toNat, hy1_lt⟩, d₀,
    r5_fmc_L hfc0, by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)

private theorem r5_softReach_R_to_L {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hrem_lt : mX - d₁.toNat < mY)
    (hfc0 : FullMatchCross X Y d₀) (hfc1 : FullMatchCross X Y d₁)
    {i : Nat} (hi_ge : d₁.toNat ≤ i) (hi_lt : i < mX - (d₁.toNat - d₀.toNat))
    (hr : SoftReach2 (r5X' (d₁.toNat - d₀.toNat) X) Y dstar (.inl ⟨i - (d₁.toNat - d₀.toNat), by omega⟩)) :
    SoftReach2 (r5X' (d₁.toNat - d₀.toNat) X) Y dstar (.inl ⟨i, hi_lt⟩) := by
  let q0 := d₁.toNat - d₀.toNat
  have hy0_lt : i - d₀.toNat < mY := by omega
  have hy1_lt : i - d₁.toNat < mY := by omega
  have hnqY : ∀ j : Fin mY, pairAt (r5X' q0 X) Y (.inr j) ≠ .qmark := fun j => hnq (.inr j)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r5X' q0 X) Y (.inl k) ≠ .qmark := fun k =>
    hnq (.inl ⟨k.val, by omega⟩)
  have h1 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i - d₁.toNat, hy1_lt⟩) := by
    refine .step (.inl ⟨i - q0, by omega⟩) (.inr ⟨i - d₁.toNat, hy1_lt⟩) hr ?_ (hnqY _)
    exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₁.toNat, hy1_lt⟩, d₀,
      r5_fmc_L hfc0, by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
  have h2 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i - d₀.toNat, hy0_lt⟩) := by
    refine .step (.inr ⟨i - d₁.toNat, hy1_lt⟩) (.inr ⟨i - d₀.toNat, hy0_lt⟩) h1 ?_ (hnqY _)
    exact Or.inr (Or.inl ⟨⟨i - d₁.toNat, hy1_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, q0,
      by dsimp [q0]; omega, r5_fmY_q0 hd0_0 hd01 hd1_M hfc0 hfc1,
      by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
  refine .step (.inr ⟨i - d₀.toNat, hy0_lt⟩) (.inl ⟨i, hi_lt⟩) h2 ?_ (hnqX _)
  exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, d₀,
    r5_fmc_L hfc0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)

private def R5ReachProp {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar d0N d1N : Nat) : VSlot mX mY → Prop
  | .inl i =>
    ¬ (d0N + mY ≤ i.val ∧ i.val < d1N) ∧
    (∀ (hi1 : i.val < mX - (d1N - d0N)),
      SoftReach2 (r5X' (d1N - d0N) X) Y dstar (.inl ⟨i.val, hi1⟩)) ∧
    (∀ (hi2 : d1N ≤ i.val),
      SoftReach2 (r5X' (d1N - d0N) X) Y dstar (.inl ⟨i.val - (d1N - d0N), by omega⟩)) ∧
    (∀ (hi3 : mX - (d1N - d0N) ≤ i.val ∧ i.val < d1N),
      ∃ (hy : i.val - d0N < mY),
      SoftReach2 (r5X' (d1N - d0N) X) Y dstar (.inr ⟨i.val - d0N, hy⟩))
  | .inr j =>
    SoftReach2 (r5X' (d1N - d0N) X) Y dstar (.inr j)

theorem r5_reach2_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {u : VSlot (mX - (d₁.toNat - d₀.toNat)) mY}
    (hr : Reach2 X Y dstar (match u with
      | .inl i => .inl ⟨i.val, by omega⟩
      | .inr j => .inr j)) :
    SoftReach2 (r5X' (d₁.toNat - d₀.toNat) X) Y dstar u := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  have hrem := r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star
  have hnqY : ∀ j : Fin mY, pairAt (r5X' q0 X) Y (.inr j) ≠ .qmark := fun j => hinv.hnq (.inr j)
  have hnqX : ∀ k : Fin (mX - q0), pairAt (r5X' q0 X) Y (.inl k) ≠ .qmark := fun k =>
    hinv.hnq (.inl ⟨k.val, by omega⟩)
  have hwalk : ∀ {w : VSlot mX mY}, Reach2 X Y dstar w → R5ReachProp X Y dstar d0N d1N w := by
    intro w hrw
    induction hrw with
    | shell v hvnq hud =>
      cases v with
      | inr j => exact .shell (.inr j) hvnq hud
      | inl i =>
        have hi_lt := i.isLt
        dsimp [vslotDist2, slotDist] at hud
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro ⟨h1, h2⟩; omega
        · intro hi1
          refine .shell (.inl ⟨i.val, hi1⟩) (hnqX _) ?_
          dsimp [vslotDist2, slotDist]; omega
        · intro hi2
          refine .shell (.inl ⟨i.val - q0, by omega⟩) (hnqX _) ?_
          dsimp [vslotDist2, slotDist]; omega
        · intro ⟨h1, h2⟩; exfalso; omega
    | step a b _ hedge hbnq ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i', j', delta, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := r5_fmX_transfer hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hp_bnd hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d0N, d1N, q0]; omega
          have hi2_ge : d1N ≤ i₂.val := by dsimp [d1N]; omega
          have hr1 := ih.2.1 hi1_bnd
          have hr2 : SoftReach2 (r5X' q0 X) Y dstar (.inl ⟨i₂.val - q0, by omega⟩) := by
            refine .step (.inl ⟨i₁.val, hi1_bnd⟩) (.inl ⟨i₂.val - q0, by omega⟩) hr1 ?_ (hnqX _)
            exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩
          refine ⟨by omega, ?_, fun _ => hr2, fun ⟨_, hbad⟩ => absurd hi2_ge (by omega)⟩
          intro hi2_lt'
          exact r5_softReach_R_to_L hinv.hnq hd0_0 hd01 hd1_M hrem.2.2.1
            hd0star.1 hd1star.1 hi2_ge hi2_lt' hr2
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi2_ge : d1N ≤ i₂.val := by dsimp [d1N]; omega
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d0N, d1N, q0]; omega
          have hr2 := ih.2.2.1 hi2_ge
          have hr1 : SoftReach2 (r5X' q0 X) Y dstar (.inl ⟨i₁.val, hi1_bnd⟩) := by
            refine .step (.inl ⟨i₂.val - q0, by omega⟩) (.inl ⟨i₁.val, hi1_bnd⟩) hr2 ?_ (hnqX _)
            exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩
          refine ⟨fun ⟨h1, h2⟩ => by omega, fun _ => hr1, ?_, fun ⟨h1, _⟩ => absurd hi1_bnd (by omega)⟩
          intro hi1_ge
          exact r5_softReach_L_to_R hinv.hnq hd0_0 hd01 hd1_M hrem.2.2.1
            hd0star.1 hd1star.1 hi1_ge hi1_bnd hr1
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .step (.inr j₁) (.inr j₂) ih
            (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) (hnqY _)
        · exact .step (.inr j₂) (.inr j₁) ih
            (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) (hnqY _)
      · have hi_lt := i'.isLt; have hj_lt := j'.isLt
        have htri : delta < d₀ ∨ delta = d₀ ∨ d₀ < delta := by omega
        rcases htri with hd_lt | hd_eq0 | hd_gt
        · have hfmY := r5_fmY_of_lt_d0 hd0_0 hd01 hd_lt hd0star.1 hfc
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hi1 : i'.val < mX - q0
            · refine .step (.inl ⟨i'.val, hi1⟩) (.inr j') (ih.2.1 hi1) ?_ (hnqY _)
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', delta, r5_fmc_L hfc, hrel, Or.inl ⟨rfl, rfl⟩⟩)
            · by_cases hi2 : d1N ≤ i'.val
              · have hy0_lt : i'.val - d0N < mY := by dsimp [d0N]; omega
                have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
                have hst1 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                  refine .step (.inl ⟨i'.val - q0, by omega⟩) (.inr ⟨i'.val - d1N, hy1_lt⟩)
                    (ih.2.2.1 hi2) ?_ (hnqY _)
                  exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                    d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                have hst2 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i'.val - d0N, hy0_lt⟩) := by
                  refine .step (.inr ⟨i'.val - d1N, hy1_lt⟩) (.inr ⟨i'.val - d0N, hy0_lt⟩) hst1 ?_ (hnqY _)
                  exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, ⟨i'.val - d0N, hy0_lt⟩, q0,
                    hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                    by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                refine .step (.inr ⟨i'.val - d0N, hy0_lt⟩) (.inr j') hst2 ?_ (hnqY _)
                exact Or.inr (Or.inl ⟨⟨i'.val - d0N, hy0_lt⟩, j', (d₀ - delta).toNat,
                  by omega, hfmY, by dsimp [d0N]; omega, Or.inl ⟨rfl, rfl⟩⟩)
              · rcases ih.2.2.2 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                refine .step (.inr ⟨i'.val - d0N, hy0⟩) (.inr j') hgap ?_ (hnqY _)
                exact Or.inr (Or.inl ⟨⟨i'.val - d0N, hy0⟩, j', (d₀ - delta).toNat,
                  by omega, hfmY, by dsimp [d0N]; omega, Or.inl ⟨rfl, rfl⟩⟩)
          · have hi_gap : ¬ (d0N + mY ≤ i'.val ∧ i'.val < d1N) := by dsimp [d0N]; omega
            refine ⟨hi_gap, ?_, ?_, ?_⟩
            · intro hi1
              refine .step (.inr j') (.inl ⟨i'.val, hi1⟩) ih ?_ (hnqX _)
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', delta, r5_fmc_L hfc, hrel, Or.inr ⟨rfl, rfl⟩⟩)
            · intro hi2
              have hy0_lt : i'.val - d0N < mY := by dsimp [d0N]; omega
              have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
              have hst1 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i'.val - d0N, hy0_lt⟩) := by
                refine .step (.inr j') (.inr ⟨i'.val - d0N, hy0_lt⟩) ih ?_ (hnqY _)
                exact Or.inr (Or.inl ⟨⟨i'.val - d0N, hy0_lt⟩, j', (d₀ - delta).toNat,
                  by omega, hfmY, by dsimp [d0N]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              have hst2 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                refine .step (.inr ⟨i'.val - d0N, hy0_lt⟩) (.inr ⟨i'.val - d1N, hy1_lt⟩) hst1 ?_ (hnqY _)
                exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, ⟨i'.val - d0N, hy0_lt⟩, q0,
                  hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                  by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              refine .step (.inr ⟨i'.val - d1N, hy1_lt⟩) (.inl ⟨i'.val - q0, by omega⟩) hst2 ?_ (hnqX _)
              exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            · intro _
              refine ⟨by dsimp [d0N]; omega, ?_⟩
              refine .step (.inr j') (.inr ⟨i'.val - d0N, by dsimp [d0N]; omega⟩) ih ?_ (hnqY _)
              exact Or.inr (Or.inl ⟨⟨i'.val - d0N, by dsimp [d0N]; omega⟩, j', (d₀ - delta).toNat,
                by omega, hfmY, by dsimp [d0N]; omega, Or.inr ⟨rfl, rfl⟩⟩)
        · have hfc0' : FullMatchCross X Y d₀ := by rw [← hd_eq0]; exact hfc
          have hrel' : (i'.val : Int) - d₀ = (j'.val : Int) := by rw [← hd_eq0]; exact hrel
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hi1 : i'.val < mX - q0
            · refine .step (.inl ⟨i'.val, hi1⟩) (.inr j') (ih.2.1 hi1) ?_ (hnqY _)
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', d₀, r5_fmc_L hfc0', hrel', Or.inl ⟨rfl, rfl⟩⟩)
            · by_cases hi2 : d1N ≤ i'.val
              · have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
                have hst1 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                  refine .step (.inl ⟨i'.val - q0, by omega⟩) (.inr ⟨i'.val - d1N, hy1_lt⟩)
                    (ih.2.2.1 hi2) ?_ (hnqY _)
                  exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                    d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                refine .step (.inr ⟨i'.val - d1N, hy1_lt⟩) (.inr j') hst1 ?_ (hnqY _)
                exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, j', q0,
                  hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                  by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
              · rcases ih.2.2.2 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                have hidx : (⟨i'.val - d0N, hy0⟩ : Fin mY) = j' := Fin.ext (by dsimp [d0N]; omega)
                rw [← hidx]; exact hgap
          · have hi_gap : ¬ (d0N + mY ≤ i'.val ∧ i'.val < d1N) := by dsimp [d0N]; omega
            refine ⟨hi_gap, ?_, ?_, ?_⟩
            · intro hi1
              refine .step (.inr j') (.inl ⟨i'.val, hi1⟩) ih ?_ (hnqX _)
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', d₀, r5_fmc_L hfc0', hrel', Or.inr ⟨rfl, rfl⟩⟩)
            · intro hi2
              have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
              have hst1 : SoftReach2 (r5X' q0 X) Y dstar (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                refine .step (.inr j') (.inr ⟨i'.val - d1N, hy1_lt⟩) ih ?_ (hnqY _)
                exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, j', q0,
                  hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                  by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              refine .step (.inr ⟨i'.val - d1N, hy1_lt⟩) (.inl ⟨i'.val - q0, by omega⟩) hst1 ?_ (hnqX _)
              exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            · intro _
              refine ⟨by dsimp [d0N]; omega, ?_⟩
              have hidx : (⟨i'.val - d0N, by dsimp [d0N]; omega⟩ : Fin mY) = j' := Fin.ext (by dsimp [d0N]; omega)
              rw [hidx]; exact ih
        · by_cases hd_lt1 : delta < d₁
          · exact absurd hfc (r5_no_cross_between hd0_0 hrem.1 hd1star hno_bet hd_gt hd_lt1)
          · have hd_ge1 : d₁ ≤ delta := by omega
            have hi_ge : d1N ≤ i'.val := by dsimp [d1N]; omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine .step (.inl ⟨i'.val - q0, by omega⟩) (.inr j') (ih.2.2.1 hi_ge) ?_ (hnqY _)
              exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, j', delta - (q0 : Int),
                r5_fmc_R hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hd_ge1 hfc,
                by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · have hrR : SoftReach2 (r5X' q0 X) Y dstar (.inl ⟨i'.val - q0, by omega⟩) := by
                refine .step (.inr j') (.inl ⟨i'.val - q0, by omega⟩) ih ?_ (hnqX _)
                exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, j', delta - (q0 : Int),
                  r5_fmc_R hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hd_ge1 hfc,
                  by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              refine ⟨by omega, ?_, fun _ => hrR, fun ⟨_, hbad⟩ => absurd hi_ge (by omega)⟩
              intro hi1
              exact r5_softReach_R_to_L hinv.hnq hd0_0 hd01 hd1_M hrem.2.2.1
                hd0star.1 hd1star.1 hi_ge hi1 hrR
  have hfin := hwalk hr
  cases u with
  | inr j => exact hfin
  | inl i => exact hfin.2.1 i.isLt

private theorem r5_softStar_L_to_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hrem_lt : mX - d₁.toNat < mY)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {u0 : VSlot (mX - (d₁.toNat - d₀.toNat)) mY}
    {i : Nat} (hi_ge : d₁.toNat ≤ i) (hi_lt : i < mX - (d₁.toNat - d₀.toNat))
    (hist : X ⟨i, by omega⟩ = .star)
    (hsc : SoftStarConn (r5X' (d₁.toNat - d₀.toNat) X) Y u0 (.inl ⟨i, hi_lt⟩)) :
    SoftStarConn (r5X' (d₁.toNat - d₀.toNat) X) Y u0 (.inl ⟨i - (d₁.toNat - d₀.toNat), by omega⟩) := by
  let q0 := d₁.toNat - d₀.toNat
  have hy0_lt : i - d₀.toNat < mY := by omega
  have hy1_lt : i - d₁.toNat < mY := by omega
  have hy0_st : Y ⟨i - d₀.toNat, hy0_lt⟩ = .star := by
    have h0 := hd0star.1.2 i (by omega) (i - d₀.toNat) hy0_lt (by omega)
    rw [← h0]; exact hist
  have hy1_st : Y ⟨i - d₁.toNat, hy1_lt⟩ = .star := by
    have h1 := hd1star.1.2 i (by omega) (i - d₁.toNat) hy1_lt (by omega)
    rw [← h1]; exact hist
  have hxq_st : r5X' q0 X ⟨i - q0, by omega⟩ = .star := by
    have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hi_ge (by omega)
    dsimp [q0]; rw [hsf.2]; exact hist
  have h1 : SoftStarConn (r5X' q0 X) Y u0 (.inr ⟨i - d₀.toNat, hy0_lt⟩) := by
    refine .step hsc ?_ hy0_st
    exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, d₀,
      r5_fmc_L hd0star.1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
  have h2 : SoftStarConn (r5X' q0 X) Y u0 (.inr ⟨i - d₁.toNat, hy1_lt⟩) := by
    refine .step h1 ?_ hy1_st
    exact Or.inr (Or.inl ⟨⟨i - d₁.toNat, hy1_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, q0,
      by dsimp [q0]; omega, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
      by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
  refine .step h2 ?_ hxq_st
  exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₁.toNat, hy1_lt⟩, d₀,
    r5_fmc_L hd0star.1, by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)

private theorem r5_softStar_R_to_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hrem_lt : mX - d₁.toNat < mY)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {u0 : VSlot (mX - (d₁.toNat - d₀.toNat)) mY}
    {i : Nat} (hi_ge : d₁.toNat ≤ i) (hi_lt : i < mX - (d₁.toNat - d₀.toNat))
    (hist : X ⟨i, by omega⟩ = .star)
    (hsc : SoftStarConn (r5X' (d₁.toNat - d₀.toNat) X) Y u0 (.inl ⟨i - (d₁.toNat - d₀.toNat), by omega⟩)) :
    SoftStarConn (r5X' (d₁.toNat - d₀.toNat) X) Y u0 (.inl ⟨i, hi_lt⟩) := by
  let q0 := d₁.toNat - d₀.toNat
  have hy0_lt : i - d₀.toNat < mY := by omega
  have hy1_lt : i - d₁.toNat < mY := by omega
  have hy0_st : Y ⟨i - d₀.toNat, hy0_lt⟩ = .star := by
    have h0 := hd0star.1.2 i (by omega) (i - d₀.toNat) hy0_lt (by omega)
    rw [← h0]; exact hist
  have hy1_st : Y ⟨i - d₁.toNat, hy1_lt⟩ = .star := by
    have h1 := hd1star.1.2 i (by omega) (i - d₁.toNat) hy1_lt (by omega)
    rw [← h1]; exact hist
  have hi_st : r5X' q0 X ⟨i, hi_lt⟩ = .star := hist
  have h1 : SoftStarConn (r5X' q0 X) Y u0 (.inr ⟨i - d₁.toNat, hy1_lt⟩) := by
    refine .step hsc ?_ hy1_st
    exact Or.inr (Or.inr ⟨⟨i - q0, by omega⟩, ⟨i - d₁.toNat, hy1_lt⟩, d₀,
      r5_fmc_L hd0star.1, by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
  have h2 : SoftStarConn (r5X' q0 X) Y u0 (.inr ⟨i - d₀.toNat, hy0_lt⟩) := by
    refine .step h1 ?_ hy0_st
    exact Or.inr (Or.inl ⟨⟨i - d₁.toNat, hy1_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, q0,
      by dsimp [q0]; omega, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
      by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
  refine .step h2 ?_ hi_st
  exact Or.inr (Or.inr ⟨⟨i, hi_lt⟩, ⟨i - d₀.toNat, hy0_lt⟩, d₀,
    r5_fmc_L hd0star.1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)

private def R5StarProp {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (d0N d1N : Nat) (u0 : VSlot (mX - (d1N - d0N)) mY) : VSlot mX mY → Prop
  | .inl i =>
    pairAt X Y (.inl i) = .star ∧
    ¬ (d0N + mY ≤ i.val ∧ i.val < d1N) ∧
    (∀ (hi1 : i.val < mX - (d1N - d0N)),
      SoftStarConn (r5X' (d1N - d0N) X) Y u0 (.inl ⟨i.val, hi1⟩)) ∧
    (∀ (hi2 : d1N ≤ i.val),
      SoftStarConn (r5X' (d1N - d0N) X) Y u0 (.inl ⟨i.val - (d1N - d0N), by omega⟩)) ∧
    (∀ (hi3 : mX - (d1N - d0N) ≤ i.val ∧ i.val < d1N),
      ∃ (hy : i.val - d0N < mY),
      SoftStarConn (r5X' (d1N - d0N) X) Y u0 (.inr ⟨i.val - d0N, hy⟩))
  | .inr j =>
    pairAt X Y (.inr j) = .star ∧
    SoftStarConn (r5X' (d1N - d0N) X) Y u0 (.inr j)

theorem r5_starConn_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {u v : VSlot (mX - (d₁.toNat - d₀.toNat)) mY}
    (hust : pairAt (r5X' (d₁.toNat - d₀.toNat) X) Y u = .star)
    (hvst : pairAt (r5X' (d₁.toNat - d₀.toNat) X) Y v = .star) :
    SoftStarConn (r5X' (d₁.toNat - d₀.toNat) X) Y u v := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  have hrem := r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star
  let lift : VSlot (mX - q0) mY → VSlot mX mY
    | .inl i => .inl ⟨i.val, by omega⟩
    | .inr j => .inr j
  have hust' : pairAt X Y (lift u) = .star := by
    cases u <;> exact hust
  have hvst' : pairAt X Y (lift v) = .star := by
    cases v <;> exact hvst
  have hsc := hinv.hsconn (lift u) (lift v) hust' hvst'
  have hwalk : ∀ {w : VSlot mX mY}, StarConn X Y (lift u) w → R5StarProp X Y d0N d1N u w := by
    intro w hcw
    induction hcw with
    | refl _ =>
      cases u with
      | inr j => exact ⟨hust', .refl (.inr j) hust⟩
      | inl i =>
        have hi_lt := i.isLt
        dsimp [lift] at *
        refine ⟨hust', ?_, ?_, ?_, ?_⟩
        · intro ⟨hbad, _⟩; change d0N + mY ≤ i.val at hbad; omega
        · intro hi1
          have hidx : (⟨i.val, hi1⟩ : Fin (mX - q0)) = i := Fin.ext rfl
          rw [hidx]; exact .refl (.inl i) hust
        · intro hi2
          exact r5_softStar_L_to_R hd0_0 hd01 hd1_M hrem.2.2.1 hd0star hd1star
            (by dsimp at hi2; omega) hi_lt hust (.refl (.inl i) hust)
        · intro ⟨h1, _⟩; dsimp at h1; exfalso; omega
    | @step a b _ hedge hwbst ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i', j', delta, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := r5_fmX_transfer hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hp_bnd hp0 hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d0N, d1N, q0]; omega
          have hi2_ge : d1N ≤ i₂.val := by dsimp [d1N]; omega
          have hsc1 := ih.2.2.1 hi1_bnd
          have hsc2 : SoftStarConn (r5X' q0 X) Y u (.inl ⟨i₂.val - q0, by omega⟩) := by
            refine .step hsc1 ?_ ?_
            · exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
                hfm'.1, hfm'.2, by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩
            · dsimp [pairAt]
              have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hi2_ge hi2_lt
              change r5X' q0 X ⟨i₂.val - (d₁.toNat - d₀.toNat), _⟩ = .star
              rw [hsf.2]; exact hwbst
          refine ⟨hwbst, by omega, ?_, fun _ => hsc2, fun ⟨_, hbad⟩ => absurd hi2_ge (by omega)⟩
          intro hi2_lt'
          exact r5_softStar_R_to_L hd0_0 hd01 hd1_M hrem.2.2.1
            hd0star hd1star hi2_ge hi2_lt' hwbst hsc2
        · have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt
          have hi2_ge : d1N ≤ i₂.val := by dsimp [d1N]; omega
          have hi1_bnd : i₁.val < mX - q0 := by dsimp [d0N, d1N, q0]; omega
          have hsc2 := ih.2.2.2.1 hi2_ge
          have hsc1 : SoftStarConn (r5X' q0 X) Y u (.inl ⟨i₁.val, hi1_bnd⟩) := by
            refine .step hsc2 ?_ hwbst
            exact Or.inl ⟨⟨i₁.val, hi1_bnd⟩, ⟨i₂.val - q0, by omega⟩, p - q0,
              hfm'.1, hfm'.2, by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩
          refine ⟨hwbst, fun ⟨h1, h2⟩ => by omega, fun _ => hsc1, ?_, fun ⟨h1, _⟩ => absurd hi1_bnd (by omega)⟩
          intro hi1_ge
          exact r5_softStar_L_to_R hd0_0 hd01 hd1_M hrem.2.2.1
            hd0star hd1star hi1_ge hi1_bnd hwbst hsc1
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hwbst, .step ih.2 (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) hwbst⟩
        · exact ⟨hwbst, .step ih.2 (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) hwbst⟩
      · have hi_lt := i'.isLt; have hj_lt := j'.isLt
        have htri : delta < d₀ ∨ delta = d₀ ∨ d₀ < delta := by omega
        rcases htri with hd_lt | hd_eq0 | hd_gt
        · have hfmY := r5_fmY_of_lt_d0 hd0_0 hd01 hd_lt hd0star.1 hfc
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hwbst, ?_⟩
            by_cases hi1 : i'.val < mX - q0
            · refine .step (ih.2.2.1 hi1) ?_ hwbst
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', delta, r5_fmc_L hfc, hrel, Or.inl ⟨rfl, rfl⟩⟩)
            · by_cases hi2 : d1N ≤ i'.val
              · have hy0_lt : i'.val - d0N < mY := by dsimp [d0N]; omega
                have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
                have hy1_st : Y ⟨i'.val - d1N, hy1_lt⟩ = .star := by
                  have h1 := hd1star.1.2 i'.val hi_lt (i'.val - d1N) hy1_lt (by dsimp [d1N]; omega)
                  rw [← h1]; exact ih.1
                have hy0_st : Y ⟨i'.val - d0N, hy0_lt⟩ = .star := by
                  have hfmq := r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1 (i'.val - d1N) (by dsimp [d0N, d1N, q0]; omega)
                  have hidx : (⟨(i'.val - d1N) + q0, by dsimp [d0N, d1N, q0]; omega⟩ : Fin mY) = ⟨i'.val - d0N, hy0_lt⟩ :=
                    Fin.ext (by dsimp [d0N, d1N, q0]; omega)
                  rw [← hidx, ← hfmq]; exact hy1_st
                have hst1 : SoftStarConn (r5X' q0 X) Y u (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                  refine .step (ih.2.2.2.1 hi2) ?_ hy1_st
                  exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                    d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                have hst2 : SoftStarConn (r5X' q0 X) Y u (.inr ⟨i'.val - d0N, hy0_lt⟩) := by
                  refine .step hst1 ?_ hy0_st
                  exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, ⟨i'.val - d0N, hy0_lt⟩, q0,
                    hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                    by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                refine .step hst2 ?_ hwbst
                exact Or.inr (Or.inl ⟨⟨i'.val - d0N, hy0_lt⟩, j', (d₀ - delta).toNat,
                  by omega, hfmY, by dsimp [d0N]; omega, Or.inl ⟨rfl, rfl⟩⟩)
              · rcases ih.2.2.2.2 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                refine .step hgap ?_ hwbst
                exact Or.inr (Or.inl ⟨⟨i'.val - d0N, hy0⟩, j', (d₀ - delta).toNat,
                  by omega, hfmY, by dsimp [d0N]; omega, Or.inl ⟨rfl, rfl⟩⟩)
          · have hi_gap : ¬ (d0N + mY ≤ i'.val ∧ i'.val < d1N) := by dsimp [d0N]; omega
            refine ⟨hwbst, hi_gap, ?_, ?_, ?_⟩
            · intro hi1
              refine .step ih.2 ?_ hwbst
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', delta, r5_fmc_L hfc, hrel, Or.inr ⟨rfl, rfl⟩⟩)
            · intro hi2
              have hy0_lt : i'.val - d0N < mY := by dsimp [d0N]; omega
              have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
              have hy1_st : Y ⟨i'.val - d1N, hy1_lt⟩ = .star := by
                have h1 := hd1star.1.2 i'.val hi_lt (i'.val - d1N) hy1_lt (by dsimp [d1N]; omega)
                rw [← h1]; exact hwbst
              have hy0_st : Y ⟨i'.val - d0N, hy0_lt⟩ = .star := by
                have hfmq := r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1 (i'.val - d1N) (by dsimp [d0N, d1N, q0]; omega)
                have hidx : (⟨(i'.val - d1N) + q0, by dsimp [d0N, d1N, q0]; omega⟩ : Fin mY) = ⟨i'.val - d0N, hy0_lt⟩ :=
                  Fin.ext (by dsimp [d0N, d1N, q0]; omega)
                rw [← hidx, ← hfmq]; exact hy1_st
              have hxq_st : r5X' q0 X ⟨i'.val - q0, by omega⟩ = .star := by
                have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hi2 hi_lt
                dsimp [d0N, d1N, q0] at *; rw [hsf.2]; exact hwbst
              have hst1 : SoftStarConn (r5X' q0 X) Y u (.inr ⟨i'.val - d0N, hy0_lt⟩) := by
                refine .step ih.2 ?_ hy0_st
                exact Or.inr (Or.inl ⟨⟨i'.val - d0N, hy0_lt⟩, j', (d₀ - delta).toNat,
                  by omega, hfmY, by dsimp [d0N]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              have hst2 : SoftStarConn (r5X' q0 X) Y u (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                refine .step hst1 ?_ hy1_st
                exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, ⟨i'.val - d0N, hy0_lt⟩, q0,
                  hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                  by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              refine .step hst2 ?_ hxq_st
              exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            · intro _
              refine ⟨by dsimp [d0N]; omega, ?_⟩
              have hy0_lt : i'.val - d0N < mY := by dsimp [d0N]; omega
              have hy0_st : Y ⟨i'.val - d0N, hy0_lt⟩ = .star := by
                have hfmq := hfmY (i'.val - d0N) (by dsimp [d0N]; omega)
                have hidx : (⟨(i'.val - d0N) + (d₀ - delta).toNat, by dsimp [d0N]; omega⟩ : Fin mY) = j' :=
                  Fin.ext (by dsimp [d0N]; omega)
                rw [hfmq, hidx]; exact ih.1
              refine .step ih.2 ?_ hy0_st
              exact Or.inr (Or.inl ⟨⟨i'.val - d0N, hy0_lt⟩, j', (d₀ - delta).toNat,
                by omega, hfmY, by dsimp [d0N]; omega, Or.inr ⟨rfl, rfl⟩⟩)
        · have hfc0' : FullMatchCross X Y d₀ := by rw [← hd_eq0]; exact hfc
          have hrel' : (i'.val : Int) - d₀ = (j'.val : Int) := by rw [← hd_eq0]; exact hrel
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hwbst, ?_⟩
            by_cases hi1 : i'.val < mX - q0
            · refine .step (ih.2.2.1 hi1) ?_ hwbst
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', d₀, r5_fmc_L hfc0', hrel', Or.inl ⟨rfl, rfl⟩⟩)
            · by_cases hi2 : d1N ≤ i'.val
              · have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
                have hy1_st : Y ⟨i'.val - d1N, hy1_lt⟩ = .star := by
                  have h1 := hd1star.1.2 i'.val hi_lt (i'.val - d1N) hy1_lt (by dsimp [d1N]; omega)
                  rw [← h1]; exact ih.1
                have hst1 : SoftStarConn (r5X' q0 X) Y u (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                  refine .step (ih.2.2.2.1 hi2) ?_ hy1_st
                  exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                    d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
                refine .step hst1 ?_ hwbst
                exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, j', q0,
                  hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                  by dsimp [d0N, d1N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
              · rcases ih.2.2.2.2 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                have hidx : (⟨i'.val - d0N, hy0⟩ : Fin mY) = j' :=
                  Fin.ext (by dsimp [d0N]; omega)
                rw [← hidx]; exact hgap
          · have hi_gap : ¬ (d0N + mY ≤ i'.val ∧ i'.val < d1N) := by dsimp [d0N]; omega
            refine ⟨hwbst, hi_gap, ?_, ?_, ?_⟩
            · intro hi1
              refine .step ih.2 ?_ hwbst
              exact Or.inr (Or.inr ⟨⟨i'.val, hi1⟩, j', d₀, r5_fmc_L hfc0', hrel', Or.inr ⟨rfl, rfl⟩⟩)
            · intro hi2
              have hy1_lt : i'.val - d1N < mY := by dsimp [d1N]; omega
              have hy1_st : Y ⟨i'.val - d1N, hy1_lt⟩ = .star := by
                have h1 := hd1star.1.2 i'.val hi_lt (i'.val - d1N) hy1_lt (by dsimp [d1N]; omega)
                rw [← h1]; exact hwbst
              have hxq_st : r5X' q0 X ⟨i'.val - q0, by omega⟩ = .star := by
                have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hi2 hi_lt
                dsimp [d0N, d1N, q0] at *; rw [hsf.2]; exact hwbst
              have hst1 : SoftStarConn (r5X' q0 X) Y u (.inr ⟨i'.val - d1N, hy1_lt⟩) := by
                refine .step ih.2 ?_ hy1_st
                exact Or.inr (Or.inl ⟨⟨i'.val - d1N, hy1_lt⟩, j', q0,
                  hrem.2.2.2.1, r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1,
                  by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              refine .step hst1 ?_ hxq_st
              exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, ⟨i'.val - d1N, hy1_lt⟩,
                d₀, r5_fmc_L hd0star.1, by dsimp [d0N, d1N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            · intro _
              refine ⟨by dsimp [d0N]; omega, ?_⟩
              have hidx : (⟨i'.val - d0N, by dsimp [d0N]; omega⟩ : Fin mY) = j' :=
                Fin.ext (by dsimp [d0N]; omega)
              rw [hidx]; exact ih.2
        · by_cases hd_lt1 : delta < d₁
          · exact absurd hfc (r5_no_cross_between hd0_0 hrem.1 hd1star hno_bet hd_gt hd_lt1)
          · have hd_ge1 : d₁ ≤ delta := by omega
            have hi_ge : d1N ≤ i'.val := by dsimp [d1N]; omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨hwbst, ?_⟩
              refine .step (ih.2.2.2.1 hi_ge) ?_ hwbst
              exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, j', delta - (q0 : Int),
                r5_fmc_R hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hd_ge1 hfc,
                by dsimp [q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · have hxq_st : r5X' q0 X ⟨i'.val - q0, by omega⟩ = .star := by
                have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hi_ge hi_lt
                dsimp [d0N, d1N, q0] at *; rw [hsf.2]; exact hwbst
              have hscR : SoftStarConn (r5X' q0 X) Y u (.inl ⟨i'.val - q0, by omega⟩) := by
                refine .step ih.2 ?_ hxq_st
                exact Or.inr (Or.inr ⟨⟨i'.val - q0, by omega⟩, j', delta - (q0 : Int),
                  r5_fmc_R hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hd_ge1 hfc,
                  by dsimp [q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
              refine ⟨hwbst, by omega, ?_, fun _ => hscR, fun ⟨_, hbad⟩ => absurd hi_ge (by omega)⟩
              intro hi1
              exact r5_softStar_R_to_L hd0_0 hd01 hd1_M hrem.2.2.1
                hd0star hd1star hi_ge hi1 hwbst hscR
  have hfin := hwalk hsc
  cases v with
  | inr j => exact hfin.2
  | inl j => exact hfin.2.2.1 j.isLt

theorem r5_blocksCross_direct {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c ∨
      (d₀ < delta ∧ delta < d₁ ∧
        ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
          d₁.toNat ≤ x ∧ (x : Int) - delta = (y : Int) ∧
          ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
           (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))) := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  have hrem := r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star
  rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
  have htri : delta < d₀ ∨ delta = d₀ ∨ d₀ < delta := by omega
  rcases htri with hd_lt | rfl | hd_gt
  · by_cases hx1 : x < mX - q0
    · refine Or.inl (Or.inr (Or.inr ⟨delta, fun x' hx' y' hy' hrel' => ?_, ?_⟩))
      · exact hbc.1 x' (by omega) y' hy' hrel'
      · exact ⟨x, hx1, y, hy, hrel, hw⟩
    · let s : Nat := (d₀ - delta).toNat
      have hs0 : 0 < s := by dsimp [s]; omega
      have hsmY : s < mY := by dsimp [s, d0N, d1N, q0] at *; omega
      refine Or.inl (Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩))
      · let i : Nat := j + d0N
        have hi_lt : i < mX := by dsimp [i, d0N]; omega
        have h0 := hd0star.1.2 i hi_lt j (by omega) (by dsimp [i, d0N]; omega)
        have h2 := hbc.1 i hi_lt (j + s) hj (by dsimp [i, s, d0N]; omega)
        exact r4y_blockPair_eqL h0.symm h2
      · refine ⟨x - d0N, by dsimp [s, d0N, d1N, q0] at *; omega, ?_⟩
        have h0 := hd0star.1.2 x hx (x - d0N) (by dsimp [d0N, d1N, q0] at *; omega) (by dsimp [d0N]; omega)
        have hidx : (⟨(x - d0N) + s, by dsimp [s, d0N, d1N, q0] at *; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [s, d0N]; omega)
        rw [← h0, hidx]
        exact hw
  · exfalso
    rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
    · have heq := hd0star.1.2 x hx y hy hrel
      rw [hst, hcol] at heq; cases heq
    · have heq := hd0star.1.2 x hx y hy hrel
      rw [hcol, hst] at heq; cases heq
  · by_cases hd_lt1 : delta < d₁
    · by_cases hx1 : x < mX - q0
      · refine Or.inl (Or.inr (Or.inr ⟨delta, fun x' hx' y' hy' hrel' => ?_, ?_⟩))
        · exact hbc.1 x' (by omega) y' hy' hrel'
        · exact ⟨x, hx1, y, hy, hrel, hw⟩
      · have hnot_gap : ¬ (d0N + mY ≤ x ∧ x < d1N) := by
          intro ⟨hg1, hg2⟩
          rcases hw with ⟨hst, _⟩ | ⟨hcol, _⟩
          · exact r5_gap_nostar hinv hd0_0 hd1_M hrem.1 hd1star hno_bet hp_bnd ⟨x, hx⟩ hg1 hg2 hst
          · refine r5_gap_unreachable hinv hd0_0 hd1_M hrem.1 hrem.2.1 hd1star hno_bet hp_bnd
              (i := ⟨x, hx⟩) hg1 hg2 ?_
            apply hinv.hreach (.inl ⟨x, hx⟩)
            dsimp [pairAt]
            rcases hc with rfl | rfl | rfl | rfl
            · exact Or.inl hcol
            · exact Or.inr (Or.inl hcol)
            · exact Or.inr (Or.inr (Or.inl hcol))
            · exact Or.inr (Or.inr (Or.inr hcol))
        by_cases hx2 : x < d0N + mY
        · let s : Nat := (delta - d₀).toNat
          have hs0 : 0 < s := by dsimp [s]; omega
          have hsmY : s < mY := by dsimp [s, d0N, d1N, q0] at *; omega
          refine Or.inl (Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩))
          · let i : Nat := j + d0N + s
            have hi_lt : i < mX := by dsimp [i, d0N, s] at hj ⊢; omega
            have h0 := hd0star.1.2 i hi_lt (j + s) hj (by dsimp [i, d0N]; omega)
            have h2 := hbc.1 i hi_lt j (by omega) (by dsimp [i, s, d0N]; omega)
            exact r4y_blockPair_eqR h0.symm (r4y_blockPair h2)
          · refine ⟨y, by dsimp [s, d0N] at *; omega, ?_⟩
            have h0 := hd0star.1.2 x hx (y + s) (by dsimp [s, d0N] at *; omega) (by dsimp [s, d0N]; omega)
            rw [← h0]
            rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inr ⟨h2', h1'⟩
            · exact Or.inl ⟨h2', h1'⟩
        · have hx_ge1 : d1N ≤ x := by omega
          exact Or.inr ⟨hd_gt, hd_lt1, x, hx, y, hy, hx_ge1, hrel, hw⟩
    · by_cases hd_eq1 : delta = d₁
      · subst hd_eq1
        exfalso
        rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · have heq := hd1star.1.2 x hx y hy hrel
          rw [hst, hcol] at heq; cases heq
        · have heq := hd1star.1.2 x hx y hy hrel
          rw [hcol, hst] at heq; cases heq
      · have hd_gt1 : d₁ < delta := by omega
        have hx_ge1 : d1N ≤ x := by dsimp [d1N]; omega
        refine Or.inl (Or.inr (Or.inr ⟨delta - (q0 : Int), fun x' hx' y' hy' hrel' => ?_, ?_⟩))
        · have hxq_ge : d1N ≤ x' + q0 := by dsimp [d1N, q0]; omega
          have hxq_lt : x' + q0 < mX := by dsimp [q0] at *; omega
          have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hxq_ge hxq_lt
          have hidx : (⟨x' + q0 - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x', hx'⟩ :=
            Fin.ext (by dsimp [q0]; omega)
          have heq_r : r5X' q0 X ⟨x', hx'⟩ = X ⟨x' + q0, hxq_lt⟩ := by
            rw [← hidx]; exact hsf.2
          rw [heq_r]
          exact hbc.1 (x' + q0) hxq_lt y' hy' (by dsimp [q0]; omega)
        · refine ⟨x - q0, by dsimp [d1N, q0] at *; omega, y, hy, by dsimp [q0]; omega, ?_⟩
          have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hx_ge1 hx
          change r5X' q0 X ⟨x - (d₁.toNat - d₀.toNat), _⟩ = _ ∧ _ ∨ _
          -- Wait: rewrite using hsf.2
          have htmp : r5X' q0 X ⟨x - q0, by dsimp [d1N, q0] at *; omega⟩ = X ⟨x, hx⟩ := hsf.2
          rw [htmp]
          exact hw

theorem r5_blocks1_X_direct {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} {s : Nat} (hb : Blocks1 X c s) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c ∨
      (s < d₁.toNat ∧
        ∃ (j : Nat) (hj : j + s < mX),
          mX - (d₁.toNat - d₀.toNat) ≤ j + s ∧ j < d₁.toNat ∧
          (j < d₀.toNat ∨ d₀.toNat + mY ≤ j + s) ∧
          ((X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
           (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star))) := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  rcases hd1star with ⟨hfc1, i₁, j₁, hij, _, _⟩
  have hi1_lt := i₁.isLt
  have hj1_lt := j₁.isLt
  have hd1_lt : d1N < mX := by dsimp [d1N]; omega
  rcases hb with ⟨hs0, hsmX, hpair, ⟨j, hj, hw⟩⟩
  by_cases hs_ge : d1N ≤ s
  · have hq_lt_s : q0 < s := by
      by_cases hlt : q0 < s
      · exact hlt
      · exfalso
        have hd0_eq : d0N = 0 := by dsimp [q0, d0N, d1N] at *; omega
        have hs_eq : s = d1N := by dsimp [q0, d0N, d1N] at *; omega
        have hj_ltY : j < mY := by dsimp [d1N] at *; omega
        have h0 := hd0star.1.2 j (by omega) j hj_ltY (by omega)
        have h1 := hfc1.2 (j + s) hj j hj_ltY (by dsimp [d1N] at *; omega)
        have heq_w : X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ := h0.trans h1.symm
        rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2'] at heq_w; cases heq_w
        · rw [h1', h2'] at heq_w; cases heq_w
    refine Or.inl (Or.inl ⟨s - q0, by omega, by dsimp [q0] at *; omega, fun k hk => ?_, ?_⟩)
    · have hks : k + s < mX := by dsimp [q0] at hk; omega
      have hks_ge : d1N ≤ k + s := by omega
      have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hfc1 hks_ge hks
      have hidx : (⟨k + s - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨k + (s - q0), hk⟩ :=
        Fin.ext (by dsimp [q0]; omega)
      have heqr : r5X' q0 X ⟨k + (s - q0), hk⟩ = X ⟨k + s, hks⟩ := by
        rw [← hidx]; exact hsf.2
      have hp := hpair k hks
      dsimp [r5X', r4Y'] at heqr ⊢
      rw [heqr]; exact hp
    · refine ⟨j, by dsimp [q0] at *; omega, ?_⟩
      have hjs_ge : d1N ≤ j + s := by omega
      have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hfc1 hjs_ge hj
      have hidx : (⟨j + s - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨j + (s - q0), by dsimp [q0] at *; omega⟩ :=
        Fin.ext (by dsimp [q0]; omega)
      have heqr : r5X' q0 X ⟨j + (s - q0), by dsimp [q0] at *; omega⟩ = X ⟨j + s, hj⟩ := by
        rw [← hidx]; exact hsf.2
      dsimp [r5X', r4Y'] at heqr ⊢
      rw [heqr]; exact hw
  · have hs_lt1 : s < d1N := by omega
    by_cases hjs1 : j + s < mX - q0
    · refine Or.inl (Or.inl ⟨s, hs0, by omega, fun k hk => hpair k (by omega), ⟨j, hjs1, hw⟩⟩)
    · by_cases hj1 : d1N ≤ j
      · refine Or.inl (Or.inl ⟨s, hs0, by dsimp [d1N, q0] at *; omega,
          fun k hk => hpair k (by omega), ⟨j - q0, by dsimp [d1N, q0] at *; omega, ?_⟩⟩)
        have hsfL := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hfc1 hj1 (by omega)
        have hsfR := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hfc1 (i := j + s) (by omega) hj
        have hidxR : (⟨j + s - q0, hsfR.1⟩ : Fin (mX - q0)) =
            ⟨(j - q0) + s, by dsimp [d1N, q0] at *; omega⟩ := Fin.ext (by dsimp [d1N, q0]; omega)
        have heqL : r5X' q0 X ⟨j - q0, by dsimp [d1N, q0] at *; omega⟩ = X ⟨j, by omega⟩ := hsfL.2
        have heqR : r5X' q0 X ⟨(j - q0) + s, by dsimp [d1N, q0] at *; omega⟩ = X ⟨j + s, hj⟩ := by
          rw [← hidxR]; exact hsfR.2
        dsimp [r5X', r4Y'] at heqL heqR ⊢
        rw [heqL, heqR]; exact hw
      · by_cases hj0 : d0N ≤ j ∧ j + s < d0N + mY
        · refine Or.inl (Or.inr (Or.inl ⟨s, hs0, by dsimp [d0N] at hj0; omega, fun k hk => ?_, ?_⟩))
          · have hik : k + d0N + s < mX := by dsimp [d0N]; omega
            have h0L := hd0star.1.2 (k + d0N) (by omega) k (by omega) (by dsimp [d0N]; omega)
            have h0R := hd0star.1.2 (k + d0N + s) hik (k + s) hk (by dsimp [d0N]; omega)
            have hp := hpair (k + d0N) hik
            rw [← h0L, ← h0R]
            exact hp
          · refine ⟨j - d0N, by dsimp [d0N] at hj0; omega, ?_⟩
            have h0L := hd0star.1.2 j (by omega) (j - d0N) (by dsimp [d0N] at hj0; omega)
              (by dsimp [d0N] at *; omega)
            have h0R := hd0star.1.2 (j + s) hj ((j - d0N) + s) (by dsimp [d0N] at hj0; omega)
              (by dsimp [d0N] at *; omega)
            rw [← h0L, ← h0R]; exact hw
        · exact Or.inr ⟨hs_lt1, j, hj, by omega, by omega, by omega, hw⟩

end WordOverlapProofs.Pair
