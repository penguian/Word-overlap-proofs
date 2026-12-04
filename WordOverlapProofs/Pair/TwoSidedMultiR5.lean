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

theorem r5_blocksCross_d0_plus_s1 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hy_lt : y + d₁.toNat < mX) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let s1 := (d₁ - delta).toNat
  refine Or.inr (Or.inr ⟨((d0N + s1 : Nat) : Int), fun i hi j hj hrel' => ?_, ?_⟩)
  · have hi_lt : i < mX := by omega
    have hj_d1 : j + d1N < mX := by dsimp [d0N, d1N, s1] at hrel' ⊢; omega
    have hjs1_lt : j + s1 < mY := by dsimp [d0N, d1N, s1] at hrel' ⊢; omega
    have h0 := hd0star.1.2 i hi_lt (j + s1) hjs1_lt (by dsimp [d0N, s1] at hrel' ⊢; omega)
    have h1 := hd1star.1.2 (j + d1N) hj_d1 j hj (by dsimp [d1N]; omega)
    have h2 := hbc.1 (j + d1N) hj_d1 (j + s1) hjs1_lt (by dsimp [d1N, s1]; omega)
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL h0 (r4y_blockPair_eqR h1.symm (r4y_blockPair h2))
  · refine ⟨y + d0N, by dsimp [d0N]; omega,
      x - d1N, by dsimp [d1N]; omega, by dsimp [d0N, d1N, s1]; omega, ?_⟩
    have h0 := hd0star.1.2 (y + d0N) (by dsimp [d0N] at *; omega) y hy (by dsimp [d0N]; omega)
    have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    dsimp [r5X', r4Y']
    rw [h0, ← h1]
    rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

theorem r5_blocksCross_b1Y_of_cover {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hcov : mY - (d₁ - delta).toNat ≤ mX - d₁.toNat ∨
            d₁.toNat - d₀.toNat ≤ (mX - d₁.toNat) + (d₁ - delta).toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let s1 := (d₁ - delta).toNat
  have hs1_pos : 0 < s1 := by dsimp [s1]; omega
  have hs1_lt : s1 < mY := by dsimp [s1, d1N] at *; omega
  have hfmY := r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1
  refine Or.inr (Or.inl ⟨s1, hs1_pos, hs1_lt, fun j hj => ?_, ?_⟩)
  · by_cases hj_d1 : j + d1N < mX
    · have h1 := hd1star.1.2 (j + d1N) hj_d1 j (by omega) (by dsimp [d1N]; omega)
      have h2 := hbc.1 (j + d1N) hj_d1 (j + s1) hj (by dsimp [d1N, s1]; omega)
      exact r4y_blockPair_eqL h1.symm h2
    · have hq0_le : q0 ≤ j + s1 := by dsimp [d0N, d1N, q0, s1] at *; omega
      let k : Nat := (j + s1) - q0
      have hk_lt : k < mY := by dsimp [k, q0]; omega
      have hk_fm := hfmY k (by dsimp [k, q0] at *; omega)
      have hidx : (⟨k + (d1N - d0N), by dsimp [k, d0N, d1N, q0]; omega⟩ : Fin mY) = ⟨j + s1, hj⟩ :=
        Fin.ext (by dsimp [k, d0N, d1N, q0]; omega)
      rw [hidx] at hk_fm
      have hjd0_lt : j + d0N < mX := by dsimp [d0N] at *; omega
      have h0 := hd0star.1.2 (j + d0N) hjd0_lt j (by omega) (by dsimp [d0N]; omega)
      have h2 := hbc.1 (j + d0N) hjd0_lt k hk_lt (by dsimp [k, d0N, d1N, q0, s1]; omega)
      exact r4y_blockPair_eqL h0.symm (r4y_blockPair_eqR hk_fm.symm h2)
  · refine ⟨x - d1N, by dsimp [d1N, s1] at *; omega, ?_⟩
    have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have hidx : (⟨(x - d1N) + s1, by dsimp [d1N, s1] at *; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
      Fin.ext (by dsimp [d1N, s1]; omega)
    rw [← h1, hidx]
    exact hw

theorem r5_blocksCross_b1Y_s0_or_fmY {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY)
    (_hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (_hd_lt : delta < d₁) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c ∨ FullMatch1 Y (delta - d₀).toNat := by
  let d0N := d₀.toNat
  let s0 := (delta - d₀).toNat
  have hs0_pos : 0 < s0 := by dsimp [s0]; omega
  have hbp : ∀ j : Nat, (hj : j + s0 < mY) →
      Y ⟨j, by omega⟩ ≠ .qmark ∧ Y ⟨j + s0, hj⟩ ≠ .qmark ∧
        (Y ⟨j, by omega⟩ = Y ⟨j + s0, hj⟩ ∨
          (Y ⟨j, by omega⟩ = .star ∧ Y ⟨j + s0, hj⟩ = .col c) ∨
          (Y ⟨j, by omega⟩ = .col c ∧ Y ⟨j + s0, hj⟩ = .star)) := by
    intro j hj
    have hi_lt : j + d0N + s0 < mX := by dsimp [d0N, s0] at hj ⊢; omega
    have h0 := hd0star.1.2 (j + d0N + s0) hi_lt (j + s0) hj (by dsimp [d0N]; omega)
    have h2 := hbc.1 (j + d0N + s0) hi_lt j (by omega) (by dsimp [d0N, s0]; omega)
    exact r4y_blockPair_eqR h0.symm (r4y_blockPair h2)
  by_cases hex : ∃ (j : Nat) (hj : j + s0 < mY), Y ⟨j, by omega⟩ ≠ Y ⟨j + s0, hj⟩
  · rcases hex with ⟨j, hj, hne⟩
    refine Or.inl (Or.inr (Or.inl ⟨s0, hs0_pos, by omega, hbp, j, hj, ?_⟩))
    rcases (hbp j hj).2.2 with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd heq hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · refine Or.inr fun j hj => Classical.byContradiction fun hne => hex ⟨j, hj, hne⟩

theorem r5_blocksCross_2delta_sub_d1 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    (hfmY_s0 : FullMatch1 Y (delta - d₀).toNat)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hs1_le_s0 : (d₁ - delta).toNat ≤ (delta - d₀).toNat)
    (hy_ge_s0 : (delta - d₀).toNat ≤ y)
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat ≤ mY) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let s0 := (delta - d₀).toNat
  let s1 := (d₁ - delta).toNat
  refine Or.inr (Or.inr ⟨2 * delta - d₁, fun i hi j hj hrel' => ?_, ?_⟩)
  · have hi_lt : i < mX := by omega
    have hi_ge : d0N ≤ i := by dsimp [d0N, s0, s1] at hs1_le_s0 hrel' ⊢; omega
    let k : Nat := i - d0N
    have hk_d1 : k + d1N < mX := by dsimp [k, d0N, d1N, q0] at hi ⊢; omega
    have hks1_lt : k + s1 < mY := by dsimp [k, d0N, d1N, q0, s1] at hi hrem_s1 ⊢; omega
    have hjs0_lt : j + s0 < mY := by dsimp [k, d0N, d1N, s0, s1] at hks1_lt hrel' ⊢; omega
    have h0 := hd0star.1.2 i hi_lt k (by omega) (by dsimp [k, d0N]; omega)
    have h1 := hd1star.1.2 (k + d1N) hk_d1 k (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) hk_d1 (j + s0) hjs0_lt (by dsimp [k, d0N, d1N, s0] at hrel' ⊢; omega)
    have h3 := hfmY_s0 j hjs0_lt
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL (h0.trans h1.symm) (r4y_blockPair_eqR h3 h2)
  · have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hx_ge1 hx
    have hidxX : (⟨x - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x - q0, by dsimp [d0N, d1N, q0] at *; omega⟩ :=
      Fin.ext (by dsimp [q0])
    have heqX : r5X' q0 X ⟨x - q0, by dsimp [d0N, d1N, q0] at *; omega⟩ = X ⟨x, hx⟩ := by
      rw [← hidxX]; exact hsf.2
    have hy_fm := hfmY_s0 (y - s0) (by dsimp [s0] at hy_ge_s0 ⊢; omega)
    have hidxY : (⟨(y - s0) + (delta - d₀).toNat, by dsimp [s0] at hy_ge_s0 ⊢; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
      Fin.ext (by dsimp [s0] at hy_ge_s0 ⊢; omega)
    rw [hidxY] at hy_fm
    refine ⟨x - q0, by dsimp [d0N, d1N, q0] at *; omega,
      y - s0, by omega, by dsimp [d0N, d1N, q0, s0]; omega, ?_⟩
    dsimp [r5X', r4Y'] at heqX ⊢
    rw [heqX, hy_fm]
    exact hw

theorem r5_blocksCross_neg_delta {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta delta' : Int}
    (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat ≤ mY)
    (hfc' : FullMatchCross X Y delta')
    (hd'_le : delta' ≤ -((d₁ - delta).toNat : Int))
    (hy_hit : 0 ≤ (y : Int) + delta' ∧ (y : Int) + delta' < ((mX - (d₁.toNat - d₀.toNat) : Nat) : Int)) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let s1 := (d₁ - delta).toNat
  let t : Nat := (d₀ - delta').toNat - s1
  have ht_pos : 0 < t := by
    apply Classical.byContradiction
    intro hle
    have ht0 : t = 0 := by omega
    have hd0_eq : d0N = 0 := by dsimp [t, d0N, s1] at ht0 ⊢; omega
    have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hx_ge1 hx
    let i0 : Nat := ((y : Int) + delta').toNat
    have hi0_eq : i0 = x - q0 := by dsimp [i0, t, d0N, d1N, q0, s1] at ht0 ⊢; omega
    have heqY := hfc'.2 i0 (by dsimp [i0] at hy_hit ⊢; omega) y hy (by dsimp [i0]; omega)
    have hidx_i0 : (⟨x - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨i0, by dsimp [i0] at hy_hit ⊢; omega⟩ :=
      Fin.ext hi0_eq.symm
    have heqX : X ⟨i0, by dsimp [i0] at hy_hit ⊢; omega⟩ = X ⟨x, hx⟩ := by
      have hs := hsf.2
      rw [hidx_i0] at hs
      dsimp [r5X', r4Y'] at hs
      exact hs
    have heq_w : X ⟨x, hx⟩ = Y ⟨y, hy⟩ := heqX.symm.trans heqY
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at heq_w; cases heq_w
    · rw [h1, h2] at heq_w; cases heq_w
  have ht_lt : t < mX - q0 := by dsimp [t, d0N, d1N, q0, s1] at *; omega
  refine Or.inl ⟨t, ht_pos, ht_lt, fun i hi => ?_, ?_⟩
  · let j1 : Nat := ((i : Int) - delta').toNat
    have hj1_lt : j1 < mY := by dsimp [j1, t, d0N, d1N, q0, s1] at hi hrem_s1 ⊢; omega
    have hit_ge : d0N ≤ i + t := by dsimp [t, d0N, s1]; omega
    let j2 : Nat := i + t - d0N
    have hj2_lt : j2 < mY := by dsimp [j2, d0N, d1N, q0] at hi ⊢; omega
    have hj2d1_lt : j2 + d1N < mX := by dsimp [j2, d0N, d1N, q0] at hi ⊢; omega
    have hA := hfc'.2 i (by omega) j1 hj1_lt (by dsimp [j1]; omega)
    have hB := hd0star.1.2 (i + t) (by omega) j2 hj2_lt (by dsimp [j2, d0N]; omega)
    have hC := hd1star.1.2 (j2 + d1N) hj2d1_lt j2 hj2_lt (by dsimp [d1N]; omega)
    have hD := hbc.1 (j2 + d1N) hj2d1_lt j1 hj1_lt (by dsimp [j1, j2, t, d0N, d1N, s1]; omega)
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL hA (r4y_blockPair_eqR (hB.trans hC.symm) (r4y_blockPair hD))
  · let i0 : Nat := ((y : Int) + delta').toNat
    have hi0t : i0 + t < mX - q0 := by dsimp [i0, t, d0N, d1N, q0, s1] at *; omega
    refine ⟨i0, hi0t, ?_⟩
    have hA := hfc'.2 i0 (by omega) y hy (by dsimp [i0]; omega)
    have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hx_ge1 hx
    have hidx : (⟨x - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨i0 + t, hi0t⟩ :=
      Fin.ext (by dsimp [i0, t, d0N, d1N, q0, s1]; omega)
    have heqX : r5X' q0 X ⟨i0 + t, hi0t⟩ = X ⟨x, hx⟩ := by
      rw [← hidx]; exact hsf.2
    dsimp [r5X', r4Y'] at heqX ⊢
    rw [hA, heqX]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem r5_blocksCross_of_hit_d0_L {mX mY q s : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} (hbx : Blocks1 X c s)
    {d₀ : Int} (hd0_0 : 0 ≤ d₀) (hfc0 : FullMatchCross X Y d₀)
    {j : Nat} (hj : j + s < mX)
    (hj_hit : d₀.toNat ≤ j ∧ j < d₀.toNat + mY)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star)) :
    BlocksCross X Y c (d₀ + (s : Int)) := by
  refine ⟨fun x hx y hy hrel => ?_, ?_⟩
  · have hxs_lt : x - s < mX := by omega
    have hxs_add : (x - s) + s < mX := by omega
    have heq := hfc0.2 (x - s) hxs_lt y hy (by omega)
    have hbp := hbx.2.2.1 (x - s) hxs_add
    have hidx : (⟨(x - s) + s, hxs_add⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hbp
    exact r4y_blockPair_eqR heq.symm (r4y_blockPair hbp)
  · refine ⟨j + s, hj, j - d₀.toNat, by omega, by omega, ?_⟩
    have heq := hfc0.2 j (by omega) (j - d₀.toNat) (by omega) (by omega)
    rw [← heq]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem r5_blocksCross_of_hit_d0_R {mX mY q s : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} (hbx : Blocks1 X c s)
    {d₀ : Int} (_hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hfc0 : FullMatchCross X Y d₀)
    {j : Nat} (hj : j + s < mX)
    (hj_hit : d₀.toNat ≤ j + s ∧ j + s < d₀.toNat + mY)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star)) :
    BlocksCross X Y c (d₀ - (s : Int)) := by
  refine ⟨fun x hx y hy hrel => ?_, ?_⟩
  · have hxs_lt : x + s < mX := by omega
    have heq := hfc0.2 (x + s) hxs_lt y hy (by omega)
    exact r4y_blockPair_eqR heq.symm (hbx.2.2.1 x hxs_lt)
  · refine ⟨j, by omega, (j + s) - d₀.toNat, by omega, by omega, ?_⟩
    have heq := hfc0.2 (j + s) hj ((j + s) - d₀.toNat) (by omega) (by omega)
    rw [← heq]
    exact hw

theorem r5_blocks1_X_neg_delta {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta' : Int} (_hd0_0 : 0 ≤ d₀) (_hd01 : d₀ ≤ (mX : Int) - mY)
    (_hd1_M : (mX : Int) - mY < d₁)
    (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} {s : Nat} (hbx : Blocks1 X c s)
    (hs_lt : s < d₁.toNat)
    {j : Nat} (hj : j + s < mX) (hjs_ge : d₁.toNat ≤ j + s)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star))
    (hd'_neg : delta' < 0) (hfc' : FullMatchCross X Y delta')
    (hj_hit : (j : Int) - delta' < (mY : Int))
    (hbnd : (mY : Int) + (s : Int) + delta' ≤ (mX : Int)) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d1N := d₁.toNat
  let t : Nat := (d₁ - delta').toNat - s
  have ht_pos : 0 < t := by dsimp [t, d1N]; omega
  have ht_lt : t < mY := by dsimp [t, d1N] at *; omega
  refine Or.inr (Or.inl ⟨t, ht_pos, ht_lt, fun k hk => ?_, ?_⟩)
  · have hkd1_lt : k + d1N < mX := by dsimp [t, d1N] at hk hbnd ⊢; omega
    have hbase : k + d1N - s + s = k + d1N := by omega
    have h1 := hd1star.1.2 (k + d1N) hkd1_lt k (by omega) (by dsimp [d1N]; omega)
    have h2 := hbx.2.2.1 (k + d1N - s) (by omega)
    have hidx : (⟨(k + d1N - s) + s, by omega⟩ : Fin mX) = ⟨k + d1N, hkd1_lt⟩ :=
      Fin.ext hbase
    rw [hidx] at h2
    have h3 := hfc'.2 (k + d1N - s) (by omega) (k + t) hk (by dsimp [t, d1N]; omega)
    exact r4y_blockPair_eqL h1.symm (r4y_blockPair_eqR h3.symm (r4y_blockPair h2))
  · refine ⟨j + s - d1N, by dsimp [t, d1N] at *; omega, ?_⟩
    have h1 := hd1star.1.2 (j + s) hj (j + s - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h3 := hfc'.2 j (by omega) ((j + s - d1N) + t) (by dsimp [t, d1N] at *; omega)
      (by dsimp [t, d1N]; omega)
    rw [← h1, ← h3]
    rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

theorem r5_blocksCross_of_fmY_ge_s1 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} {p : Nat}
    (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    (hfmY_p : FullMatch1 Y p)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hs1_le_p : (d₁ - delta).toNat ≤ p)
    (hy_ge_p : p ≤ y)
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat ≤ mY) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let s1 := (d₁ - delta).toNat
  refine Or.inr (Or.inr ⟨delta + (p : Int) - (q0 : Int), fun i hi j hj hrel' => ?_, ?_⟩)
  · have hi_lt : i < mX := by omega
    have hi_ge : d0N ≤ i := by dsimp [d0N, d1N, q0, s1] at hs1_le_p hrel' ⊢; omega
    let k : Nat := i - d0N
    have hk_d1 : k + d1N < mX := by dsimp [k, d0N, d1N, q0] at hi ⊢; omega
    have hks1_lt : k + s1 < mY := by dsimp [k, d0N, d1N, q0, s1] at hi hrem_s1 ⊢; omega
    have hjp_lt : j + p < mY := by dsimp [k, d0N, d1N, q0, s1] at hks1_lt hrel' ⊢; omega
    have h0 := hd0star.1.2 i hi_lt k (by omega) (by dsimp [k, d0N]; omega)
    have h1 := hd1star.1.2 (k + d1N) hk_d1 k (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) hk_d1 (j + p) hjp_lt (by dsimp [k, d0N, d1N, q0] at hrel' ⊢; omega)
    have h3 := hfmY_p j hjp_lt
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL (h0.trans h1.symm) (r4y_blockPair_eqR h3 h2)
  · have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hx_ge1 hx
    have hidxX : (⟨x - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨x - q0, by dsimp [d0N, d1N, q0] at *; omega⟩ :=
      Fin.ext (by dsimp [q0])
    have heqX : r5X' q0 X ⟨x - q0, by dsimp [d0N, d1N, q0] at *; omega⟩ = X ⟨x, hx⟩ := by
      rw [← hidxX]; exact hsf.2
    have hy_fm := hfmY_p (y - p) (by omega)
    have hidxY : (⟨(y - p) + p, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
    rw [hidxY] at hy_fm
    refine ⟨x - q0, by dsimp [d0N, d1N, q0] at *; omega,
      y - p, by omega, by dsimp [q0]; omega, ?_⟩
    dsimp [r5X', r4Y'] at heqX ⊢
    rw [heqX, hy_fm]
    exact hw

private theorem r5_find_adj_col_star {m q : Nat} {W : PWord m q} {c : Fin q}
    (hall : ∀ j : Fin m, W j = .star ∨ W j = .col c)
    (h0 : ∃ hm : 0 < m, W ⟨0, hm⟩ = .col c) :
    ∀ n : Nat, (hn : n < m) → W ⟨n, hn⟩ = .star →
      ∃ k : Nat, ∃ hk : k + 1 < m, W ⟨k, by omega⟩ = .col c ∧ W ⟨k + 1, hk⟩ = .star
  | 0, hn, hst => by
    rcases h0 with ⟨_, hcol⟩
    rw [hcol] at hst; cases hst
  | n + 1, hn, hst => by
    rcases hall ⟨n, by omega⟩ with hst' | hcol
    · exact r5_find_adj_col_star hall h0 n (by omega) hst'
    · exact ⟨n, hn, hcol, hst⟩

theorem r5_blocks1_Y_of_only_c {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} {d₀ d₁ : Int}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {c : Fin q} (hall : ∀ j : Fin mY, Y j = .star ∨ Y j = .col c)
    (_hcol : ∃ j : Fin mY, Y j = .col c) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  have hd1 := hinv.hd1
  have hmY := hinv.hmY
  have hmY_pos : 0 < mY := by omega
  have hy0_ne : Y ⟨0, hmY_pos⟩ ≠ .star := by
    intro hst
    have h := hinv.hmin.2 (.inr ⟨0, hmY_pos⟩) hst
    dsimp [vslotDist2, slotDist] at h
    omega
  have hy0 : Y ⟨0, hmY_pos⟩ = .col c := by
    rcases hall ⟨0, hmY_pos⟩ with hst | hcol
    · exact absurd hst hy0_ne
    · exact hcol
  refine Or.inr (Or.inl ⟨1, by omega, by omega, fun j hj => ?_, ?_⟩)
  · have hnq1 : Y ⟨j, by omega⟩ ≠ .qmark := hinv.hnq (.inr ⟨j, by omega⟩)
    have hnq2 : Y ⟨j + 1, hj⟩ ≠ .qmark := hinv.hnq (.inr ⟨j + 1, hj⟩)
    rcases hall ⟨j, by omega⟩ with h1 | h1 <;> rcases hall ⟨j + 1, hj⟩ with h2 | h2
    · exact ⟨hnq1, hnq2, Or.inl (h1.trans h2.symm)⟩
    · exact ⟨hnq1, hnq2, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨hnq1, hnq2, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨hnq1, hnq2, Or.inl (h1.trans h2.symm)⟩
  · rcases hinv.hstarY with ⟨j₀, hj₀⟩
    rcases r5_find_adj_col_star hall ⟨hmY_pos, hy0⟩ j₀.val j₀.isLt hj₀ with ⟨k, hk, hcol', hst⟩
    exact ⟨k, hk, Or.inr ⟨hcol', hst⟩⟩

theorem r5_fmY_mul {mY q p : Nat} {Y : PWord mY q} (hfm : FullMatch1 Y p) :
    ∀ k : Nat, FullMatch1 Y (k * p)
  | 0 => fun j hj => by
    have hidx : (⟨j + 0 * p, hj⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
  | k + 1 => fun j hj => by
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have h1 := r5_fmY_mul hfm k j (by rw [hmul] at hj; omega)
    have h2 := hfm (j + k * p) (by rw [hmul] at hj; omega)
    have hidx : (⟨j + k * p + p, by rw [hmul] at hj; omega⟩ : Fin mY) = ⟨j + (k + 1) * p, hj⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    exact h1.trans h2

theorem r5_blocksCross_y_add_s0_ge_mY {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (_hd_gt : d₀ < delta) (_hd_lt : delta < d₁)
    (hfmY_s0 : FullMatch1 Y (delta - d₀).toNat)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) :
    mY ≤ y + (delta - d₀).toNat := by
  apply Classical.byContradiction
  intro hlt
  have hys0_lt : y + (delta - d₀).toNat < mY := by omega
  have hfmY_q0 := r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1
  have h1 := hd1star.1.2 x hx (x - d₁.toNat) (by omega) (by omega)
  have h2 := hfmY_q0 (x - d₁.toNat) (by omega)
  have h3 := hfmY_s0 y hys0_lt
  have hidx : (⟨x - d₁.toNat + (d₁.toNat - d₀.toNat), by omega⟩ : Fin mY) =
      ⟨y + (delta - d₀).toNat, hys0_lt⟩ := Fin.ext (by dsimp; omega)
  rw [hidx] at h2
  have heq_w : X ⟨x, hx⟩ = Y ⟨y, hy⟩ := h1.trans (h2.trans h3.symm)
  rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · rw [h1', h2'] at heq_w; cases heq_w
  · rw [h1', h2'] at heq_w; cases heq_w

theorem r5_blocksCross_d0_plus_s1_sub_ks0 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    (hfmY_s0 : FullMatch1 Y (delta - d₀).toNat)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat ≤ mY)
    {k : Nat} (hks0_le : k * (delta - d₀).toNat ≤ (d₁ - delta).toNat)
    (hy_sub_lt : y - k * (delta - d₀).toNat < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let s0 := (delta - d₀).toNat
  let s1 := (d₁ - delta).toNat
  let ks0 := k * s0
  have hks0_eq : ks0 = k * (delta - d₀).toNat := rfl
  have hs1_ley : s1 ≤ y := by dsimp [s1]; omega
  have hfmY_ks0 := r5_fmY_mul hfmY_s0 k
  refine Or.inr (Or.inr ⟨((d0N + (s1 - ks0) : Nat) : Int), fun i hi j hj hrel' => ?_, ?_⟩)
  · have hi_lt : i < mX := by omega
    have hi_ge : d0N ≤ i := by omega
    let r : Nat := i - d0N
    have hr_lt : r < mX - d1N := by dsimp [r, d0N, d1N, q0] at hi ⊢; omega
    have hjs1_lt : j + s1 < mY := by dsimp [r, d0N, s1] at hr_lt hrel' hrem_s1 ⊢; omega
    have hr_add : r + ks0 = j + s1 := by dsimp [r, d0N, s1, ks0] at hrel' hks0_le ⊢; omega
    have hjd1_lt : j + d1N < mX := by dsimp [r, d0N, d1N, s1] at hr_lt hrel' ⊢; omega
    have h0 := hd0star.1.2 i hi_lt r (by dsimp [r, d0N] at *; omega) (by dsimp [r, d0N]; omega)
    have h1 := hfmY_ks0 r (by dsimp [ks0] at *; omega)
    have hidx : (⟨r + k * s0, by dsimp [ks0] at *; omega⟩ : Fin mY) = ⟨j + s1, hjs1_lt⟩ :=
      Fin.ext (by dsimp [s0] at hr_add ⊢; exact hr_add)
    rw [hidx] at h1
    have h2 := hbc.1 (j + d1N) hjd1_lt (j + s1) hjs1_lt (by dsimp [d1N, s1]; omega)
    have h3 := hd1star.1.2 (j + d1N) hjd1_lt j hj (by dsimp [d1N]; omega)
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL (h0.trans h1) (r4y_blockPair (r4y_blockPair_eqL h3.symm h2))
  · refine ⟨(y - ks0) + d0N, by dsimp [d0N, d1N, q0, ks0] at hy_sub_lt ⊢; omega,
      x - d1N, by dsimp [d1N] at *; omega,
      by dsimp [d0N, d1N, s1, ks0] at hks0_le hs1_ley ⊢; omega, ?_⟩
    have hy0_lt : (y - ks0) + d0N < mX := by dsimp [d0N, d1N, q0, ks0] at hy_sub_lt ⊢; omega
    have h0 := hd0star.1.2 ((y - ks0) + d0N) hy0_lt (y - ks0) (by omega) (by dsimp [d0N]; omega)
    have h1 := hfmY_ks0 (y - ks0) (by dsimp [ks0] at hks0_le hs1_ley ⊢; omega)
    have hidx : (⟨y - ks0 + k * s0, by dsimp [ks0] at hks0_le hs1_ley ⊢; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
      Fin.ext (by dsimp [s0, ks0] at hks0_le hs1_ley ⊢; omega)
    rw [hidx] at h1
    have h2 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    dsimp [r5X', r4Y']
    rw [h0, h1, ← h2]
    rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

theorem r5_blocksCross_fmY_lt_s1 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat ≤ mY)
    {p : Nat} (hp0 : 0 < p) (hp_lt_s1 : p < (d₁ - delta).toNat)
    (hp_le_rem : p ≤ mX - d₁.toNat) (hfmY_p : FullMatch1 Y p) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d1N := d₁.toNat
  let s1 := (d₁ - delta).toNat
  let r := s1 % p
  have hmod_s1 : p * (s1 / p) + r = s1 := Nat.div_add_mod s1 p
  have hr_eq : (s1 / p) * p + r = s1 := by rw [Nat.mul_comm] at hmod_s1; exact hmod_s1
  by_cases hr0 : r = 0
  · have hfmY_s1 : FullMatch1 Y s1 := by
      have hm := r5_fmY_mul hfmY_p (s1 / p)
      have heq : (s1 / p) * p = s1 := by omega
      rwa [heq] at hm
    exact r5_blocksCross_of_fmY_ge_s1 hd0_0 hd01 hd1_M hd0star hd1star hbc hd_gt hd_lt hfmY_s1
      hx hy hx_ge1 hrel hw (by omega) (by dsimp [s1]; omega) hrem_s1
  · have hr_pos : 0 < r := by omega
    have hr_lt_p : r < p := Nat.mod_lt s1 hp0
    have hr_lt_mY : r < mY := by omega
    refine Or.inr (Or.inl ⟨r, hr_pos, hr_lt_mY, fun j hj => ?_, ?_⟩)
    · let j0 := j % p
      let qj := j / p
      let ks := s1 / p
      have hmod_j : p * qj + j0 = j := Nat.div_add_mod j p
      have hj_eq : j0 + qj * p = j := by rw [Nat.mul_comm] at hmod_j; omega
      have hj0_lt_p : j0 < p := Nat.mod_lt j hp0
      have hj0_rem : j0 < mX - d1N := by omega
      have hj0_s1 : j0 + s1 < mY := by omega
      have hj0_d1 : j0 + d1N < mX := by omega
      have hY_j0_j : Y ⟨j0, by omega⟩ = Y ⟨j, by omega⟩ := by
        have hm := r5_fmY_mul hfmY_p qj j0 (by rw [hj_eq]; omega)
        have hidx : (⟨j0 + qj * p, by rw [hj_eq]; omega⟩ : Fin mY) = ⟨j, by omega⟩ :=
          Fin.ext hj_eq
        rw [hidx] at hm; exact hm
      have hY_jr_j0s1 : Y ⟨j + r, hj⟩ = Y ⟨j0 + s1, hj0_s1⟩ := by
        by_cases hqk : qj ≤ ks
        · have hdiff : (j + r) + (ks - qj) * p = j0 + s1 := by
            have hmul : (ks - qj) * p + qj * p = ks * p := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hqk]
            have hks : ks * p + r = s1 := hr_eq
            omega
          have hm := r5_fmY_mul hfmY_p (ks - qj) (j + r) (by rw [hdiff]; exact hj0_s1)
          have hidx : (⟨(j + r) + (ks - qj) * p, by rw [hdiff]; exact hj0_s1⟩ : Fin mY) =
              ⟨j0 + s1, hj0_s1⟩ := Fin.ext hdiff
          rw [hidx] at hm; exact hm
        · have hkq : ks ≤ qj := by omega
          have hdiff : (j0 + s1) + (qj - ks) * p = j + r := by
            have hmul : (qj - ks) * p + ks * p = qj * p := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hkq]
            have hks : ks * p + r = s1 := hr_eq
            omega
          have hm := r5_fmY_mul hfmY_p (qj - ks) (j0 + s1) (by rw [hdiff]; exact hj)
          have hidx : (⟨(j0 + s1) + (qj - ks) * p, by rw [hdiff]; exact hj⟩ : Fin mY) =
              ⟨j + r, hj⟩ := Fin.ext hdiff
          rw [hidx] at hm; exact hm.symm
      have h1 := hd1star.1.2 (j0 + d1N) hj0_d1 j0 (by omega) (by dsimp [d1N]; omega)
      have h2 := hbc.1 (j0 + d1N) hj0_d1 (j0 + s1) hj0_s1 (by dsimp [d1N, s1]; omega)
      have hbp := r4y_blockPair_eqL h1.symm h2
      rw [← hY_j0_j, hY_jr_j0s1]
      exact hbp
    · have hxr_lt : (x - d1N) + r < mY := by dsimp [d1N, s1] at *; omega
      refine ⟨x - d1N, hxr_lt, ?_⟩
      have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
      have hdiff : ((x - d1N) + r) + (s1 / p) * p = y := by dsimp [d1N, s1] at *; omega
      have h2 := r5_fmY_mul hfmY_p (s1 / p) ((x - d1N) + r) (by rw [hdiff]; exact hy)
      have hidx : (⟨((x - d1N) + r) + (s1 / p) * p, by rw [hdiff]; exact hy⟩ : Fin mY) = ⟨y, hy⟩ :=
        Fin.ext hdiff
      rw [hidx] at h2
      rw [← h1, h2]
      exact hw

/-! ### Additional Contraction Helpers for R5 -/

theorem r5_fmc_lt_d0_to_fmY {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ delta' : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY)
    (hfc0 : FullMatchCross X Y d₀) (hfc' : FullMatchCross X Y delta')
    (hdt : delta' < d₀) :
    FullMatch1 Y (d₀ - delta').toNat := by
  let p : Nat := (d₀ - delta').toNat
  intro k hk
  let i : Nat := k + d₀.toNat
  have hi_lt : i < mX := by dsimp [i, p] at *; omega
  have hkp_lt : k + p < mY := hk
  have h0 := hfc0.2 i hi_lt k (by omega) (by dsimp [i]; omega)
  have hp := hfc'.2 i hi_lt (k + p) hkp_lt (by dsimp [i, p]; omega)
  exact h0.symm.trans hp

theorem r5_blocksCross_d0_eq_0 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_eq : d₀ = 0) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d1N := d₁.toNat
  let q0 := d1N - d₀.toNat
  let s1 := (d₁ - delta).toNat
  have hrem_lt : mX - d1N < mY := by
    rcases hd1star with ⟨_, i₁, j₁, hij, _, _⟩
    have := i₁.isLt; have := j₁.isLt
    dsimp [d1N]; omega
  refine Or.inr (Or.inr ⟨-(s1 : Int), fun i hi k hk hrel' => ?_, ?_⟩)
  · have hid1_lt : i + d1N < mX := by dsimp [q0, d1N] at hi ⊢; omega
    have h0 := hd0star.1.2 i (by omega) i (by dsimp [d1N] at *; omega) (by omega)
    have h1 := hd1star.1.2 (i + d1N) hid1_lt i (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (i + d1N) hid1_lt k hk (by dsimp [s1, d1N]; omega)
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL (h0.trans h1.symm) h2
  · refine ⟨x - d1N, by dsimp [q0, d1N] at *; omega, y, hy, by dsimp [s1, d1N]; omega, ?_⟩
    have h0 := hd0star.1.2 (x - d1N) (by dsimp [d1N] at *; omega) (x - d1N)
      (by dsimp [d1N] at *; omega) (by omega)
    have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    dsimp [r5X', r4Y']
    rw [h0.trans h1.symm]
    exact hw

theorem r5_blocksCross_witness_lt_d1 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta)
    (hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_lt1 : x < d₁.toNat) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  have hrem := r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star
  by_cases hx1 : x < mX - q0
  · refine Or.inr (Or.inr ⟨delta, fun x' hx' y' hy' hrel' => ?_, ?_⟩)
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
    have hx_d0 : d0N ≤ x ∧ x < d0N + mY := by
      have hle : d₀ ≤ d₁ := by omega
      dsimp [d0N, d1N, q0] at *; omega
    let s : Nat := (delta - d₀).toNat
    have hs0 : 0 < s := by dsimp [s]; omega
    have hsmY : s < mY := by dsimp [s, d0N] at *; omega
    refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
    · let i : Nat := j + s + d0N
      have hi_lt : i < mX := by dsimp [i, d0N]; omega
      have h0 := hd0star.1.2 i hi_lt (j + s) hj (by dsimp [i, d0N]; omega)
      have h2 := hbc.1 i hi_lt j (by omega) (by dsimp [i, s, d0N]; omega)
      have hbp := r4y_blockPair_eqL h0.symm h2
      exact r4y_blockPair hbp
    · refine ⟨y, by dsimp [s, d0N] at *; omega, ?_⟩
      have h0 := hd0star.1.2 x hx (x - d0N) (by omega) (by dsimp [d0N]; omega)
      have hidx : (⟨y + s, by dsimp [s, d0N] at *; omega⟩ : Fin mY) = ⟨x - d0N, by omega⟩ :=
        Fin.ext (by dsimp [s, d0N]; omega)
      rw [hidx, ← h0]
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩

theorem r5_blocksCross_d0_plus_r {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta)
    (_hd_gt : d₀ < delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat ≤ mY)
    {p : Nat} (hp0 : 0 < p) (hp_lt_s1 : p < (d₁ - delta).toNat)
    (hfmY_p : FullMatch1 Y p)
    (hr_pos : 0 < (d₁ - delta).toNat % p)
    (hxr_lt : (x - d₁.toNat) + (d₁ - delta).toNat % p < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let s1 := (d₁ - delta).toNat
  let r := s1 % p
  have hd01_le : d0N ≤ d1N := by dsimp [d0N, d1N]; omega
  have hmX_eq : mX - q0 = d0N + (mX - d1N) := by dsimp [d0N, d1N, q0]; omega
  have hr_lt_p : r < p := Nat.mod_lt s1 hp0
  have hs1_eq : r + (s1 / p) * p = s1 := by
    dsimp [r]
    rw [Nat.add_comm, Nat.mul_comm]
    exact Nat.div_add_mod s1 p
  refine Or.inr (Or.inr ⟨d₀ + (r : Int), fun i hi j hj hrel' => ?_, ?_⟩)
  · have hi_ge : d0N + r ≤ i := by dsimp [d0N] at *; omega
    let j0 : Nat := i - d0N - r
    have hj0_eq : j0 = j := by dsimp [j0, d0N]; omega
    have hj0_r : j0 + r < mX - d1N := by dsimp [j0, d0N, d1N, q0] at hi ⊢; omega
    have hi_ge_d0 : d0N ≤ i := by omega
    have hi_lt_d0Y : i - d0N < mY := by dsimp [d0N, d1N, q0] at hi hrem_s1 ⊢; omega
    have h0 := hd0star.1.2 i (by omega) (i - d0N) hi_lt_d0Y (by dsimp [d0N]; omega)
    have hj0_s1 : j0 + s1 < mY := by dsimp [j0] at hj0_r hrem_s1 ⊢; omega
    have hmul := r5_fmY_mul hfmY_p (s1 / p) (j0 + r) (by rw [Nat.add_assoc, hs1_eq]; exact hj0_s1)
    have hY_jr_j0s1 : Y ⟨j0 + r, by omega⟩ = Y ⟨j0 + s1, hj0_s1⟩ := by
      have hidx : (⟨(j0 + r) + (s1 / p) * p, by rw [Nat.add_assoc, hs1_eq]; exact hj0_s1⟩ : Fin mY) = ⟨j0 + s1, hj0_s1⟩ :=
        Fin.ext (by dsimp; rw [Nat.add_assoc, hs1_eq])
      rw [hidx] at hmul
      exact hmul
    have h1 := hd1star.1.2 (j0 + d1N) (by omega) j0 (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (j0 + d1N) (by omega) (j0 + s1) hj0_s1 (by dsimp [d1N, s1]; omega)
    have hidx_i : (⟨i - d0N, hi_lt_d0Y⟩ : Fin mY) = ⟨j0 + r, by omega⟩ :=
      Fin.ext (by dsimp [j0, d0N]; omega)
    have hidx_j : (⟨j0, by omega⟩ : Fin mY) = ⟨j, hj⟩ := Fin.ext hj0_eq
    have hbp := r4y_blockPair (r4y_blockPair_eqL h1.symm h2)
    rw [← hidx_j]
    dsimp [r5X', r4Y']
    rw [h0, hidx_i, hY_jr_j0s1]
    exact hbp
  · have hir_lt : d0N + ((x - d1N) + r) < mX - q0 := by dsimp [d0N, d1N, q0, r, s1] at *; omega
    refine ⟨d0N + ((x - d1N) + r), hir_lt, x - d1N, by omega, by dsimp [d0N]; omega, ?_⟩
    have h0 := hd0star.1.2 (d0N + ((x - d1N) + r)) (by omega) ((x - d1N) + r)
      (by omega) (by dsimp [d0N]; omega)
    have hxr_s1 : (x - d1N) + (r + (s1 / p) * p) = y := by
      rw [hs1_eq]
      dsimp [d1N, s1]
      omega
    have hmul := r5_fmY_mul hfmY_p (s1 / p) ((x - d1N) + r) (by rw [Nat.add_assoc, hxr_s1]; exact hy)
    have hidx : (⟨((x - d1N) + r) + (s1 / p) * p, by rw [Nat.add_assoc, hxr_s1]; exact hy⟩ : Fin mY) = ⟨y, hy⟩ :=
      Fin.ext (by dsimp; rw [Nat.add_assoc, hxr_s1])
    rw [hidx] at hmul
    have h1 := hd1star.1.2 x hx (x - d1N) (by omega) (by dsimp [d1N]; omega)
    dsimp [r5X', r4Y']
    rw [h0, hmul, ← h1]
    rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

theorem r5_blocks1_Y_of_p_add_s1 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar)
    {d₁ delta : Int} (hd1_nn : 0 ≤ d₁) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hX_st : X ⟨x, hx⟩ = .star) (hY_c : Y ⟨y, hy⟩ = .col c)
    (_hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat < mY)
    {p : Nat} (hp0 : 0 < p) (hfmY_p : FullMatch1 Y p)
    (hyp_lt : y + p < mY) (hshell : mY - 1 - (y + p) ≤ dstar) :
    Blocks1 Y c (p + (d₁ - delta).toNat) := by
  let d1N := d₁.toNat
  let s1 := (d₁ - delta).toNat
  have hdx : dstar ≤ mX - 1 - x := by
    have h := hmin.2 (.inl ⟨x, hx⟩) hX_st
    dsimp [vslotDist2, slotDist] at h
    omega
  have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
  have hmY_sub : mY - (p + s1) ≤ mX - d1N := by
    have hm_eq : mX - d1N = (x - d1N) + (mX - x) := by dsimp [d1N] at hx_ge1 ⊢; omega
    omega
  have hps1_lt : p + s1 < mY := by dsimp [d1N, s1] at *; omega
  refine ⟨by omega, hps1_lt, fun k hk => ?_, x - d1N, by dsimp [d1N, s1] at *; omega, ?_⟩
  · have hkd1 : k + d1N < mX := by dsimp [d1N, s1] at *; omega
    have hks1 : k + s1 < mY := by dsimp [d1N, s1] at *; omega
    have hks1p : (k + s1) + p < mY := by dsimp [d1N, s1] at *; omega
    have h1 := hd1star.1.2 (k + d1N) hkd1 k (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) hkd1 (k + s1) hks1 (by dsimp [d1N, s1]; omega)
    have h3 := hfmY_p (k + s1) hks1p
    have hidx : (⟨(k + s1) + p, hks1p⟩ : Fin mY) = ⟨k + (p + s1), hk⟩ :=
      Fin.ext (by dsimp [s1]; omega)
    rw [hidx] at h3
    exact r4y_blockPair_eqL h1.symm (r4y_blockPair_eqR h3.symm h2)
  · have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h3 := hfmY_p y hyp_lt
    have hidx : (⟨y + p, hyp_lt⟩ : Fin mY) = ⟨(x - d1N) + (p + s1), by dsimp [d1N, s1] at *; omega⟩ :=
      Fin.ext (by dsimp [d1N, s1]; omega)
    rw [hidx] at h3
    rw [← h1, ← h3, hX_st, hY_c]
    exact Or.inl ⟨rfl, rfl⟩

theorem r5_blocks1_X_add_px {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} {s : Nat} (hbx : Blocks1 X c s)
    (hs_lt : s < d₁.toNat)
    {j : Nat} (hj : j + s < mX) (hj_lt0 : j < d₀.toNat) (hjs_ge1 : d₁.toNat ≤ j + s)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star))
    {px : Nat} (hpx_gt : d₁.toNat < px) (hfmX : FullMatch1 X px) (hjpx : j + px < mX) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let d_new : Int := d₀ + ((px : Int) - (s : Int))
  have hd01_le : d0N ≤ d1N := by dsimp [d0N, d1N]; omega
  refine Or.inr (Or.inr ⟨d_new, fun i hi k hk hrel => ?_, ?_⟩)
  · have hi_ge0 : d0N ≤ i := by dsimp [d_new, d0N, d1N] at *; omega
    have hi_ltX : i < mX := by omega
    have hid0_ltY : i - d0N < mY := by dsimp [d0N, d1N, q0] at hi ⊢; omega
    have h0 := hd0star.1.2 i hi_ltX (i - d0N) hid0_ltY (by dsimp [d0N]; omega)
    have hkd1_lt : k + d1N < mX := by dsimp [d_new, d0N, d1N, q0] at hi ⊢; omega
    have hkpx_lt : k + d1N + (px - s) < mX := by dsimp [d_new, d0N, d1N, q0] at hi ⊢; omega
    have h1 := hd1star.1.2 (k + d1N) hkd1_lt k hk (by dsimp [d1N]; omega)
    have h2 := hd1star.1.2 (k + d1N + (px - s)) hkpx_lt (i - d0N) hid0_ltY (by dsimp [d_new, d0N, d1N]; omega)
    have hpx_eq := hfmX (k + d1N - s) (by dsimp [d1N] at hkpx_lt ⊢; omega)
    have hidx : (⟨(k + d1N - s) + px, by dsimp [d1N] at hkpx_lt ⊢; omega⟩ : Fin mX) =
        ⟨k + d1N + (px - s), hkpx_lt⟩ := Fin.ext (by dsimp [d1N] at *; omega)
    rw [hidx] at hpx_eq
    have hb := hbx.2.2.1 (k + d1N - s) (by dsimp [d1N] at hkd1_lt ⊢; omega)
    have hidx_s : (⟨(k + d1N - s) + s, by dsimp [d1N] at hkd1_lt ⊢; omega⟩ : Fin mX) = ⟨k + d1N, hkd1_lt⟩ :=
      Fin.ext (by dsimp [d1N] at *; omega)
    rw [hidx_s] at hb
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL (h0.trans (h2.symm.trans hpx_eq.symm)) (r4y_blockPair_eqR h1.symm hb)
  · let i_w := d0N + (j + px - d1N)
    let k_w := j + s - d1N
    have hi_w : i_w < mX - q0 := by dsimp [i_w, d0N, d1N, q0]; omega
    have hk_w : k_w < mY := by
      rcases hd1star with ⟨_, i₁, j₁, hij, _, _⟩
      have := i₁.isLt; have := j₁.isLt
      dsimp [k_w, d1N]; omega
    refine ⟨i_w, hi_w, k_w, hk_w, by dsimp [i_w, k_w, d_new, d0N, d1N]; omega, ?_⟩
    have h0 := hd0star.1.2 i_w (by dsimp [q0, d1N] at hi_w ⊢; omega) (j + px - d1N)
      (by dsimp [i_w, d0N] at hi_w hk_w ⊢; omega) (by dsimp [i_w, d0N]; omega)
    have h1 := hd1star.1.2 (j + px) hjpx (j + px - d1N)
      (by dsimp [i_w, d0N] at hi_w hk_w ⊢; omega) (by dsimp [d1N]; omega)
    have h2 := hd1star.1.2 (j + s) hj k_w hk_w (by dsimp [k_w, d1N]; omega)
    have hpx_eq := hfmX j hjpx
    dsimp [r5X', r4Y']
    rw [h0, ← h1, ← hpx_eq, ← h2]
    exact hw

theorem r5_no_fmc_between {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ dp' : Int} (_hd0_0 : 0 ≤ d₀) (_hd1_M : (mX : Int) - mY < d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hstarY : ∃ j, Y j = .star)
    {x : Nat} (hx : x < mX) (hx_ge1 : d₁.toNat ≤ x) (hX_st : X ⟨x, hx⟩ = .star)
    (hfc : FullMatchCross X Y dp') (hgt : d₀ < dp') (hlt : dp' < d₁) : False := by
  by_cases hlt_mY : (x : Int) - dp' < mY
  · let y' := ((x : Int) - dp').toNat
    have hy'_lt : y' < mY := by dsimp [y']; omega
    have hrel' : (x : Int) - dp' = (y' : Int) := by dsimp [y']; omega
    refine hno_bet dp' hgt hlt ⟨hfc, ⟨x, hx⟩, ⟨y', hy'_lt⟩, by dsimp; rw [← hrel']; omega, hX_st, ?_⟩
    have := hfc.2 x hx y' hy'_lt hrel'
    rw [← this, hX_st]
  · rcases hstarY with ⟨j, hj⟩
    have hj_lt := j.isLt
    let i' := (dp' + (j.val : Int)).toNat
    have hi'_lt : i' < mX := by dsimp [i']; omega
    have hrel' : (i' : Int) - dp' = (j.val : Int) := by dsimp [i']; omega
    refine hno_bet dp' hgt hlt ⟨hfc, ⟨i', hi'_lt⟩, j, by dsimp; rw [← hrel']; omega, ?_, hj⟩
    have := hfc.2 i' hi'_lt j.val hj_lt hrel'
    exact this.trans hj

theorem r5_fmc_nonneg_lt_d0_to_fmY {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ dp dp' : Int} (hd01 : d₀ ≤ (mX : Int) - mY)
    (_hdp_nn : 0 ≤ dp) (hdp'_lt : dp' < d₀) (hle : dp ≤ dp')
    (hfc : FullMatchCross X Y dp) (hfc' : FullMatchCross X Y dp') :
    FullMatch1 Y (dp' - dp).toNat := by
  intro k hk
  let p := (dp' - dp).toNat
  have hkp : k + p < mY := hk
  have hi_lt : dp'.toNat + k < mX := by dsimp [p] at hkp ⊢; omega
  have h1 := hfc'.2 (dp'.toNat + k) hi_lt k (by omega) (by omega)
  have h2 := hfc.2 (dp'.toNat + k) hi_lt (k + p) hkp (by dsimp [p]; omega)
  exact h1.symm.trans h2

theorem r5_fmc_nonneg_neg_to_fmY {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ dp dp' : Int} (hd01 : d₀ ≤ (mX : Int) - mY)
    (hdp_nn : 0 ≤ dp) (hdp_lt : dp < d₀) (hdp'_neg : dp' < 0)
    (hfc : FullMatchCross X Y dp) (hfc' : FullMatchCross X Y dp') :
    FullMatch1 Y (dp - dp').toNat := by
  intro k hk
  let p := (dp - dp').toNat
  have hkp : k + p < mY := hk
  have hi_lt : dp.toNat + k < mX := by dsimp [p] at hkp ⊢; omega
  have h1 := hfc.2 (dp.toNat + k) hi_lt k (by omega) (by omega)
  have h2 := hfc'.2 (dp.toNat + k) hi_lt (k + p) hkp (by dsimp [p]; omega)
  exact h1.symm.trans h2

theorem r5_blocks1_Y_of_p_add_s1_gen {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₁ delta : Int} (hd1_nn : 0 ≤ d₁) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    {p : Nat} (hp0 : 0 < p) (hfmY_p : FullMatch1 Y p)
    (hyp_lt : y + p < mY) (hmY_sub : mY ≤ (mX - d₁.toNat) + p + (d₁ - delta).toNat) :
    Blocks1 Y c (p + (d₁ - delta).toNat) := by
  let d1N := d₁.toNat
  let s1 := (d₁ - delta).toNat
  have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
  have hps1_lt : p + s1 < mY := by dsimp [d1N, s1] at *; omega
  refine ⟨by omega, hps1_lt, fun k hk => ?_, x - d1N, by dsimp [d1N, s1] at *; omega, ?_⟩
  · have hkd1 : k + d1N < mX := by dsimp [d1N, s1] at *; omega
    have hks1 : k + s1 < mY := by dsimp [d1N, s1] at *; omega
    have hks1p : (k + s1) + p < mY := by dsimp [d1N, s1] at *; omega
    have h1 := hd1star.1.2 (k + d1N) hkd1 k (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) hkd1 (k + s1) hks1 (by dsimp [d1N, s1]; omega)
    have h3 := hfmY_p (k + s1) hks1p
    have hidx : (⟨(k + s1) + p, hks1p⟩ : Fin mY) = ⟨k + (p + s1), hk⟩ :=
      Fin.ext (by dsimp [s1]; omega)
    rw [hidx] at h3
    exact r4y_blockPair_eqL h1.symm (r4y_blockPair_eqR h3.symm h2)
  · have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h3 := hfmY_p y hyp_lt
    have hidx : (⟨y + p, hyp_lt⟩ : Fin mY) = ⟨(x - d1N) + (p + s1), by dsimp [d1N, s1] at *; omega⟩ :=
      Fin.ext (by dsimp [d1N, s1]; omega)
    rw [hidx] at h3
    rw [← h1, ← h3]
    exact hw

theorem r5_blocksCross_of_yp_mod_lt_rem {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    {p Q : Nat} (hp0 : 0 < p) (hQ0 : 0 < Q) (hfmY_p : FullMatch1 Y p) (hfmY_Q : FullMatch1 Y Q)
    (hyp_lt : y + p < mY) (hQ_le : Q ≤ y + p) (hlt_rem : y + p - Q < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  let s1 := (d₁ - delta).toNat
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
  by_cases hmY_sub : mY ≤ rem + p + s1
  · exact Or.inr (Or.inl ⟨p + s1, r5_blocks1_Y_of_p_add_s1_gen (by omega) hd1star hbc hd_lt hx hy
      hx_ge1 hrel hw hp0 hfmY_p hyp_lt hmY_sub⟩)
  · have hmY_gt : rem + p + s1 < mY := by omega
    by_cases hQ_eq : Q = p + s1
    · exfalso
      have hx_eq := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
      have h_eq : (x - d1N) + Q = y + p := by dsimp [d1N, s1] at *; omega
      have hQp := hfmY_Q (x - d1N) (by omega)
      have hidx : (⟨(x - d1N) + Q, by omega⟩ : Fin mY) = ⟨y + p, hyp_lt⟩ := Fin.ext h_eq
      rw [hidx, ← hfmY_p y hyp_lt] at hQp
      rw [hx_eq, hQp] at hw
      rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases ha.symm.trans hb
    · by_cases hQ_gt : p + s1 < Q
      · let r := Q - (p + s1)
        have hr0 : 0 < r := by dsimp [r]; omega
        have hr_le : r ≤ x - d1N := by dsimp [r, s1, d1N] at *; omega
        have hx_rem : x - d1N < rem := by dsimp [rem, d1N] at *; omega
        refine Or.inr (Or.inr ⟨d₀ + r, fun i hi k hk hrel' => ?_, ?_⟩)
        · have hi_ge0 : d0N ≤ i := by dsimp [d0N, r] at hrel' ⊢; omega
          let k' := i - d0N
          have hk' : k' < rem := by dsimp [k', rem, d0N] at *; omega
          have hk's1 : k' + s1 < mY := by dsimp [k', rem, s1] at *; omega
          have hk's1p : k' + s1 + p < mY := by dsimp [k', rem, s1] at *; omega
          have hk_add : k + Q = k' + s1 + p := by dsimp [k', d0N, r] at hrel' ⊢; omega
          have h0 := hd0star.1.2 i (by omega) k' (by omega) (by dsimp [k', d0N]; omega)
          have h1 := hd1star.1.2 (k' + d1N) (by dsimp [rem, d1N] at hk'; omega) k'
            (by omega) (by dsimp [d1N]; omega)
          have h2 := hbc.1 (k' + d1N) (by dsimp [rem, d1N] at hk'; omega) (k' + s1) hk's1
            (by dsimp [d1N, s1]; omega)
          have h3 := hfmY_p (k' + s1) hk's1p
          have h4 := hfmY_Q k (by omega)
          have hidxQ : (⟨k + Q, by omega⟩ : Fin mY) = ⟨k' + s1 + p, hk's1p⟩ := Fin.ext hk_add
          rw [hidxQ] at h4
          have hidxX : (r5X' q0 X) ⟨i, hi⟩ = X ⟨k' + d1N, by dsimp [rem, d1N] at hk'; omega⟩ := by
            dsimp [r5X', r4Y']
            exact h0.trans h1.symm
          rw [hidxX]
          rw [h3, ← h4] at h2
          exact h2
        · refine ⟨d0N + (x - d1N), by dsimp [rem, d1N] at *; omega,
            (x - d1N) - r, by dsimp [rem, d1N] at *; omega, by dsimp [d0N, r]; omega, ?_⟩
          have h_eq : ((x - d1N) - r) + Q = y + p := by dsimp [r, s1, d1N] at *; omega
          have h0 := hd0star.1.2 (d0N + (x - d1N)) (by dsimp [rem, d1N] at *; omega) (x - d1N)
            (by omega) (by dsimp [d0N]; omega)
          have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
          have h3 := hfmY_p y hyp_lt
          have h4 := hfmY_Q ((x - d1N) - r) (by omega)
          have hidxQ : (⟨((x - d1N) - r) + Q, by omega⟩ : Fin mY) = ⟨y + p, hyp_lt⟩ :=
            Fin.ext h_eq
          rw [hidxQ] at h4
          have hidxX : (r5X' q0 X) ⟨d0N + (x - d1N), by omega⟩ = X ⟨x, hx⟩ := by
            dsimp [r5X', r4Y']
            exact h0.trans h1.symm
          rw [hidxX, h4, ← h3]
          exact hw
      · let r := p + s1 - Q
        have hr0 : 0 < r := by dsimp [r]; omega
        have hx_r : (x - d1N) + r < rem := by dsimp [r, rem, s1, d1N] at *; omega
        have hremQ : rem + Q < mY := by dsimp [r, rem, s1] at *; omega
        refine Or.inr (Or.inr ⟨d₀ + r, fun i hi k hk hrel' => ?_, ?_⟩)
        · have hi_ge0 : d0N ≤ i := by dsimp [d0N, r] at hrel' ⊢; omega
          let k' := i - d0N
          have hk' : k' < rem := by dsimp [k', rem, d0N] at *; omega
          have hk_lt : k < rem := by dsimp [k', d0N, r] at hrel' hk' ⊢; omega
          have hks1 : k + s1 < mY := by omega
          have hks1p : k + s1 + p < mY := by dsimp [r, rem] at *; omega
          have h0 := hd0star.1.2 i (by omega) k' (by omega) (by dsimp [k', d0N]; omega)
          have h2 := hbc.1 (k + d1N) (by dsimp [rem, d1N] at *; omega) (k + s1) hks1
            (by dsimp [d1N, s1]; omega)
          have h1k := hd1star.1.2 (k + d1N) (by dsimp [rem, d1N] at *; omega) k
            (by omega) (by dsimp [d1N]; omega)
          have h3 := hfmY_p (k + s1) hks1p
          have h4 := hfmY_Q k' (by omega)
          have hidxQ : (⟨k' + Q, by omega⟩ : Fin mY) = ⟨k + s1 + p, hks1p⟩ :=
            Fin.ext (by dsimp [k', d0N, r] at hrel' ⊢; omega)
          rw [hidxQ] at h4
          have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k', by omega⟩ := by
            dsimp [r5X', r4Y']
            exact h0
          rw [hidxX, h4, ← h3]
          rw [h1k] at h2
          refine ⟨h2.2.1, h2.1, ?_⟩
          rcases h2.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨hb, ha⟩)
          · exact Or.inr (Or.inl ⟨hb, ha⟩)
        · refine ⟨d0N + ((x - d1N) + r), by omega,
            x - d1N, by dsimp [rem, d1N] at *; omega, by dsimp [d0N]; omega, ?_⟩
          have h_eq : ((x - d1N) + r) + Q = y + p := by dsimp [r, s1, d1N] at *; omega
          have h0 := hd0star.1.2 (d0N + ((x - d1N) + r)) (by omega) ((x - d1N) + r)
            (by omega) (by dsimp [d0N]; omega)
          have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
          have h3 := hfmY_p y hyp_lt
          have h4 := hfmY_Q ((x - d1N) + r) (by omega)
          have hidxQ : (⟨((x - d1N) + r) + Q, by omega⟩ : Fin mY) = ⟨y + p, hyp_lt⟩ :=
            Fin.ext h_eq
          rw [hidxQ] at h4
          have hidxX : (r5X' q0 X) ⟨d0N + ((x - d1N) + r), by omega⟩ = Y ⟨(x - d1N) + r, by omega⟩ := by
            dsimp [r5X', r4Y']
            exact h0
          rw [hidxX, h4, ← h3, ← h1]
          rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr ⟨hb, ha⟩
          · exact Or.inl ⟨hb, ha⟩

theorem r5_blocksCross_of_neg_dp_add_px {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta dp : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat < mY)
    (hfc : FullMatchCross X Y dp) (hdp_gt : -((d₁ - delta).toNat : Int) < dp) (_hdp_neg : dp < 0)
    (hy_dp_nn : 0 ≤ (y : Int) + dp)
    {px : Nat} (hpx_gt : d₁.toNat < px) (hfmX : FullMatch1 X px)
    (hpx_lt : (y : Int) + dp + (px : Int) < mX) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  let s1 := (d₁ - delta).toNat
  let r := px - d1N
  let i0 := ((y : Int) + dp).toNat
  let t := (s1 : Int) + dp + r
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  have ht_pos : 0 < t := by dsimp [t, r, s1]; omega
  have htN_pos : 0 < t.toNat := by omega
  have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
  have hi0_eq : i0 = (x - d1N) + (s1 + dp).toNat := by dsimp [i0, s1] at *; omega
  have htN_eq : t.toNat = (i0 + r) - (x - d1N) := by dsimp [t, r, i0, s1] at *; omega
  have hir_lt : i0 + r < rem := by dsimp [i0, r, rem, d1N] at *; omega
  refine Or.inr (Or.inr ⟨d₀ + t, fun i hi k hk hrel' => ?_, ?_⟩)
  · have hi_ge0 : d0N ≤ i := by dsimp [d0N] at hrel' ⊢; omega
    let k_i := i - d0N
    have hk_i : k_i < rem := by dsimp [k_i, rem, d0N] at *; omega
    have hki_eq : k_i = k + t.toNat := by dsimp [k_i, d0N] at hrel' ⊢; omega
    have hk_rem : k < rem := by omega
    have hks1 : k + s1 < mY := by dsimp [rem, d1N, s1] at hrem_s1 ⊢; omega
    let i_mid := (k : Int) + (s1 : Int) + dp
    have him_nn : 0 ≤ i_mid := by dsimp [i_mid, t, r] at ht_pos ⊢; omega
    have him_px : i_mid.toNat + px < mX := by
      dsimp [i_mid, r, rem, d1N, t] at *; omega
    have h0 := hd0star.1.2 i (by omega) k_i (by omega) (by dsimp [k_i, d0N]; omega)
    have h1 := hd1star.1.2 (k + d1N) (by dsimp [rem, d1N] at *; omega) k
      (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) (by dsimp [rem, d1N] at *; omega) (k + s1) hks1
      (by dsimp [d1N, s1]; omega)
    have h3 := hfc.2 i_mid.toNat (by omega) (k + s1) hks1 (by dsimp [i_mid]; omega)
    have h4 := hfmX i_mid.toNat him_px
    have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k_i, by omega⟩ := by
      dsimp [r5X', r4Y']
      exact h0
    have hidx_mid : (⟨i_mid.toNat + px, him_px⟩ : Fin mX) = ⟨k_i + d1N, by dsimp [rem, d1N] at hk_i; omega⟩ :=
      Fin.ext (by dsimp [i_mid, r, t, d1N] at ht_pos hki_eq him_nn ⊢; omega)
    rw [hidx_mid] at h4
    have h1k := hd1star.1.2 (k_i + d1N) (by dsimp [rem, d1N] at hk_i; omega) k_i
      (by omega) (by dsimp [d1N]; omega)
    rw [hidxX, ← h1k, ← h4, h3]
    rw [h1] at h2
    refine ⟨h2.2.1, h2.1, ?_⟩
    rcases h2.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · refine ⟨d0N + (i0 + r), by omega,
      x - d1N, by dsimp [rem, d1N] at *; omega, by dsimp [d0N] at *; omega, ?_⟩
    have h0 := hd0star.1.2 (d0N + (i0 + r)) (by omega) (i0 + r) (by omega) (by dsimp [d0N]; omega)
    have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h3 := hfc.2 i0 (by dsimp [i0, rem, d1N, r] at *; omega) y hy (by dsimp [i0]; omega)
    have h4 := hfmX i0 (by dsimp [i0, rem, d1N, r] at *; omega)
    have h1r := hd1star.1.2 ((i0 + r) + d1N) (by dsimp [rem, d1N] at *; omega) (i0 + r)
      (by omega) (by dsimp [d1N]; omega)
    have hidxX : (r5X' q0 X) ⟨d0N + (i0 + r), by omega⟩ = Y ⟨i0 + r, by omega⟩ := by
      dsimp [r5X', r4Y']
      exact h0
    have hidx_px : (⟨i0 + px, by dsimp [i0, rem, d1N, r] at *; omega⟩ : Fin mX) =
        ⟨(i0 + r) + d1N, by dsimp [rem, d1N] at *; omega⟩ :=
      Fin.ext (by dsimp [r, d1N] at *; omega)
    rw [hidx_px] at h4
    rw [hidxX, ← h1r, ← h4, h3, ← h1]
    rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

end WordOverlapProofs.Pair
