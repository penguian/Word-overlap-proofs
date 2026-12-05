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
    (_hdp_nn : 0 ≤ dp) (hdp'_lt : dp' ≤ d₀) (hle : dp ≤ dp')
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
    (hdp_nn : 0 ≤ dp) (hdp_lt : dp ≤ d₀) (hdp'_neg : dp' < 0)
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

theorem r5_blocksCross_d0_plus_d_sub_a_lt_b {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta dp dp2 : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat < mY)
    (hfc : FullMatchCross X Y dp) (hdp_neg : dp < 0) (hdp_gt : -((d₁ - delta).toNat : Int) < dp)
    (hfc2 : FullMatchCross X Y dp2) (hdp2_neg : dp2 < 0) (hdp2_gt : dp < dp2)
    (hj2_lt : y - ((-dp).toNat - (-dp2).toNat) < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  let s1 := (d₁ - delta).toNat
  let a := (-dp).toNat
  let b := (-dp2).toNat
  let p := a - b
  let d := s1 - p
  have hp_pos : 0 < p := by dsimp [p, a, b]; omega
  have hb_lt_d : b < d := by dsimp [d, s1, p, a, b] at *; omega
  have hd_pos : 0 < d := by omega
  have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
  have hd_lt_rem : d < rem := by dsimp [d, s1, p, rem, d1N] at *; omega
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  refine Or.inr (Or.inr ⟨d₀ + d, fun i hi k hk hrel' => ?_, ?_⟩)
  · have hi_ge0 : d0N ≤ i := by dsimp [d0N] at hrel' ⊢; omega
    let k_i := i - d0N
    have hk_i : k_i < rem := by dsimp [k_i, rem, d0N] at *; omega
    have hki_eq : k_i = k + d := by dsimp [k_i, d0N] at hrel' ⊢; omega
    have hkd : k + d < rem := by omega
    have hkd_sub : k + d - b < mX := by dsimp [rem, d1N] at hkd; omega
    have hks1 : k + s1 < mY := by dsimp [rem, d1N, s1] at hrem_s1 hkd ⊢; omega
    have h0 := hd0star.1.2 i (by omega) k_i (by omega) (by dsimp [k_i, d0N]; omega)
    have h1 := hd1star.1.2 (k + d1N) (by dsimp [rem, d1N] at hkd; omega) k
      (by dsimp [rem, d1N] at hkd; omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) (by dsimp [rem, d1N] at hkd; omega) (k + s1) hks1
      (by dsimp [d1N, s1]; omega)
    have h3 := hfc2.2 (k + d - b) hkd_sub (k + d) (by dsimp [rem, d1N] at hkd hrem_s1; omega)
      (by dsimp [b]; omega)
    have h4 := hfc.2 (k + d - b) hkd_sub (k + s1) hks1 (by dsimp [a, p, d]; omega)
    have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k_i, by omega⟩ := by
      dsimp [r5X', r4Y']
      exact h0
    have hidx_ki : (⟨k_i, by omega⟩ : Fin mY) = ⟨k + d, by dsimp [rem, d1N] at hkd hrem_s1; omega⟩ :=
      Fin.ext hki_eq
    rw [hidxX, hidx_ki, ← h3, h4, ← h1]
    refine ⟨h2.2.1, h2.1, ?_⟩
    rcases h2.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · let j2 := y - p
    have hj2_eq : j2 = (x - d1N) + d := by dsimp [j2, d, p]; omega
    have hj2_b : b ≤ j2 := by dsimp [j2, p, a, b]; omega
    have hj2_sub_mX : j2 - b < mX := by dsimp [j2, p, a, b]; omega
    refine ⟨d0N + j2, by omega, x - d1N, by dsimp [rem, d1N] at *; omega,
      by dsimp [d0N] at *; omega, ?_⟩
    have h0 := hd0star.1.2 (d0N + j2) (by omega) j2 (by dsimp [rem, d1N] at *; omega)
      (by dsimp [d0N]; omega)
    have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h3 := hfc2.2 (j2 - b) hj2_sub_mX j2 (by dsimp [rem, d1N] at *; omega) (by dsimp [b]; omega)
    have h4 := hfc.2 (j2 - b) hj2_sub_mX y hy (by dsimp [j2, a, p]; omega)
    have hidxX : (r5X' q0 X) ⟨d0N + j2, by omega⟩ = Y ⟨j2, by dsimp [rem, d1N] at *; omega⟩ := by
      dsimp [r5X', r4Y']
      exact h0
    rw [hidxX, ← h3, h4, ← h1]
    rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

theorem r5_blocks1_Y_of_neg_dp_sub_add_s1 {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta dp dp2 : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (_hd1_M : (mX : Int) - mY < d₁)
    (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat < mY)
    (hfc : FullMatchCross X Y dp) (hdp_neg : dp < 0) (hdp_gt : -((d₁ - delta).toNat : Int) < dp)
    (hfc2 : FullMatchCross X Y dp2) (hdp2_lt : dp2 < dp)
    (hmY_le : mY ≤ (mX - d₁.toNat) + ((-dp2).toNat - (-dp).toNat) + (d₁ - delta).toNat)
    (hy_ba_lt : y + ((-dp2).toNat - (-dp).toNat) < mY) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d1N := d₁.toNat
  let rem := mX - d1N
  let s1 := (d₁ - delta).toNat
  let a := (-dp).toNat
  let b := (-dp2).toNat
  let sh := (b - a) + s1
  have ha_lt_s1 : a < s1 := by dsimp [a, s1]; omega
  have ha_lt_b : a < b := by dsimp [a, b]; omega
  have hsh_pos : 0 < sh := by dsimp [sh]; omega
  have hsh_lt : sh < mY := by
    have hy_ge : s1 ≤ y := by dsimp [s1] at hx_ge1 ⊢; omega
    dsimp [sh]; omega
  refine Or.inr (Or.inl ⟨sh, hsh_pos, hsh_lt, fun k hk => ?_, ?_⟩)
  · have hk_rem : k < rem := by dsimp [sh, rem, d1N, s1, a, b] at hk hmY_le ⊢; omega
    have hks1 : k + s1 < mY := by omega
    have hks1_sub_mX : k + s1 - a < mX := by
      have : mY ≤ mX := by omega
      omega
    have h1 := hd1star.1.2 (k + d1N) (by dsimp [rem, d1N] at hk_rem; omega) k
      (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) (by dsimp [rem, d1N] at hk_rem; omega) (k + s1) hks1
      (by dsimp [d1N, s1]; omega)
    have h3 := hfc.2 (k + s1 - a) hks1_sub_mX (k + s1) hks1 (by dsimp [a]; omega)
    have h4 := hfc2.2 (k + s1 - a) hks1_sub_mX (k + sh) hk (by dsimp [sh, a, b]; omega)
    rw [← h4, h3, ← h1]
    refine ⟨h2.1, h2.2.1, ?_⟩
    exact h2.2.2
  · have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
    have hy_sub_mX : y - a < mX := by
      have : mY ≤ mX := by omega
      omega
    have hxs_sh : (x - d1N) + sh < mY := by dsimp [sh]; omega
    have hidx : (⟨(x - d1N) + sh, hxs_sh⟩ : Fin mY) = ⟨y + (b - a), hy_ba_lt⟩ :=
      Fin.ext (by dsimp [sh]; omega)
    have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h3 := hfc.2 (y - a) hy_sub_mX y hy (by dsimp [a]; omega)
    have h4 := hfc2.2 (y - a) hy_sub_mX (y + (b - a)) hy_ba_lt (by dsimp [a, b]; omega)
    refine ⟨x - d1N, hxs_sh, ?_⟩
    rw [hidx, ← h4, h3, ← h1]
    exact hw

private theorem r5_find_adj_diff {m q : Nat} {W : PWord m q} {k : Nat} (hk : k ≤ m)
    {j₁ j₂ : Nat} (hj1 : j₁ < k) (hj2 : j₂ < k) (hdiff : W ⟨j₁, by omega⟩ ≠ W ⟨j₂, by omega⟩) :
    ∃ i : Nat, ∃ hi : i + 1 < k, W ⟨i, by omega⟩ ≠ W ⟨i + 1, by omega⟩ :=
  Classical.byContradiction fun hnone => by
  have hconst : ∀ i (hi : i < k) (h0 : 0 < k), W ⟨i, by omega⟩ = W ⟨0, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _ _; rfl
    | succ i ih =>
      intro hi h0
      have hadj : W ⟨i, by omega⟩ = W ⟨i + 1, by omega⟩ :=
        Classical.byContradiction fun hne => hnone ⟨i, hi, hne⟩
      rw [← hadj]
      exact ih (by omega) h0
  have h0 : 0 < k := by omega
  apply hdiff
  rw [hconst j₁ hj1 h0, hconst j₂ hj2 h0]

theorem r5_blocksCross_of_all_c_star_rem {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) {c : Fin q}
    (hall : ∀ k (hk : k < mX - d₁.toNat), Y ⟨k, by omega⟩ = .star ∨ Y ⟨k, by omega⟩ = .col c)
    {j₁ j₂ : Nat} (hj1 : j₁ < mX - d₁.toNat) (hj2 : j₂ < mX - d₁.toNat)
    (hdiff : Y ⟨j₁, by omega⟩ ≠ Y ⟨j₂, by omega⟩) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  have hrem_le : rem ≤ mY := by dsimp [rem, d1N]; omega
  obtain ⟨k0, hk0, hne⟩ := r5_find_adj_diff (W := Y) hrem_le hj1 hj2 hdiff
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  refine Or.inr (Or.inr ⟨d₀ + 1, fun i hi k hk hrel => ?_, ?_⟩)
  · have hi_ge0 : d0N ≤ i := by dsimp [d0N] at hrel ⊢; omega
    let k_i := i - d0N
    have hk_i : k_i < rem := by dsimp [k_i, rem, d0N] at *; omega
    have hki_eq : k_i = k + 1 := by dsimp [k_i, d0N] at hrel ⊢; omega
    have hk_rem : k < rem := by omega
    have h0 := hd0star.1.2 i (by omega) k_i (by omega) (by dsimp [k_i, d0N]; omega)
    have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k_i, by omega⟩ := by
      dsimp [r5X', r4Y']
      exact h0
    rw [hidxX]
    have ha := hall k_i hk_i
    have hb := hall k hk_rem
    refine ⟨?_, ?_, ?_⟩
    · rcases ha with h | h <;> simp [h]
    · rcases hb with h | h <;> simp [h]
    · rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (by rw [ha, hb])
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inr ⟨ha, hb⟩)
      · exact Or.inl (by rw [ha, hb])
  · refine ⟨d0N + (k0 + 1), by omega, k0, by omega, by dsimp [d0N]; omega, ?_⟩
    have h0 := hd0star.1.2 (d0N + (k0 + 1)) (by omega) (k0 + 1) (by omega) (by dsimp [d0N]; omega)
    have hidxX : (r5X' q0 X) ⟨d0N + (k0 + 1), by omega⟩ = Y ⟨k0 + 1, by omega⟩ := by
      dsimp [r5X', r4Y']
      exact h0
    rw [hidxX]
    rcases hall (k0 + 1) hk0 with ha | ha <;> rcases hall k0 (by omega) with hb | hb
    · exact absurd (by rw [hb, ha]) hne
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (by rw [hb, ha]) hne

theorem r5_fmY_of_two_neg_fmc {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ dp1 dp2 : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY)
    (hd0star : StarCrossShift X Y d₀)
    (hfc1 : FullMatchCross X Y dp1) (hdp1_neg : dp1 < 0)
    (hfc2 : FullMatchCross X Y dp2) (hdp2_lt : dp2 < dp1)
    (hbnd : d₀.toNat + (-dp1).toNat + (-dp2).toNat ≤ mY) :
    FullMatch1 Y ((-dp2).toNat - (-dp1).toNat) := by
  let d0N := d₀.toNat
  let a := (-dp1).toNat
  let b := (-dp2).toNat
  let p := b - a
  intro k hk
  have hmY_le : mY ≤ mX := by omega
  by_cases hka : a ≤ k
  · have hk_sub_mX : k - a < mX := by omega
    have h1 := hfc1.2 (k - a) hk_sub_mX k (by omega) (by dsimp [a]; omega)
    have h2 := hfc2.2 (k - a) hk_sub_mX (k + p) hk (by dsimp [p, a, b]; omega)
    rw [← h1, h2]
  · have hka' : k < a := by omega
    have hd0k_b : d0N + k + b < mY := by dsimp [d0N, a, b] at hbnd hka' ⊢; omega
    have hd0k_mX : d0N + k < mX := by omega
    have hd0kp_mX : d0N + k + p < mX := by omega
    have h0a := hd0star.1.2 (d0N + k) hd0k_mX k (by omega) (by dsimp [d0N]; omega)
    have h0b := hd0star.1.2 (d0N + k + p) hd0kp_mX (k + p) hk (by dsimp [d0N]; omega)
    have h2 := hfc2.2 (d0N + k) hd0k_mX (d0N + k + b) hd0k_b (by dsimp [b]; omega)
    have h1 := hfc1.2 (d0N + k + p) hd0kp_mX (d0N + k + b) hd0k_b (by dsimp [p, a, b]; omega)
    rw [← h0a, h2, ← h1, h0b]

theorem r5_blocks1_Y_of_neg_fmc_add_p {mX mY q s j p : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ dp : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (_hd1_M : (mX : Int) - mY < d₁)
    (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hb1 : Blocks1 X c s) (hs_lt : s < d₁.toNat)
    (hj_lt0 : j < d₀.toNat) (hjs_ge1 : d₁.toNat ≤ j + s) (hjs_lt : j + s < mX)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hjs_lt⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hjs_lt⟩ = .star))
    (hfc : FullMatchCross X Y dp) (hdp_neg : dp < 0)
    (hfmY : FullMatch1 Y p) (hp_pos : 0 < p)
    (hjap_lt : j + (-dp).toNat + p < mY)
    (hmY_le : mY ≤ (mX - d₁.toNat) + p + (d₁.toNat + (-dp).toNat - s)) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let rem := mX - d1N
  let a := (-dp).toNat
  let sh := p + (d1N + a - s)
  have hmY_le_mX : mY ≤ mX := by omega
  have hsh_pos : 0 < sh := by dsimp [sh]; omega
  have hsh_lt : sh < mY := by dsimp [sh, d1N, a] at *; omega
  refine Or.inr (Or.inl ⟨sh, hsh_pos, hsh_lt, fun k hk => ?_, ?_⟩)
  · have hk_rem : k < rem := by dsimp [sh, rem, d1N, a] at hk hmY_le ⊢; omega
    have hkd1 : k + d1N < mX := by dsimp [rem, d1N] at hk_rem; omega
    have hk_sub : k + d1N - s < mX := by dsimp [d1N] at *; omega
    have hka_lt : k + d1N - s + a < mY := by dsimp [sh, d1N, a] at hk hs_lt hp_pos ⊢; omega
    have h0 := hd1star.1.2 (k + d1N) hkd1 k (by omega) (by dsimp [d1N]; omega)
    have h1 := hb1.2.2.1 (k + d1N - s) (by dsimp [d1N] at hs_lt hkd1 ⊢; omega)
    have hidx_s : (⟨(k + d1N - s) + s, by dsimp [d1N] at hs_lt hkd1 ⊢; omega⟩ : Fin mX) = ⟨k + d1N, hkd1⟩ :=
      Fin.ext (by dsimp [d1N] at hs_lt ⊢; omega)
    rw [hidx_s] at h1
    have h2 := hfc.2 (k + d1N - s) hk_sub (k + d1N - s + a) hka_lt (by dsimp [a]; omega)
    have h3 := hfmY (k + d1N - s + a) (by dsimp [sh, d1N, a] at hk hs_lt ⊢; omega)
    have hidx_sh : (⟨(k + d1N - s + a) + p, by dsimp [sh, d1N, a] at hk hs_lt ⊢; omega⟩ : Fin mY) = ⟨k + sh, hk⟩ :=
      Fin.ext (by dsimp [sh, d1N, a] at hs_lt ⊢; omega)
    rw [hidx_sh] at h3
    rw [h0, h2, h3] at h1
    refine ⟨h1.2.1, h1.1, ?_⟩
    rcases h1.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · let k0 := j + s - d1N
    have hk0_sh : k0 + sh < mY := by dsimp [k0, sh, d1N, a] at *; omega
    have h0 := hd1star.1.2 (j + s) hjs_lt k0 (by omega) (by dsimp [k0, d1N] at *; omega)
    have h2 := hfc.2 j (by omega) (j + a) (by dsimp [a] at hjap_lt ⊢; omega) (by dsimp [a]; omega)
    have h3 := hfmY (j + a) (by dsimp [a] at hjap_lt ⊢; omega)
    have hidx_sh : (⟨k0 + sh, hk0_sh⟩ : Fin mY) = ⟨j + a + p, hjap_lt⟩ :=
      Fin.ext (by dsimp [k0, sh, d1N, a] at *; omega)
    refine ⟨k0, hk0_sh, ?_⟩
    rw [hidx_sh, ← h0, ← h3, ← h2]
    rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

theorem r5_blocks1_X_of_two_neg_fmc {mX mY q s j : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ dp1 dp2 : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hb1 : Blocks1 X c s) (hs_gt : d₁.toNat - d₀.toNat < s) (hs_lt : s < d₁.toNat)
    (hj_lt0 : j < d₀.toNat) (hjs_lt : j + s < mX)
    (hw : (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hjs_lt⟩ = .col c) ∨
          (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hjs_lt⟩ = .star))
    (hfc1 : FullMatchCross X Y dp1) (hdp1_neg : dp1 < 0)
    (hfc2 : FullMatchCross X Y dp2) (hdp2_lt : dp2 < dp1)
    (hhbnd_false : (mX : Int) < mY + s + dp1)
    (hba_ge : d₁.toNat ≤ ((-dp2).toNat - (-dp1).toNat) + s)
    (hba_le_j : (-dp2).toNat - (-dp1).toNat ≤ j) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  let a := (-dp1).toNat
  let b := (-dp2).toNat
  let sh := (b - a) + (s - q0)
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  have hsh_pos : 0 < sh := by dsimp [sh, a, b]; omega
  have hsh_lt : sh < mX - q0 := by dsimp [sh, a, b, q0] at *; omega
  refine Or.inl ⟨sh, hsh_pos, hsh_lt, fun i hi => ?_, ?_⟩
  · have hib_lt : i + b < mY := by dsimp [sh, a, b, q0] at *; omega
    have hiba_lt_mX : i + (b - a) < mX := by dsimp [a, b] at *; omega
    have hibas_lt_mX : i + (b - a) + s < mX := by dsimp [sh, a, b, q0] at *; omega
    have hibas_ge1 : d1N ≤ i + (b - a) + s := by dsimp [d1N, a, b] at *; omega
    let k := i + (b - a) + s - d1N
    have hk_rem : k < rem := by dsimp [k, rem, d1N]; omega
    have hk_mY : k < mY := by dsimp [rem, d1N] at hk_rem; omega
    have h2 := hfc2.2 i (by omega) (i + b) hib_lt (by dsimp [b]; omega)
    have h1 := hfc1.2 (i + (b - a)) hiba_lt_mX (i + b) hib_lt (by dsimp [a, b]; omega)
    have h3 := hb1.2.2.1 (i + (b - a)) hibas_lt_mX
    have h4 := hd1star.1.2 (i + (b - a) + s) hibas_lt_mX k hk_mY (by dsimp [k, d1N] at *; omega)
    have h0 := hd0star.1.2 (d0N + k) (by omega) k hk_mY (by dsimp [d0N]; omega)
    have hidx_L : (r5X' q0 X) ⟨i, by omega⟩ = X ⟨i, by omega⟩ := rfl
    have hidx_R : (r5X' q0 X) ⟨i + sh, hi⟩ = X ⟨d0N + k, by omega⟩ := by
      dsimp [r5X', r4Y']
      congr 1
      ext
      dsimp [d0N, k, sh, q0, d1N] at *; omega
    rw [hidx_L, hidx_R, h2, ← h1, h0, ← h4]
    exact h3
  · let i0 := j - (b - a)
    have hi0_sh : i0 + sh < mX - q0 := by dsimp [i0, sh, a, b, q0] at *; omega
    have hi0_lt : i0 < mX - q0 := by omega
    have hi0_b : i0 + b < mY := by dsimp [sh, a, b, q0] at *; omega
    have hi0_mX : i0 < mX := by omega
    have h2 := hfc2.2 i0 hi0_mX (i0 + b) hi0_b (by dsimp [b]; omega)
    have h1 := hfc1.2 j (by dsimp [d0N] at *; omega) (i0 + b) hi0_b
      (by dsimp [i0, a, b] at *; omega)
    have h4 := hd1star.1.2 (j + s) hjs_lt (j + s - d1N) (by dsimp [d1N] at *; omega)
      (by dsimp [d1N] at *; omega)
    have h0 := hd0star.1.2 (i0 + sh) (by omega) (j + s - d1N) (by dsimp [d1N] at *; omega)
      (by dsimp [i0, sh, d0N, q0, d1N] at *; omega)
    refine ⟨i0, hi0_sh, ?_⟩
    have hidx_L : (r5X' q0 X) ⟨i0, hi0_lt⟩ = X ⟨i0, hi0_mX⟩ := rfl
    have hidx_R : (r5X' q0 X) ⟨i0 + sh, hi0_sh⟩ = X ⟨i0 + sh, by omega⟩ := rfl
    rw [hidx_L, hidx_R, h2, ← h1, h0, ← h4]
    exact hw

theorem r5_blocks1_Y_of_p_add_s1_via_q2 {mX mY q p q2 : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₀ d₁ delta : Int} (hd1_nn : 0 ≤ d₁) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat < mY)
    (hfmY_p : FullMatch1 Y p) (hp_pos : 0 < p) (hyp_lt : y + p < mY)
    (hfmY_q2 : FullMatch1 Y q2)
    (hq2_cov : ∀ k, mX - d₁.toNat ≤ k → k + p + (d₁ - delta).toNat < mY →
      q2 ≤ k + p ∧ k + p - q2 < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d1N := d₁.toNat
  let rem := mX - d1N
  let s1 := (d₁ - delta).toNat
  let sh := p + s1
  have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
  have hsh_pos : 0 < sh := by dsimp [sh]; omega
  have hsh_lt : sh < mY := by dsimp [sh]; omega
  refine Or.inr (Or.inl ⟨sh, hsh_pos, hsh_lt, fun k hk => ?_, ?_⟩)
  · by_cases hk_rem : k < rem
    · have hk_d1 : k + d1N < mX := by dsimp [rem, d1N] at hk_rem; omega
      have hks1 : k + s1 < mY := by dsimp [rem, d1N, s1] at hrem_s1 hk_rem ⊢; omega
      have h1 := hd1star.1.2 (k + d1N) hk_d1 k (by omega) (by dsimp [d1N]; omega)
      have h2 := hbc.1 (k + d1N) hk_d1 (k + s1) hks1 (by dsimp [d1N, s1]; omega)
      have h3 := hfmY_p (k + s1) (by dsimp [sh] at hk; omega)
      have hidx_sh : (⟨(k + s1) + p, by dsimp [sh] at hk; omega⟩ : Fin mY) = ⟨k + sh, hk⟩ :=
        Fin.ext (by dsimp [sh]; omega)
      rw [hidx_sh] at h3
      rw [h1] at h2
      rw [h3] at h2
      exact h2
    · have hk_ge : rem ≤ k := by omega
      have hkp_s1 : k + p + (d₁ - delta).toNat < mY := by
        dsimp [sh, s1] at hk; omega
      obtain ⟨hq2_le, hsub_lt⟩ := hq2_cov k hk_ge hkp_s1
      let k' := k + p - q2
      have hk'_d1 : k' + d1N < mX := by dsimp [k', rem, d1N] at hsub_lt ⊢; omega
      have hk's1 : k' + s1 < mY := by dsimp [k', rem, d1N, s1] at hrem_s1 hsub_lt ⊢; omega
      have h1 := hd1star.1.2 (k' + d1N) hk'_d1 k' (by omega) (by dsimp [d1N]; omega)
      have h2 := hbc.1 (k' + d1N) hk'_d1 (k' + s1) hk's1 (by dsimp [d1N, s1]; omega)
      have h3p := hfmY_p k (by dsimp [sh] at hk; omega)
      have h3q := hfmY_q2 k' (by dsimp [k', sh] at hk hq2_le ⊢; omega)
      have hidx_kp : (⟨k' + q2, by dsimp [k', sh] at hk hq2_le ⊢; omega⟩ : Fin mY) = ⟨k + p, by dsimp [sh] at hk; omega⟩ :=
        Fin.ext (by dsimp [k']; omega)
      have h4q := hfmY_q2 (k' + s1) (by dsimp [k', sh] at hq2_le hk; omega)
      have hidx_sh : (⟨(k' + s1) + q2, by dsimp [k', sh] at hq2_le hk; omega⟩ : Fin mY) = ⟨k + sh, hk⟩ :=
        Fin.ext (by dsimp [k', sh]; omega)
      rw [hidx_kp] at h3q
      rw [hidx_sh] at h4q
      rw [h1, h3q, ← h3p] at h2
      rw [h4q] at h2
      exact h2
  · have hxs_sh : (x - d1N) + sh < mY := by dsimp [sh]; omega
    have hidx : (⟨(x - d1N) + sh, hxs_sh⟩ : Fin mY) = ⟨y + p, hyp_lt⟩ :=
      Fin.ext (by dsimp [sh]; omega)
    have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have h3 := hfmY_p y hyp_lt
    refine ⟨x - d1N, hxs_sh, ?_⟩
    rw [hidx, ← h1, ← h3]
    exact hw

/-- Helper: inductive reachability inside `S_base` for `r5_blocksCross_reduce`. -/
private inductive R5CrossReachIn {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (S : VSlot mX mY → Prop) : VSlot mX mY → VSlot mX mY → Prop
  | refl (u : VSlot mX mY) (hS : S u) : R5CrossReachIn X Y S u u
  | step {u v w : VSlot mX mY} (hr : R5CrossReachIn X Y S u v)
      (he : FullMatchEdge X Y v w) (hS : S w) : R5CrossReachIn X Y S u w

private theorem r5CrossReachIn_target {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {S : VSlot mX mY → Prop} {u v : VSlot mX mY} (hr : R5CrossReachIn X Y S u v) : S v := by
  cases hr with
  | refl hS => exact hS
  | step _ _ hS => exact hS

private theorem r5_fullMatchEdge_symm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (he : FullMatchEdge X Y u v) : FullMatchEdge X Y v u := by
  rcases he with ⟨ia, ib, p, hp, hfm, hid, hpair⟩ |
      ⟨ja, jb, p, hp, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inl ⟨ia, ib, p, hp, hfm, hid, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨ja, jb, p, hp, hfm, hj, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

private theorem r5_reach2_escape_from_S {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (S : VSlot mX mY → Prop) {u0 : VSlot mX mY} (hu0 : S u0)
    (hr : Reach2 X Y dstar u0)
    (hno_shell : ∀ u, S u → ¬ vslotDist2 mX mY u ≤ dstar) :
    ∃ u v, S u ∧ FullMatchEdge X Y u v ∧ ¬ S v := by
  revert hu0
  induction hr with
  | shell u _ hle => intro hu0; exact absurd hle (hno_shell u hu0)
  | @step u v _ he _ ih =>
    intro hv
    by_cases hu : S u
    · exact ih hu
    · exact ⟨v, u, hv, r5_fullMatchEdge_symm he, hu⟩

private theorem r5_starConn_escape_from_S {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (S : VSlot mX mY → Prop) {u0 v0 : VSlot mX mY} (hu0 : S u0) (hv0 : ¬ S v0)
    (hs : StarConn X Y u0 v0) :
    ∃ u v, S u ∧ FullMatchEdge X Y u v ∧ ¬ S v := by
  revert hu0 hv0
  induction hs with
  | refl _ => intro hu0 hv0; exact absurd hu0 hv0
  | @step v w _ he _ ih =>
    intro ha hc
    by_cases hv : S v
    · exact ⟨v, w, hv, he, hc⟩
    · exact ih ha hv

private abbrev r5BlockPair {q : Nat} (c : Fin q) (a b : Sym q) : Prop :=
  a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star))

private structure R5YAligned {mX mY q : Nat} (_X : PWord mX q) (Y : PWord mY q)
    (c : Fin q) (d1N x : Nat) (hx : x < mX) (hx_ge1 : d1N ≤ x) (δ : Nat) : Prop where
  pos : 0 < δ
  bound : (mX - d1N) + δ < mY
  pairs : ∀ k (_hk : k < mX - d1N),
    r5BlockPair c (Y ⟨k, by omega⟩) (Y ⟨k + δ, by omega⟩)
  wit : (Y ⟨x - d1N, by omega⟩ = .star ∧ Y ⟨(x - d1N) + δ, by omega⟩ = .col c) ∨
        (Y ⟨x - d1N, by omega⟩ = .col c ∧ Y ⟨(x - d1N) + δ, by omega⟩ = .star)

private theorem r5_yAligned_init {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₁ delta : Int} (hd1_nn : 0 ≤ d₁) (hd1star : StarCrossShift X Y d₁)
    {c : Fin q} (hbc : BlocksCross X Y c delta) (hd_lt : delta < d₁)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY)
    (hx_ge1 : d₁.toNat ≤ x) (hrel : (x : Int) - delta = (y : Int))
    (hw : (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
          (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
    (hrem_s1 : (mX - d₁.toNat) + (d₁ - delta).toNat < mY) :
    R5YAligned X Y c d₁.toNat x hx hx_ge1 (d₁ - delta).toNat := by
  let d1N := d₁.toNat
  let s1 := (d₁ - delta).toNat
  refine ⟨by omega, hrem_s1, fun k hk => ?_, ?_⟩
  · have h1 := hd1star.1.2 (k + d1N) (by dsimp [d1N] at hk ⊢; omega) k
      (by omega) (by dsimp [d1N]; omega)
    have h2 := hbc.1 (k + d1N) (by dsimp [d1N] at hk ⊢; omega) (k + s1)
      (by dsimp [d1N, s1] at hk hrem_s1 ⊢; omega) (by dsimp [d1N, s1]; omega)
    exact r4y_blockPair_eqL h1.symm h2
  · have h1 := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have hidx : (⟨(x - d1N) + s1, by dsimp [d1N, s1] at hx_ge1 hrem_s1 ⊢; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
      Fin.ext (by dsimp [d1N, s1]; omega)
    rw [← h1, hidx]
    exact hw

private theorem r5_blocks1_Y_of_aligned_add_p {mX mY q q0 d1N x δ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {hx : x < mX} {hx_ge1 : d1N ≤ x}
    (hAl : R5YAligned X Y c d1N x hx hx_ge1 δ)
    (hfmY : FullMatch1 Y p) (hp0 : 0 < p)
    (hj_lt : (x - d1N) + δ + p < mY) (hmY_le : mY ≤ (mX - d1N) + (δ + p)) :
    Blocks2 (r5X' q0 X) Y c := by
  have hpos : 0 < δ + p := by omega
  have hlt : δ + p < mY := by omega
  refine Or.inr (Or.inl ⟨δ + p, hpos, hlt, fun k hk => ?_, ?_⟩)
  · have hk_rem : k < mX - d1N := by omega
    have hbp := hAl.pairs k hk_rem
    have h3 := hfmY (k + δ) (by omega)
    have hidx : (⟨(k + δ) + p, by omega⟩ : Fin mY) = ⟨k + (δ + p), hk⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h3
    exact r4y_blockPair_eqR h3.symm hbp
  · refine ⟨x - d1N, by omega, ?_⟩
    have h3 := hfmY ((x - d1N) + δ) (by omega)
    have hidx : (⟨((x - d1N) + δ) + p, by omega⟩ : Fin mY) =
        ⟨(x - d1N) + (δ + p), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h3
    rw [← h3]
    exact hAl.wit

private theorem r5_yAligned_add_p {mX mY q d1N x δ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {hx : x < mX} {hx_ge1 : d1N ≤ x}
    (hAl : R5YAligned X Y c d1N x hx hx_ge1 δ)
    (hfmY : FullMatch1 Y p) (_hp0 : 0 < p)
    (hrem_new : (mX - d1N) + (δ + p) < mY) :
    R5YAligned X Y c d1N x hx hx_ge1 (δ + p) := by
  refine ⟨by omega, hrem_new, fun k hk => ?_, ?_⟩
  · have hbp := hAl.pairs k hk
    have h3 := hfmY (k + δ) (by omega)
    have hidx : (⟨(k + δ) + p, by omega⟩ : Fin mY) = ⟨k + (δ + p), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h3
    exact r4y_blockPair_eqR h3.symm hbp
  · have h3 := hfmY ((x - d1N) + δ) (by omega)
    have hidx : (⟨((x - d1N) + δ) + p, by omega⟩ : Fin mY) =
        ⟨(x - d1N) + (δ + p), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h3
    rw [← h3]
    exact hAl.wit

private theorem r5_blocksCross_of_aligned_back_lt_rem {mX mY q x δ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀)
    {hx : x < mX} {hx_ge1 : d₁.toNat ≤ x}
    (hAl : R5YAligned X Y c d₁.toNat x hx hx_ge1 δ)
    (hfmY : FullMatch1 Y p) (hp0 : 0 < p)
    (hle : p ≤ (x - d₁.toNat) + δ) (hlt_rem : (x - d₁.toNat) + δ - p < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  have hne_eq : p ≠ δ := by
    intro heq
    have hfm := hfmY (x - d1N) (by have := hAl.bound; dsimp [d1N] at *; omega)
    have hidx : (⟨(x - d1N) + p, by have := hAl.bound; dsimp [d1N] at *; omega⟩ : Fin mY) =
        ⟨(x - d1N) + δ, by have := hAl.bound; dsimp [d1N] at *; omega⟩ := Fin.ext (by dsimp; rw [heq])
    have hfm' : Y ⟨x - d1N, by have := hAl.bound; dsimp [d1N] at *; omega⟩ =
        Y ⟨(x - d1N) + δ, by have := hAl.bound; dsimp [d1N] at *; omega⟩ := hfm.trans (congrArg Y hidx)
    rcases hAl.wit with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hfm' <;> cases hfm'
  by_cases hp_lt : p < δ
  · let d := δ - p
    have hd_pos : 0 < d := by omega
    have hxd_rem : (x - d1N) + d < rem := by dsimp [d, rem, d1N] at hlt_rem ⊢; omega
    refine Or.inr (Or.inr ⟨d₀ + (d : Int), fun i hi k hk hrel => ?_, ?_⟩)
    · have hi_ge0 : d0N ≤ i := by dsimp [d0N] at hrel ⊢; omega
      let k' := i - d0N
      have hk'_rem : k' < rem := by dsimp [k', rem, d0N] at *; omega
      have hkk' : k' = k + d := by dsimp [k', d0N] at hrel ⊢; omega
      have hk_rem : k < rem := by omega
      have h0 := hd0star.1.2 i (by omega) k' (by have := hAl.bound; dsimp [rem, d1N] at *; omega)
        (by dsimp [k', d0N]; omega)
      have hbp := hAl.pairs k hk_rem
      have hfm := hfmY k' (by have := hAl.bound; dsimp [d, rem, d1N] at *; omega)
      have hidx : (⟨k' + p, by have := hAl.bound; dsimp [d, rem, d1N] at *; omega⟩ : Fin mY) =
          ⟨k + δ, by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ :=
        Fin.ext (by dsimp [d] at hkk' ⊢; omega)
      rw [hidx] at hfm
      have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k', by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ := by
        dsimp [r5X', r4Y']; exact h0
      rw [hidxX, hfm]
      refine ⟨hbp.2.1, hbp.1, ?_⟩
      rcases hbp.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨hb, ha⟩)
      · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · refine ⟨d0N + ((x - d1N) + d), by omega, x - d1N, by have := hAl.bound; dsimp [rem, d1N] at *; omega,
        by dsimp [d0N]; omega, ?_⟩
      have h0 := hd0star.1.2 (d0N + ((x - d1N) + d)) (by dsimp [rem, d1N] at *; omega)
        ((x - d1N) + d) (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [d0N]; omega)
      have hfm := hfmY ((x - d1N) + d) (by have := hAl.bound; dsimp [d, rem, d1N] at *; omega)
      have hidx : (⟨((x - d1N) + d) + p, by have := hAl.bound; dsimp [d, rem, d1N] at *; omega⟩ : Fin mY) =
          ⟨(x - d1N) + δ, by have := hAl.bound; dsimp [d1N] at *; omega⟩ := Fin.ext (by dsimp [d]; omega)
      rw [hidx] at hfm
      have hidxX : (r5X' q0 X) ⟨d0N + ((x - d1N) + d), by omega⟩ =
          Y ⟨(x - d1N) + d, by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ := by
        dsimp [r5X', r4Y']; exact h0
      rw [hidxX, hfm]
      rcases hAl.wit with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨hb, ha⟩
  · let r := p - δ
    have hr_pos : 0 < r := by omega
    have hr_le : r ≤ x - d1N := by dsimp [r, d1N] at hle ⊢; omega
    refine Or.inr (Or.inr ⟨d₀ + (r : Int), fun i hi k hk hrel => ?_, ?_⟩)
    · have hi_ge0 : d0N ≤ i := by dsimp [d0N] at hrel ⊢; omega
      let k' := i - d0N
      have hk'_rem : k' < rem := by dsimp [k', rem, d0N] at *; omega
      have hkk' : k' = k + r := by dsimp [k', d0N] at hrel ⊢; omega
      have hk_rem : k < rem := by omega
      have h0 := hd0star.1.2 i (by omega) k' (by have := hAl.bound; dsimp [rem, d1N] at *; omega)
        (by dsimp [k', d0N]; omega)
      have hbp := hAl.pairs k' hk'_rem
      have hfm := hfmY k (by have := hAl.bound; dsimp [r, rem, d1N] at *; omega)
      have hidx : (⟨k + p, by have := hAl.bound; dsimp [r, rem, d1N] at *; omega⟩ : Fin mY) =
          ⟨k' + δ, by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ :=
        Fin.ext (by dsimp [r] at hkk' ⊢; omega)
      rw [hidx] at hfm
      have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k', by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ := by
        dsimp [r5X', r4Y']; exact h0
      rw [hidxX, hfm]
      exact hbp
    · refine ⟨d0N + (x - d1N), by dsimp [rem, d1N] at *; omega,
        (x - d1N) - r, by have := hAl.bound; dsimp [rem, d1N] at *; omega,
        by dsimp [d0N]; omega, ?_⟩
      have h0 := hd0star.1.2 (d0N + (x - d1N)) (by dsimp [rem, d1N] at *; omega)
        (x - d1N) (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [d0N]; omega)
      have hfm := hfmY ((x - d1N) - r) (by have := hAl.bound; dsimp [r, rem, d1N] at *; omega)
      have hidx : (⟨((x - d1N) - r) + p, by have := hAl.bound; dsimp [r, rem, d1N] at *; omega⟩ : Fin mY) =
          ⟨(x - d1N) + δ, by have := hAl.bound; dsimp [d1N] at *; omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hidx] at hfm
      have hidxX : (r5X' q0 X) ⟨d0N + (x - d1N), by dsimp [rem, d1N] at *; omega⟩ =
          Y ⟨x - d1N, by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ := by
        dsimp [r5X', r4Y']; exact h0
      rw [hidxX, hfm]
      exact hAl.wit

private theorem r5_yAligned_sub_p {mX mY q d1N x δ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {hx : x < mX} {hx_ge1 : d1N ≤ x}
    (hAl : R5YAligned X Y c d1N x hx hx_ge1 δ)
    (hfmY : FullMatch1 Y p) (_hp0 : 0 < p)
    (hle : p ≤ (x - d1N) + δ) (hrem_le : mX - d1N ≤ (x - d1N) + δ - p) :
    R5YAligned X Y c d1N x hx hx_ge1 (δ - p) := by
  have hp_lt_d : p < δ := by omega
  have hbound : (mX - d1N) + (δ - p) < mY := by have := hAl.bound; omega
  refine ⟨by omega, hbound, fun k hk => ?_, ?_⟩
  · have hbp := hAl.pairs k hk
    have hfm := hfmY (k + (δ - p)) (by have := hAl.bound; omega)
    have hidx : (⟨k + (δ - p) + p, by have := hAl.bound; omega⟩ : Fin mY) =
        ⟨k + δ, by have := hAl.bound; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hfm
    rw [← hfm] at hbp
    exact hbp
  · have hfm := hfmY ((x - d1N) + (δ - p)) (by have := hAl.bound; omega)
    have hidx : (⟨(x - d1N) + (δ - p) + p, by have := hAl.bound; omega⟩ : Fin mY) =
        ⟨(x - d1N) + δ, by have := hAl.bound; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hfm
    rw [hfm]
    exact hAl.wit

private theorem r5_blocksCross_of_aligned_neg_delta {mX mY q x δ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {d₀ d₁ delta' : Int}
    (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {hx : x < mX} {hx_ge1 : d₁.toNat ≤ x}
    (hAl : R5YAligned X Y c d₁.toNat x hx hx_ge1 δ)
    (hfc' : FullMatchCross X Y delta') (hd'_le : delta' ≤ -(δ : Int))
    (hy_hit : 0 ≤ (((x - d₁.toNat) + δ : Nat) : Int) + delta' ∧
      (((x - d₁.toNat) + δ : Nat) : Int) + delta' < ((mX - (d₁.toNat - d₀.toNat) : Nat) : Int)) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let y' := (x - d1N) + δ
  let t : Nat := (d₀ - delta').toNat - δ
  have ht_pos : 0 < t := by
    apply Classical.byContradiction
    intro hle
    have ht0 : t = 0 := by omega
    have hd0_eq : d0N = 0 := by dsimp [t, d0N] at ht0 ⊢; omega
    have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hx_ge1 hx
    let i0 : Nat := ((y' : Int) + delta').toNat
    have hi0_eq : i0 = x - q0 := by dsimp [i0, y', t, d0N, d1N, q0] at ht0 ⊢; omega
    have heqY := hfc'.2 i0 (by dsimp [i0, y'] at hy_hit ⊢; omega) y'
      (by have := hAl.bound; dsimp [y', d1N] at *; omega) (by dsimp [i0]; omega)
    have hidx_i0 : (⟨x - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨i0, by dsimp [i0, y'] at hy_hit ⊢; omega⟩ :=
      Fin.ext hi0_eq.symm
    have heqX : X ⟨i0, by dsimp [i0, y'] at hy_hit ⊢; omega⟩ = X ⟨x, hx⟩ := by
      have hs := hsf.2; rw [hidx_i0] at hs; dsimp [r5X', r4Y'] at hs; exact hs
    have h1 := hd1star.1.2 x hx (x - d1N) (by have := hAl.bound; dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    have heq_w : Y ⟨x - d1N, by have := hAl.bound; dsimp [d1N] at *; omega⟩ =
        Y ⟨y', by have := hAl.bound; dsimp [y', d1N] at *; omega⟩ :=
      h1.symm.trans (heqX.symm.trans heqY)
    rcases hAl.wit with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at heq_w <;> cases heq_w
  have ht_lt : t < mX - q0 := by dsimp [t, d0N, d1N, q0, y'] at *; omega
  refine Or.inl ⟨t, ht_pos, ht_lt, fun i hi => ?_, ?_⟩
  · let j1 : Nat := ((i : Int) - delta').toNat
    have hj1_lt : j1 < mY := by
      have := hAl.bound
      dsimp [j1, t, d0N, d1N, q0] at hi ⊢; omega
    have hit_ge : d0N ≤ i + t := by dsimp [t, d0N]; omega
    let j2 : Nat := i + t - d0N
    have hj2_lt : j2 < mY := by have := hAl.bound; dsimp [j2, d0N, d1N, q0] at hi ⊢; omega
    have hj2d1_lt : j2 + d1N < mX := by dsimp [j2, d0N, d1N, q0] at hi ⊢; omega
    have hA := hfc'.2 i (by omega) j1 hj1_lt (by dsimp [j1]; omega)
    have hB := hd0star.1.2 (i + t) (by omega) j2 hj2_lt (by dsimp [j2, d0N]; omega)
    have hC := hd1star.1.2 (j2 + d1N) hj2d1_lt j2 hj2_lt (by dsimp [d1N]; omega)
    have hbp := hAl.pairs j2 (by dsimp [j2, d0N, d1N, q0] at hi ⊢; omega)
    have hidx_j1 : (⟨j2 + δ, by have := hAl.bound; dsimp [j2, d0N, d1N, q0] at hi ⊢; omega⟩ : Fin mY) =
        ⟨j1, hj1_lt⟩ := Fin.ext (by dsimp [j1, j2, t, d0N]; omega)
    rw [hidx_j1] at hbp
    dsimp [r5X', r4Y']
    exact r4y_blockPair_eqL hA (r4y_blockPair_eqR hB (r4y_blockPair hbp))
  · let i0 : Nat := ((y' : Int) + delta').toNat
    have hi0t : i0 + t < mX - q0 := by dsimp [i0, y', t, d0N, d1N, q0] at *; omega
    refine ⟨i0, hi0t, ?_⟩
    have hA := hfc'.2 i0 (by omega) y' (by have := hAl.bound; dsimp [y', d1N] at *; omega) (by dsimp [i0]; omega)
    have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hd1star.1 hx_ge1 hx
    have hidx : (⟨x - q0, hsf.1⟩ : Fin (mX - q0)) = ⟨i0 + t, hi0t⟩ :=
      Fin.ext (by dsimp [i0, y', t, d0N, d1N, q0]; omega)
    have heqX : r5X' q0 X ⟨i0 + t, hi0t⟩ = X ⟨x, hx⟩ := by rw [← hidx]; exact hsf.2
    have h1 := hd1star.1.2 x hx (x - d1N) (by have := hAl.bound; dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
    dsimp [r5X', r4Y'] at heqX ⊢
    rw [hA, heqX, h1]
    rcases hAl.wit with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨h2', h1'⟩
    · exact Or.inl ⟨h2', h1'⟩

private theorem r5_blocksCross_of_aligned_neg_dp_add_px {mX mY q x δ px : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {d₀ d₁ dp : Int} (hd0_0 : 0 ≤ d₀) (_hd01 : d₀ ≤ (mX : Int) - mY) (_hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    {hx : x < mX} {hx_ge1 : d₁.toNat ≤ x}
    (hAl : R5YAligned X Y c d₁.toNat x hx hx_ge1 δ)
    (hfc : FullMatchCross X Y dp) (hdp_gt : -(δ : Int) < dp) (_hdp_neg : dp < 0)
    (hy_dp_nn : 0 ≤ (((x - d₁.toNat) + δ : Nat) : Int) + dp)
    (hpx_gt : d₁.toNat < px) (hfmX : FullMatch1 X px)
    (hpx_lt : (((x - d₁.toNat) + δ : Nat) : Int) + dp + (px : Int) < mX) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  let y' := (x - d1N) + δ
  let r := px - d1N
  let i0 := ((y' : Int) + dp).toNat
  let t := (δ : Int) + dp + r
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  have ht_pos : 0 < t := by dsimp [t, r]; omega
  have htN_pos : 0 < t.toNat := by omega
  have hir_lt : i0 + r < rem := by dsimp [i0, y', r, rem, d1N] at *; omega
  refine Or.inr (Or.inr ⟨d₀ + t, fun i hi k hk hrel' => ?_, ?_⟩)
  · have hi_ge0 : d0N ≤ i := by dsimp [d0N] at hrel' ⊢; omega
    let k_i := i - d0N
    have hk_i : k_i < rem := by dsimp [k_i, rem, d0N] at *; omega
    have hki_eq : k_i = k + t.toNat := by dsimp [k_i, d0N] at hrel' ⊢; omega
    have hk_rem : k < rem := by omega
    have hk_d : k + δ < mY := by have := hAl.bound; dsimp [rem, d1N] at *; omega
    let i_mid := (k : Int) + (δ : Int) + dp
    have him_nn : 0 ≤ i_mid := by dsimp [i_mid, t, r] at ht_pos ⊢; omega
    have him_px : i_mid.toNat + px < mX := by dsimp [i_mid, r, rem, d1N, t] at *; omega
    have h0 := hd0star.1.2 i (by omega) k_i (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [k_i, d0N]; omega)
    have hbp := hAl.pairs k hk_rem
    have h3 := hfc.2 i_mid.toNat (by omega) (k + δ) hk_d (by dsimp [i_mid]; omega)
    have h4 := hfmX i_mid.toNat him_px
    have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k_i, by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ := by
      dsimp [r5X', r4Y']; exact h0
    have hidx_mid : (⟨i_mid.toNat + px, him_px⟩ : Fin mX) = ⟨k_i + d1N, by dsimp [rem, d1N] at hk_i; omega⟩ :=
      Fin.ext (by dsimp [i_mid, r, t, d1N] at ht_pos hki_eq him_nn ⊢; omega)
    rw [hidx_mid] at h4
    have h1k := hd1star.1.2 (k_i + d1N) (by dsimp [rem, d1N] at hk_i; omega) k_i
      (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [d1N]; omega)
    rw [hidxX, ← h1k, ← h4, h3]
    refine ⟨hbp.2.1, hbp.1, ?_⟩
    rcases hbp.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · refine ⟨d0N + (i0 + r), by omega, x - d1N, by have := hAl.bound; dsimp [rem, d1N] at *; omega,
      by dsimp [d0N]; omega, ?_⟩
    have h0 := hd0star.1.2 (d0N + (i0 + r)) (by omega) (i0 + r)
      (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [d0N]; omega)
    have h3 := hfc.2 i0 (by dsimp [i0, rem, d1N, r] at *; omega) y'
      (by have := hAl.bound; dsimp [y', d1N] at *; omega) (by dsimp [i0]; omega)
    have h4 := hfmX i0 (by dsimp [i0, rem, d1N, r] at *; omega)
    have h1r := hd1star.1.2 ((i0 + r) + d1N) (by dsimp [rem, d1N] at *; omega) (i0 + r)
      (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [d1N]; omega)
    have hidxX : (r5X' q0 X) ⟨d0N + (i0 + r), by omega⟩ =
        Y ⟨i0 + r, by have := hAl.bound; dsimp [rem, d1N] at *; omega⟩ := by
      dsimp [r5X', r4Y']; exact h0
    have hidx_px : (⟨i0 + px, by dsimp [i0, rem, d1N, r] at *; omega⟩ : Fin mX) =
        ⟨(i0 + r) + d1N, by dsimp [rem, d1N] at *; omega⟩ := Fin.ext (by dsimp [r, d1N] at *; omega)
    rw [hidx_px] at h4
    rw [hidxX, ← h1r, ← h4, h3]
    rcases hAl.wit with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

private theorem r5_blocks1_Y_of_aligned_via_q2 {mX mY q q0 d1N x δ p q2 : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {hx : x < mX} {hx_ge1 : d1N ≤ x}
    (hAl : R5YAligned X Y c d1N x hx hx_ge1 δ)
    (hfmY_p : FullMatch1 Y p) (hp_pos : 0 < p) (hyp_lt : (x - d1N) + δ + p < mY)
    (hfmY_q2 : FullMatch1 Y q2)
    (hq2_cov : ∀ k, mX - d1N ≤ k → k + p + δ < mY → q2 ≤ k + p ∧ k + p - q2 < mX - d1N) :
    Blocks2 (r5X' q0 X) Y c := by
  let rem := mX - d1N
  let sh := p + δ
  have hsh_pos : 0 < sh := by dsimp [sh]; omega
  have hsh_lt : sh < mY := by dsimp [sh]; omega
  refine Or.inr (Or.inl ⟨sh, hsh_pos, hsh_lt, fun k hk => ?_, ?_⟩)
  · by_cases hk_rem : k < rem
    · have hbp := hAl.pairs k hk_rem
      have h3 := hfmY_p (k + δ) (by have := hAl.bound; dsimp [sh] at hk ⊢; omega)
      have hidx_sh : (⟨(k + δ) + p, by have := hAl.bound; dsimp [sh] at hk ⊢; omega⟩ : Fin mY) =
          ⟨k + sh, hk⟩ := Fin.ext (by dsimp [sh]; omega)
      rw [hidx_sh] at h3
      exact r4y_blockPair_eqR h3.symm hbp
    · have hk_ge : rem ≤ k := by omega
      have hkp_d : k + p + δ < mY := by dsimp [sh] at hk; omega
      obtain ⟨hq2_le, hsub_lt⟩ := hq2_cov k hk_ge hkp_d
      let k' := k + p - q2
      have hbp := hAl.pairs k' hsub_lt
      have h3p := hfmY_p k (by dsimp [sh] at hk; omega)
      have h3q := hfmY_q2 k' (by dsimp [k', sh] at hk hq2_le ⊢; omega)
      have hidx_kp : (⟨k' + q2, by dsimp [k', sh] at hk hq2_le ⊢; omega⟩ : Fin mY) =
          ⟨k + p, by dsimp [sh] at hk; omega⟩ := Fin.ext (by dsimp [k']; omega)
      have h4q := hfmY_q2 (k' + δ) (by have := hAl.bound; dsimp [k', rem, sh] at hq2_le hk ⊢; omega)
      have hidx_sh : (⟨(k' + δ) + q2, by have := hAl.bound; dsimp [k', rem, sh] at hq2_le hk ⊢; omega⟩ : Fin mY) =
          ⟨k + sh, hk⟩ := Fin.ext (by dsimp [k', sh]; omega)
      rw [hidx_kp] at h3q
      rw [hidx_sh] at h4q
      rw [h3q, ← h3p] at hbp
      rw [h4q] at hbp
      exact hbp
  · have hxs_sh : (x - d1N) + sh < mY := by dsimp [sh]; omega
    have hidx : (⟨(x - d1N) + sh, hxs_sh⟩ : Fin mY) = ⟨(x - d1N) + δ + p, hyp_lt⟩ :=
      Fin.ext (by dsimp [sh]; omega)
    have h3 := hfmY_p ((x - d1N) + δ) hyp_lt
    refine ⟨x - d1N, hxs_sh, ?_⟩
    rw [hidx, ← h3]
    exact hAl.wit

private theorem r5_blocksCross_of_aligned_neg_dp_sub {mX mY q x δ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {d₀ d₁ dp dp2 : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀)
    {hx : x < mX} {hx_ge1 : d₁.toNat ≤ x}
    (hAl : R5YAligned X Y c d₁.toNat x hx hx_ge1 δ)
    (hfc : FullMatchCross X Y dp) (hdp_neg : dp < 0) (hdp_gt : -(δ : Int) < dp)
    (hfc2 : FullMatchCross X Y dp2) (hdp2_neg : dp2 < 0) (hdp2_gt : dp < dp2)
    (hj2_lt : (x - d₁.toNat) + δ - ((-dp).toNat - (-dp2).toNat) < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  let y' := (x - d1N) + δ
  let a := (-dp).toNat
  let b := (-dp2).toNat
  let p := a - b
  let d := δ - p
  have hp_pos : 0 < p := by dsimp [p, a, b]; omega
  have hb_lt_d : b < d := by dsimp [d, p, a, b] at *; omega
  have hd_pos : 0 < d := by omega
  have hd_lt_rem : d < rem := by dsimp [d, p, rem, d1N] at *; omega
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hmX_eq : mX - q0 = d0N + rem := by dsimp [d0N, d1N, q0, rem]; omega
  refine Or.inr (Or.inr ⟨d₀ + d, fun i hi k hk hrel' => ?_, ?_⟩)
  · have hi_ge0 : d0N ≤ i := by dsimp [d0N] at hrel' ⊢; omega
    let k_i := i - d0N
    have hk_i : k_i < rem := by dsimp [k_i, rem, d0N] at *; omega
    have hki_eq : k_i = k + d := by dsimp [k_i, d0N] at hrel' ⊢; omega
    have hkd : k + d < rem := by omega
    have hkd_sub : k + d - b < mX := by dsimp [rem, d1N] at hkd; omega
    have hkd_Y : k + δ < mY := by have := hAl.bound; dsimp [rem, d1N] at *; omega
    have h0 := hd0star.1.2 i (by omega) k_i (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [k_i, d0N]; omega)
    have hbp := hAl.pairs k (by omega)
    have h3 := hfc2.2 (k + d - b) hkd_sub (k + d) (by have := hAl.bound; dsimp [rem, d1N] at *; omega) (by dsimp [b]; omega)
    have h4 := hfc.2 (k + d - b) hkd_sub (k + δ) hkd_Y (by dsimp [a, p, d]; omega)
    have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k_i, by have := hAl.bound; dsimp [rem] at *; omega⟩ := by
      dsimp [r5X', r4Y']; exact h0
    have hidx_ki : (⟨k_i, by have := hAl.bound; dsimp [rem] at *; omega⟩ : Fin mY) =
        ⟨k + d, by have := hAl.bound; dsimp [rem] at *; omega⟩ := Fin.ext hki_eq
    rw [hidxX, hidx_ki, ← h3, h4]
    refine ⟨hbp.2.1, hbp.1, ?_⟩
    rcases hbp.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · let j2 := y' - p
    have hj2_eq : j2 = (x - d1N) + d := by dsimp [j2, y', d, p]; omega
    have hj2_b : b ≤ j2 := by dsimp [j2, y', p, a, b]; omega
    have hj2_sub_mX : j2 - b < mX := by dsimp [j2, y', p, a, b]; omega
    have hj2_mY : j2 < mY := by have := hAl.bound; dsimp [j2, y', p, d1N] at *; omega
    refine ⟨d0N + j2, by omega, x - d1N, by have := hAl.bound; dsimp [rem, d1N] at *; omega,
      by dsimp [d0N] at *; omega, ?_⟩
    have h0 := hd0star.1.2 (d0N + j2) (by omega) j2 hj2_mY
      (by dsimp [d0N]; omega)
    have h3 := hfc2.2 (j2 - b) hj2_sub_mX j2 hj2_mY (by dsimp [b]; omega)
    have h4 := hfc.2 (j2 - b) hj2_sub_mX y' (by have := hAl.bound; dsimp [y', d1N] at *; omega)
      (by dsimp [j2, y', a, p]; omega)
    have hidxX : (r5X' q0 X) ⟨d0N + j2, by omega⟩ = Y ⟨j2, hj2_mY⟩ := by
      dsimp [r5X', r4Y']; exact h0
    rw [hidxX, ← h3, h4]
    rcases hAl.wit with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

private theorem r5_blocks1_Y_of_aligned_neg_dp_add {mX mY q x δ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {d₀ d₁ dp dp2 : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (_hd1_M : (mX : Int) - mY < d₁)
    {hx : x < mX} {hx_ge1 : d₁.toNat ≤ x}
    (hAl : R5YAligned X Y c d₁.toNat x hx hx_ge1 δ)
    (hfc : FullMatchCross X Y dp) (hdp_neg : dp < 0) (hdp_gt : -(δ : Int) < dp)
    (hfc2 : FullMatchCross X Y dp2) (hdp2_lt : dp2 < dp)
    (hmY_le : mY ≤ (mX - d₁.toNat) + ((-dp2).toNat - (-dp).toNat) + δ)
    (hy_ba_lt : (x - d₁.toNat) + δ + ((-dp2).toNat - (-dp).toNat) < mY) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d1N := d₁.toNat
  let rem := mX - d1N
  let y' := (x - d1N) + δ
  let a := (-dp).toNat
  let b := (-dp2).toNat
  let sh := (b - a) + δ
  have ha_lt_d : a < δ := by dsimp [a]; omega
  have ha_lt_b : a < b := by dsimp [a, b]; omega
  have hsh_pos : 0 < sh := by dsimp [sh]; omega
  have hsh_lt : sh < mY := by dsimp [sh]; omega
  refine Or.inr (Or.inl ⟨sh, hsh_pos, hsh_lt, fun k hk => ?_, ?_⟩)
  · have hk_rem : k < rem := by dsimp [sh, rem, d1N, a, b] at hk hmY_le ⊢; omega
    have hk_d : k + δ < mY := by have := hAl.bound; dsimp [rem, d1N] at *; omega
    have hmY_le_mX : mY ≤ mX := by omega
    have hk_sub_mX : k + δ - a < mX := by omega
    have hbp := hAl.pairs k hk_rem
    have h3 := hfc.2 (k + δ - a) hk_sub_mX (k + δ) hk_d (by dsimp [a]; omega)
    have h4 := hfc2.2 (k + δ - a) hk_sub_mX (k + sh) hk (by dsimp [sh, a, b]; omega)
    rw [← h4, h3]
    exact hbp
  · have hmY_le_mX : mY ≤ mX := by omega
    have hy_sub_mX : y' - a < mX := by have := hAl.bound; dsimp [y', d1N] at *; omega
    have hxs_sh : (x - d1N) + sh < mY := by dsimp [sh]; omega
    have hidx : (⟨(x - d1N) + sh, hxs_sh⟩ : Fin mY) = ⟨y' + (b - a), hy_ba_lt⟩ :=
      Fin.ext (by dsimp [sh, y']; omega)
    have h3 := hfc.2 (y' - a) hy_sub_mX y' (by have := hAl.bound; dsimp [y', d1N] at *; omega) (by dsimp [a]; omega)
    have h4 := hfc2.2 (y' - a) hy_sub_mX (y' + (b - a)) hy_ba_lt (by dsimp [a, b]; omega)
    refine ⟨x - d1N, hxs_sh, ?_⟩
    rw [hidx, ← h4, h3]
    exact hAl.wit

private theorem r5_blocksCross_of_aligned_lt_rem {mX mY q x δ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (_hd01 : d₀ ≤ (mX : Int) - mY) (_hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀)
    {hx : x < mX} {hx_ge1 : d₁.toNat ≤ x}
    (hAl : R5YAligned X Y c d₁.toNat x hx hx_ge1 δ)
    (hlt_rem : (x - d₁.toNat) + δ < mX - d₁.toNat) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  refine Or.inr (Or.inr ⟨d₀ + (δ : Int), fun i hi k hk hrel => ?_, ?_⟩)
  · have hi_ge0 : d0N + δ ≤ i := by dsimp [d0N] at hrel ⊢; omega
    have hk_d_rem : k + δ < rem := by dsimp [rem, d0N, d1N, q0] at hi hrel ⊢; omega
    have hk_rem : k < rem := by omega
    have hkd_mY : k + δ < mY := by have := hAl.bound; dsimp [rem, d1N] at hk_d_rem ⊢; omega
    have h0 := hd0star.1.2 i (by omega) (k + δ) hkd_mY (by dsimp [d0N]; omega)
    have hbp := hAl.pairs k hk_rem
    have hidxX : (r5X' q0 X) ⟨i, hi⟩ = Y ⟨k + δ, hkd_mY⟩ := by
      dsimp [r5X', r4Y']; exact h0
    rw [hidxX]
    refine ⟨hbp.2.1, hbp.1, ?_⟩
    rcases hbp.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
  · let y' := (x - d1N) + δ
    have hy'_rem : y' < rem := by dsimp [y']; exact hlt_rem
    have hi_lt : d0N + y' < mX - q0 := by dsimp [d0N, q0, rem, d1N] at hy'_rem ⊢; omega
    have hk_mY : x - d1N < mY := by have := hAl.bound; omega
    refine ⟨d0N + y', hi_lt, x - d1N, hk_mY, by dsimp [d0N, y', d1N]; omega, ?_⟩
    have h0 := hd0star.1.2 (d0N + y') (by omega) y'
      (by have := hAl.bound; dsimp [y', d1N] at *; omega) (by dsimp [d0N]; omega)
    have hidxX : (r5X' q0 X) ⟨d0N + y', hi_lt⟩ =
        Y ⟨(x - d1N) + δ, by have := hAl.bound; dsimp [d1N] at *; omega⟩ := by
      dsimp [r5X', r4Y']; exact h0
    rw [hidxX]
    rcases hAl.wit with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

private def R5CrossSY {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (c : Fin q)
    (dstar d0N d1N x : Nat) (hx : x < mX) (hx_ge1 : d1N ≤ x) (j : Fin mY) : Prop :=
  (mX - d1N) ≤ j.val ∧ j.val < d1N - d0N ∧
    (X ⟨x, hx⟩ = .star → dstar < mY - 1 - j.val) ∧
    R5YAligned X Y c d1N x hx hx_ge1 (j.val - (x - d1N))

private def R5CrossSX {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (c : Fin q)
    (dstar d0N d1N x : Nat) (hx : x < mX) (hx_ge1 : d1N ≤ x) (i : Fin mX) : Prop :=
  (x - d1N < i.val ∧ i.val < d1N) ∧
    ∃ (j : Fin mY) (dp : Int),
      R5CrossSY X Y c dstar d0N d1N x hx hx_ge1 j ∧
      FullMatchCross X Y dp ∧
      (i.val : Int) - dp = (j.val : Int) ∧
      dp ≤ (d0N : Int) ∧
      -(((j.val - (x - d1N) : Nat) : Int)) < dp

private def R5CrossSlot {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (c : Fin q)
    (dstar d0N d1N x : Nat) (hx : x < mX) (hx_ge1 : d1N ≤ x) : VSlot mX mY → Prop
  | .inl i => R5CrossSX X Y c dstar d0N d1N x hx hx_ge1 i
  | .inr j => R5CrossSY X Y c dstar d0N d1N x hx hx_ge1 j

private theorem r5_aligned_step_out {mX mY q dstar x : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hfm_gt : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {hx : x < mX} (hx_ge1 : d₁.toNat ≤ x)
    {u v : VSlot mX mY}
    (hu_base : R5CrossSlot X Y c dstar d₀.toNat d₁.toNat x hx hx_ge1 u)
    (he : FullMatchEdge X Y u v)
    (hv_not : ¬ R5CrossSlot X Y c dstar d₀.toNat d₁.toNat x hx hx_ge1 v) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hno_bet_fmc : ∀ dp', d₀ < dp' → dp' < d₁ → ¬ FullMatchCross X Y dp' := by
    intro dp' hgt' hlt' hfc'
    obtain ⟨i₁, j₁, hij', hxi₁, hyj₁⟩ := hd1star.2
    exact r5_no_fmc_between hd0_0 hd1_M hno_bet ⟨j₁, hyj₁⟩ i₁.isLt (by omega) hxi₁ hfc' hgt' hlt'
  have hstar_mX : X ⟨x, hx⟩ = .star → dstar ≤ mX - 1 - x := by
    intro hx_st
    have hxmin := hinv.hmin.2 (.inl ⟨x, hx⟩) hx_st
    dsimp [vslotDist2, slotDist] at hxmin
    exact Nat.le_trans hxmin (Nat.min_le_right _ _)
  have hfwd_Y : ∀ {j0 jb : Fin mY} {p : Nat},
      R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) j0 →
      FullMatch1 Y p → 0 < p → jb.val = j0.val + p →
      ¬ R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) jb →
      Blocks2 (r5X' q0 X) Y c := by
    intro j0 jb p hj0 hfmY_p hp0 hid_j hjb_not
    dsimp [R5CrossSY] at hj0 hjb_not
    let δ := j0.val - (x - d1N)
    have hAl0 : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) δ := hj0.2.2.2
    have hjb_eq : jb.val = (x - d1N) + δ + p := by dsimp [δ]; have := hj0.1; omega
    by_cases hmY_le : mY ≤ rem + (δ + p)
    · exact r5_blocks1_Y_of_aligned_add_p hAl0 hfmY_p hp0 (by rw [← hjb_eq]; exact jb.isLt) hmY_le
    · have hrem_new : rem + (δ + p) < mY := by omega
      have hAl_new := r5_yAligned_add_p hAl0 hfmY_p hp0 hrem_new
      have hsub_eq : jb.val - (x - d1N) = δ + p := by dsimp [δ]; have := hj0.1; omega
      have hnot_st : X ⟨x, hx⟩ = .star → dstar < mY - 1 - jb.val := by
        intro hx_st
        have hdm := hstar_mX hx_st
        dsimp [rem, d1N] at hrem_new ⊢
        omega
      have hq0_le : q0 ≤ jb.val :=
        Classical.byContradiction fun h =>
          hjb_not ⟨by have := hj0.1; dsimp [rem, d1N] at *; omega, by dsimp [q0] at h ⊢; omega,
            hnot_st, by rw [hsub_eq]; exact hAl_new⟩
      exact r5_blocksCross_of_aligned_back_lt_rem hd0_0 hd01 hd1_M hd0star hAl_new
        (r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1)
        (by dsimp [d0N, d1N] at hd0_lt_d1; omega)
        (by dsimp [q0, d0N, d1N] at hq0_le hjb_eq; omega)
        (by have := jb.isLt; dsimp [d1N] at hjb_eq; omega)
  have hbwd_Y : ∀ {ja jb : Fin mY} {p : Nat},
      R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) jb →
      FullMatch1 Y p → 0 < p → jb.val = ja.val + p →
      ¬ R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) ja →
      Blocks2 (r5X' q0 X) Y c := by
    intro ja jb p hjb hfmY_p hp0 hid_j hja_not
    dsimp [R5CrossSY] at hjb hja_not
    let δ := jb.val - (x - d1N)
    have hAl0 : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) δ := hjb.2.2.2
    have hle : p ≤ (x - d1N) + δ := by dsimp [δ]; have := hjb.1; omega
    by_cases hlt_rem : (x - d1N) + δ - p < rem
    · exact r5_blocksCross_of_aligned_back_lt_rem hd0_0 hd01 hd1_M hd0star hAl0 hfmY_p hp0 hle hlt_rem
    · exfalso
      have hAl_new := r5_yAligned_sub_p hAl0 hfmY_p hp0 hle (by omega)
      have hsub_eq : ja.val - (x - d1N) = δ - p := by dsimp [δ]; have := hjb.1; omega
      have hja_rem : mX - d1N ≤ ja.val := by dsimp [δ, rem] at hlt_rem; have := hjb.1; omega
      have hja_q0 : ja.val < d1N - d0N := by have := hjb.2.1; omega
      have hja_st : X ⟨x, hx⟩ = .star → dstar < mY - 1 - ja.val := fun hx_st => by
        have := hjb.2.2.1 hx_st; omega
      exact hja_not ⟨hja_rem, hja_q0, hja_st, by rw [hsub_eq]; exact hAl_new⟩
  rcases he with ⟨ia, ib, px, hpx_pos, hfmX, hid_i, hpair⟩ |
      ⟨ja, jb, p, hp_pos, hfmY, hid_j, hpair⟩ |
      ⟨i, j, dp, hfc, hrel_dp, hpair⟩
  · cases u with
    | inr _ =>
      rcases hpair with ⟨h_u, _⟩ | ⟨h_u, _⟩ <;> cases h_u
    | inl i0 =>
      dsimp [R5CrossSlot, R5CrossSX] at hu_base
      have hpx_gt : d₁ < (px : Int) := hfm_gt px hpx_pos hfmX
      rcases hpair with ⟨h_u, rfl⟩ | ⟨h_u, rfl⟩
      · cases h_u
        rcases hu_base.2 with ⟨j0, dp, hj0, hfc, hrel0, hdp_le0, hdp_gt⟩
        dsimp [R5CrossSY] at hj0
        have hdp_neg : dp < 0 := by
          by_cases hnn : 0 ≤ dp
          · exfalso; have := hj0.1; have := ib.isLt; dsimp [d0N, d1N] at *; omega
          · omega
        let δ := j0.val - (x - d1N)
        have hAl0 : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) δ := hj0.2.2.2
        have hj0_eq : (x - d1N) + δ = j0.val := by dsimp [δ]; have := hj0.1; omega
        exact r5_blocksCross_of_aligned_neg_dp_add_px hd0_0 hd01 hd1_M hd0star hd1star hAl0 hfc
          hdp_gt hdp_neg (by rw [hj0_eq]; omega) (by omega)
          hfmX (by rw [hj0_eq]; have := ib.isLt; omega)
      · cases h_u
        exfalso; omega
  · cases u with
    | inl _ =>
      rcases hpair with ⟨h_u, _⟩ | ⟨h_u, _⟩ <;> cases h_u
    | inr j0 =>
      dsimp [R5CrossSlot] at hu_base hv_not
      rcases hpair with ⟨h_u, rfl⟩ | ⟨h_u, rfl⟩
      · cases h_u
        exact hfwd_Y hu_base hfmY hp_pos hid_j hv_not
      · cases h_u
        exact hbwd_Y hu_base hfmY hp_pos hid_j hv_not
  · cases u with
    | inl i0 =>
      rcases hpair with ⟨h_u, rfl⟩ | ⟨h_u, rfl⟩
      · cases h_u
        dsimp [R5CrossSlot, R5CrossSX] at hu_base
        dsimp [R5CrossSlot] at hv_not
        rcases hu_base.2 with ⟨j0, dp0, hj0, hfc0, hrel0, hdp0_le, hdp0_gt⟩
        have hj0_sy : R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) j0 := hj0
        dsimp [R5CrossSY] at hj0
        have hhi0 := hu_base.1
        have hj0_rem : rem ≤ j0.val := hj0.1
        have hj0_q0 : j0.val < q0 := hj0.2.1
        have hj0_st := hj0.2.2.1
        have hAl0 : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) (j0.val - (x - d1N)) := hj0.2.2.2
        clear hu_base
        by_cases hdp_ge1 : d₁ ≤ dp
        · exfalso; omega
        by_cases hdp_gt0 : d₀ < dp
        · exact absurd hfc (hno_bet_fmc dp hdp_gt0 (by omega))
        by_cases hdp_eq : dp = dp0
        · exfalso
          have hjj0 : j = j0 := Fin.ext (by omega)
          have hjn : ¬ R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) j := hv_not
          rw [hjj0] at hjn
          exact hjn hj0_sy
        by_cases hdp_lt : dp < dp0
        · by_cases hdp0_nn : 0 ≤ dp0
          · let p := (dp0 - dp).toNat
            have hfmY_p : FullMatch1 Y p := by
              by_cases hdp_nn : 0 ≤ dp
              · exact r5_fmc_nonneg_lt_d0_to_fmY hd01 hdp_nn (by omega) (by omega) hfc hfc0
              · exact r5_fmc_nonneg_neg_to_fmY hd01 hdp0_nn (by omega) (by omega) hfc0 hfc
            exact hfwd_Y hj0_sy hfmY_p (by dsimp [p]; omega) (by dsimp [p]; omega) hv_not
          · have hdp_neg : dp < 0 := by omega
            have hdp0_neg : dp0 < 0 := by omega
            let δ := j0.val - (x - d1N)
            let a := (-dp0).toNat
            let b := (-dp).toNat
            have hj_eq : j.val = j0.val + (b - a) := by dsimp [a, b]; omega
            have hjb_lt : (x - d1N) + δ + (b - a) < mY := by
              have := j.isLt; dsimp [δ]; omega
            by_cases hmY_le : mY ≤ rem + (b - a) + δ
            · exact r5_blocks1_Y_of_aligned_neg_dp_add hd0_0 hd01 hd1_M hAl0 hfc0 hdp0_neg hdp0_gt
                hfc hdp_lt hmY_le hjb_lt
            · let δ_new := δ + (b - a)
              have hrem_new : rem + δ_new < mY := by dsimp [δ_new]; omega
              have hAl_new : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) δ_new := by
                refine ⟨by dsimp [δ_new]; omega, hrem_new, fun k hk => ?_, ?_⟩
                · have hbp := hAl0.pairs k hk
                  have hmY_le_mX : mY ≤ mX := by omega
                  have hk_d : k + δ < mY := by have := hAl0.bound; dsimp [rem] at *; omega
                  have hka_mX : k + δ - a < mX := by dsimp [a] at *; omega
                  have hk_dn : k + δ_new < mY := by dsimp [δ_new, rem] at hrem_new hk ⊢; omega
                  have h1 := hfc0.2 (k + δ - a) hka_mX (k + δ) hk_d (by dsimp [a]; omega)
                  have h2 := hfc.2 (k + δ - a) hka_mX (k + δ_new) hk_dn (by dsimp [δ_new, a, b]; omega)
                  rw [← h2, h1]; exact hbp
                · have hmY_le_mX : mY ≤ mX := by omega
                  have hxd_mX : (x - d1N) + δ - a < mX := by have := hAl0.bound; dsimp [a] at *; omega
                  have hxd_dn : (x - d1N) + δ_new < mY := by dsimp [δ_new, rem] at hrem_new ⊢; omega
                  have h1 := hfc0.2 ((x - d1N) + δ - a) hxd_mX ((x - d1N) + δ)
                    (by have := hAl0.bound; omega) (by dsimp [a]; omega)
                  have h2 := hfc.2 ((x - d1N) + δ - a) hxd_mX ((x - d1N) + δ_new) hxd_dn
                    (by dsimp [δ_new, a, b]; omega)
                  rw [← h2, h1]; exact hAl0.wit
              have hnot_st : X ⟨x, hx⟩ = .star → dstar < mY - 1 - j.val := fun hx_st => by
                have := hstar_mX hx_st; dsimp [rem, d1N, δ_new] at hrem_new ⊢; omega
              have hsub_eq : j.val - (x - d1N) = δ_new := by dsimp [δ_new, δ]; omega
              have hq0_le : q0 ≤ j.val :=
                Classical.byContradiction fun h =>
                  hv_not ⟨by dsimp [rem] at *; omega, by dsimp [q0] at h ⊢; omega, hnot_st, by rw [hsub_eq]; exact hAl_new⟩
              exact r5_blocksCross_of_aligned_back_lt_rem hd0_0 hd01 hd1_M hd0star hAl_new
                (r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1)
                (by dsimp [d0N, d1N] at hd0_lt_d1; omega)
                (by dsimp [q0, d0N, d1N, rem] at hq0_le hsub_eq hj0_rem ⊢; omega)
                (by have := j.isLt; dsimp [d1N, rem] at hsub_eq hj0_rem ⊢; omega)
        · have hdp0_lt : dp0 < dp := by omega
          by_cases hdp_nn : 0 ≤ dp
          · let p := (dp - dp0).toNat
            have hfmY_p : FullMatch1 Y p := by
              by_cases hdp0_nn : 0 ≤ dp0
              · exact r5_fmc_nonneg_lt_d0_to_fmY hd01 hdp0_nn (by omega) (by omega) hfc0 hfc
              · exact r5_fmc_nonneg_neg_to_fmY hd01 hdp_nn (by omega) (by omega) hfc hfc0
            exact hbwd_Y hj0_sy hfmY_p (by dsimp [p]; omega) (by dsimp [p]; omega) hv_not
          · have hdp_neg : dp < 0 := by omega
            have hdp0_neg : dp0 < 0 := by omega
            let δ := j0.val - (x - d1N)
            let a := (-dp0).toNat
            let b := (-dp).toNat
            by_cases hj_lt_rem : j.val < rem
            · exact r5_blocksCross_of_aligned_neg_dp_sub hd0_0 hd01 hd1_M hd0star hAl0 hfc0 hdp0_neg hdp0_gt
                hfc hdp_neg hdp0_lt (by dsimp [rem, d1N] at hj_lt_rem hj0_rem ⊢; omega)
            · exfalso
              let δ_new := δ - (a - b)
              have hδ_gt : a - b < δ := by dsimp [δ, a, b]; omega
              have hrem_new : rem + δ_new < mY := by have := hAl0.bound; dsimp [δ_new, rem]; omega
              have hAl_new : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) δ_new := by
                refine ⟨by dsimp [δ_new]; omega, hrem_new, fun k hk => ?_, ?_⟩
                · have hbp := hAl0.pairs k hk
                  have hmY_le_mX : mY ≤ mX := by omega
                  have hk_d : k + δ < mY := by have := hAl0.bound; dsimp [rem] at *; omega
                  have hka_mX : k + δ - a < mX := by dsimp [a] at *; omega
                  have hk_dn : k + δ_new < mY := by dsimp [δ_new, rem] at hrem_new hk ⊢; omega
                  have h1 := hfc0.2 (k + δ - a) hka_mX (k + δ) hk_d (by dsimp [a]; omega)
                  have h2 := hfc.2 (k + δ - a) hka_mX (k + δ_new) hk_dn (by dsimp [δ_new, a, b]; omega)
                  rw [← h2, h1]; exact hbp
                · have hmY_le_mX : mY ≤ mX := by omega
                  have hxd_mX : (x - d1N) + δ - a < mX := by have := hAl0.bound; dsimp [a] at *; omega
                  have hxd_dn : (x - d1N) + δ_new < mY := by dsimp [δ_new, rem] at hrem_new ⊢; omega
                  have h1 := hfc0.2 ((x - d1N) + δ - a) hxd_mX ((x - d1N) + δ)
                    (by have := hAl0.bound; omega) (by dsimp [a]; omega)
                  have h2 := hfc.2 ((x - d1N) + δ - a) hxd_mX ((x - d1N) + δ_new) hxd_dn
                    (by dsimp [δ_new, a, b]; omega)
                  rw [← h2, h1]; exact hAl0.wit
              have hsub_eq : j.val - (x - d1N) = δ_new := by dsimp [δ_new, δ, a, b]; omega
              have hst : X ⟨x, hx⟩ = .star → dstar < mY - 1 - j.val := fun hx_st => by
                have := hj0_st hx_st; omega
              exact hv_not ⟨by dsimp [rem] at *; omega, by dsimp [q0] at *; omega, hst, by rw [hsub_eq]; exact hAl_new⟩
      · cases h_u
    | inr j0 =>
      dsimp [R5CrossSlot] at hu_base hv_not
      rcases hpair with ⟨h_u, rfl⟩ | ⟨h_u, rfl⟩
      · cases h_u
      · cases h_u
        have hj0_sy : R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) j := hu_base
        dsimp [R5CrossSlot, R5CrossSY] at hu_base
        dsimp [R5CrossSlot, R5CrossSX] at hv_not
        have hj0_rem : rem ≤ j.val := hu_base.1
        have hj0_q0 : j.val < q0 := hu_base.2.1
        have hAl0 : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) (j.val - (x - d1N)) := hu_base.2.2.2
        clear hu_base
        by_cases hdp_ge1 : d₁ ≤ dp
        · exfalso; dsimp [d1N, rem] at *; omega
        by_cases hdp_gt0 : d₀ < dp
        · exact absurd hfc (hno_bet_fmc dp hdp_gt0 (by omega))
        by_cases hdp_gt : -(((j.val - (x - d1N) : Nat) : Int)) < dp
        · exfalso
          apply hv_not
          refine ⟨⟨?_, ?_⟩, j, dp, hj0_sy, hfc, hrel_dp, by omega, hdp_gt⟩
          · dsimp [d1N, rem] at *; omega
          · dsimp [d1N, d0N, q0] at *; omega
        · let δ := j.val - (x - d1N)
          have hdp_le : dp ≤ -(δ : Int) := by omega
          have hj0_eq : (x - d1N) + δ = j.val := by dsimp [δ]; omega
          have hy_hit : 0 ≤ (((x - d1N) + δ : Nat) : Int) + dp ∧
              (((x - d1N) + δ : Nat) : Int) + dp < ((mX - q0 : Nat) : Int) := by
            rw [hj0_eq]
            dsimp [q0, d1N, d0N, rem] at *
            omega
          exact r5_blocksCross_of_aligned_neg_delta hd0_0 hd01 hd1_M hd0star hd1star hAl0 hfc hdp_le hy_hit

theorem r5_blocksCross_reduce {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hfm_gt : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  have hrem_ge : 2 * dstar + 1 ≤ rem := (r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star).2.1
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  have hrem_pos : 0 < rem := by have := hinv.hd1; omega
  have hmY_ge : 2 * dstar + 1 ≤ mY := hinv.hmY
  rcases r5_blocksCross_direct hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt hc hbc with
    hb2_dir | ⟨hd_gt0, hd_lt, x, hx, y, hy, hx_ge1, hrel, hw⟩
  · exact hb2_dir
  by_cases hd0_eq : d₀ = 0
  · exact r5_blocksCross_d0_eq_0 hd0_eq hd1_M hd0star hd1star hbc hd_gt0 hd_lt hx hy hx_ge1 hrel hw
  have hd0_pos : 0 < d₀ := by omega
  have hd0N_pos : 0 < d0N := by dsimp [d0N]; omega
  let s1 := (d₁ - delta).toNat
  have hs1_pos : 0 < s1 := by dsimp [s1]; omega
  have hy_eq : y = (x - d1N) + s1 := by dsimp [d1N, s1] at hx_ge1 ⊢; omega
  by_cases hallY : ∀ j : Fin mY, Y j = .star ∨ Y j = .col c
  · have hy_has_c : ∃ j : Fin mY, Y j = .col c := by
      rcases hw with ⟨_, hyc⟩ | ⟨hxc, _⟩
      · exact ⟨⟨y, hy⟩, hyc⟩
      · have h1x := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
        exact ⟨⟨x - d1N, by dsimp [d1N] at *; omega⟩, by rw [← h1x]; exact hxc⟩
    exact r5_blocks1_Y_of_only_c hinv hallY hy_has_c
  have hdiff_Y : ∃ j : Fin mY, Y j ≠ .star ∧ Y j ≠ .col c :=
    Classical.byContradiction fun h => hallY fun j =>
      Classical.byContradiction fun hj => h ⟨j, fun hs => hj (Or.inl hs), fun hc' => hj (Or.inr hc')⟩
  by_cases hcover : mY - s1 ≤ rem ∨ q0 ≤ rem + s1
  · exact r5_blocksCross_b1Y_of_cover hd0_0 hd01 hd1_M hd0star hd1star hbc hd_gt0 hd_lt hx hy hx_ge1 hrel hw hcover
  have hrem_s1_lt_mY : rem + s1 < mY := by omega
  have hrem_s1_lt_q0 : rem + s1 < q0 := by omega
  have hy_lt_q0 : y < q0 := by dsimp [rem, d1N] at hrem_s1_lt_q0 hx ⊢; omega
  let s0 := (delta - d₀).toNat
  have hs0_pos : 0 < s0 := by dsimp [s0]; omega
  rcases r5_blocksCross_b1Y_s0_or_fmY hd0_0 hd01 hd1_M hd0star hbc hd_gt0 hd_lt with
    hb2_s0 | hfmY_s0
  · exact hb2_s0
  have hys0_ge : mY ≤ y + s0 :=
    r5_blocksCross_y_add_s0_ge_mY hd0_0 hd01 hd1_M hd0star hd1star hd_gt0 hd_lt hfmY_s0 hx hy hx_ge1 hrel hw
  let k0 := s1 / s0
  by_cases hy_sub_lt : y - k0 * s0 < rem
  · exact r5_blocksCross_d0_plus_s1_sub_ks0 hd0_0 hd01 hd1_M hd0star hd1star hbc hd_gt0 hd_lt hfmY_s0 hx hy hx_ge1 hrel hw (Nat.le_of_lt hrem_s1_lt_mY) (Nat.div_mul_le_self s1 s0) hy_sub_lt
  have hy_sub_ge : rem ≤ y - k0 * s0 := by omega
  have hk0s0_le : k0 * s0 ≤ s1 := Nat.div_mul_le_self s1 s0
  have hy_ge_rem : rem ≤ y := by omega
  by_cases hy_ge_mul : (k0 + 1) * s0 ≤ y
  · have hs1_lt_mul : s1 < (k0 + 1) * s0 := by
      dsimp [k0]
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ s1 hs0_pos
    have hmul_lt_mY : (k0 + 1) * s0 < mY := Nat.lt_of_le_of_lt hy_ge_mul hy
    exact r5_blocksCross_of_fmY_ge_s1 hd0_0 hd01 hd1_M hd0star hd1star hbc hd_gt0 hd_lt
      (r5_fmY_mul hfmY_s0 (k0 + 1)) hx hy hx_ge1 hrel hw (Nat.le_of_lt hs1_lt_mul) hy_ge_mul (Nat.le_of_lt hrem_s1_lt_mY)
  have hy_lt_mul : y < (k0 + 1) * s0 := by omega
  by_cases hfm_ge_close : ∃ p, 0 < p ∧ p < mY ∧ FullMatch1 Y p ∧ s1 ≤ p ∧ p ≤ y
  · rcases hfm_ge_close with ⟨p, hp0, hpmY, hfmp, hs1p, hpy⟩
    exact r5_blocksCross_of_fmY_ge_s1 hd0_0 hd01 hd1_M hd0star hd1star hbc hd_gt0 hd_lt hfmp hx hy hx_ge1 hrel hw hs1p hpy (Nat.le_of_lt hrem_s1_lt_mY)
  by_cases hfm_lt_close : ∃ p, 0 < p ∧ p < s1 ∧ FullMatch1 Y p ∧ p ≤ rem
  · rcases hfm_lt_close with ⟨p, hp0, hps1, hfmp, hprem⟩
    exact r5_blocksCross_fmY_lt_s1 hd0_0 hd01 hd1_M hd0star hd1star hbc hd_gt0 hd_lt hx hy hx_ge1 hrel hw (Nat.le_of_lt hrem_s1_lt_mY) hp0 hps1 hprem hfmp
  by_cases hyp_mod_close : ∃ p, 0 < p ∧ p < mY ∧ FullMatch1 Y p ∧ y % p < rem ∧ s1 ≤ (y / p) * p
  · rcases hyp_mod_close with ⟨p, hp0, hpmY, hfmp, hmod, hmul⟩
    have hmul_le_y : (y / p) * p ≤ y := by rw [Nat.mul_comm]; exact Nat.mul_div_le y p
    have hmul_lt_mY : (y / p) * p < mY := Nat.lt_of_le_of_lt hmul_le_y hy
    exact r5_blocksCross_of_fmY_ge_s1 hd0_0 hd01 hd1_M hd0star hd1star hbc hd_gt0 hd_lt
      (r5_fmY_mul hfmp (y / p)) hx hy hx_ge1 hrel hw hmul hmul_le_y (Nat.le_of_lt hrem_s1_lt_mY)
  by_cases hb1Y_s1 : Blocks1 Y c s1
  · exact Or.inr (Or.inl ⟨s1, hb1Y_s1⟩)
  -- Define S_base and S using R5CrossSY / R5CrossSX
  let S_base : VSlot mX mY → Prop := fun u => match u with
    | .inl i => R5CrossSX X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) i
    | .inr j => R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) j
  let S : VSlot mX mY → Prop := fun u => R5CrossReachIn X Y S_base (.inr ⟨y, hy⟩) u
  have hy_al : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) s1 :=
    r5_yAligned_init (by omega) hd1star hbc hd_lt hx hy hx_ge1 hrel hw hrem_s1_lt_mY
  have hy_sub_eq : y - (x - d1N) = s1 := by omega
  have hy_in_base : S_base (.inr ⟨y, hy⟩) := by
    refine ⟨hy_ge_rem, hy_lt_q0, fun hx_st => ?_, by rw [hy_sub_eq]; exact hy_al⟩
    have hxmin := hinv.hmin.2 (.inl ⟨x, hx⟩) hx_st
    dsimp [vslotDist2, slotDist] at hxmin
    have : dstar ≤ mX - 1 - x := Nat.le_trans hxmin (Nat.min_le_right _ _)
    dsimp [rem, d1N] at hrem_s1_lt_mY ⊢
    omega
  have hy_in_S : S (.inr ⟨y, hy⟩) := R5CrossReachIn.refl (.inr ⟨y, hy⟩) hy_in_base
  have hexit : ∃ u v, S u ∧ FullMatchEdge X Y u v ∧ ¬ S_base v := by
    have hS_imp_base : ∀ u, S u → S_base u := fun u hu => r5CrossReachIn_target hu
    have hex_S : ∃ u v, S u ∧ FullMatchEdge X Y u v ∧ ¬ S v := by
      by_cases hx_st : X ⟨x, hx⟩ = .star
      · have hy_col : Y ⟨y, hy⟩ = .col c := by
          rcases hw with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hb
          · rw [hx_st] at ha; cases ha
        have hcol_y : pairAt X Y (.inr ⟨y, hy⟩) = .col c₀ ∨
            pairAt X Y (.inr ⟨y, hy⟩) = .col c₁ ∨
            pairAt X Y (.inr ⟨y, hy⟩) = .col c₂ ∨
            pairAt X Y (.inr ⟨y, hy⟩) = .col c₃ := by
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl <;> simp [hy_col]
        have hno_shell : ∀ u, S u → ¬ vslotDist2 mX mY u ≤ dstar := by
          intro u hu
          have hb := hS_imp_base u hu
          cases u with
          | inl i =>
            have hx_sub_ge : dstar ≤ x - d1N := by
              have h1x := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
              have hyst : Y ⟨x - d1N, by dsimp [d1N] at *; omega⟩ = .star := by rw [← h1x]; exact hx_st
              have hmin_y := hinv.hmin.2 (.inr ⟨x - d1N, by dsimp [d1N] at *; omega⟩) hyst
              dsimp [vslotDist2, slotDist] at hmin_y
              exact Nat.le_trans hmin_y (Nat.min_le_left _ _)
            dsimp [S_base, R5CrossSX] at hb
            dsimp [vslotDist2, slotDist]
            have : mX - d1N ≤ mX - 1 - i.val := by omega
            omega
          | inr j =>
            dsimp [S_base, R5CrossSY] at hb
            dsimp [vslotDist2, slotDist]
            have hdj := hb.2.2.1 hx_st
            omega
        exact r5_reach2_escape_from_S S hy_in_S (hinv.hreach (.inr ⟨y, hy⟩) hcol_y) hno_shell
      · have hy_st : Y ⟨y, hy⟩ = .star := by
          rcases hw with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact absurd ha hx_st
          · exact hb
        obtain ⟨i₁, j₁, hrel1, hxi₁, hyj₁⟩ := hd1star.2
        have hst_i1 : pairAt X Y (.inl i₁) = .star := hxi₁
        have hi1_not : ¬ S (.inl i₁) := by
          intro hS_i1
          have hb := hS_imp_base _ hS_i1
          dsimp [S_base, R5CrossSX] at hb
          omega
        exact r5_starConn_escape_from_S S hy_in_S hi1_not
          (hinv.hsconn (.inr ⟨y, hy⟩) (.inl i₁) hy_st hst_i1)
    rcases hex_S with ⟨u, v, hu, he, hv_notS⟩
    refine ⟨u, v, hu, he, fun hv_base => hv_notS (R5CrossReachIn.step hu he hv_base)⟩
  rcases hexit with ⟨u, v, hu, he, hv_not⟩
  have hu_base : S_base u := r5CrossReachIn_target hu
  exact r5_aligned_step_out hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt
    (x := x) (hx := hx) hx_ge1 hu_base he hv_not

theorem r5_blocks1_X_reduce {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hfm_gt : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hbx : Blocks1 X c s) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  let d0N := d₀.toNat
  let d1N := d₁.toNat
  let q0 := d1N - d0N
  let rem := mX - d1N
  have hrem := r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star
  have hd1_lt : d1N < mX := hrem.1
  have hrem_ge : 2 * dstar + 1 ≤ rem := hrem.2.1
  have hd0_lt_d1 : d0N < d1N := by dsimp [d0N, d1N]; omega
  rcases r5_blocks1_X_direct hd0_0 hd01 hd1_M hd0star hd1star hbx with
    hb2_dir | ⟨hs_lt, j, hj, hjs_sub, hj_lt1, hsplit, hw⟩
  · exact hb2_dir
  by_cases hitL : d0N ≤ j ∧ j < d0N + mY
  · exact r5_blocksCross_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt hc
      (r5_blocksCross_of_hit_d0_L hbx hd0_0 hd0star.1 hj hitL hw)
  by_cases hitR : d0N ≤ j + s ∧ j + s < d0N + mY
  · exact r5_blocksCross_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt hc
      (r5_blocksCross_of_hit_d0_R hbx hd0_0 hd01 hd0star.1 hj hitR hw)
  have hj_lt0 : j < d0N := by
    by_cases hle : d0N ≤ j
    · exfalso
      have hgapL : d0N + mY ≤ j := by omega
      rcases hw with ⟨hj_st, _⟩ | ⟨hj_col, _⟩
      · exact absurd hj_st (r5_gap_nostar hinv hd0_0 hd1_M hd1_lt hd1star hno_bet hfm_gt
          ⟨j, by omega⟩ hgapL hj_lt1)
      · have hcol : pairAt X Y (.inl ⟨j, by omega⟩) = .col c₀ ∨
            pairAt X Y (.inl ⟨j, by omega⟩) = .col c₁ ∨
            pairAt X Y (.inl ⟨j, by omega⟩) = .col c₂ ∨
            pairAt X Y (.inl ⟨j, by omega⟩) = .col c₃ := by
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl <;> simp [hj_col]
        exact absurd (hinv.hreach (.inl ⟨j, by omega⟩) hcol)
          (r5_gap_unreachable hinv hd0_0 hd1_M hd1_lt hrem_ge hd1star hno_bet hfm_gt hgapL hj_lt1)
    · omega
  have hjs_ge1 : d1N ≤ j + s := by
    have hrem_eq := hrem.2.2.2.2.2
    have hjs_ge_d0 : d0N ≤ j + s := by dsimp [d0N, d1N] at *; omega
    have hjs_ge_mY : d0N + mY ≤ j + s := by omega
    by_cases hlt1 : j + s < d1N
    · exfalso
      rcases hw with ⟨_, hjs_col⟩ | ⟨_, hjs_st⟩
      · have hcol : pairAt X Y (.inl ⟨j + s, hj⟩) = .col c₀ ∨
            pairAt X Y (.inl ⟨j + s, hj⟩) = .col c₁ ∨
            pairAt X Y (.inl ⟨j + s, hj⟩) = .col c₂ ∨
            pairAt X Y (.inl ⟨j + s, hj⟩) = .col c₃ := by
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl <;> simp [hjs_col]
        exact absurd (hinv.hreach (.inl ⟨j + s, hj⟩) hcol)
          (r5_gap_unreachable hinv hd0_0 hd1_M hd1_lt hrem_ge hd1star hno_bet hfm_gt hjs_ge_mY hlt1)
      · exact absurd hjs_st (r5_gap_nostar hinv hd0_0 hd1_M hd1_lt hd1star hno_bet hfm_gt
          ⟨j + s, hj⟩ hjs_ge_mY hlt1)
    · omega
  let x := j + s
  have hx : x < mX := hj
  have hx_ge1 : d1N ≤ x := hjs_ge1
  let S_base : VSlot mX mY → Prop := fun u => match u with
    | .inl i => i.val = j ∨ R5CrossSX X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) i
    | .inr j' => R5CrossSY X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) j'
  let S : VSlot mX mY → Prop := fun u => R5CrossReachIn X Y S_base (.inl ⟨j, by omega⟩) u
  have hj_in_base : S_base (.inl ⟨j, by omega⟩) := Or.inl rfl
  have hj_in_S : S (.inl ⟨j, by omega⟩) := R5CrossReachIn.refl (.inl ⟨j, by omega⟩) hj_in_base
  have hexit : ∃ u v, S u ∧ FullMatchEdge X Y u v ∧ ¬ S_base v := by
    have hS_imp_base : ∀ u, S u → S_base u := fun u hu => r5CrossReachIn_target hu
    have hex_S : ∃ u v, S u ∧ FullMatchEdge X Y u v ∧ ¬ S v := by
      by_cases hj_col : X ⟨j, by omega⟩ = .col c
      · have hx_st : X ⟨x, hx⟩ = .star := by
          rcases hw with ⟨ha, _⟩ | ⟨_, hb⟩
          · rw [hj_col] at ha; cases ha
          · exact hb
        have hcol_j : pairAt X Y (.inl ⟨j, by omega⟩) = .col c₀ ∨
            pairAt X Y (.inl ⟨j, by omega⟩) = .col c₁ ∨
            pairAt X Y (.inl ⟨j, by omega⟩) = .col c₂ ∨
            pairAt X Y (.inl ⟨j, by omega⟩) = .col c₃ := by
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl <;> simp [hj_col]
        have hx_sub_ge : dstar ≤ x - d1N := by
          have h1x := hd1star.1.2 x hx (x - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N]; omega)
          have hyst : Y ⟨x - d1N, by dsimp [d1N] at *; omega⟩ = .star := by rw [← h1x]; exact hx_st
          have hmin_y := hinv.hmin.2 (.inr ⟨x - d1N, by dsimp [d1N] at *; omega⟩) hyst
          dsimp [vslotDist2, slotDist] at hmin_y
          exact Nat.le_trans hmin_y (Nat.min_le_left _ _)
        have hno_shell : ∀ u, S u → ¬ vslotDist2 mX mY u ≤ dstar := by
          intro u hu
          have hb := hS_imp_base u hu
          cases u with
          | inl i =>
            dsimp [S_base] at hb
            rcases hb with hi_j | hi_sx
            · dsimp [vslotDist2, slotDist]
              have : dstar < j := by dsimp [x, d1N] at hx_sub_ge hs_lt ⊢; omega
              omega
            · dsimp [R5CrossSX] at hi_sx
              dsimp [vslotDist2, slotDist]
              have : mX - d1N ≤ mX - 1 - i.val := by omega
              omega
          | inr j' =>
            dsimp [S_base, R5CrossSY] at hb
            dsimp [vslotDist2, slotDist]
            have hdj := hb.2.2.1 hx_st
            omega
        exact r5_reach2_escape_from_S S hj_in_S (hinv.hreach (.inl ⟨j, by omega⟩) hcol_j) hno_shell
      · have hj_st : X ⟨j, by omega⟩ = .star := by
          rcases hw with ⟨ha, _⟩ | ⟨hb, _⟩
          · exact ha
          · exact absurd hb hj_col
        obtain ⟨i₁, j₁, hrel1, hxi₁, hyj₁⟩ := hd1star.2
        have hst_i1 : pairAt X Y (.inl i₁) = .star := hxi₁
        have hi1_not : ¬ S (.inl i₁) := by
          intro hS_i1
          have hb := hS_imp_base _ hS_i1
          dsimp [S_base, R5CrossSX] at hb
          omega
        exact r5_starConn_escape_from_S S hj_in_S hi1_not
          (hinv.hsconn (.inl ⟨j, by omega⟩) (.inl i₁) hj_st hst_i1)
    rcases hex_S with ⟨u, v, hu, he, hv_notS⟩
    refine ⟨u, v, hu, he, fun hv_base => hv_notS (R5CrossReachIn.step hu he hv_base)⟩
  rcases hexit with ⟨u, v, hu, he, hv_not⟩
  have hu_base : S_base u := r5CrossReachIn_target hu
  have hv_not_mid : ¬ R5CrossSlot X Y c dstar d0N d1N x hx (by dsimp [d1N]; exact hx_ge1) v := by
    intro hmid
    apply hv_not
    cases v with
    | inl i => exact Or.inr hmid
    | inr j' => exact hmid
  cases u with
  | inr j' =>
    have hu_mid : R5CrossSlot X Y c dstar d0N d1N x hx hx_ge1 (.inr j') := hu_base
    exact r5_aligned_step_out hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt
      hx_ge1 hu_mid he hv_not_mid
  | inl i0 =>
    dsimp [S_base] at hu_base
    rcases hu_base with hi0_j | hi0_sx
    · rcases he with ⟨ia, ib, px, hpx_pos, hfmX, hid_i, hpair⟩ |
          ⟨ja, jb, p, hp_pos, hfmY, hid_j, hpair⟩ |
          ⟨i, j', dp, hfc, hrel_dp, hpair⟩
      · have hpx_gt : d₁ < (px : Int) := hfm_gt px hpx_pos hfmX
        rcases hpair with ⟨h_u, rfl⟩ | ⟨h_u, rfl⟩
        · have hi_eq : ia.val = j := (congrArg Fin.val (Sum.inl.inj h_u)).symm.trans hi0_j
          have hjpx : j + px < mX := by have := ib.isLt; omega
          exact r5_blocks1_X_add_px hd0_0 hd01 hd1_M hd0star hd1star hbx hs_lt hj hj_lt0 hjs_ge1 hw
            (by omega) hfmX hjpx
        · have hi_eq : ib.val = j := (congrArg Fin.val (Sum.inl.inj h_u)).symm.trans hi0_j
          exfalso; dsimp [d0N, d1N] at *; omega
      · rcases hpair with ⟨h_u, _⟩ | ⟨h_u, _⟩ <;> cases h_u
      · rcases hpair with ⟨h_u, rfl⟩ | ⟨h_u, rfl⟩
        · have hi_eq : i.val = j := (congrArg Fin.val (Sum.inl.inj h_u)).symm.trans hi0_j
          have hrel_j : (j : Int) - dp = (j'.val : Int) := by omega
          by_cases hdp_nn : 0 ≤ dp
          · have hj_hit : dp.toNat ≤ j ∧ j < dp.toNat + mY := by
              have := j'.isLt; omega
            exact r5_blocksCross_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt hc
              (r5_blocksCross_of_hit_d0_L hbx hdp_nn hfc hj hj_hit hw)
          · have hdp_neg : dp < 0 := by omega
            by_cases hbnd : (mY : Int) + (s : Int) + dp ≤ (mX : Int)
            · exact r5_blocks1_X_neg_delta hd0_0 hd01 hd1_M hd1star hbx hs_lt hj hjs_ge1 hw
                hdp_neg hfc (by have := j'.isLt; omega) hbnd
            · let a := (-dp).toNat
              let δ := d1N + a - s
              have hrem_lt : rem + δ < mY := by dsimp [rem, δ, a, d1N]; omega
              have hAl_y : R5YAligned X Y c d1N x hx (by dsimp [d1N]; exact hx_ge1) δ := by
                refine ⟨by dsimp [δ, a, d1N] at *; omega, hrem_lt, fun k hk => ?_, ?_⟩
                · have hkd1 : k + d1N < mX := by dsimp [rem, d1N] at hk; omega
                  have hks_sub : k + d1N - s < mX := by dsimp [d1N] at *; omega
                  have hkd_mY : k + δ < mY := by dsimp [δ, rem, d1N] at hrem_lt hk ⊢; omega
                  have h0 := hd1star.1.2 (k + d1N) hkd1 k (by omega) (by dsimp [d1N]; omega)
                  have h1 := hbx.2.2.1 (k + d1N - s) (by dsimp [d1N] at hs_lt hkd1 ⊢; omega)
                  have hidx_s : (⟨(k + d1N - s) + s, by dsimp [d1N] at hs_lt hkd1 ⊢; omega⟩ : Fin mX) =
                      ⟨k + d1N, hkd1⟩ := Fin.ext (by dsimp [d1N] at hs_lt ⊢; omega)
                  rw [hidx_s] at h1
                  have h2 := hfc.2 (k + d1N - s) hks_sub (k + δ) hkd_mY (by dsimp [δ, a, d1N]; omega)
                  rw [h0, h2] at h1
                  refine ⟨h1.2.1, h1.1, ?_⟩
                  rcases h1.2.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact Or.inl h.symm
                  · exact Or.inr (Or.inr ⟨hb, ha⟩)
                  · exact Or.inr (Or.inl ⟨hb, ha⟩)
                · have h0 := hd1star.1.2 x hx (x - d1N) (by dsimp [x, d1N] at *; omega) (by dsimp [x, d1N]; omega)
                  have h2 := hfc.2 j (by omega) ((x - d1N) + δ)
                    (by dsimp [x, δ, a, d1N] at *; omega) (by dsimp [x, δ, a, d1N]; omega)
                  rw [← h0, ← h2]
                  rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact Or.inr ⟨hb, ha⟩
                  · exact Or.inl ⟨hb, ha⟩
              by_cases hj'_rem : j'.val < rem
              · exact r5_blocksCross_of_aligned_lt_rem hd0_0 hd01 hd1_M hd0star hAl_y
                  (by dsimp [x, δ, a, d1N] at hj'_rem hrel_j ⊢; omega)
              by_cases hj'_q0 : q0 ≤ j'.val
              · exact r5_blocksCross_of_aligned_back_lt_rem hd0_0 hd01 hd1_M hd0star hAl_y
                  (r5_fmY_q0 hd0_0 hd01 hd1_M hd0star.1 hd1star.1)
                  (by dsimp [d0N, d1N] at hd0_lt_d1; omega)
                  (by dsimp [x, δ, a, q0, d0N, d1N] at hj'_q0 hrel_j ⊢; omega)
                  (by have := j'.isLt; dsimp [x, δ, a, rem, d1N] at hrel_j ⊢; omega)
              · exfalso
                apply hv_not_mid
                dsimp [R5CrossSlot]
                have hj'_sub : j'.val - (x - d1N) = δ := by dsimp [x, δ, a, d1N] at *; omega
                refine ⟨by dsimp [rem] at *; omega, by dsimp [q0] at *; omega, fun hx_st => ?_,
                  by rw [hj'_sub]; exact hAl_y⟩
                have hxmin := hinv.hmin.2 (.inl ⟨x, hx⟩) hx_st
                dsimp [vslotDist2, slotDist] at hxmin
                have : dstar ≤ mX - 1 - x := Nat.le_trans hxmin (Nat.min_le_right _ _)
                dsimp [x, rem, δ, d1N] at hrem_lt hrel_j ⊢
                omega
        · cases h_u
    · have hu_mid : R5CrossSlot X Y c dstar d0N d1N x hx hx_ge1 (.inl i0) := hi0_sx
      exact r5_aligned_step_out hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt
        hx_ge1 hu_mid he hv_not_mid

theorem r5_blocks_reduce {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ ≤ (mX : Int) - mY) (hd1_M : (mX : Int) - mY < d₁)
    (hd0star : StarCrossShift X Y d₀) (hd1star : StarCrossShift X Y d₁)
    (hno_bet : ∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d)
    (hfm_gt : ∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))
    {c : Fin q} (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks2 X Y c) :
    Blocks2 (r5X' (d₁.toNat - d₀.toNat) X) Y c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact r5_blocks1_X_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt hc hbx
  · exact Or.inr (Or.inl ⟨s, hby⟩)
  · exact r5_blocksCross_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt hc hbc

/-- **`R5_StraddlePref` (`T5`)**: straddling prefix contraction of `X` keeping `[0, mX - (d₁ - d₀))` while leaving `Y` unchanged. -/
theorem rect_r5_straddle_pref_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (htrig : TriggerR5_StraddlePref X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨d₀, d₁, hd0_0, hd01, hd1_M, hd0star, hd1star, hno_bet, hfm_gt⟩
  let d0N : Nat := d₀.toNat
  let d1N : Nat := d₁.toNat
  let q0 : Nat := d1N - d0N
  have hrem := r5_rem_ge hinv.hmin hd0_0 hd01 hd1_M hd1star
  have hq0_pos : 0 < q0 := hrem.2.2.2.1
  have hmX' : 2 * dstar + 1 ≤ mX - q0 := hrem.2.2.2.2.1
  let X' := r5X' q0 X
  have hnq_new : ∀ u : VSlot (mX - q0) mY, pairAt X' Y u ≠ .qmark := by
    intro u
    cases u with
    | inl i =>
      dsimp [pairAt, X', r5X', r4Y']
      exact hinv.hnq (.inl ⟨i.val, by omega⟩)
    | inr j => exact hinv.hnq (.inr j)
  have hmin_new := r5_min_new hinv.hmin hd0_0 hd01 hd1_M hd0star hd1star
  have hreach_new : ∀ u : VSlot (mX - q0) mY,
      (pairAt X' Y u = .col c₀ ∨ pairAt X' Y u = .col c₁ ∨
       pairAt X' Y u = .col c₂ ∨ pairAt X' Y u = .col c₃) →
      SoftReach2 X' Y dstar u := by
    intro u hu
    apply r5_reach2_transfer hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt
    apply hinv.hreach
    cases u with
    | inl i => exact hu
    | inr j => exact hu
  have hsconn_new : ∀ u v : VSlot (mX - q0) mY,
      pairAt X' Y u = .star → pairAt X' Y v = .star → SoftStarConn X' Y u v :=
    fun u v hu hv => r5_starConn_transfer hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt hu hv
  have hstarX_new : ∃ i : Fin (mX - q0), X' i = .star := by
    rcases hd1star with ⟨hfc1, i₁, j₁, hij, hXi₁, _⟩
    have hi1_lt := i₁.isLt
    have hi1_ge : d1N ≤ i₁.val := by have := j₁.isLt; dsimp [d1N]; omega
    have hsf := r5_X_suffix_eq hd0_0 hd01 hd1_M hd0star.1 hfc1 hi1_ge hi1_lt
    refine ⟨⟨i₁.val - q0, hsf.1⟩, ?_⟩
    dsimp [X']
    rw [hsf.2]
    exact hXi₁
  have hs_inv : SoftRectInv X' Y dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := hmX'
      hmY := hinv.hmY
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
      hb0 := r5_blocks_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt (Or.inl rfl) hinv.hb0
      hb1 := r5_blocks_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt (Or.inr (Or.inl rfl)) hinv.hb1
      hb2 := r5_blocks_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt (Or.inr (Or.inr (Or.inl rfl))) hinv.hb2
      hb3 := r5_blocks_reduce hinv hd0_0 hd01 hd1_M hd0star hd1star hno_bet hfm_gt (Or.inr (Or.inr (Or.inr rfl))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX - q0, mY, X', Y, by omega, hstrict⟩

end WordOverlapProofs.Pair
