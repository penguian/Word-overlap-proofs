/-
  Two-sided rectangular multi-star contraction `R2_EmbSplice`:
    `0 ≤ d₁ < d₂ ≤ mX - mY`, `StarCrossShift X Y d₁`, `StarCrossShift X Y d₂`,
    no `StarCrossShift` strictly between `d₁` and `d₂`, and all `FullMatch1 X p` satisfy
    `d₂ < p ∧ mX - p < d₁ + mY`.
    Contraction: `X' = r2X' d1N (d2N - d1N) _ X` (splice `[d1N .. d2N - 1]`), `Y' = Y`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.TwoSidedMulti

namespace WordOverlapProofs.Pair

/-! ### Contraction `R2_EmbSplice`: Splice Definition, Gap Unreachability, and Transfers -/

def r2X' {mX q : Nat} (d1N q0 : Nat) (h : d1N + q0 ≤ mX) (X : PWord mX q) : PWord (mX - q0) q :=
  fun i => if _ : i.val < d1N then X ⟨i.val, by omega⟩ else X ⟨i.val + q0, by omega⟩

theorem r2X'_eq_left {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 + mY ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    {i : Nat} (hi : i < mX - q0) (hi_lt : i < d1N + mY) :
    r2X' d1N q0 (by omega) X ⟨i, hi⟩ = X ⟨i, by omega⟩ := by
  dsimp [r2X']
  split
  · rfl
  · rename_i h1
    have h_m : i - d1N < mY := by omega
    have ha := hfc2.2 (i + q0) (by omega) (i - d1N) h_m (by omega)
    have hb := hfc1.2 i (by omega) (i - d1N) h_m (by omega)
    exact ha.trans hb.symm

theorem r2X'_eq_right {mX q : Nat} (X : PWord mX q)
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    {i : Nat} (hi : i < mX - q0) (hi_ge : d1N ≤ i) :
    r2X' d1N q0 h X ⟨i, hi⟩ = X ⟨i + q0, by omega⟩ := by
  dsimp [r2X']
  split
  · omega
  · rfl

private theorem r2_no_cross_between {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    {d : Int} (hd_gt : d₁ < d) (hd_lt : d < d₂) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hstarY with ⟨j₀, hj₀⟩
  let i₀ : Nat := j₀.val + d.toNat
  have hi0_lt : i₀ < mX := by dsimp [i₀]; have := j₀.isLt; omega
  have heq := hfc.2 i₀ hi0_lt j₀.val j₀.isLt (by dsimp [i₀]; omega)
  exact hno_bet d hd_gt hd_lt ⟨hfc, ⟨i₀, hi0_lt⟩, j₀, by dsimp [i₀]; omega, heq.trans hj₀, hj₀⟩

private theorem r2_gap_unreachable {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {i : Fin mX} (hg1 : d₁.toNat + mY ≤ i.val) (hg2 : i.val < d₂.toNat) :
    ¬ Reach2 X Y dstar (.inl i) := by
  have hmY := hinv.hmY
  intro hr
  have hwalk : ∀ {w : VSlot mX mY}, Reach2 X Y dstar w →
      match w with
      | .inl x => ¬ (d₁.toNat + mY ≤ x.val ∧ x.val < d₂.toNat)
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
        · intro ⟨_, h2⟩; omega
      · rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · trivial
        · intro ⟨h1, h2⟩
          have hj_lt := j'.isLt
          exact r2_no_cross_between hinv.hstarY hd1_0 hd2_M hno_bet (by omega) (by omega) hfc
  exact hwalk hr ⟨hg1, hg2⟩

private theorem r2_gap_nostar {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    (i : Fin mX) (hg1 : d₁.toNat + mY ≤ i.val) (hg2 : i.val < d₂.toNat) :
    X i ≠ .star := by
  intro hi_st
  have hwalk : ∀ {w : VSlot mX mY}, StarConn X Y (.inl i) w →
      w = .inl i ∨
      ∃ d : Int, d₁ < d ∧ d < d₂ ∧ FullMatchCross X Y d := by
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
            omega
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
  · exact r2_no_cross_between hinv.hstarY hd1_0 hd2_M hno_bet hd1 hd2 hfc

theorem r2_min_new {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY) :
    HasMinStarDist2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y dstar := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hfc1' : FullMatchCross X Y (d1N : Int) := by
    have : (d1N : Int) = d₁ := by dsimp [d1N]; omega
    rw [this]; exact hfc1
  have hfc2' : FullMatchCross X Y ((d1N + q0 : Nat) : Int) := by
    have : ((d1N + q0 : Nat) : Int) = d₂ := by dsimp [d1N, d2N, q0]; omega
    rw [this]; exact hfc2
  have hmY := hinv.hmY
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => hinv.hmin.2 (.inr j) hj
  have hge_dstar : ∀ u : VSlot (mX - q0) mY,
      pairAt (r2X' d1N q0 (by dsimp [d1N, d2N, q0]; omega) X) Y u = .star →
      dstar ≤ vslotDist2 (mX - q0) mY u := by
    intro u hu
    cases u with
    | inr j => exact hminY j hu
    | inl i =>
      have hi_lt := i.isLt
      by_cases hi1 : i.val < d1N
      · have h_eq : r2X' d1N q0 (by dsimp [d1N, d2N, q0]; omega) X i = X ⟨i.val, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ := by
          dsimp [r2X']; split <;> first | rfl | contradiction
        rw [pairAt, h_eq] at hu
        have h1 := hminX ⟨i.val, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ hu
        dsimp [vslotDist2, slotDist] at h1 ⊢
        dsimp [d1N, d2N, q0] at hi1 hi_lt ⊢
        omega
      · have hi_ge : d1N ≤ i.val := by omega
        have h_eqR : r2X' d1N q0 (by dsimp [d1N, d2N, q0]; omega) X i =
            X ⟨i.val + q0, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ :=
          r2X'_eq_right X (by dsimp [d1N, d2N, q0]; omega) hi_lt hi_ge
        have hX_R : X ⟨i.val + q0, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ = .star := by
          rw [pairAt, h_eqR] at hu; exact hu
        have h2 := hminX ⟨i.val + q0, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ hX_R
        by_cases him : i.val < d1N + mY
        · have h_eqL : r2X' d1N q0 (by dsimp [d1N, d2N, q0]; omega) X i =
              X ⟨i.val, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ :=
            r2X'_eq_left (by dsimp [d1N, d2N, q0]; omega) hfc1' hfc2' hi_lt him
          have hX_L : X ⟨i.val, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ = .star := by
            rw [pairAt, h_eqL] at hu; exact hu
          have h1 := hminX ⟨i.val, by dsimp [d1N, d2N, q0] at hi_lt ⊢; omega⟩ hX_L
          dsimp [vslotDist2, slotDist] at h1 h2 ⊢
          dsimp [d1N, d2N, q0] at hi_lt ⊢
          omega
        · dsimp [vslotDist2, slotDist] at h2 ⊢
          dsimp [d1N, d2N, q0] at him hi_lt ⊢
          omega
  rcases hinv.hmin.1 with ⟨u, hust, hud⟩
  have hwit : ∃ u' : VSlot (mX - q0) mY,
      pairAt (r2X' d1N q0 (by dsimp [d1N, d2N, q0]; omega) X) Y u' = .star ∧
      vslotDist2 (mX - q0) mY u' ≤ dstar := by
    cases u with
    | inr j => exact ⟨.inr j, hust, hud ▸ Nat.le_refl _⟩
    | inl i =>
      have hi_lt := i.isLt
      by_cases hi1 : i.val < d1N + mY
      · refine ⟨.inl ⟨i.val, by dsimp [d1N, d2N, q0]; omega⟩, ?_, ?_⟩
        · dsimp [pairAt]
          rw [r2X'_eq_left (by dsimp [d1N, d2N, q0]; omega) hfc1' hfc2' (by dsimp [d1N, d2N, q0]; omega) hi1]
          exact hust
        · dsimp [vslotDist2, slotDist] at hud ⊢
          dsimp [d1N, d2N, q0] at hi1 ⊢
          omega
      · by_cases hi2 : d2N ≤ i.val
        · refine ⟨.inl ⟨i.val - q0, by dsimp [d1N, d2N, q0]; omega⟩, ?_, ?_⟩
          · dsimp [pairAt]
            rw [r2X'_eq_right X (by dsimp [d1N, d2N, q0]; omega) (by dsimp [d1N, d2N, q0]; omega) (by dsimp [d1N, d2N, q0] at hi2 ⊢; omega)]
            have hidx : (⟨i.val - q0 + q0, by dsimp [d1N, d2N, q0] at hi2 hi_lt ⊢; omega⟩ : Fin mX) = i :=
              Fin.ext (by dsimp [d1N, d2N, q0] at hi2 ⊢; omega)
            rw [hidx]; exact hust
          · dsimp [vslotDist2, slotDist] at hud ⊢
            dsimp [d1N, d2N, q0] at hi2 ⊢
            omega
        · exact absurd hust (r2_gap_nostar hinv hd1_0 hd2_M hno_bet hp_bnd i
            (by dsimp [d1N] at hi1; omega) (by dsimp [d2N] at hi2; omega))
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩

theorem r2_fmX_transfer {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 + mY ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p →
      ((d1N + q0 : Nat) : Int) < (p : Int) ∧ (mX : Int) - p < (d1N : Int) + mY)
    {p : Nat} (hp0 : 0 < p) (_hpm : p < mX) (hfm : FullMatch1 X p) :
    FullMatch1 (r2X' d1N q0 (by omega) X) (p - q0) := by
  have hpb := hp_bnd p hp0 hfm
  intro i hi
  have hi1 : i < d1N + mY := by omega
  have hi2 : d1N ≤ i + (p - q0) := by omega
  rw [r2X'_eq_left h hfc1 hfc2 (by omega) hi1]
  rw [r2X'_eq_right X (by omega) (by omega) hi2]
  have hidx : (⟨i + (p - q0) + q0, by omega⟩ : Fin mX) = ⟨i + p, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx]
  exact hfm i (by omega)

theorem r2_fmc_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 + mY ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    {d : Int} (hd : d ≤ (d1N : Int)) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r2X' d1N q0 (by omega) X) Y d := by
  intro x hx y hy hrel
  have hx_lt : x < d1N + mY := by omega
  rw [r2X'_eq_left h hfc1 hfc2 hx hx_lt]
  exact hfc.2 x (by omega) y hy hrel

theorem r2_fmc_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    {d : Int} (hd : ((d1N + q0 : Nat) : Int) ≤ d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r2X' d1N q0 h X) Y (d - (q0 : Int)) := by
  intro x hx y hy hrel
  have hx_ge : d1N ≤ x := by omega
  rw [r2X'_eq_right X h hx hx_ge]
  exact hfc.2 (x + q0) (by omega) y hy (by omega)

private def R2ReachProp {mX mY q : Nat} (dstar d1N q0 : Nat) (h : d1N + q0 + mY ≤ mX)
    (X : PWord mX q) (Y : PWord mY q) : VSlot mX mY → Prop
  | .inl i =>
      (∀ hi1 : i.val < d1N + mY, SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inl ⟨i.val, by omega⟩)) ∧
      (∀ hi2 : d1N + q0 ≤ i.val, SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inl ⟨i.val - q0, by omega⟩)) ∧
      ¬ (d1N + mY ≤ i.val ∧ i.val < d1N + q0)
  | .inr j => SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inr j)

theorem r2_reach2_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    (hnq_new : ∀ u : VSlot (mX - (d₂.toNat - d₁.toNat)) mY,
      pairAt (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y u ≠ .qmark) :
    ∀ u : VSlot (mX - (d₂.toNat - d₁.toNat)) mY,
      (pairAt (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y u = .col c₀ ∨
       pairAt (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y u = .col c₁ ∨
       pairAt (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y u = .col c₂ ∨
       pairAt (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y u = .col c₃) →
      SoftReach2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y dstar u := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hbnd : d1N + q0 + mY ≤ mX := by dsimp [d1N, d2N, q0]; omega
  have hfc1' : FullMatchCross X Y (d1N : Int) := by
    have : (d1N : Int) = d₁ := by dsimp [d1N]; omega
    rw [this]; exact hfc1
  have hfc2' : FullMatchCross X Y ((d1N + q0 : Nat) : Int) := by
    have : ((d1N + q0 : Nat) : Int) = d₂ := by dsimp [d1N, d2N, q0]; omega
    rw [this]; exact hfc2
  have hmY := hinv.hmY
  have hq0_pos : 0 < q0 := by dsimp [d1N, d2N, q0]; omega
  have hfmY_q0 : ∀ (hq0_lt : q0 < mY), FullMatch1 Y q0 := fun hq0_lt j hj => by
    have h1 := hfc2'.2 (j + (d1N + q0)) (by omega) j (by omega) (by omega)
    have h2 := hfc1'.2 (j + (d1N + q0)) (by omega) (j + q0) (by omega) (by omega)
    exact h1.symm.trans h2
  have hbridge_lr : ∀ {x : Nat} (hx1 : x < d1N + mY) (hx2 : d1N + q0 ≤ x),
      SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inl ⟨x - q0, by omega⟩) →
      SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inl ⟨x, by omega⟩) := by
    intro x hx1 hx2 hr
    have hq0_lt : q0 < mY := by omega
    have hfmY := hfmY_q0 hq0_lt
    have he1 : SoftEdge (r2X' d1N q0 (by omega) X) Y (.inl ⟨x - q0, by omega⟩) (.inr ⟨x - (d1N + q0), by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
        r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have hr1 : SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftReach2.step _ _ hr he1 (hnq_new _)
    have he2 : SoftEdge (r2X' d1N q0 (by omega) X) Y (.inr ⟨x - (d1N + q0), by omega⟩) (.inr ⟨x - d1N, by omega⟩) :=
      Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩, q0, hq0_pos, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have hr2 : SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inr ⟨x - d1N, by omega⟩) :=
      SoftReach2.step _ _ hr1 he2 (hnq_new _)
    have he3 : SoftEdge (r2X' d1N q0 (by omega) X) Y (.inr ⟨x - d1N, by omega⟩) (.inl ⟨x, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x, by omega⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
        r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    exact SoftReach2.step _ _ hr2 he3 (hnq_new _)
  have hbridge_rl : ∀ {x : Nat} (hx1 : x < d1N + mY) (hx2 : d1N + q0 ≤ x),
      SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inl ⟨x, by omega⟩) →
      SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inl ⟨x - q0, by omega⟩) := by
    intro x hx1 hx2 hr
    have hq0_lt : q0 < mY := by omega
    have hfmY := hfmY_q0 hq0_lt
    have he1 : SoftEdge (r2X' d1N q0 (by omega) X) Y (.inl ⟨x, by omega⟩) (.inr ⟨x - d1N, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x, by omega⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
        r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have hr1 : SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inr ⟨x - d1N, by omega⟩) :=
      SoftReach2.step _ _ hr he1 (hnq_new _)
    have he2 : SoftEdge (r2X' d1N q0 (by omega) X) Y (.inr ⟨x - d1N, by omega⟩) (.inr ⟨x - (d1N + q0), by omega⟩) :=
      Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩, q0, hq0_pos, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    have hr2 : SoftReach2 (r2X' d1N q0 (by omega) X) Y dstar (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftReach2.step _ _ hr1 he2 (hnq_new _)
    have he3 : SoftEdge (r2X' d1N q0 (by omega) X) Y (.inr ⟨x - (d1N + q0), by omega⟩) (.inl ⟨x - q0, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
        r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    exact SoftReach2.step _ _ hr2 he3 (hnq_new _)
  have hreach_prop : ∀ {u : VSlot mX mY}, Reach2 X Y dstar u →
      R2ReachProp dstar d1N q0 (by omega) X Y u := by
    intro u hr
    induction hr with
    | shell u _ hud =>
      cases u with
      | inr j => exact SoftReach2.shell (.inr j) (hnq_new (.inr j)) hud
      | inl i =>
        have hi_lt := i.isLt
        refine ⟨fun hi1 => ?_, fun hi2 => ?_, fun ⟨hg1, hg2⟩ => ?_⟩
        · refine SoftReach2.shell (.inl ⟨i.val, by dsimp [d1N, d2N, q0] at hi1 ⊢; omega⟩) (hnq_new _) ?_
          dsimp [vslotDist2, slotDist] at hud ⊢; dsimp [d1N, d2N, q0] at hi1 ⊢; omega
        · refine SoftReach2.shell (.inl ⟨i.val - q0, by dsimp [d1N, d2N, q0] at hi2 ⊢; omega⟩) (hnq_new _) ?_
          dsimp [vslotDist2, slotDist] at hud ⊢; dsimp [d1N, d2N, q0] at hi2 ⊢; omega
        · dsimp [vslotDist2, slotDist] at hud; dsimp [d1N, d2N, q0] at hg1 hg2; omega
    | step u v _ hedge _ ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := r2_fmX_transfer hbnd hfc1' hfc2'
          (fun p hp0 hfm => by
            have := hp_bnd p hp0 hfm
            dsimp [d1N, d2N, q0]; omega) hp0 (by have := i₂.isLt; omega) hfm
        have hi1_lt : i₁.val < d1N + mY := by have := i₂.isLt; dsimp [d1N]; omega
        have hi2_ge : d1N + q0 ≤ i₂.val := by dsimp [d1N, d2N, q0]; omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hst := SoftReach2.step _ _ (ih.1 hi1_lt)
            (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q0, by dsimp [d1N, d2N, q0] at hi2_ge ⊢; omega⟩,
              p - q0, by dsimp [d1N, d2N, q0]; omega, hfm', by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
            (hnq_new _)
          refine ⟨fun hi2_lt => hbridge_lr hi2_lt hi2_ge hst, fun _ => hst, fun ⟨_, hbad⟩ => by omega⟩
        · have hst := SoftReach2.step _ _ (ih.2.1 hi2_ge)
            (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q0, by dsimp [d1N, d2N, q0] at hi2_ge ⊢; omega⟩,
              p - q0, by dsimp [d1N, d2N, q0]; omega, hfm', by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            (hnq_new _)
          refine ⟨fun _ => hst, fun hi1_ge => hbridge_rl hi1_lt hi1_ge hst, fun ⟨hbad, _⟩ => by omega⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · have hnot_bet : ¬ (d₁ < d ∧ d < d₂) := fun ⟨h1, h2⟩ =>
          r2_no_cross_between hinv.hstarY hd1_0 hd2_M hno_bet h1 h2 hfc
        have hj_lt := j.isLt
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hdL : d ≤ (d1N : Int)
          · have hi1 : i.val < d1N + mY := by omega
            exact SoftReach2.step _ _ (ih.1 hi1)
              (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, j, d, r2_fmc_L hbnd hfc1' hfc2' hdL hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
              (hnq_new _)
          · have hdR : ((d1N + q0 : Nat) : Int) ≤ d := by dsimp [d1N, d2N, q0] at hdL hnot_bet ⊢; omega
            have hi2 : d1N + q0 ≤ i.val := by omega
            exact SoftReach2.step _ _ (ih.2.1 hi2)
              (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int), r2_fmc_R (by omega) hdR hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
              (hnq_new _)
        · by_cases hdL : d ≤ (d1N : Int)
          · have hi1 : i.val < d1N + mY := by omega
            have hst := SoftReach2.step _ _ ih
              (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, j, d, r2_fmc_L hbnd hfc1' hfc2' hdL hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
              (hnq_new _)
            exact ⟨fun _ => hst, fun hi2 => hbridge_rl hi1 hi2 hst, fun ⟨hbad, _⟩ => by omega⟩
          · have hdR : ((d1N + q0 : Nat) : Int) ≤ d := by dsimp [d1N, d2N, q0] at hdL hnot_bet ⊢; omega
            have hi2 : d1N + q0 ≤ i.val := by omega
            have hst := SoftReach2.step _ _ ih
              (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int), r2_fmc_R (by omega) hdR hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
              (hnq_new _)
            exact ⟨fun hi1 => hbridge_lr hi1 hi2 hst, fun _ => hst, fun ⟨_, hbad⟩ => by omega⟩
  intro u hu
  cases u with
  | inr j => exact hreach_prop (hinv.hreach (.inr j) hu)
  | inl i =>
    have hi_lt := i.isLt
    by_cases hi1 : i.val < d1N + mY
    · have hu' : pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₀ ∨ pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₂ ∨ pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₃ := by
        dsimp [pairAt] at hu ⊢
        rwa [r2X'_eq_left hbnd hfc1' hfc2' hi_lt hi1] at hu
      exact (hreach_prop (hinv.hreach (.inl ⟨i.val, by omega⟩) hu')).1 hi1
    · have hi_ge : d1N ≤ i.val := by omega
      have hu' : pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₀ ∨ pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₂ ∨ pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₃ := by
        dsimp [pairAt] at hu ⊢
        rwa [r2X'_eq_right X (by omega) hi_lt hi_ge] at hu
      have hres := (hreach_prop (hinv.hreach (.inl ⟨i.val + q0, by omega⟩) hu')).2.1 (by dsimp; omega)
      have hidx : (⟨i.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i := Fin.ext (by dsimp; omega)
      rwa [← hidx]

private def R2StarProp {mX mY q : Nat} (d1N q0 : Nat) (h : d1N + q0 + mY ≤ mX)
    (X : PWord mX q) (Y : PWord mY q) (u₀ : VSlot (mX - q0) mY) : VSlot mX mY → Prop
  | .inl i =>
      (∀ hi1 : i.val < d1N + mY, SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inl ⟨i.val, by omega⟩)) ∧
      (∀ hi2 : d1N + q0 ≤ i.val, SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inl ⟨i.val - q0, by omega⟩)) ∧
      ¬ (d1N + mY ≤ i.val ∧ i.val < d1N + q0)
  | .inr j => SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inr j)

theorem r2_starConn_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY) :
    ∀ u v : VSlot (mX - (d₂.toNat - d₁.toNat)) mY,
      pairAt (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y u = .star →
      pairAt (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y v = .star →
      SoftStarConn (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y u v := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hbnd : d1N + q0 + mY ≤ mX := by dsimp [d1N, d2N, q0]; omega
  have hfc1' : FullMatchCross X Y (d1N : Int) := by
    have : (d1N : Int) = d₁ := by dsimp [d1N]; omega
    rw [this]; exact hfc1
  have hfc2' : FullMatchCross X Y ((d1N + q0 : Nat) : Int) := by
    have : ((d1N + q0 : Nat) : Int) = d₂ := by dsimp [d1N, d2N, q0]; omega
    rw [this]; exact hfc2
  have hmY := hinv.hmY
  have hq0_pos : 0 < q0 := by dsimp [d1N, d2N, q0]; omega
  have hfmY_q0 : ∀ (hq0_lt : q0 < mY), FullMatch1 Y q0 := fun hq0_lt j hj => by
    have h1 := hfc2'.2 (j + (d1N + q0)) (by omega) j (by omega) (by omega)
    have h2 := hfc1'.2 (j + (d1N + q0)) (by omega) (j + q0) (by omega) (by omega)
    exact h1.symm.trans h2
  have hX_st_R : ∀ {x : Nat} (hx : x < mX) (hx2 : d1N + q0 ≤ x), X ⟨x, hx⟩ = .star →
      r2X' d1N q0 (by omega) X ⟨x - q0, by omega⟩ = .star := by
    intro x hx hx2 hst
    rw [r2X'_eq_right X (by omega) (by omega) (by omega)]
    have hidx : (⟨x - q0 + q0, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hst
  have hX_st_L : ∀ {x : Nat} (hx : x < mX) (hx1 : x < d1N + mY), X ⟨x, hx⟩ = .star →
      r2X' d1N q0 (by omega) X ⟨x, by omega⟩ = .star := by
    intro x hx hx1 hst
    rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hx1]
    exact hst
  have hbridge_lr : ∀ (u₀ : VSlot (mX - q0) mY) {x : Nat} (hx : x < mX) (hx1 : x < d1N + mY) (hx2 : d1N + q0 ≤ x),
      X ⟨x, hx⟩ = .star →
      SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inl ⟨x - q0, by omega⟩) →
      SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inl ⟨x, by omega⟩) := by
    intro u₀ x hx hx1 hx2 hst hsc
    have hq0_lt : q0 < mY := by omega
    have hfmY := hfmY_q0 hq0_lt
    have hYj1 : Y ⟨x - (d1N + q0), by omega⟩ = .star :=
      (hfc2'.2 x hx (x - (d1N + q0)) (by omega) (by omega)).symm.trans hst
    have hYj2 : Y ⟨x - d1N, by omega⟩ = .star :=
      (hfc1'.2 x hx (x - d1N) (by omega) (by omega)).symm.trans hst
    have hsc1 : SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftStarConn.step hsc (Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
        r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj1
    have hsc2 : SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inr ⟨x - d1N, by omega⟩) :=
      SoftStarConn.step hsc1 (Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩, q0,
        hq0_pos, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj2
    exact SoftStarConn.step hsc2 (Or.inr (Or.inr ⟨⟨x, by omega⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
      r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hX_st_L hx hx1 hst)
  have hbridge_rl : ∀ (u₀ : VSlot (mX - q0) mY) {x : Nat} (hx : x < mX) (hx1 : x < d1N + mY) (hx2 : d1N + q0 ≤ x),
      X ⟨x, hx⟩ = .star →
      SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inl ⟨x, by omega⟩) →
      SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inl ⟨x - q0, by omega⟩) := by
    intro u₀ x hx hx1 hx2 hst hsc
    have hq0_lt : q0 < mY := by omega
    have hfmY := hfmY_q0 hq0_lt
    have hYj1 : Y ⟨x - (d1N + q0), by omega⟩ = .star :=
      (hfc2'.2 x hx (x - (d1N + q0)) (by omega) (by omega)).symm.trans hst
    have hYj2 : Y ⟨x - d1N, by omega⟩ = .star :=
      (hfc1'.2 x hx (x - d1N) (by omega) (by omega)).symm.trans hst
    have hsc1 : SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inr ⟨x - d1N, by omega⟩) :=
      SoftStarConn.step hsc (Or.inr (Or.inr ⟨⟨x, by omega⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
        r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj2
    have hsc2 : SoftStarConn (r2X' d1N q0 (by omega) X) Y u₀ (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftStarConn.step hsc1 (Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩, q0,
        hq0_pos, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hYj1
    exact SoftStarConn.step hsc2 (Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
      r2_fmc_L hbnd hfc1' hfc2' (Int.le_refl _) hfc1', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hX_st_R hx hx2 hst)
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  have hinv_star : ∀ (u₀ : VSlot (mX - q0) mY) {a b : VSlot mX mY},
      R2StarProp d1N q0 (by omega) X Y u₀ a → StarConn X Y a b →
      R2StarProp d1N q0 (by omega) X Y u₀ b := by
    intro u₀ a b ha hsc
    induction hsc with
    | refl _ => exact ha
    | @step x y hcx hedge hwy ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := r2_fmX_transfer hbnd hfc1' hfc2'
          (fun p hp0 hfm => by have := hp_bnd p hp0 hfm; dsimp [d1N, d2N, q0]; omega)
          hp0 (by have := i₂.isLt; omega) hfm
        have hi1_lt : i₁.val < d1N + mY := by have := i₂.isLt; dsimp [d1N]; omega
        have hi2_ge : d1N + q0 ≤ i₂.val := by dsimp [d1N, d2N, q0]; omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hst := SoftStarConn.step (ih.1 hi1_lt)
            (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q0, by dsimp [d1N, d2N, q0] at hi2_ge ⊢; omega⟩,
              p - q0, by dsimp [d1N, d2N, q0]; omega, hfm', by dsimp [d1N, d2N, q0]; omega, Or.inl ⟨rfl, rfl⟩⟩)
            (hX_st_R i₂.isLt hi2_ge hwy)
          refine ⟨fun hi2_lt => hbridge_lr u₀ i₂.isLt hi2_lt hi2_ge hwy hst, fun _ => hst, fun ⟨_, hbad⟩ => by omega⟩
        · have hst := SoftStarConn.step (ih.2.1 hi2_ge)
            (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q0, by dsimp [d1N, d2N, q0] at hi2_ge ⊢; omega⟩,
              p - q0, by dsimp [d1N, d2N, q0]; omega, hfm', by dsimp [d1N, d2N, q0]; omega, Or.inr ⟨rfl, rfl⟩⟩)
            (hX_st_L i₁.isLt hi1_lt hwy)
          refine ⟨fun _ => hst, fun hi1_ge => hbridge_rl u₀ i₁.isLt hi1_lt hi1_ge hwy hst, fun ⟨hbad, _⟩ => by omega⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftStarConn.step ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) hwy
        · exact SoftStarConn.step ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) hwy
      · have hnot_bet : ¬ (d₁ < d ∧ d < d₂) := fun ⟨h1, h2⟩ =>
          r2_no_cross_between hinv.hstarY hd1_0 hd2_M hno_bet h1 h2 hfc
        have hj_lt := j.isLt
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hdL : d ≤ (d1N : Int)
          · have hi1 : i.val < d1N + mY := by omega
            exact SoftStarConn.step (ih.1 hi1)
              (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, j, d, r2_fmc_L hbnd hfc1' hfc2' hdL hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
              hwy
          · have hdR : ((d1N + q0 : Nat) : Int) ≤ d := by dsimp [d1N, d2N, q0] at hdL hnot_bet ⊢; omega
            have hi2 : d1N + q0 ≤ i.val := by omega
            exact SoftStarConn.step (ih.2.1 hi2)
              (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int), r2_fmc_R (by omega) hdR hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
              hwy
        · by_cases hdL : d ≤ (d1N : Int)
          · have hi1 : i.val < d1N + mY := by omega
            have hst := SoftStarConn.step ih
              (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, j, d, r2_fmc_L hbnd hfc1' hfc2' hdL hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
              (hX_st_L i.isLt hi1 hwy)
            exact ⟨fun _ => hst, fun hi2 => hbridge_rl u₀ i.isLt hi1 hi2 hwy hst, fun ⟨hbad, _⟩ => by omega⟩
          · have hdR : ((d1N + q0 : Nat) : Int) ≤ d := by dsimp [d1N, d2N, q0] at hdL hnot_bet ⊢; omega
            have hi2 : d1N + q0 ≤ i.val := by omega
            have hst := SoftStarConn.step ih
              (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int), r2_fmc_R (by omega) hdR hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
              (hX_st_R i.isLt hi2 hwy)
            exact ⟨fun hi1 => hbridge_lr u₀ i.isLt hi1 hi2 hwy hst, fun _ => hst, fun ⟨_, hbad⟩ => by omega⟩
  intro u v hu hv
  cases u with
  | inr j =>
    have hinit : R2StarProp d1N q0 (by omega) X Y (.inr j) (.inr j) := SoftStarConn.refl (.inr j) hu
    cases v with
    | inr j' => exact hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inr j') hu hv)
    | inl i' =>
      have hi'_lt := i'.isLt
      by_cases hi1 : i'.val < d1N + mY
      · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .star := by
          dsimp [pairAt] at hv ⊢; rwa [r2X'_eq_left hbnd hfc1' hfc2' hi'_lt hi1] at hv
        exact (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val, by omega⟩) hu hv')).1 hi1
      · have hi_ge : d1N ≤ i'.val := by omega
        have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .star := by
          dsimp [pairAt] at hv ⊢; rwa [r2X'_eq_right X (by omega) hi'_lt hi_ge] at hv
        have hres := (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val + q0, by omega⟩) hu hv')).2.1 (by dsimp; omega)
        have hidx : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i' := Fin.ext (by dsimp; omega)
        rwa [← hidx]
  | inl i =>
    have hi_lt := i.isLt
    by_cases hi1 : i.val < d1N + mY
    · have hu' : pairAt X Y (.inl ⟨i.val, by omega⟩) = .star := by
        dsimp [pairAt] at hu ⊢; rwa [r2X'_eq_left hbnd hfc1' hfc2' hi_lt hi1] at hu
      have hinit : R2StarProp d1N q0 (by omega) X Y (.inl i) (.inl ⟨i.val, by omega⟩) :=
        ⟨fun _ => SoftStarConn.refl (.inl i) hu,
         fun hi2 => hbridge_rl (.inl i) (by omega) hi1 hi2 hu' (SoftStarConn.refl (.inl i) hu),
         fun ⟨hbad, _⟩ => by dsimp at hbad; omega⟩
      cases v with
      | inr j' => exact hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inr j') hu' hv)
      | inl i' =>
        have hi'_lt := i'.isLt
        by_cases hi1' : i'.val < d1N + mY
        · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [r2X'_eq_left hbnd hfc1' hfc2' hi'_lt hi1'] at hv
          exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu' hv')).1 hi1'
        · have hi_ge' : d1N ≤ i'.val := by omega
          have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [r2X'_eq_right X (by omega) hi'_lt hi_ge'] at hv
          have hres := (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val + q0, by omega⟩) hu' hv')).2.1 (by dsimp; omega)
          have hidx : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i' := Fin.ext (by dsimp; omega)
          rwa [← hidx]
    · have hi_ge : d1N ≤ i.val := by omega
      have hu' : pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .star := by
        dsimp [pairAt] at hu ⊢; rwa [r2X'_eq_right X (by omega) hi_lt hi_ge] at hu
      have hinit : R2StarProp d1N q0 (by omega) X Y (.inl i) (.inl ⟨i.val + q0, by omega⟩) :=
        ⟨fun hi1' => by dsimp at hi1'; omega,
         fun _ => by
           have hidx : (⟨i.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i := Fin.ext (by dsimp; omega)
           exact (congrArg (fun x => SoftStarConn (r2X' d1N q0 (by omega) X) Y (.inl i) (.inl x)) hidx).mpr
             (SoftStarConn.refl (.inl i) hu),
         fun ⟨_, hbad⟩ => by dsimp at hbad; omega⟩
      cases v with
      | inr j' => exact hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inr j') hu' hv)
      | inl i' =>
        have hi'_lt := i'.isLt
        by_cases hi1' : i'.val < d1N + mY
        · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [r2X'_eq_left hbnd hfc1' hfc2' hi'_lt hi1'] at hv
          exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu' hv')).1 hi1'
        · have hi_ge' : d1N ≤ i'.val := by omega
          have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [r2X'_eq_right X (by omega) hi'_lt hi_ge'] at hv
          have hres := (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inl ⟨i'.val + q0, by omega⟩) hu' hv')).2.1 (by dsimp; omega)
          have hidx : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i' := Fin.ext (by dsimp; omega)
          rwa [← hidx]

/-! ### `R2_EmbSplice`: `BlocksCross` and Direct `Blocks1 X` Reductions -/

theorem r2_blocksCross_reduce {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd2_M : d₂ ≤ (mX : Int) - mY)
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (r2X' d₁.toNat (d₂.toNat - d₁.toNat) (by omega) X) Y c := by
  let d1N := d₁.toNat
  let d2N := d₂.toNat
  let q0 := d2N - d1N
  have hbnd : d1N + q0 + mY ≤ mX := by dsimp [d1N, d2N, q0]; omega
  have hfc1' : FullMatchCross X Y (d1N : Int) := by
    have : (d1N : Int) = d₁ := by dsimp [d1N]; omega
    rw [this]; exact hfc1
  have hfc2' : FullMatchCross X Y ((d1N + q0 : Nat) : Int) := by
    have : ((d1N + q0 : Nat) : Int) = d₂ := by dsimp [d1N, d2N, q0]; omega
    rw [this]; exact hfc2
  by_cases hdL : delta ≤ d₁
  · refine Or.inr (Or.inr ⟨delta, ?_, ?_⟩)
    · intro x hx y hy hrel
      have hx1 : x < d1N + mY := by dsimp [d1N]; omega
      rw [r2X'_eq_left hbnd hfc1' hfc2' hx hx1]
      exact hbc.1 x (by omega) y hy hrel
    · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
      have hx1 : x < d1N + mY := by dsimp [d1N]; omega
      refine ⟨x, by omega, y, hy, hrel, ?_⟩
      rw [r2X'_eq_left hbnd hfc1' hfc2' (by dsimp [d1N, d2N, q0]; omega) hx1]
      exact hw
  · by_cases hdR : d₂ ≤ delta
    · refine Or.inr (Or.inr ⟨delta - (q0 : Int), ?_, ?_⟩)
      · intro x hx y hy hrel
        have hx_ge : d1N ≤ x := by dsimp [d1N, d2N, q0] at *; omega
        rw [r2X'_eq_right X (by omega) hx hx_ge]
        exact hbc.1 (x + q0) (by omega) y hy (by omega)
      · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
        have hx_ge : d2N ≤ x := by dsimp [d2N]; omega
        refine ⟨x - q0, by dsimp [d1N, d2N, q0]; omega, y, hy, by omega, ?_⟩
        rw [r2X'_eq_right X (by omega) (by dsimp [d1N, d2N, q0]; omega) (by dsimp [d1N, d2N, q0]; omega)]
        have hidx : (⟨x - q0 + q0, by dsimp [d1N, d2N, q0]; omega⟩ : Fin mX) = ⟨x, hx⟩ :=
          Fin.ext (by dsimp [d1N, d2N, q0]; omega)
        rw [hidx]; exact hw
    · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
      have hnot_gap : ¬ (d1N + mY ≤ x ∧ x < d2N) := by
        intro ⟨hg1, hg2⟩
        rcases hw with ⟨hst, _⟩ | ⟨hcol, _⟩
        · exact r2_gap_nostar hinv hd1_0 hd2_M hno_bet hp_bnd ⟨x, hx⟩ hg1 hg2 hst
        · refine r2_gap_unreachable hinv hd1_0 hd2_M hno_bet hp_bnd (i := ⟨x, hx⟩) hg1 hg2 ?_
          apply hinv.hreach (.inl ⟨x, hx⟩)
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hcol
          · exact Or.inr (Or.inl hcol)
          · exact Or.inr (Or.inr (Or.inl hcol))
          · exact Or.inr (Or.inr (Or.inr hcol))
      by_cases hx1 : x < d1N + mY
      · let s : Nat := (delta - d₁).toNat
        have hs0 : 0 < s := by dsimp [s]; omega
        have hsmY : s < mY := by dsimp [s, d1N] at *; omega
        refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
        · let i : Nat := j + d1N + s
          have hi_lt : i < mX := by dsimp [i, d1N, d2N, q0, s] at hj ⊢; omega
          have h1 := hfc1'.2 i hi_lt (j + s) hj (by dsimp [i]; omega)
          have h2 := hbc.1 i hi_lt j (by omega) (by dsimp [i, s, d1N]; omega)
          exact r4y_blockPair_eqR h1.symm (r4y_blockPair h2)
        · refine ⟨y, by dsimp [s, d1N] at *; omega, ?_⟩
          have h1 := hfc1'.2 x hx (y + s) (by dsimp [s, d1N] at *; omega) (by dsimp [s, d1N]; omega)
          rw [← h1]
          rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inr ⟨h2', h1'⟩
          · exact Or.inl ⟨h2', h1'⟩
      · have hx2 : d2N ≤ x := by omega
        let s : Nat := (d₂ - delta).toNat
        have hs0 : 0 < s := by dsimp [s]; omega
        have hsmY : s < mY := by dsimp [s, d2N] at *; omega
        refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
        · let i : Nat := j + d2N
          have hi_lt : i < mX := by dsimp [i, d2N] at hj ⊢; omega
          have h1 := hfc2'.2 i hi_lt j (by omega) (by dsimp [i, d1N, d2N, q0]; omega)
          have h2 := hbc.1 i hi_lt (j + s) hj (by dsimp [i, s, d2N]; omega)
          exact r4y_blockPair_eqL h1.symm h2
        · refine ⟨x - d2N, by dsimp [s, d2N] at *; omega, ?_⟩
          have h1 := hfc2'.2 x hx (x - d2N) (by dsimp [s, d2N] at *; omega) (by dsimp [d1N, d2N, q0]; omega)
          have hidx : (⟨(x - d2N) + s, by dsimp [s, d2N] at *; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
            Fin.ext (by dsimp [s, d2N]; omega)
          rw [← h1, hidx]
          exact hw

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
  have hfc1' : FullMatchCross X Y (d1N : Int) := by
    have : (d1N : Int) = d₁ := by dsimp [d1N]; omega
    rw [this]; exact hfc1
  have hfc2' : FullMatchCross X Y ((d1N + q0 : Nat) : Int) := by
    have : ((d1N + q0 : Nat) : Int) = d₂ := by dsimp [d1N, d2N, q0]; omega
    rw [this]; exact hfc2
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
      rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hi1]
      rw [r2X'_eq_right X (by omega) (by omega) hi2]
      have hidx : (⟨i + (s - q0) + q0, by omega⟩ : Fin mX) = ⟨i + s, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hbx.2.2.1 i (by omega)
    · rcases hbx.2.2.2 with ⟨u, hu, huw⟩
      refine ⟨u, by omega, ?_⟩
      have hu1 : u < d1N + mY := by dsimp [d1N, d2N, q0] at *; omega
      have hu2 : d1N ≤ u + (s - q0) := by dsimp [d1N, d2N, q0] at *; omega
      rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hu1]
      rw [r2X'_eq_right X (by omega) (by omega) hu2]
      have hidx : (⟨u + (s - q0) + q0, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact huw
  · rcases hsub with ⟨hs_le, hpos⟩ | ⟨hA1, hA2, hA3⟩ | ⟨hB1, hB2, hB3⟩
    · refine Or.inl ⟨s, hs0, by dsimp [d1N, d2N, q0] at *; omega, fun i hi => ?_, ?_⟩
      · by_cases hi_d1 : i < d1N
        · have hi1 : i < d1N + mY := by omega
          have hi2 : i + s < d1N + mY := by omega
          rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hi1]
          rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hi2]
          exact hbx.2.2.1 i (by omega)
        · have hi_ge : d1N ≤ i := by omega
          rw [r2X'_eq_right X (by omega) (by omega) hi_ge]
          rw [r2X'_eq_right X (by omega) (by omega) (by omega)]
          have hidx : (⟨i + s + q0, by omega⟩ : Fin mX) = ⟨(i + q0) + s, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hbx.2.2.1 (i + q0) (by omega)
      · rcases hpos with hus_lt | hu_ge
        · refine ⟨u, by dsimp [d1N, d2N, q0] at *; omega, ?_⟩
          have hu1 : u < d1N + mY := by dsimp [d1N] at *; omega
          have hus1 : u + s < d1N + mY := by dsimp [d1N] at *; omega
          rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hu1]
          rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hus1]
          exact huw
        · refine ⟨u - q0, by dsimp [d1N, d2N, q0] at *; omega, ?_⟩
          rw [r2X'_eq_right X (by omega) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)]
          rw [r2X'_eq_right X (by omega) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)]
          have hidx1 : (⟨u - q0 + q0, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mX) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨u - q0 + s + q0, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]; exact huw
    · let delta' : Int := (d1N : Int) - s
      refine Or.inr (Or.inr ⟨delta', ?_, u, by dsimp [d1N, d2N, q0] at *; omega,
        u + s - d1N, by dsimp [d1N] at *; omega, by dsimp [delta', d1N]; omega, ?_⟩)
      · intro i hi j hj hrel
        have hi1 : i < d1N + mY := by dsimp [delta', d1N] at hrel; omega
        rw [r2X'_eq_left hbnd hfc1' hfc2' hi hi1]
        have his_lt : i + s < mX := by dsimp [delta', d1N] at hrel ⊢; omega
        have h1 := hfc1'.2 (i + s) his_lt j hj (by dsimp [delta', d1N] at hrel; omega)
        rw [← h1]
        exact hbx.2.2.1 i (by omega)
      · have hu1 : u < d1N + mY := by dsimp [d1N] at *; omega
        rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hu1]
        have h1 := hfc1'.2 (u + s) hu (u + s - d1N) (by dsimp [d1N] at *; omega) (by dsimp [d1N] at *; omega)
        rw [← h1]
        exact huw
    · let delta' : Int := (d1N : Int) + s
      refine Or.inr (Or.inr ⟨delta', ?_, u + s - q0, by dsimp [d1N, d2N, q0] at *; omega,
        u - d2N, by dsimp [d2N] at *; omega, by dsimp [delta', d1N, d2N, q0] at *; omega, ?_⟩)
      · intro i hi j hj hrel
        have hi_ge : d1N ≤ i := by dsimp [delta', d1N] at hrel; omega
        rw [r2X'_eq_right X (by omega) hi hi_ge]
        have hj_lt_mX : j + d2N < mX := by omega
        have h1 := hfc2'.2 (j + d2N) hj_lt_mX j hj (by dsimp [d1N, d2N, q0]; omega)
        have h2 := hbx.2.2.1 (j + d2N) (by dsimp [delta', d1N, d2N, q0] at hrel ⊢; omega)
        have his_eq : (j + d2N) + s = i + q0 := by dsimp [delta', d1N, d2N, q0] at hrel; omega
        have hidx : (⟨(j + d2N) + s, by omega⟩ : Fin mX) = ⟨i + q0, by omega⟩ := Fin.ext his_eq
        rw [hidx] at h2
        rw [h1] at h2
        exact r4y_blockPair h2
      · rw [r2X'_eq_right X (by omega) (by dsimp [d1N, d2N, q0] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)]
        have hidx1 : (⟨u + s - q0 + q0, by dsimp [d1N, d2N, q0] at *; omega⟩ : Fin mX) = ⟨u + s, hu⟩ :=
          Fin.ext (by dsimp [d1N, d2N, q0] at *; omega)
        have h1 := hfc2'.2 u (by omega) (u - d2N) (by dsimp [d2N] at *; omega) (by dsimp [d1N, d2N, q0] at *; omega)
        rw [hidx1, ← h1]
        rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr ⟨h2', h1'⟩
        · exact Or.inl ⟨h2', h1'⟩

theorem blocksCross_of_blocks1_X_hit_ge0 {mX mY q s : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} (hbx : Blocks1 X c s)
    {delta : Int} (hd0 : 0 ≤ delta) (hfc : FullMatchCross X Y delta)
    {u : Nat} (hu : u + s < mX)
    (hu_hit : delta ≤ (u : Int) ∧ (u : Int) - delta < (mY : Int))
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) :
    BlocksCross X Y c (delta + (s : Int)) := by
  refine ⟨fun x hx y hy hrel => ?_, ?_⟩
  · have hxs_lt : x - s < mX := by omega
    have hxs_add : (x - s) + s < mX := by omega
    have heq := hfc.2 (x - s) hxs_lt y hy (by omega)
    have hbp := hbx.2.2.1 (x - s) hxs_add
    have hidx : (⟨(x - s) + s, hxs_add⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hbp
    exact r4y_blockPair_eqR heq.symm (r4y_blockPair hbp)
  · have hyu_lt : (u - delta).toNat < mY := by omega
    refine ⟨u + s, hu, (u - delta).toNat, hyu_lt, by omega, ?_⟩
    have heq := hfc.2 u (by omega) (u - delta).toNat hyu_lt (by omega)
    rw [← heq]
    rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem blocksCross_of_blocks1_X_hit_leM {mX mY q s : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} (hbx : Blocks1 X c s)
    {delta : Int} (hdM : delta ≤ (mX : Int) - mY) (hfc : FullMatchCross X Y delta)
    {u : Nat} (hu : u + s < mX)
    (hu_hit : delta ≤ ((u + s : Nat) : Int) ∧ ((u + s : Nat) : Int) - delta < (mY : Int))
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star)) :
    BlocksCross X Y c (delta - (s : Int)) := by
  refine ⟨fun x hx y hy hrel => ?_, ?_⟩
  · have hxs_lt : x + s < mX := by omega
    have heq := hfc.2 (x + s) hxs_lt y hy (by omega)
    exact r4y_blockPair_eqR heq.symm (hbx.2.2.1 x hxs_lt)
  · have hyu_lt : ((u + s : Nat) - delta).toNat < mY := by omega
    refine ⟨u, by omega, ((u + s : Nat) - delta).toNat, hyu_lt, by omega, ?_⟩
    have heq := hfc.2 (u + s) hu ((u + s : Nat) - delta).toNat hyu_lt (by omega)
    rw [← heq]
    exact huw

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
        · exact r2_gap_nostar hinv hd1_0 hd2_M hno_bet hp_bnd ⟨u, by omega⟩ hg1 hg2 hst
        · refine r2_gap_unreachable hinv hd1_0 hd2_M hno_bet hp_bnd (i := ⟨u, by omega⟩) hg1 hg2 ?_
          apply hinv.hreach (.inl ⟨u, by omega⟩)
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hcol
          · exact Or.inr (Or.inl hcol)
          · exact Or.inr (Or.inr (Or.inl hcol))
          · exact Or.inr (Or.inr (Or.inr hcol))
      have hu_lt_r : u < d₁.toNat + mY := by omega
      have hu_ge_d1 : d₁.toNat ≤ u := by omega
      have hbc := blocksCross_of_blocks1_X_hit_ge0 hbx hd1_0 hd1star.1 hu
        (u := u) ⟨by omega, by omega⟩ huw
      exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc

private theorem r2_reach2_of_star {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {u : VSlot mX mY} (hu : pairAt X Y u = .star) :
    Reach2 X Y dstar u := by
  rcases hinv.hmin.1 with ⟨u₀, hu₀_st, hu₀_d⟩
  have h0 : Reach2 X Y dstar u₀ := Reach2.shell u₀ (hinv.hnq u₀) (by omega)
  have hwalk : ∀ {v : VSlot mX mY}, StarConn X Y u₀ v → Reach2 X Y dstar v := by
    intro v hsc
    induction hsc with
    | refl _ => exact h0
    | step _ hedge _ ih => exact Reach2.step _ _ ih hedge (hinv.hnq _)
  exact hwalk (hinv.hsconn u₀ u hu₀_st hu)

private theorem r2_reach2_of_witness_endpoint {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {i : Fin mX} (hi : X i = .star ∨ X i = .col c) :
    Reach2 X Y dstar (.inl i) := by
  rcases hi with hst | hcol
  · exact r2_reach2_of_star hinv (u := .inl i) hst
  · apply hinv.hreach (.inl i)
    dsimp [pairAt]
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl hcol
    · exact Or.inr (Or.inl hcol)
    · exact Or.inr (Or.inr (Or.inl hcol))
    · exact Or.inr (Or.inr (Or.inr hcol))

theorem r2_s_lt_p {mX mY q : Nat} {X : PWord mX q}
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (_hd12 : d₁ < d₂) (_hd2_M : d₂ ≤ (mX : Int) - mY)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    {s p : Nat} (hnot_dir : ¬ (d₂.toNat ≤ s ∧ mX - s ≤ d₁.toNat + mY))
    (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    s < p := by
  have ⟨h1, h2⟩ := hp_bnd p hp0 hfm
  omega

theorem r2_blocks1_X_add_p {mX q : Nat} {X : PWord mX q} {c : Fin q} {s p : Nat}
    (hbx : Blocks1 X c s) (hp0 : 0 < p) (hfm : FullMatch1 X p)
    {u : Nat} (hu : u + p + s < mX)
    (huw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, by omega⟩ = .col c) ∨
           (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, by omega⟩ = .star)) :
    Blocks1 X c (p + s) := by
  refine ⟨by omega, by omega, fun i hi => ?_, u, by omega, ?_⟩
  · have h1 := hfm i (by omega)
    have h2 := hbx.2.2.1 (i + p) (by omega)
    have hidx : (⟨(i + p) + s, by omega⟩ : Fin mX) = ⟨i + (p + s), hi⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    rw [h1]
    exact h2
  · have h1 := hfm (u + s) (by omega)
    have hidx : (⟨(u + s) + p, by omega⟩ : Fin mX) = ⟨u + (p + s), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    rw [← h1]
    exact huw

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
    apply r2_reach2_of_witness_endpoint hinv hc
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
        have hbx' := r2_blocks1_X_add_p hbx hp0 hfm hu_add huw
        exact r2_blocks1_X_direct hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hbx'
          (Or.inl ⟨by omega, by omega⟩)
    · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
    · rcases hpair with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · cases hEq
      · have hi_eq : i.val = u + s := congrArg Fin.val (Sum.inl.inj hEq).symm
        have hj_lt := j.isLt
        have hbc := blocksCross_of_blocks1_X_hit_leM hbx (delta := delta) (by omega) hfc hu
          ⟨by omega, by omega⟩ huw
        exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc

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
    apply r2_reach2_of_witness_endpoint hinv hc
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
        have hbx' := r2_blocks1_X_add_p hbx hp0 hfm hu'_add huw'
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
        exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc

private theorem find_adj_col_star {m q : Nat} {W : PWord m q} {c : Fin q}
    (hall : ∀ j : Fin m, W j = .star ∨ W j = .col c)
    (h0 : ∃ hm : 0 < m, W ⟨0, hm⟩ = .col c) :
    ∀ n : Nat, (hn : n < m) → W ⟨n, hn⟩ = .star →
      ∃ k : Nat, ∃ hk : k + 1 < m, W ⟨k, by omega⟩ = .col c ∧ W ⟨k + 1, hk⟩ = .star
  | 0, hn, hst => by
    rcases h0 with ⟨_, hcol⟩
    rw [hcol] at hst; cases hst
  | n + 1, hn, hst => by
    rcases hall ⟨n, by omega⟩ with hst' | hcol
    · exact find_adj_col_star hall h0 n (by omega) hst'
    · exact ⟨n, hn, hcol, hst⟩

theorem r2_blocks1_Y_of_only_c {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {c : Fin q} (hall : ∀ j : Fin mY, Y j = .star ∨ Y j = .col c) :
    Blocks1 Y c 1 := by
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
  refine ⟨by omega, by omega, fun j hj => ?_, ?_⟩
  · have hnq1 : Y ⟨j, by omega⟩ ≠ .qmark := hinv.hnq (.inr ⟨j, by omega⟩)
    have hnq2 : Y ⟨j + 1, hj⟩ ≠ .qmark := hinv.hnq (.inr ⟨j + 1, hj⟩)
    rcases hall ⟨j, by omega⟩ with h1 | h1 <;> rcases hall ⟨j + 1, hj⟩ with h2 | h2
    · exact ⟨hnq1, hnq2, Or.inl (h1.trans h2.symm)⟩
    · exact ⟨hnq1, hnq2, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨hnq1, hnq2, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨hnq1, hnq2, Or.inl (h1.trans h2.symm)⟩
  · rcases hinv.hstarY with ⟨j₀, hj₀⟩
    rcases find_adj_col_star hall ⟨hmY_pos, hy0⟩ j₀.val j₀.isLt hj₀ with ⟨k, hk, hcol, hst⟩
    exact ⟨k, hk, Or.inr ⟨hcol, hst⟩⟩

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
  have hfc1' : FullMatchCross X Y (d1N : Int) := by
    have : (d1N : Int) = d₁ := by dsimp [d1N]; omega
    rw [this]; exact hfc1
  have hfc2' : FullMatchCross X Y ((d1N + q0 : Nat) : Int) := by
    have : ((d1N + q0 : Nat) : Int) = d₂ := by dsimp [d1N, d2N, q0]; omega
    rw [this]; exact hfc2
  have hpb := hp_bnd p hp0 hfm
  have hsp : s < p := r2_s_lt_p hd1_0 hd12 hd2_M hp_bnd hnot_dir hp0 hfm
  let t : Nat := 2 * p - s - q0
  have ht0 : 0 < t := by dsimp [t, d1N, d2N, q0]; omega
  have htm : t < mX - q0 := by dsimp [t, d1N, d2N, q0]; omega
  refine Or.inl ⟨t, ht0, htm, fun i hi => ?_, ?_⟩
  · have hi_2ps : i + (2 * p - s) < mX := by dsimp [t, d1N, d2N, q0] at hi ⊢; omega
    have hi1 : i < d1N + mY := by dsimp [d1N, d2N, q0] at hi ⊢; omega
    have hi2 : d1N ≤ i + t := by dsimp [t, d1N, d2N, q0]; omega
    rw [r2X'_eq_left hbnd hfc1' hfc2' (by omega) hi1]
    rw [r2X'_eq_right X (by omega) hi hi2]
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
    rw [r2X'_eq_left hbnd hfc1' hfc2' (by dsimp [t, d1N, d2N, q0]; omega) hi0_1]
    rw [r2X'_eq_right X (by omega) (by dsimp [t, d1N, d2N, q0]; omega) hi0_2]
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
  have hnot_u_mY_us_geM : u < mY → u + s < mX - mY := by
    intro hu_mY
    have hd2_lt_s : d₂.toNat < s := by omega
    have hms_gt : d₁.toNat + mY < mX - s := by
      apply Classical.byContradiction
      intro hle
      exact hnot_dir ⟨by omega, by omega⟩
    omega
  have hr_u : Reach2 X Y dstar (.inl ⟨u, by omega⟩) := by
    apply r2_reach2_of_witness_endpoint hinv hc
    rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
    · exact Or.inl hst
    · exact Or.inr hcol
  have hr_us : Reach2 X Y dstar (.inl ⟨u + s, hu⟩) := by
    apply r2_reach2_of_witness_endpoint hinv hc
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
    exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc
  · rcases hR with ⟨delta', hdM, hfc, hhit1, hhit2⟩ | hR_rem
    · have hbc := blocksCross_of_blocks1_X_hit_leM hbx hdM hfc hu ⟨hhit1, hhit2⟩ huw
      exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc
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
        · exact r2_gap_nostar hinv hd1_0 hd2_M hno_bet hp_bnd ⟨x, hx⟩ hg1 hg2 hst
        · refine r2_gap_unreachable hinv hd1_0 hd2_M hno_bet hp_bnd (i := ⟨x, hx⟩) hg1 hg2 ?_
          apply hinv.hreach (.inl ⟨x, hx⟩)
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hcol
          · exact Or.inr (Or.inl hcol)
          · exact Or.inr (Or.inr (Or.inl hcol))
          · exact Or.inr (Or.inr (Or.inr hcol))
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
                exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc
              · by_cases hus_lt2m : u + s < d₂.toNat + mY
                · have hbc := blocksCross_of_blocks1_X_hit_leM hbx hd2_M hd2star.1 hu
                    ⟨by omega, by omega⟩ huw
                  exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc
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
  · exact r2_blocksCross_reduce hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hc hbc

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
  let X' := r2X' d1N q0 (by omega) X
  have hmY := hinv.hmY
  have hmX' : 2 * dstar + 1 ≤ mX - q0 := by omega
  have hnq_new : ∀ u : VSlot (mX - q0) mY, pairAt X' Y u ≠ .qmark := by
    intro u
    cases u with
    | inl i =>
      dsimp [pairAt, X', r2X']
      split
      · exact hinv.hnq (.inl ⟨i.val, by omega⟩)
      · exact hinv.hnq (.inl ⟨i.val + q0, by omega⟩)
    | inr j => exact hinv.hnq (.inr j)
  have hmin_new := r2_min_new hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd
  have hreach_new := r2_reach2_transfer hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd hnq_new
  have hsconn_new := r2_starConn_transfer hinv hd1_0 hd12 hd2_M hd1star.1 hd2star.1 hno_bet hp_bnd
  have hstarX_new : ∃ i : Fin (mX - q0), X' i = .star := by
    rcases hd1star with ⟨hfc1, i₀, j₀, hrel, hXi0, _⟩
    have hj0_lt := j₀.isLt
    have hi_lt : j₀.val + d1N < mX - q0 := by omega
    refine ⟨⟨j₀.val + d1N, hi_lt⟩, ?_⟩
    have hfc1' : FullMatchCross X Y (d1N : Int) := by
      have : (d1N : Int) = d₁ := by dsimp [d1N]; omega
      rw [this]; exact hfc1
    have hfc2' : FullMatchCross X Y ((d1N + q0 : Nat) : Int) := by
      have : ((d1N + q0 : Nat) : Int) = d₂ := by dsimp [d1N, d2N, q0]; omega
      rw [this]; exact hd2star.1
    dsimp [X']
    rw [r2X'_eq_left hbnd hfc1' hfc2' hi_lt (by omega)]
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

