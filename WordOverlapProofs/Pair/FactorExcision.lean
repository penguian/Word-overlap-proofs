/-
  Reusable factor-excision operator `deleteFactor` and transfer lemmas for
  two-sided arbitrary-length multi-target contractions.

  This module factors out the common `X`-splice infrastructure shared by
  contraction rules such as `EmbeddedCrossTrigger` and `StraddlingCrossTrigger`:
  - `deleteFactor` and local equality lemmas (`deleteFactor_eq_lt`, `deleteFactor_eq_ge`,
    `deleteFactor_eq_left_of_cross`),
  - gap target-free lemma (`no_cross_between_of_no_starCross`, `gap_nostar_X`),
  - the embedded `X`-splice transfer suite (`dropSegX_min_new`,
    `dropSegX_fmX_transfer`, `dropSegX_fmc_L`, `dropSegX_fmc_R`,
    `dropSegX_reach2_transfer`, `dropSegX_starConn_transfer`), and
  - `starCrossShift_swap`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.MultiTarget

namespace WordOverlapProofs.Pair

/-! ### Generic Factor Excision `deleteFactor` -/

/-- Delete the contiguous factor `[cut, cut + q0)` from a masked word `W`. -/
def deleteFactor {m q : Nat} (cut q0 : Nat) (h : cut + q0 ≤ m) (W : MaskedWord m q) : MaskedWord (m - q0) q :=
  fun i => if _ : i.val < cut then W ⟨i.val, by omega⟩ else W ⟨i.val + q0, by omega⟩

theorem deleteFactor_eq_lt {m q : Nat} (W : MaskedWord m q)
    {cut q0 : Nat} (h : cut + q0 ≤ m)
    {i : Nat} (hi : i < m - q0) (hi_lt : i < cut) :
    deleteFactor cut q0 h W ⟨i, hi⟩ = W ⟨i, by omega⟩ := by
  dsimp [deleteFactor]
  split
  · rfl
  · omega

theorem deleteFactor_eq_ge {m q : Nat} (W : MaskedWord m q)
    {cut q0 : Nat} (h : cut + q0 ≤ m)
    {i : Nat} (hi : i < m - q0) (hi_ge : cut ≤ i) :
    deleteFactor cut q0 h W ⟨i, hi⟩ = W ⟨i + q0, by omega⟩ := by
  dsimp [deleteFactor]
  split
  · omega
  · rfl

theorem deleteFactor_ne_hole_X {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole)
    {cut q0 : Nat} (h : cut + q0 ≤ mX) :
    ∀ u : PairPos (mX - q0) mY, pairAt (deleteFactor cut q0 h X) Y u ≠ .hole := by
  intro u
  cases u with
  | inl i =>
    dsimp [pairAt, deleteFactor]
    split
    · exact hnq (.inl ⟨i.val, by omega⟩)
    · exact hnq (.inl ⟨i.val + q0, by omega⟩)
  | inr j => exact hnq (.inr j)

/-- Left agreement past `cut = d1N` across a matching cross-shift pair `(d1N, d1N + q0)`.
Only requires `d1N + q0 ≤ mX` so it applies to both embedded (`R2`) and straddling (`R5`) splices. -/
theorem deleteFactor_eq_left_of_cross {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int))
    {i : Nat} (hi : i < mX - q0) (hi_lt : i < d1N + mY) :
    deleteFactor d1N q0 h X ⟨i, hi⟩ = X ⟨i, by omega⟩ := by
  dsimp [deleteFactor]
  split
  · rfl
  · rename_i h1
    have h_m : i - d1N < mY := by omega
    have ha := hfc2.2 (i + q0) (by omega) (i - d1N) h_m (by omega)
    have hb := hfc1.2 i (by omega) (i - d1N) h_m (by omega)
    exact ha.trans hb.symm

/-- A pair of full cross-matches at shifts `d1N` and `d1N + q0` induces `SelfOverlap Y q0`
whenever `d1N + mY ≤ mX`. (If `q0 ≥ mY`, the quantification `j + q0 < mY` is vacuous.) -/
theorem deleteFactor_selfY_of_cross_pair {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d1N q0 : Nat} (h : d1N + mY ≤ mX)
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int)) :
    SelfOverlap Y q0 := by
  intro j hj
  have h1 := hfc2.2 (j + (d1N + q0)) (by omega) j (by omega) (by omega)
  have h2 := hfc1.2 (j + (d1N + q0)) (by omega) (j + q0) (by omega) (by omega)
  exact h1.symm.trans h2

/-- A full cross-match at shift `d < d1N` together with `d1N` induces `SelfOverlap Y (d1N - d)`. -/
theorem fmY_of_fmc_lt {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d1N : Nat} {d : Int} (hd1_mY : d1N + mY ≤ mX)
    (hd_lt : d < (d1N : Int))
    (hfc1 : CrossOverlap X Y (d1N : Int)) (hfc : CrossOverlap X Y d) :
    SelfOverlap Y ((d1N : Int) - d).toNat := by
  intro z hz
  let x : Nat := z + d1N
  have hx_lt : x < mX := by dsimp [x]; omega
  have h1 := hfc1.2 x hx_lt z (by omega) (by dsimp [x]; omega)
  have hd := hfc.2 x hx_lt (z + ((d1N : Int) - d).toNat) hz (by dsimp [x]; omega)
  exact h1.symm.trans hd

/-! ### Reusable Gap, Reachability, and Blocking Helpers -/

theorem cross_right_rem_ge {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar)
    {d₀ d₁ : Int} (hd0_0 : 0 ≤ d₀) (hd01 : d₀ < d₁) (hd1_M : (mX : Int) - mY < d₁)
    (hd1star : TargetCrossShift X Y d₁) :
    d₁.toNat < mX ∧
      2 * dstar + 1 ≤ mX - d₁.toNat ∧
      mX - d₁.toNat < mY ∧
      0 < d₁.toNat - d₀.toNat ∧
      2 * dstar + 1 ≤ mX - (d₁.toNat - d₀.toNat) ∧
      mX - (d₁.toNat - d₀.toNat) = d₀.toNat + (mX - d₁.toNat) := by
  rcases hd1star with ⟨_, i, j, hij, hi, hj⟩
  have hdj : dstar ≤ j.val := by have h := hmin.2 (.inr j) hj; dsimp [pairPosDist, posDist] at h; omega
  have hdi : dstar ≤ mX - 1 - i.val := by have h := hmin.2 (.inl i) hi; dsimp [pairPosDist, posDist] at h; have := i.isLt; omega
  have := i.isLt; have := j.isLt; omega

theorem no_cross_between_of_no_starCross {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .target ∧ j₀.val + d₂.toNat ≤ mX)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d)
    {d : Int} (hd_gt : d₁ < d) (hd_lt : d < d₂) :
    ¬ CrossOverlap X Y d := by
  intro hfc
  rcases hstarY with ⟨j₀, hj₀, hfit⟩
  let i₀ : Nat := j₀.val + d.toNat
  have hi0_lt : i₀ < mX := by dsimp [i₀]; omega
  have heq := hfc.2 i₀ hi0_lt j₀.val j₀.isLt (by dsimp [i₀]; omega)
  exact hno_bet d hd_gt hd_lt ⟨hfc, ⟨i₀, hi0_lt⟩, j₀, by dsimp [i₀]; omega, heq.trans hj₀, hj₀⟩

theorem gap_nostar_X {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat}
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ CrossOverlap X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    (i : Fin mX) (hg1 : d1N + mY ≤ i.val) (hg2 : i.val < d1N + q0) :
    X i ≠ .target := by
  intro hi_st
  have hwalk : ∀ {w : PairPos mX mY}, TargetConn X Y (.inl i) w →
      w = .inl i ∨
      ∃ d : Int, (d1N : Int) < d ∧ d < ((d1N + q0 : Nat) : Int) ∧ CrossOverlap X Y d := by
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
  · exact hno_fmc_bet d hd1 hd2 hfc

/-! ### General `X`-Splice Transfer Suite (`deleteFactor d1N q0 _ X`, `d1N + q0 ≤ mX`) -/

theorem dropSegX_min_new {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) (hmY : 2 * dstar + 1 ≤ mY)
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX) (hd1_mY : d1N + mY ≤ mX)
    (hrem : 2 * dstar + 1 ≤ mX - (d1N + q0))
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int))
    (hgap_nostar : ∀ i : Fin mX, d1N + mY ≤ i.val → i.val < d1N + q0 → X i ≠ .target) :
    HasMinTargetDist (deleteFactor d1N q0 h X) Y dstar := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j := fun j hj => hmin.2 (.inr j) hj
  have hge_dstar : ∀ u : PairPos (mX - q0) mY,
      pairAt (deleteFactor d1N q0 h X) Y u = .target →
      dstar ≤ pairPosDist (mX - q0) mY u := by
    intro u hu
    cases u with
    | inr j => exact hminY j hu
    | inl i =>
      have hi_lt := i.isLt
      by_cases hi1 : i.val < d1N
      · have h_eq := deleteFactor_eq_lt X h hi_lt hi1
        rw [pairAt, h_eq] at hu
        have h1 := hminX ⟨i.val, by omega⟩ hu
        dsimp [pairPosDist, posDist] at h1 ⊢
        omega
      · have hi_ge : d1N ≤ i.val := by omega
        have h_eqR := deleteFactor_eq_ge X h hi_lt hi_ge
        have hX_R : X ⟨i.val + q0, by omega⟩ = .target := by
          rw [pairAt, h_eqR] at hu; exact hu
        have h2 := hminX ⟨i.val + q0, by omega⟩ hX_R
        by_cases him : i.val < d1N + mY
        · have h_eqL := deleteFactor_eq_left_of_cross h hfc1 hfc2 hi_lt him
          have hX_L : X ⟨i.val, by omega⟩ = .target := by
            rw [pairAt, h_eqL] at hu; exact hu
          have h1 := hminX ⟨i.val, by omega⟩ hX_L
          dsimp [pairPosDist, posDist] at h1 h2 ⊢
          omega
        · dsimp [pairPosDist, posDist] at h2 ⊢
          omega
  rcases hmin.1 with ⟨u, hust, hud⟩
  have hwit : ∃ u' : PairPos (mX - q0) mY,
      pairAt (deleteFactor d1N q0 h X) Y u' = .target ∧
      pairPosDist (mX - q0) mY u' ≤ dstar := by
    cases u with
    | inr j => exact ⟨.inr j, hust, hud ▸ Nat.le_refl _⟩
    | inl i =>
      have hi_lt := i.isLt
      by_cases hi2 : d1N + q0 ≤ i.val
      · refine ⟨.inl ⟨i.val - q0, by omega⟩, ?_, ?_⟩
        · dsimp [pairAt]
          rw [deleteFactor_eq_ge X h (by omega) (by omega)]
          have hidx : (⟨i.val - q0 + q0, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hust
        · dsimp [pairPosDist, posDist] at hud ⊢
          omega
      · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
        · refine ⟨.inl ⟨i.val, hi1.2⟩, ?_, ?_⟩
          · dsimp [pairAt]
            rw [deleteFactor_eq_left_of_cross h hfc1 hfc2 hi1.2 hi1.1]
            exact hust
          · dsimp [pairPosDist, posDist] at hud ⊢
            omega
        · by_cases hg1 : d1N + mY ≤ i.val
          · exact absurd hust (hgap_nostar i hg1 (by omega))
          · exfalso
            dsimp [pairPosDist, posDist] at hud
            omega
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩

theorem dropSegX_fmX_transfer {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int))
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap X p) :
    SelfOverlap (deleteFactor d1N q0 h X) (p - q0) := by
  have hpb := hp_bnd p hp0 hfm
  intro i hi
  have hi1 : i < d1N + mY := by omega
  have hi2 : d1N ≤ i + (p - q0) := by omega
  rw [deleteFactor_eq_left_of_cross h hfc1 hfc2 (by omega) hi1]
  rw [deleteFactor_eq_ge X h (by omega) hi2]
  have hidx : (⟨i + (p - q0) + q0, by omega⟩ : Fin mX) = ⟨i + p, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]
  exact hfm i (by omega)

theorem dropSegX_fmc_L {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int))
    {d : Int} (hd : d ≤ (d1N : Int)) (hfc : CrossOverlap X Y d) :
    SoftCrossOverlap (deleteFactor d1N q0 h X) Y d := by
  intro x hx y hy hrel
  have hx_lt : x < d1N + mY := by omega
  rw [deleteFactor_eq_left_of_cross h hfc1 hfc2 hx hx_lt]
  exact hfc.2 x (by omega) y hy hrel

theorem dropSegX_fmc_R {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    {d : Int} (hd : ((d1N + q0 : Nat) : Int) ≤ d) (hfc : CrossOverlap X Y d) :
    SoftCrossOverlap (deleteFactor d1N q0 h X) Y (d - (q0 : Int)) := by
  intro x hx y hy hrel
  have hx_ge : d1N ≤ x := by omega
  rw [deleteFactor_eq_ge X h hx hx_ge]
  exact hfc.2 (x + q0) (by omega) y hy (by omega)

private def DropSegXProp {mX mY q : Nat} (d1N q0 : Nat) (h : d1N + q0 ≤ mX)
    (_X : MaskedWord mX q) (_Y : MaskedWord mY q) (P : PairPos (mX - q0) mY → Prop) : PairPos mX mY → Prop
  | .inl i =>
      (∀ hi1 : i.val < d1N + mY ∧ i.val < mX - q0, P (.inl ⟨i.val, hi1.2⟩)) ∧
      (∀ hi2 : d1N + q0 ≤ i.val, P (.inl ⟨i.val - q0, by omega⟩)) ∧
      (∀ hi3 : mX - q0 ≤ i.val ∧ i.val < d1N + q0, ∃ hy : i.val - d1N < mY, P (.inr ⟨i.val - d1N, hy⟩)) ∧
      ¬ (d1N + mY ≤ i.val ∧ i.val < d1N + q0)
  | .inr j => P (.inr j)

private theorem dropSegX_step_prop {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d1N q0 : Nat} (hq0_pos : 0 < q0) (h : d1N + q0 ≤ mX) (hd1_mY : d1N + mY ≤ mX)
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int))
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) → ¬ CrossOverlap X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    (P : PairPos (mX - q0) mY → Prop)
    (hP : ∀ {u v}, P u → SoftOverlapEdge (deleteFactor d1N q0 h X) Y u v → P v)
    {a b : PairPos mX mY} (hedge : OverlapEdge X Y a b)
    (iha : DropSegXProp d1N q0 h X Y P a) :
    DropSegXProp d1N q0 h X Y P b := by
  have hfmY_q0 := deleteFactor_selfY_of_cross_pair hd1_mY hfc1 hfc2
  have hbridge_path : ∀ {x : Nat} (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      SoftOverlapPath (deleteFactor d1N q0 h X) Y (.inl ⟨x - q0, by omega⟩) (.inl ⟨x, hx_mx⟩) := fun {x} hx1 hx_mx hx2 =>
    let e1 : SoftOverlapEdge (deleteFactor d1N q0 h X) Y (.inl ⟨x - q0, by omega⟩) (.inr ⟨x - (d1N + q0), by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    let e2 : SoftOverlapEdge (deleteFactor d1N q0 h X) Y (.inr ⟨x - (d1N + q0), by omega⟩) (.inr ⟨x - d1N, by omega⟩) :=
      Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩,
        q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    let e3 : SoftOverlapEdge (deleteFactor d1N q0 h X) Y (.inr ⟨x - d1N, by omega⟩) (.inl ⟨x, hx_mx⟩) :=
      Or.inr (Or.inr ⟨⟨x, hx_mx⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    ((SoftOverlapPath.single e1).step e2).step e3
  have hbridge_lr : ∀ {x : Nat} (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      P (.inl ⟨x - q0, by omega⟩) → P (.inl ⟨x, hx_mx⟩) :=
    fun hx1 hx_mx hx2 hp => (hbridge_path hx1 hx_mx hx2).elim hP hp
  have hbridge_rl : ∀ {x : Nat} (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      P (.inl ⟨x, hx_mx⟩) → P (.inl ⟨x - q0, by omega⟩) :=
    fun hx1 hx_mx hx2 hp => (hbridge_path hx1 hx_mx hx2).symm.elim hP hp
  rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
  · have hpb := hp_bnd p hp0 hfm
    have hfm' := dropSegX_fmX_transfer h hfc1 hfc2 hp_bnd hp0 hfm
    have hi1_lt : i₁.val < d1N + mY := by have := i₂.isLt; omega
    have hi1_mx : i₁.val < mX - q0 := by have := i₂.isLt; omega
    have hi2_ge : d1N + q0 ≤ i₂.val := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hst := hP (iha.1 ⟨hi1_lt, hi1_mx⟩)
        (Or.inl ⟨⟨i₁.val, hi1_mx⟩, ⟨i₂.val - q0, by omega⟩, p - q0, by omega, hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      exact ⟨fun hi2_lt => hbridge_lr hi2_lt.1 hi2_lt.2 hi2_ge hst, fun _ => hst,
        fun ⟨_, hbad⟩ => absurd hi2_ge (by omega), fun ⟨_, hbad⟩ => by omega⟩
    · have hst := hP (iha.2.1 hi2_ge)
        (Or.inl ⟨⟨i₁.val, hi1_mx⟩, ⟨i₂.val - q0, by omega⟩, p - q0, by omega, hfm', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
      exact ⟨fun _ => hst, fun hi1_ge => hbridge_rl hi1_lt hi1_mx hi1_ge hst,
        fun ⟨hbad, _⟩ => absurd hi1_mx (by omega), fun ⟨hbad, _⟩ => by omega⟩
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hP iha (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩))
    · exact hP iha (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩))
  · have hi_lt := i.isLt; have hj_lt := j.isLt
    rcases (by omega : d < (d1N : Int) ∨ d = (d1N : Int) ∨ (d1N : Int) < d) with hd_lt | hd_eq | hd_gt
    · have hfmY := fmY_of_fmc_lt hd1_mY hd_lt hfc1 hfc
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
        · exact hP (iha.1 hi1) (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, d,
            dropSegX_fmc_L h hfc1 hfc2 (by omega) hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
        · by_cases hi2 : d1N + q0 ≤ i.val
          · have hst1 := hP (iha.2.1 hi2) (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), by omega⟩,
              (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
            have hst2 := hP hst1 (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), by omega⟩, ⟨i.val - d1N, by omega⟩,
              q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
            exact hP hst2 (Or.inr (Or.inl ⟨⟨i.val - d1N, by omega⟩, j, ((d1N : Int) - d).toNat,
              by omega, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
          · rcases iha.2.2.1 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
            exact hP hgap (Or.inr (Or.inl ⟨⟨i.val - d1N, hy0⟩, j, ((d1N : Int) - d).toNat,
              by omega, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
      · refine ⟨fun hi1 => ?_, fun hi2 => ?_, fun _ => ?_, by omega⟩
        · exact hP iha (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, d,
            dropSegX_fmc_L h hfc1 hfc2 (by omega) hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
        · have hst1 := hP iha (Or.inr (Or.inl ⟨⟨i.val - d1N, by omega⟩, j, ((d1N : Int) - d).toNat,
            by omega, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
          have hst2 := hP hst1 (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), by omega⟩, ⟨i.val - d1N, by omega⟩,
            q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
          exact hP hst2 (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), by omega⟩,
            (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
        · exact ⟨by omega, hP iha (Or.inr (Or.inl ⟨⟨i.val - d1N, by omega⟩, j, ((d1N : Int) - d).toNat,
            by omega, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))⟩
    · have hrel' : (i.val : Int) - (d1N : Int) = (j.val : Int) := by rw [← hd_eq]; exact hrel
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
        · exact hP (iha.1 hi1) (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, (d1N : Int),
            dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; exact hrel', Or.inl ⟨rfl, rfl⟩⟩))
        · by_cases hi2 : d1N + q0 ≤ i.val
          · have hst1 := hP (iha.2.1 hi2) (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), by omega⟩,
              (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
            exact hP hst1 (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), by omega⟩, j,
              q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
          · rcases iha.2.2.1 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
            rwa [← (Fin.ext (by dsimp; omega) : (⟨i.val - d1N, hy0⟩ : Fin mY) = j)]
      · refine ⟨fun hi1 => ?_, fun hi2 => ?_, fun _ => ?_, by omega⟩
        · exact hP iha (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, (d1N : Int),
            dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; exact hrel', Or.inr ⟨rfl, rfl⟩⟩))
        · have hst1 := hP iha (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), by omega⟩, j,
            q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
          exact hP hst1 (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), by omega⟩,
            (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
        · exact ⟨by omega, by rw [(Fin.ext (by dsimp; omega) : (⟨i.val - d1N, by omega⟩ : Fin mY) = j)]; exact iha⟩
    · by_cases hd_lt2 : d < ((d1N + q0 : Nat) : Int)
      · exact absurd hfc (hno_fmc_bet d hd_gt hd_lt2)
      · have hdR : ((d1N + q0 : Nat) : Int) ≤ d := by omega
        have hi2 : d1N + q0 ≤ i.val := by omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hP (iha.2.1 hi2) (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int),
            dropSegX_fmc_R h hdR hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
        · have hst := hP iha (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int),
            dropSegX_fmc_R h hdR hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
          exact ⟨fun hi1 => hbridge_lr hi1.1 hi1.2 hi2 hst, fun _ => hst,
            fun ⟨_, hbad⟩ => absurd hi2 (by omega), fun ⟨_, hbad⟩ => by omega⟩

theorem dropSegX_reach2_transfer {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat} (hq0_pos : 0 < q0) (h : d1N + q0 ≤ mX)
    (hd1_mY : d1N + mY ≤ mX) (hrem : 2 * dstar + 1 ≤ mX - (d1N + q0))
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int))
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ CrossOverlap X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    (hnq_new : ∀ u : PairPos (mX - q0) mY, pairAt (deleteFactor d1N q0 h X) Y u ≠ .hole) :
    ∀ u : PairPos (mX - q0) mY,
      (pairAt (deleteFactor d1N q0 h X) Y u = .col c₀ ∨
       pairAt (deleteFactor d1N q0 h X) Y u = .col c₁ ∨
       pairAt (deleteFactor d1N q0 h X) Y u = .col c₂ ∨
       pairAt (deleteFactor d1N q0 h X) Y u = .col c₃) →
      SoftShellReach2 (deleteFactor d1N q0 h X) Y dstar u := by
  have hmY := hinv.hmY
  have hreach_prop : ∀ {u : PairPos mX mY}, ShellReach2 X Y dstar u →
      DropSegXProp d1N q0 h X Y (SoftShellReach2 (deleteFactor d1N q0 h X) Y dstar) u := by
    intro u hr
    induction hr with
    | shell u _ hud =>
      cases u with
      | inr j => exact SoftShellReach2.shell (.inr j) (hnq_new (.inr j)) hud
      | inl i =>
        have hi_lt := i.isLt; dsimp [pairPosDist, posDist] at hud
        exact ⟨fun hi1 => SoftShellReach2.shell (.inl ⟨i.val, hi1.2⟩) (hnq_new _) (by dsimp [pairPosDist, posDist]; omega),
          fun hi2 => SoftShellReach2.shell (.inl ⟨i.val - q0, by omega⟩) (hnq_new _) (by dsimp [pairPosDist, posDist]; omega),
          fun _ => by omega, fun _ => by omega⟩
    | step _ _ _ hedge _ ih =>
      exact dropSegX_step_prop hq0_pos h hd1_mY hfc1 hfc2 hno_fmc_bet hp_bnd
        (SoftShellReach2 (deleteFactor d1N q0 h X) Y dstar) (softReach2_step_of_softEdge hnq_new) hedge ih
  intro u hu
  cases u with
  | inr j => exact hreach_prop (hinv.hreach (.inr j) hu)
  | inl i =>
    have hi_lt := i.isLt
    by_cases hi1 : i.val < d1N + mY
    · have hu' : pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₀ ∨ pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₂ ∨ pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₃ := by
        dsimp [pairAt] at hu ⊢; rwa [deleteFactor_eq_left_of_cross h hfc1 hfc2 hi_lt hi1] at hu
      exact (hreach_prop (hinv.hreach (.inl ⟨i.val, by omega⟩) hu')).1 ⟨hi1, hi_lt⟩
    · have hi_ge : d1N ≤ i.val := by omega
      have hu' : pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₀ ∨ pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₂ ∨ pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₃ := by
        dsimp [pairAt] at hu ⊢; rwa [deleteFactor_eq_ge X h hi_lt hi_ge] at hu
      have hres := (hreach_prop (hinv.hreach (.inl ⟨i.val + q0, by omega⟩) hu')).2.1 (by dsimp; omega)
      rwa [← (Fin.ext (by dsimp; omega) : (⟨i.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i)]

theorem dropSegX_starConn_transfer {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat} (hq0_pos : 0 < q0) (h : d1N + q0 ≤ mX)
    (hd1_mY : d1N + mY ≤ mX) (_hrem : 2 * dstar + 1 ≤ mX - (d1N + q0))
    (hfc1 : CrossOverlap X Y (d1N : Int))
    (hfc2 : CrossOverlap X Y ((d1N + q0 : Nat) : Int))
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ CrossOverlap X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d1N + q0 < p ∧ mX - p < d1N + mY) :
    ∀ u v : PairPos (mX - q0) mY,
      pairAt (deleteFactor d1N q0 h X) Y u = .target →
      pairAt (deleteFactor d1N q0 h X) Y v = .target →
      SoftTargetConn (deleteFactor d1N q0 h X) Y u v := by
  have hfmY_q0 := deleteFactor_selfY_of_cross_pair hd1_mY hfc1 hfc2
  have hinv_star : ∀ (u₀ : PairPos (mX - q0) mY) {a b : PairPos mX mY},
      DropSegXProp d1N q0 h X Y (SoftTargetConn (deleteFactor d1N q0 h X) Y u₀) a → TargetConn X Y a b →
      DropSegXProp d1N q0 h X Y (SoftTargetConn (deleteFactor d1N q0 h X) Y u₀) b := by
    intro u₀ a b ha hsc
    induction hsc with
    | refl _ => exact ha
    | step _ hedge _ ih =>
      exact dropSegX_step_prop hq0_pos h hd1_mY hfc1 hfc2 hno_fmc_bet hp_bnd
        (SoftTargetConn (deleteFactor d1N q0 h X) Y u₀) softStarConn_step_of_softEdge hedge ih
  have hbridge_rl : ∀ (u₀ : PairPos (mX - q0) mY) {x : Nat} (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      SoftTargetConn (deleteFactor d1N q0 h X) Y u₀ (.inl ⟨x, hx_mx⟩) →
      SoftTargetConn (deleteFactor d1N q0 h X) Y u₀ (.inl ⟨x - q0, by omega⟩) := fun u₀ {x} hx1 hx_mx hx2 hs =>
    let h1 := softStarConn_step_of_softEdge hs (Or.inr (Or.inr ⟨⟨x, hx_mx⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
      dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
    let h2 := softStarConn_step_of_softEdge h1 (Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩,
      q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
    softStarConn_step_of_softEdge h2 (Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
      dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
  intro u v hu hv
  cases u with
  | inr j =>
    have hinit : DropSegXProp d1N q0 h X Y (SoftTargetConn (deleteFactor d1N q0 h X) Y (.inr j)) (.inr j) :=
      SoftTargetConn.refl (.inr j) hu
    cases v with
    | inr j' => exact hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inr j') hu hv)
    | inl i' =>
      have hi'_lt := i'.isLt
      by_cases hi1 : i'.val < d1N + mY
      · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .target := by
          dsimp [pairAt] at hv ⊢; rwa [deleteFactor_eq_left_of_cross h hfc1 hfc2 hi'_lt hi1] at hv
        exact (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val, by omega⟩) hu hv')).1 ⟨hi1, hi'_lt⟩
      · have hi_ge : d1N ≤ i'.val := by omega
        have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .target := by
          dsimp [pairAt] at hv ⊢; rwa [deleteFactor_eq_ge X h hi'_lt hi_ge] at hv
        have hres := (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val + q0, by omega⟩) hu hv')).2.1 (by dsimp; omega)
        rwa [← (Fin.ext (by dsimp; omega) : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i')]
  | inl i =>
    have hi_lt := i.isLt
    by_cases hi1 : i.val < d1N + mY
    · have hu' : pairAt X Y (.inl ⟨i.val, by omega⟩) = .target := by
        dsimp [pairAt] at hu ⊢; rwa [deleteFactor_eq_left_of_cross h hfc1 hfc2 hi_lt hi1] at hu
      have hinit : DropSegXProp d1N q0 h X Y (SoftTargetConn (deleteFactor d1N q0 h X) Y (.inl i)) (.inl ⟨i.val, by omega⟩) :=
        ⟨fun _ => SoftTargetConn.refl (.inl i) hu,
         fun hi2 => hbridge_rl (.inl i) hi1 hi_lt hi2 (SoftTargetConn.refl (.inl i) hu),
         fun ⟨hbad, _⟩ => by dsimp at hbad; omega,
         fun ⟨hbad, _⟩ => by dsimp at hbad; omega⟩
      cases v with
      | inr j' => exact hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inr j') hu' hv)
      | inl i' =>
        have hi'_lt := i'.isLt
        by_cases hi1' : i'.val < d1N + mY
        · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .target := by
            dsimp [pairAt] at hv ⊢; rwa [deleteFactor_eq_left_of_cross h hfc1 hfc2 hi'_lt hi1'] at hv
          exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu' hv')).1 ⟨hi1', hi'_lt⟩
        · have hi_ge' : d1N ≤ i'.val := by omega
          have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .target := by
            dsimp [pairAt] at hv ⊢; rwa [deleteFactor_eq_ge X h hi'_lt hi_ge'] at hv
          have hres := (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val + q0, by omega⟩) hu' hv')).2.1 (by dsimp; omega)
          rwa [← (Fin.ext (by dsimp; omega) : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i')]
    · have hi_ge : d1N ≤ i.val := by omega
      have hu' : pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .target := by
        dsimp [pairAt] at hu ⊢; rwa [deleteFactor_eq_ge X h hi_lt hi_ge] at hu
      have hinit : DropSegXProp d1N q0 h X Y (SoftTargetConn (deleteFactor d1N q0 h X) Y (.inl i)) (.inl ⟨i.val + q0, by omega⟩) :=
        ⟨fun hi1' => by dsimp at hi1'; omega,
         fun _ => by
           have hidx : (⟨i.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i := Fin.ext (by dsimp; omega)
           exact (congrArg (fun x => SoftTargetConn (deleteFactor d1N q0 h X) Y (.inl i) (.inl x)) hidx).mpr
             (SoftTargetConn.refl (.inl i) hu),
         fun ⟨_, hbad⟩ => by dsimp at hbad; omega,
         fun ⟨_, hbad⟩ => by dsimp at hbad; omega⟩
      cases v with
      | inr j' => exact hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inr j') hu' hv)
      | inl i' =>
        have hi'_lt := i'.isLt
        by_cases hi1' : i'.val < d1N + mY
        · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .target := by
            dsimp [pairAt] at hv ⊢; rwa [deleteFactor_eq_left_of_cross h hfc1 hfc2 hi'_lt hi1'] at hv
          exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu' hv')).1 ⟨hi1', hi'_lt⟩
        · have hi_ge' : d1N ≤ i'.val := by omega
          have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .target := by
            dsimp [pairAt] at hv ⊢; rwa [deleteFactor_eq_ge X h hi'_lt hi_ge'] at hv
          have hres := (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inl ⟨i'.val + q0, by omega⟩) hu' hv')).2.1 (by dsimp; omega)
          rwa [← (Fin.ext (by dsimp; omega) : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i')]

/-- Unified `X`-factor excision contraction covering both `EmbeddedCrossTrigger` (`d₂ ≤ mX - mY`)
    and `StraddlingCrossTrigger` (`mX - mY < d₂`). -/
theorem deleteFactorX_contract {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁) (hd12 : d₁ < d₂) (hd1_M : d₁ ≤ (mX : Int) - mY)
    (hd1star : TargetCrossShift X Y d₁) (hd2star : TargetCrossShift X Y d₂)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)
    (hrem : 2 * dstar + 1 ≤ mX - d₂.toNat) :
    False ∨ ∃ (mX' mY' : Nat) (X' : MaskedWord mX' q) (Y' : MaskedWord mY' q),
      mX' + mY' < mX + mY ∧ TwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  let d1N : Nat := d₁.toNat
  let d2N : Nat := d₂.toNat
  let q0 : Nat := d2N - d1N
  have hq0_pos : 0 < q0 := by dsimp [d1N, d2N, q0]; omega
  rcases hd2star with ⟨hfc2, i₂, j₂, hij2, hXi₂, hYj₂⟩
  have hi2_lt := i₂.isLt; have hj2_lt := j₂.isLt
  have hd_fit : d1N + q0 ≤ mX := by dsimp [d1N, d2N, q0]; omega
  have hfc1' : CrossOverlap X Y (d1N : Int) := by
    rw [show (d1N : Int) = d₁ by dsimp [d1N]; omega]; exact hd1star.1
  have hfc2' : CrossOverlap X Y ((d1N + q0 : Nat) : Int) := by
    rw [show ((d1N + q0 : Nat) : Int) = d₂ by dsimp [d1N, d2N, q0]; omega]; exact hfc2
  have hno_fmc : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ CrossOverlap X Y d := fun d hgt hlt =>
    no_cross_between_of_no_starCross hd1_0 ⟨j₂, hYj₂, by omega⟩ hno_bet
      (by dsimp [d1N] at hgt; omega) (by dsimp [d1N, d2N, q0] at hlt; omega)
  have hp_nat : ∀ p : Nat, 0 < p → SelfOverlap X p → d1N + q0 < p ∧ mX - p < d1N + mY :=
    fun p hp0 hfm => by have ⟨h1, h2⟩ := hp_bnd p hp0 hfm; dsimp [d1N, d2N, q0]; omega
  have hgap_nostar := gap_nostar_X hinv hno_fmc hp_nat
  have hmY := hinv.hmY
  let X' := deleteFactor d1N q0 hd_fit X
  have hnq_new := deleteFactor_ne_hole_X hinv.hnq hd_fit
  have hrem' : 2 * dstar + 1 ≤ mX - (d1N + q0) := by dsimp [d1N, d2N, q0]; omega
  have hstarX_new : ∃ i : Fin (mX - q0), X' i = .target := by
    refine ⟨⟨i₂.val - q0, by omega⟩, ?_⟩
    dsimp [X']
    rw [deleteFactor_eq_ge X hd_fit (by omega) (by dsimp [d1N, d2N, q0]; omega)]
    rwa [(Fin.ext (by dsimp; omega) : (⟨i₂.val - q0 + q0, by omega⟩ : Fin mX) = i₂)]
  let M : Nat := min mY (mX - d2N)
  have hstarM : ∃ sL sR : PairPos mX mY,
      pairAt X Y sL = .target ∧ pairAt X Y sR = .target ∧
      leftSpan mX mY sL + rightSpan mX mY sR + 1 ≤ M := by
    by_cases h : mY ≤ mX - d2N
    · exact ⟨.inr j₂, .inr j₂, hYj₂, hYj₂, by dsimp [M, leftSpan, rightSpan]; omega⟩
    · exact ⟨.inr j₂, .inl i₂, hYj₂, hXi₂, by dsimp [M, d2N, leftSpan, rightSpan]; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : PairPos mX mY, pairAt X Y u = .col c → ShellReach2 X Y dstar u) →
      Blocks X Y c → Blocks X' Y c :=
    fun hrc hb => universal_blocks_transfer (M := M)
      hinv.hmin hnq_new hinv.hsconn
      (by dsimp [M, d1N, d2N, q0]; omega) (by dsimp [M, d1N, d2N, q0]; omega)
      (fun i hi => deleteFactor_eq_left_of_cross hd_fit hfc1' hfc2' (by omega) (by dsimp [M] at hi; omega))
      (fun k hk => by
        rw [deleteFactor_eq_ge X hd_fit (by omega) (by dsimp [M, d1N, d2N, q0] at hk ⊢; omega)]
        congr 1; exact Fin.ext (by dsimp; omega))
      (Nat.min_le_left _ _) (Nat.min_le_left _ _) (fun _ _ => rfl) (fun _ _ => rfl)
      hstarM hrc hb
  have hs_inv : SoftTwoSidedInv X' Y dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := by omega
      hmY := hmY
      hmin := dropSegX_min_new hinv.hmin hmY hd_fit (by dsimp [d1N]; omega) hrem' hfc1' hfc2' hgap_nostar
      hnq := hnq_new
      hstarX := hstarX_new
      hstarY := hinv.hstarY
      hsconn := dropSegX_starConn_transfer hinv hq0_pos hd_fit (by dsimp [d1N]; omega) hrem' hfc1' hfc2' hno_fmc hp_nat
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := dropSegX_reach2_transfer hinv hq0_pos hd_fit (by dsimp [d1N]; omega) hrem' hfc1' hfc2' hno_fmc hp_nat hnq_new
      hb0 := hb_reduce (fun u hu => hinv.hreach u (Or.inl hu)) hinv.hb0
      hb1 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inl hu))) hinv.hb1
      hb2 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))) hinv.hb2
      hb3 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))) hinv.hb3 }
  rcases softTwoSidedInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX - q0, mY, X', Y, by omega, hstrict⟩

/-- Embedded cross-shift factor excision on `X` between two target-cross shifts `d₁ < d₂` while leaving `Y` unchanged. -/
theorem embedded_cross_contract {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (htrig : EmbeddedCrossTrigger X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : MaskedWord mX' q) (Y' : MaskedWord mY' q),
      mX' + mY' < mX + mY ∧ TwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨d₁, d₂, hd1_0, hd12, hd2_M, hd1star, hd2star, hno_bet, hp_bnd⟩
  exact deleteFactorX_contract hinv hd1_0 hd12 (by omega) hd1star hd2star hno_bet hp_bnd
    (by have := hinv.hmY; omega)

/-- Straddling cross-shift factor excision on `X` keeping `[0, mX - (d₁ - d₀))` while leaving `Y` unchanged. -/
theorem straddling_cross_contract {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (htrig : StraddlingCrossTrigger X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : MaskedWord mX' q) (Y' : MaskedWord mY' q),
      mX' + mY' < mX + mY ∧ TwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨d₀, d₁, hd0_0, hd01, hd1_M, hd0star, hd1star, hno_bet, hfm_gt⟩
  have hrem := cross_right_rem_ge hinv.hmin hd0_0 (by omega) hd1_M hd1star
  exact deleteFactorX_contract hinv hd0_0 (by omega) hd01 hd0star hd1star hno_bet
    (fun p hp0 hfm => have hgt := hfm_gt p hp0 hfm; ⟨hgt, by omega⟩) hrem.2.1

end WordOverlapProofs.Pair
