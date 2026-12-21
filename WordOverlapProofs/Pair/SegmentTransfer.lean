/-
  Reusable segment-deletion operator `dropSeg` and transfer lemmas for
  two-sided rectangular multi-star contractions.

  This module factors out the common `X`-splice infrastructure shared by
  contraction rules such as `R2_EmbSplice` and `R5_StraddlePref`:
  - `dropSeg` and local equality lemmas (`dropSeg_eq_lt`, `dropSeg_eq_ge`,
    `dropSeg_eq_left_of_fmc`),
  - gap unreachability / no-star lemmas (`no_cross_between_of_no_starCross`,
    `gap_unreachable_X`, `gap_nostar_X`),
  - reachability and `Blocks1`/`BlocksCross` helper lemmas, and
  - the embedded `X`-splice transfer suite (`dropSegX_min_new`,
    `dropSegX_fmX_transfer`, `dropSegX_fmc_L`, `dropSegX_fmc_R`,
    `dropSegX_reach2_transfer`, `dropSegX_starConn_transfer`,
    `dropSegX_blocksCross_reduce`).

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.TwoSidedMulti

namespace WordOverlapProofs.Pair

/-! ### Generic Segment Deletion `dropSeg` -/

/-- Delete the contiguous segment `[cut, cut + q0)` from a partial word `W`. -/
def dropSeg {m q : Nat} (cut q0 : Nat) (h : cut + q0 ≤ m) (W : PWord m q) : PWord (m - q0) q :=
  fun i => if _ : i.val < cut then W ⟨i.val, by omega⟩ else W ⟨i.val + q0, by omega⟩

theorem dropSeg_eq_lt {m q : Nat} (W : PWord m q)
    {cut q0 : Nat} (h : cut + q0 ≤ m)
    {i : Nat} (hi : i < m - q0) (hi_lt : i < cut) :
    dropSeg cut q0 h W ⟨i, hi⟩ = W ⟨i, by omega⟩ := by
  dsimp [dropSeg]
  split
  · rfl
  · omega

theorem dropSeg_eq_ge {m q : Nat} (W : PWord m q)
    {cut q0 : Nat} (h : cut + q0 ≤ m)
    {i : Nat} (hi : i < m - q0) (hi_ge : cut ≤ i) :
    dropSeg cut q0 h W ⟨i, hi⟩ = W ⟨i + q0, by omega⟩ := by
  dsimp [dropSeg]
  split
  · omega
  · rfl

theorem dropSeg_ne_qmark_X {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark)
    {cut q0 : Nat} (h : cut + q0 ≤ mX) :
    ∀ u : VSlot (mX - q0) mY, pairAt (dropSeg cut q0 h X) Y u ≠ .qmark := by
  intro u
  cases u with
  | inl i =>
    dsimp [pairAt, dropSeg]
    split
    · exact hnq (.inl ⟨i.val, by omega⟩)
    · exact hnq (.inl ⟨i.val + q0, by omega⟩)
  | inr j => exact hnq (.inr j)

/-- Left agreement past `cut = d1N` across a matching cross-shift pair `(d1N, d1N + q0)`.
Only requires `d1N + q0 ≤ mX` so it applies to both embedded (`R2`) and straddling (`R5`) splices. -/
theorem dropSeg_eq_left_of_fmc {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    {i : Nat} (hi : i < mX - q0) (hi_lt : i < d1N + mY) :
    dropSeg d1N q0 h X ⟨i, hi⟩ = X ⟨i, by omega⟩ := by
  dsimp [dropSeg]
  split
  · rfl
  · rename_i h1
    have h_m : i - d1N < mY := by omega
    have ha := hfc2.2 (i + q0) (by omega) (i - d1N) h_m (by omega)
    have hb := hfc1.2 i (by omega) (i - d1N) h_m (by omega)
    exact ha.trans hb.symm

/-- A pair of full cross-matches at shifts `d1N` and `d1N + q0` induces `FullMatch1 Y q0`
whenever `d1N + mY ≤ mX`. (If `q0 ≥ mY`, the quantification `j + q0 < mY` is vacuous.) -/
theorem dropSeg_fmY_of_fmc_pair {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + mY ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int)) :
    FullMatch1 Y q0 := by
  intro j hj
  have h1 := hfc2.2 (j + (d1N + q0)) (by omega) j (by omega) (by omega)
  have h2 := hfc1.2 (j + (d1N + q0)) (by omega) (j + q0) (by omega) (by omega)
  exact h1.symm.trans h2

/-- A full cross-match at shift `d < d1N` together with `d1N` induces `FullMatch1 Y (d1N - d)`. -/
theorem fmY_of_fmc_lt {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N : Nat} {d : Int} (hd1_mY : d1N + mY ≤ mX)
    (hd_lt : d < (d1N : Int))
    (hfc1 : FullMatchCross X Y (d1N : Int)) (hfc : FullMatchCross X Y d) :
    FullMatch1 Y ((d1N : Int) - d).toNat := by
  intro z hz
  let x : Nat := z + d1N
  have hx_lt : x < mX := by dsimp [x]; omega
  have h1 := hfc1.2 x hx_lt z (by omega) (by dsimp [x]; omega)
  have hd := hfc.2 x hx_lt (z + ((d1N : Int) - d).toNat) hz (by dsimp [x]; omega)
  exact h1.symm.trans hd

/-- In the straddling regime `mX - q0 ≤ d1N + mY`, the prefix truncation `r4Y' q0 X`
is extensionally equal to `dropSeg d1N q0 h X`. -/
theorem dropSeg_eq_r4Y' {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX) (hstrad : mX - q0 ≤ d1N + mY)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int)) :
    r4Y' q0 X = dropSeg d1N q0 h X := by
  funext i
  exact (dropSeg_eq_left_of_fmc h hfc1 hfc2 i.isLt (by omega)).symm

/-! ### Reusable Gap, Reachability, and Blocking Helpers -/

theorem no_cross_between_of_no_starCross {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₁ d₂ : Int} (hd1_0 : 0 ≤ d₁)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star ∧ j₀.val + d₂.toNat ≤ mX)
    (hno_bet : ∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d)
    {d : Int} (hd_gt : d₁ < d) (hd_lt : d < d₂) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hstarY with ⟨j₀, hj₀, hfit⟩
  let i₀ : Nat := j₀.val + d.toNat
  have hi0_lt : i₀ < mX := by dsimp [i₀]; omega
  have heq := hfc.2 i₀ hi0_lt j₀.val j₀.isLt (by dsimp [i₀]; omega)
  exact hno_bet d hd_gt hd_lt ⟨hfc, ⟨i₀, hi0_lt⟩, j₀, by dsimp [i₀]; omega, heq.trans hj₀, hj₀⟩

theorem gap_unreachable_X {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat} (hd2_shell : d1N + q0 + dstar < mX)
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ FullMatchCross X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    {i : Fin mX} (hg1 : d1N + mY ≤ i.val) (hg2 : i.val < d1N + q0) :
    ¬ Reach2 X Y dstar (.inl i) := by
  have hmY := hinv.hmY
  intro hr
  have hwalk : ∀ {w : VSlot mX mY}, Reach2 X Y dstar w →
      match w with
      | .inl x => ¬ (d1N + mY ≤ x.val ∧ x.val < d1N + q0)
      | .inr _ => True := by
    intro w hrw
    induction hrw with
    | shell u _ hud =>
      cases u with
      | inr _ => trivial
      | inl x =>
        intro ⟨hx1, hx2⟩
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
          exact hno_fmc_bet d (by omega) (by omega) hfc
  exact hwalk hr ⟨hg1, hg2⟩

theorem gap_nostar_X {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat}
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ FullMatchCross X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    (i : Fin mX) (hg1 : d1N + mY ≤ i.val) (hg2 : i.val < d1N + q0) :
    X i ≠ .star := by
  intro hi_st
  have hwalk : ∀ {w : VSlot mX mY}, StarConn X Y (.inl i) w →
      w = .inl i ∨
      ∃ d : Int, (d1N : Int) < d ∧ d < ((d1N + q0 : Nat) : Int) ∧ FullMatchCross X Y d := by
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

theorem reach2_of_star {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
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

theorem reach2_of_witness_endpoint_X {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {i : Fin mX} (hi : X i = .star ∨ X i = .col c) :
    Reach2 X Y dstar (.inl i) := by
  rcases hi with hst | hcol
  · exact reach2_of_star hinv (u := .inl i) hst
  · apply hinv.hreach (.inl i)
    dsimp [pairAt]
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl hcol
    · exact Or.inr (Or.inl hcol)
    · exact Or.inr (Or.inr (Or.inl hcol))
    · exact Or.inr (Or.inr (Or.inr hcol))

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

theorem blocks1_X_add_p {mX q : Nat} {X : PWord mX q} {c : Fin q} {s p : Nat}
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

/-! ### General `X`-Splice Transfer Suite (`dropSeg d1N q0 _ X`, `d1N + q0 ≤ mX`) -/

theorem dropSegX_min_new {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hmY : 2 * dstar + 1 ≤ mY)
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX) (hd1_mY : d1N + mY ≤ mX)
    (hrem : 2 * dstar + 1 ≤ mX - (d1N + q0))
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    (hgap_nostar : ∀ i : Fin mX, d1N + mY ≤ i.val → i.val < d1N + q0 → X i ≠ .star) :
    HasMinStarDist2 (dropSeg d1N q0 h X) Y dstar := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => hmin.2 (.inr j) hj
  have hge_dstar : ∀ u : VSlot (mX - q0) mY,
      pairAt (dropSeg d1N q0 h X) Y u = .star →
      dstar ≤ vslotDist2 (mX - q0) mY u := by
    intro u hu
    cases u with
    | inr j => exact hminY j hu
    | inl i =>
      have hi_lt := i.isLt
      by_cases hi1 : i.val < d1N
      · have h_eq := dropSeg_eq_lt X h hi_lt hi1
        rw [pairAt, h_eq] at hu
        have h1 := hminX ⟨i.val, by omega⟩ hu
        dsimp [vslotDist2, slotDist] at h1 ⊢
        omega
      · have hi_ge : d1N ≤ i.val := by omega
        have h_eqR := dropSeg_eq_ge X h hi_lt hi_ge
        have hX_R : X ⟨i.val + q0, by omega⟩ = .star := by
          rw [pairAt, h_eqR] at hu; exact hu
        have h2 := hminX ⟨i.val + q0, by omega⟩ hX_R
        by_cases him : i.val < d1N + mY
        · have h_eqL := dropSeg_eq_left_of_fmc h hfc1 hfc2 hi_lt him
          have hX_L : X ⟨i.val, by omega⟩ = .star := by
            rw [pairAt, h_eqL] at hu; exact hu
          have h1 := hminX ⟨i.val, by omega⟩ hX_L
          dsimp [vslotDist2, slotDist] at h1 h2 ⊢
          omega
        · dsimp [vslotDist2, slotDist] at h2 ⊢
          omega
  rcases hmin.1 with ⟨u, hust, hud⟩
  have hwit : ∃ u' : VSlot (mX - q0) mY,
      pairAt (dropSeg d1N q0 h X) Y u' = .star ∧
      vslotDist2 (mX - q0) mY u' ≤ dstar := by
    cases u with
    | inr j => exact ⟨.inr j, hust, hud ▸ Nat.le_refl _⟩
    | inl i =>
      have hi_lt := i.isLt
      by_cases hi2 : d1N + q0 ≤ i.val
      · refine ⟨.inl ⟨i.val - q0, by omega⟩, ?_, ?_⟩
        · dsimp [pairAt]
          rw [dropSeg_eq_ge X h (by omega) (by omega)]
          have hidx : (⟨i.val - q0 + q0, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hust
        · dsimp [vslotDist2, slotDist] at hud ⊢
          omega
      · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
        · refine ⟨.inl ⟨i.val, hi1.2⟩, ?_, ?_⟩
          · dsimp [pairAt]
            rw [dropSeg_eq_left_of_fmc h hfc1 hfc2 hi1.2 hi1.1]
            exact hust
          · dsimp [vslotDist2, slotDist] at hud ⊢
            omega
        · by_cases hg1 : d1N + mY ≤ i.val
          · exact absurd hust (hgap_nostar i hg1 (by omega))
          · exfalso
            dsimp [vslotDist2, slotDist] at hud
            omega
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩

theorem dropSegX_fmX_transfer {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    FullMatch1 (dropSeg d1N q0 h X) (p - q0) := by
  have hpb := hp_bnd p hp0 hfm
  intro i hi
  have hi1 : i < d1N + mY := by omega
  have hi2 : d1N ≤ i + (p - q0) := by omega
  rw [dropSeg_eq_left_of_fmc h hfc1 hfc2 (by omega) hi1]
  rw [dropSeg_eq_ge X h (by omega) hi2]
  have hidx : (⟨i + (p - q0) + q0, by omega⟩ : Fin mX) = ⟨i + p, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]
  exact hfm i (by omega)

theorem dropSegX_fmc_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    {d : Int} (hd : d ≤ (d1N : Int)) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (dropSeg d1N q0 h X) Y d := by
  intro x hx y hy hrel
  have hx_lt : x < d1N + mY := by omega
  rw [dropSeg_eq_left_of_fmc h hfc1 hfc2 hx hx_lt]
  exact hfc.2 x (by omega) y hy hrel

theorem dropSegX_fmc_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d1N q0 : Nat} (h : d1N + q0 ≤ mX)
    {d : Int} (hd : ((d1N + q0 : Nat) : Int) ≤ d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (dropSeg d1N q0 h X) Y (d - (q0 : Int)) := by
  intro x hx y hy hrel
  have hx_ge : d1N ≤ x := by omega
  rw [dropSeg_eq_ge X h hx hx_ge]
  exact hfc.2 (x + q0) (by omega) y hy (by omega)

private def DropSegXReachProp {mX mY q : Nat} (dstar d1N q0 : Nat) (h : d1N + q0 ≤ mX)
    (X : PWord mX q) (Y : PWord mY q) : VSlot mX mY → Prop
  | .inl i =>
      (∀ hi1 : i.val < d1N + mY ∧ i.val < mX - q0,
        SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inl ⟨i.val, hi1.2⟩)) ∧
      (∀ hi2 : d1N + q0 ≤ i.val,
        SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inl ⟨i.val - q0, by omega⟩)) ∧
      (∀ hi3 : mX - q0 ≤ i.val ∧ i.val < d1N + q0,
        ∃ hy : i.val - d1N < mY,
          SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inr ⟨i.val - d1N, hy⟩)) ∧
      ¬ (d1N + mY ≤ i.val ∧ i.val < d1N + q0)
  | .inr j => SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inr j)

theorem dropSegX_reach2_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat} (hq0_pos : 0 < q0) (h : d1N + q0 ≤ mX)
    (hd1_mY : d1N + mY ≤ mX) (hrem : 2 * dstar + 1 ≤ mX - (d1N + q0))
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ FullMatchCross X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d1N + q0 < p ∧ mX - p < d1N + mY)
    (hnq_new : ∀ u : VSlot (mX - q0) mY, pairAt (dropSeg d1N q0 h X) Y u ≠ .qmark) :
    ∀ u : VSlot (mX - q0) mY,
      (pairAt (dropSeg d1N q0 h X) Y u = .col c₀ ∨
       pairAt (dropSeg d1N q0 h X) Y u = .col c₁ ∨
       pairAt (dropSeg d1N q0 h X) Y u = .col c₂ ∨
       pairAt (dropSeg d1N q0 h X) Y u = .col c₃) →
      SoftReach2 (dropSeg d1N q0 h X) Y dstar u := by
  have hmY := hinv.hmY
  have hfmY_q0 := dropSeg_fmY_of_fmc_pair hd1_mY hfc1 hfc2
  have hbridge_lr : ∀ {x : Nat} (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inl ⟨x - q0, by omega⟩) →
      SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inl ⟨x, hx_mx⟩) := by
    intro x hx1 hx_mx hx2 hr
    have he1 : SoftEdge (dropSeg d1N q0 h X) Y
        (.inl ⟨x - q0, by omega⟩) (.inr ⟨x - (d1N + q0), by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have hr1 : SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftReach2.step _ _ hr he1 (hnq_new _)
    have he2 : SoftEdge (dropSeg d1N q0 h X) Y
        (.inr ⟨x - (d1N + q0), by omega⟩) (.inr ⟨x - d1N, by omega⟩) :=
      Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩,
        q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have hr2 : SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inr ⟨x - d1N, by omega⟩) :=
      SoftReach2.step _ _ hr1 he2 (hnq_new _)
    have he3 : SoftEdge (dropSeg d1N q0 h X) Y
        (.inr ⟨x - d1N, by omega⟩) (.inl ⟨x, hx_mx⟩) :=
      Or.inr (Or.inr ⟨⟨x, hx_mx⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    exact SoftReach2.step _ _ hr2 he3 (hnq_new _)
  have hbridge_rl : ∀ {x : Nat} (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inl ⟨x, hx_mx⟩) →
      SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inl ⟨x - q0, by omega⟩) := by
    intro x hx1 hx_mx hx2 hr
    have he1 : SoftEdge (dropSeg d1N q0 h X) Y
        (.inl ⟨x, hx_mx⟩) (.inr ⟨x - d1N, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x, hx_mx⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have hr1 : SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inr ⟨x - d1N, by omega⟩) :=
      SoftReach2.step _ _ hr he1 (hnq_new _)
    have he2 : SoftEdge (dropSeg d1N q0 h X) Y
        (.inr ⟨x - d1N, by omega⟩) (.inr ⟨x - (d1N + q0), by omega⟩) :=
      Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩,
        q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    have hr2 : SoftReach2 (dropSeg d1N q0 h X) Y dstar (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftReach2.step _ _ hr1 he2 (hnq_new _)
    have he3 : SoftEdge (dropSeg d1N q0 h X) Y
        (.inr ⟨x - (d1N + q0), by omega⟩) (.inl ⟨x - q0, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    exact SoftReach2.step _ _ hr2 he3 (hnq_new _)
  have hreach_prop : ∀ {u : VSlot mX mY}, Reach2 X Y dstar u →
      DropSegXReachProp dstar d1N q0 h X Y u := by
    intro u hr
    induction hr with
    | shell u _ hud =>
      cases u with
      | inr j => exact SoftReach2.shell (.inr j) (hnq_new (.inr j)) hud
      | inl i =>
        have hi_lt := i.isLt
        dsimp [vslotDist2, slotDist] at hud
        refine ⟨fun hi1 => ?_, fun hi2 => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨hg1, hg2⟩ => ?_⟩
        · refine SoftReach2.shell (.inl ⟨i.val, hi1.2⟩) (hnq_new _) ?_
          dsimp [vslotDist2, slotDist]; omega
        · refine SoftReach2.shell (.inl ⟨i.val - q0, by omega⟩) (hnq_new _) ?_
          dsimp [vslotDist2, slotDist]; omega
        · exfalso; omega
        · omega
    | step u v _ hedge _ ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := dropSegX_fmX_transfer h hfc1 hfc2 hp_bnd hp0 hfm
        have hi1_lt : i₁.val < d1N + mY := by have := i₂.isLt; omega
        have hi1_mx : i₁.val < mX - q0 := by have := i₂.isLt; omega
        have hi2_ge : d1N + q0 ≤ i₂.val := by omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hst := SoftReach2.step _ _ (ih.1 ⟨hi1_lt, hi1_mx⟩)
            (Or.inl ⟨⟨i₁.val, hi1_mx⟩, ⟨i₂.val - q0, by omega⟩,
              p - q0, by omega, hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            (hnq_new _)
          refine ⟨fun hi2_lt => hbridge_lr hi2_lt.1 hi2_lt.2 hi2_ge hst, fun _ => hst,
            fun ⟨_, hbad⟩ => absurd hi2_ge (by omega), fun ⟨_, hbad⟩ => by omega⟩
        · have hst := SoftReach2.step _ _ (ih.2.1 hi2_ge)
            (Or.inl ⟨⟨i₁.val, hi1_mx⟩, ⟨i₂.val - q0, by omega⟩,
              p - q0, by omega, hfm', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
            (hnq_new _)
          refine ⟨fun _ => hst, fun hi1_ge => hbridge_rl hi1_lt hi1_mx hi1_ge hst,
            fun ⟨hbad, _⟩ => absurd hi1_mx (by omega), fun ⟨hbad, _⟩ => by omega⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · exact SoftReach2.step _ _ ih (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · have hi_lt := i.isLt; have hj_lt := j.isLt
        have htri : d < (d1N : Int) ∨ d = (d1N : Int) ∨ (d1N : Int) < d := by omega
        rcases htri with hd_lt | hd_eq | hd_gt
        · have hfmY := fmY_of_fmc_lt hd1_mY hd_lt hfc1 hfc
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
            · exact SoftReach2.step _ _ (ih.1 hi1)
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, d,
                  dropSegX_fmc_L h hfc1 hfc2 (by omega) hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
                (hnq_new _)
            · by_cases hi2 : d1N + q0 ≤ i.val
              · have hy0_lt : i.val - d1N < mY := by omega
                have hy1_lt : i.val - (d1N + q0) < mY := by omega
                have hst1 := SoftReach2.step _ _ (ih.2.1 hi2)
                  (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                    (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                  (hnq_new _)
                have hst2 := SoftReach2.step _ _ hst1
                  (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, ⟨i.val - d1N, hy0_lt⟩,
                    q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                  (hnq_new _)
                exact SoftReach2.step _ _ hst2
                  (Or.inr (Or.inl ⟨⟨i.val - d1N, hy0_lt⟩, j, ((d1N : Int) - d).toNat,
                    by omega, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                  (hnq_new _)
              · rcases ih.2.2.1 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                exact SoftReach2.step _ _ hgap
                  (Or.inr (Or.inl ⟨⟨i.val - d1N, hy0⟩, j, ((d1N : Int) - d).toNat,
                    by omega, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                  (hnq_new _)
          · refine ⟨fun hi1 => ?_, fun hi2 => ?_, fun _ => ?_, by omega⟩
            · exact SoftReach2.step _ _ ih
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, d,
                  dropSegX_fmc_L h hfc1 hfc2 (by omega) hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
            · have hy0_lt : i.val - d1N < mY := by omega
              have hy1_lt : i.val - (d1N + q0) < mY := by omega
              have hst1 := SoftReach2.step _ _ ih
                (Or.inr (Or.inl ⟨⟨i.val - d1N, hy0_lt⟩, j, ((d1N : Int) - d).toNat,
                  by omega, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
              have hst2 := SoftReach2.step _ _ hst1
                (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, ⟨i.val - d1N, hy0_lt⟩,
                  q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
              exact SoftReach2.step _ _ hst2
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                  (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
            · refine ⟨by omega, ?_⟩
              exact SoftReach2.step _ _ ih
                (Or.inr (Or.inl ⟨⟨i.val - d1N, by omega⟩, j, ((d1N : Int) - d).toNat,
                  by omega, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
        · have hrel' : (i.val : Int) - (d1N : Int) = (j.val : Int) := by rw [← hd_eq]; exact hrel
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
            · exact SoftReach2.step _ _ (ih.1 hi1)
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, (d1N : Int),
                  dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; exact hrel', Or.inl ⟨rfl, rfl⟩⟩))
                (hnq_new _)
            · by_cases hi2 : d1N + q0 ≤ i.val
              · have hy1_lt : i.val - (d1N + q0) < mY := by omega
                have hst1 := SoftReach2.step _ _ (ih.2.1 hi2)
                  (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                    (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                  (hnq_new _)
                exact SoftReach2.step _ _ hst1
                  (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, j,
                    q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                  (hnq_new _)
              · rcases ih.2.2.1 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                have hidx : (⟨i.val - d1N, hy0⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
                rwa [← hidx]
          · refine ⟨fun hi1 => ?_, fun hi2 => ?_, fun _ => ?_, by omega⟩
            · exact SoftReach2.step _ _ ih
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, (d1N : Int),
                  dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; exact hrel', Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
            · have hy1_lt : i.val - (d1N + q0) < mY := by omega
              have hst1 := SoftReach2.step _ _ ih
                (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, j,
                  q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
              exact SoftReach2.step _ _ hst1
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                  (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
            · refine ⟨by omega, ?_⟩
              have hidx : (⟨i.val - d1N, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
              rw [hidx]; exact ih
        · by_cases hd_lt2 : d < ((d1N + q0 : Nat) : Int)
          · exact absurd hfc (hno_fmc_bet d hd_gt hd_lt2)
          · have hdR : ((d1N + q0 : Nat) : Int) ≤ d := by omega
            have hi2 : d1N + q0 ≤ i.val := by omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact SoftReach2.step _ _ (ih.2.1 hi2)
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int),
                  dropSegX_fmc_R h hdR hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                (hnq_new _)
            · have hst := SoftReach2.step _ _ ih
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int),
                  dropSegX_fmc_R h hdR hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hnq_new _)
              refine ⟨fun hi1 => hbridge_lr hi1.1 hi1.2 hi2 hst, fun _ => hst,
                fun ⟨_, hbad⟩ => absurd hi2 (by omega), fun ⟨_, hbad⟩ => by omega⟩
  intro u hu
  cases u with
  | inr j => exact hreach_prop (hinv.hreach (.inr j) hu)
  | inl i =>
    have hi_lt := i.isLt
    by_cases hi1 : i.val < d1N + mY
    · have hu' : pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₀ ∨ pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₂ ∨ pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₃ := by
        dsimp [pairAt] at hu ⊢
        rwa [dropSeg_eq_left_of_fmc h hfc1 hfc2 hi_lt hi1] at hu
      exact (hreach_prop (hinv.hreach (.inl ⟨i.val, by omega⟩) hu')).1 ⟨hi1, hi_lt⟩
    · have hi_ge : d1N ≤ i.val := by omega
      have hu' : pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₀ ∨ pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₂ ∨ pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .col c₃ := by
        dsimp [pairAt] at hu ⊢
        rwa [dropSeg_eq_ge X h hi_lt hi_ge] at hu
      have hres := (hreach_prop (hinv.hreach (.inl ⟨i.val + q0, by omega⟩) hu')).2.1 (by dsimp; omega)
      have hidx : (⟨i.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i := Fin.ext (by dsimp; omega)
      rwa [← hidx]

private def DropSegXStarProp {mX mY q : Nat} (d1N q0 : Nat) (h : d1N + q0 ≤ mX)
    (X : PWord mX q) (Y : PWord mY q) (u₀ : VSlot (mX - q0) mY) : VSlot mX mY → Prop
  | .inl i =>
      pairAt X Y (.inl i) = .star ∧
      (∀ hi1 : i.val < d1N + mY ∧ i.val < mX - q0,
        SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inl ⟨i.val, hi1.2⟩)) ∧
      (∀ hi2 : d1N + q0 ≤ i.val,
        SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inl ⟨i.val - q0, by omega⟩)) ∧
      (∀ hi3 : mX - q0 ≤ i.val ∧ i.val < d1N + q0,
        ∃ hy : i.val - d1N < mY,
          SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inr ⟨i.val - d1N, hy⟩)) ∧
      ¬ (d1N + mY ≤ i.val ∧ i.val < d1N + q0)
  | .inr j =>
      pairAt X Y (.inr j) = .star ∧
      SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inr j)

theorem dropSegX_starConn_transfer {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat} (hq0_pos : 0 < q0) (h : d1N + q0 ≤ mX)
    (hd1_mY : d1N + mY ≤ mX) (_hrem : 2 * dstar + 1 ≤ mX - (d1N + q0))
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    (hno_fmc_bet : ∀ d : Int, (d1N : Int) < d → d < ((d1N + q0 : Nat) : Int) →
      ¬ FullMatchCross X Y d)
    (hp_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → d1N + q0 < p ∧ mX - p < d1N + mY) :
    ∀ u v : VSlot (mX - q0) mY,
      pairAt (dropSeg d1N q0 h X) Y u = .star →
      pairAt (dropSeg d1N q0 h X) Y v = .star →
      SoftStarConn (dropSeg d1N q0 h X) Y u v := by
  have hfmY_q0 := dropSeg_fmY_of_fmc_pair hd1_mY hfc1 hfc2
  have hX_st_R : ∀ {x : Nat} (hx : x < mX) (hx2 : d1N + q0 ≤ x), X ⟨x, hx⟩ = .star →
      dropSeg d1N q0 h X ⟨x - q0, by omega⟩ = .star := by
    intro x hx hx2 hst
    rw [dropSeg_eq_ge X h (by omega) (by omega)]
    have hidx : (⟨x - q0 + q0, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hst
  have hX_st_L : ∀ {x : Nat} (hx : x < mX) (hx1 : x < d1N + mY) (hx_mx : x < mX - q0),
      X ⟨x, hx⟩ = .star → dropSeg d1N q0 h X ⟨x, hx_mx⟩ = .star := by
    intro x hx hx1 hx_mx hst
    rw [dropSeg_eq_left_of_fmc h hfc1 hfc2 hx_mx hx1]
    exact hst
  have hbridge_lr : ∀ (u₀ : VSlot (mX - q0) mY) {x : Nat} (hx : x < mX)
      (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      X ⟨x, hx⟩ = .star →
      SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inl ⟨x - q0, by omega⟩) →
      SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inl ⟨x, hx_mx⟩) := by
    intro u₀ x hx hx1 hx_mx hx2 hst hsc
    have hYj1 : Y ⟨x - (d1N + q0), by omega⟩ = .star :=
      (hfc2.2 x hx (x - (d1N + q0)) (by omega) (by omega)).symm.trans hst
    have hYj2 : Y ⟨x - d1N, by omega⟩ = .star :=
      (hfc1.2 x hx (x - d1N) (by omega) (by omega)).symm.trans hst
    have hsc1 : SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftStarConn.step hsc (Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj1
    have hsc2 : SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inr ⟨x - d1N, by omega⟩) :=
      SoftStarConn.step hsc1 (Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩, q0,
        hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj2
    exact SoftStarConn.step hsc2 (Or.inr (Or.inr ⟨⟨x, hx_mx⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
      dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hX_st_L hx hx1 hx_mx hst)
  have hbridge_rl : ∀ (u₀ : VSlot (mX - q0) mY) {x : Nat} (hx : x < mX)
      (hx1 : x < d1N + mY) (hx_mx : x < mX - q0) (hx2 : d1N + q0 ≤ x),
      X ⟨x, hx⟩ = .star →
      SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inl ⟨x, hx_mx⟩) →
      SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inl ⟨x - q0, by omega⟩) := by
    intro u₀ x hx hx1 hx_mx hx2 hst hsc
    have hYj1 : Y ⟨x - (d1N + q0), by omega⟩ = .star :=
      (hfc2.2 x hx (x - (d1N + q0)) (by omega) (by omega)).symm.trans hst
    have hYj2 : Y ⟨x - d1N, by omega⟩ = .star :=
      (hfc1.2 x hx (x - d1N) (by omega) (by omega)).symm.trans hst
    have hsc1 : SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inr ⟨x - d1N, by omega⟩) :=
      SoftStarConn.step hsc (Or.inr (Or.inr ⟨⟨x, hx_mx⟩, ⟨x - d1N, by omega⟩, (d1N : Int),
        dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj2
    have hsc2 : SoftStarConn (dropSeg d1N q0 h X) Y u₀ (.inr ⟨x - (d1N + q0), by omega⟩) :=
      SoftStarConn.step hsc1 (Or.inr (Or.inl ⟨⟨x - (d1N + q0), by omega⟩, ⟨x - d1N, by omega⟩, q0,
        hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hYj1
    exact SoftStarConn.step hsc2 (Or.inr (Or.inr ⟨⟨x - q0, by omega⟩, ⟨x - (d1N + q0), by omega⟩, (d1N : Int),
      dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hX_st_R hx hx2 hst)
  have hinv_star : ∀ (u₀ : VSlot (mX - q0) mY) {a b : VSlot mX mY},
      DropSegXStarProp d1N q0 h X Y u₀ a → StarConn X Y a b →
      DropSegXStarProp d1N q0 h X Y u₀ b := by
    intro u₀ a b ha hsc
    induction hsc with
    | refl _ => exact ha
    | @step x y _ hedge hwy ih =>
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · have hpb := hp_bnd p hp0 hfm
        have hfm' := dropSegX_fmX_transfer h hfc1 hfc2 hp_bnd hp0 hfm
        have hi1_lt : i₁.val < d1N + mY := by have := i₂.isLt; omega
        have hi1_mx : i₁.val < mX - q0 := by have := i₂.isLt; omega
        have hi2_ge : d1N + q0 ≤ i₂.val := by omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hst := SoftStarConn.step (ih.2.1 ⟨hi1_lt, hi1_mx⟩)
            (Or.inl ⟨⟨i₁.val, hi1_mx⟩, ⟨i₂.val - q0, by omega⟩,
              p - q0, by omega, hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            (hX_st_R i₂.isLt hi2_ge hwy)
          refine ⟨hwy, fun hi2_lt => hbridge_lr u₀ i₂.isLt hi2_lt.1 hi2_lt.2 hi2_ge hwy hst,
            fun _ => hst, fun ⟨_, hbad⟩ => absurd hi2_ge (by omega), fun ⟨_, hbad⟩ => by omega⟩
        · have hst := SoftStarConn.step (ih.2.2.1 hi2_ge)
            (Or.inl ⟨⟨i₁.val, hi1_mx⟩, ⟨i₂.val - q0, by omega⟩,
              p - q0, by omega, hfm', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
            (hX_st_L i₁.isLt hi1_lt hi1_mx hwy)
          refine ⟨hwy, fun _ => hst, fun hi1_ge => hbridge_rl u₀ i₁.isLt hi1_lt hi1_mx hi1_ge hwy hst,
            fun ⟨hbad, _⟩ => absurd hi1_mx (by omega), fun ⟨hbad, _⟩ => by omega⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hwy, SoftStarConn.step ih.2 (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inl ⟨rfl, rfl⟩⟩)) hwy⟩
        · exact ⟨hwy, SoftStarConn.step ih.2 (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hjb, Or.inr ⟨rfl, rfl⟩⟩)) hwy⟩
      · have hi_lt := i.isLt; have hj_lt := j.isLt
        have htri : d < (d1N : Int) ∨ d = (d1N : Int) ∨ (d1N : Int) < d := by omega
        rcases htri with hd_lt | hd_eq | hd_gt
        · have hfmY := fmY_of_fmc_lt hd1_mY hd_lt hfc1 hfc
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
            · exact ⟨hwy, SoftStarConn.step (ih.2.1 hi1)
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, d,
                  dropSegX_fmc_L h hfc1 hfc2 (by omega) hfc, by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩))
                hwy⟩
            · by_cases hi2 : d1N + q0 ≤ i.val
              · have hy0_lt : i.val - d1N < mY := by omega
                have hy1_lt : i.val - (d1N + q0) < mY := by omega
                have hYj1 : Y ⟨i.val - (d1N + q0), hy1_lt⟩ = .star :=
                  (hfc2.2 i.val hi_lt (i.val - (d1N + q0)) hy1_lt (by omega)).symm.trans ih.1
                have hYj0 : Y ⟨i.val - d1N, hy0_lt⟩ = .star :=
                  (hfc1.2 i.val hi_lt (i.val - d1N) hy0_lt (by omega)).symm.trans ih.1
                have hst1 := SoftStarConn.step (ih.2.2.1 hi2)
                  (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                    (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj1
                have hst2 := SoftStarConn.step hst1
                  (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, ⟨i.val - d1N, hy0_lt⟩,
                    q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj0
                exact ⟨hwy, SoftStarConn.step hst2
                  (Or.inr (Or.inl ⟨⟨i.val - d1N, hy0_lt⟩, j, ((d1N : Int) - d).toNat,
                    by omega, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hwy⟩
              · rcases ih.2.2.2.1 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                exact ⟨hwy, SoftStarConn.step hgap
                  (Or.inr (Or.inl ⟨⟨i.val - d1N, hy0⟩, j, ((d1N : Int) - d).toNat,
                    by omega, hfmY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hwy⟩
          · refine ⟨hwy, fun hi1 => ?_, fun hi2 => ?_, fun _ => ?_, by omega⟩
            · exact SoftStarConn.step ih.2
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, d,
                  dropSegX_fmc_L h hfc1 hfc2 (by omega) hfc, by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩))
                (hX_st_L hi_lt hi1.1 hi1.2 hwy)
            · have hy0_lt : i.val - d1N < mY := by omega
              have hy1_lt : i.val - (d1N + q0) < mY := by omega
              have hYj1 : Y ⟨i.val - (d1N + q0), hy1_lt⟩ = .star :=
                (hfc2.2 i.val hi_lt (i.val - (d1N + q0)) hy1_lt (by omega)).symm.trans hwy
              have hYj0 : Y ⟨i.val - d1N, hy0_lt⟩ = .star :=
                (hfc1.2 i.val hi_lt (i.val - d1N) hy0_lt (by omega)).symm.trans hwy
              have hst1 := SoftStarConn.step ih.2
                (Or.inr (Or.inl ⟨⟨i.val - d1N, hy0_lt⟩, j, ((d1N : Int) - d).toNat,
                  by omega, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hYj0
              have hst2 := SoftStarConn.step hst1
                (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, ⟨i.val - d1N, hy0_lt⟩,
                  q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hYj1
              exact SoftStarConn.step hst2
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                  (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hX_st_R hi_lt hi2 hwy)
            · refine ⟨by omega, ?_⟩
              have hYj0 : Y ⟨i.val - d1N, by omega⟩ = .star :=
                (hfc1.2 i.val hi_lt (i.val - d1N) (by omega) (by omega)).symm.trans hwy
              exact SoftStarConn.step ih.2
                (Or.inr (Or.inl ⟨⟨i.val - d1N, by omega⟩, j, ((d1N : Int) - d).toNat,
                  by omega, hfmY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hYj0
        · have hrel' : (i.val : Int) - (d1N : Int) = (j.val : Int) := by rw [← hd_eq]; exact hrel
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hi1 : i.val < d1N + mY ∧ i.val < mX - q0
            · exact ⟨hwy, SoftStarConn.step (ih.2.1 hi1)
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, (d1N : Int),
                  dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; exact hrel', Or.inl ⟨rfl, rfl⟩⟩))
                hwy⟩
            · by_cases hi2 : d1N + q0 ≤ i.val
              · have hy1_lt : i.val - (d1N + q0) < mY := by omega
                have hYj1 : Y ⟨i.val - (d1N + q0), hy1_lt⟩ = .star :=
                  (hfc2.2 i.val hi_lt (i.val - (d1N + q0)) hy1_lt (by omega)).symm.trans ih.1
                have hst1 := SoftStarConn.step (ih.2.2.1 hi2)
                  (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                    (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                    by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hYj1
                exact ⟨hwy, SoftStarConn.step hst1
                  (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, j,
                    q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hwy⟩
              · rcases ih.2.2.2.1 ⟨by omega, by omega⟩ with ⟨hy0, hgap⟩
                have hidx : (⟨i.val - d1N, hy0⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
                exact ⟨hwy, by rwa [← hidx]⟩
          · refine ⟨hwy, fun hi1 => ?_, fun hi2 => ?_, fun _ => ?_, by omega⟩
            · exact SoftStarConn.step ih.2
                (Or.inr (Or.inr ⟨⟨i.val, hi1.2⟩, j, (d1N : Int),
                  dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1, by dsimp; exact hrel', Or.inr ⟨rfl, rfl⟩⟩))
                (hX_st_L hi_lt hi1.1 hi1.2 hwy)
            · have hy1_lt : i.val - (d1N + q0) < mY := by omega
              have hYj1 : Y ⟨i.val - (d1N + q0), hy1_lt⟩ = .star :=
                (hfc2.2 i.val hi_lt (i.val - (d1N + q0)) hy1_lt (by omega)).symm.trans hwy
              have hst1 := SoftStarConn.step ih.2
                (Or.inr (Or.inl ⟨⟨i.val - (d1N + q0), hy1_lt⟩, j,
                  q0, hq0_pos, hfmY_q0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hYj1
              exact SoftStarConn.step hst1
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, ⟨i.val - (d1N + q0), hy1_lt⟩,
                  (d1N : Int), dropSegX_fmc_L h hfc1 hfc2 (Int.le_refl _) hfc1,
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hX_st_R hi_lt hi2 hwy)
            · refine ⟨by omega, ?_⟩
              have hidx : (⟨i.val - d1N, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
              rw [hidx]; exact ih.2
        · by_cases hd_lt2 : d < ((d1N + q0 : Nat) : Int)
          · exact absurd hfc (hno_fmc_bet d hd_gt hd_lt2)
          · have hdR : ((d1N + q0 : Nat) : Int) ≤ d := by omega
            have hi2 : d1N + q0 ≤ i.val := by omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hwy, SoftStarConn.step (ih.2.2.1 hi2)
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int),
                  dropSegX_fmc_R h hdR hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hwy⟩
            · have hst := SoftStarConn.step ih.2
                (Or.inr (Or.inr ⟨⟨i.val - q0, by omega⟩, j, d - (q0 : Int),
                  dropSegX_fmc_R h hdR hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hX_st_R hi_lt hi2 hwy)
              refine ⟨hwy, fun hi1 => hbridge_lr u₀ hi_lt hi1.1 hi1.2 hi2 hwy hst,
                fun _ => hst, fun ⟨_, hbad⟩ => absurd hi2 (by omega), fun ⟨_, hbad⟩ => by omega⟩
  intro u v hu hv
  cases u with
  | inr j =>
    have hinit : DropSegXStarProp d1N q0 h X Y (.inr j) (.inr j) := ⟨hu, SoftStarConn.refl (.inr j) hu⟩
    cases v with
    | inr j' => exact (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inr j') hu hv)).2
    | inl i' =>
      have hi'_lt := i'.isLt
      by_cases hi1 : i'.val < d1N + mY
      · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .star := by
          dsimp [pairAt] at hv ⊢; rwa [dropSeg_eq_left_of_fmc h hfc1 hfc2 hi'_lt hi1] at hv
        exact (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val, by omega⟩) hu hv')).2.1 ⟨hi1, hi'_lt⟩
      · have hi_ge : d1N ≤ i'.val := by omega
        have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .star := by
          dsimp [pairAt] at hv ⊢; rwa [dropSeg_eq_ge X h hi'_lt hi_ge] at hv
        have hres := (hinv_star (.inr j) hinit (hinv.hsconn (.inr j) (.inl ⟨i'.val + q0, by omega⟩) hu hv')).2.2.1 (by dsimp; omega)
        have hidx : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i' := Fin.ext (by dsimp; omega)
        rwa [← hidx]
  | inl i =>
    have hi_lt := i.isLt
    by_cases hi1 : i.val < d1N + mY
    · have hu' : pairAt X Y (.inl ⟨i.val, by omega⟩) = .star := by
        dsimp [pairAt] at hu ⊢; rwa [dropSeg_eq_left_of_fmc h hfc1 hfc2 hi_lt hi1] at hu
      have hinit : DropSegXStarProp d1N q0 h X Y (.inl i) (.inl ⟨i.val, by omega⟩) :=
        ⟨hu', fun _ => SoftStarConn.refl (.inl i) hu,
         fun hi2 => hbridge_rl (.inl i) (by omega) hi1 hi_lt hi2 hu' (SoftStarConn.refl (.inl i) hu),
         fun ⟨hbad, _⟩ => by dsimp at hbad; omega,
         fun ⟨hbad, _⟩ => by dsimp at hbad; omega⟩
      cases v with
      | inr j' => exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inr j') hu' hv)).2
      | inl i' =>
        have hi'_lt := i'.isLt
        by_cases hi1' : i'.val < d1N + mY
        · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [dropSeg_eq_left_of_fmc h hfc1 hfc2 hi'_lt hi1'] at hv
          exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu' hv')).2.1 ⟨hi1', hi'_lt⟩
        · have hi_ge' : d1N ≤ i'.val := by omega
          have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [dropSeg_eq_ge X h hi'_lt hi_ge'] at hv
          have hres := (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val, by omega⟩) (.inl ⟨i'.val + q0, by omega⟩) hu' hv')).2.2.1 (by dsimp; omega)
          have hidx : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i' := Fin.ext (by dsimp; omega)
          rwa [← hidx]
    · have hi_ge : d1N ≤ i.val := by omega
      have hu' : pairAt X Y (.inl ⟨i.val + q0, by omega⟩) = .star := by
        dsimp [pairAt] at hu ⊢; rwa [dropSeg_eq_ge X h hi_lt hi_ge] at hu
      have hinit : DropSegXStarProp d1N q0 h X Y (.inl i) (.inl ⟨i.val + q0, by omega⟩) :=
        ⟨hu', fun hi1' => by dsimp at hi1'; omega,
         fun _ => by
           have hidx : (⟨i.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i := Fin.ext (by dsimp; omega)
           exact (congrArg (fun x => SoftStarConn (dropSeg d1N q0 h X) Y (.inl i) (.inl x)) hidx).mpr
             (SoftStarConn.refl (.inl i) hu),
         fun ⟨_, hbad⟩ => by dsimp at hbad; omega,
         fun ⟨_, hbad⟩ => by dsimp at hbad; omega⟩
      cases v with
      | inr j' => exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inr j') hu' hv)).2
      | inl i' =>
        have hi'_lt := i'.isLt
        by_cases hi1' : i'.val < d1N + mY
        · have hv' : pairAt X Y (.inl ⟨i'.val, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [dropSeg_eq_left_of_fmc h hfc1 hfc2 hi'_lt hi1'] at hv
          exact (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inl ⟨i'.val, by omega⟩) hu' hv')).2.1 ⟨hi1', hi'_lt⟩
        · have hi_ge' : d1N ≤ i'.val := by omega
          have hv' : pairAt X Y (.inl ⟨i'.val + q0, by omega⟩) = .star := by
            dsimp [pairAt] at hv ⊢; rwa [dropSeg_eq_ge X h hi'_lt hi_ge'] at hv
          have hres := (hinv_star (.inl i) hinit (hinv.hsconn (.inl ⟨i.val + q0, by omega⟩) (.inl ⟨i'.val + q0, by omega⟩) hu' hv')).2.2.1 (by dsimp; omega)
          have hidx : (⟨i'.val + q0 - q0, by omega⟩ : Fin (mX - q0)) = i' := Fin.ext (by dsimp; omega)
          rwa [← hidx]

theorem dropSegX_blocksCross_reduce {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    {d1N q0 : Nat} (hbnd : d1N + q0 + mY ≤ mX)
    (hfc1 : FullMatchCross X Y (d1N : Int))
    (hfc2 : FullMatchCross X Y ((d1N + q0 : Nat) : Int))
    (hgap_unreach : ∀ i : Fin mX, d1N + mY ≤ i.val → i.val < d1N + q0 → ¬ Reach2 X Y dstar (.inl i))
    (hgap_nostar : ∀ i : Fin mX, d1N + mY ≤ i.val → i.val < d1N + q0 → X i ≠ .star)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (dropSeg d1N q0 (by omega) X) Y c := by
  by_cases hdL : delta ≤ (d1N : Int)
  · refine Or.inr (Or.inr ⟨delta, ?_, ?_⟩)
    · intro x hx y hy hrel
      have hx1 : x < d1N + mY := by omega
      rw [dropSeg_eq_left_of_fmc (by omega) hfc1 hfc2 hx hx1]
      exact hbc.1 x (by omega) y hy hrel
    · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
      have hx1 : x < d1N + mY := by omega
      refine ⟨x, by omega, y, hy, hrel, ?_⟩
      rw [dropSeg_eq_left_of_fmc (by omega) hfc1 hfc2 (by omega) hx1]
      exact hw
  · by_cases hdR : ((d1N + q0 : Nat) : Int) ≤ delta
    · refine Or.inr (Or.inr ⟨delta - (q0 : Int), ?_, ?_⟩)
      · intro x hx y hy hrel
        have hx_ge : d1N ≤ x := by omega
        rw [dropSeg_eq_ge X (by omega) hx hx_ge]
        exact hbc.1 (x + q0) (by omega) y hy (by omega)
      · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
        have hx_ge : d1N + q0 ≤ x := by omega
        refine ⟨x - q0, by omega, y, hy, by omega, ?_⟩
        rw [dropSeg_eq_ge X (by omega) (by omega) (by omega)]
        have hidx : (⟨x - q0 + q0, by omega⟩ : Fin mX) = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hw
    · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
      have hnot_gap : ¬ (d1N + mY ≤ x ∧ x < d1N + q0) := by
        intro ⟨hg1, hg2⟩
        rcases hw with ⟨hst, _⟩ | ⟨hcol, _⟩
        · exact hgap_nostar ⟨x, hx⟩ hg1 hg2 hst
        · refine hgap_unreach ⟨x, hx⟩ hg1 hg2 ?_
          apply hinv.hreach (.inl ⟨x, hx⟩)
          dsimp [pairAt]
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hcol
          · exact Or.inr (Or.inl hcol)
          · exact Or.inr (Or.inr (Or.inl hcol))
          · exact Or.inr (Or.inr (Or.inr hcol))
      by_cases hx1 : x < d1N + mY
      · let s : Nat := (delta - (d1N : Int)).toNat
        have hs0 : 0 < s := by dsimp [s]; omega
        have hsmY : s < mY := by dsimp [s]; omega
        refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
        · let i : Nat := j + d1N + s
          have hi_lt : i < mX := by dsimp [i, s]; omega
          have h1 := hfc1.2 i hi_lt (j + s) hj (by dsimp [i]; omega)
          have h2 := hbc.1 i hi_lt j (by omega) (by dsimp [i, s]; omega)
          exact r4y_blockPair_eqR h1.symm (r4y_blockPair h2)
        · refine ⟨y, by dsimp [s]; omega, ?_⟩
          have h1 := hfc1.2 x hx (y + s) (by dsimp [s]; omega) (by dsimp [s]; omega)
          rw [← h1]
          rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inr ⟨h2', h1'⟩
          · exact Or.inl ⟨h2', h1'⟩
      · have hx2 : d1N + q0 ≤ x := by omega
        let s : Nat := (((d1N + q0 : Nat) : Int) - delta).toNat
        have hs0 : 0 < s := by dsimp [s]; omega
        have hsmY : s < mY := by dsimp [s]; omega
        refine Or.inr (Or.inl ⟨s, hs0, hsmY, fun j hj => ?_, ?_⟩)
        · let i : Nat := j + (d1N + q0)
          have hi_lt : i < mX := by dsimp [i]; omega
          have h1 := hfc2.2 i hi_lt j (by omega) (by dsimp [i]; omega)
          have h2 := hbc.1 i hi_lt (j + s) hj (by dsimp [i, s]; omega)
          exact r4y_blockPair_eqL h1.symm h2
        · refine ⟨x - (d1N + q0), by dsimp [s]; omega, ?_⟩
          have h1 := hfc2.2 x hx (x - (d1N + q0)) (by omega) (by omega)
          have hidx : (⟨(x - (d1N + q0)) + s, by dsimp [s]; omega⟩ : Fin mY) = ⟨y, hy⟩ :=
            Fin.ext (by dsimp [s]; omega)
          rw [← h1, hidx]
          exact hw

/-! ### Universal Graph, Symmetry, and Well-Ordering Helpers -/

theorem starCrossShift_swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (hsc : StarCrossShift X Y delta) : StarCrossShift Y X (-delta) := by
  refine ⟨⟨fun heq h0 => hsc.1.1 heq.symm (by omega), fun y hy x hx hrel => ?_⟩, ?_⟩
  · exact (hsc.1.2 x hx y hy (by omega)).symm
  · rcases hsc.2 with ⟨i, j, hrel, hxi, hyj⟩
    exact ⟨j, i, by omega, hyj, hxi⟩

theorem starYYShift_rem_ge {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hSY : StarYYShift Y dstar pY) :
    2 * dstar + 1 ≤ mY - pY ∧ dstar + 1 ≤ pY ∧ pY < mY := by
  rcases hSY with ⟨hp1, hp2, hfm, j, hj, hst⟩
  have h1 := hmin.2 (.inr ⟨j, by omega⟩) hst
  have hst2 : Y ⟨j + pY, hj⟩ = .star := by
    have he := hfm j hj
    rw [← he]; exact hst
  have h2 := hmin.2 (.inr ⟨j + pY, hj⟩) hst2
  dsimp [vslotDist2, slotDist] at h1 h2
  omega

theorem exists_min_nat_le (P : Nat → Prop) :
    ∀ bound : Nat, (∃ n : Nat, n ≤ bound ∧ P n) →
      ∃ n : Nat, n ≤ bound ∧ P n ∧ ∀ k : Nat, k < n → ¬ P k := by
  intro bound hex
  induction bound with
  | zero =>
    rcases hex with ⟨n, hn, hp⟩
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    exact ⟨0, Nat.le_refl 0, hp, fun k hk => by omega⟩
  | succ b ih =>
    by_cases hle : ∃ n : Nat, n ≤ b ∧ P n
    · obtain ⟨n, hn, hp, hmin⟩ := ih hle
      exact ⟨n, Nat.le_succ_of_le hn, hp, hmin⟩
    · rcases hex with ⟨n, hn, hp⟩
      have hnb : n = b + 1 := by
        cases Nat.lt_or_eq_of_le hn with
        | inl hlt => exact False.elim (hle ⟨n, Nat.lt_succ_iff.mp hlt, hp⟩)
        | inr heq => exact heq
      subst hnb
      exact ⟨b + 1, Nat.le_refl _, hp, fun k hk => fun hpk => hle ⟨k, Nat.lt_succ_iff.mp hk, hpk⟩⟩

theorem min_step_back {x r l : Nat} (_hr : 0 < r) (hx : l ≤ x)
    (hex : ∃ k : Nat, 1 ≤ k ∧ k * r ≤ x ∧ x - k * r < l) :
    ∃ k : Nat, 1 ≤ k ∧ k * r ≤ x ∧ x - k * r < l ∧ l ≤ x - (k - 1) * r ∧
      (k - 1) * r + r = k * r := by
  obtain ⟨k0, hk0_1, hk0_le, hk0_lt⟩ := hex
  obtain ⟨k, _, ⟨hk1, hk_le, hk_lt⟩, hmin⟩ :=
    exists_min_nat_le (fun m => 1 ≤ m ∧ m * r ≤ x ∧ x - m * r < l) k0
      ⟨k0, Nat.le_refl _, hk0_1, hk0_le, hk0_lt⟩
  have hk_mul : (k - 1) * r + r = k * r := by
    have h1 : (k - 1).succ * r = (k - 1) * r + r := Nat.succ_mul (k - 1) r
    have heq : (k - 1).succ = k := by omega
    rw [heq] at h1
    exact h1.symm
  have hprev : l ≤ x - (k - 1) * r := by
    by_cases hk_eq : k = 1
    · subst hk_eq; simp; exact hx
    · have hk1_ge : 1 ≤ k - 1 := by omega
      have hk1_le : (k - 1) * r ≤ x := by omega
      by_cases hlt : x - (k - 1) * r < l
      · exact False.elim (hmin (k - 1) (by omega) ⟨hk1_ge, hk1_le, hlt⟩)
      · omega
  exact ⟨k, hk1, hk_le, hk_lt, hprev, hk_mul⟩

theorem fullMatchEdge_symm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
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

theorem reach2_escape_from_S {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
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
    · exact ⟨v, u, hv, fullMatchEdge_symm he, hu⟩

theorem starConn_escape_from_S {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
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

end WordOverlapProofs.Pair
