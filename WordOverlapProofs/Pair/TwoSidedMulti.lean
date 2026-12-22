/-
  General two-sided rectangular multi-star reduction (`|S| ≥ 3`):

    Part 1: Shared projection, soft-cross, gap-bridge, and `SoftRectInv` helpers
            (`softRectInv_to_inv_or_false`).
    Part 2: Contractions `R4_SimSplice` (`rect_r4_sim_splice_contract`) and
            `R4_CY_Ov` (`rect_r4_cy_ov_contract`), plus `r4Y'` transfer infrastructure.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.TwoSidedMultiDefs

namespace WordOverlapProofs.Pair

/-! ### Part 1: Shared Infrastructure and `SoftRectInv` -/

def SoftFullMatchCross {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (delta : Int) : Prop :=
  ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) → X ⟨x, hx⟩ = Y ⟨y, hy⟩

def SoftEdge {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (u v : VSlot mX mY) : Prop :=
  (∃ (i₁ i₂ : Fin mX) (p : Nat), 0 < p ∧ FullMatch1 X p ∧ i₂.val = i₁.val + p ∧
    ((u = .inl i₁ ∧ v = .inl i₂) ∨ (u = .inl i₂ ∧ v = .inl i₁))) ∨
  (∃ (j₁ j₂ : Fin mY) (p : Nat), 0 < p ∧ FullMatch1 Y p ∧ j₂.val = j₁.val + p ∧
    ((u = .inr j₁ ∧ v = .inr j₂) ∨ (u = .inr j₂ ∧ v = .inr j₁))) ∨
  (∃ (i : Fin mX) (j : Fin mY) (delta : Int), SoftFullMatchCross X Y delta ∧
    (i.val : Int) - delta = (j.val : Int) ∧
    ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)))

inductive SoftReach2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) :
    VSlot mX mY → Prop where
  | shell (u : VSlot mX mY) : pairAt X Y u ≠ .qmark → vslotDist2 mX mY u ≤ dstar →
      SoftReach2 X Y dstar u
  | step (u v : VSlot mX mY) : SoftReach2 X Y dstar u → SoftEdge X Y u v →
      pairAt X Y v ≠ .qmark → SoftReach2 X Y dstar v

inductive SoftStarConn {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) :
    VSlot mX mY → VSlot mX mY → Prop where
  | refl (u : VSlot mX mY) : pairAt X Y u = .star → SoftStarConn X Y u u
  | step {u v w : VSlot mX mY} : SoftStarConn X Y u v → SoftEdge X Y v w →
      pairAt X Y w = .star → SoftStarConn X Y u w

structure SoftRectInv {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 1 ≤ mX
  hmY : 2 * dstar + 1 ≤ mY
  hmin : HasMinStarDist2 X Y dstar
  hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark
  hstarX : ∃ i : Fin mX, X i = .star
  hstarY : ∃ j : Fin mY, Y j = .star
  hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → SoftStarConn X Y u v
  h01 : c₀ ≠ c₁
  h02 : c₀ ≠ c₂
  h03 : c₀ ≠ c₃
  h12 : c₁ ≠ c₂
  h13 : c₁ ≠ c₃
  h23 : c₂ ≠ c₃
  hreach : ∀ u : VSlot mX mY,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    SoftReach2 X Y dstar u
  hb0 : Blocks2 X Y c₀
  hb1 : Blocks2 X Y c₁
  hb2 : Blocks2 X Y c₂
  hb3 : Blocks2 X Y c₃

private theorem softFullMatchCross_to_strict {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {delta : Int} (h : SoftFullMatchCross X Y delta) :
    FullMatchCross X Y delta := by
  refine ⟨fun heq hd0 => ?_, h⟩
  subst heq; subst hd0
  apply hne rfl
  funext i
  exact h i.val i.isLt i.val i.isLt (by omega)

private theorem softEdge_to_strict {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {u v : VSlot mX mY} (he : SoftEdge X Y u v) : FullMatchEdge X Y u v := by
  rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hp⟩ | ⟨j₁, j₂, p, hp0, hfm, hj, hp⟩ |
      ⟨i, j, d, hfc, hrel, hp⟩
  · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, hp⟩
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, hp⟩)
  · exact Or.inr (Or.inr ⟨i, j, d, softFullMatchCross_to_strict hne hfc, hrel, hp⟩)

private theorem softReach2_to_strict {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {u : VSlot mX mY} (hr : SoftReach2 X Y dstar u) : Reach2 X Y dstar u := by
  induction hr with
  | shell u hnq hle => exact Reach2.shell u hnq hle
  | step u v _ hedge hnq ih => exact Reach2.step u v ih (softEdge_to_strict hne hedge) hnq

private theorem softStarConn_to_strict {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {u v : VSlot mX mY} (hs : SoftStarConn X Y u v) : StarConn X Y u v := by
  induction hs with
  | refl h => exact StarConn.refl _ h
  | step _ hedge hw ih => exact StarConn.step ih (softEdge_to_strict hne hedge) hw

private theorem soft_eq_words_false {m q dstar : Nat} {W : PWord m q} {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 1 ≤ m)
    (hmin : HasMinStarDist2 W W dstar)
    (hnq : ∀ u : VSlot m m, pairAt W W u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt W W u = .star → pairAt W W v = .star → SoftStarConn W W u v)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : VSlot m m,
      (pairAt W W u = .col c₀ ∨ pairAt W W u = .col c₁ ∨
       pairAt W W u = .col c₂ ∨ pairAt W W u = .col c₃) →
      SoftReach2 W W dstar u)
    (hb0 : Blocks2 W W c₀) (hb1 : Blocks2 W W c₁)
    (hb2 : Blocks2 W W c₂) (hb3 : Blocks2 W W c₃) : False := by
  have hmin1 : HasMinStarDist1 W dstar := by
    constructor
    · rcases hmin.1 with ⟨u, hust, hud⟩
      cases u with
      | inl i => exact ⟨i, hust, hud⟩
      | inr j => exact ⟨j, hust, hud⟩
    · intro i hi; exact hmin.2 (.inl i) hi
  have hnq1 : ∀ i : Fin m, W i ≠ .qmark := fun i => hnq (.inl i)
  let proj : VSlot m m → Fin m
    | .inl i => i
    | .inr j => j
  have pair_proj : ∀ u : VSlot m m, W (proj u) = pairAt W W u := fun u => by cases u <;> rfl
  have dist_proj : ∀ u : VSlot m m, slotDist m (proj u) = vslotDist2 m m u := fun u => by
    cases u <;> rfl
  have edge_to_fm : ∀ {u v : VSlot m m}, SoftEdge W W u v →
      proj u = proj v ∨
      (∃ p : Nat, 0 < p ∧ FullMatch1 W p ∧
        ((proj v).val = (proj u).val + p ∨ (proj u).val = (proj v).val + p)) := by
    intro u v he
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨i, j, d, hfc, hrel, hpair⟩
    · right; refine ⟨p, hp0, hfm, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by dsimp [proj]; exact hi)
      · exact Or.inr (by dsimp [proj]; exact hi)
    · right; refine ⟨p, hp0, hfm, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by dsimp [proj]; exact hj)
      · exact Or.inr (by dsimp [proj]; exact hj)
    · by_cases hd0 : d = 0
      · left
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Fin.ext (by dsimp [proj]; omega)
      · right
        by_cases hpos : 0 < d
        · refine ⟨d.toNat, by omega, fun x hx => ?_, ?_⟩
          · exact (hfc (x + d.toNat) hx x (by omega) (by omega)).symm
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (by dsimp [proj]; omega)
            · exact Or.inl (by dsimp [proj]; omega)
        · refine ⟨(-d).toNat, by omega, fun x hx => ?_, ?_⟩
          · exact hfc x (by omega) (x + (-d).toNat) hx (by omega)
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (by dsimp [proj]; omega)
            · exact Or.inr (by dsimp [proj]; omega)
  have hsconn1 : ∀ i j : Fin m, W i = .star → W j = .star → StarConn1Tm W i j := by
    intro i j hi hj
    have haux : ∀ {b : VSlot m m}, SoftStarConn W W (.inl i) b →
        StarConn1Tm W i (proj b) := by
      intro b hsc
      induction hsc with
      | refl _ => exact StarConn1Tm.refl i hi
      | @step a b _ he hwb ih =>
        rcases edge_to_fm he with hpeq | ⟨p, hp0, hfm, hdir⟩
        · rwa [← hpeq]
        · have hb_st : W (proj b) = .star := by rw [pair_proj]; exact hwb
          rcases hdir with hR | hL
          · have hbound : (proj a).val + p < m := by omega
            have hstep := StarConn1Tm.stepRight p hp0 hfm hbound ih (by
              have hidx : (⟨(proj a).val + p, hbound⟩ : Fin m) = proj b := Fin.ext hR.symm
              rw [hidx]; exact hb_st)
            have hidx : (⟨(proj a).val + p, hbound⟩ : Fin m) = proj b := Fin.ext hR.symm
            rwa [hidx] at hstep
          · have hbound : p ≤ (proj a).val := by omega
            have hstep := StarConn1Tm.stepLeft p hp0 hfm hbound ih (by
              have hidx : (⟨(proj a).val - p, by omega⟩ : Fin m) = proj b := Fin.ext (by dsimp; omega)
              rw [hidx]; exact hb_st)
            have hidx : (⟨(proj a).val - p, by omega⟩ : Fin m) = proj b := Fin.ext (by dsimp; omega)
            rwa [hidx] at hstep
    exact haux (hsconn (.inl i) (.inl j) hi hj)
  have hreach1 : ∀ u : Fin m,
      (W u = .col c₀ ∨ W u = .col c₁ ∨ W u = .col c₂ ∨ W u = .col c₃) → Reach1 W dstar u := by
    have haux : ∀ {v : VSlot m m}, SoftReach2 W W dstar v → Reach1 W dstar (proj v) := by
      intro v hrv
      induction hrv with
      | shell u hnq_u hle =>
        exact Reach1.shell (proj u) (by rw [pair_proj]; exact hnq_u) (by rw [dist_proj]; exact hle)
      | step a b _ he hnq_b ih =>
        rcases edge_to_fm he with hpeq | ⟨p, hp0, hfm, hdir⟩
        · rwa [← hpeq]
        · rcases hdir with hR | hL
          · have hbound : (proj a).val + p < m := by omega
            have hstep := Reach1.stepRight (proj a) p hp0 hfm hbound ih (by
              have hidx : (⟨(proj a).val + p, hbound⟩ : Fin m) = proj b := Fin.ext hR.symm
              rw [hidx, pair_proj]; exact hnq_b)
            have hidx : (⟨(proj a).val + p, hbound⟩ : Fin m) = proj b := Fin.ext hR.symm
            rwa [hidx] at hstep
          · have hbound : p ≤ (proj a).val := by omega
            have hstep := Reach1.stepLeft (proj a) p hp0 hfm hbound ih (by
              have hidx : (⟨(proj a).val - p, by omega⟩ : Fin m) = proj b := Fin.ext (by dsimp; omega)
              rw [hidx, pair_proj]; exact hnq_b)
            have hidx : (⟨(proj a).val - p, by omega⟩ : Fin m) = proj b := Fin.ext (by dsimp; omega)
            rwa [hidx] at hstep
    intro u hu
    exact haux (hreach (.inl u) hu)
  have hblocks1 : ∀ {c : Fin q}, Blocks2 W W c → ∃ s, Blocks1 W c s := by
    intro c hc
    rcases hc with ⟨s, h⟩ | ⟨s, h⟩ | ⟨delta, h⟩
    · exact ⟨s, h⟩
    · exact ⟨s, h⟩
    · by_cases hd0 : delta = 0
      · subst hd0
        rcases h.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hc'⟩ | ⟨hc', hst⟩⟩
        · have hxy : (⟨x, hx⟩ : Fin m) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hxy] at hst; rw [hst] at hc'; cases hc'
        · have hxy : (⟨x, hx⟩ : Fin m) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hxy] at hc'; rw [hc'] at hst; cases hst
      · by_cases hpos : 0 < delta
        · let s := delta.toNat
          have hlt : s < m := by
            rcases h.2 with ⟨x, hx, y, hy, hrel, _⟩; dsimp [s]; omega
          refine ⟨s, by dsimp [s]; omega, hlt, ?_, ?_⟩
          · intro j hj
            have he := h.1 (j + s) (by dsimp [s] at hj ⊢; omega) j (by omega) (by dsimp [s]; omega)
            rcases he with ⟨hn1, hn2, hcase⟩
            refine ⟨hn2, hn1, ?_⟩
            rcases hcase with eq | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl eq.symm
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
          · rcases h.2 with ⟨x, hx, y, hy, hrel, hw⟩
            refine ⟨y, by dsimp [s]; omega, ?_⟩
            have hidx : (⟨y + s, by dsimp [s]; omega⟩ : Fin m) = ⟨x, hx⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rw [hidx]
            rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact Or.inl ⟨h2, h1⟩
        · let s := (-delta).toNat
          have hlt : s < m := by
            rcases h.2 with ⟨x, hx, y, hy, hrel, _⟩; dsimp [s]; omega
          refine ⟨s, by dsimp [s]; omega, hlt, ?_, ?_⟩
          · intro j hj
            exact h.1 j (by omega) (j + s) (by dsimp [s] at hj ⊢; omega) (by dsimp [s]; omega)
          · rcases h.2 with ⟨x, hx, y, hy, hrel, hw⟩
            refine ⟨x, by dsimp [s]; omega, ?_⟩
            have hidx : (⟨x + s, by dsimp [s]; omega⟩ : Fin m) = ⟨y, hy⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact hw
  rcases hblocks1 hb0 with ⟨s₀, hbs0⟩
  rcases hblocks1 hb1 with ⟨s₁, hbs1⟩
  rcases hblocks1 hb2 with ⟨s₂, hbs2⟩
  rcases hblocks1 hb3 with ⟨s₃, hbs3⟩
  exact one_word_four_blocks_false m W dstar hd1 hm hmin1 hnq1 hsconn1
    h01 h02 h03 h12 h13 h23 hreach1 hbs0 hbs1 hbs2 hbs3

theorem softRectInv_to_inv_or_false {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hs : SoftRectInv X Y dstar c₀ c₁ c₂ c₃) :
    False ∨ RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃ := by
  by_cases hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y
  · right
    exact
      { hd1 := hs.hd1
        hmX := hs.hmX
        hmY := hs.hmY
        hne_sq := hne
        hmin := hs.hmin
        hnq := hs.hnq
        hstarX := hs.hstarX
        hstarY := hs.hstarY
        hsconn := fun u v hu hv => softStarConn_to_strict hne (hs.hsconn u v hu hv)
        h01 := hs.h01
        h02 := hs.h02
        h03 := hs.h03
        h12 := hs.h12
        h13 := hs.h13
        h23 := hs.h23
        hreach := fun u hu => softReach2_to_strict hne (hs.hreach u hu)
        hb0 := hs.hb0
        hb1 := hs.hb1
        hb2 := hs.hb2
        hb3 := hs.hb3 }
  · left
    have hex : ∃ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) = Y := by
      apply Classical.byContradiction
      intro hno
      apply hne
      intro heq hfun
      exact hno ⟨heq, hfun⟩
    rcases hex with ⟨heq, hfun⟩
    subst heq
    have hXY : X = Y := by
      funext i
      exact congrFun hfun i
    subst hXY
    exact soft_eq_words_false hs.hd1 hs.hmY hs.hmin hs.hnq hs.hsconn
      hs.h01 hs.h02 hs.h03 hs.h12 hs.h13 hs.h23 hs.hreach hs.hb0 hs.hb1 hs.hb2 hs.hb3

theorem fullMatchCross_diff_region_makes_fmY {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₁ d₂ : Int} (hd12 : d₁ < d₂)
    (hc1 : FullMatchCross X Y d₁) (hc2 : FullMatchCross X Y d₂)
    (hdiff : ¬ SameRegion mX mY d₁ d₂) :
    FullMatch1 Y (d₂ - d₁).toNat := by
  have hd2_0 : 0 ≤ d₂ := by
    apply Classical.byContradiction
    intro hlt
    exact hdiff (Or.inl ⟨by omega, by omega⟩)
  have hd1_M : d₁ ≤ (mX : Int) - mY := by
    apply Classical.byContradiction
    intro hgt
    exact hdiff (Or.inr (Or.inr ⟨by omega, by omega⟩))
  let p : Nat := (d₂ - d₁).toNat
  intro v hv
  let i : Nat := ((v : Int) + d₂).toNat
  have hi_lt : i < mX := by dsimp [i, p] at hv ⊢; omega
  have h2 := hc2.2 i hi_lt v (by omega) (by dsimp [i]; omega)
  have h1 := hc1.2 i hi_lt (v + p) hv (by dsimp [i, p]; omega)
  exact h2.symm.trans h1

theorem fullMatchCross_hitsGap_is_star {mX mY q dstar pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hXX : StarXXShift X dstar pX) (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    {d : Int} (hfc : FullMatchCross X Y d) (hgap : HitsGap mX mY pX d) :
    StarCrossShift X Y d := by
  rcases hXX with ⟨_, _, hfmX, i₀, hi0, hXi0⟩
  have hgap1 := hgap.1
  have hgap2 := hgap.2
  by_cases hL : d < 0
  · let j : Nat := ((i₀ : Int) - d).toNat
    have hj_lt : j < mY := by dsimp [j]; omega
    have heq := hfc.2 i₀ (by omega) j hj_lt (by dsimp [j]; omega)
    exact ⟨hfc, ⟨i₀, by omega⟩, ⟨j, hj_lt⟩, by dsimp [j]; omega, hXi0, heq.symm.trans hXi0⟩
  · by_cases hM : d ≤ (mX : Int) - mY
    · rcases hstarY with ⟨j₀, hj₀⟩
      let i : Nat := (j₀.val : Int).toNat + d.toNat
      have hi_lt : i < mX := by dsimp [i]; have := j₀.isLt; omega
      have heq := hfc.2 i hi_lt j₀.val j₀.isLt (by dsimp [i]; omega)
      exact ⟨hfc, ⟨i, hi_lt⟩, j₀, by dsimp [i]; omega, heq.trans hj₀, hj₀⟩
    · let j : Nat := ((i₀ + pX : Int) - d).toNat
      have hj_lt : j < mY := by dsimp [j]; omega
      have hXip : X ⟨i₀ + pX, hi0⟩ = .star := (hfmX i₀ hi0).symm.trans hXi0
      have heq := hfc.2 (i₀ + pX) hi0 j hj_lt (by dsimp [j]; omega)
      exact ⟨hfc, ⟨i₀ + pX, hi0⟩, ⟨j, hj_lt⟩, by dsimp [j]; omega, hXip, heq.symm.trans hXip⟩

theorem softReach2_walk_X_r {mX mY q dstar p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 X p) (hnq : ∀ i : Fin mX, X i ≠ .qmark)
    (k a : Nat) (ha : a + k * p < mX)
    (hr : SoftReach2 X Y dstar (.inl ⟨a, by omega⟩)) :
    SoftReach2 X Y dstar (.inl ⟨a + k * p, ha⟩) := by
  induction k generalizing a with
  | zero => simpa using hr
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have ha0 : a + k * p < mX := by omega
    have h1 := ih a ha0 hr
    have hnext : (a + k * p) + p < mX := by omega
    have hedge : SoftEdge X Y (.inl ⟨a + k * p, ha0⟩) (.inl ⟨a + (k + 1) * p, ha⟩) :=
      Or.inl ⟨⟨a + k * p, ha0⟩, ⟨a + (k + 1) * p, ha⟩, p, hp0, hfm, by dsimp; omega,
        Or.inl ⟨rfl, rfl⟩⟩
    exact SoftReach2.step _ _ h1 hedge (hnq ⟨a + (k + 1) * p, ha⟩)

theorem softReach2_walk_X_l {mX mY q dstar p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 X p) (hnq : ∀ i : Fin mX, X i ≠ .qmark)
    (k a : Nat) (hka : k * p ≤ a) (ha : a < mX)
    (hr : SoftReach2 X Y dstar (.inl ⟨a, ha⟩)) :
    SoftReach2 X Y dstar (.inl ⟨a - k * p, by omega⟩) := by
  induction k generalizing a with
  | zero => simpa using hr
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have h1 := ih a (by omega) ha hr
    have hedge : SoftEdge X Y (.inl ⟨a - k * p, by omega⟩) (.inl ⟨a - (k + 1) * p, by omega⟩) :=
      Or.inl ⟨⟨a - (k + 1) * p, by omega⟩, ⟨a - k * p, by omega⟩, p, hp0, hfm,
        by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩
    exact SoftReach2.step _ _ h1 hedge (hnq ⟨a - (k + 1) * p, by omega⟩)

theorem softReach2_walk_Y_r {mX mY q dstar p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 Y p) (hnq : ∀ j : Fin mY, Y j ≠ .qmark)
    (k a : Nat) (ha : a + k * p < mY)
    (hr : SoftReach2 X Y dstar (.inr ⟨a, by omega⟩)) :
    SoftReach2 X Y dstar (.inr ⟨a + k * p, ha⟩) := by
  induction k generalizing a with
  | zero => simpa using hr
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have ha0 : a + k * p < mY := by omega
    have h1 := ih a ha0 hr
    have hedge : SoftEdge X Y (.inr ⟨a + k * p, ha0⟩) (.inr ⟨a + (k + 1) * p, ha⟩) :=
      Or.inr (Or.inl ⟨⟨a + k * p, ha0⟩, ⟨a + (k + 1) * p, ha⟩, p, hp0, hfm,
        by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    exact SoftReach2.step _ _ h1 hedge (hnq ⟨a + (k + 1) * p, ha⟩)

theorem softReach2_walk_Y_l {mX mY q dstar p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 Y p) (hnq : ∀ j : Fin mY, Y j ≠ .qmark)
    (k a : Nat) (hka : k * p ≤ a) (ha : a < mY)
    (hr : SoftReach2 X Y dstar (.inr ⟨a, ha⟩)) :
    SoftReach2 X Y dstar (.inr ⟨a - k * p, by omega⟩) := by
  induction k generalizing a with
  | zero => simpa using hr
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have h1 := ih a (by omega) ha hr
    have hedge : SoftEdge X Y (.inr ⟨a - k * p, by omega⟩) (.inr ⟨a - (k + 1) * p, by omega⟩) :=
      Or.inr (Or.inl ⟨⟨a - (k + 1) * p, by omega⟩, ⟨a - k * p, by omega⟩, p, hp0, hfm,
        by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    exact SoftReach2.step _ _ h1 hedge (hnq ⟨a - (k + 1) * p, by omega⟩)

theorem fullMatch1_mul_eq {m q p : Nat} {W : PWord m q} (hfm : FullMatch1 W p) :
    ∀ k a : Nat, ∀ ha : a + k * p < m, W ⟨a + k * p, ha⟩ = W ⟨a, by omega⟩ := by
  intro k
  induction k with
  | zero => intro a ha; simp
  | succ k ih =>
    intro a ha
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have ha0 : a + k * p < m := by omega
    have h := hfm (a + k * p) (by omega)
    have hidx : (⟨(a + k * p) + p, by omega⟩ : Fin m) = ⟨a + (k + 1) * p, ha⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact h.symm.trans (ih a ha0)

theorem softStarConn_walk_X_r {mX mY q p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 X p) (st : VSlot mX mY)
    (k a : Nat) (ha_bnd : a < mX) (hst : X ⟨a, ha_bnd⟩ = .star)
    (hsc : SoftStarConn X Y st (.inl ⟨a, ha_bnd⟩)) (ha : a + k * p < mX) :
    SoftStarConn X Y st (.inl ⟨a + k * p, ha⟩) := by
  induction k with
  | zero => simpa using hsc
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have ha0 : a + k * p < mX := by omega
    have h1 := ih ha0
    have hst_next : X ⟨a + (k + 1) * p, ha⟩ = .star :=
      (fullMatch1_mul_eq hfm (k + 1) a ha).trans hst
    have hedge : SoftEdge X Y (.inl ⟨a + k * p, ha0⟩) (.inl ⟨a + (k + 1) * p, ha⟩) :=
      Or.inl ⟨⟨a + k * p, ha0⟩, ⟨a + (k + 1) * p, ha⟩, p, hp0, hfm, by dsimp; omega,
        Or.inl ⟨rfl, rfl⟩⟩
    exact SoftStarConn.step h1 hedge hst_next

theorem softStarConn_walk_X_l {mX mY q p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 X p) (st : VSlot mX mY)
    (k a : Nat) (hka : k * p ≤ a) (ha : a < mX) (hst : X ⟨a, ha⟩ = .star)
    (hsc : SoftStarConn X Y st (.inl ⟨a, ha⟩)) :
    SoftStarConn X Y st (.inl ⟨a - k * p, by omega⟩) := by
  induction k with
  | zero => simpa using hsc
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have h1 := ih (by omega)
    have hst_prev : X ⟨a - (k + 1) * p, by omega⟩ = .star := by
      have he := fullMatch1_mul_eq hfm (k + 1) (a - (k + 1) * p) (by omega)
      have hidx : (⟨(a - (k + 1) * p) + (k + 1) * p, by omega⟩ : Fin mX) = ⟨a, ha⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at he
      exact he.symm.trans hst
    have hedge : SoftEdge X Y (.inl ⟨a - k * p, by omega⟩) (.inl ⟨a - (k + 1) * p, by omega⟩) :=
      Or.inl ⟨⟨a - (k + 1) * p, by omega⟩, ⟨a - k * p, by omega⟩, p, hp0, hfm,
        by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩
    exact SoftStarConn.step h1 hedge hst_prev

theorem softStarConn_walk_Y_r {mX mY q p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 Y p) (st : VSlot mX mY)
    (k a : Nat) (ha_bnd : a < mY) (hst : Y ⟨a, ha_bnd⟩ = .star)
    (hsc : SoftStarConn X Y st (.inr ⟨a, ha_bnd⟩)) (ha : a + k * p < mY) :
    SoftStarConn X Y st (.inr ⟨a + k * p, ha⟩) := by
  induction k with
  | zero => simpa using hsc
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have ha0 : a + k * p < mY := by omega
    have h1 := ih ha0
    have hst_next : Y ⟨a + (k + 1) * p, ha⟩ = .star :=
      (fullMatch1_mul_eq hfm (k + 1) a ha).trans hst
    have hedge : SoftEdge X Y (.inr ⟨a + k * p, ha0⟩) (.inr ⟨a + (k + 1) * p, ha⟩) :=
      Or.inr (Or.inl ⟨⟨a + k * p, ha0⟩, ⟨a + (k + 1) * p, ha⟩, p, hp0, hfm,
        by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    exact SoftStarConn.step h1 hedge hst_next

theorem softStarConn_walk_Y_l {mX mY q p : Nat} (X : PWord mX q) (Y : PWord mY q)
    (hp0 : 0 < p) (hfm : FullMatch1 Y p) (st : VSlot mX mY)
    (k a : Nat) (hka : k * p ≤ a) (ha : a < mY) (hst : Y ⟨a, ha⟩ = .star)
    (hsc : SoftStarConn X Y st (.inr ⟨a, ha⟩)) :
    SoftStarConn X Y st (.inr ⟨a - k * p, by omega⟩) := by
  induction k with
  | zero => simpa using hsc
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have h1 := ih (by omega)
    have hst_prev : Y ⟨a - (k + 1) * p, by omega⟩ = .star := by
      have he := fullMatch1_mul_eq hfm (k + 1) (a - (k + 1) * p) (by omega)
      have hidx : (⟨(a - (k + 1) * p) + (k + 1) * p, by omega⟩ : Fin mY) = ⟨a, ha⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at he
      exact he.symm.trans hst
    have hedge : SoftEdge X Y (.inr ⟨a - k * p, by omega⟩) (.inr ⟨a - (k + 1) * p, by omega⟩) :=
      Or.inr (Or.inl ⟨⟨a - (k + 1) * p, by omega⟩, ⟨a - k * p, by omega⟩, p, hp0, hfm,
        by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    exact SoftStarConn.step h1 hedge hst_prev

/-! ### Universal 1-Colour `Blocks2` Transfer (`universal_blocks2_transfer`) -/

def leftLen (mX mY : Nat) : VSlot mX mY → Nat
  | .inl i => i.val
  | .inr j => j.val

def rightLen (mX mY : Nat) : VSlot mX mY → Nat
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

private theorem univ_starConn_dst_star {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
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
    have hb_st := univ_starConn_dst_star hcb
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
    have hb_st := univ_starConn_dst_star hcb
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

private theorem align_makes_blocks2 {mX' mY' q : Nat} {X' : PWord mX' q} {Y' : PWord mY' q}
    {c : Fin q} (hnq : ∀ u : VSlot mX' mY', pairAt X' Y' u ≠ .qmark)
    {a b : VSlot mX' mY'} (ha : pairAt X' Y' a = .star) (hb : pairAt X' Y' b = .col c)
    (hL : ∀ (k : Nat) (hka : k ≤ leftLen mX' mY' a) (hkb : k ≤ leftLen mX' mY' b),
      R1BP (pairAt X' Y' (shiftLeft a k hka)) (pairAt X' Y' (shiftLeft b k hkb)) c)
    (hR : ∀ (k : Nat) (hka : k ≤ rightLen mX' mY' a) (hkb : k ≤ rightLen mX' mY' b),
      R1BP (pairAt X' Y' (shiftRight a k hka)) (pairAt X' Y' (shiftRight b k hkb)) c) :
    Blocks2 X' Y' c := by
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
        have hi2 : (⟨jb.val - (ia.val - x), by omega⟩ : Fin mY') = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [d] at *; omega)
        rwa [hi1, hi2] at hr
      · have hr := hR (x - ia.val) (by dsimp [rightLen]; omega) (by dsimp [rightLen, d] at *; omega)
        dsimp [shiftRight, pairAt] at hr
        have hi1 : (⟨ia.val + (x - ia.val), by omega⟩ : Fin mX') = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        have hi2 : (⟨jb.val + (x - ia.val), by omega⟩ : Fin mY') = ⟨y, hy⟩ :=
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
        have hi1 : (⟨ja.val - (ib.val - x), by omega⟩ : Fin mY') = ⟨y, hy⟩ :=
          Fin.ext (by dsimp [d] at *; omega)
        have hi2 : (⟨ib.val - (ib.val - x), by omega⟩ : Fin mX') = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi1, hi2] at hr; exact r1BP_symm hr
      · have hr := hR (x - ib.val) (by dsimp [rightLen, d] at *; omega) (by dsimp [rightLen]; omega)
        dsimp [shiftRight, pairAt] at hr
        have hi1 : (⟨ja.val + (x - ib.val), by omega⟩ : Fin mY') = ⟨y, hy⟩ :=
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
            have hi1 : (⟨ja.val - (ja.val - j), by omega⟩ : Fin mY') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hi2 : (⟨jb.val - (ja.val - j), by omega⟩ : Fin mY') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rwa [hi1, hi2] at hr
          · have hr := hR (j - ja.val) (by dsimp [rightLen]; omega) (by dsimp [rightLen, s] at *; omega)
            dsimp [shiftRight, pairAt] at hr
            have hi1 : (⟨ja.val + (j - ja.val), by omega⟩ : Fin mY') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hi2 : (⟨jb.val + (j - ja.val), by omega⟩ : Fin mY') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rwa [hi1, hi2] at hr
        · refine ⟨ja.val, by dsimp [s]; omega, Or.inl ⟨ha, ?_⟩⟩
          have hidx : (⟨ja.val + s, by dsimp [s]; omega⟩ : Fin mY') = jb :=
            Fin.ext (by dsimp [s]; omega)
          rw [hidx]; exact hb
      · let s := ja.val - jb.val
        refine Or.inr (Or.inl ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun j hj => ?_, ?_⟩)
        · refine ⟨hnq (.inr ⟨j, by omega⟩), hnq (.inr ⟨j + s, hj⟩), ?_⟩
          by_cases hjb : j ≤ jb.val
          · have hr := hL (jb.val - j) (by dsimp [leftLen, s] at *; omega) (by dsimp [leftLen]; omega)
            dsimp [shiftLeft, pairAt] at hr
            have hi1 : (⟨ja.val - (jb.val - j), by omega⟩ : Fin mY') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            have hi2 : (⟨jb.val - (jb.val - j), by omega⟩ : Fin mY') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hr; exact r1BP_symm hr
          · have hr := hR (j - jb.val) (by dsimp [rightLen, s] at *; omega) (by dsimp [rightLen]; omega)
            dsimp [shiftRight, pairAt] at hr
            have hi1 : (⟨ja.val + (j - jb.val), by omega⟩ : Fin mY') = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            have hi2 : (⟨jb.val + (j - jb.val), by omega⟩ : Fin mY') = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hr; exact r1BP_symm hr
        · refine ⟨jb.val, by dsimp [s]; omega, Or.inr ⟨hb, ?_⟩⟩
          have hidx : (⟨jb.val + s, by dsimp [s]; omega⟩ : Fin mY') = ja :=
            Fin.ext (by dsimp [s]; omega)
          rw [hidx]; exact ha

/-- Universal 1-colour `Blocks2` transfer between any two pairs sharing prefix/suffix
    windows of length at least `M` covering a pair of extremal stars (`leftLen sL + rightLen sR + 1 ≤ M`). -/
theorem universal_blocks2_transfer
    {mX mY mX' mY' q dstar A_X B_X A_Y B_Y M : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {X' : PWord mX' q} {Y' : PWord mY' q}
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq_new : ∀ u : VSlot mX' mY', pairAt X' Y' u ≠ .qmark)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hAX' : A_X ≤ mX') (hAX : A_X ≤ mX)
    (hprefX : ∀ (i : Nat) (hi : i < A_X), X' ⟨i, by omega⟩ = X ⟨i, by omega⟩)
    (hBX' : B_X ≤ mX') (hBX : B_X ≤ mX)
    (hsufX : ∀ (k : Nat) (hk : k < B_X), X' ⟨mX' - 1 - k, by omega⟩ = X ⟨mX - 1 - k, by omega⟩)
    (hAY' : A_Y ≤ mY') (hAY : A_Y ≤ mY)
    (hprefY : ∀ (j : Nat) (hj : j < A_Y), Y' ⟨j, by omega⟩ = Y ⟨j, by omega⟩)
    (hBY' : B_Y ≤ mY') (hBY : B_Y ≤ mY)
    (hsufY : ∀ (k : Nat) (hk : k < B_Y), Y' ⟨mY' - 1 - k, by omega⟩ = Y ⟨mY - 1 - k, by omega⟩)
    (hM_AX : M ≤ A_X) (hM_BX : M ≤ B_X) (hM_AY : M ≤ A_Y) (hM_BY : M ≤ B_Y)
    (hstarM : ∃ sL sR : VSlot mX mY,
      pairAt X Y sL = .star ∧ pairAt X Y sR = .star ∧
      leftLen mX mY sL + rightLen mX mY sR + 1 ≤ M)
    {c : Fin q}
    (hreach_c : ∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u)
    (hb : Blocks2 X Y c) :
    Blocks2 X' Y' c := by
  rcases hstarM with ⟨sL0, sR0, hsL0_st, hsR0_st, hLR0_M⟩
  have hPL : ∃ k : Nat, ∃ w : VSlot mX mY, pairAt X Y w = .star ∧ leftLen mX mY w = k :=
    ⟨leftLen mX mY sL0, sL0, hsL0_st, rfl⟩
  have hPR : ∃ k : Nat, ∃ w : VSlot mX mY, pairAt X Y w = .star ∧ rightLen mX mY w = k :=
    ⟨rightLen mX mY sR0, sR0, hsR0_st, rfl⟩
  rcases exists_min_nat hPL with ⟨L_S, ⟨s_L, hsL_st, hsL_eq⟩, hL_least⟩
  rcases exists_min_nat hPR with ⟨R_S, ⟨s_R, hsR_st, hsR_eq⟩, hR_least⟩
  have hminL : ∀ w : VSlot mX mY, pairAt X Y w = .star → L_S ≤ leftLen mX mY w :=
    fun w hw => hL_least (leftLen mX mY w) ⟨w, hw, rfl⟩
  have hminR : ∀ w : VSlot mX mY, pairAt X Y w = .star → R_S ≤ rightLen mX mY w :=
    fun w hw => hR_least (rightLen mX mY w) ⟨w, hw, rfl⟩
  have hLR_M : L_S + R_S + 1 ≤ M := by
    have h1 := hminL sL0 hsL0_st
    have h2 := hminR sR0 hsR0_st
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
  let projL_u : (u : VSlot mX mY) → leftLen mX mY u < M → VSlot mX' mY'
    | .inl i, hu => .inl ⟨i.val, by dsimp [leftLen] at hu; omega⟩
    | .inr j, hu => .inr ⟨j.val, by dsimp [leftLen] at hu; omega⟩
  let projR_u : (u : VSlot mX mY) → rightLen mX mY u < M → VSlot mX' mY'
    | .inl i, hu => .inl ⟨mX' - 1 - (mX - 1 - i.val), by dsimp [rightLen] at hu; omega⟩
    | .inr j, hu => .inr ⟨mY' - 1 - (mY - 1 - j.val), by dsimp [rightLen] at hu; omega⟩
  have hpairL : ∀ (u : VSlot mX mY) (hu : leftLen mX mY u < M),
      pairAt X' Y' (projL_u u hu) = pairAt X Y u := by
    intro u hu
    cases u with
    | inl i => exact hprefX i.val (by dsimp [leftLen] at hu; omega)
    | inr j => exact hprefY j.val (by dsimp [leftLen] at hu; omega)
  have hpairR : ∀ (u : VSlot mX mY) (hu : rightLen mX mY u < M),
      pairAt X' Y' (projR_u u hu) = pairAt X Y u := by
    intro u hu
    cases u with
    | inl i =>
      dsimp [projR_u, pairAt, rightLen] at hu ⊢
      have h := hsufX (mX - 1 - i.val) (by omega)
      have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    | inr j =>
      dsimp [projR_u, pairAt, rightLen] at hu ⊢
      have h := hsufY (mY - 1 - j.val) (by omega)
      have hidx : (⟨mY - 1 - (mY - 1 - j.val), by omega⟩ : Fin mY) = j :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at h
  have hleftL : ∀ (u : VSlot mX mY) (hu : leftLen mX mY u < M),
      leftLen mX' mY' (projL_u u hu) = leftLen mX mY u := by
    intro u hu; cases u <;> rfl
  have hrightR : ∀ (u : VSlot mX mY) (hu : rightLen mX mY u < M),
      rightLen mX' mY' (projR_u u hu) = rightLen mX mY u := by
    intro u hu
    cases u with
    | inl i => dsimp [projR_u, rightLen] at hu ⊢; omega
    | inr j => dsimp [projR_u, rightLen] at hu ⊢; omega
  have hpairL_sL : ∀ (u : VSlot mX mY) (hu : leftLen mX mY u < M) (k : Nat)
      (hk' : k ≤ leftLen mX' mY' (projL_u u hu)) (hk : k ≤ leftLen mX mY u),
      pairAt X' Y' (shiftLeft (projL_u u hu) k hk') = pairAt X Y (shiftLeft u k hk) := by
    intro u hu k hk' hk
    cases u with
    | inl i => exact hprefX (i.val - k) (by dsimp [leftLen] at hu; omega)
    | inr j => exact hprefY (j.val - k) (by dsimp [leftLen] at hu; omega)
  have hpairL_sR : ∀ (u : VSlot mX mY) (hu : leftLen mX mY u < M) (k : Nat)
      (hk_lt : leftLen mX mY u + k < M)
      (hk' : k ≤ rightLen mX' mY' (projL_u u hu)) (hk : k ≤ rightLen mX mY u),
      pairAt X' Y' (shiftRight (projL_u u hu) k hk') = pairAt X Y (shiftRight u k hk) := by
    intro u hu k hk_lt hk' hk
    cases u with
    | inl i => exact hprefX (i.val + k) (by dsimp [leftLen] at hk_lt; omega)
    | inr j => exact hprefY (j.val + k) (by dsimp [leftLen] at hk_lt; omega)
  have hpairR_sR : ∀ (u : VSlot mX mY) (hu : rightLen mX mY u < M) (k : Nat)
      (hk' : k ≤ rightLen mX' mY' (projR_u u hu)) (hk : k ≤ rightLen mX mY u),
      pairAt X' Y' (shiftRight (projR_u u hu) k hk') = pairAt X Y (shiftRight u k hk) := by
    intro u hu k hk' hk
    cases u with
    | inl i =>
      dsimp [projR_u, shiftRight, pairAt, rightLen] at hu hk' hk ⊢
      have h := hsufX (mX - 1 - i.val - k) (by omega)
      have hi1 : (⟨mX' - 1 - (mX - 1 - i.val - k), by omega⟩ : Fin mX') =
          ⟨mX' - 1 - (mX - 1 - i.val) + k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi2 : (⟨mX - 1 - (mX - 1 - i.val - k), by omega⟩ : Fin mX) =
          ⟨i.val + k, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hi1, hi2] at h
    | inr j =>
      dsimp [projR_u, shiftRight, pairAt, rightLen] at hu hk' hk ⊢
      have h := hsufY (mY - 1 - j.val - k) (by omega)
      have hi1 : (⟨mY' - 1 - (mY - 1 - j.val - k), by omega⟩ : Fin mY') =
          ⟨mY' - 1 - (mY - 1 - j.val) + k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi2 : (⟨mY - 1 - (mY - 1 - j.val - k), by omega⟩ : Fin mY) =
          ⟨j.val + k, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hi1, hi2] at h
  have hpairR_sL : ∀ (u : VSlot mX mY) (hu : rightLen mX mY u < M) (k : Nat)
      (hk_lt : rightLen mX mY u + k < M)
      (hk' : k ≤ leftLen mX' mY' (projR_u u hu)) (hk : k ≤ leftLen mX mY u),
      pairAt X' Y' (shiftLeft (projR_u u hu) k hk') = pairAt X Y (shiftLeft u k hk) := by
    intro u hu k hk_lt hk' hk
    cases u with
    | inl i =>
      dsimp [projR_u, shiftLeft, pairAt, rightLen] at hu hk_lt hk' hk ⊢
      have h := hsufX (mX - 1 - i.val + k) (by omega)
      have hi1 : (⟨mX' - 1 - (mX - 1 - i.val + k), by omega⟩ : Fin mX') =
          ⟨mX' - 1 - (mX - 1 - i.val) - k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi2 : (⟨mX - 1 - (mX - 1 - i.val + k), by omega⟩ : Fin mX) =
          ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hi1, hi2] at h
    | inr j =>
      dsimp [projR_u, shiftLeft, pairAt, rightLen] at hu hk_lt hk' hk ⊢
      have h := hsufY (mY - 1 - j.val + k) (by omega)
      have hi1 : (⟨mY' - 1 - (mY - 1 - j.val + k), by omega⟩ : Fin mY') =
          ⟨mY' - 1 - (mY - 1 - j.val) - k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi2 : (⟨mY - 1 - (mY - 1 - j.val + k), by omega⟩ : Fin mY) =
          ⟨j.val - k, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hi1, hi2] at h
  have hle_left_of_right : ∀ (u : VSlot mX mY) (k : Nat),
      rightLen mX mY u + k < M → k ≤ leftLen mX mY u := by
    intro u k hk; cases u with
    | inl i => dsimp [rightLen, leftLen] at hk ⊢; have := i.isLt; omega
    | inr j => dsimp [rightLen, leftLen] at hk ⊢; have := j.isLt; omega
  have hle_right_of_left : ∀ (u : VSlot mX mY) (k : Nat),
      leftLen mX mY u + k < M → k ≤ rightLen mX mY u := by
    intro u k hk; cases u with
    | inl i => dsimp [leftLen, rightLen] at hk ⊢; have := i.isLt; omega
    | inr j => dsimp [leftLen, rightLen] at hk ⊢; have := j.isLt; omega
  have hsL_ltM : leftLen mX mY s_L < M := by omega
  have hsR_ltM : rightLen mX mY s_R < M := by omega
  rcases blocks2_exists_winLR hsL_st hsR_st hsL_ge hsR_ge hminL hminR hsconn hb with ⟨u, hWu⟩
  rcases reach2_winLR_to_boundary hsL_ge hsR_ge hdL hdR (hreach_c u hWu.1) hWu with
    ⟨v, hWv, hv_bd⟩
  rcases hv_bd with hvL | hvR
  · have hv_ltM : leftLen mX mY v < M := by omega
    refine align_makes_blocks2 hnq_new
      (a := projR_u s_R hsR_ltM) (b := projL_u v hv_ltM)
      (by rw [hpairR]; exact hsR_st)
      (by rw [hpairL]; exact hWv.1) ?_ ?_
    · intro k hka hkb
      have hk_L : k ≤ L_S := by rw [hleftL] at hkb; omega
      have hksR_lt : rightLen mX mY s_R + k < M := by omega
      have hksR : k ≤ leftLen mX mY s_R := hle_left_of_right s_R k hksR_lt
      have hkv : k ≤ leftLen mX mY v := by rwa [hleftL] at hkb
      rw [hpairR_sL s_R hsR_ltM k hksR_lt hka hksR,
          hpairL_sL v hv_ltM k hkb hkv,
          starConn_shiftLeft hminL (hsconn s_R s_L hsR_st hsL_st) hk_L hksR (Nat.le_trans hk_L hsL_ge)]
      exact hWv.2.1 k hk_L hkv
    · intro k hka hkb
      have hk_R : k ≤ R_S := by rw [hrightR] at hka; omega
      have hksR : k ≤ rightLen mX mY s_R := by rwa [hrightR] at hka
      have hkv_lt : leftLen mX mY v + k < M := by omega
      have hkv : k ≤ rightLen mX mY v := hle_right_of_left v k hkv_lt
      rw [hpairR_sR s_R hsR_ltM k hka hksR,
          hpairL_sR v hv_ltM k hkv_lt hkb hkv]
      exact hWv.2.2 k hk_R hkv
  · have hv_ltM : rightLen mX mY v < M := by omega
    refine align_makes_blocks2 hnq_new
      (a := projL_u s_L hsL_ltM) (b := projR_u v hv_ltM)
      (by rw [hpairL]; exact hsL_st)
      (by rw [hpairR]; exact hWv.1) ?_ ?_
    · intro k hka hkb
      have hk_L : k ≤ L_S := by rw [hleftL] at hka; omega
      have hksL : k ≤ leftLen mX mY s_L := by rwa [hleftL] at hka
      have hkv_lt : rightLen mX mY v + k < M := by omega
      have hkv : k ≤ leftLen mX mY v := hle_left_of_right v k hkv_lt
      rw [hpairL_sL s_L hsL_ltM k hka hksL,
          hpairR_sL v hv_ltM k hkv_lt hkb hkv]
      exact hWv.2.1 k hk_L hkv
    · intro k hka hkb
      have hk_R : k ≤ R_S := by rw [hrightR] at hkb; omega
      have hksL_lt : leftLen mX mY s_L + k < M := by omega
      have hksL : k ≤ rightLen mX mY s_L := hle_right_of_left s_L k hksL_lt
      have hkv : k ≤ rightLen mX mY v := by rwa [hrightR] at hkb
      rw [hpairL_sR s_L hsL_ltM k hksL_lt hka hksL,
          hpairR_sR v hv_ltM k hkb hkv,
          starConn_shiftRight hminR (hsconn s_L s_R hsL_st hsR_st) hk_R hksL (Nat.le_trans hk_R hsR_ge)]
      exact hWv.2.2 k hk_R hkv

/-! ### Part 2: The Six Contractions -/

def r4Y' {mY q : Nat} (pY : Nat) (Y : PWord mY q) : PWord (mY - pY) q :=
  fun j => Y ⟨j.val, by omega⟩

private def r4X' {mX mY q : Nat} (d0N pY : Nat) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (X : PWord mX q) : PWord (mX - pY) q := fun i =>
  if _ : i.val < d0N + (mY - pY) then X ⟨i.val, by omega⟩ else X ⟨i.val + pY, by omega⟩

private def r4InGap (mX mY d0N pY : Nat) : VSlot mX mY → Prop
  | .inl i => d0N + (mY - pY) ≤ i.val ∧ i.val < d0N + pY
  | .inr j => mY - pY ≤ j.val ∧ j.val < pY

private def r4Pi {mX mY d0N pY : Nat} (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (v : VSlot mX mY) (hv : ¬ r4InGap mX mY d0N pY v) : VSlot (mX - pY) (mY - pY) :=
  match v with
  | .inl i => .inl ⟨if i.val < d0N + (mY - pY) then i.val else i.val - pY, by
      dsimp [r4InGap] at hv; split <;> omega⟩
  | .inr j => .inr ⟨if j.val < mY - pY then j.val else j.val - pY, by
      dsimp [r4InGap] at hv; split <;> omega⟩

private theorem r4_pi_inl_lt {mX mY d0N pY : Nat} (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (i : Fin mX) (hv : ¬ r4InGap mX mY d0N pY (.inl i)) (h : i.val < d0N + (mY - pY)) :
    r4Pi hd0N_M hpY_le (.inl i) hv = .inl ⟨i.val, by omega⟩ := by
  dsimp [r4Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r4_pi_inl_ge {mX mY d0N pY : Nat} (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (i : Fin mX) (hv : ¬ r4InGap mX mY d0N pY (.inl i)) (h : ¬ (i.val < d0N + (mY - pY))) :
    r4Pi hd0N_M hpY_le (.inl i) hv = .inl ⟨i.val - pY, by dsimp [r4InGap] at hv; omega⟩ := by
  dsimp [r4Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r4_pi_inr_lt {mX mY d0N pY : Nat} (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (j : Fin mY) (hv : ¬ r4InGap mX mY d0N pY (.inr j)) (h : j.val < mY - pY) :
    r4Pi hd0N_M hpY_le (.inr j) hv = .inr ⟨j.val, h⟩ := by
  dsimp [r4Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r4_pi_inr_ge {mX mY d0N pY : Nat} (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (j : Fin mY) (hv : ¬ r4InGap mX mY d0N pY (.inr j)) (h : ¬ (j.val < mY - pY)) :
    r4Pi hd0N_M hpY_le (.inr j) hv = .inr ⟨j.val - pY, by dsimp [r4InGap] at hv; omega⟩ := by
  dsimp [r4Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r4_X_alt {mX mY d0N pY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY) (d₀ : Int) (hd0_int : (d0N : Int) = d₀)
    (hfc0 : FullMatchCross X Y d₀) (hpY_fm : FullMatch1 Y pY)
    (i : Fin (mX - pY)) (hi : d0N ≤ i.val) :
    r4X' d0N pY hd0N_M hpY_le X i = X ⟨i.val + pY, by omega⟩ := by
  dsimp [r4X']
  split
  · have h1 := hfc0.2 i.val (by omega) (i.val - d0N) (by omega) (by omega)
    have h2 := hfc0.2 (i.val + pY) (by omega) (i.val - d0N + pY) (by omega) (by omega)
    have hy := hpY_fm (i.val - d0N) (by omega)
    exact h1.trans (hy.trans h2.symm)
  · rfl

private theorem r4_Y_alt {mY pY q : Nat} {Y : PWord mY q} (hpY_fm : FullMatch1 Y pY)
    (j : Nat) (hj : j < mY - pY) :
    r4Y' pY Y ⟨j, hj⟩ = Y ⟨j + pY, by omega⟩ :=
  hpY_fm j (by omega)

private theorem r4_pi_pairAt {mX mY d0N pY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY) (d₀ : Int) (hd0_int : (d0N : Int) = d₀)
    (hfc0 : FullMatchCross X Y d₀) (hpY_fm : FullMatch1 Y pY)
    (v : VSlot mX mY) (hv : ¬ r4InGap mX mY d0N pY v) :
    pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (r4Pi hd0N_M hpY_le v hv) = pairAt X Y v := by
  cases v with
  | inl i =>
    by_cases h1 : i.val < d0N + (mY - pY)
    · rw [r4_pi_inl_lt hd0N_M hpY_le i hv h1]
      dsimp [pairAt, r4X']; split
      · rfl
      · omega
    · rw [r4_pi_inl_ge hd0N_M hpY_le i hv h1]
      dsimp [r4InGap] at hv
      have hge : d0N + pY ≤ i.val := by omega
      dsimp [pairAt]
      rw [r4_X_alt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm ⟨i.val - pY, by omega⟩ (by dsimp; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
  | inr j =>
    by_cases h1 : j.val < mY - pY
    · rw [r4_pi_inr_lt hd0N_M hpY_le j hv h1]; rfl
    · rw [r4_pi_inr_ge hd0N_M hpY_le j hv h1]
      dsimp [r4InGap] at hv
      have hge : pY ≤ j.val := by omega
      have hlt' : j.val - pY < mY - pY := by omega
      dsimp [pairAt]
      rw [r4_Y_alt hpY_fm (j.val - pY) hlt']
      congr 1; exact Fin.ext (by dsimp; omega)

private theorem r4_pi_dist_le {mX mY d0N pY : Nat}
    (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (v : VSlot mX mY) (hv : ¬ r4InGap mX mY d0N pY v) :
    vslotDist2 (mX - pY) (mY - pY) (r4Pi hd0N_M hpY_le v hv) ≤ vslotDist2 mX mY v := by
  cases v with
  | inl i =>
    by_cases h1 : i.val < d0N + (mY - pY)
    · rw [r4_pi_inl_lt hd0N_M hpY_le i hv h1]
      dsimp [vslotDist2, slotDist]; omega
    · rw [r4_pi_inl_ge hd0N_M hpY_le i hv h1]
      dsimp [r4InGap] at hv
      dsimp [vslotDist2, slotDist]; omega
  | inr j =>
    by_cases h1 : j.val < mY - pY
    · rw [r4_pi_inr_lt hd0N_M hpY_le j hv h1]
      dsimp [vslotDist2, slotDist]; omega
    · rw [r4_pi_inr_ge hd0N_M hpY_le j hv h1]
      dsimp [r4InGap] at hv
      dsimp [vslotDist2, slotDist]; omega

private theorem r4_no_xx_star {mX q dstar : Nat} {X : PWord mX q}
    (hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i)
    (hstarX : ∃ i : Fin mX, X i = .star)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    {a b : Fin mX} {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) (hb : b.val = a.val + p)
    (ha : X a = .star) : False := by
  have hst_b : X b = .star := by
    have h := hfm a.val (by omega)
    have hidx : (⟨a.val + p, by omega⟩ : Fin mX) = b := Fin.ext hb.symm
    rw [hidx] at h; exact h.symm.trans ha
  have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
    fullMatch1_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
  have hda := hminX a ha
  have hdb := hminX b hst_b
  dsimp [slotDist] at hda hdb
  exact hnoXX ⟨p, hge, by omega, hfm, a.val, by omega, ha⟩

private theorem r4_hall_X_stars {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    {d₀ : Int} {d0N : Nat} (hd0_int : (d0N : Int) = d₀) (_hd0N_M : d0N + mY ≤ mX)
    (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    {j_st : Nat} (hj_lt : j_st < mY) (hYj_st : Y ⟨j_st, hj_lt⟩ = .star) :
    ∀ i : Fin mX, X i = .star →
      d0N ≤ i.val ∧ ∃ _ : i.val < d0N + mY, Y ⟨i.val - d0N, by omega⟩ = .star := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  have hwalk : ∀ {v : VSlot mX mY}, StarConn X Y (.inr ⟨j_st, hj_lt⟩) v →
      ∀ i' : Fin mX, v = .inl i' → d0N ≤ i'.val ∧ ∃ _ : i'.val < d0N + mY, Y ⟨i'.val - d0N, by omega⟩ = .star := by
    intro v hc
    induction hc with
    | refl _ => intro i' h; exact nomatch h
    | @step a b hc_a hedge hwb ih =>
      intro i' hb_eq
      subst hb_eq
      have ha_st : pairAt X Y a = .star := hstar_at hc_a
      rcases hedge with ⟨ia, ib, p, hp0, hfm, hib, hpair⟩ |
          ⟨ja, jb, p, hp0, hfm, hjb, hpair⟩ | ⟨ia, jb, d, hfc, hrel, hpair⟩
      · exfalso
        rcases hpair with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · have hbi := Sum.inl.inj h2; subst hbi
          exact r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib ha_st
        · have hai := Sum.inl.inj h2; subst hai
          exact r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib hwb
      · rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact nomatch h2
      · rcases hpair with ⟨_, h2⟩ | ⟨rfl, h2⟩
        · exact nomatch h2
        · have hi_eq : i' = ia := Sum.inl.inj h2
          subst hi_eq
          have hd_eq : d = d₀ := huniq d ⟨hfc, i', jb, by omega, hwb, ha_st⟩
          subst hd_eq
          have h1 : d0N ≤ i'.val := by omega
          have h2 : i'.val < d0N + mY := by have := jb.isLt; omega
          have hidx : (⟨i'.val - d0N, by omega⟩ : Fin mY) = jb := Fin.ext (by dsimp; omega)
          refine ⟨h1, h2, ?_⟩
          rw [hidx]; exact ha_st
  intro i hi
  exact hwalk (hinv.hsconn (.inr ⟨j_st, hj_lt⟩) (.inl i) hYj_st hi) i rfl

private theorem r4_star_ends_Y {mY pY q : Nat} {Y : PWord mY q}
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star) :
    (∃ j_first : Nat, ∃ h : j_first < pY ∧ j_first < mY, Y ⟨j_first, h.2⟩ = .star) ∧
    (∃ j_last : Nat, ∃ h : mY - pY ≤ j_last ∧ j_st + pY ≤ j_last ∧ j_last < mY, Y ⟨j_last, h.2.2⟩ = .star) := by
  constructor
  · let q0 := j_st / pY
    let jf := j_st % pY
    have hd := Nat.div_add_mod j_st pY
    rw [Nat.mul_comm] at hd
    have hlt_pY : jf < pY := Nat.mod_lt j_st hpY_pos
    have hjf_le : jf ≤ j_st := Nat.mod_le j_st pY
    have he := fullMatch1_mul_eq hpY_fm q0 jf (by dsimp [jf, q0]; omega)
    have hidx : (⟨jf + q0 * pY, by dsimp [jf, q0]; omega⟩ : Fin mY) = ⟨j_st, by omega⟩ :=
      Fin.ext (by dsimp [jf, q0]; omega)
    rw [hidx] at he
    exact ⟨jf, ⟨hlt_pY, by omega⟩, he.symm.trans hYj_st⟩
  · let q1 := (mY - 1 - j_st) / pY
    let rem := (mY - 1 - j_st) % pY
    let jl := j_st + q1 * pY
    have hd1 := Nat.div_add_mod (mY - 1 - j_st) pY
    rw [Nat.mul_comm] at hd1
    have hrem : rem < pY := Nat.mod_lt (mY - 1 - j_st) hpY_pos
    have hge_q1 : 1 ≤ q1 := Nat.div_pos (by omega) hpY_pos
    have hj_ge : j_st + pY ≤ jl := by
      dsimp [jl]
      have : 1 * pY ≤ q1 * pY := Nat.mul_le_mul_right pY hge_q1
      omega
    have hjl_lt : jl < mY := by dsimp [jl, q1, rem] at hd1 ⊢; omega
    have he := fullMatch1_mul_eq hpY_fm q1 j_st hjl_lt
    exact ⟨jl, ⟨by dsimp [jl, q1, rem] at hd1 ⊢; omega, hj_ge, hjl_lt⟩, he.trans hYj_st⟩

private theorem r4_gap_cross_no {mX mY q d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_fm : FullMatch1 Y pY) {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    {d : Int} (hd_ne : d ≠ d₀) (hfc : FullMatchCross X Y d) :
    (∀ i : Fin mX, d0N + (mY - pY) ≤ i.val → i.val < d0N + pY → ∀ j : Fin mY, (i.val : Int) - d = j.val → False) ∧
    (∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → ∀ i : Fin mX, (i.val : Int) - d = j.val → False) := by
  have hY_jst2 : Y ⟨j_st + pY, hj_st⟩ = .star := (hpY_fm j_st hj_st).symm.trans hYj_st
  have hno_cross : ∀ (j : Fin mY) (i : Fin mX), Y j = .star → (i.val : Int) - d = j.val → False := by
    intro j i hj_st' hrel
    have hXi_st : X i = .star := (hfc.2 i.val i.isLt j.val j.isLt hrel).trans hj_st'
    exact hd_ne (huniq d ⟨hfc, i, j, by omega, hXi_st, hj_st'⟩)
  have hbounds : (∀ i : Nat, d0N + (mY - pY) ≤ i → i < d0N + pY → ∀ j : Nat, j < mY → (i : Int) - d = j → False) ∧
      (∀ j : Nat, mY - pY ≤ j → j < pY → ∀ i : Nat, i < mX → (i : Int) - d = j → False) := by
    by_cases hM_d : 0 ≤ d ∧ d ≤ (mX : Int) - mY
    · exfalso
      have hd_int : (d.toNat : Int) = d := Int.toNat_of_nonneg hM_d.1
      have hi_lt : j_st + d.toNat < mX := by omega
      exact hno_cross ⟨j_st, by omega⟩ ⟨j_st + d.toNat, hi_lt⟩ hYj_st (by dsimp; omega)
    · by_cases hL : d < 0
      · constructor
        · intro i hi1 hi2 j hj hrel
          have hk_ge : 0 ≤ (j_st + pY : Int) + d := by omega
          have hk_lt : (j_st + pY : Int) + d < mX := by omega
          have hk_int : (((j_st + pY : Int) + d).toNat : Int) = (j_st + pY : Int) + d := Int.toNat_of_nonneg hk_ge
          exact hno_cross ⟨j_st + pY, hj_st⟩ ⟨((j_st + pY : Int) + d).toNat, by omega⟩ hY_jst2 (by dsimp; omega)
        · intro j hj1 hj2 i hi hrel
          have hk_ge : 0 ≤ (j_st + pY : Int) + d := by omega
          have hk_lt : (j_st + pY : Int) + d < mX := by omega
          have hk_int : (((j_st + pY : Int) + d).toNat : Int) = (j_st + pY : Int) + d := Int.toNat_of_nonneg hk_ge
          exact hno_cross ⟨j_st + pY, hj_st⟩ ⟨((j_st + pY : Int) + d).toNat, by omega⟩ hY_jst2 (by dsimp; omega)
      · have hR : (mX : Int) - mY < d := by omega
        have hd_int : (d.toNat : Int) = d := Int.toNat_of_nonneg (by omega)
        constructor
        · intro i hi1 hi2 j hj hrel
          have hi_lt : j_st + d.toNat < mX := by omega
          exact hno_cross ⟨j_st, by omega⟩ ⟨j_st + d.toNat, hi_lt⟩ hYj_st (by dsimp; omega)
        · intro j hj1 hj2 i hi hrel
          have hi_lt : j_st + d.toNat < mX := by omega
          exact hno_cross ⟨j_st, by omega⟩ ⟨j_st + d.toNat, hi_lt⟩ hYj_st (by dsimp; omega)
  exact ⟨fun i h1 h2 j hrel => hbounds.1 i.val h1 h2 j.val j.isLt hrel,
    fun j h1 h2 i hrel => hbounds.2 j.val h1 h2 i.val i.isLt hrel⟩

private theorem r4_gap_nostar {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (_hmY' : 2 * dstar + 1 ≤ mY - pY)
    (v : VSlot mX mY) (hv : r4InGap mX mY d0N pY v) : pairAt X Y v ≠ .star := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  have hwalk_no_gap : ∀ {w : VSlot mX mY}, StarConn X Y (.inr ⟨j_st, by omega⟩) w → ¬ r4InGap mX mY d0N pY w := by
    intro w hc
    induction hc with
    | refl _ => dsimp [r4InGap]; omega
    | @step a b hc_a hedge hwb ih_w =>
      intro hgb
      have ha_st : pairAt X Y a = .star := hstar_at hc_a
      rcases hedge with ⟨ia, ib, p, hp0, hfm, hib, hpair⟩ |
          ⟨ja, jb, p, hp0, hfm, hjb, hpair⟩ | ⟨ia, jb, d, hfc, hrel, hpair⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib ha_st
        · exact r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib hwb
      · have hp_ge : pY ≤ p := Classical.byContradiction fun hlt => hpY_min p hp0 (by omega) hfm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := jb.isLt; dsimp [r4InGap] at hgb; omega
        · dsimp [r4InGap] at hgb; omega
      · by_cases hd0 : d = d₀
        · apply ih_w
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp [r4InGap] at hgb ⊢; omega
          · dsimp [r4InGap] at hgb ⊢; omega
        · have hgc := r4_gap_cross_no hmy d₀ hd0_int hd0N_M huniq hpY_fm hj_st hYj_st hd0 hfc
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hgc.2 jb hgb.1 hgb.2 ia hrel
          · exact hgc.1 ia hgb.1 hgb.2 jb hrel
  intro hst
  exact hwalk_no_gap (hinv.hsconn (.inr ⟨j_st, by omega⟩) v hYj_st hst) hv

private theorem r4_X_fm_clear {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i)
    (hstarX : ∃ i : Fin mX, X i = .star)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (hfc0 : FullMatchCross X Y d₀)
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hgap_Y : ∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → Y j ≠ .star)
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    d0N + (mY - pY) < p ∧ d0N + pY < p ∧ mX - p < d0N + (mY - pY) := by
  rcases r4_star_ends_Y hpY_pos hpY_fm hj_st hYj_st with ⟨⟨jf, hjf, hYjf⟩, ⟨jl, hjl, hYjl⟩⟩
  have hjf_mY : jf < mY := hjf.2
  have hjf_lt : jf < mY - pY := Classical.byContradiction fun hge =>
    hgap_Y ⟨jf, hjf_mY⟩ (by dsimp; omega) hjf.1 hYjf
  have hjl_mY : jl < mY := hjl.2.2
  have hXf : X ⟨d0N + jf, by omega⟩ = .star :=
    (hfc0.2 (d0N + jf) (by omega) jf hjf_mY (by omega)).trans hYjf
  have hXl : X ⟨d0N + jl, by omega⟩ = .star :=
    (hfc0.2 (d0N + jl) (by omega) jl hjl_mY (by omega)).trans hYjl
  have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
    fullMatch1_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
  have hlt1 : d0N + jl < p := Classical.byContradiction fun hle => by
    have hp_st : X ⟨d0N + jl - p, by omega⟩ = .star := by
      have h := hfm (d0N + jl - p) (by omega)
      have hidx : (⟨(d0N + jl - p) + p, by omega⟩ : Fin mX) = ⟨d0N + jl, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h; exact h.trans hXl
    have hds := hminX ⟨d0N + jl - p, by omega⟩ hp_st
    have hd_l := hminX ⟨d0N + jl, by omega⟩ hXl
    dsimp [slotDist] at hds hd_l
    exact hnoXX ⟨p, hge, by omega, hfm, d0N + jl - p, by omega, hp_st⟩
  have hlt2 : mX - p ≤ d0N + jf := Classical.byContradiction fun hlt => by
    have hlt' : d0N + jf + p < mX := by omega
    have hp_st : X ⟨d0N + jf + p, hlt'⟩ = .star := (hfm (d0N + jf) hlt').symm.trans hXf
    have hds := hminX ⟨d0N + jf, by omega⟩ hXf
    have hd_r := hminX ⟨d0N + jf + p, hlt'⟩ hp_st
    dsimp [slotDist] at hds hd_r
    exact hnoXX ⟨p, hge, by omega, hfm, d0N + jf, hlt', hXf⟩
  have h1 := hjl.1; have h2 := hjl.2.1; omega

private theorem r4_gap_reach_no {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (hfc0 : FullMatchCross X Y d₀) (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_ge : dstar + 1 ≤ pY) (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    {v : VSlot mX mY} (hrv : Reach2 X Y dstar v) : ¬ r4InGap mX mY d0N pY v := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hgap_Y : ∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → Y j ≠ .star := fun j h1 h2 =>
    r4_gap_nostar hinv hmy hnoXX d₀ hd0_int hd0N_M huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' (.inr j) ⟨h1, h2⟩
  induction hrv with
  | shell u _ hle =>
    cases u with
    | inl i => dsimp [vslotDist2, slotDist] at hle; dsimp [r4InGap]; omega
    | inr j => dsimp [vslotDist2, slotDist] at hle; dsimp [r4InGap]; omega
  | step a b _ hedge _ ih =>
    intro hgb
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi2, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj2, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · have hcl := r4_X_fm_clear hminX hinv.hstarX hnoXX d₀ hd0_int hd0N_M hfc0 hpY_pos hpY_fm hj_st hYj_st hgap_Y hp0 hfm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := i₂.isLt; dsimp [r4InGap] at hgb; omega
      · have := i₂.isLt; dsimp [r4InGap] at hgb; omega
    · have hp_ge : pY ≤ p := Classical.byContradiction fun hlt => hpY_min p hp0 (by omega) hfm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := j₂.isLt; dsimp [r4InGap] at hgb; omega
      · dsimp [r4InGap] at hgb; omega
    · by_cases hd0 : d = d₀
      · apply ih
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp [r4InGap] at hgb ⊢; omega
        · dsimp [r4InGap] at hgb ⊢; omega
      · have hgc := r4_gap_cross_no hmy d₀ hd0_int hd0N_M huniq hpY_fm hj_st hYj_st hd0 hfc
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hgc.2 j hgb.1 hgb.2 i hrel
        · exact hgc.1 i hgb.1 hgb.2 j hrel

private theorem r4_Y_to_Yp_fm {mY pY q : Nat} {Y : PWord mY q}
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY) (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {p : Nat} (hp0 : 0 < p) (hpm : p < mY) (hfm : FullMatch1 Y p) :
    p = pY ∨ (pY < p ∧ mY - pY < p ∧ FullMatch1 (r4Y' pY Y) (p - pY)) ∨ (pY < p ∧ p ≤ mY - pY ∧ pY ∣ p) := by
  have hp_ge : pY ≤ p := Classical.byContradiction fun hlt => hpY_min p hp0 (by omega) hfm
  by_cases hpeq : p = pY
  · exact Or.inl hpeq
  · have hgt : pY < p := by omega
    by_cases hpm' : mY - pY < p
    · refine Or.inr (Or.inl ⟨hgt, hpm', fun j hj => ?_⟩)
      dsimp [r4Y']
      have h1 := hfm j (by omega)
      have h2 := hpY_fm (j + (p - pY)) (by omega)
      have hidx : (⟨j + (p - pY) + pY, by omega⟩ : Fin mY) = ⟨j + p, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h2
      exact h1.trans h2.symm
    · have hfw : FullMatch1 Y (Nat.gcd pY p) :=
        fullMatch1_fine_wilf hpY_fm hfm hpY_pos hp0 (by omega)
      have hgcd_pos : 0 < Nat.gcd pY p := Nat.gcd_pos_of_pos_left p hpY_pos
      have hgcd_le : Nat.gcd pY p ≤ pY := Nat.le_of_dvd hpY_pos (Nat.gcd_dvd_left pY p)
      have hgcd_lt : Nat.gcd pY p < pY ∨ Nat.gcd pY p = pY := by omega
      rcases hgcd_lt with hlt | hgcd_eq
      · exact absurd hfw (hpY_min _ hgcd_pos hlt)
      · refine Or.inr (Or.inr ⟨hgt, by omega, ?_⟩)
        rw [← hgcd_eq]; exact Nat.gcd_dvd_right pY p

private theorem r4_X_to_Xp_fm {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    d0N + (mY - pY) < p ∧ d0N + pY < p ∧ mX - p < d0N + (mY - pY) ∧
      FullMatch1 (r4X' d0N pY hd0N_M hpY_le X) (p - pY) := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hgap_Y : ∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → Y j ≠ .star := fun j h1 h2 =>
    r4_gap_nostar hinv hmy hnoXX d₀ hd0_int hd0N_M huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' (.inr j) ⟨h1, h2⟩
  have hcl := r4_X_fm_clear hminX hinv.hstarX hnoXX d₀ hd0_int hd0N_M hfc0 hpY_pos hpY_fm hj_st hYj_st hgap_Y hp0 hfm
  have hlt_pY : pY < p := by omega
  refine ⟨hcl.1, hcl.2.1, hcl.2.2, fun i hi => ?_⟩
  have hi_p : i + p < mX := by omega
  dsimp [r4X']
  split
  · split
    · have h := hfm i hi_p
      have h1 := hfc0.2 (i + (p - pY)) (by omega) (i + (p - pY) - d0N) (by omega) (by omega)
      have h2 := hfc0.2 (i + p) hi_p (i + (p - pY) - d0N + pY) (by omega) (by omega)
      have hy := hpY_fm (i + (p - pY) - d0N) (by omega)
      exact h.trans (h2.trans (hy.symm.trans h1.symm))
    · have h := hfm i hi_p
      have hidx : (⟨i + (p - pY) + pY, by omega⟩ : Fin mX) = ⟨i + p, hi_p⟩ := Fin.ext (by dsimp; omega)
      have hX_eq : X ⟨i + (p - pY) + pY, by omega⟩ = X ⟨i + p, hi_p⟩ := congrArg X hidx
      rw [hX_eq]; exact h
  · omega

private theorem r4_min_new {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_ge : dstar + 1 ≤ pY) (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY) :
    HasMinStarDist2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => hinv.hmin.2 (.inr j) hj
  have hall := r4_hall_X_stars hinv hnoXX hd0_int hd0N_M huniq (by omega) hYj_st
  have hge_dstar : ∀ u : VSlot (mX - pY) (mY - pY),
      pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) u = .star →
      dstar ≤ vslotDist2 (mX - pY) (mY - pY) u := by
    intro u hu
    cases u with
    | inl i =>
      dsimp [pairAt, r4X'] at hu
      split at hu
      · rcases hall ⟨i.val, by omega⟩ hu with ⟨_, _, hYst⟩
        have hY2 : Y ⟨i.val - d0N + pY, by omega⟩ = .star := (hpY_fm (i.val - d0N) (by omega)).symm.trans hYst
        have h1 := hminX ⟨i.val, by omega⟩ hu
        have h2 := hminY ⟨i.val - d0N + pY, by omega⟩ hY2
        dsimp [vslotDist2, slotDist] at h1 h2 ⊢; omega
      · have hX_jst : X ⟨d0N + j_st, by omega⟩ = .star :=
          (hfc0.2 (d0N + j_st) (by omega) j_st (by omega) (by omega)).trans hYj_st
        have h1 := hminX ⟨i.val + pY, by omega⟩ hu
        have h2 := hminX ⟨d0N + j_st, by omega⟩ hX_jst
        dsimp [vslotDist2, slotDist] at h1 h2 ⊢; omega
    | inr j =>
      have h1 := hminY ⟨j.val, by omega⟩ hu
      have hY2 : Y ⟨j.val + pY, by omega⟩ = .star := (hpY_fm j.val (by omega)).symm.trans hu
      have h2 := hminY ⟨j.val + pY, by omega⟩ hY2
      dsimp [vslotDist2, slotDist] at h1 h2 ⊢; omega
  refine ⟨?_, hge_dstar⟩
  rcases hinv.hmin.1 with ⟨u, hust, hud⟩
  have hnu : ¬ r4InGap mX mY d0N pY u :=
    r4_gap_reach_no hinv hmy hnoXX d₀ hd0_int hd0N_M hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
      (Reach2.shell u (by rw [hust]; intro h; cases h) (Nat.le_of_eq hud))
  have hust' : pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (r4Pi hd0N_M hpY_le u hnu) = .star := by
    rw [r4_pi_pairAt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm]; exact hust
  exact ⟨r4Pi hd0N_M hpY_le u hnu, hust',
    Nat.le_antisymm (Nat.le_trans (r4_pi_dist_le hd0N_M hpY_le u hnu) (Nat.le_of_eq hud)) (hge_dstar _ hust')⟩
private theorem r4_hsfc_d0 {mX mY q d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) :
    SoftFullMatchCross (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) d₀ := by
  intro x hx y hy hrel
  have hx_lt : x < d0N + (mY - pY) := by omega
  dsimp [r4X', r4Y']; split
  · exact hfc0.2 x (by omega) y (by omega) hrel
  · omega

private theorem r4_hsfc_L {mX mY q d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    {d : Int} (hd_neg : d < 0) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) d := by
  intro x hx y hy hrel
  have hx_lt : x < d0N + (mY - pY) := by omega
  dsimp [r4X', r4Y']; split
  · exact hfc.2 x (by omega) y (by omega) hrel
  · omega

private theorem r4_hsfc_L_add {mX mY q d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (_hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (_hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {d : Int} (hd_neg : d < 0) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (d + pY) := by
  intro x hx y hy hrel
  have hfm_diff : FullMatch1 Y (d₀ - d).toNat :=
    fullMatchCross_diff_region_makes_fmY (by omega) hfc hfc0 (fun hsr => by
      rcases hsr with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
  have hpY_ge : pY ≤ (d₀ - d).toNat := Classical.byContradiction fun hlt => hpY_min _ (by omega) (by omega) hfm_diff
  have hx_lt : x < d0N + (mY - pY) := by omega
  dsimp [r4X', r4Y']; split
  · have hyp_lt : y + pY < mY := by omega
    exact (hfc.2 x (by omega) (y + pY) hyp_lt (by omega)).trans (hpY_fm y hyp_lt).symm
  · omega

private theorem r4_hsfc_R_sub {mX mY q d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (_hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {d : Int} (hd_R : (mX : Int) - mY < d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (d - pY) := by
  intro x hx y hy hrel
  have hfm_diff : FullMatch1 Y (d - d₀).toNat :=
    fullMatchCross_diff_region_makes_fmY (by omega) hfc0 hfc (fun hsr => by
      rcases hsr with ⟨_, h2⟩ | ⟨_, _, _, h4⟩ | ⟨h1, _⟩ <;> omega)
  have hpY_ge : pY ≤ (d - d₀).toNat := Classical.byContradiction fun hlt => hpY_min _ (by omega) (by omega) hfm_diff
  have hx_ge : d0N ≤ x := by omega
  rw [r4_X_alt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm ⟨x, hx⟩ hx_ge]
  dsimp [r4Y']
  exact hfc.2 (x + pY) (by omega) y (by omega) (by omega)

private theorem r4_hsfc_R {mX mY q d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (_hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (hpY_fm : FullMatch1 Y pY)
    {d : Int} (hd_R : (mX : Int) - mY < d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) d := by
  intro x hx y hy hrel
  have hx_ge : d0N ≤ x := by omega
  rw [r4_X_alt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm ⟨x, hx⟩ hx_ge]
  have hyp_lt : y + pY < mY := by omega
  dsimp [r4Y']
  exact (hfc.2 (x + pY) (by omega) (y + pY) hyp_lt (by omega)).trans (hpY_fm y hyp_lt).symm

private theorem r4_step_reach {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hnq_new : ∀ u : VSlot (mX - pY) (mY - pY), pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) u ≠ .qmark)
    {a b : VSlot mX mY} (ha : ¬ r4InGap mX mY d0N pY a) (hb : ¬ r4InGap mX mY d0N pY b)
    (hedge : FullMatchEdge X Y a b) (hra : SoftReach2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar (r4Pi hd0N_M hpY_le a ha)) :
    SoftReach2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar (r4Pi hd0N_M hpY_le b hb) := by
  have hYp_fm_pY : FullMatch1 (r4Y' pY Y) pY := fun j hj => hpY_fm j (by omega)
  have hsfc_d0 := r4_hsfc_d0 d₀ hd0_int hd0N_M hpY_le hfc0
  have hnqY : ∀ j' : Fin (mY - pY), r4Y' pY Y j' ≠ .qmark := fun j' => hnq_new (.inr j')
  rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi2, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj2, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
  · rcases r4_X_to_Xp_fm hinv hmy hnoXX d₀ hd0_int hd0N_M hpY_le hfc0 huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' hp0 hfm with
      ⟨hp_gt, hp_gt_pY, _, hXp_fm⟩
    have hi2_lt : i₂.val < mX := i₂.isLt
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi1_lt : i₁.val < d0N + (mY - pY) := by dsimp [r4InGap] at ha; omega
      have hi2_no : ¬ (i₂.val < d0N + (mY - pY)) := by omega
      have hi2_ge : d0N + pY ≤ i₂.val := by dsimp [r4InGap] at hb; omega
      rw [r4_pi_inl_lt hd0N_M hpY_le i₁ ha hi1_lt] at hra
      rw [r4_pi_inl_ge hd0N_M hpY_le i₂ hb hi2_no]
      exact SoftReach2.step _ _ hra (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - pY, by omega⟩, p - pY, by omega, hXp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩) (hnq_new _)
    · have hi1_lt : i₁.val < d0N + (mY - pY) := by dsimp [r4InGap] at hb; omega
      have hi2_no : ¬ (i₂.val < d0N + (mY - pY)) := by omega
      have hi2_ge : d0N + pY ≤ i₂.val := by dsimp [r4InGap] at ha; omega
      rw [r4_pi_inl_ge hd0N_M hpY_le i₂ ha hi2_no] at hra
      rw [r4_pi_inl_lt hd0N_M hpY_le i₁ hb hi1_lt]
      exact SoftReach2.step _ _ hra (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - pY, by omega⟩, p - pY, by omega, hXp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩) (hnq_new _)
  · have hlt_mY : p < mY := by omega
    rcases r4_Y_to_Yp_fm hpY_pos hpY_fm hpY_min hp0 hlt_mY hfm with hp_eq | ⟨hppY, hpm', hYp_fm⟩ | ⟨hppY, hpm', k, hpk⟩
    · subst hp_eq
      have hj1_lt : j₁.val < mY - p := by omega
      by_cases hj2_lt : j₂.val < mY - p
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hra
          rw [r4_pi_inr_lt hd0N_M hpY_le j₂ hb hj2_lt]
          exact SoftReach2.step _ _ hra (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, p, hp0, hYp_fm_pY, by dsimp; exact hj2, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ ha hj2_lt] at hra
          rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
          exact SoftReach2.step _ _ hra (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, p, hp0, hYp_fm_pY, by dsimp; exact hj2, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hj2_ge : p ≤ j₂.val := by dsimp [r4InGap] at hb; omega
          rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hra
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_lt]
          have hidx : (⟨j₁.val, hj1_lt⟩ : Fin (mY - p)) = ⟨j₂.val - p, by dsimp [r4InGap] at hb; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [← hidx]
        · have hj2_ge : p ≤ j₂.val := by dsimp [r4InGap] at ha; omega
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_lt] at hra
          rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
          have hidx : (⟨j₁.val, hj1_lt⟩ : Fin (mY - p)) = ⟨j₂.val - p, by dsimp [r4InGap] at ha; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx]
    · have hj1_lt : j₁.val < mY - pY := by omega
      have hj2_no : ¬ (j₂.val < mY - pY) := by omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at hb; omega
        rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hra
        rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_no]
        exact SoftReach2.step _ _ hra (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at ha; omega
        rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_no] at hra
        rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
        exact SoftReach2.step _ _ hra (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
    · have hpk' : k * pY = p := by rw [Nat.mul_comm]; exact hpk.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hj1_lt : j₁.val < mY - pY
        · rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hra
          by_cases hj2_lt : j₂.val < mY - pY
          · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ hb hj2_lt]
            have hidx : (⟨j₁.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val, hj2_lt⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softReach2_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k j₁.val (by omega) hra
          · have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
            have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at hb; omega
            rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_lt]
            have hidx : (⟨j₁.val + (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softReach2_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY (k - 1) j₁.val (by omega) hra
        · have hj1_ge : pY ≤ j₁.val := by dsimp [r4InGap] at ha; omega
          have hj2_no : ¬ (j₂.val < mY - pY) := by omega
          have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at hb; omega
          rw [r4_pi_inr_ge hd0N_M hpY_le j₁ ha hj1_lt] at hra
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_no]
          have hidx : (⟨(j₁.val - pY) + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]; exact softReach2_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k (j₁.val - pY) (by omega) hra
      · by_cases hj1_lt : j₁.val < mY - pY
        · by_cases hj2_lt : j₂.val < mY - pY
          · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ ha hj2_lt] at hra
            rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
            have hidx : (⟨j₂.val - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softReach2_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k j₂.val (by omega) hj2_lt hra
          · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at ha; omega
            have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
            rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_lt] at hra
            rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
            have hidx : (⟨(j₂.val - pY) - (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softReach2_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY (k - 1) (j₂.val - pY) (by omega) (by omega) hra
        · have hj1_ge : pY ≤ j₁.val := by dsimp [r4InGap] at hb; omega
          have hj2_no : ¬ (j₂.val < mY - pY) := by omega
          have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at ha; omega
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_no] at hra
          rw [r4_pi_inr_ge hd0N_M hpY_le j₁ hb hj1_lt]
          have hidx : (⟨(j₂.val - pY) - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]; exact softReach2_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k (j₂.val - pY) (by omega) (by omega) hra
  · by_cases hd0 : d = d₀
    · have hi_eq : i.val = d0N + j.val := by omega
      by_cases hj_lt : j.val < mY - pY
      · have hi_lt : i.val < d0N + (mY - pY) := by omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [r4_pi_inl_lt hd0N_M hpY_le i ha hi_lt] at hra
          rw [r4_pi_inr_lt hd0N_M hpY_le j hb hj_lt]
          exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d₀, hsfc_d0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · rw [r4_pi_inr_lt hd0N_M hpY_le j ha hj_lt] at hra
          rw [r4_pi_inl_lt hd0N_M hpY_le i hb hi_lt]
          exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d₀, hsfc_d0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · have hi_no : ¬ (i.val < d0N + (mY - pY)) := by omega
        have hj_ge : pY ≤ j.val := by cases hpair with
          | inl h => rcases h with ⟨_, rfl⟩; dsimp [r4InGap] at hb; omega
          | inr h => rcases h with ⟨rfl, _⟩; dsimp [r4InGap] at ha; omega
        have hi_ge : d0N + pY ≤ i.val := by omega
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [r4_pi_inl_ge hd0N_M hpY_le i ha hi_no] at hra
          rw [r4_pi_inr_ge hd0N_M hpY_le j hb hj_lt]
          exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d₀, hsfc_d0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · rw [r4_pi_inr_ge hd0N_M hpY_le j ha hj_lt] at hra
          rw [r4_pi_inl_ge hd0N_M hpY_le i hb hi_no]
          exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d₀, hsfc_d0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
    · have hnotM : ¬ (0 ≤ d ∧ d ≤ (mX : Int) - mY) := fun ⟨h1, h2⟩ => by
        have hd_int : (d.toNat : Int) = d := by omega
        have hi_lt : j_st + d.toNat < mX := by omega
        have hXst : X ⟨j_st + d.toNat, hi_lt⟩ = .star := (hfc.2 (j_st + d.toNat) hi_lt j_st (by omega) (by omega)).trans hYj_st
        exact hd0 (huniq d ⟨hfc, ⟨j_st + d.toNat, hi_lt⟩, ⟨j_st, by omega⟩, by dsimp; omega, hXst, hYj_st⟩)
      by_cases hL : d < 0
      · have hsfcL := r4_hsfc_L hd0N_M hpY_le hL hfc
        have hsfcLa := r4_hsfc_L_add hmy d₀ hd0_int hd0N_M hpY_le hfc0 hpY_pos hpY_fm hpY_min hL hfc
        by_cases hj_lt : j.val < mY - pY
        · have hi_lt : i.val < d0N + (mY - pY) := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [r4_pi_inl_lt hd0N_M hpY_le i ha hi_lt] at hra
            rw [r4_pi_inr_lt hd0N_M hpY_le j hb hj_lt]
            exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d, hsfcL, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
          · rw [r4_pi_inr_lt hd0N_M hpY_le j ha hj_lt] at hra
            rw [r4_pi_inl_lt hd0N_M hpY_le i hb hi_lt]
            exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d, hsfcL, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
        · have hj_ge : pY ≤ j.val := by cases hpair with
            | inl h => rcases h with ⟨_, rfl⟩; dsimp [r4InGap] at hb; omega
            | inr h => rcases h with ⟨rfl, _⟩; dsimp [r4InGap] at ha; omega
          by_cases hi_lt : i.val < d0N + (mY - pY)
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r4_pi_inl_lt hd0N_M hpY_le i ha hi_lt] at hra
              rw [r4_pi_inr_ge hd0N_M hpY_le j hb hj_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val - pY, by omega⟩, d + pY, hsfcLa, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
            · rw [r4_pi_inr_ge hd0N_M hpY_le j ha hj_lt] at hra
              rw [r4_pi_inl_lt hd0N_M hpY_le i hb hi_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val - pY, by omega⟩, d + pY, hsfcLa, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
          · have hi_ge : d0N + pY ≤ i.val := by cases hpair with
              | inl h => rcases h with ⟨rfl, _⟩; dsimp [r4InGap] at ha; omega
              | inr h => rcases h with ⟨_, rfl⟩; dsimp [r4InGap] at hb; omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r4_pi_inl_ge hd0N_M hpY_le i ha hi_lt] at hra
              rw [r4_pi_inr_ge hd0N_M hpY_le j hb hj_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d, hsfcL, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
            · rw [r4_pi_inr_ge hd0N_M hpY_le j ha hj_lt] at hra
              rw [r4_pi_inl_ge hd0N_M hpY_le i hb hi_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d, hsfcL, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · have hR : (mX : Int) - mY < d := by omega
        by_cases hi_lt : i.val < d0N + (mY - pY)
        · have hk_ex : ∃ k : Nat, 1 ≤ k ∧ (d - d₀).toNat = k * pY := by
            have hfm_diff : FullMatch1 Y (d - d₀).toNat :=
              fullMatchCross_diff_region_makes_fmY (by omega) hfc0 hfc (fun hsr => by
                rcases hsr with ⟨_, h2⟩ | ⟨_, _, _, h4⟩ | ⟨h1, _⟩ <;> omega)
            have hs_lt : (d - d₀).toNat < mY - pY := by omega
            rcases r4_Y_to_Yp_fm hpY_pos hpY_fm hpY_min (by omega) (by omega) hfm_diff with
              h1 | ⟨_, h2, _⟩ | ⟨_, _, k, hk⟩
            · exact ⟨1, Nat.le_refl 1, by omega⟩
            · omega
            · refine ⟨k, ?_, by rw [Nat.mul_comm]; exact hk⟩
              cases k with | zero => simp at hk; omega | succ _ => omega
          rcases hk_ex with ⟨k, hk1, hsk⟩
          have hi_ge_d0 : d0N ≤ i.val := by omega
          have hX_to_Y : SoftReach2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar (.inl ⟨i.val, by omega⟩) →
              SoftReach2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar (.inr ⟨i.val - d0N, by omega⟩) :=
            fun hr => SoftReach2.step _ _ hr
              (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨i.val - d0N, by omega⟩, d₀, hsfc_d0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
              (hnq_new _)
          have hY_to_X : SoftReach2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar (.inr ⟨i.val - d0N, by omega⟩) →
              SoftReach2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar (.inl ⟨i.val, by omega⟩) :=
            fun hr => SoftReach2.step _ _ hr
              (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨i.val - d0N, by omega⟩, d₀, hsfc_d0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
              (hnq_new _)
          by_cases hj_lt : j.val < mY - pY
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r4_pi_inl_lt hd0N_M hpY_le i ha hi_lt] at hra
              rw [r4_pi_inr_lt hd0N_M hpY_le j hb hj_lt]
              have hrY := softReach2_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k (i.val - d0N) (by omega) (by omega) (hX_to_Y hra)
              have hidx : (⟨(i.val - d0N) - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j.val, hj_lt⟩ := Fin.ext (by dsimp; omega)
              rwa [hidx] at hrY
            · rw [r4_pi_inr_lt hd0N_M hpY_le j ha hj_lt] at hra
              rw [r4_pi_inl_lt hd0N_M hpY_le i hb hi_lt]
              have hrY := softReach2_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k j.val (by omega) hra
              have hidx : (⟨j.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨i.val - d0N, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at hrY; exact hY_to_X hrY
          · have hj_ge : pY ≤ j.val := by cases hpair with
              | inl h => rcases h with ⟨_, rfl⟩; dsimp [r4InGap] at hb; omega
              | inr h => rcases h with ⟨rfl, _⟩; dsimp [r4InGap] at ha; omega
            have hmul1 : (k + 1) * pY = k * pY + pY := Nat.succ_mul k pY
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r4_pi_inl_lt hd0N_M hpY_le i ha hi_lt] at hra
              rw [r4_pi_inr_ge hd0N_M hpY_le j hb hj_lt]
              have hrY := softReach2_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY (k + 1) (i.val - d0N) (by omega) (by omega) (hX_to_Y hra)
              have hidx : (⟨(i.val - d0N) - (k + 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [hidx] at hrY
            · rw [r4_pi_inr_ge hd0N_M hpY_le j ha hj_lt] at hra
              rw [r4_pi_inl_lt hd0N_M hpY_le i hb hi_lt]
              have hrY := softReach2_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY (k + 1) (j.val - pY) (by omega) hra
              have hidx : (⟨(j.val - pY) + (k + 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨i.val - d0N, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at hrY; exact hY_to_X hrY
        · have hi_ge : d0N + pY ≤ i.val := by cases hpair with
            | inl h => rcases h with ⟨rfl, _⟩; dsimp [r4InGap] at ha; omega
            | inr h => rcases h with ⟨_, rfl⟩; dsimp [r4InGap] at hb; omega
          have hsfcRsub := r4_hsfc_R_sub hmy d₀ hd0_int hd0N_M hpY_le hfc0 hpY_pos hpY_fm hpY_min hR hfc
          have hsfcR := r4_hsfc_R hmy d₀ hd0_int hd0N_M hpY_le hfc0 hpY_fm hR hfc
          by_cases hj_lt : j.val < mY - pY
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r4_pi_inl_ge hd0N_M hpY_le i ha hi_lt] at hra
              rw [r4_pi_inr_lt hd0N_M hpY_le j hb hj_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val, hj_lt⟩, d - pY, hsfcRsub, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
            · rw [r4_pi_inr_lt hd0N_M hpY_le j ha hj_lt] at hra
              rw [r4_pi_inl_ge hd0N_M hpY_le i hb hi_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val, hj_lt⟩, d - pY, hsfcRsub, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
          · have hj_ge : pY ≤ j.val := by cases hpair with
              | inl h => rcases h with ⟨_, rfl⟩; dsimp [r4InGap] at hb; omega
              | inr h => rcases h with ⟨rfl, _⟩; dsimp [r4InGap] at ha; omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r4_pi_inl_ge hd0N_M hpY_le i ha hi_lt] at hra
              rw [r4_pi_inr_ge hd0N_M hpY_le j hb hj_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d, hsfcR, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
            · rw [r4_pi_inr_ge hd0N_M hpY_le j ha hj_lt] at hra
              rw [r4_pi_inl_ge hd0N_M hpY_le i hb hi_lt]
              exact SoftReach2.step _ _ hra (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d, hsfcR, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
private theorem r4_step_sc {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX) (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    {st : VSlot (mX - pY) (mY - pY)} {a b : VSlot mX mY}
    (ha : ¬ r4InGap mX mY d0N pY a) (hb : ¬ r4InGap mX mY d0N pY b)
    (ha_st : pairAt X Y a = .star) (hb_st : pairAt X Y b = .star)
    (hedge : FullMatchEdge X Y a b)
    (hsca : SoftStarConn (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) st (r4Pi hd0N_M hpY_le a ha)) :
    SoftStarConn (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) st (r4Pi hd0N_M hpY_le b hb) := by
  have hYp_fm_pY : FullMatch1 (r4Y' pY Y) pY := fun j hj => hpY_fm j (by omega)
  have hsfc_d0 := r4_hsfc_d0 d₀ hd0_int hd0N_M hpY_le hfc0
  have ha_st' : pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (r4Pi hd0N_M hpY_le a ha) = .star := by
    rw [r4_pi_pairAt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm]; exact ha_st
  have hb_st' : pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (r4Pi hd0N_M hpY_le b hb) = .star := by
    rw [r4_pi_pairAt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm]; exact hb_st
  rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi2, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj2, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
  · rcases r4_X_to_Xp_fm hinv hmy hnoXX d₀ hd0_int hd0N_M hpY_le hfc0 huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' hp0 hfm with
      ⟨hp_gt, hp_gt_pY, _, hXp_fm⟩
    have hi2_lt : i₂.val < mX := i₂.isLt
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi1_lt : i₁.val < d0N + (mY - pY) := by dsimp [r4InGap] at ha; omega
      have hi2_no : ¬ (i₂.val < d0N + (mY - pY)) := by omega
      have hi2_ge : d0N + pY ≤ i₂.val := by dsimp [r4InGap] at hb; omega
      rw [r4_pi_inl_lt hd0N_M hpY_le i₁ ha hi1_lt] at hsca
      rw [r4_pi_inl_ge hd0N_M hpY_le i₂ hb hi2_no] at hb_st' ⊢
      exact SoftStarConn.step hsca (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - pY, by omega⟩, p - pY, by omega, hXp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩) hb_st'
    · have hi1_lt : i₁.val < d0N + (mY - pY) := by dsimp [r4InGap] at hb; omega
      have hi2_no : ¬ (i₂.val < d0N + (mY - pY)) := by omega
      have hi2_ge : d0N + pY ≤ i₂.val := by dsimp [r4InGap] at ha; omega
      rw [r4_pi_inl_ge hd0N_M hpY_le i₂ ha hi2_no] at hsca
      rw [r4_pi_inl_lt hd0N_M hpY_le i₁ hb hi1_lt] at hb_st' ⊢
      exact SoftStarConn.step hsca (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - pY, by omega⟩, p - pY, by omega, hXp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩) hb_st'
  · have hlt_mY : p < mY := by omega
    rcases r4_Y_to_Yp_fm hpY_pos hpY_fm hpY_min hp0 hlt_mY hfm with hp_eq | ⟨hppY, hpm', hYp_fm⟩ | ⟨hppY, hpm', k, hpk⟩
    · have hj1_lt : j₁.val < mY - pY := by omega
      by_cases hj2_lt : j₂.val < mY - pY
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hsca
          rw [r4_pi_inr_lt hd0N_M hpY_le j₂ hb hj2_lt] at hb_st' ⊢
          exact SoftStarConn.step hsca (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, p, hp0, by rw [hp_eq]; exact hYp_fm_pY, by dsimp; exact hj2, Or.inl ⟨rfl, rfl⟩⟩)) hb_st'
        · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ ha hj2_lt] at hsca
          rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt] at hb_st' ⊢
          exact SoftStarConn.step hsca (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, p, hp0, by rw [hp_eq]; exact hYp_fm_pY, by dsimp; exact hj2, Or.inr ⟨rfl, rfl⟩⟩)) hb_st'
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at hb; omega
          rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hsca
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_lt]
          have hidx : (⟨j₁.val, hj1_lt⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by dsimp [r4InGap] at hb; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [← hidx]
        · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at ha; omega
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_lt] at hsca
          rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
          have hidx : (⟨j₁.val, hj1_lt⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by dsimp [r4InGap] at ha; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx]
    · have hj1_lt : j₁.val < mY - pY := by omega
      have hj2_no : ¬ (j₂.val < mY - pY) := by omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at hb; omega
        rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hsca
        rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_no] at hb_st' ⊢
        exact SoftStarConn.step hsca (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hb_st'
      · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at ha; omega
        rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_no] at hsca
        rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt] at hb_st' ⊢
        exact SoftStarConn.step hsca (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hb_st'
    · have hpk' : k * pY = p := by rw [Nat.mul_comm]; exact hpk.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hj1_lt : j₁.val < mY - pY
        · rw [r4_pi_inr_lt hd0N_M hpY_le j₁ ha hj1_lt] at hsca ha_st'
          by_cases hj2_lt : j₂.val < mY - pY
          · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ hb hj2_lt]
            have hidx : (⟨j₁.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val, hj2_lt⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softStarConn_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY st k j₁.val (by omega) ha_st' hsca (by omega)
          · have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
            have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at hb; omega
            rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_lt]
            have hidx : (⟨j₁.val + (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softStarConn_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY st (k - 1) j₁.val (by omega) ha_st' hsca (by omega)
        · have hj1_ge : pY ≤ j₁.val := by dsimp [r4InGap] at ha; omega
          have hj2_no : ¬ (j₂.val < mY - pY) := by omega
          have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at hb; omega
          rw [r4_pi_inr_ge hd0N_M hpY_le j₁ ha hj1_lt] at hsca ha_st'
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ hb hj2_no]
          have hidx : (⟨(j₁.val - pY) + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]; exact softStarConn_walk_Y_r _ (r4Y' pY Y) hpY_pos hYp_fm_pY st k (j₁.val - pY) (by omega) ha_st' hsca (by omega)
      · by_cases hj1_lt : j₁.val < mY - pY
        · by_cases hj2_lt : j₂.val < mY - pY
          · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ ha hj2_lt] at hsca ha_st'
            rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
            have hidx : (⟨j₂.val - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softStarConn_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY st k j₂.val (by omega) hj2_lt ha_st' hsca
          · have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at ha; omega
            have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
            rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_lt] at hsca ha_st'
            rw [r4_pi_inr_lt hd0N_M hpY_le j₁ hb hj1_lt]
            have hidx : (⟨(j₂.val - pY) - (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact softStarConn_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY st (k - 1) (j₂.val - pY) (by omega) (by omega) ha_st' hsca
        · have hj1_ge : pY ≤ j₁.val := by dsimp [r4InGap] at hb; omega
          have hj2_no : ¬ (j₂.val < mY - pY) := by omega
          have hj2_ge : pY ≤ j₂.val := by dsimp [r4InGap] at ha; omega
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ ha hj2_no] at hsca ha_st'
          rw [r4_pi_inr_ge hd0N_M hpY_le j₁ hb hj1_lt]
          have hidx : (⟨(j₂.val - pY) - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]; exact softStarConn_walk_Y_l _ (r4Y' pY Y) hpY_pos hYp_fm_pY st k (j₂.val - pY) (by omega) (by omega) ha_st' hsca
  · have hd_eq : d = d₀ := by
      apply huniq d
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hfc, i, j, by omega, ha_st, hb_st⟩
      · exact ⟨hfc, i, j, by omega, hb_st, ha_st⟩
    have hi_eq : i.val = d0N + j.val := by omega
    by_cases hj_lt : j.val < mY - pY
    · have hi_lt : i.val < d0N + (mY - pY) := by omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [r4_pi_inl_lt hd0N_M hpY_le i ha hi_lt] at hsca
        rw [r4_pi_inr_lt hd0N_M hpY_le j hb hj_lt] at hb_st' ⊢
        exact SoftStarConn.step hsca (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d₀, hsfc_d0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hb_st'
      · rw [r4_pi_inr_lt hd0N_M hpY_le j ha hj_lt] at hsca
        rw [r4_pi_inl_lt hd0N_M hpY_le i hb hi_lt] at hb_st' ⊢
        exact SoftStarConn.step hsca (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d₀, hsfc_d0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hb_st'
    · have hi_no : ¬ (i.val < d0N + (mY - pY)) := by omega
      have hj_ge : pY ≤ j.val := by cases hpair with
        | inl h => rcases h with ⟨_, rfl⟩; dsimp [r4InGap] at hb; omega
        | inr h => rcases h with ⟨rfl, _⟩; dsimp [r4InGap] at ha; omega
      have hi_ge : d0N + pY ≤ i.val := by omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [r4_pi_inl_ge hd0N_M hpY_le i ha hi_no] at hsca
        rw [r4_pi_inr_ge hd0N_M hpY_le j hb hj_lt] at hb_st' ⊢
        exact SoftStarConn.step hsca (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d₀, hsfc_d0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hb_st'
      · rw [r4_pi_inr_ge hd0N_M hpY_le j ha hj_lt] at hsca
        rw [r4_pi_inl_ge hd0N_M hpY_le i hb hi_no] at hb_st' ⊢
        exact SoftStarConn.step hsca (Or.inr (Or.inr ⟨⟨i.val - pY, by omega⟩, ⟨j.val - pY, by omega⟩, d₀, hsfc_d0, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hb_st'

/-- **`R4_SimSplice` (`T5`)**: simultaneous splice of `X` and prefix truncation of `Y`. -/
theorem rect_r4_sim_splice_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (htrig : TriggerR4_SimSplice X Y dstar) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨hnoXX, ⟨d₀, hd0_0, hd0_M, hsc0, huniq⟩, ⟨pY, hpY_sh, hpY_min⟩⟩
  rcases hsc0 with ⟨hfc0, i₀, j₀, hrel0, hXi0, hYj0⟩
  rcases hpY_sh with ⟨hpY_ge, hpY_le, hpY_fm, j_st, hj_st, hYj_st⟩
  let d0N : Nat := d₀.toNat
  have hd0_int : (d0N : Int) = d₀ := by dsimp [d0N]; omega
  have hd0N_M : d0N + mY ≤ mX := by omega
  have hpY_pos : 0 < pY := by omega
  have hmY' : 2 * dstar + 1 ≤ mY - pY := by omega
  have hmX' : 2 * dstar + 1 ≤ mX - pY := by omega
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  let X' := r4X' d0N pY hd0N_M (by omega) X
  let Y' := r4Y' (pY := pY) Y
  have hnq_new : ∀ u : VSlot (mX - pY) (mY - pY), pairAt X' Y' u ≠ .qmark := by
    intro u
    cases u with
    | inl i =>
      dsimp [pairAt, X', r4X']
      split
      · exact hinv.hnq (.inl ⟨i.val, by omega⟩)
      · exact hinv.hnq (.inl ⟨i.val + pY, by omega⟩)
    | inr j => exact hinv.hnq (.inr ⟨j.val, by omega⟩)
  have hmin_new := r4_min_new hinv hmy hnoXX d₀ hd0_int hd0N_M (by omega) hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
  have hgap_nostar := r4_gap_nostar hinv hmy hnoXX d₀ hd0_int hd0N_M huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
  have hpi_pairAt := r4_pi_pairAt hd0N_M (by omega) d₀ hd0_int hfc0 hpY_fm
  have hpi_dist_le := r4_pi_dist_le (mX := mX) (mY := mY) (d0N := d0N) (pY := pY) hd0N_M (by omega)
  have hreach_new : ∀ u : VSlot (mX - pY) (mY - pY),
      (pairAt X' Y' u = .col c₀ ∨ pairAt X' Y' u = .col c₁ ∨
       pairAt X' Y' u = .col c₂ ∨ pairAt X' Y' u = .col c₃) →
      SoftReach2 X' Y' dstar u := by
    have haux : ∀ {v : VSlot mX mY}, Reach2 X Y dstar v →
        ∀ hv : ¬ r4InGap mX mY d0N pY v, SoftReach2 X' Y' dstar (r4Pi hd0N_M (by omega) v hv) := by
      intro v hrv
      induction hrv with
      | shell u hnq_u hle =>
        intro hv
        exact SoftReach2.shell (r4Pi hd0N_M (by omega) u hv) (by rw [hpi_pairAt]; exact hnq_u)
          (Nat.le_trans (hpi_dist_le u hv) hle)
      | step a b hra_orig hedge _ ih =>
        intro hb
        have ha : ¬ r4InGap mX mY d0N pY a :=
          r4_gap_reach_no hinv hmy hnoXX d₀ hd0_int hd0N_M hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' hra_orig
        exact r4_step_reach hinv hnoXX hmy d₀ hd0_int hd0N_M (by omega) hfc0 huniq hpY_pos hpY_fm hpY_min
          hj_st hYj_st hmY' hnq_new ha hb hedge (ih ha)
    intro u hu
    cases u with
    | inl i =>
      have hi_isLt := i.isLt
      by_cases hi_lt : i.val < d0N + (mY - pY)
      · have hv_no : ¬ r4InGap mX mY d0N pY (.inl ⟨i.val, by omega⟩) := by dsimp [r4InGap]; omega
        have hpi_eq := r4_pi_inl_lt hd0N_M (by omega) ⟨i.val, by omega⟩ hv_no hi_lt
        have hcol : pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₀ ∨
            pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₁ ∨
            pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₂ ∨
            pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₃ := by
          rw [← hpi_pairAt (.inl ⟨i.val, by omega⟩) hv_no, hpi_eq]; exact hu
        rw [← hpi_eq]; exact haux (hinv.hreach _ hcol) hv_no
      · have hv_no : ¬ r4InGap mX mY d0N pY (.inl ⟨i.val + pY, by omega⟩) := by dsimp [r4InGap]; omega
        have hpi_eq := r4_pi_inl_ge hd0N_M (by omega) ⟨i.val + pY, by omega⟩ hv_no (by dsimp; omega)
        have hidx : (⟨i.val + pY - pY, by omega⟩ : Fin (mX - pY)) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at hpi_eq
        have hcol : pairAt X Y (.inl ⟨i.val + pY, by omega⟩) = .col c₀ ∨
            pairAt X Y (.inl ⟨i.val + pY, by omega⟩) = .col c₁ ∨
            pairAt X Y (.inl ⟨i.val + pY, by omega⟩) = .col c₂ ∨
            pairAt X Y (.inl ⟨i.val + pY, by omega⟩) = .col c₃ := by
          rw [← hpi_pairAt (.inl ⟨i.val + pY, by omega⟩) hv_no, hpi_eq]; exact hu
        rw [← hpi_eq]; exact haux (hinv.hreach _ hcol) hv_no
    | inr j =>
      have hv_no : ¬ r4InGap mX mY d0N pY (.inr ⟨j.val, by omega⟩) := by dsimp [r4InGap]; omega
      have hpi_eq := r4_pi_inr_lt hd0N_M (by omega) ⟨j.val, by omega⟩ hv_no j.isLt
      have hcol : pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₀ ∨
          pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₂ ∨
          pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₃ := by
        rw [← hpi_pairAt (.inr ⟨j.val, by omega⟩) hv_no, hpi_eq]; exact hu
      rw [← hpi_eq]; exact haux (hinv.hreach _ hcol) hv_no
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  have hsconn_new : ∀ u v : VSlot (mX - pY) (mY - pY),
      pairAt X' Y' u = .star → pairAt X' Y' v = .star → SoftStarConn X' Y' u v := by
    have haux : ∀ (u₀ : VSlot (mX - pY) (mY - pY)) (hu0 : pairAt X' Y' u₀ = .star) {a b : VSlot mX mY}
        (ha : ¬ r4InGap mX mY d0N pY a), r4Pi hd0N_M (by omega) a ha = u₀ → StarConn X Y a b →
        ∀ hb : ¬ r4InGap mX mY d0N pY b, SoftStarConn X' Y' u₀ (r4Pi hd0N_M (by omega) b hb) := by
      intro u₀ hu0 a b ha hpi_a hsc
      induction hsc with
      | refl _ =>
        intro hb
        have heq : r4Pi hd0N_M (by omega) _ hb = u₀ := by rw [← hpi_a]
        rw [heq]; exact SoftStarConn.refl u₀ hu0
      | @step x y hcx hedge hwy ih =>
        intro hy
        have hx : ¬ r4InGap mX mY d0N pY x := fun hgx => hgap_nostar x hgx (hstar_at hcx)
        exact r4_step_sc hinv hmy hnoXX d₀ hd0_int hd0N_M (by omega) hfc0 huniq hpY_pos hpY_fm hpY_min
          hj_st hYj_st hmY' hx hy (hstar_at hcx) hwy hedge (ih hx)
    intro u v hu hv
    have hslot_src : ∀ w : VSlot (mX - pY) (mY - pY), pairAt X' Y' w = .star →
        ∃ (a : VSlot mX mY) (ha : ¬ r4InGap mX mY d0N pY a), r4Pi hd0N_M (by omega) a ha = w ∧ pairAt X Y a = .star := by
      intro w hw
      cases w with
      | inl i =>
        have hi_isLt := i.isLt
        by_cases hi_lt : i.val < d0N + (mY - pY)
        · have ha : ¬ r4InGap mX mY d0N pY (.inl ⟨i.val, by omega⟩) := by dsimp [r4InGap]; omega
          have hpa := r4_pi_inl_lt hd0N_M (by omega) ⟨i.val, by omega⟩ ha hi_lt
          exact ⟨.inl ⟨i.val, by omega⟩, ha, hpa, by rw [← hpi_pairAt _ ha, hpa]; exact hw⟩
        · have ha : ¬ r4InGap mX mY d0N pY (.inl ⟨i.val + pY, by omega⟩) := by dsimp [r4InGap]; omega
          have hpa := r4_pi_inl_ge hd0N_M (by omega) ⟨i.val + pY, by omega⟩ ha (by dsimp; omega)
          have hidx : (⟨i.val + pY - pY, by omega⟩ : Fin (mX - pY)) = i := Fin.ext (by dsimp; omega)
          rw [hidx] at hpa
          exact ⟨.inl ⟨i.val + pY, by omega⟩, ha, hpa, by rw [← hpi_pairAt _ ha, hpa]; exact hw⟩
      | inr j =>
        have ha : ¬ r4InGap mX mY d0N pY (.inr ⟨j.val, by omega⟩) := by dsimp [r4InGap]; omega
        have hpa := r4_pi_inr_lt hd0N_M (by omega) ⟨j.val, by omega⟩ ha j.isLt
        exact ⟨.inr ⟨j.val, by omega⟩, ha, hpa, by rw [← hpi_pairAt _ ha, hpa]; exact hw⟩
    rcases hslot_src u hu with ⟨a, ha, hpa, ha_st⟩
    rcases hslot_src v hv with ⟨b, hb, hpb, hb_st⟩
    rw [← hpb]
    exact haux u hu ha hpa (hinv.hsconn a b ha_st hb_st) hb
  have hX_alt := r4_X_alt hd0N_M (by omega) d₀ hd0_int hfc0 hpY_fm
  have hstarM : ∃ sL sR : VSlot mX mY,
      pairAt X Y sL = .star ∧ pairAt X Y sR = .star ∧
      leftLen mX mY sL + rightLen mX mY sR + 1 ≤ mY - pY :=
    ⟨.inr ⟨j_st, by omega⟩, .inr ⟨j_st + pY, hj_st⟩, hYj_st,
      (hpY_fm j_st hj_st).symm.trans hYj_st,
      by dsimp [leftLen, rightLen]; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u) →
      Blocks2 X Y c → Blocks2 X' Y' c :=
    fun hrc hb => universal_blocks2_transfer
      (A_X := d0N + (mY - pY)) (B_X := mX - pY - d0N)
      (A_Y := mY - pY) (B_Y := mY - pY) (M := mY - pY)
      hinv.hmin hnq_new hinv.hsconn
      (by omega) (by omega) (fun i hi => by dsimp [X', r4X']; split; rfl; omega)
      (by omega) (by omega) (fun k hk => by
        have h := hX_alt ⟨mX - pY - 1 - k, by omega⟩ (by dsimp; omega)
        have hidx : (⟨mX - pY - 1 - k + pY, by omega⟩ : Fin mX) = ⟨mX - 1 - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at h)
      (by omega) (by omega) (fun _ _ => rfl)
      (by omega) (by omega) (fun k hk => by
        have h := hpY_fm (mY - pY - 1 - k) (by omega)
        have hidx : (⟨mY - pY - 1 - k + pY, by omega⟩ : Fin mY) = ⟨mY - 1 - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at h)
      (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
      hstarM hrc hb
  have hs_inv : SoftRectInv X' Y' dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := hmX'
      hmY := hmY'
      hmin := hmin_new
      hnq := hnq_new
      hstarX := ⟨⟨d0N + j_st, by omega⟩, by
        dsimp [X', r4X']
        have hlt : d0N + j_st < d0N + (mY - pY) := by omega
        split
        · exact (hfc0.2 (d0N + j_st) (by omega) j_st (by omega) (by omega)).trans hYj_st
        · omega⟩
      hstarY := ⟨⟨j_st, by omega⟩, hYj_st⟩
      hsconn := hsconn_new
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := hreach_new
      hb0 := hb_reduce (fun u hu => hinv.hreach u (Or.inl hu)) hinv.hb0
      hb1 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inl hu))) hinv.hb1
      hb2 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))) hinv.hb2
      hb3 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX - pY, mY - pY, X', Y', by omega, hstrict⟩

/-! #### Contraction 2: `R4_CY_Ov` (`X' = X`, `Y' = r4Y' pY Y`) -/

private theorem r4y_no_m_fmc {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {d : Int} (hd0 : 0 ≤ d) (hdM : d ≤ (mX : Int) - mY) :
    ¬ FullMatchCross X Y d := by
  intro hfc
  rcases hstarY with ⟨j₀, hj₀⟩
  let i₀ : Nat := j₀.val + d.toNat
  have hi₀_lt : i₀ < mX := by have := j₀.isLt; dsimp [i₀]; omega
  have heq := hfc.2 i₀ hi₀_lt j₀.val j₀.isLt (by dsimp [i₀]; omega)
  exact hnoM d hd0 hdM ⟨hfc, ⟨i₀, hi₀_lt⟩, j₀, by dsimp [i₀]; omega, heq.trans hj₀, hj₀⟩

private theorem r4y_lr_makes_fmX {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) {dL dR : Int} (hdL : dL < 0) (hdR : (mX : Int) - mY < dR)
    (hcL : FullMatchCross X Y dL) (hcR : FullMatchCross X Y dR) :
    FullMatch1 X (dR - dL).toNat := by
  let p : Nat := (dR - dL).toNat
  have hp_eq : (p : Int) = dR - dL := by dsimp [p]; omega
  intro u hu
  let ju : Nat := ((u : Int) - dL).toNat
  have hju_lt : ju < mY := by dsimp [ju]; omega
  have h1 := hcL.2 u (by omega) ju hju_lt (by dsimp [ju]; omega)
  have h2 := hcR.2 (u + p) hu ju hju_lt (by dsimp [ju]; omega)
  exact h1.trans h2.symm

private theorem r4y_gap_nostar {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (_hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (g : Fin mY) (hg1 : mY - pY ≤ g.val) (hg2 : g.val < pY) : Y g ≠ .star := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  intro hg_st
  have hwalk : ∀ {u : VSlot mX mY}, StarConn X Y (.inr g) u →
      u = .inr g ∨ ∃ (x : Fin mX) (d : Int), u = .inl x ∧ FullMatchCross X Y d ∧ (x.val : Int) = (g.val : Int) + d := by
    intro u hsc
    induction hsc with
    | refl _ => exact Or.inl rfl
    | @step a b hca hedge hwb ih =>
      have ha_st : pairAt X Y a = .star := hstar_at hca
      rcases ih with rfl | ⟨x, d₁, rfl, hfc1, hrel1⟩
      · rcases hedge with ⟨ia, ib, p, hp0, hfm, _, hpair⟩ |
            ⟨ja, jb, p, hp0, hfm, _, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
        · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
        · have hp_ge : pY ≤ p := Classical.byContradiction fun hlt => hpY_min p hp0 (by omega) hfm
          rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hja := Sum.inr.inj h1; subst hja; have := jb.isLt; omega
          · have hjb := Sum.inr.inj h1; subst hjb; omega
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · exact absurd h1 (by simp)
          · have hj := Sum.inr.inj h1; subst hj
            exact Or.inr ⟨i, d, rfl, hfc, by omega⟩
      · rcases hedge with ⟨ia, ib, p, hp0, hfm, hib, hpair⟩ |
            ⟨ja, jb, p, hp0, hfm, _, hpair⟩ | ⟨i, j, d₂, hfc2, hrel2, hpair⟩
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hia := Sum.inl.inj h1; subst hia
            exact absurd ha_st (fun h => r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib h)
          · have hib' := Sum.inl.inj h1; subst hib'
            exact absurd hwb (fun h => r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib h)
        · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hi := Sum.inl.inj h1; subst hi
            by_cases hd12 : d₁ = d₂
            · subst hd12
              have hjg : j = g := Fin.ext (by omega)
              subst hjg
              exact Or.inl rfl
            · exfalso
              have hsc1 : StarCrossShift X Y d₁ := ⟨hfc1, x, g, hrel1, ha_st, hg_st⟩
              have hsc2 : StarCrossShift X Y d₂ := ⟨hfc2, x, j, by omega, ha_st, hwb⟩
              have hnsame : ¬ SameRegion mX mY d₁ d₂ := by
                intro hsame
                rcases hsame with ⟨hl1, hl2⟩ | ⟨hm11, hm12, _⟩ | ⟨hr1, hr2⟩
                · exact hd12 (huniqL d₁ d₂ hl1 hl2 hsc1 hsc2)
                · exact hnoM d₁ hm11 hm12 hsc1
                · exact hd12 (huniqR d₁ d₂ hr1 hr2 hsc1 hsc2)
              by_cases hlt : d₁ < d₂
              · have hfmY := fullMatchCross_diff_region_makes_fmY hlt hfc1 hfc2 hnsame
                exact hpY_min (d₂ - d₁).toNat (by omega) (by have := j.isLt; omega) hfmY
              · have hgt : d₂ < d₁ := by omega
                have hnsame' : ¬ SameRegion mX mY d₂ d₁ := fun h => hnsame (by
                  rcases h with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
                  · exact Or.inl ⟨a2, a1⟩
                  · exact Or.inr (Or.inl ⟨a3, a4, a1, a2⟩)
                  · exact Or.inr (Or.inr ⟨a2, a1⟩))
                have hfmY := fullMatchCross_diff_region_makes_fmY hgt hfc2 hfc1 hnsame'
                exact hpY_min (d₁ - d₂).toNat (by omega) (by have := j.isLt; omega) hfmY
          · exact absurd h1 (by simp)
  rcases hwalk (hinv.hsconn (.inr g) (.inr ⟨j_st, by omega⟩) hg_st hYj_st) with heq | ⟨_, _, hcon, _, _⟩
  · have hjeq := Fin.mk.inj (Sum.inr.inj heq)
    omega
  · exact absurd hcon (by simp)

private theorem r4y_fmc_gap_is_star {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    {pY j_st : Nat} (hpY_fm : FullMatch1 Y pY) (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    {d : Int} (hfc : FullMatchCross X Y d)
    {g : Fin mY} (hg1 : mY - pY ≤ g.val) (hg2 : g.val < pY)
    {x : Fin mX} (hrel : (x.val : Int) = (g.val : Int) + d) :
    StarCrossShift X Y d ∧ (d < 0 ∨ (mX : Int) - mY < d) := by
  by_cases hL : d < 0
  · have hi_ge : 0 ≤ (j_st + pY : Int) + d := by omega
    have hi_lt : (j_st + pY : Int) + d < mX := by omega
    let i : Nat := ((j_st + pY : Int) + d).toNat
    have hYst2 : Y ⟨j_st + pY, hj_st⟩ = .star := (hpY_fm j_st hj_st).symm.trans hYj_st
    have heq := hfc.2 i (by dsimp [i]; omega) (j_st + pY) hj_st (by dsimp [i]; omega)
    exact ⟨⟨hfc, ⟨i, by dsimp [i]; omega⟩, ⟨j_st + pY, hj_st⟩, by dsimp [i]; omega, heq.trans hYst2, hYst2⟩, Or.inl hL⟩
  · have hR : (mX : Int) - mY < d := by
      apply Classical.byContradiction
      intro hle
      exact r4y_no_m_fmc hstarY hnoM (by omega) (by omega) hfc
    have hd_nonneg : 0 ≤ d := by omega
    have hi_lt : j_st + d.toNat < mX := by omega
    have heq := hfc.2 (j_st + d.toNat) hi_lt j_st (by omega) (by omega)
    exact ⟨⟨hfc, ⟨j_st + d.toNat, hi_lt⟩, ⟨j_st, by omega⟩, by dsimp; omega, heq.trans hYj_st, hYj_st⟩, Or.inr hR⟩

private theorem r4y_min_new {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY) :
    HasMinStarDist2 X (r4Y' pY Y) dstar := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => hinv.hmin.2 (.inr j) hj
  have hge_dstar : ∀ u : VSlot mX (mY - pY),
      pairAt X (r4Y' pY Y) u = .star → dstar ≤ vslotDist2 mX (mY - pY) u := by
    intro u hu
    cases u with
    | inl i => exact hminX i hu
    | inr j =>
      have hj_isLt := j.isLt
      have h1 := hminY ⟨j.val, by omega⟩ hu
      have hY2 : Y ⟨j.val + pY, by omega⟩ = .star := (hpY_fm j.val (by omega)).symm.trans hu
      have h2 := hminY ⟨j.val + pY, by omega⟩ hY2
      dsimp [vslotDist2, slotDist] at h1 h2 ⊢; omega
  rcases hinv.hmin.1 with ⟨u, hust, hud⟩
  have hwit : ∃ u' : VSlot mX (mY - pY),
      pairAt X (r4Y' pY Y) u' = .star ∧ vslotDist2 mX (mY - pY) u' ≤ dstar := by
    cases u with
    | inl i =>
      refine ⟨.inl i, hust, ?_⟩
      dsimp [vslotDist2] at hud ⊢; exact Nat.le_of_eq hud
    | inr j =>
      have hj_isLt := j.isLt
      by_cases hj_lt : j.val < mY - pY
      · refine ⟨.inr ⟨j.val, hj_lt⟩, hust, ?_⟩
        dsimp [vslotDist2, slotDist] at hud ⊢; omega
      · by_cases hj_ge : pY ≤ j.val
        · refine ⟨.inr ⟨j.val - pY, by omega⟩, ?_, ?_⟩
          · dsimp [pairAt, r4Y']
            have h1 := hpY_fm (j.val - pY) (by omega)
            have hidx : (⟨j.val - pY + pY, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
            rw [hidx] at h1; exact h1.trans hust
          · dsimp [vslotDist2, slotDist] at hud ⊢; omega
        · exact absurd hust (r4y_gap_nostar hinv hmy hnoXX hnoM huniqL huniqR hpY_pos hpY_min hj_st hYj_st hmY' j (by omega) (by omega))
  rcases hwit with ⟨u', hu'st, hu'le⟩
  exact ⟨⟨u', hu'st, Nat.le_antisymm hu'le (hge_dstar u' hu'st)⟩, hge_dstar⟩

theorem r4y_Y_to_Yp_fm {mY pY q : Nat} {Y : PWord mY q}
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY) (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {p : Nat} (hp0 : 0 < p) (hpm : p < mY) (hfm : FullMatch1 Y p) :
    p = pY ∨ (pY < p ∧ mY - pY < p ∧ FullMatch1 (r4Y' pY Y) (p - pY)) ∨ (pY < p ∧ p ≤ mY - pY ∧ pY ∣ p) := by
  have hp_ge : pY ≤ p := Classical.byContradiction fun hlt => hpY_min p hp0 (by omega) hfm
  by_cases hpeq : p = pY
  · exact Or.inl hpeq
  · have hgt : pY < p := by omega
    by_cases hpm' : mY - pY < p
    · refine Or.inr (Or.inl ⟨hgt, hpm', fun j hj => ?_⟩)
      dsimp [r4Y']
      have h1 := hfm j (by omega)
      have h2 := hpY_fm (j + (p - pY)) (by omega)
      have hidx : (⟨j + (p - pY) + pY, by omega⟩ : Fin mY) = ⟨j + p, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h2
      exact h1.trans h2.symm
    · have hfw : FullMatch1 Y (Nat.gcd pY p) :=
        fullMatch1_fine_wilf hpY_fm hfm hpY_pos hp0 (by omega)
      have hgcd_pos : 0 < Nat.gcd pY p := Nat.gcd_pos_of_pos_left p hpY_pos
      have hgcd_le : Nat.gcd pY p ≤ pY := Nat.le_of_dvd hpY_pos (Nat.gcd_dvd_left pY p)
      have hgcd_lt : Nat.gcd pY p < pY ∨ Nat.gcd pY p = pY := by omega
      rcases hgcd_lt with hlt | hgcd_eq
      · exact absurd hfw (hpY_min _ hgcd_pos hlt)
      · refine Or.inr (Or.inr ⟨hgt, by omega, ?_⟩)
        rw [← hgcd_eq]; exact Nat.gcd_dvd_right pY p

private theorem r4y_hsfc_L {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {pY : Nat} (hpY_le : pY ≤ mY)
    {d : Int} (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross X (r4Y' pY Y) d := by
  intro i hi j hj hrel
  exact hfc.2 i hi j (by omega) hrel

private theorem r4y_hsfc_R {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {pY : Nat} (hpY_fm : FullMatch1 Y pY)
    {d : Int} (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross X (r4Y' pY Y) (d + (pY : Int)) := by
  intro i hi j hj hrel
  dsimp [r4Y']
  rw [hpY_fm j (by omega)]
  exact hfc.2 i hi (j + pY) (by omega) (by omega)

private theorem r4y_X_walk_between {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (hpY_fm : FullMatch1 Y pY)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    {g : Fin mY} (hg1 : mY - pY ≤ g.val) (hg2 : g.val < pY)
    {d₁ d₂ : Int} (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    {i₁ i₂ : Fin mX} (hrel1 : (i₁.val : Int) = (g.val : Int) + d₁)
    (hrel2 : (i₂.val : Int) = (g.val : Int) + d₂)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hr1 : SoftReach2 X (r4Y' pY Y) dstar (.inl i₁)) :
    SoftReach2 X (r4Y' pY Y) dstar (.inl i₂) := by
  rcases r4y_fmc_gap_is_star hmy hstarY hnoM hpY_fm hj_st hYj_st hfc1 hg1 hg2 hrel1 with ⟨hsc1, hreg1⟩
  rcases r4y_fmc_gap_is_star hmy hstarY hnoM hpY_fm hj_st hYj_st hfc2 hg1 hg2 hrel2 with ⟨hsc2, hreg2⟩
  by_cases hd12 : d₁ = d₂
  · have hieq : i₁ = i₂ := Fin.ext (by omega)
    rw [← hieq]; exact hr1
  · rcases hreg1 with hL1 | hR1 <;> rcases hreg2 with hL2 | hR2
    · exact absurd (huniqL d₁ d₂ hL1 hL2 hsc1 hsc2) hd12
    · have hfmX := r4y_lr_makes_fmX hmy hL1 hR2 hfc1 hfc2
      have hidx : (⟨i₁.val + 1 * (d₂ - d₁).toNat, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
      have hw := softReach2_walk_X_r X (r4Y' pY Y) (by omega) hfmX (fun i => hnq_new (.inl i))
        1 i₁.val (by omega) hr1
      rwa [hidx] at hw
    · have hfmX := r4y_lr_makes_fmX hmy hL2 hR1 hfc2 hfc1
      have hidx : (⟨i₁.val - 1 * (d₁ - d₂).toNat, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
      have hw := softReach2_walk_X_l X (r4Y' pY Y) (by omega) hfmX (fun i => hnq_new (.inl i))
        1 i₁.val (by omega) i₁.isLt hr1
      rwa [hidx] at hw
    · exact absurd (huniqR d₁ d₂ hR1 hR2 hsc1 hsc2) hd12

private def R4yReachProp {mX mY q dstar pY : Nat} (X : PWord mX q) (Y : PWord mY q) :
    VSlot mX mY → Prop
  | .inl i => SoftReach2 X (r4Y' pY Y) dstar (.inl i)
  | .inr j =>
      (∀ hj_lt : j.val < mY - pY, SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j.val, hj_lt⟩)) ∧
      (∀ _ : pY ≤ j.val, SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j.val - pY, by omega⟩)) ∧
      (mY - pY ≤ j.val → j.val < pY → ∃ (i : Fin mX) (d : Int),
        FullMatchCross X Y d ∧ (i.val : Int) = (j.val : Int) + d ∧
        SoftReach2 X (r4Y' pY Y) dstar (.inl i))

private theorem r4y_step_reach_XX {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    {i₁ i₂ : Fin mX} {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) (hib : i₂.val = i₁.val + p)
    {a b : VSlot mX mY} (hpair : (a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))
    (iha : R4yReachProp (dstar := dstar) (pY := pY) X Y a) :
    R4yReachProp (dstar := dstar) (pY := pY) X Y b := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SoftReach2.step _ _ iha (Or.inl ⟨i₁, i₂, p, hp0, hfm, hib, Or.inl ⟨rfl, rfl⟩⟩) (hnq_new _)
  · exact SoftReach2.step _ _ iha (Or.inl ⟨i₁, i₂, p, hp0, hfm, hib, Or.inr ⟨rfl, rfl⟩⟩) (hnq_new _)

private theorem r4y_step_reach_YY {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    {j₁ j₂ : Fin mY} {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 Y p) (hjb : j₂.val = j₁.val + p)
    {a b : VSlot mX mY} (hpair : (a = .inr j₁ ∧ b = .inr j₂) ∨ (a = .inr j₂ ∧ b = .inr j₁))
    (iha : R4yReachProp (dstar := dstar) (pY := pY) X Y a) :
    R4yReachProp (dstar := dstar) (pY := pY) X Y b := by
  have hYp_fm_pY : FullMatch1 (r4Y' pY Y) pY := fun j hj => hpY_fm j (by omega)
  have hnqY : ∀ j : Fin (mY - pY), r4Y' pY Y j ≠ .qmark := fun j => hnq_new (.inr j)
  have hlt_mY : p < mY := by omega
  rcases r4y_Y_to_Yp_fm hpY_pos hpY_fm hpY_min hp0 hlt_mY hfm with hp_eq | ⟨hppY, hpm', hYp_fm⟩ | ⟨hppY, hpm', k, hpk⟩
  · have hj1_lt : j₁.val < mY - pY := by have := j₂.isLt; omega
    have hj2_ge : pY ≤ j₂.val := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := iha.1 hj1_lt
      refine ⟨fun hj2_lt => ?_, fun _ => ?_, fun _ _ => by omega⟩
      · exact SoftReach2.step _ _ h1 (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · have hidx : (⟨j₁.val, hj1_lt⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [← hidx]
    · have h2 := iha.2.1 hj2_ge
      refine ⟨fun _ => ?_, fun hj1_ge => ?_, fun _ _ => by omega⟩
      · have hidx : (⟨j₂.val - pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
        rwa [← hidx]
      · exact SoftReach2.step _ _ h2 (Or.inr (Or.inl ⟨⟨j₁.val - pY, by omega⟩, ⟨j₂.val - pY, by omega⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
  · have hj1_lt : j₁.val < mY - pY := by have := j₂.isLt; omega
    have hj2_ge : pY ≤ j₂.val := by omega
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hstep_ge : SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j₂.val - pY, by omega⟩) :=
        SoftReach2.step _ _ (iha.1 hj1_lt) (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
      refine ⟨fun hj2_lt => ?_, fun _ => hstep_ge, fun _ _ => by omega⟩
      exact SoftReach2.step _ _ hstep_ge (Or.inr (Or.inl ⟨⟨j₂.val - pY, by omega⟩, ⟨j₂.val, hj2_lt⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
    · have hstep_lt : SoftReach2 X (r4Y' pY Y) dstar (.inr ⟨j₁.val, hj1_lt⟩) :=
        SoftReach2.step _ _ (iha.2.1 hj2_ge) (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      refine ⟨fun _ => hstep_lt, fun hj1_ge => ?_, fun _ _ => by omega⟩
      exact SoftReach2.step _ _ hstep_lt (Or.inr (Or.inl ⟨⟨j₁.val - pY, by omega⟩, ⟨j₁.val, hj1_lt⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
  · have hpk' : k * pY = p := by rw [Nat.mul_comm]; exact hpk.symm
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun hj2_lt => ?_, fun hj2_ge => ?_, fun hg1 hg2 => by omega⟩
      · have hj1_lt : j₁.val < mY - pY := by omega
        have hidx : (⟨j₁.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val, hj2_lt⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]
        exact softReach2_walk_Y_r X (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k j₁.val (by omega) (iha.1 hj1_lt)
      · have hj2_isLt := j₂.isLt
        by_cases hj1_lt : j₁.val < mY - pY
        · have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          have hidx : (⟨j₁.val + (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_Y_r X (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY (k - 1) j₁.val (by omega) (iha.1 hj1_lt)
        · have hj1_ge : pY ≤ j₁.val := by
            have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
            have hj2_lt := j₂.isLt
            omega
          have hidx : (⟨(j₁.val - pY) + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_Y_r X (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k (j₁.val - pY) (by omega) (iha.2.1 hj1_ge)
    · refine ⟨fun hj1_lt => ?_, fun hj1_ge => ?_, fun hg1 hg2 => by omega⟩
      · by_cases hj2_lt : j₂.val < mY - pY
        · have hidx : (⟨j₂.val - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_Y_l X (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k j₂.val (by omega) hj2_lt (iha.1 hj2_lt)
        · have hj2_ge : pY ≤ j₂.val := by
            have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
            have hj2_lt := j₂.isLt
            omega
          have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          have hidx : (⟨(j₂.val - pY) - (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact softReach2_walk_Y_l X (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY (k - 1) (j₂.val - pY) (by omega) (by have := j₂.isLt; omega) (iha.2.1 hj2_ge)
      · have hj2_ge : pY ≤ j₂.val := by omega
        have hidx : (⟨(j₂.val - pY) - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx]
        exact softReach2_walk_Y_l X (r4Y' pY Y) hpY_pos hYp_fm_pY hnqY k (j₂.val - pY) (by omega) (by have := j₂.isLt; omega) (iha.2.1 hj2_ge)

private theorem r4y_step_reach_XY {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    {i : Fin mX} {j : Fin mY} {d : Int} (hfc : FullMatchCross X Y d) (hrel : (i.val : Int) - d = (j.val : Int))
    {a b : VSlot mX mY} (hpair : (a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i))
    (iha : R4yReachProp (dstar := dstar) (pY := pY) X Y a) :
    R4yReachProp (dstar := dstar) (pY := pY) X Y b := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun hj_lt => ?_, fun hj_ge => ?_, fun hg1 hg2 => ⟨i, d, hfc, by omega, iha⟩⟩
    · exact SoftReach2.step _ _ iha (Or.inr (Or.inr ⟨i, ⟨j.val, hj_lt⟩, d, r4y_hsfc_L hpY_le hfc (pY := pY), by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
    · exact SoftReach2.step _ _ iha (Or.inr (Or.inr ⟨i, ⟨j.val - pY, by omega⟩, d + (pY : Int), r4y_hsfc_R hpY_fm hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq_new _)
  · by_cases hj_lt : j.val < mY - pY
    · exact SoftReach2.step _ _ (iha.1 hj_lt) (Or.inr (Or.inr ⟨i, ⟨j.val, hj_lt⟩, d, r4y_hsfc_L hpY_le hfc (pY := pY), by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
    · by_cases hj_ge : pY ≤ j.val
      · exact SoftReach2.step _ _ (iha.2.1 hj_ge) (Or.inr (Or.inr ⟨i, ⟨j.val - pY, by omega⟩, d + (pY : Int), r4y_hsfc_R hpY_fm hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq_new _)
      · rcases iha.2.2 (by omega) (by omega) with ⟨i₀, d₀, hfc0, hrel0, hri0⟩
        exact r4y_X_walk_between hmy hpY_fm hinv.hstarY hnoM huniqL huniqR hnq_new
          (by omega) (by omega) hfc0 hfc hrel0 (by omega) hj_st hYj_st hri0

private theorem r4y_reach2_inv {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    {v : VSlot mX mY} (hr : Reach2 X Y dstar v) :
    R4yReachProp (dstar := dstar) (pY := pY) X Y v := by
  induction hr with
  | shell u hnq_u hle =>
    cases u with
    | inl i =>
      exact SoftReach2.shell (.inl i) hnq_u hle
    | inr j =>
      have hj_isLt := j.isLt
      dsimp [vslotDist2, slotDist] at hle
      refine ⟨fun hj_lt => ?_, fun hj_ge => ?_, fun hg1 hg2 => by omega⟩
      · refine SoftReach2.shell (.inr ⟨j.val, hj_lt⟩) (hnq_new _) ?_
        dsimp [vslotDist2, slotDist]; omega
      · refine SoftReach2.shell (.inr ⟨j.val - pY, by omega⟩) (hnq_new _) ?_
        dsimp [vslotDist2, slotDist]; omega
  | step a b _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · exact r4y_step_reach_XX hnq_new hp0 hfm hib hpair ih
    · exact r4y_step_reach_YY hpY_pos hpY_fm hpY_min hnq_new hp0 hfm hjb hpair ih
    · exact r4y_step_reach_XY hinv hmy hnoM huniqL huniqR hpY_le hpY_fm hj_st hYj_st hnq_new hfc hrel hpair ih

private theorem r4y_starConn_transfer {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY) :
    ∀ u v : VSlot mX (mY - pY),
      pairAt X (r4Y' pY Y) u = .star → pairAt X (r4Y' pY Y) v = .star →
      SoftStarConn X (r4Y' pY Y) u v := by
  have hYp_fm_pY : FullMatch1 (r4Y' pY Y) pY := fun j hj => hpY_fm j (by omega)
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  have hgap : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y g ≠ .star :=
    r4y_gap_nostar hinv hmy hnoXX hnoM huniqL huniqR hpY_pos hpY_min hj_st hYj_st hmY'
  have hinv_star : ∀ (u₀ : VSlot mX (mY - pY)) (hu0 : pairAt X (r4Y' pY Y) u₀ = .star)
      {a b : VSlot mX mY},
      (match a with
       | .inl i => SoftStarConn X (r4Y' pY Y) u₀ (.inl i)
       | .inr j =>
           (∀ hj_lt : j.val < mY - pY, SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j.val, hj_lt⟩)) ∧
           (∀ _ : pY ≤ j.val, SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j.val - pY, by omega⟩))) →
      StarConn X Y a b →
      match b with
      | .inl i => SoftStarConn X (r4Y' pY Y) u₀ (.inl i)
      | .inr j =>
          (∀ hj_lt : j.val < mY - pY, SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j.val, hj_lt⟩)) ∧
          (∀ _ : pY ≤ j.val, SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j.val - pY, by omega⟩)) := by
    intro u₀ hu0 a b ha hsc
    induction hsc with
    | refl _ => exact ha
    | @step x y hcx hedge hwy ih =>
      have hst_x' : ∀ j : Fin mY, x = .inr j → j.val < mY - pY ∨ pY ≤ j.val := by
        intro j hx; subst hx; apply Classical.byContradiction; intro hbad
        exact hgap j (by omega) (by omega) (hstar_at hcx)
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjb, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SoftStarConn.step ih (Or.inl ⟨i₁, i₂, p, hp0, hfm, hib, Or.inl ⟨rfl, rfl⟩⟩) hwy
        · exact SoftStarConn.step ih (Or.inl ⟨i₁, i₂, p, hp0, hfm, hib, Or.inr ⟨rfl, rfl⟩⟩) hwy
      · have hlt_mY : p < mY := by omega
        have hY_st_ge : ∀ j : Fin mY, pY ≤ j.val → Y j = .star →
            r4Y' pY Y ⟨j.val - pY, by omega⟩ = .star := by
          intro j hj_ge hst
          dsimp [r4Y']
          have h1 := hpY_fm (j.val - pY) (by omega)
          have hidx : (⟨j.val - pY + pY, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
          rw [hidx] at h1; exact h1.trans hst
        rcases r4y_Y_to_Yp_fm hpY_pos hpY_fm hpY_min hp0 hlt_mY hfm with hp_eq | ⟨hppY, hpm', hYp_fm⟩ | ⟨hppY, hpm', k, hpk⟩
        · have hj1_lt : j₁.val < mY - pY := by have := j₂.isLt; omega
          have hj2_ge : pY ≤ j₂.val := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨fun hj2_lt => ?_, fun _ => ?_⟩
            · exact SoftStarConn.step (ih.1 hj1_lt)
                (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                hwy
            · have hidx : (⟨j₁.val, hj1_lt⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]; exact ih.1 hj1_lt
          · refine ⟨fun _ => ?_, fun hj1_ge => ?_⟩
            · have hidx : (⟨j₂.val - pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]; exact ih.2 hj2_ge
            · exact SoftStarConn.step (ih.2 hj2_ge)
                (Or.inr (Or.inl ⟨⟨j₁.val - pY, by omega⟩, ⟨j₂.val - pY, by omega⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                (hY_st_ge j₁ hj1_ge hwy)
        · have hj1_lt : j₁.val < mY - pY := by have := j₂.isLt; omega
          have hj2_ge : pY ≤ j₂.val := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hstep_ge : SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j₂.val - pY, by omega⟩) :=
              SoftStarConn.step (ih.1 hj1_lt)
                (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
                (hY_st_ge j₂ hj2_ge hwy)
            refine ⟨fun hj2_lt => ?_, fun _ => hstep_ge⟩
            exact SoftStarConn.step hstep_ge
              (Or.inr (Or.inl ⟨⟨j₂.val - pY, by omega⟩, ⟨j₂.val, hj2_lt⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
              hwy
          · have hstep_lt : SoftStarConn X (r4Y' pY Y) u₀ (.inr ⟨j₁.val, hj1_lt⟩) :=
              SoftStarConn.step (ih.2 hj2_ge)
                (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
                hwy
            refine ⟨fun _ => hstep_lt, fun hj1_ge => ?_⟩
            exact SoftStarConn.step hstep_lt
              (Or.inr (Or.inl ⟨⟨j₁.val - pY, by omega⟩, ⟨j₁.val, hj1_lt⟩, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
              (hY_st_ge j₁ hj1_ge hwy)
        · have hpk' : k * pY = p := by rw [Nat.mul_comm]; exact hpk.symm
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hst1 := hstar_at hcx
            refine ⟨fun hj2_lt => ?_, fun hj2_ge => ?_⟩
            · have hj1_lt : j₁.val < mY - pY := by omega
              have hidx : (⟨j₁.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val, hj2_lt⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]
              exact softStarConn_walk_Y_r X (r4Y' pY Y) hpY_pos hYp_fm_pY u₀ k j₁.val (by omega) hst1 (ih.1 hj1_lt) (by omega)
            · have hj2_isLt := j₂.isLt
              rcases hst_x' j₁ rfl with hj1_lt | hj1_ge
              · have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                have hidx : (⟨j₁.val + (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_r X (r4Y' pY Y) hpY_pos hYp_fm_pY u₀ (k - 1) j₁.val (by omega) hst1 (ih.1 hj1_lt) (by omega)
              · have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                have hidx : (⟨(j₁.val - pY) + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_r X (r4Y' pY Y) hpY_pos hYp_fm_pY u₀ k (j₁.val - pY) (by omega)
                  (hY_st_ge j₁ hj1_ge hst1) (ih.2 hj1_ge) (by omega)
          · have hst2 := hstar_at hcx
            refine ⟨fun hj1_lt => ?_, fun hj1_ge => ?_⟩
            · rcases hst_x' j₂ rfl with hj2_lt | hj2_ge
              · have hidx : (⟨j₂.val - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_l X (r4Y' pY Y) hpY_pos hYp_fm_pY u₀ k j₂.val (by omega) hj2_lt hst2 (ih.1 hj2_lt)
              · have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                have hidx : (⟨(j₂.val - pY) - (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val, hj1_lt⟩ := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact softStarConn_walk_Y_l X (r4Y' pY Y) hpY_pos hYp_fm_pY u₀ (k - 1) (j₂.val - pY) (by omega)
                  (by have := j₂.isLt; omega) (hY_st_ge j₂ hj2_ge hst2) (ih.2 hj2_ge)
            · have hj2_ge : pY ≤ j₂.val := by
                have hk_pos : 1 ≤ k := by cases k with | zero => simp at hpk; omega | succ _ => omega
                have hj2_lt := j₂.isLt
                omega
              have hidx : (⟨(j₂.val - pY) - k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₁.val - pY, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← hidx]
              exact softStarConn_walk_Y_l X (r4Y' pY Y) hpY_pos hYp_fm_pY u₀ k (j₂.val - pY) (by omega)
                (by have := j₂.isLt; omega) (hY_st_ge j₂ hj2_ge hst2) (ih.2 hj2_ge)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨fun hj_lt => ?_, fun hj_ge => ?_⟩
          · exact SoftStarConn.step ih (Or.inr (Or.inr ⟨i, ⟨j.val, hj_lt⟩, d, r4y_hsfc_L hpY_le hfc (pY := pY), by dsimp; exact hrel, Or.inl ⟨rfl, rfl⟩⟩)) hwy
          · refine SoftStarConn.step ih (Or.inr (Or.inr ⟨i, ⟨j.val - pY, by omega⟩, d + (pY : Int), r4y_hsfc_R hpY_fm hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) ?_
            dsimp [pairAt, r4Y']
            have h1 := hpY_fm (j.val - pY) (by omega)
            have hidx : (⟨j.val - pY + pY, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
            rw [hidx] at h1; exact h1.trans hwy
        · rcases hst_x' j rfl with hj_lt | hj_ge
          · exact SoftStarConn.step (ih.1 hj_lt) (Or.inr (Or.inr ⟨i, ⟨j.val, hj_lt⟩, d, r4y_hsfc_L hpY_le hfc (pY := pY), by dsimp; exact hrel, Or.inr ⟨rfl, rfl⟩⟩)) hwy
          · exact SoftStarConn.step (ih.2 hj_ge) (Or.inr (Or.inr ⟨i, ⟨j.val - pY, by omega⟩, d + (pY : Int), r4y_hsfc_R hpY_fm hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hwy
  intro u v hu hv
  cases u with
  | inl i =>
    have hinit : SoftStarConn X (r4Y' pY Y) (.inl i) (.inl i) := SoftStarConn.refl (.inl i) hu
    cases v with
    | inl i' => exact hinv_star (.inl i) hu hinit (hinv.hsconn (.inl i) (.inl i') hu hv)
    | inr j' => exact (hinv_star (.inl i) hu hinit (hinv.hsconn (.inl i) (.inr ⟨j'.val, by omega⟩) hu hv)).1 j'.isLt
  | inr j =>
    have hj_isLt := j.isLt
    have hmY'_pos : 0 < mY - pY := by omega
    have hinit : (∀ hj_lt : j.val < mY - pY, SoftStarConn X (r4Y' pY Y) (.inr j) (.inr ⟨j.val, hj_lt⟩)) ∧
        (∀ _ : pY ≤ j.val, SoftStarConn X (r4Y' pY Y) (.inr j) (.inr ⟨j.val - pY, by omega⟩)) :=
      ⟨fun _ => SoftStarConn.refl (.inr j) hu, fun hge =>
        SoftStarConn.step (SoftStarConn.refl (.inr j) hu)
          (Or.inr (Or.inl ⟨⟨j.val - pY, by omega⟩, j, pY, hpY_pos, hYp_fm_pY, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩))
          (by
            dsimp [pairAt, r4Y']
            have h1 := hpY_fm (j.val - pY) (by omega)
            have hidx : (⟨j.val - pY + pY, by omega⟩ : Fin mY) = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at h1; exact h1.trans hu)⟩
    cases v with
    | inl i' => exact hinv_star (.inr j) hu hinit (hinv.hsconn (.inr ⟨j.val, by omega⟩) (.inl i') hu hv)
    | inr j' => exact (hinv_star (.inr j) hu hinit (hinv.hsconn (.inr ⟨j.val, by omega⟩) (.inr ⟨j'.val, by omega⟩) hu hv)).1 j'.isLt

/-- **`R4_CY_Ov` (`T6`)**: prefix truncation of `Y` while leaving `X` unchanged. -/
theorem rect_r4_cy_ov_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (htrig : TriggerR4_CY_Ov X Y dstar) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨hnoXX, hnoM, huniqL, huniqR, ⟨pY, ⟨hpY_ge, hpY_le, hpY_fm, j_st, hj_st, hYj_st⟩, hpY_min⟩⟩
  have hpY_pos : 0 < pY := by omega
  have hmY' : 2 * dstar + 1 ≤ mY - pY := by omega
  let Y' := r4Y' (pY := pY) Y
  have hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X Y' u ≠ .qmark := by
    intro u
    cases u with
    | inl i => exact hinv.hnq (.inl i)
    | inr j => exact hinv.hnq (.inr ⟨j.val, by have := j.isLt; omega⟩)
  have hmin_new := r4y_min_new hinv hmy hnoXX hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min hj_st hYj_st hmY'
  have hreach_new : ∀ u : VSlot mX (mY - pY),
      (pairAt X Y' u = .col c₀ ∨ pairAt X Y' u = .col c₁ ∨
       pairAt X Y' u = .col c₂ ∨ pairAt X Y' u = .col c₃) →
      SoftReach2 X Y' dstar u := by
    intro u hu
    cases u with
    | inl i =>
      have hcol : pairAt X Y (.inl i) = .col c₀ ∨ pairAt X Y (.inl i) = .col c₁ ∨
          pairAt X Y (.inl i) = .col c₂ ∨ pairAt X Y (.inl i) = .col c₃ := hu
      exact r4y_reach2_inv hinv hmy hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min hj_st hYj_st hmY' hnq_new (hinv.hreach (.inl i) hcol)
    | inr j =>
      have hcol : pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₀ ∨ pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₁ ∨
          pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₂ ∨ pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₃ := hu
      exact (r4y_reach2_inv hinv hmy hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min hj_st hYj_st hmY' hnq_new
        (hinv.hreach (.inr ⟨j.val, by omega⟩) hcol)).1 j.isLt
  have hsconn_new := r4y_starConn_transfer hinv hmy hnoXX hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min hj_st hYj_st hmY'
  have hstarM : ∃ sL sR : VSlot mX mY,
      pairAt X Y sL = .star ∧ pairAt X Y sR = .star ∧
      leftLen mX mY sL + rightLen mX mY sR + 1 ≤ mY - pY :=
    ⟨.inr ⟨j_st, by omega⟩, .inr ⟨j_st + pY, hj_st⟩, hYj_st,
      (hpY_fm j_st hj_st).symm.trans hYj_st,
      by dsimp [leftLen, rightLen]; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u) →
      Blocks2 X Y c → Blocks2 X Y' c :=
    fun hrc hb => universal_blocks2_transfer
      (A_X := mX) (B_X := mX) (A_Y := mY - pY) (B_Y := mY - pY) (M := mY - pY)
      hinv.hmin hnq_new hinv.hsconn
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)
      (Nat.le_refl _) (by omega) (fun _ _ => rfl)
      (Nat.le_refl _) (by omega) (fun k hk => by
        have h := hpY_fm (mY - pY - 1 - k) (by omega)
        have hidx : (⟨mY - pY - 1 - k + pY, by omega⟩ : Fin mY) = ⟨mY - 1 - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at h)
      (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
      hstarM hrc hb
  have hs_inv : SoftRectInv X Y' dstar c₀ c₁ c₂ c₃ :=
    { hd1 := hinv.hd1
      hmX := by have := hinv.hmX; omega
      hmY := hmY'
      hmin := hmin_new
      hnq := hnq_new
      hstarX := hinv.hstarX
      hstarY := ⟨⟨j_st, by omega⟩, hYj_st⟩
      hsconn := hsconn_new
      h01 := hinv.h01
      h02 := hinv.h02
      h03 := hinv.h03
      h12 := hinv.h12
      h13 := hinv.h13
      h23 := hinv.h23
      hreach := hreach_new
      hb0 := hb_reduce (fun u hu => hinv.hreach u (Or.inl hu)) hinv.hb0
      hb1 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inl hu))) hinv.hb1
      hb2 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))) hinv.hb2
      hb3 := hb_reduce (fun u hu => hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX, mY - pY, X, Y', by omega, hstrict⟩

end WordOverlapProofs.Pair











