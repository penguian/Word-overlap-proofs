/-
  General two-sided rectangular multi-star reduction (`|S| ≥ 3` → `1+1` or `False`):

    Part 1: Shared projection, soft-cross, gap-bridge, and `SoftRectInv` helpers.
    Part 2: The six contractions (`R4_SimSplice`, `R2_EmbSplice`, `R5_StraddlePref`,
            `R3_C2`, `R1_CX`, `R4_CY_Ov`).
    Part 3: Strong-induction closure `rect_two_sided_reduce_to_11`.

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
    (hmy : mY ≤ mX) {d₁ d₂ : Int} (hd12 : d₁ < d₂)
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

theorem blocksCross_of_blocks1_X_hit_M {mX mY q s : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} (hb : Blocks1 X c s)
    {u : Nat} (hu : u + s < mX)
    (hw : (X ⟨u, by omega⟩ = .star ∧ X ⟨u + s, hu⟩ = .col c) ∨
          (X ⟨u, by omega⟩ = .col c ∧ X ⟨u + s, hu⟩ = .star))
    {d : Int} (hd0 : 0 ≤ d) (hdM : d ≤ (mX : Int) - mY) (hfc : FullMatchCross X Y d)
    (_hnqY : ∀ j : Fin mY, Y j ≠ .qmark)
    (hhit : (d ≤ (u : Int) ∧ (u : Int) < d + mY) ∨
            (d ≤ (u + s : Int) ∧ (u + s : Int) < d + mY)) :
    ∃ delta : Int, BlocksCross X Y c delta := by
  let dN : Nat := d.toNat
  rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨d + (s : Int), ?_, ?_⟩
    · intro x hx y hy hrel
      have hyx : dN + y = x - s := by dsimp [dN]; omega
      have hxs : (x - s) + s < mX := by omega
      have hpair := hb.2.2.1 (x - s) hxs
      have hY_eq : Y ⟨y, hy⟩ = X ⟨x - s, by omega⟩ :=
        (hfc.2 (x - s) (by omega) y hy (by dsimp [dN] at hyx; omega)).symm
      have hidx : (⟨(x - s) + s, hxs⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hpair
      rw [hY_eq]
      exact ⟨hpair.2.1, hpair.1, by
        rcases hpair.2.2 with heq | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inr ⟨hb', ha⟩)
        · exact Or.inr (Or.inl ⟨hb', ha⟩)⟩
    · refine ⟨u + s, hu, u - dN, by dsimp [dN]; omega, by dsimp [dN]; omega, ?_⟩
      have hY_eq : Y ⟨u - dN, by dsimp [dN]; omega⟩ = X ⟨u, by omega⟩ :=
        (hfc.2 u (by omega) (u - dN) (by dsimp [dN]; omega) (by dsimp [dN]; omega)).symm
      rw [hY_eq]
      rcases hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inr ⟨h2', h1'⟩
      · exact Or.inl ⟨h2', h1'⟩
  · refine ⟨d - (s : Int), ?_, ?_⟩
    · intro x hx y hy hrel
      have hxs : x + s < mX := by omega
      have hpair := hb.2.2.1 x hxs
      have hY_eq : Y ⟨y, hy⟩ = X ⟨x + s, hxs⟩ :=
        (hfc.2 (x + s) hxs y hy (by omega)).symm
      rw [hY_eq]
      exact hpair
    · refine ⟨u, by omega, (u + s) - dN, by dsimp [dN]; omega, by dsimp [dN]; omega, ?_⟩
      have hY_eq : Y ⟨(u + s) - dN, by dsimp [dN]; omega⟩ = X ⟨u + s, hu⟩ :=
        (hfc.2 (u + s) hu ((u + s) - dN) (by dsimp [dN]; omega) (by dsimp [dN]; omega)).symm
      rw [hY_eq]
      exact hw

private theorem blocks1_prefix_reduce {m p₀ q dstar : Nat} {W : PWord m q} {c : Fin q}
    (hm' : 2 * dstar + 1 ≤ m - p₀)
    (hp0_pos : 0 < p₀) (hp0_fm : FullMatch1 W p₀)
    (hp0_min : ∀ p : Nat, 0 < p → p < p₀ → ¬ FullMatch1 W p)
    (hgap_nostar : ∀ v : Fin m, m - p₀ ≤ v.val → v.val < p₀ → W v ≠ .star)
    (hgap_nocol : ∀ v : Fin m, m - p₀ ≤ v.val → v.val < p₀ → W v ≠ .col c)
    {s : Nat} (hb : Blocks1 W c s) :
    ∃ s' : Nat, Blocks1 (fun j : Fin (m - p₀) => W ⟨j.val, by omega⟩) c s' := by
  let _ := hm'
  let _ := hp0_min
  let m' := m - p₀
  let B : PWord m' q := fun j => W ⟨j.val, by omega⟩
  by_cases hs_ge : p₀ ≤ s
  · refine ⟨s - p₀, ?_⟩
    by_cases hs_eq : s = p₀
    · subst hs_eq
      rcases hb.2.2.2 with ⟨u, hu, huw⟩
      exfalso
      have h := hp0_fm u hu
      rcases huw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · rw [h] at hst; rw [hst] at hcol; cases hcol
      · rw [h] at hcol; rw [hcol] at hst; cases hst
    · have hs_lt := hb.2.1
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j hj
        have hj_m : j + s < m := by omega
        have hrel := hb.2.2.1 j hj_m
        have heqB : B ⟨j + (s - p₀), hj⟩ = W ⟨j + s, hj_m⟩ := by
          dsimp [B]
          have h1 := hp0_fm (j + (s - p₀)) (by omega)
          have hidx : (⟨j + (s - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + s, hj_m⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h1; exact h1
        simpa [B, heqB] using hrel
      · rcases hb.2.2.2 with ⟨u, hu, huw⟩
        have hu_ok : u < m' ∨ p₀ ≤ u := Classical.byContradiction fun hbad => by
          dsimp [m'] at hbad
          rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
          · exact hgap_nostar ⟨u, by omega⟩ (by dsimp; omega) (by dsimp; omega) hst
          · exact hgap_nocol ⟨u, by omega⟩ (by dsimp; omega) (by dsimp; omega) hcol
        have hus_ok : u + s < m' ∨ p₀ ≤ u + s := Classical.byContradiction fun hbad => by
          dsimp [m'] at hbad
          rcases huw with ⟨_, hcol⟩ | ⟨_, hst⟩
          · exact hgap_nocol ⟨u + s, hu⟩ (by dsimp; omega) (by dsimp; omega) hcol
          · exact hgap_nostar ⟨u + s, hu⟩ (by dsimp; omega) (by dsimp; omega) hst
        rcases hu_ok with hu_lt | hu_ge
        · refine ⟨u, by omega, ?_⟩
          have heqB : B ⟨u + (s - p₀), by omega⟩ = W ⟨u + s, hu⟩ := by
            dsimp [B]
            have h1 := hp0_fm (u + (s - p₀)) (by omega)
            have hidx : (⟨u + (s - p₀) + p₀, by omega⟩ : Fin m) = ⟨u + s, hu⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at h1; exact h1
          change (B ⟨u, hu_lt⟩ = .star ∧ B ⟨u + (s - p₀), by omega⟩ = .col c) ∨
            (B ⟨u, hu_lt⟩ = .col c ∧ B ⟨u + (s - p₀), by omega⟩ = .star)
          rw [heqB]
          exact huw
        · refine ⟨u - p₀, by dsimp [m'] at *; omega, ?_⟩
          have heq1 : B ⟨u - p₀, by dsimp [m'] at *; omega⟩ = W ⟨u, by omega⟩ := by
            dsimp [B]
            have h1 := hp0_fm (u - p₀) (by omega)
            have hidx : (⟨(u - p₀) + p₀, by omega⟩ : Fin m) = ⟨u, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at h1; exact h1
          have heq2 : B ⟨(u - p₀) + (s - p₀), by dsimp [m'] at *; omega⟩ = W ⟨u + s, hu⟩ := by
            dsimp [B]
            have he1 := fullMatch1_mul_eq hp0_fm 2 ((u - p₀) + (s - p₀)) (by dsimp [m'] at *; omega)
            have hidx : (⟨(u - p₀) + (s - p₀) + 2 * p₀, by dsimp [m'] at *; omega⟩ : Fin m) =
                ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at he1
            exact he1.symm
          change (B ⟨u - p₀, _⟩ = .star ∧ B ⟨(u - p₀) + (s - p₀), _⟩ = .col c) ∨
            (B ⟨u - p₀, _⟩ = .col c ∧ B ⟨(u - p₀) + (s - p₀), _⟩ = .star)
          rw [heq1, heq2]
          exact huw
  · have hs_lt : s < p₀ := by omega
    rcases hb.2.2.2 with ⟨u, hu, huw⟩
    have hu_ok : u < m' ∨ p₀ ≤ u := Classical.byContradiction fun hbad => by
      dsimp [m'] at hbad
      rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
      · exact hgap_nostar ⟨u, by omega⟩ (by dsimp; omega) (by dsimp; omega) hst
      · exact hgap_nocol ⟨u, by omega⟩ (by dsimp; omega) (by dsimp; omega) hcol
    have hus_ok : u + s < m' ∨ p₀ ≤ u + s := Classical.byContradiction fun hbad => by
      dsimp [m'] at hbad
      rcases huw with ⟨_, hcol⟩ | ⟨_, hst⟩
      · exact hgap_nocol ⟨u + s, hu⟩ (by dsimp; omega) (by dsimp; omega) hcol
      · exact hgap_nostar ⟨u + s, hu⟩ (by dsimp; omega) (by dsimp; omega) hst
    rcases hus_ok with hus_lt | hus_ge
    · refine ⟨s, hb.1, by omega, fun j hj => hb.2.2.1 j (by omega), u, hus_lt, huw⟩
    · rcases hu_ok with hu_lt | hu_ge
      · refine ⟨p₀ - s, by omega, by omega, ?_, u + s - p₀, by omega, ?_⟩
        · intro j hj
          have hjp : j + p₀ < m := by omega
          have hrel := hb.2.2.1 (j + (p₀ - s)) (by omega)
          have hWj : W ⟨j, by omega⟩ = W ⟨j + p₀, hjp⟩ := hp0_fm j hjp
          have hidx1 : (⟨j + (p₀ - s) + s, by omega⟩ : Fin m) = ⟨j + p₀, hjp⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1] at hrel
          dsimp [B]
          rw [hWj]
          rcases hrel with ⟨hn1, hn2, hcase⟩
          refine ⟨hn2, hn1, ?_⟩
          rcases hcase with eq | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl eq.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · have hidx1 : (⟨u + s - p₀ + (p₀ - s), by omega⟩ : Fin m') = ⟨u, hu_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1]
          have hBr : B ⟨u + s - p₀, by omega⟩ = W ⟨u + s, hu⟩ := by
            dsimp [B]
            have h1 := hp0_fm (u + s - p₀) (by omega)
            have hidx2 : (⟨(u + s - p₀) + p₀, by omega⟩ : Fin m) = ⟨u + s, hu⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx2] at h1; exact h1
          change (B ⟨u + s - p₀, by omega⟩ = .star ∧ B ⟨u, hu_lt⟩ = .col c) ∨
            (B ⟨u + s - p₀, by omega⟩ = .col c ∧ B ⟨u, hu_lt⟩ = .star)
          rw [hBr]
          rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
      · refine ⟨s, hb.1, by omega, fun j hj => hb.2.2.1 j (by omega),
            u - p₀, by dsimp [m'] at *; omega, ?_⟩
        have h1 : B ⟨u - p₀, by dsimp [m'] at *; omega⟩ = W ⟨u, by omega⟩ := by
          dsimp [B]
          have he := hp0_fm (u - p₀) (by omega)
          have hidx : (⟨(u - p₀) + p₀, by omega⟩ : Fin m) = ⟨u, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at he; exact he
        have h2 : B ⟨u - p₀ + s, by dsimp [m'] at *; omega⟩ = W ⟨u + s, hu⟩ := by
          dsimp [B]
          have he := hp0_fm (u - p₀ + s) (by omega)
          have hidx : (⟨(u - p₀ + s) + p₀, by omega⟩ : Fin m) = ⟨u + s, hu⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at he; exact he
        change (B ⟨u - p₀, _⟩ = .star ∧ B ⟨u - p₀ + s, _⟩ = .col c) ∨
          (B ⟨u - p₀, _⟩ = .col c ∧ B ⟨u - p₀ + s, _⟩ = .star)
        rw [h1, h2]
        exact huw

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
    (hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (_hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {d : Int} (hd_neg : d < 0) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (d + pY) := by
  intro x hx y hy hrel
  have hfm_diff : FullMatch1 Y (d₀ - d).toNat :=
    fullMatchCross_diff_region_makes_fmY hmy (by omega) hfc hfc0 (fun hsr => by
      rcases hsr with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
  have hpY_ge : pY ≤ (d₀ - d).toNat := Classical.byContradiction fun hlt => hpY_min _ (by omega) (by omega) hfm_diff
  have hx_lt : x < d0N + (mY - pY) := by omega
  dsimp [r4X', r4Y']; split
  · have hyp_lt : y + pY < mY := by omega
    exact (hfc.2 x (by omega) (y + pY) hyp_lt (by omega)).trans (hpY_fm y hyp_lt).symm
  · omega

private theorem r4_hsfc_R_sub {mX mY q d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {d : Int} (hd_R : (mX : Int) - mY < d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (d - pY) := by
  intro x hx y hy hrel
  have hfm_diff : FullMatch1 Y (d - d₀).toNat :=
    fullMatchCross_diff_region_makes_fmY hmy (by omega) hfc0 hfc (fun hsr => by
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
              fullMatchCross_diff_region_makes_fmY hmy (by omega) hfc0 hfc (fun hsr => by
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

private theorem r4_blocksCross_reduce {mX mY q dstar d0N pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : FullMatchCross X Y d₀) (huniq : ∀ d : Int, StarCrossShift X Y d → d = d₀)
    (hpY_ge : dstar + 1 ≤ pY) (hpY_pos : 0 < pY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) c := by
  have hgap_nostar := r4_gap_nostar hinv hmy hnoXX d₀ hd0_int hd0N_M huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
  have hgap_nocol : ∀ v : VSlot mX mY, r4InGap mX mY d0N pY v →
      ¬ (pairAt X Y v = .col c₀ ∨ pairAt X Y v = .col c₁ ∨
         pairAt X Y v = .col c₂ ∨ pairAt X Y v = .col c₃) :=
    fun v hv hcol => r4_gap_reach_no hinv hmy hnoXX d₀ hd0_int hd0N_M hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
      (hinv.hreach v hcol) hv
  have hXd0_eq : ∀ j : Nat, ∀ hj : j < mY, X ⟨d0N + j, by omega⟩ = Y ⟨j, hj⟩ := fun j hj =>
    hfc0.2 (d0N + j) (by omega) j hj (by omega)
  have hX_alt := r4_X_alt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm
  have hbc_to_Y : ∀ {d : Int}, BlocksCross X Y c d →
      ∀ {x y : Nat} (hx : x < mX) (hy : y < mY), (x : Int) - d = y →
      d0N ≤ x → x < d0N + mY →
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨ (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) →
      Blocks2 (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) c := by
    intro d hbd x y hx hy hrel hx1 hx2 hw
    have hne_d0 : d ≠ d₀ := by
      intro heq; subst heq
      have he := hXd0_eq y hy
      have hidx : (⟨d0N + y, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at he
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← he, h1] at h2; cases h2
      · rw [← he, h1] at h2; cases h2
    have hY_blk : ∃ s, Blocks1 Y c s := by
      by_cases hgt : d₀ < d
      · refine ⟨(d - d₀).toNat, by omega, by omega, ?_, y, by omega, ?_⟩
        · intro j hj
          have he := hbd.1 (d0N + (j + (d - d₀).toNat)) (by omega) j (by omega) (by omega)
          rw [hXd0_eq (j + (d - d₀).toNat) hj] at he
          refine ⟨he.2.1, he.1, ?_⟩
          rcases he.2.2 with eq | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl eq.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · have hx_eq := hXd0_eq (x - d0N) (by omega)
          have hidx1 : (⟨d0N + (x - d0N), by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at hx_eq
          have hidx : (⟨y + (d - d₀).toNat, by omega⟩ : Fin mY) = ⟨x - d0N, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, ← hx_eq]
          rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
      · refine ⟨(d₀ - d).toNat, by omega, by omega, ?_, x - d0N, by omega, ?_⟩
        · intro j hj
          have he := hbd.1 (d0N + j) (by omega) (j + (d₀ - d).toNat) hj (by omega)
          rw [hXd0_eq j (by omega)] at he; exact he
        · have hx_eq := hXd0_eq (x - d0N) (by omega)
          have hidx1 : (⟨d0N + (x - d0N), by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at hx_eq
          have hidx : (⟨(x - d0N) + (d₀ - d).toNat, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, ← hx_eq]; exact hw
    rcases hY_blk with ⟨s, hbs⟩
    rcases blocks1_prefix_reduce hmY' hpY_pos hpY_fm hpY_min
        (fun v h1 h2 hst => hgap_nostar (.inr v) ⟨h1, h2⟩ hst)
        (fun v h1 h2 hcol => hgap_nocol (.inr v) ⟨h1, h2⟩ (by
          dsimp [pairAt] at *
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hcol
          · exact Or.inr (Or.inl hcol)
          · exact Or.inr (Or.inr (Or.inl hcol))
          · exact Or.inr (Or.inr (Or.inr hcol))))
        hbs with ⟨s', hbs'⟩
    exact Or.inr (Or.inl ⟨s', hbs'⟩)
  rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
  have hx_ok : x < d0N + (mY - pY) ∨ d0N + pY ≤ x := Classical.byContradiction fun hbad => by
    rcases hw with ⟨hst, _⟩ | ⟨hcol, _⟩
    · exact hgap_nostar (.inl ⟨x, hx⟩) (by dsimp [r4InGap]; omega) hst
    · exact hgap_nocol (.inl ⟨x, hx⟩) (by dsimp [r4InGap]; omega) (by
        dsimp [pairAt] at *
        rcases hc with rfl | rfl | rfl | rfl
        · exact Or.inl hcol
        · exact Or.inr (Or.inl hcol)
        · exact Or.inr (Or.inr (Or.inl hcol))
        · exact Or.inr (Or.inr (Or.inr hcol)))
  have hy_ok : y < mY - pY ∨ pY ≤ y := Classical.byContradiction fun hbad => by
    rcases hw with ⟨_, hcol⟩ | ⟨_, hst⟩
    · exact hgap_nocol (.inr ⟨y, hy⟩) (by dsimp [r4InGap]; omega) (by
        dsimp [pairAt] at *
        rcases hc with rfl | rfl | rfl | rfl
        · exact Or.inl hcol
        · exact Or.inr (Or.inl hcol)
        · exact Or.inr (Or.inr (Or.inl hcol))
        · exact Or.inr (Or.inr (Or.inr hcol)))
    · exact hgap_nostar (.inr ⟨y, hy⟩) (by dsimp [r4InGap]; omega) hst
  rcases hx_ok with hx_lt | hx_ge <;> rcases hy_ok with hy_lt | hy_ge
  · by_cases hle : delta ≤ d₀
    · refine Or.inr (Or.inr ⟨delta, ?_, x, by omega, y, hy_lt, hrel, ?_⟩)
      · intro x' hx' y' hy' hrel'
        have hx'_lt : x' < d0N + (mY - pY) := by omega
        dsimp [r4X', r4Y']; split
        · exact hbc.1 x' (by omega) y' (by omega) hrel'
        · omega
      · dsimp [r4X', r4Y']; split
        · exact hw
        · omega
    · exact hbc_to_Y hbc hx hy hrel (by omega) (by omega) hw
  · by_cases hle : delta + (pY : Int) ≤ d₀
    · refine Or.inr (Or.inr ⟨delta + (pY : Int), ?_, x, by omega, y - pY, by omega, by omega, ?_⟩)
      · intro x' hx' y' hy' hrel'
        have hx'_lt : x' < d0N + (mY - pY) := by omega
        dsimp [r4X', r4Y']; split
        · have he := hbc.1 x' (by omega) (y' + pY) (by omega) (by omega)
          rw [← hpY_fm y' (by omega)] at he; exact he
        · omega
      · dsimp [r4X', r4Y']; split
        · have he_y : Y ⟨y - pY, by omega⟩ = Y ⟨y, hy⟩ := by
            have := hpY_fm (y - pY) (by omega)
            have hidx : (⟨y - pY + pY, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at this; exact this
          rw [he_y]; exact hw
        · omega
    · exact hbc_to_Y hbc hx hy hrel (by omega) (by omega) hw
  · by_cases hge : d₀ ≤ delta - (pY : Int)
    · refine Or.inr (Or.inr ⟨delta - (pY : Int), ?_, x - pY, by omega, y, hy_lt, by omega, ?_⟩)
      · intro x' hx' y' hy' hrel'
        rw [hX_alt ⟨x', hx'⟩ (by dsimp; omega)]
        exact hbc.1 (x' + pY) (by omega) y' (by omega) (by omega)
      · rw [hX_alt ⟨x - pY, by omega⟩ (by dsimp; omega)]
        have hidx : (⟨x - pY + pY, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hw
    · exact hbc_to_Y hbc hx hy hrel (by omega) (by omega) hw
  · by_cases hge : d₀ ≤ delta
    · refine Or.inr (Or.inr ⟨delta, ?_, x - pY, by omega, y - pY, by omega, by omega, ?_⟩)
      · intro x' hx' y' hy' hrel'
        rw [hX_alt ⟨x', hx'⟩ (by dsimp; omega)]
        dsimp [r4Y']; rw [hpY_fm y' (by omega)]
        exact hbc.1 (x' + pY) (by omega) (y' + pY) (by omega) (by omega)
      · rw [hX_alt ⟨x - pY, by omega⟩ (by dsimp; omega)]
        dsimp [r4Y']
        have hidx1 : (⟨x - pY + pY, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨y - pY + pY, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
        have he_y : Y ⟨y - pY, by omega⟩ = Y ⟨y, hy⟩ := by
          have := hpY_fm (y - pY) (by omega); rw [hidx2] at this; exact this
        rw [hidx1, he_y]; exact hw
    · exact hbc_to_Y hbc hx hy hrel (by omega) (by omega) hw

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
  have hgap_nocol : ∀ v : VSlot mX mY, r4InGap mX mY d0N pY v →
      ¬ (pairAt X Y v = .col c₀ ∨ pairAt X Y v = .col c₁ ∨
         pairAt X Y v = .col c₂ ∨ pairAt X Y v = .col c₃) :=
    fun v hv hcol => r4_gap_reach_no hinv hmy hnoXX d₀ hd0_int hd0N_M hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
      (hinv.hreach v hcol) hv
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
  have hall := r4_hall_X_stars hinv hnoXX hd0_int hd0N_M huniq (by omega) hYj_st
  have hb_reduce : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y c → Blocks2 X' Y' c := by
    intro c hc hb
    rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
    · rcases hbx.2.2.2 with ⟨u, hu, huw⟩
      have hhit : (d₀ ≤ (u : Int) ∧ (u : Int) < d₀ + mY) ∨
          (d₀ ≤ (u + s : Int) ∧ (u + s : Int) < d₀ + mY) := by
        rcases huw with ⟨hst, _⟩ | ⟨_, hst⟩
        · left; rcases hall ⟨u, by omega⟩ hst with ⟨h1, h2, _⟩; dsimp at h1 h2; omega
        · right; rcases hall ⟨u + s, hu⟩ hst with ⟨h1, h2, _⟩; dsimp at h1 h2; omega
      rcases blocksCross_of_blocks1_X_hit_M hbx hu huw hd0_0 hd0_M hfc0
          (fun j => hinv.hnq (.inr j)) hhit with ⟨delta, hbc⟩
      exact r4_blocksCross_reduce hinv hmy hnoXX d₀ hd0_int hd0N_M (by omega) hfc0 huniq
        hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' hc hbc
    · rcases blocks1_prefix_reduce hmY' hpY_pos hpY_fm hpY_min
          (fun v h1 h2 hst => hgap_nostar (.inr v) ⟨h1, h2⟩ hst)
        (fun v h1 h2 hcol => hgap_nocol (.inr v) ⟨h1, h2⟩ (by
          dsimp [pairAt] at *
          rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl hcol
          · exact Or.inr (Or.inl hcol)
          · exact Or.inr (Or.inr (Or.inl hcol))
          · exact Or.inr (Or.inr (Or.inr hcol))))
          hby with ⟨s', hbs'⟩
      exact Or.inr (Or.inl ⟨s', hbs'⟩)
    · exact r4_blocksCross_reduce hinv hmy hnoXX d₀ hd0_int hd0N_M (by omega) hfc0 huniq
        hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' hc hbc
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
      hb0 := hb_reduce (Or.inl rfl) hinv.hb0
      hb1 := hb_reduce (Or.inr (Or.inl rfl)) hinv.hb1
      hb2 := hb_reduce (Or.inr (Or.inr (Or.inl rfl))) hinv.hb2
      hb3 := hb_reduce (Or.inr (Or.inr (Or.inr rfl))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX - pY, mY - pY, X', Y', by omega, hstrict⟩

/-! #### Contraction 2: `R4_CY_Ov` (`X' = X`, `Y' = r4Y' pY Y`) -/

theorem r4Y'_reverse {mY pY q : Nat} {Y : PWord mY q}
    (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY) :
    (r4Y' pY Y).reverse = r4Y' pY Y.reverse := by
  funext j
  have hj := j.isLt
  dsimp [r4Y', PWord.reverse]
  have h1 := hpY_fm (mY - pY - 1 - j.val) (by omega)
  have hidx1 : (⟨mY - 1 - j.val, by omega⟩ : Fin mY) =
      ⟨mY - pY - 1 - j.val + pY, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx1]
  exact h1

theorem r4y_exists_max_nat_le (P : Nat → Prop) :
    ∀ B n : Nat, n ≤ B → P n → ∃ k₀ : Nat, k₀ ≤ B ∧ P k₀ ∧ ∀ k : Nat, k ≤ B → P k → k ≤ k₀ := by
  intro B
  induction B with
  | zero =>
    intro n hn hpn
    exact ⟨0, Nat.le_refl 0, Nat.eq_zero_of_le_zero hn ▸ hpn, fun k hk _ => hk⟩
  | succ B ih =>
    intro n hn hpn
    by_cases htop : P (B + 1)
    · exact ⟨B + 1, Nat.le_refl _, htop, fun k hk _ => hk⟩
    · have hlt : n ≤ B := Classical.byContradiction fun hgt => by
        have heq : n = B + 1 := by omega
        subst heq; exact htop hpn
      rcases ih n hlt hpn with ⟨k₀, hk₀, hpk₀, hmax⟩
      refine ⟨k₀, by omega, hpk₀, fun k hk hpk => ?_⟩
      by_cases hkeq : k = B + 1
      · subst hkeq; exact absurd hpk htop
      · exact hmax k (by omega) hpk

private theorem triggerR4_cy_ov_reverse {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (h : TriggerR4_CY_Ov X Y dstar) : TriggerR4_CY_Ov X.reverse Y.reverse dstar := by
  rcases h with ⟨hnoXX, hnoM, huniqL, huniqR, ⟨pY, ⟨hpY1, hpY2, hpY_fm, j_st, hj_st, hYj⟩, hpY_min⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨pY, ?_, ?_⟩⟩
  · intro ⟨p, hp⟩
    exact hnoXX ⟨p, (starXXShift_reverse_iff X).mp hp⟩
  · intro d hd0 hdM hcs
    have hcs' := (starCrossShift_reverse_iff X Y ((mX : Int) - mY - d)).mp
      (by
        have hrel : (mX : Int) - (mY : Int) - ((mX : Int) - (mY : Int) - d) = d := by omega
        rw [hrel]; exact hcs)
    exact hnoM ((mX : Int) - mY - d) (by omega) (by omega) hcs'
  · intro d₁ d₂ hd1 hd2 hc1 hc2
    have h1 := starCrossShift_reverse hc1
    have h2 := starCrossShift_reverse hc2
    rw [PWord.reverse_reverse, PWord.reverse_reverse] at h1 h2
    have heq := huniqR _ _ (by omega) (by omega) h1 h2
    omega
  · intro d₁ d₂ hd1 hd2 hc1 hc2
    have h1 := starCrossShift_reverse hc1
    have h2 := starCrossShift_reverse hc2
    rw [PWord.reverse_reverse, PWord.reverse_reverse] at h1 h2
    have heq := huniqL _ _ (by omega) (by omega) h1 h2
    omega
  · refine ⟨hpY1, hpY2, fullMatch1_reverse_tm hpY_fm, mY - 1 - (j_st + pY), by omega, ?_⟩
    dsimp [PWord.reverse]
    have h1 := hpY_fm j_st hj_st
    have hidx : (⟨mY - 1 - (mY - 1 - (j_st + pY)), by omega⟩ : Fin mY) =
        ⟨j_st + pY, hj_st⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, ← h1]
    exact hYj
  · intro p hp0 hp_lt hfm
    exact hpY_min p hp0 hp_lt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)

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
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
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
              · have hfmY := fullMatchCross_diff_region_makes_fmY hmy hlt hfc1 hfc2 hnsame
                exact hpY_min (d₂ - d₁).toNat (by omega) (by have := j.isLt; omega) hfmY
              · have hgt : d₂ < d₁ := by omega
                have hnsame' : ¬ SameRegion mX mY d₂ d₁ := fun h => hnsame (by
                  rcases h with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
                  · exact Or.inl ⟨a2, a1⟩
                  · exact Or.inr (Or.inl ⟨a3, a4, a1, a2⟩)
                  · exact Or.inr (Or.inr ⟨a2, a1⟩))
                have hfmY := fullMatchCross_diff_region_makes_fmY hmy hgt hfc2 hfc1 hnsame'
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

private theorem r4y_gap_reach_exists_cross {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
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
    {g : Fin mY} (hg1 : mY - pY ≤ g.val) (hg2 : g.val < pY)
    (hr : Reach2 X Y dstar (.inr g)) :
    ∃ (d : Int) (x : Fin mX), StarCrossShift X Y d ∧ (d < 0 ∨ (mX : Int) - mY < d) ∧
      (x.val : Int) = (g.val : Int) + d := by
  have hinv_r := r4y_reach2_inv hinv hmy hnoM huniqL huniqR hpY_pos hpY_le hpY_fm hpY_min hj_st hYj_st hmY' hnq_new hr
  rcases hinv_r.2.2 hg1 hg2 with ⟨x, d, hfc, hrel, _⟩
  rcases r4y_fmc_gap_is_star hmy hinv.hstarY hnoM hpY_fm hj_st hYj_st hfc hg1 hg2 hrel with ⟨hsc, hreg⟩
  exact ⟨d, x, hsc, hreg, hrel⟩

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

theorem r4y_blockPair {q : Nat} {c : Fin q} {a b : Sym q}
    (h1 : b ≠ .qmark ∧ a ≠ .qmark ∧ (b = a ∨ (b = .star ∧ a = .col c) ∨ (b = .col c ∧ a = .star))) :
    a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)) := by
  rcases h1 with ⟨hb, ha, heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨ha, hb, Or.inl heq.symm⟩
  · exact ⟨ha, hb, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨ha, hb, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem r4y_blockPair_eqL {q : Nat} {c : Fin q} {a a' b : Sym q}
    (heq : a = a')
    (h : a' ≠ .qmark ∧ b ≠ .qmark ∧ (a' = b ∨ (a' = .star ∧ b = .col c) ∨ (a' = .col c ∧ b = .star))) :
    a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)) := by
  rw [heq]; exact h

theorem r4y_blockPair_eqR {q : Nat} {c : Fin q} {a b b' : Sym q}
    (heq : b = b')
    (h : a ≠ .qmark ∧ b' ≠ .qmark ∧ (a = b' ∨ (a = .star ∧ b' = .col c) ∨ (a = .col c ∧ b' = .star))) :
    a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)) := by
  rw [heq]; exact h

private theorem r4y_blocks1_Y_gap_u {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY)
    (hgap_nostar : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y g ≠ .star)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hs_lt : s < pY) (hby : Blocks1 Y c s)
    {u : Nat} (hu : u + s < mY) (hg1 : mY - pY ≤ u) (hg2 : u < pY) (hus_ge : pY ≤ u + s)
    (huw : (Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, hu⟩ = .col c) ∨
           (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, hu⟩ = .star)) :
    Blocks2 X (r4Y' pY Y) c := by
  have hs0 : 0 < s := hby.1
  have hu_reach : Reach2 X Y dstar (.inr ⟨u, by omega⟩) := by
    apply hinv.hreach (.inr ⟨u, by omega⟩)
    rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
    · exact absurd hst (hgap_nostar ⟨u, by omega⟩ hg1 hg2)
    · dsimp [pairAt]
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl hcol
      · exact Or.inr (Or.inl hcol)
      · exact Or.inr (Or.inr (Or.inl hcol))
      · exact Or.inr (Or.inr (Or.inr hcol))
  rcases r4y_gap_reach_exists_cross hinv hmy hnoM huniqL huniqR hpY_pos hpY_le hpY_fm hpY_min hj_st hYj_st hmY' hnq_new hg1 hg2 hu_reach with
    ⟨d_u, x_w, hsc_du, _, hrel_u⟩
  have hx_w_lt : x_w.val < mX := x_w.isLt
  have hrel_u_int : (x_w.val : Int) = (u : Int) + d_u := by dsimp at hrel_u; exact hrel_u
  have hfc_du : FullMatchCross X Y d_u := hsc_du.1
  let delta' : Int := d_u + (pY : Int) - s
  refine Or.inr (Or.inr ⟨delta', ?_, x_w.val, hx_w_lt, u + s - pY, by omega, by dsimp [delta']; omega, ?_⟩)
  · intro i hi j hj hrel
    have hj'_lt : j + pY - s < mY := by omega
    have hrel' : (i : Int) - d_u = (j + pY - s : Nat) := by dsimp [delta'] at hrel; omega
    have h1 := hfc_du.2 i hi (j + pY - s) hj'_lt hrel'
    have h2 := hby.2.2.1 (j + pY - s) (by omega)
    have hidx : (⟨j + pY - s + s, by omega⟩ : Fin mY) = ⟨j + pY, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    have h3 := hpY_fm j (by omega)
    rw [← h1] at h2
    dsimp [r4Y']
    rw [h3]
    exact h2
  · have heqX : X ⟨x_w.val, hx_w_lt⟩ = Y ⟨u, by omega⟩ := hfc_du.2 x_w.val hx_w_lt u (by omega) (by omega)
    have heqY : r4Y' pY Y ⟨u + s - pY, by omega⟩ = Y ⟨u + s, hu⟩ := by
      dsimp [r4Y']
      have h := hpY_fm (u + s - pY) (by omega)
      have hidx : (⟨u + s - pY + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h; exact h
    rw [heqX, heqY]
    exact huw

private theorem r4y_blocks1_Y_reduce {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {s : Nat} (hby : Blocks1 Y c s) :
    Blocks2 X (r4Y' pY Y) c := by
  have hs0 : 0 < s := hby.1
  have hsmY : s < mY := hby.2.1
  have hgap_nostar : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y g ≠ .star :=
    r4y_gap_nostar hinv hmy hnoXX hnoM huniqL huniqR hpY_pos hpY_min hj_st hYj_st hmY'
  by_cases hs_ge : pY ≤ s
  · by_cases hseq : s = pY
    · exfalso
      subst hseq
      rcases hby.2.2.2 with ⟨u, hu, huw⟩
      have hfm := hpY_fm u hu
      rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hfm, h1] at h2; cases h2
      · rw [← hfm, h1] at h2; cases h2
    · refine Or.inr (Or.inl ⟨s - pY, by omega, by omega, fun j hj => ?_, ?_⟩)
      · dsimp [r4Y']
        have h1 := hby.2.2.1 j (by omega)
        have h2 := hpY_fm (j + (s - pY)) (by omega)
        have hidx : (⟨j + (s - pY) + pY, by omega⟩ : Fin mY) = ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact h1
      · rcases hby.2.2.2 with ⟨u, hu, huw⟩
        refine ⟨u, by omega, ?_⟩
        dsimp [r4Y']
        have h2 := hpY_fm (u + (s - pY)) (by omega)
        have hidx : (⟨u + (s - pY) + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h2; rw [h2]; exact huw
  · have hs_lt : s < pY := by omega
    by_cases hpre : ∃ (u : Nat) (hu : u + s < mY - pY),
        ((Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, by omega⟩ = .col c) ∨
         (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, by omega⟩ = .star))
    · rcases hpre with ⟨u, hu, huw⟩
      exact Or.inr (Or.inl ⟨s, hs0, by omega, fun j hj => hby.2.2.1 j (by omega), u, hu, huw⟩)
    · by_cases hsuf : ∃ (u : Nat) (hu1 : pY ≤ u) (hu2 : u + s < mY),
          ((Y ⟨u, by omega⟩ = .star ∧ Y ⟨u + s, hu2⟩ = .col c) ∨
           (Y ⟨u, by omega⟩ = .col c ∧ Y ⟨u + s, hu2⟩ = .star))
      · rcases hsuf with ⟨u, hu1, hu2, huw⟩
        have hmYp_pos : s < mY - pY := by omega
        refine Or.inr (Or.inl ⟨s, hs0, hmYp_pos, fun j hj => ?_, u - pY, by omega, ?_⟩)
        · dsimp [r4Y']
          have h1 := hpY_fm j (by omega)
          have h2 := hpY_fm (j + s) (by omega)
          rw [h1, h2]
          have hidx : (⟨j + s + pY, by omega⟩ : Fin mY) = ⟨j + pY + s, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hby.2.2.1 (j + pY) (by omega)
        · dsimp [r4Y']
          have h1 := hpY_fm (u - pY) (by omega)
          have h2 := hpY_fm (u - pY + s) (by omega)
          have hidx1 : (⟨u - pY + pY, by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨u - pY + s + pY, by omega⟩ : Fin mY) = ⟨u + s, hu2⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at h1; rw [hidx2] at h2; rw [h1, h2]; exact huw
      · rcases hby.2.2.2 with ⟨u, hu, huw⟩
        have h_no_both_gap : ¬ (u + s < pY ∧ mY - pY ≤ u) := by
          intro ⟨hus_lt, hu_ge⟩
          rcases huw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hgap_nostar ⟨u, by omega⟩ (by dsimp; omega) (by dsimp; omega) h1
          · exact hgap_nostar ⟨u + s, hu⟩ (by dsimp; omega) (by dsimp; omega) h2
        by_cases hg_u : mY - pY ≤ u ∧ u < pY
        · have hus_ge : pY ≤ u + s := Classical.byContradiction fun hlt => h_no_both_gap ⟨by omega, hg_u.1⟩
          exact r4y_blocks1_Y_gap_u hinv hmy hnoM hpY_le hpY_fm hpY_min hj_st hYj_st hmY' hnq_new
            huniqL huniqR hpY_pos hgap_nostar hc hs_lt hby hu hg_u.1 hg_u.2 hus_ge huw
        · have hu_lt : u < mY - pY := Classical.byContradiction fun hge => by
            by_cases h2 : pY ≤ u
            · exact hsuf ⟨u, h2, hu, huw⟩
            · exact hg_u ⟨by omega, by omega⟩
          have hg_us_1 : mY - pY ≤ u + s := Classical.byContradiction fun h1 => hpre ⟨u, by omega, huw⟩
          by_cases hus_pY : pY ≤ u + s
          · refine Or.inr (Or.inl ⟨pY - s, by omega, by omega, fun j hj => ?_, u + s - pY, by omega, ?_⟩)
            · dsimp [r4Y']
              have h1 := hpY_fm j (by omega)
              have h2 := hby.2.2.1 (j + (pY - s)) (by omega)
              have hidx : (⟨j + (pY - s) + s, by omega⟩ : Fin mY) = ⟨j + pY, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; rw [h1]
              exact r4y_blockPair h2
            · dsimp [r4Y']
              have h1 := hpY_fm (u + s - pY) (by omega)
              have hidx1 : (⟨u + s - pY + pY, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨u + s - pY + (pY - s), by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1] at h1; rw [h1, hidx2]
              rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inr ⟨h2', h1'⟩
              · exact Or.inl ⟨h2', h1'⟩
          · have hg_us : mY - pY ≤ u + s ∧ u + s < pY := ⟨hg_us_1, by omega⟩
            have huR_us_ge : pY ≤ (mY - 1 - (u + s)) + s := by omega
            have hinvR := rectTwoSidedInv_reverse hinv
            have hnoXXR : ¬ ∃ p : Nat, StarXXShift X.reverse dstar p := fun ⟨p, hp⟩ =>
              hnoXX ⟨p, (starXXShift_reverse_iff X).mp hp⟩
            have hpY_fm_R : FullMatch1 Y.reverse pY := fullMatch1_reverse_tm hpY_fm
            have hpY_min_R : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
              hpY_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
            have htrigR := triggerR4_cy_ov_reverse ⟨hnoXX, hnoM, huniqL, huniqR,
              ⟨pY, ⟨by omega, by omega, hpY_fm, j_st, hj_st, hYj_st⟩, hpY_min⟩⟩
            rcases htrigR with ⟨_, hnoMR, huniqLR, huniqRR, _⟩
            have hj_st_R : (mY - 1 - (j_st + pY)) + pY < mY := by omega
            have hYj_st_R : Y.reverse ⟨mY - 1 - (j_st + pY), by omega⟩ = .star := by
              dsimp [PWord.reverse]
              have h1 := hpY_fm j_st hj_st
              have hidx : (⟨mY - 1 - (mY - 1 - (j_st + pY)), by omega⟩ : Fin mY) =
                  ⟨j_st + pY, hj_st⟩ := Fin.ext (by dsimp; omega)
              rw [hidx, ← h1]; exact hYj_st
            have hnqR : ∀ v : VSlot mX (mY - pY), pairAt X.reverse (r4Y' pY Y.reverse) v ≠ .qmark := by
              intro v
              cases v with
              | inl i => exact hinvR.hnq (.inl i)
              | inr j => exact hinvR.hnq (.inr ⟨j.val, by have := j.isLt; omega⟩)
            have hgapR : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y.reverse g ≠ .star :=
              r4y_gap_nostar hinvR hmy hnoXXR hnoMR huniqLR huniqRR hpY_pos hpY_min_R hj_st_R hYj_st_R hmY'
            have hbyR : Blocks1 Y.reverse c s := blocks1_reverse hby
            let uR : Nat := mY - 1 - (u + s)
            have huR : uR + s < mY := by dsimp [uR]; omega
            have huR1 : mY - pY ≤ uR := by dsimp [uR]; omega
            have huR2 : uR < pY := by dsimp [uR]; omega
            have huwR : (Y.reverse ⟨uR, by omega⟩ = .star ∧ Y.reverse ⟨uR + s, huR⟩ = .col c) ∨
                (Y.reverse ⟨uR, by omega⟩ = .col c ∧ Y.reverse ⟨uR + s, huR⟩ = .star) := by
              dsimp [PWord.reverse, uR]
              have hidx1 : (⟨mY - 1 - (mY - 1 - (u + s)), by omega⟩ : Fin mY) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨mY - 1 - (mY - 1 - (u + s) + s), by omega⟩ : Fin mY) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1, hidx2]
              rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
            have hb2R := r4y_blocks1_Y_gap_u hinvR hmy hnoMR hpY_le hpY_fm_R hpY_min_R hj_st_R hYj_st_R hmY' hnqR
              huniqLR huniqRR hpY_pos hgapR hc hs_lt hbyR huR huR1 huR2 huR_us_ge huwR
            have hb2 := blocks2_reverse hb2R
            rw [PWord.reverse_reverse, ← r4Y'_reverse hpY_le hpY_fm, PWord.reverse_reverse] at hb2
            exact hb2

private theorem r4y_star_in_X_hits_R {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    {dL : Int} (hdL_lt : dL < 0) (hsc_dL : StarCrossShift X Y dL)
    {x : Fin mX} (hx_st : X x = .star) (hx_missL : (mY : Int) ≤ (x.val : Int) - dL)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star) :
    ∃ (dR : Int) (jR : Fin mY), (mX : Int) - mY < dR ∧ StarCrossShift X Y dR ∧
      (x.val : Int) = (jR.val : Int) + dR ∧ Y jR = .star := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hwalk : ∀ {u : VSlot mX mY}, StarConn X Y (.inl x) u →
      u = .inl x ∨ ∃ (dR : Int) (jR : Fin mY), (mX : Int) - mY < dR ∧ StarCrossShift X Y dR ∧
        (x.val : Int) = (jR.val : Int) + dR ∧ Y jR = .star := by
    intro u hsc
    induction hsc with
    | refl _ => exact Or.inl rfl
    | @step a b hca hedge hwb ih =>
      rcases ih with rfl | hdone
      · rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hib, hpair⟩ |
            ⟨j₁, j₂, p, hp0, hfm, _, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hi1 := Sum.inl.inj h1; subst hi1
            exact absurd hx_st (fun h => r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib h)
          · have hi2 := Sum.inl.inj h1; subst hi2
            exact absurd hwb (fun h => r4_no_xx_star hminX hinv.hstarX hnoXX hp0 hfm hib h)
        · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
        · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hi := Sum.inl.inj h1; subst hi
            have hsc_d : StarCrossShift X Y d := ⟨hfc, x, j, by omega, hx_st, hwb⟩
            by_cases hL : d < 0
            · have hd_eq := huniqL d dL hL hdL_lt hsc_d hsc_dL
              have := j.isLt; omega
            · by_cases hM : d ≤ (mX : Int) - mY
              · exact absurd hsc_d (hnoM d (by omega) hM)
              · exact Or.inr ⟨d, j, by omega, hsc_d, by omega, hwb⟩
          · exact absurd h1 (by simp)
      · exact Or.inr hdone
  rcases hwalk (hinv.hsconn (.inl x) (.inr ⟨j_st, by omega⟩) hx_st hYj_st) with hcon | hdone
  · exact absurd hcon (by simp)
  · exact hdone

theorem r4y_mod_orbit_false {mY pY q : Nat} {Y : PWord mY q}
    (_hpY_pos : 0 < pY) (hpY_le : pY ≤ mY)
    (y j0 s : Nat) (hy_lt : y < pY) (hy_ge : mY - pY ≤ y)
    (hs_pos : 0 < s) (hs_lt : s < pY) (hj0_rel : j0 + (pY - s) = y)
    (hj0_lt : j0 < mY - pY) (hj0_st : Y ⟨j0, by omega⟩ = .star)
    (hstep : ∀ j : Nat, (hj : j < mY - pY) → Y ⟨j, by omega⟩ = .star →
      ∃ hk : (j + s) % pY < mY - pY, Y ⟨(j + s) % pY, by omega⟩ = .star) :
    False := by
  have horb : ∀ n : Nat,
      ∃ hn : (j0 + n * s) % pY < mY - pY, Y ⟨(j0 + n * s) % pY, by omega⟩ = .star := by
    intro n
    induction n with
    | zero =>
      have hmod : (j0 + 0 * s) % pY = j0 := by simp [Nat.mod_eq_of_lt (by omega : j0 < pY)]
      refine ⟨by omega, ?_⟩
      have hidx : (⟨(j0 + 0 * s) % pY, by omega⟩ : Fin mY) = ⟨j0, by omega⟩ := Fin.ext hmod
      rw [hidx]; exact hj0_st
    | succ n ih =>
      rcases ih with ⟨ihn_lt, ihn_st⟩
      rcases hstep ((j0 + n * s) % pY) ihn_lt ihn_st with ⟨hs_mod, hs_st⟩
      have hmod : (j0 + (n + 1) * s) % pY = ((j0 + n * s) % pY + s) % pY := by
        have hmul : (n + 1) * s = n * s + s := Nat.succ_mul n s
        rw [hmul, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hs_lt]
      refine ⟨by rw [hmod]; exact hs_mod, ?_⟩
      have hidx : (⟨(j0 + (n + 1) * s) % pY, by omega⟩ : Fin mY) =
          ⟨((j0 + n * s) % pY + s) % pY, by omega⟩ := Fin.ext hmod
      rw [hidx]; exact hs_st
  rcases horb (pY - 1) with ⟨hlast_lt, _⟩
  have hps : pY * s = pY * (s - 1) + pY := by
    cases s with
    | zero => omega
    | succ s' => simp [Nat.mul_succ]
  have hmul : j0 + (pY - 1) * s = y + pY * (s - 1) := by
    have hsub : (pY - 1) * s = pY * s - 1 * s := Nat.sub_mul pY 1 s
    have hs1 : 1 * s = s := Nat.one_mul s
    omega
  have hmod_y : (j0 + (pY - 1) * s) % pY = y := by
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy_lt]
  rw [hmod_y] at hlast_lt
  omega

private theorem r4y_blocksCross_onlyGap_L_gt {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hgap_nostar : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y g ≠ .star)
    {delta : Int} (hdel_M : delta ≤ (mX : Int) - mY) (hbc : BlocksCross X Y c delta)
    (honly : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
      ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
       (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
      mY - pY ≤ y' ∧ y' < pY)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hg1 : mY - pY ≤ y) (hg2 : y < pY)
    (hx_st : X ⟨x, hx⟩ = .star) (hy_col : Y ⟨y, hy⟩ = .col c)
    {dL : Int} (hdL_lt : dL < 0) (hsc_dL : StarCrossShift X Y dL)
    (hy_dL_0 : 0 ≤ (y : Int) + dL) (hy_dL_mX : (y : Int) + dL < mX) (hd_lt : dL < delta) :
    Blocks2 X (r4Y' pY Y) c := by
  have hfc_dL : FullMatchCross X Y dL := hsc_dL.1
  let y_L : Nat := ((y : Int) + dL).toNat
  have hy_L_lt : y_L < mX := by dsimp [y_L]; omega
  have hX_yL : X ⟨y_L, hy_L_lt⟩ = .col c :=
    (hfc_dL.2 y_L hy_L_lt y hy (by dsimp [y_L]; omega)).trans hy_col
  by_cases hx_L : (x : Int) - dL < mY
  · let x_L : Nat := ((x : Int) - dL).toNat
    have hx_L_rel : (x_L : Int) = (x : Int) - dL := by dsimp [x_L]; omega
    have hx_L_ge : pY ≤ x_L := Classical.byContradiction fun hlt => by
      have hY_xL : Y ⟨x_L, by omega⟩ = .star :=
        (hfc_dL.2 x hx x_L (by omega) (by omega)).symm.trans hx_st
      by_cases hg : mY - pY ≤ x_L
      · exact hgap_nostar ⟨x_L, by omega⟩ (by dsimp; omega) (by dsimp; omega) hY_xL
      · omega
    let delta' : Int := (pY : Int) + 2 * dL - delta
    refine Or.inr (Or.inr ⟨delta', ?_, y_L, hy_L_lt, x_L - pY, by omega,
      by dsimp [delta', y_L]; omega, Or.inr ⟨hX_yL, ?_⟩⟩)
    · intro i hi j hj hrel'
      have hj_pY_lt : j + pY < mY := by omega
      let ji : Nat := ((i : Int) - dL).toNat
      have hji_lt : ji < mY := by dsimp [ji, delta'] at hrel' ⊢; omega
      have h1 := hfc_dL.2 i hi ji hji_lt (by dsimp [ji]; omega)
      let xi' : Nat := ((ji : Int) + delta).toNat
      have hxi'_lt : xi' < mX := by dsimp [xi', ji, delta'] at hrel' ⊢; omega
      have h2 := hbc.1 xi' hxi'_lt ji hji_lt (by dsimp [xi']; omega)
      have h3 := hfc_dL.2 xi' hxi'_lt (j + pY) hj_pY_lt (by dsimp [xi', ji, delta'] at hrel' ⊢; omega)
      have h4 := hpY_fm j (by omega)
      dsimp [r4Y']
      rw [h1, h4, ← h3]
      exact r4y_blockPair h2
    · dsimp [r4Y']
      have h1 := hpY_fm (x_L - pY) (by omega)
      have hidx : (⟨x_L - pY + pY, by omega⟩ : Fin mY) = ⟨x_L, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      have h2 := hfc_dL.2 x hx x_L (by omega) (by omega)
      rw [h1, ← h2]; exact hx_st
  · have hx_missL : (mY : Int) ≤ (x : Int) - dL := by omega
    rcases r4y_star_in_X_hits_R hinv hnoXX hnoM huniqL hdL_lt hsc_dL hx_st hx_missL hj_st hYj_st with
      ⟨dR, jR, hdR_M, hsc_dR, hrelR, hjR_st⟩
    have hfc_dR : FullMatchCross X Y dR := hsc_dR.1
    by_cases hy_R : (y : Int) + dR < mX
    · let y_R : Nat := ((y : Int) + dR).toNat
      have hy_R_lt : y_R < mX := by dsimp [y_R]; omega
      have hX_yR : X ⟨y_R, hy_R_lt⟩ = .col c :=
        (hfc_dR.2 y_R hy_R_lt y hy (by dsimp [y_R]; omega)).trans hy_col
      by_cases hdel0 : delta < 0
      · let s : Nat := (dR - delta).toNat
        refine Or.inl ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun u hu => ?_, ?_⟩
        · let ju : Nat := ((u : Int) + s - dR).toNat
          have hju_lt : ju < mY := by dsimp [ju, s] at hu ⊢; omega
          have h1 := hbc.1 u (by omega) ju hju_lt (by dsimp [ju, s]; omega)
          have h2 := hfc_dR.2 (u + s) hu ju hju_lt (by dsimp [ju, s]; omega)
          exact r4y_blockPair_eqR h2 h1
        · refine ⟨x, by dsimp [s]; omega, Or.inl ⟨hx_st, ?_⟩⟩
          have hidx : (⟨x + s, by dsimp [s]; omega⟩ : Fin mX) = ⟨y_R, hy_R_lt⟩ := Fin.ext (by dsimp [y_R, s]; omega)
          rw [hidx]; exact hX_yR
      · dsimp at hrelR
        have hjR_val : jR.val < mY := jR.isLt
        have hjR_lt : jR.val < mY - pY := Classical.byContradiction fun hge => by
          have h1 : jR.val < pY := by omega
          exact hgap_nostar jR (by omega) h1 hjR_st
        let delta' : Int := 2 * dR - delta
        refine Or.inr (Or.inr ⟨delta', ?_, y_R, hy_R_lt, jR.val, hjR_lt,
          by dsimp [delta', y_R]; omega, Or.inr ⟨hX_yR, hjR_st⟩⟩)
        intro i hi j hj hrel'
        let ji : Nat := ((i : Int) - dR).toNat
        have hji_lt : ji < mY := by dsimp [ji, delta'] at hrel' ⊢; omega
        have h1 := hfc_dR.2 i hi ji hji_lt (by dsimp [ji]; omega)
        let xi' : Nat := ((ji : Int) + delta).toNat
        have hxi'_lt : xi' < mX := by dsimp [xi', ji, delta'] at hrel' ⊢; omega
        have h2 := hbc.1 xi' hxi'_lt ji hji_lt (by dsimp [xi']; omega)
        have h3 := hfc_dR.2 xi' hxi'_lt j (by omega) (by dsimp [xi', ji, delta'] at hrel' ⊢; omega)
        dsimp [r4Y']
        rw [h1, ← h3]
        exact r4y_blockPair h2
    · exfalso
      dsimp at hrelR
      have hmY'_pos : 0 < mY - pY := by omega
      let P : Nat → Prop := fun j => ∃ _ : j < mY - pY, Y ⟨j, by omega⟩ = .star
      have hj_ex : P j_st := ⟨by omega, hYj_st⟩
      rcases r4y_exists_max_nat_le P (mY - pY - 1) j_st (by omega) hj_ex with ⟨jm, hjm_le, ⟨hjm_lt, hYjm_st⟩, hmax⟩
      have hpd : 0 ≤ (pY : Int) + delta := by omega
      let xR : Nat := ((jm + pY : Int) + delta).toNat
      have hxR_rel : (xR : Int) = (jm + pY : Int) + delta := by dsimp [xR]; omega
      have hxR_lt : xR < mX := by dsimp [xR]; omega
      have hY_jmpY : Y ⟨jm + pY, by omega⟩ = .star := (hpY_fm jm (by omega)).symm.trans hYjm_st
      have hX_xR : X ⟨xR, hxR_lt⟩ = .star := by
        have hb_pt := (hbc.1 xR hxR_lt (jm + pY) (by omega) (by omega)).2.2
        rw [hY_jmpY] at hb_pt
        rcases hb_pt with heq | ⟨hst, _⟩ | ⟨hcol, _⟩
        · exact heq
        · exact hst
        · exfalso
          have hbad := honly xR hxR_lt (jm + pY) (by omega) (by omega) (Or.inr ⟨hcol, hY_jmpY⟩)
          omega
      have hjR_lt : jR.val < mY := jR.isLt
      let j2 : Nat := ((xR : Int) - dR).toNat
      have hj2_lt : j2 < mY := by dsimp [j2]; omega
      have hY_j2 : Y ⟨j2, hj2_lt⟩ = .star :=
        (hfc_dR.2 xR hxR_lt j2 hj2_lt (by dsimp [j2]; omega)).symm.trans hX_xR
      have hj2_gt : jm < j2 := by dsimp [j2]; omega
      have hj2_pY : j2 < pY := by dsimp [j2]; omega
      by_cases hj2_gap : mY - pY ≤ j2
      · exact hgap_nostar ⟨j2, hj2_lt⟩ hj2_gap hj2_pY hY_j2
      · have hle := hmax j2 (by omega) ⟨by omega, hY_j2⟩
        omega

private theorem r4y_blocksCross_onlyGap_L {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (_huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (_hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (_hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hgap_nostar : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y g ≠ .star)
    {delta : Int} (hbc : BlocksCross X Y c delta)
    (honly : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
      ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
       (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
      mY - pY ≤ y' ∧ y' < pY)
    {x y : Nat} (hx : x < mX) (hy : y < mY) (hrel : (x : Int) - delta = y)
    (hg1 : mY - pY ≤ y) (hg2 : y < pY)
    (hx_st : X ⟨x, hx⟩ = .star) (hy_col : Y ⟨y, hy⟩ = .col c)
    {dL : Int} (hdL_lt : dL < 0) (hsc_dL : StarCrossShift X Y dL)
    (hy_dL_0 : 0 ≤ (y : Int) + dL) (hy_dL_mX : (y : Int) + dL < mX) :
    Blocks2 X (r4Y' pY Y) c := by
  have hfc_dL : FullMatchCross X Y dL := hsc_dL.1
  let y_L : Nat := ((y : Int) + dL).toNat
  have hy_L_lt : y_L < mX := by dsimp [y_L]; omega
  have hX_yL : X ⟨y_L, hy_L_lt⟩ = .col c :=
    (hfc_dL.2 y_L hy_L_lt y hy (by dsimp [y_L]; omega)).trans hy_col
  by_cases hdel_R : (mX : Int) - mY < delta
  · let s : Nat := (delta - dL).toNat
    refine Or.inl ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun u hu => ?_, ?_⟩
    · let j : Nat := ((u : Int) - dL).toNat
      have hj_lt : j < mY := by dsimp [j, s] at hu ⊢; omega
      have h1 := hfc_dL.2 u (by omega) j hj_lt (by dsimp [j]; omega)
      have h2 := hbc.1 (u + s) hu j hj_lt (by dsimp [j, s]; omega)
      exact r4y_blockPair_eqL h1 (r4y_blockPair h2)
    · refine ⟨y_L, by dsimp [y_L, s]; omega, Or.inr ⟨hX_yL, ?_⟩⟩
      have hidx : (⟨y_L + s, by dsimp [y_L, s]; omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp [y_L, s]; omega)
      rw [hidx]; exact hx_st
  · have hdel_M : delta ≤ (mX : Int) - mY := by omega
    by_cases hd_eq : delta = dL
    · exfalso
      have heq := hfc_dL.2 x hx y hy (by omega)
      rw [hx_st, hy_col] at heq; cases heq
    · by_cases hd_lt : delta < dL
      · exfalso
        let a : Nat := (dL - delta).toNat
        have ha_int : (a : Int) = dL - delta := by dsimp [a]; omega
        have ha_pos : 0 < a := by dsimp [a]; omega
        have ha_lt : a < pY := by dsimp [a]; omega
        let s : Nat := pY - a
        have hs_pos : 0 < s := by dsimp [s]; omega
        have hs_lt : s < pY := by dsimp [s]; omega
        let j0 : Nat := ((x : Int) - dL).toNat
        have hj0_int : (j0 : Int) = (x : Int) - dL := by dsimp [j0]; omega
        have hj0_rel : j0 + (pY - s) = y := by dsimp [s]; omega
        have hj0_lt : j0 < mY - pY := Classical.byContradiction fun hge => by
          have hj0_st : Y ⟨j0, by omega⟩ = .star :=
            (hfc_dL.2 x hx j0 (by omega) (by omega)).symm.trans hx_st
          exact hgap_nostar ⟨j0, by omega⟩ (by dsimp; omega) (by dsimp; omega) hj0_st
        have hj0_st : Y ⟨j0, by omega⟩ = .star :=
          (hfc_dL.2 x hx j0 (by omega) (by omega)).symm.trans hx_st
        refine r4y_mod_orbit_false hpY_pos hpY_le y j0 s hg2 hg1 hs_pos hs_lt
          hj0_rel hj0_lt hj0_st (fun j hj hYj => ?_)
        have hY_jpY : Y ⟨j + pY, by omega⟩ = .star := (hpY_fm j (by omega)).symm.trans hYj
        have hpd : 0 ≤ (pY : Int) + delta := by omega
        let x' : Nat := ((j + pY : Int) + delta).toNat
        have hx'_0 : 0 ≤ (j + pY : Int) + delta := by omega
        have hx'_int : (x' : Int) = (j + pY : Int) + delta := by dsimp [x']; omega
        have hx'_lt : x' < mX := by omega
        have hX_x' : X ⟨x', hx'_lt⟩ = .star := by
          have hb_pt := (hbc.1 x' hx'_lt (j + pY) (by omega) (by omega)).2.2
          rw [hY_jpY] at hb_pt
          rcases hb_pt with heq | ⟨hst, _⟩ | ⟨hcol, _⟩
          · exact heq
          · exact hst
          · exfalso
            have hbad := honly x' hx'_lt (j + pY) (by omega) (by omega) (Or.inr ⟨hcol, hY_jpY⟩)
            omega
        let j' : Nat := ((x' : Int) - dL).toNat
        have hj'_int : (j' : Int) = (x' : Int) - dL := by dsimp [j']; omega
        have hj'_lt : j' < mY := by omega
        have hY_j' : Y ⟨j', hj'_lt⟩ = .star :=
          (hfc_dL.2 x' hx'_lt j' hj'_lt (by omega)).symm.trans hX_x'
        by_cases hj'_pY : j' < pY
        · have hj'_mod : (j + s) % pY = j' := by
            have hsum : j + s = j' := by dsimp [s]; omega
            rw [hsum, Nat.mod_eq_of_lt hj'_pY]
          refine ⟨by rw [hj'_mod]; exact Classical.byContradiction fun hge => hgap_nostar ⟨j', hj'_lt⟩ (by dsimp; omega) hj'_pY hY_j', ?_⟩
          have hidx : (⟨(j + s) % pY, by omega⟩ : Fin mY) = ⟨j', hj'_lt⟩ := Fin.ext hj'_mod
          rw [hidx]; exact hY_j'
        · have hsub_lt : j' - pY < mY - pY := by omega
          have hj'_mod : (j + s) % pY = j' - pY := by
            have hsum : j + s = (j' - pY) + pY * 1 := by dsimp [s]; omega
            rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          refine ⟨by rw [hj'_mod]; exact hsub_lt, ?_⟩
          have hidx : (⟨(j + s) % pY, by omega⟩ : Fin mY) = ⟨j' - pY, by omega⟩ := Fin.ext hj'_mod
          rw [hidx]
          have h1 := hpY_fm (j' - pY) (by omega)
          have hidx2 : (⟨j' - pY + pY, by omega⟩ : Fin mY) = ⟨j', hj'_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hidx2] at h1; exact h1.trans hY_j'
      · exact r4y_blocksCross_onlyGap_L_gt hinv hnoXX hnoM huniqL hpY_pos hpY_le hpY_fm hj_st hYj_st
          hgap_nostar hdel_M hbc honly hx hy hrel hg1 hg2 hx_st hy_col hdL_lt hsc_dL hy_dL_0 hy_dL_mX (by omega)

private theorem r4y_blocksCross_reduce {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 X (r4Y' pY Y) c := by
  have hgap_nostar : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y g ≠ .star :=
    r4y_gap_nostar hinv hmy hnoXX hnoM huniqL huniqR hpY_pos hpY_min hj_st hYj_st hmY'
  by_cases hpre : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY - pY), (x : Int) - delta = y ∧
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, by omega⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, by omega⟩ = .star))
  · rcases hpre with ⟨x, hx, y, hy, hrel, hw⟩
    refine Or.inr (Or.inr ⟨delta, fun x' hx' y' hy' hrel' => hbc.1 x' hx' y' (by omega) hrel',
      x, hx, y, hy, hrel, hw⟩)
  · by_cases hsuf : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy1 : pY ≤ y) (hy2 : y < mY), (x : Int) - delta = y ∧
        ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy2⟩ = .col c) ∨
         (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy2⟩ = .star))
    · rcases hsuf with ⟨x, hx, y, hy1, hy2, hrel, hw⟩
      refine Or.inr (Or.inr ⟨delta + (pY : Int), fun x' hx' y' hy' hrel' => ?_,
        x, hx, y - pY, by omega, by omega, ?_⟩)
      · have h1 := hbc.1 x' hx' (y' + pY) (by omega) (by omega)
        dsimp [r4Y']; rw [hpY_fm y' (by omega)]; exact h1
      · dsimp [r4Y']
        have h1 := hpY_fm (y - pY) (by omega)
        have hidx : (⟨y - pY + pY, by omega⟩ : Fin mY) = ⟨y, hy2⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h1; rw [h1]; exact hw
    · have honly : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - delta = y' →
          ((X ⟨x', by omega⟩ = .star ∧ Y ⟨y', by omega⟩ = .col c) ∨
           (X ⟨x', by omega⟩ = .col c ∧ Y ⟨y', by omega⟩ = .star)) →
          mY - pY ≤ y' ∧ y' < pY := by
        intro x' hx' y' hy' hrel' hw'
        by_cases h1 : y' < mY - pY
        · exfalso; exact hpre ⟨x', hx', y', h1, hrel', hw'⟩
        · by_cases h2 : pY ≤ y'
          · exfalso; exact hsuf ⟨x', hx', y', h2, hy', hrel', hw'⟩
          · omega
      rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
      rcases honly x hx y hy hrel hw with ⟨hg1, hg2⟩
      have hx_st : X ⟨x, hx⟩ = .star := by
        rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd h2 (hgap_nostar ⟨y, hy⟩ hg1 hg2)
      have hy_col : Y ⟨y, hy⟩ = .col c := by
        rcases hw with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd h2 (hgap_nostar ⟨y, hy⟩ hg1 hg2)
      have hy_reach : Reach2 X Y dstar (.inr ⟨y, hy⟩) := by
        apply hinv.hreach (.inr ⟨y, hy⟩)
        dsimp [pairAt]
        rcases hc with rfl | rfl | rfl | rfl
        · exact Or.inl hy_col
        · exact Or.inr (Or.inl hy_col)
        · exact Or.inr (Or.inr (Or.inl hy_col))
        · exact Or.inr (Or.inr (Or.inr hy_col))
      rcases r4y_gap_reach_exists_cross hinv hmy hnoM huniqL huniqR hpY_pos hpY_le hpY_fm hpY_min hj_st hYj_st hmY' hnq_new hg1 hg2 hy_reach with
        ⟨d_y, x_y, hsc_dy, hreg_dy, hrel_y⟩
      rcases hreg_dy with hdL_lt | hdR_gt
      · have hrel_y_int : (x_y.val : Int) = (y : Int) + d_y := hrel_y
        have hy_dL_0 : 0 ≤ (y : Int) + d_y := by have := x_y.isLt; omega
        have hy_dL_mX : (y : Int) + d_y < mX := by have := x_y.isLt; omega
        exact r4y_blocksCross_onlyGap_L hinv hmy hnoXX hnoM huniqL huniqR hpY_pos hpY_le hpY_fm hpY_min hj_st hYj_st hmY'
          hgap_nostar hbc honly hx hy hrel hg1 hg2 hx_st hy_col hdL_lt hsc_dy hy_dL_0 hy_dL_mX
      · have hinvR := rectTwoSidedInv_reverse hinv
        have hnoXXR : ¬ ∃ p : Nat, StarXXShift X.reverse dstar p := fun ⟨p, hp⟩ =>
          hnoXX ⟨p, (starXXShift_reverse_iff X).mp hp⟩
        have htrigR := triggerR4_cy_ov_reverse ⟨hnoXX, hnoM, huniqL, huniqR,
          ⟨pY, ⟨by omega, by omega, hpY_fm, j_st, hj_st, hYj_st⟩, hpY_min⟩⟩
        rcases htrigR with ⟨_, hnoMR, huniqLR, huniqRR, _⟩
        have hpY_fm_R : FullMatch1 Y.reverse pY := fullMatch1_reverse_tm hpY_fm
        have hpY_min_R : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
          hpY_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
        have hj_st_R : (mY - 1 - (j_st + pY)) + pY < mY := by omega
        have hYj_st_R : Y.reverse ⟨mY - 1 - (j_st + pY), by omega⟩ = .star := by
          dsimp [PWord.reverse]
          have h1 := hpY_fm j_st hj_st
          have hidx : (⟨mY - 1 - (mY - 1 - (j_st + pY)), by omega⟩ : Fin mY) =
              ⟨j_st + pY, hj_st⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, ← h1]; exact hYj_st
        have hgapR : ∀ g : Fin mY, mY - pY ≤ g.val → g.val < pY → Y.reverse g ≠ .star :=
          r4y_gap_nostar hinvR hmy hnoXXR hnoMR huniqLR huniqRR hpY_pos hpY_min_R hj_st_R hYj_st_R hmY'
        let deltaR : Int := (mX : Int) - mY - delta
        have hbcR : BlocksCross X.reverse Y.reverse c deltaR := blocksCross_reverse hbc
        have honlyR : ∀ (x' : Nat) (_ : x' < mX) (y' : Nat) (_ : y' < mY), (x' : Int) - deltaR = y' →
            ((X.reverse ⟨x', by omega⟩ = .star ∧ Y.reverse ⟨y', by omega⟩ = .col c) ∨
             (X.reverse ⟨x', by omega⟩ = .col c ∧ Y.reverse ⟨y', by omega⟩ = .star)) →
            mY - pY ≤ y' ∧ y' < pY := by
          intro x' hx' y' hy' hrel' hw'
          have h := honly (mX - 1 - x') (by omega) (mY - 1 - y') (by omega) (by dsimp [deltaR] at hrel'; omega) hw'
          omega
        let xR : Nat := mX - 1 - x
        let yR : Nat := mY - 1 - y
        have hxR_st : X.reverse ⟨xR, by omega⟩ = .star := by
          dsimp [PWord.reverse, xR]
          have hidx : (⟨mX - 1 - (mX - 1 - x), by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hx_st
        have hyR_col : Y.reverse ⟨yR, by omega⟩ = .col c := by
          dsimp [PWord.reverse, yR]
          have hidx : (⟨mY - 1 - (mY - 1 - y), by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hy_col
        let dLR : Int := (mX : Int) - mY - d_y
        have hsc_dLR : StarCrossShift X.reverse Y.reverse dLR := starCrossShift_reverse hsc_dy
        have hrel_y_int : (x_y.val : Int) = (y : Int) + d_y := hrel_y
        have hyR_dLR_0 : 0 ≤ (yR : Int) + dLR := by dsimp [yR, dLR]; have := x_y.isLt; omega
        have hyR_dLR_mX : (yR : Int) + dLR < mX := by dsimp [yR, dLR]; have := x_y.isLt; omega
        have hb2R := r4y_blocksCross_onlyGap_L hinvR hmy hnoXXR hnoMR huniqLR huniqRR hpY_pos hpY_le hpY_fm_R hpY_min_R
          hj_st_R hYj_st_R hmY' hgapR hbcR honlyR (x := xR) (y := yR) (by dsimp [xR]; omega) (by dsimp [yR]; omega)
          (by dsimp [xR, yR, deltaR]; omega) (by dsimp [yR]; omega) (by dsimp [yR]; omega) hxR_st hyR_col
          (by dsimp [dLR]; omega) hsc_dLR hyR_dLR_0 hyR_dLR_mX
        have hb2 := blocks2_reverse hb2R
        rw [PWord.reverse_reverse, ← r4Y'_reverse hpY_le hpY_fm, PWord.reverse_reverse] at hb2
        exact hb2

private theorem r4y_blocks_reduce {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoM : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (huniqL : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (huniqR : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY) (hpY_fm : FullMatch1 Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .star)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    (hnq_new : ∀ u : VSlot mX (mY - pY), pairAt X (r4Y' pY Y) u ≠ .qmark)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks2 X Y c) :
    Blocks2 X (r4Y' pY Y) c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact Or.inl ⟨s, hbx⟩
  · exact r4y_blocks1_Y_reduce hinv hmy hnoXX hnoM huniqL huniqR hpY_pos hpY_le hpY_fm hpY_min
      hj_st hYj_st hmY' hnq_new hc hby
  · exact r4y_blocksCross_reduce hinv hmy hnoXX hnoM huniqL huniqR hpY_pos hpY_le hpY_fm hpY_min
      hj_st hYj_st hmY' hnq_new hc hbc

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
      hb0 := r4y_blocks_reduce hinv hmy hnoXX hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min
        hj_st hYj_st hmY' hnq_new (Or.inl rfl) hinv.hb0
      hb1 := r4y_blocks_reduce hinv hmy hnoXX hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min
        hj_st hYj_st hmY' hnq_new (Or.inr (Or.inl rfl)) hinv.hb1
      hb2 := r4y_blocks_reduce hinv hmy hnoXX hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min
        hj_st hYj_st hmY' hnq_new (Or.inr (Or.inr (Or.inl rfl))) hinv.hb2
      hb3 := r4y_blocks_reduce hinv hmy hnoXX hnoM huniqL huniqR hpY_pos (by omega) hpY_fm hpY_min
        hj_st hYj_st hmY' hnq_new (Or.inr (Or.inr (Or.inr rfl))) hinv.hb3 }
  rcases softRectInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX, mY - pY, X, Y', by omega, hstrict⟩

end WordOverlapProofs.Pair











