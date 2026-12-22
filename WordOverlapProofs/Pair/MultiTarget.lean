/-
  General two-sided arbitrary-length multi-target reduction (`|S| ≥ 3`):

    Part 1: Shared projection, soft-cross, gap-bridge, and `SoftTwoSidedInv` helpers
            (`softTwoSidedInv_to_inv_or_false`).
    Part 2: Contraction `SimultaneousPeriodTrigger` (`simultaneous_period_contract`) and `r4Y'`
            transfer infrastructure.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.MultiTargetDefs

namespace WordOverlapProofs.Pair

/-! ### Part 1: Shared Infrastructure and `SoftTwoSidedInv` -/

def SoftCrossOverlap {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (delta : Int) : Prop :=
  ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) → X ⟨x, hx⟩ = Y ⟨y, hy⟩

def SoftOverlapEdge {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (u v : PairPos mX mY) : Prop :=
  (∃ (i₁ i₂ : Fin mX) (p : Nat), 0 < p ∧ SelfOverlap X p ∧ i₂.val = i₁.val + p ∧
    ((u = .inl i₁ ∧ v = .inl i₂) ∨ (u = .inl i₂ ∧ v = .inl i₁))) ∨
  (∃ (j₁ j₂ : Fin mY) (p : Nat), 0 < p ∧ SelfOverlap Y p ∧ j₂.val = j₁.val + p ∧
    ((u = .inr j₁ ∧ v = .inr j₂) ∨ (u = .inr j₂ ∧ v = .inr j₁))) ∨
  (∃ (i : Fin mX) (j : Fin mY) (delta : Int), SoftCrossOverlap X Y delta ∧
    (i.val : Int) - delta = (j.val : Int) ∧
    ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)))

inductive SoftShellReach2 {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) :
    PairPos mX mY → Prop where
  | shell (u : PairPos mX mY) : pairAt X Y u ≠ .hole → pairPosDist mX mY u ≤ dstar →
      SoftShellReach2 X Y dstar u
  | step (u v : PairPos mX mY) : SoftShellReach2 X Y dstar u → SoftOverlapEdge X Y u v →
      pairAt X Y v ≠ .hole → SoftShellReach2 X Y dstar v

inductive SoftTargetConn {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) :
    PairPos mX mY → PairPos mX mY → Prop where
  | refl (u : PairPos mX mY) : pairAt X Y u = .target → SoftTargetConn X Y u u
  | step {u v w : PairPos mX mY} : SoftTargetConn X Y u v → SoftOverlapEdge X Y v w →
      pairAt X Y w = .target → SoftTargetConn X Y u w

theorem softEdge_pairAt_eq {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (he : SoftOverlapEdge X Y u v) : pairAt X Y u = pairAt X Y v := by
  rcases he with ⟨i₁, i₂, p, _, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, _, hfm, hj, hpair⟩ |
      ⟨i, j, d, hfc, hrel, hpair⟩
  · have h := hfm i₁.val (by omega)
    rw [(Fin.ext (by dsimp; omega) : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂)] at h
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · have h := hfm j₁.val (by omega)
    rw [(Fin.ext (by dsimp; omega) : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂)] at h
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · have h := hfc i.val i.isLt j.val j.isLt hrel
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm

theorem SoftOverlapEdge.symm {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (he : SoftOverlapEdge X Y u v) : SoftOverlapEdge X Y v u := by
  rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hp⟩ | ⟨j₁, j₂, p, hp0, hfm, hj, hp⟩ |
      ⟨i, j, d, hfc, hrel, hp⟩
  · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, hp.symm.imp And.symm And.symm⟩
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, hp.symm.imp And.symm And.symm⟩)
  · exact Or.inr (Or.inr ⟨i, j, d, hfc, hrel, hp.symm.imp And.symm And.symm⟩)

inductive SoftOverlapPath {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) :
    PairPos mX mY → PairPos mX mY → Prop where
  | refl (u : PairPos mX mY) : SoftOverlapPath X Y u u
  | step {u v w : PairPos mX mY} : SoftOverlapPath X Y u v → SoftOverlapEdge X Y v w → SoftOverlapPath X Y u w

theorem SoftOverlapPath.trans {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v w : PairPos mX mY} (h1 : SoftOverlapPath X Y u v) (h2 : SoftOverlapPath X Y v w) :
    SoftOverlapPath X Y u w := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact SoftOverlapPath.step ih he

theorem SoftOverlapPath.single {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (he : SoftOverlapEdge X Y u v) : SoftOverlapPath X Y u v :=
  SoftOverlapPath.step (SoftOverlapPath.refl u) he

theorem SoftOverlapPath.symm {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (hp : SoftOverlapPath X Y u v) : SoftOverlapPath X Y v u := by
  induction hp with
  | refl => exact SoftOverlapPath.refl _
  | step _ he ih => exact (SoftOverlapPath.single he.symm).trans ih

theorem SoftOverlapPath.elim {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {P : PairPos mX mY → Prop} (hP : ∀ {u v}, P u → SoftOverlapEdge X Y u v → P v)
    {u v : PairPos mX mY} (hp : SoftOverlapPath X Y u v) (hu : P u) : P v := by
  induction hp with
  | refl => exact hu
  | step _ he ih => exact hP ih he

theorem softPath_walk_X {mX mY q p : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hp0 : 0 < p) (hfm : SelfOverlap X p) (k a : Nat) (ha : a + k * p < mX) :
    SoftOverlapPath X Y (.inl ⟨a, by omega⟩) (.inl ⟨a + k * p, ha⟩) := by
  induction k with
  | zero => simpa using SoftOverlapPath.refl _
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    exact (ih (by omega)).step (Or.inl ⟨⟨a + k * p, by omega⟩, ⟨a + (k + 1) * p, ha⟩, p, hp0, hfm,
      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)

theorem softPath_walk_Y {mX mY q p : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hp0 : 0 < p) (hfm : SelfOverlap Y p) (k a : Nat) (ha : a + k * p < mY) :
    SoftOverlapPath X Y (.inr ⟨a, by omega⟩) (.inr ⟨a + k * p, ha⟩) := by
  induction k with
  | zero => simpa using SoftOverlapPath.refl _
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    exact (ih (by omega)).step (Or.inr (Or.inl ⟨⟨a + k * p, by omega⟩, ⟨a + (k + 1) * p, ha⟩, p, hp0, hfm,
      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))

theorem softReach2_step_of_softEdge {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole)
    {u v : PairPos mX mY} (hr : SoftShellReach2 X Y dstar u) (he : SoftOverlapEdge X Y u v) :
    SoftShellReach2 X Y dstar v :=
  SoftShellReach2.step u v hr he (hnq v)

theorem softStarConn_dst_star {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (hs : SoftTargetConn X Y u v) : pairAt X Y v = .target := by
  induction hs with
  | refl h => exact h
  | step _ _ h => exact h

theorem softStarConn_step_of_softEdge {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {st u v : PairPos mX mY} (hs : SoftTargetConn X Y st u) (he : SoftOverlapEdge X Y u v) :
    SoftTargetConn X Y st v :=
  SoftTargetConn.step hs he ((softEdge_pairAt_eq he).symm.trans (softStarConn_dst_star hs))

theorem fullMatchEdge_to_softEdge {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (he : OverlapEdge X Y u v) : SoftOverlapEdge X Y u v := by
  rcases he with h1 | h2 | ⟨i, j, d, hfc, hrel, hp⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨i, j, d, hfc.2, hrel, hp⟩)

theorem reach2_to_softReach2 {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u : PairPos mX mY} (hr : ShellReach2 X Y dstar u) : SoftShellReach2 X Y dstar u := by
  induction hr with
  | shell u hnq hle => exact SoftShellReach2.shell u hnq hle
  | step u v _ hedge hnq ih => exact SoftShellReach2.step u v ih (fullMatchEdge_to_softEdge hedge) hnq

theorem starConn_to_softStarConn {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (hs : TargetConn X Y u v) : SoftTargetConn X Y u v := by
  induction hs with
  | refl h => exact SoftTargetConn.refl _ h
  | step _ hedge hw ih => exact SoftTargetConn.step ih (fullMatchEdge_to_softEdge hedge) hw

structure SoftTwoSidedInv {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 1 ≤ mX
  hmY : 2 * dstar + 1 ≤ mY
  hmin : HasMinTargetDist X Y dstar
  hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole
  hstarX : ∃ i : Fin mX, X i = .target
  hstarY : ∃ j : Fin mY, Y j = .target
  hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → SoftTargetConn X Y u v
  h01 : c₀ ≠ c₁
  h02 : c₀ ≠ c₂
  h03 : c₀ ≠ c₃
  h12 : c₁ ≠ c₂
  h13 : c₁ ≠ c₃
  h23 : c₂ ≠ c₃
  hreach : ∀ u : PairPos mX mY,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    SoftShellReach2 X Y dstar u
  hb0 : Blocks X Y c₀
  hb1 : Blocks X Y c₁
  hb2 : Blocks X Y c₂
  hb3 : Blocks X Y c₃

private theorem softFullMatchCross_to_strict {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {delta : Int} (h : SoftCrossOverlap X Y delta) :
    CrossOverlap X Y delta := by
  refine ⟨fun heq hd0 => ?_, h⟩
  subst heq; subst hd0
  apply hne rfl
  funext i
  exact h i.val i.isLt i.val i.isLt (by omega)

private theorem softEdge_to_strict {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {u v : PairPos mX mY} (he : SoftOverlapEdge X Y u v) : OverlapEdge X Y u v := by
  rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hp⟩ | ⟨j₁, j₂, p, hp0, hfm, hj, hp⟩ |
      ⟨i, j, d, hfc, hrel, hp⟩
  · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, hp⟩
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, hp⟩)
  · exact Or.inr (Or.inr ⟨i, j, d, softFullMatchCross_to_strict hne hfc, hrel, hp⟩)

private theorem softReach2_to_strict {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {u : PairPos mX mY} (hr : SoftShellReach2 X Y dstar u) : ShellReach2 X Y dstar u := by
  induction hr with
  | shell u hnq hle => exact ShellReach2.shell u hnq hle
  | step u v _ hedge hnq ih => exact ShellReach2.step u v ih (softEdge_to_strict hne hedge) hnq

private theorem softStarConn_to_strict {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hne : ∀ heq : mX = mY, (fun i : Fin mY => X ⟨i.val, by rw [heq]; exact i.isLt⟩) ≠ Y)
    {u v : PairPos mX mY} (hs : SoftTargetConn X Y u v) : TargetConn X Y u v := by
  induction hs with
  | refl h => exact TargetConn.refl _ h
  | step _ hedge hw ih => exact TargetConn.step ih (softEdge_to_strict hne hedge) hw

private theorem soft_eq_words_false {m q dstar : Nat} {W : MaskedWord m q} {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 1 ≤ m)
    (hmin : HasMinTargetDist W W dstar)
    (hnq : ∀ u : PairPos m m, pairAt W W u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt W W u = .target → pairAt W W v = .target → SoftTargetConn W W u v)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : PairPos m m,
      (pairAt W W u = .col c₀ ∨ pairAt W W u = .col c₁ ∨
       pairAt W W u = .col c₂ ∨ pairAt W W u = .col c₃) →
      SoftShellReach2 W W dstar u)
    (hb0 : Blocks W W c₀) (hb1 : Blocks W W c₁)
    (hb2 : Blocks W W c₂) (hb3 : Blocks W W c₃) : False := by
  have hmin1 : HasMinTargetDist1 W dstar := by
    constructor
    · rcases hmin.1 with ⟨u, hust, hud⟩
      cases u with
      | inl i => exact ⟨i, hust, hud⟩
      | inr j => exact ⟨j, hust, hud⟩
    · intro i hi; exact hmin.2 (.inl i) hi
  have hnq1 : ∀ i : Fin m, W i ≠ .hole := fun i => hnq (.inl i)
  let proj : PairPos m m → Fin m
    | .inl i => i
    | .inr j => j
  have pair_proj : ∀ u : PairPos m m, W (proj u) = pairAt W W u := fun u => by cases u <;> rfl
  have dist_proj : ∀ u : PairPos m m, posDist m (proj u) = pairPosDist m m u := fun u => by
    cases u <;> rfl
  have edge_to_fm : ∀ {u v : PairPos m m}, SoftOverlapEdge W W u v →
      proj u = proj v ∨
      (∃ p : Nat, 0 < p ∧ SelfOverlap W p ∧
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
  have hsconn1 : ∀ i j : Fin m, W i = .target → W j = .target → TargetConn1 W i j := by
    intro i j hi hj
    have haux : ∀ {b : PairPos m m}, SoftTargetConn W W (.inl i) b →
        TargetConn1 W i (proj b) := by
      intro b hsc
      induction hsc with
      | refl _ => exact SameSymPath.refl hi
      | @step a b _ he hwb ih =>
        rcases edge_to_fm he with hpeq | ⟨p, hp0, hfm, hdir⟩
        · rwa [← hpeq]
        · have hb_st : W (proj b) = .target := by rw [pair_proj]; exact hwb
          rcases hdir with hR | hL
          · have hbound : (proj a).val + p < m := by omega
            have hidx : (⟨(proj a).val + p, hbound⟩ : Fin m) = proj b := Fin.ext hR.symm
            have hstep := SameSymPath.stepRight p hp0 hfm hbound ih (by rw [hidx]; exact hb_st)
            rwa [hidx] at hstep
          · have hbound : p ≤ (proj a).val := by omega
            have hidx : (⟨(proj a).val - p, by omega⟩ : Fin m) = proj b := Fin.ext (by dsimp; omega)
            have hstep := SameSymPath.stepLeft p hp0 hfm hbound ih (by rw [hidx]; exact hb_st)
            rwa [hidx] at hstep
    exact haux (hsconn (.inl i) (.inl j) hi hj)
  have hreach1 : ∀ u : Fin m,
      (W u = .col c₀ ∨ W u = .col c₁ ∨ W u = .col c₂ ∨ W u = .col c₃) → ShellReach1 W dstar u := by
    have haux : ∀ {v : PairPos m m}, SoftShellReach2 W W dstar v → ShellReach1 W dstar (proj v) := by
      intro v hrv
      induction hrv with
      | shell u hnq_u hle =>
        exact ShellReach1.shell (proj u) (by rw [pair_proj]; exact hnq_u) (by rw [dist_proj]; exact hle)
      | step a b _ he hnq_b ih =>
        rcases edge_to_fm he with hpeq | ⟨p, hp0, hfm, hdir⟩
        · rwa [← hpeq]
        · rcases hdir with hR | hL
          · have hbound : (proj a).val + p < m := by omega
            have hstep := ShellReach1.stepRight (proj a) p hp0 hfm hbound ih (by
              have hidx : (⟨(proj a).val + p, hbound⟩ : Fin m) = proj b := Fin.ext hR.symm
              rw [hidx, pair_proj]; exact hnq_b)
            have hidx : (⟨(proj a).val + p, hbound⟩ : Fin m) = proj b := Fin.ext hR.symm
            rwa [hidx] at hstep
          · have hbound : p ≤ (proj a).val := by omega
            have hstep := ShellReach1.stepLeft (proj a) p hp0 hfm hbound ih (by
              have hidx : (⟨(proj a).val - p, by omega⟩ : Fin m) = proj b := Fin.ext (by dsimp; omega)
              rw [hidx, pair_proj]; exact hnq_b)
            have hidx : (⟨(proj a).val - p, by omega⟩ : Fin m) = proj b := Fin.ext (by dsimp; omega)
            rwa [hidx] at hstep
    intro u hu
    exact haux (hreach (.inl u) hu)
  rcases blocks2_diag_to_blocks1 hb0 with ⟨s₀, hbs0⟩
  rcases blocks2_diag_to_blocks1 hb1 with ⟨s₁, hbs1⟩
  rcases blocks2_diag_to_blocks1 hb2 with ⟨s₂, hbs2⟩
  rcases blocks2_diag_to_blocks1 hb3 with ⟨s₃, hbs3⟩
  exact one_word_four_blocks_false m W dstar hd1 hm hmin1 hnq1 hsconn1
    h01 h02 h03 h12 h13 h23 hreach1 hbs0 hbs1 hbs2 hbs3

/-- Close any square equal-words landing `X = Y` under the two-sided invariants. -/
theorem eq_words_false {m q dstar : Nat} {W : MaskedWord m q} {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 1 ≤ m)
    (hmin : HasMinTargetDist W W dstar)
    (hnq : ∀ u : PairPos m m, pairAt W W u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt W W u = .target → pairAt W W v = .target → TargetConn W W u v)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : PairPos m m,
      (pairAt W W u = .col c₀ ∨ pairAt W W u = .col c₁ ∨
       pairAt W W u = .col c₂ ∨ pairAt W W u = .col c₃) →
      ShellReach2 W W dstar u)
    (hb0 : Blocks W W c₀) (hb1 : Blocks W W c₁)
    (hb2 : Blocks W W c₂) (hb3 : Blocks W W c₃) : False :=
  soft_eq_words_false hd1 hm hmin hnq
    (fun u v hu hv => starConn_to_softStarConn (hsconn u v hu hv))
    h01 h02 h03 h12 h13 h23
    (fun u hu => reach2_to_softReach2 (hreach u hu))
    hb0 hb1 hb2 hb3

theorem softTwoSidedInv_to_inv_or_false {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hs : SoftTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) :
    False ∨ TwoSidedInv X Y dstar c₀ c₁ c₂ c₃ := by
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

theorem fullMatchCross_diff_region_makes_fmY {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {d₁ d₂ : Int} (hd12 : d₁ < d₂)
    (hc1 : CrossOverlap X Y d₁) (hc2 : CrossOverlap X Y d₂)
    (hdiff : ¬ SameRegion mX mY d₁ d₂) :
    SelfOverlap Y (d₂ - d₁).toNat := by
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

theorem fullMatchCross_hitsGap_is_star {mX mY q dstar pX : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hXX : TargetSelfShiftX X dstar pX) (hstarY : ∃ j₀ : Fin mY, Y j₀ = .target)
    {d : Int} (hfc : CrossOverlap X Y d) (hgap : HitsGap mX mY pX d) :
    TargetCrossShift X Y d := by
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
      have hXip : X ⟨i₀ + pX, hi0⟩ = .target := (hfmX i₀ hi0).symm.trans hXi0
      have heq := hfc.2 (i₀ + pX) hi0 j hj_lt (by dsimp [j]; omega)
      exact ⟨hfc, ⟨i₀ + pX, hi0⟩, ⟨j, hj_lt⟩, by dsimp [j]; omega, hXip, heq.symm.trans hXip⟩

/-! ### Part 2: The Six Contractions -/

def r4Y' {mY q : Nat} (pY : Nat) (Y : MaskedWord mY q) : MaskedWord (mY - pY) q :=
  fun j => Y ⟨j.val, by omega⟩

private def r4X' {mX mY q : Nat} (d0N pY : Nat) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (X : MaskedWord mX q) : MaskedWord (mX - pY) q := fun i =>
  if _ : i.val < d0N + (mY - pY) then X ⟨i.val, by omega⟩ else X ⟨i.val + pY, by omega⟩

private def r4InGap (mX mY d0N pY : Nat) : PairPos mX mY → Prop
  | .inl i => d0N + (mY - pY) ≤ i.val ∧ i.val < d0N + pY
  | .inr j => mY - pY ≤ j.val ∧ j.val < pY

private def r4Pi {mX mY d0N pY : Nat} (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (v : PairPos mX mY) (hv : ¬ r4InGap mX mY d0N pY v) : PairPos (mX - pY) (mY - pY) :=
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

private theorem r4_X_alt {mX mY d0N pY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY) (d₀ : Int) (hd0_int : (d0N : Int) = d₀)
    (hfc0 : CrossOverlap X Y d₀) (hpY_fm : SelfOverlap Y pY)
    (i : Fin (mX - pY)) (hi : d0N ≤ i.val) :
    r4X' d0N pY hd0N_M hpY_le X i = X ⟨i.val + pY, by omega⟩ := by
  dsimp [r4X']
  split
  · have h1 := hfc0.2 i.val (by omega) (i.val - d0N) (by omega) (by omega)
    have h2 := hfc0.2 (i.val + pY) (by omega) (i.val - d0N + pY) (by omega) (by omega)
    have hy := hpY_fm (i.val - d0N) (by omega)
    exact h1.trans (hy.trans h2.symm)
  · rfl

private theorem r4_Y_alt {mY pY q : Nat} {Y : MaskedWord mY q} (hpY_fm : SelfOverlap Y pY)
    (j : Nat) (hj : j < mY - pY) :
    r4Y' pY Y ⟨j, hj⟩ = Y ⟨j + pY, by omega⟩ :=
  hpY_fm j (by omega)

private theorem r4_pi_pairAt {mX mY d0N pY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY) (d₀ : Int) (hd0_int : (d0N : Int) = d₀)
    (hfc0 : CrossOverlap X Y d₀) (hpY_fm : SelfOverlap Y pY)
    (v : PairPos mX mY) (hv : ¬ r4InGap mX mY d0N pY v) :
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
    (v : PairPos mX mY) (hv : ¬ r4InGap mX mY d0N pY v) :
    pairPosDist (mX - pY) (mY - pY) (r4Pi hd0N_M hpY_le v hv) ≤ pairPosDist mX mY v := by
  cases v with
  | inl i =>
    by_cases h1 : i.val < d0N + (mY - pY)
    · rw [r4_pi_inl_lt hd0N_M hpY_le i hv h1]
      dsimp [pairPosDist, posDist]; omega
    · rw [r4_pi_inl_ge hd0N_M hpY_le i hv h1]
      dsimp [r4InGap] at hv
      dsimp [pairPosDist, posDist]; omega
  | inr j =>
    by_cases h1 : j.val < mY - pY
    · rw [r4_pi_inr_lt hd0N_M hpY_le j hv h1]
      dsimp [pairPosDist, posDist]; omega
    · rw [r4_pi_inr_ge hd0N_M hpY_le j hv h1]
      dsimp [r4InGap] at hv
      dsimp [pairPosDist, posDist]; omega

private theorem r4_no_xx_star {mX q dstar : Nat} {X : MaskedWord mX q}
    (hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i)
    (hstarX : ∃ i : Fin mX, X i = .target)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    {a b : Fin mX} {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap X p) (hb : b.val = a.val + p)
    (ha : X a = .target) : False := by
  have hst_b : X b = .target := by
    have h := hfm a.val (by omega)
    have hidx : (⟨a.val + p, by omega⟩ : Fin mX) = b := Fin.ext hb.symm
    rw [hidx] at h; exact h.symm.trans ha
  have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
    fullMatch1_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
  have hda := hminX a ha
  have hdb := hminX b hst_b
  dsimp [posDist] at hda hdb
  exact hnoXX ⟨p, hge, by omega, hfm, a.val, by omega, ha⟩

private theorem r4_hall_X_stars {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    {d₀ : Int} {d0N : Nat} (hd0_int : (d0N : Int) = d₀) (_hd0N_M : d0N + mY ≤ mX)
    (huniq : ∀ d : Int, TargetCrossShift X Y d → d = d₀)
    {j_st : Nat} (hj_lt : j_st < mY) (hYj_st : Y ⟨j_st, hj_lt⟩ = .target) :
    ∀ i : Fin mX, X i = .target →
      d0N ≤ i.val ∧ ∃ _ : i.val < d0N + mY, Y ⟨i.val - d0N, by omega⟩ = .target := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hwalk : ∀ {v : PairPos mX mY}, TargetConn X Y (.inr ⟨j_st, hj_lt⟩) v →
      ∀ i' : Fin mX, v = .inl i' → d0N ≤ i'.val ∧ ∃ _ : i'.val < d0N + mY, Y ⟨i'.val - d0N, by omega⟩ = .target := by
    intro v hc
    induction hc with
    | refl _ => intro i' h; exact nomatch h
    | @step a b hc_a hedge hwb ih =>
      intro i' hb_eq
      subst hb_eq
      have ha_st : pairAt X Y a = .target := hc_a.dst_target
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

private theorem r4_star_ends_Y {mY pY q : Nat} {Y : MaskedWord mY q}
    (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target) :
    (∃ j_first : Nat, ∃ h : j_first < pY ∧ j_first < mY, Y ⟨j_first, h.2⟩ = .target) ∧
    (∃ j_last : Nat, ∃ h : mY - pY ≤ j_last ∧ j_st + pY ≤ j_last ∧ j_last < mY, Y ⟨j_last, h.2.2⟩ = .target) := by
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

private theorem r4_gap_cross_no {mX mY q d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (huniq : ∀ d : Int, TargetCrossShift X Y d → d = d₀)
    (hpY_fm : SelfOverlap Y pY) {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target)
    {d : Int} (hd_ne : d ≠ d₀) (hfc : CrossOverlap X Y d) :
    (∀ i : Fin mX, d0N + (mY - pY) ≤ i.val → i.val < d0N + pY → ∀ j : Fin mY, (i.val : Int) - d = j.val → False) ∧
    (∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → ∀ i : Fin mX, (i.val : Int) - d = j.val → False) := by
  have hY_jst2 : Y ⟨j_st + pY, hj_st⟩ = .target := (hpY_fm j_st hj_st).symm.trans hYj_st
  have hno_cross : ∀ (j : Fin mY) (i : Fin mX), Y j = .target → (i.val : Int) - d = j.val → False := by
    intro j i hj_st' hrel
    have hXi_st : X i = .target := (hfc.2 i.val i.isLt j.val j.isLt hrel).trans hj_st'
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

private theorem r4_gap_nostar {mX mY q dstar d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (huniq : ∀ d : Int, TargetCrossShift X Y d → d = d₀)
    (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target)
    (_hmY' : 2 * dstar + 1 ≤ mY - pY)
    (v : PairPos mX mY) (hv : r4InGap mX mY d0N pY v) : pairAt X Y v ≠ .target := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hwalk_no_gap : ∀ {w : PairPos mX mY}, TargetConn X Y (.inr ⟨j_st, by omega⟩) w → ¬ r4InGap mX mY d0N pY w := by
    intro w hc
    induction hc with
    | refl _ => dsimp [r4InGap]; omega
    | @step a b hc_a hedge hwb ih_w =>
      intro hgb
      have ha_st : pairAt X Y a = .target := hc_a.dst_target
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

private theorem r4_X_fm_clear {mX mY q dstar d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i)
    (hstarX : ∃ i : Fin mX, X i = .target)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (hfc0 : CrossOverlap X Y d₀)
    (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target)
    (hgap_Y : ∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → Y j ≠ .target)
    {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap X p) :
    d0N + (mY - pY) < p ∧ d0N + pY < p ∧ mX - p < d0N + (mY - pY) := by
  rcases r4_star_ends_Y hpY_pos hpY_fm hj_st hYj_st with ⟨⟨jf, hjf, hYjf⟩, ⟨jl, hjl, hYjl⟩⟩
  have hjf_mY : jf < mY := hjf.2
  have hjf_lt : jf < mY - pY := Classical.byContradiction fun hge =>
    hgap_Y ⟨jf, hjf_mY⟩ (by dsimp; omega) hjf.1 hYjf
  have hjl_mY : jl < mY := hjl.2.2
  have hXf : X ⟨d0N + jf, by omega⟩ = .target :=
    (hfc0.2 (d0N + jf) (by omega) jf hjf_mY (by omega)).trans hYjf
  have hXl : X ⟨d0N + jl, by omega⟩ = .target :=
    (hfc0.2 (d0N + jl) (by omega) jl hjl_mY (by omega)).trans hYjl
  have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
    fullMatch1_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
  have hlt1 : d0N + jl < p := Classical.byContradiction fun hle => by
    have hp_st : X ⟨d0N + jl - p, by omega⟩ = .target := by
      have h := hfm (d0N + jl - p) (by omega)
      have hidx : (⟨(d0N + jl - p) + p, by omega⟩ : Fin mX) = ⟨d0N + jl, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h; exact h.trans hXl
    have hds := hminX ⟨d0N + jl - p, by omega⟩ hp_st
    have hd_l := hminX ⟨d0N + jl, by omega⟩ hXl
    dsimp [posDist] at hds hd_l
    exact hnoXX ⟨p, hge, by omega, hfm, d0N + jl - p, by omega, hp_st⟩
  have hlt2 : mX - p ≤ d0N + jf := Classical.byContradiction fun hlt => by
    have hlt' : d0N + jf + p < mX := by omega
    have hp_st : X ⟨d0N + jf + p, hlt'⟩ = .target := (hfm (d0N + jf) hlt').symm.trans hXf
    have hds := hminX ⟨d0N + jf, by omega⟩ hXf
    have hd_r := hminX ⟨d0N + jf + p, hlt'⟩ hp_st
    dsimp [posDist] at hds hd_r
    exact hnoXX ⟨p, hge, by omega, hfm, d0N + jf, hlt', hXf⟩
  have h1 := hjl.1; have h2 := hjl.2.1; omega

private theorem r4_gap_reach_no {mX mY q dstar d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX)
    (hfc0 : CrossOverlap X Y d₀) (huniq : ∀ d : Int, TargetCrossShift X Y d → d = d₀)
    (hpY_ge : dstar + 1 ≤ pY) (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    {v : PairPos mX mY} (hrv : ShellReach2 X Y dstar v) : ¬ r4InGap mX mY d0N pY v := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hgap_Y : ∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → Y j ≠ .target := fun j h1 h2 =>
    r4_gap_nostar hinv hmy hnoXX d₀ hd0_int hd0N_M huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' (.inr j) ⟨h1, h2⟩
  induction hrv with
  | shell u _ hle =>
    cases u with
    | inl i => dsimp [pairPosDist, posDist] at hle; dsimp [r4InGap]; omega
    | inr j => dsimp [pairPosDist, posDist] at hle; dsimp [r4InGap]; omega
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

private theorem r4_X_to_Xp_fm {mX mY q dstar d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : CrossOverlap X Y d₀) (huniq : ∀ d : Int, TargetCrossShift X Y d → d = d₀)
    (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap X p) :
    d0N + (mY - pY) < p ∧ d0N + pY < p ∧ mX - p < d0N + (mY - pY) ∧
      SelfOverlap (r4X' d0N pY hd0N_M hpY_le X) (p - pY) := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hgap_Y : ∀ j : Fin mY, mY - pY ≤ j.val → j.val < pY → Y j ≠ .target := fun j h1 h2 =>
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

private theorem r4_min_new {mX mY q dstar d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : CrossOverlap X Y d₀) (huniq : ∀ d : Int, TargetCrossShift X Y d → d = d₀)
    (hpY_ge : dstar + 1 ≤ pY) (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target)
    (hmY' : 2 * dstar + 1 ≤ mY - pY) :
    HasMinTargetDist (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) dstar := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hinv.hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j := fun j hj => hinv.hmin.2 (.inr j) hj
  have hall := r4_hall_X_stars hinv hnoXX hd0_int hd0N_M huniq (by omega) hYj_st
  have hge_dstar : ∀ u : PairPos (mX - pY) (mY - pY),
      pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) u = .target →
      dstar ≤ pairPosDist (mX - pY) (mY - pY) u := by
    intro u hu
    cases u with
    | inl i =>
      dsimp [pairAt, r4X'] at hu
      split at hu
      · rcases hall ⟨i.val, by omega⟩ hu with ⟨_, _, hYst⟩
        have hY2 : Y ⟨i.val - d0N + pY, by omega⟩ = .target := (hpY_fm (i.val - d0N) (by omega)).symm.trans hYst
        have h1 := hminX ⟨i.val, by omega⟩ hu
        have h2 := hminY ⟨i.val - d0N + pY, by omega⟩ hY2
        dsimp [pairPosDist, posDist] at h1 h2 ⊢; omega
      · have hX_jst : X ⟨d0N + j_st, by omega⟩ = .target :=
          (hfc0.2 (d0N + j_st) (by omega) j_st (by omega) (by omega)).trans hYj_st
        have h1 := hminX ⟨i.val + pY, by omega⟩ hu
        have h2 := hminX ⟨d0N + j_st, by omega⟩ hX_jst
        dsimp [pairPosDist, posDist] at h1 h2 ⊢; omega
    | inr j =>
      have h1 := hminY ⟨j.val, by omega⟩ hu
      have hY2 : Y ⟨j.val + pY, by omega⟩ = .target := (hpY_fm j.val (by omega)).symm.trans hu
      have h2 := hminY ⟨j.val + pY, by omega⟩ hY2
      dsimp [pairPosDist, posDist] at h1 h2 ⊢; omega
  refine ⟨?_, hge_dstar⟩
  rcases hinv.hmin.1 with ⟨u, hust, hud⟩
  have hnu : ¬ r4InGap mX mY d0N pY u :=
    r4_gap_reach_no hinv hmy hnoXX d₀ hd0_int hd0N_M hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
      (ShellReach2.shell u (by rw [hust]; intro h; cases h) (Nat.le_of_eq hud))
  have hust' : pairAt (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (r4Pi hd0N_M hpY_le u hnu) = .target := by
    rw [r4_pi_pairAt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm]; exact hust
  exact ⟨r4Pi hd0N_M hpY_le u hnu, hust',
    Nat.le_antisymm (Nat.le_trans (r4_pi_dist_le hd0N_M hpY_le u hnu) (Nat.le_of_eq hud)) (hge_dstar _ hust')⟩
private theorem r4_hsfc_d0 {mX mY q d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : CrossOverlap X Y d₀) :
    SoftCrossOverlap (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) d₀ := by
  intro x hx y hy hrel
  have hx_lt : x < d0N + (mY - pY) := by omega
  dsimp [r4X', r4Y']; split
  · exact hfc0.2 x (by omega) y (by omega) hrel
  · omega

private theorem r4_hsfc_L {mX mY q d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    {d : Int} (hd_neg : d < 0) (hfc : CrossOverlap X Y d) :
    SoftCrossOverlap (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) d := by
  intro x hx y hy hrel
  have hx_lt : x < d0N + (mY - pY) := by omega
  dsimp [r4X', r4Y']; split
  · exact hfc.2 x (by omega) y (by omega) hrel
  · omega

private theorem r4_hsfc_L_add {mX mY q d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (_hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : CrossOverlap X Y d₀) (_hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)
    {d : Int} (hd_neg : d < 0) (hfc : CrossOverlap X Y d) :
    SoftCrossOverlap (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (d + pY) := by
  intro x hx y hy hrel
  have hfm_diff : SelfOverlap Y (d₀ - d).toNat :=
    fullMatchCross_diff_region_makes_fmY (by omega) hfc hfc0 (fun hsr => by
      rcases hsr with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
  have hpY_ge : pY ≤ (d₀ - d).toNat := Classical.byContradiction fun hlt => hpY_min _ (by omega) (by omega) hfm_diff
  have hx_lt : x < d0N + (mY - pY) := by omega
  dsimp [r4X', r4Y']; split
  · have hyp_lt : y + pY < mY := by omega
    exact (hfc.2 x (by omega) (y + pY) hyp_lt (by omega)).trans (hpY_fm y hyp_lt).symm
  · omega

private theorem r4_hsfc_R_sub {mX mY q d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (_hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : CrossOverlap X Y d₀) (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)
    {d : Int} (hd_R : (mX : Int) - mY < d) (hfc : CrossOverlap X Y d) :
    SoftCrossOverlap (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) (d - pY) := by
  intro x hx y hy hrel
  have hfm_diff : SelfOverlap Y (d - d₀).toNat :=
    fullMatchCross_diff_region_makes_fmY (by omega) hfc0 hfc (fun hsr => by
      rcases hsr with ⟨_, h2⟩ | ⟨_, _, _, h4⟩ | ⟨h1, _⟩ <;> omega)
  have hpY_ge : pY ≤ (d - d₀).toNat := Classical.byContradiction fun hlt => hpY_min _ (by omega) (by omega) hfm_diff
  have hx_ge : d0N ≤ x := by omega
  rw [r4_X_alt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm ⟨x, hx⟩ hx_ge]
  dsimp [r4Y']
  exact hfc.2 (x + pY) (by omega) y (by omega) (by omega)

private theorem r4_hsfc_R {mX mY q d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (_hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : CrossOverlap X Y d₀) (hpY_fm : SelfOverlap Y pY)
    {d : Int} (hd_R : (mX : Int) - mY < d) (hfc : CrossOverlap X Y d) :
    SoftCrossOverlap (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y) d := by
  intro x hx y hy hrel
  have hx_ge : d0N ≤ x := by omega
  rw [r4_X_alt hd0N_M hpY_le d₀ hd0_int hfc0 hpY_fm ⟨x, hx⟩ hx_ge]
  have hyp_lt : y + pY < mY := by omega
  dsimp [r4Y']
  exact (hfc.2 (x + pY) (by omega) (y + pY) hyp_lt (by omega)).trans (hpY_fm y hyp_lt).symm

private theorem r4_edge_to_softPath {mX mY q dstar d0N pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (hmy : mY ≤ mX) (d₀ : Int) (hd0_int : (d0N : Int) = d₀) (hd0N_M : d0N + mY ≤ mX) (hpY_le : pY ≤ mY)
    (hfc0 : CrossOverlap X Y d₀) (huniq : ∀ d : Int, TargetCrossShift X Y d → d = d₀)
    (hpY_pos : 0 < pY) (hpY_fm : SelfOverlap Y pY)
    (hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)
    {j_st : Nat} (hj_st : j_st + pY < mY) (hYj_st : Y ⟨j_st, by omega⟩ = .target)
    (hmY' : 2 * dstar + 1 ≤ mY - pY)
    {a b : PairPos mX mY} (ha : ¬ r4InGap mX mY d0N pY a) (hb : ¬ r4InGap mX mY d0N pY b)
    (hedge : OverlapEdge X Y a b) :
    SoftOverlapPath (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y)
      (r4Pi hd0N_M hpY_le a ha) (r4Pi hd0N_M hpY_le b hb) := by
  have hYp_fm_pY : SelfOverlap (r4Y' pY Y) pY := fun j hj => hpY_fm j (by omega)
  have hsfc_d0 := r4_hsfc_d0 d₀ hd0_int hd0N_M hpY_le hfc0
  have mk_dir : ∀ {i₁ i₂ : Fin mX} {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap X p) (hi2 : i₂.val = i₁.val + p)
      (h1 : ¬ r4InGap mX mY d0N pY (.inl i₁)) (h2 : ¬ r4InGap mX mY d0N pY (.inl i₂)),
      SoftOverlapPath (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y)
        (r4Pi hd0N_M hpY_le (.inl i₁) h1) (r4Pi hd0N_M hpY_le (.inl i₂) h2) := fun {i₁ i₂ p} hp0 hfm hi2 h1 h2 => by
    rcases r4_X_to_Xp_fm hinv hmy hnoXX d₀ hd0_int hd0N_M hpY_le hfc0 huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' hp0 hfm with
      ⟨hp_gt, hp_gt_pY, _, hXp_fm⟩
    have := i₂.isLt
    rw [r4_pi_inl_lt hd0N_M hpY_le i₁ h1 (by dsimp [r4InGap] at h1; omega),
        r4_pi_inl_ge hd0N_M hpY_le i₂ h2 (by omega)]
    exact SoftOverlapPath.single (Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - pY, by omega⟩, p - pY, by omega, hXp_fm,
      by dsimp [r4InGap] at h2 ⊢; omega, Or.inl ⟨rfl, rfl⟩⟩)
  have mk_Y : ∀ {j₁ j₂ : Fin mY} {p : Nat} (hp0 : 0 < p) (hfm : SelfOverlap Y p) (hj2 : j₂.val = j₁.val + p)
      (h1 : ¬ r4InGap mX mY d0N pY (.inr j₁)) (h2 : ¬ r4InGap mX mY d0N pY (.inr j₂)),
      SoftOverlapPath (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y)
        (r4Pi hd0N_M hpY_le (.inr j₁) h1) (r4Pi hd0N_M hpY_le (.inr j₂) h2) := fun {j₁ j₂ p} hp0 hfm hj2 h1 h2 => by
    have := j₂.isLt
    rcases fullMatch1_prefix_decomp hpY_pos hpY_fm hpY_min hp0 (by omega) hfm with hp_eq | ⟨hppY, hpm', hYp_fm⟩ | ⟨hppY, hpm', k, hpk⟩
    · subst hp_eq
      have hj1_lt : j₁.val < mY - p := by omega
      rw [r4_pi_inr_lt hd0N_M hpY_le j₁ h1 hj1_lt]
      by_cases hj2_lt : j₂.val < mY - p
      · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ h2 hj2_lt]
        exact SoftOverlapPath.single (Or.inr (Or.inl ⟨⟨j₁.val, hj1_lt⟩, ⟨j₂.val, hj2_lt⟩, p, hp0, hYp_fm_pY, hj2, Or.inl ⟨rfl, rfl⟩⟩))
      · rw [r4_pi_inr_ge hd0N_M hpY_le j₂ h2 hj2_lt]
        rw [(Fin.ext (by dsimp; omega) : (⟨j₂.val - p, by dsimp [r4InGap] at h2; omega⟩ : Fin (mY - p)) = ⟨j₁.val, hj1_lt⟩)]
        exact SoftOverlapPath.refl _
    · rw [r4_pi_inr_lt hd0N_M hpY_le j₁ h1 (by omega),
          r4_pi_inr_ge hd0N_M hpY_le j₂ h2 (by omega)]
      exact SoftOverlapPath.single (Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - pY, by omega⟩, p - pY, by omega, hYp_fm,
        by dsimp [r4InGap] at h2 ⊢; omega, Or.inl ⟨rfl, rfl⟩⟩))
    · have hpk' : k * pY = p := by rw [Nat.mul_comm]; exact hpk.symm
      by_cases hj1_lt : j₁.val < mY - pY
      · rw [r4_pi_inr_lt hd0N_M hpY_le j₁ h1 hj1_lt]
        by_cases hj2_lt : j₂.val < mY - pY
        · rw [r4_pi_inr_lt hd0N_M hpY_le j₂ h2 hj2_lt,
              ← (Fin.ext (by dsimp; omega) : (⟨j₁.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val, hj2_lt⟩)]
          exact softPath_walk_Y hpY_pos hYp_fm_pY k j₁.val (by omega)
        · have hk1 : (k - 1) * pY + pY = p := by rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          rw [r4_pi_inr_ge hd0N_M hpY_le j₂ h2 hj2_lt,
              ← (Fin.ext (by dsimp [r4InGap] at h2 ⊢; omega) : (⟨j₁.val + (k - 1) * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by dsimp [r4InGap] at h2; omega⟩)]
          exact softPath_walk_Y hpY_pos hYp_fm_pY (k - 1) j₁.val (by omega)
      · rw [r4_pi_inr_ge hd0N_M hpY_le j₁ h1 hj1_lt,
            r4_pi_inr_ge hd0N_M hpY_le j₂ h2 (by omega),
            ← (Fin.ext (by dsimp [r4InGap] at h1 h2 ⊢; omega) : (⟨(j₁.val - pY) + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨j₂.val - pY, by dsimp [r4InGap] at h2; omega⟩)]
        exact softPath_walk_Y hpY_pos hYp_fm_pY k (j₁.val - pY) (by omega)
  have mk_XY : ∀ {i : Fin mX} {j : Fin mY} {d : Int} (hfc : CrossOverlap X Y d) (hrel : (i.val : Int) - d = j.val)
      (h1 : ¬ r4InGap mX mY d0N pY (.inl i)) (h2 : ¬ r4InGap mX mY d0N pY (.inr j)),
      SoftOverlapPath (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y)
        (r4Pi hd0N_M hpY_le (.inl i) h1) (r4Pi hd0N_M hpY_le (.inr j) h2) := fun {i j d} hfc hrel h1 h2 => by
    by_cases hd0 : d = d₀
    · have hi_eq : i.val = d0N + j.val := by omega
      by_cases hj_lt : j.val < mY - pY
      · rw [r4_pi_inl_lt hd0N_M hpY_le i h1 (by omega), r4_pi_inr_lt hd0N_M hpY_le j h2 hj_lt]
        exact SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d₀, hsfc_d0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
      · rw [r4_pi_inl_ge hd0N_M hpY_le i h1 (by omega), r4_pi_inr_ge hd0N_M hpY_le j h2 hj_lt]
        exact SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val - pY, by dsimp [r4InGap] at h1; omega⟩, ⟨j.val - pY, by dsimp [r4InGap] at h2; omega⟩, d₀, hsfc_d0, by dsimp [r4InGap] at h1 h2 ⊢; omega, Or.inl ⟨rfl, rfl⟩⟩))
    · have hnotM : ¬ (0 ≤ d ∧ d ≤ (mX : Int) - mY) := fun ⟨hlo, hhi⟩ => by
        have hi_lt : j_st + d.toNat < mX := by omega
        exact hd0 (huniq d ⟨hfc, ⟨j_st + d.toNat, hi_lt⟩, ⟨j_st, by omega⟩, by dsimp; omega,
          (hfc.2 (j_st + d.toNat) hi_lt j_st (by omega) (by omega)).trans hYj_st, hYj_st⟩)
      by_cases hL : d < 0
      · have hsfcL := r4_hsfc_L hd0N_M hpY_le hL hfc
        have hsfcLa := r4_hsfc_L_add hmy d₀ hd0_int hd0N_M hpY_le hfc0 hpY_pos hpY_fm hpY_min hL hfc
        by_cases hj_lt : j.val < mY - pY
        · rw [r4_pi_inl_lt hd0N_M hpY_le i h1 (by omega), r4_pi_inr_lt hd0N_M hpY_le j h2 hj_lt]
          exact SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, d, hsfcL, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
        · rw [r4_pi_inr_ge hd0N_M hpY_le j h2 hj_lt]
          by_cases hi_lt : i.val < d0N + (mY - pY)
          · rw [r4_pi_inl_lt hd0N_M hpY_le i h1 hi_lt]
            exact SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val - pY, by dsimp [r4InGap] at h2; omega⟩, d + pY, hsfcLa, by dsimp [r4InGap] at h2 ⊢; omega, Or.inl ⟨rfl, rfl⟩⟩))
          · rw [r4_pi_inl_ge hd0N_M hpY_le i h1 hi_lt]
            exact SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val - pY, by dsimp [r4InGap] at h1; omega⟩, ⟨j.val - pY, by dsimp [r4InGap] at h2; omega⟩, d, hsfcL, by dsimp [r4InGap] at h1 h2 ⊢; omega, Or.inl ⟨rfl, rfl⟩⟩))
      · have hR : (mX : Int) - mY < d := by omega
        by_cases hi_lt : i.val < d0N + (mY - pY)
        · have hk_ex : ∃ k : Nat, 1 ≤ k ∧ (d - d₀).toNat = k * pY := by
            have hfm_diff : SelfOverlap Y (d - d₀).toNat :=
              fullMatchCross_diff_region_makes_fmY (by omega) hfc0 hfc (fun hsr => by
                rcases hsr with ⟨_, h2'⟩ | ⟨_, _, _, h4'⟩ | ⟨h1', _⟩ <;> omega)
            rcases fullMatch1_prefix_decomp hpY_pos hpY_fm hpY_min (by omega) (by omega) hfm_diff with
              h1' | ⟨_, h2', _⟩ | ⟨_, _, k, hk⟩
            · exact ⟨1, Nat.le_refl 1, by omega⟩
            · omega
            · refine ⟨k, ?_, by rw [Nat.mul_comm]; exact hk⟩
              cases k with | zero => simp at hk; omega | succ _ => omega
          rcases hk_ex with ⟨k, _, hsk⟩
          have hX_to_Y : SoftOverlapPath (r4X' d0N pY hd0N_M hpY_le X) (r4Y' pY Y)
              (.inl ⟨i.val, by omega⟩) (.inr ⟨i.val - d0N, by omega⟩) :=
            SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨i.val - d0N, by omega⟩, d₀, hsfc_d0, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩))
          rw [r4_pi_inl_lt hd0N_M hpY_le i h1 hi_lt]
          by_cases hj_lt : j.val < mY - pY
          · rw [r4_pi_inr_lt hd0N_M hpY_le j h2 hj_lt]
            have hw := (softPath_walk_Y (X := r4X' d0N pY hd0N_M hpY_le X) hpY_pos hYp_fm_pY k j.val (by omega)).symm
            rw [(Fin.ext (by dsimp; omega) : (⟨j.val + k * pY, by omega⟩ : Fin (mY - pY)) = ⟨i.val - d0N, by omega⟩)] at hw
            exact hX_to_Y.trans hw
          · have hmul1 : (k + 1) * pY = k * pY + pY := Nat.succ_mul k pY
            rw [r4_pi_inr_ge hd0N_M hpY_le j h2 hj_lt]
            have hw := (softPath_walk_Y (X := r4X' d0N pY hd0N_M hpY_le X) hpY_pos hYp_fm_pY (k + 1) (j.val - pY) (by dsimp [r4InGap] at h2; omega)).symm
            rw [(Fin.ext (by dsimp [r4InGap] at h2 ⊢; omega) : (⟨(j.val - pY) + (k + 1) * pY, by dsimp [r4InGap] at h2; omega⟩ : Fin (mY - pY)) = ⟨i.val - d0N, by omega⟩)] at hw
            exact hX_to_Y.trans hw
        · rw [r4_pi_inl_ge hd0N_M hpY_le i h1 hi_lt]
          by_cases hj_lt : j.val < mY - pY
          · rw [r4_pi_inr_lt hd0N_M hpY_le j h2 hj_lt]
            exact SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val - pY, by dsimp [r4InGap] at h1; omega⟩, ⟨j.val, hj_lt⟩, d - pY,
              r4_hsfc_R_sub hmy d₀ hd0_int hd0N_M hpY_le hfc0 hpY_pos hpY_fm hpY_min hR hfc, by dsimp [r4InGap] at h1 ⊢; omega, Or.inl ⟨rfl, rfl⟩⟩))
          · rw [r4_pi_inr_ge hd0N_M hpY_le j h2 hj_lt]
            exact SoftOverlapPath.single (Or.inr (Or.inr ⟨⟨i.val - pY, by dsimp [r4InGap] at h1; omega⟩, ⟨j.val - pY, by dsimp [r4InGap] at h2; omega⟩, d,
              r4_hsfc_R hmy d₀ hd0_int hd0N_M hpY_le hfc0 hpY_fm hR hfc, by dsimp [r4InGap] at h1 h2 ⊢; omega, Or.inl ⟨rfl, rfl⟩⟩))
  rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, d, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact mk_dir hp0 hfm hi2 ha hb
  · exact (mk_dir hp0 hfm hi2 hb ha).symm
  · exact mk_Y hp0 hfm hj2 ha hb
  · exact (mk_Y hp0 hfm hj2 hb ha).symm
  · exact mk_XY hfc hrel ha hb
  · exact (mk_XY hfc hrel hb ha).symm

/-- **`SimultaneousPeriodTrigger`**: simultaneous-period contraction of `X` and prefix truncation of `Y`. -/
theorem simultaneous_period_contract {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (htrig : SimultaneousPeriodTrigger X Y dstar) :
    False ∨ ∃ (mX' mY' : Nat) (X' : MaskedWord mX' q) (Y' : MaskedWord mY' q),
      mX' + mY' < mX + mY ∧ TwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨hnoXX, ⟨d₀, hd0_0, hd0_M, hsc0, huniq⟩, ⟨pY, hpY_sh, hpY_min⟩⟩
  rcases hsc0 with ⟨hfc0, i₀, j₀, hrel0, hXi0, hYj0⟩
  rcases hpY_sh with ⟨hpY_ge, hpY_le, hpY_fm, j_st, hj_st, hYj_st⟩
  let d0N : Nat := d₀.toNat
  have hd0_int : (d0N : Int) = d₀ := by dsimp [d0N]; omega
  have hd0N_M : d0N + mY ≤ mX := by omega
  have hpY_pos : 0 < pY := by omega
  have hmY' : 2 * dstar + 1 ≤ mY - pY := by omega
  have hmX' : 2 * dstar + 1 ≤ mX - pY := by omega
  let X' := r4X' d0N pY hd0N_M (by omega) X
  let Y' := r4Y' (pY := pY) Y
  have hnq_new : ∀ u : PairPos (mX - pY) (mY - pY), pairAt X' Y' u ≠ .hole := fun u => by
    cases u with
    | inl i => dsimp [pairAt, X', r4X']; split <;> exact hinv.hnq (.inl ⟨_, by omega⟩)
    | inr j => exact hinv.hnq (.inr ⟨j.val, by omega⟩)
  have hmin_new := r4_min_new hinv hmy hnoXX d₀ hd0_int hd0N_M (by omega) hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
  have hgap_nostar := r4_gap_nostar hinv hmy hnoXX d₀ hd0_int hd0N_M huniq hpY_pos hpY_fm hpY_min hj_st hYj_st hmY'
  have hpi_pairAt := r4_pi_pairAt hd0N_M (by omega) d₀ hd0_int hfc0 hpY_fm
  have hpi_dist_le := r4_pi_dist_le (mX := mX) (mY := mY) (d0N := d0N) (pY := pY) hd0N_M (by omega)
  have hslot_src : ∀ w : PairPos (mX - pY) (mY - pY),
      ∃ (a : PairPos mX mY) (ha : ¬ r4InGap mX mY d0N pY a),
        r4Pi hd0N_M (by omega) a ha = w ∧ pairAt X Y a = pairAt X' Y' w := fun w => by
    cases w with
    | inl i =>
      have := i.isLt
      by_cases hi_lt : i.val < d0N + (mY - pY)
      · have ha : ¬ r4InGap mX mY d0N pY (.inl ⟨i.val, by omega⟩) := by dsimp [r4InGap]; omega
        have hpa := r4_pi_inl_lt hd0N_M (by omega) ⟨i.val, by omega⟩ ha hi_lt
        exact ⟨.inl ⟨i.val, by omega⟩, ha, hpa, by rw [← hpi_pairAt _ ha, hpa]⟩
      · have ha : ¬ r4InGap mX mY d0N pY (.inl ⟨i.val + pY, by omega⟩) := by dsimp [r4InGap]; omega
        have hpa := r4_pi_inl_ge hd0N_M (by omega) ⟨i.val + pY, by omega⟩ ha (by dsimp; omega)
        rw [(Fin.ext (by dsimp; omega) : (⟨i.val + pY - pY, by omega⟩ : Fin (mX - pY)) = i)] at hpa
        exact ⟨.inl ⟨i.val + pY, by omega⟩, ha, hpa, by rw [← hpi_pairAt _ ha, hpa]⟩
    | inr j =>
      have ha : ¬ r4InGap mX mY d0N pY (.inr ⟨j.val, by omega⟩) := by dsimp [r4InGap]; omega
      have hpa := r4_pi_inr_lt hd0N_M (by omega) ⟨j.val, by omega⟩ ha j.isLt
      exact ⟨.inr ⟨j.val, by omega⟩, ha, hpa, by rw [← hpi_pairAt _ ha, hpa]⟩
  have hreach_new : ∀ u : PairPos (mX - pY) (mY - pY),
      (pairAt X' Y' u = .col c₀ ∨ pairAt X' Y' u = .col c₁ ∨
       pairAt X' Y' u = .col c₂ ∨ pairAt X' Y' u = .col c₃) →
      SoftShellReach2 X' Y' dstar u := by
    have haux : ∀ {v : PairPos mX mY}, ShellReach2 X Y dstar v →
        ∀ hv : ¬ r4InGap mX mY d0N pY v, SoftShellReach2 X' Y' dstar (r4Pi hd0N_M (by omega) v hv) := by
      intro v hrv
      induction hrv with
      | shell u hnq_u hle =>
        intro hv
        exact SoftShellReach2.shell (r4Pi hd0N_M (by omega) u hv) (by rw [hpi_pairAt]; exact hnq_u)
          (Nat.le_trans (hpi_dist_le u hv) hle)
      | step a b hra_orig hedge _ ih =>
        intro hb
        have ha : ¬ r4InGap mX mY d0N pY a :=
          r4_gap_reach_no hinv hmy hnoXX d₀ hd0_int hd0N_M hfc0 huniq hpY_ge hpY_pos hpY_fm hpY_min hj_st hYj_st hmY' hra_orig
        exact (r4_edge_to_softPath hinv hnoXX hmy d₀ hd0_int hd0N_M (by omega) hfc0 huniq hpY_pos hpY_fm hpY_min
          hj_st hYj_st hmY' ha hb hedge).elim (softReach2_step_of_softEdge hnq_new) (ih ha)
    intro u hu
    rcases hslot_src u with ⟨a, ha, hpa, hpeq⟩
    rw [← hpa]
    exact haux (hinv.hreach a (by rwa [hpeq])) ha
  have hsconn_new : ∀ u v : PairPos (mX - pY) (mY - pY),
      pairAt X' Y' u = .target → pairAt X' Y' v = .target → SoftTargetConn X' Y' u v := by
    have haux : ∀ (u₀ : PairPos (mX - pY) (mY - pY)) (hu0 : pairAt X' Y' u₀ = .target) {a b : PairPos mX mY}
        (ha : ¬ r4InGap mX mY d0N pY a), r4Pi hd0N_M (by omega) a ha = u₀ → TargetConn X Y a b →
        ∀ hb : ¬ r4InGap mX mY d0N pY b, SoftTargetConn X' Y' u₀ (r4Pi hd0N_M (by omega) b hb) := by
      intro u₀ hu0 a b ha hpi_a hsc
      induction hsc with
      | refl _ => intro hb; rw [hpi_a]; exact SoftTargetConn.refl u₀ hu0
      | @step x y hcx hedge _ ih =>
        intro hy
        have hx : ¬ r4InGap mX mY d0N pY x := fun hgx => hgap_nostar x hgx hcx.dst_target
        exact (r4_edge_to_softPath hinv hnoXX hmy d₀ hd0_int hd0N_M (by omega) hfc0 huniq hpY_pos hpY_fm hpY_min
          hj_st hYj_st hmY' hx hy hedge).elim softStarConn_step_of_softEdge (ih hx)
    intro u v hu hv
    rcases hslot_src u with ⟨a, ha, hpa, hpa_eq⟩
    rcases hslot_src v with ⟨b, hb, hpb, hpb_eq⟩
    rw [← hpb]
    exact haux u hu ha hpa (hinv.hsconn a b (hpa_eq.trans hu) (hpb_eq.trans hv)) hb
  have hX_alt := r4_X_alt hd0N_M (by omega) d₀ hd0_int hfc0 hpY_fm
  have hstarM : ∃ sL sR : PairPos mX mY,
      pairAt X Y sL = .target ∧ pairAt X Y sR = .target ∧
      leftSpan mX mY sL + rightSpan mX mY sR + 1 ≤ mY - pY :=
    ⟨.inr ⟨j_st, by omega⟩, .inr ⟨j_st + pY, hj_st⟩, hYj_st,
      (hpY_fm j_st hj_st).symm.trans hYj_st, by dsimp [leftSpan, rightSpan]; omega⟩
  have hb_reduce : ∀ {c : Fin q},
      (∀ u : PairPos mX mY, pairAt X Y u = .col c → ShellReach2 X Y dstar u) →
      Blocks X Y c → Blocks X' Y' c :=
    fun hrc hb => universal_blocks_transfer (M := mY - pY)
      hinv.hmin hnq_new hinv.hsconn
      (by omega) (by omega) (fun i hi => by dsimp [X', r4X']; split; rfl; omega)
      (fun k hk => by
        have h := hX_alt ⟨mX - pY - 1 - k, by omega⟩ (by dsimp; omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨mX - pY - 1 - k + pY, by omega⟩ : Fin mX) = ⟨mX - 1 - k, by omega⟩)] at h)
      (Nat.le_refl _) (by omega) (fun _ _ => rfl)
      (fun k hk => by
        have h := hpY_fm (mY - pY - 1 - k) (by omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨mY - pY - 1 - k + pY, by omega⟩ : Fin mY) = ⟨mY - 1 - k, by omega⟩)] at h)
      hstarM hrc hb
  have hs_inv : SoftTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ :=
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
  rcases softTwoSidedInv_to_inv_or_false hs_inv with hf | hstrict
  · exact Or.inl hf
  · exact Or.inr ⟨mX - pY, mY - pY, X', Y', by omega, hstrict⟩

end WordOverlapProofs.Pair
