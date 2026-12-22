/-
  Purpose:
    Bridge from `2 × 2` correlation matrices (`CorrMatrix`, `Component`,
    `G2Edge`, `Realizable`) to the masked-word boundary-shell framework,
    reducing `g2_three_degenerate` and `pair_saturation_q4` to
    `EqLenBlockedBound`.

  Main exports:
    - `ColorConn`, `ColorConn.swap`, `ColorConn.rev`
    - `EqLenBlockedBoundAt`, `EqLenBlockedBound`
    - `pair_g2_three_degenerate_of_bound`
    - `pair_saturation_q4_of_bound`

  Key idea:
    Assign each component its colour or target symbol via `projX`/`projY`,
    lifting `1`-bit equalities to overlap edges and `0`-shifts to blocking
    shifts, then greedily extend a partial `4`-colouring in non-decreasing
    `compMinDist` order.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.HypergraphDefs
import WordOverlapProofs.Pair.MinDist
import WordOverlapProofs.Pair.ShellClosure

namespace WordOverlapProofs.Pair

/-! ### Part 1: Realizability Helpers and Finite Slot/Component Encoding -/

private theorem pos_of_realizable {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) : 0 < m := by
  cases m with
  | zero =>
    rcases hreal with ⟨X, Y, hne, _⟩
    exact False.elim (hne (funext fun i => Fin.elim0 i))
  | succ _ => exact Nat.zero_lt_succ _

private theorem self_zero_eq_true {m q : Nat} (W : Word m q) (hm : 0 < m) :
    overlapMatch W W ⟨0, hm⟩ = true :=
  overlapMatch_eq_true_iff.mpr fun j hj => by
    rw [show (⟨(⟨0, hm⟩ : Fin m).val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega)]

private theorem xx_zero_eq_true {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm : 0 < m) : M.xx ⟨0, hm⟩ = true := by
  rcases hreal with ⟨X, _, _, hM⟩
  change M.xx ⟨0, hm⟩ = true; rw [← hM]; exact self_zero_eq_true X hm

private theorem yy_zero_eq_true {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm : 0 < m) : M.yy ⟨0, hm⟩ = true := by
  rcases hreal with ⟨_, Y, _, hM⟩
  change M.yy ⟨0, hm⟩ = true; rw [← hM]; exact self_zero_eq_true Y hm

private theorem yx_zero_eq_false_of_realizable {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm : 0 < m) : M.yx ⟨0, hm⟩ = false := by
  have hswap : Realizable m q₀ M.swapWords :=
    realizable_of_sameCorrClass hreal (Or.inr (Or.inr (Or.inl rfl)))
  exact xy_zero_eq_false hswap hm

private def slotToFin {m : Nat} : Slot m → Fin (2 * m)
  | .inl i => ⟨i.val, by omega⟩
  | .inr j => ⟨m + j.val, by omega⟩

private def finToSlot {m : Nat} (k : Fin (2 * m)) : Slot m :=
  if hk : k.val < m then .inl ⟨k.val, hk⟩
  else .inr ⟨k.val - m, by omega⟩

private theorem finToSlot_slotToFin {m : Nat} (p : Slot m) : finToSlot (slotToFin p) = p := by
  cases p with
  | inl i =>
    simp [slotToFin, finToSlot, i.isLt]
  | inr j =>
    have hn : ¬ (m + j.val < m) := by omega
    simp only [slotToFin, finToSlot, hn, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp
    omega

private theorem compNonempty {m : Nat} {M : CorrMatrix m} (C : Component M) :
    ∃ p : Slot m, compOf M p = C :=
  Quotient.ind (motive := fun c => ∃ p : Slot m, compOf M p = c) (fun p => ⟨p, rfl⟩) C

private theorem compRepExists {m : Nat} (M : CorrMatrix m) (C : Component M) :
    ∃ k₀ : Nat,
      (∃ hk : k₀ < 2 * m, compOf M (finToSlot ⟨k₀, hk⟩) = C) ∧
      ∀ k : Nat, (∃ hk : k < 2 * m, compOf M (finToSlot ⟨k, hk⟩) = C) → k₀ ≤ k := by
  apply exists_min_nat
  rcases compNonempty C with ⟨p, hp⟩
  refine ⟨(slotToFin p).val, (slotToFin p).isLt, ?_⟩
  have hfin : (⟨(slotToFin p).val, (slotToFin p).isLt⟩ : Fin (2 * m)) = slotToFin p :=
    Fin.ext rfl
  rw [hfin, finToSlot_slotToFin, hp]

private noncomputable def compRep {m : Nat} (M : CorrMatrix m) (C : Component M) : Fin (2 * m) :=
  ⟨Classical.choose (compRepExists M C),
    Classical.choose (Classical.choose_spec (compRepExists M C)).1⟩

private theorem compOf_compRep {m : Nat} (M : CorrMatrix m) (C : Component M) :
    compOf M (finToSlot (compRep M C)) = C :=
  Classical.choose_spec (Classical.choose_spec (compRepExists M C)).1

private theorem compRep_injective {m : Nat} {M : CorrMatrix m} {C₁ C₂ : Component M}
    (h : compRep M C₁ = compRep M C₂) : C₁ = C₂ := by
  have h1 := compOf_compRep M C₁
  have h2 := compOf_compRep M C₂
  rw [h] at h1
  exact h1.symm.trans h2

private theorem compMinDistExists {m : Nat} (M : CorrMatrix m) (C : Component M) :
    ∃ d₀ : Nat,
      (∃ p : Slot m, compOf M p = C ∧ slotPosDist m p = d₀) ∧
      ∀ d : Nat, (∃ p : Slot m, compOf M p = C ∧ slotPosDist m p = d) → d₀ ≤ d := by
  apply exists_min_nat
  rcases compNonempty C with ⟨p, hp⟩
  exact ⟨slotPosDist m p, p, hp, rfl⟩

private noncomputable def compMinDist {m : Nat} (M : CorrMatrix m) (C : Component M) : Nat :=
  Classical.choose (compMinDistExists M C)

private theorem compMinDist_achieved {m : Nat} (M : CorrMatrix m) (C : Component M) :
    ∃ p : Slot m, compOf M p = C ∧ slotPosDist m p = compMinDist M C :=
  (Classical.choose_spec (compMinDistExists M C)).1

private theorem compMinDist_le {m : Nat} (M : CorrMatrix m) {C : Component M} {p : Slot m}
    (hp : compOf M p = C) : compMinDist M C ≤ slotPosDist m p :=
  (Classical.choose_spec (compMinDistExists M C)).2 (slotPosDist m p) ⟨p, hp, rfl⟩

private theorem minDistLeComp_iff_compMinDist_le {m : Nat} {M : CorrMatrix m} (N C : Component M) :
    minDistLeComp M N C ↔ compMinDist M N ≤ compMinDist M C := by
  constructor
  · intro hmd
    rcases compMinDist_achieved M C with ⟨p, hpC, hpd⟩
    rcases hmd p hpC with ⟨q, hqN, hqp⟩
    have hNd := compMinDist_le M hqN
    omega
  · intro hle p hpC
    rcases compMinDist_achieved M N with ⟨q, hqN, hqd⟩
    have hCd := compMinDist_le M hpC
    exact ⟨q, hqN, by omega⟩

/-! ### Part 2: Component-Constant Projection to Masked Word Pairs -/

private def projX {m q : Nat} (M : CorrMatrix m) (symOf : Component M → MaskedSym q) : MaskedWord m q :=
  fun i => symOf (compOf M (.inl i))

private def projY {m q : Nat} (M : CorrMatrix m) (symOf : Component M → MaskedSym q) : MaskedWord m q :=
  fun j => symOf (compOf M (.inr j))

private theorem pairAt_proj {m q : Nat} (M : CorrMatrix m) (symOf : Component M → MaskedSym q)
    (u : PairPos m m) : pairAt (projX M symOf) (projY M symOf) u = symOf (compOf M u) := by
  cases u <;> rfl

private theorem pairPosDist_eq_slotPosDist {m : Nat} (u : PairPos m m) :
    pairPosDist m m u = slotPosDist m u := by
  cases u <;> rfl

/-- Connectivity within slots of colour `c` through exact full-match edges `G_F`. -/
inductive ColorConn {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (c : Fin q) :
    PairPos mX mY → PairPos mX mY → Prop where
  | refl (u : PairPos mX mY) : pairAt X Y u = .col c → ColorConn X Y c u u
  | step {u v w : PairPos mX mY} : ColorConn X Y c u v → OverlapEdge X Y v w →
      pairAt X Y w = .col c → ColorConn X Y c u w

/-- Word-swap symmetry for colour connectivity `ColorConn`. -/
theorem ColorConn.swap {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    {u v : PairPos mX mY} (hc : ColorConn X Y c u v) : ColorConn Y X c u.swap v.swap := by
  induction hc with
  | refl h => exact ColorConn.refl _ (by rw [pairAt_swap]; exact h)
  | step _ he hw ih => exact ColorConn.step ih he.swap (by rw [pairAt_swap]; exact hw)

/-- Simultaneous reversal symmetry for colour connectivity `ColorConn`. -/
theorem ColorConn.rev {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    {u v : PairPos mX mY} (hc : ColorConn X Y c u v) :
    ColorConn X.reverse Y.reverse c u.rev v.rev := by
  induction hc with
  | refl h => exact ColorConn.refl _ (by rw [pairAt_rev]; exact h)
  | step _ he hw ih => exact ColorConn.step ih he.rev (by rw [pairAt_rev]; exact hw)

private theorem selfOverlap_projX_of_xx {m q : Nat} (M : CorrMatrix m) (symOf : Component M → MaskedSym q)
    {s : Fin m} (hxx : M.xx s = true) : SelfOverlap (projX M symOf) s.val := by
  intro j hj
  have hj' : s.val + j < m := by omega
  have hidx : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
  rw [projX, hidx]
  apply congrArg symOf
  apply Quotient.sound
  exact SameComp.step ⟨.XX, s, j, hj', hxx, Or.inr ⟨rfl, rfl⟩⟩ (SameComp.refl _)

private theorem selfOverlap_projY_of_yy {m q : Nat} (M : CorrMatrix m) (symOf : Component M → MaskedSym q)
    {s : Fin m} (hyy : M.yy s = true) : SelfOverlap (projY M symOf) s.val := by
  intro j hj
  have hj' : s.val + j < m := by omega
  have hidx : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
  rw [projY, hidx]
  apply congrArg symOf
  apply Quotient.sound
  exact SameComp.step ⟨.YY, s, j, hj', hyy, Or.inr ⟨rfl, rfl⟩⟩ (SameComp.refl _)

private theorem crossOverlap_proj_of_xy {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q)
    {s : Fin m} (hxy : M.xy s = true) :
    CrossOverlap (projX M symOf) (projY M symOf) (s.val : Int) := by
  constructor
  · intro _ hs0
    have hm : 0 < m := pos_of_realizable hreal
    have hs_fin : s = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
    rw [hs_fin, xy_zero_eq_false hreal hm] at hxy
    exact Bool.noConfusion hxy
  · intro x hx y hy hrel
    have hxsy : x = s.val + y := by omega
    have hj : s.val + y < m := by omega
    have hx_eq : (⟨x, hx⟩ : Fin m) = ⟨s.val + y, hj⟩ := Fin.ext hxsy
    rw [projX, hx_eq]
    apply congrArg symOf
    apply Quotient.sound
    exact SameComp.step ⟨.XY, s, y, hj, hxy, Or.inl ⟨rfl, rfl⟩⟩ (SameComp.refl _)

private theorem crossOverlap_proj_of_yx {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q)
    {s : Fin m} (hyx : M.yx s = true) :
    CrossOverlap (projX M symOf) (projY M symOf) (-(s.val : Int)) := by
  constructor
  · intro _ hs0
    have hm : 0 < m := pos_of_realizable hreal
    have hs_fin : s = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
    rw [hs_fin, yx_zero_eq_false_of_realizable hreal hm] at hyx
    exact Bool.noConfusion hyx
  · intro x hx y hy hrel
    have hysx : y = s.val + x := by omega
    have hj : s.val + x < m := by omega
    have hy_eq : (⟨y, hy⟩ : Fin m) = ⟨s.val + x, hj⟩ := Fin.ext hysx
    rw [projY, hy_eq]
    apply congrArg symOf
    apply Quotient.sound
    exact SameComp.step ⟨.YX, s, x, hj, hyx, Or.inr ⟨rfl, rfl⟩⟩ (SameComp.refl _)

private theorem oneBitStep_eq_or_overlapEdge {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q)
    {u v : Slot m} (hstep : OneBitStep M u v) :
    u = v ∨ OverlapEdge (projX M symOf) (projY M symOf) u v := by
  rcases hstep with ⟨E, s, j, hj, hbit, hpair⟩
  cases E with
  | XX =>
    by_cases hs0 : s.val = 0
    · left
      have heq : (alignedSlots .XX s j hj).1 = (alignedSlots .XX s j hj).2 := by
        apply congrArg Sum.inl; apply Fin.ext; dsimp [alignedSlots]; omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [heq]
    · right
      left
      refine ⟨⟨j, by omega⟩, ⟨s.val + j, hj⟩, s.val, Nat.pos_of_ne_zero hs0,
        selfOverlap_projX_of_xx M symOf hbit, by dsimp; omega, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | YY =>
    by_cases hs0 : s.val = 0
    · left
      have heq : (alignedSlots .YY s j hj).1 = (alignedSlots .YY s j hj).2 := by
        apply congrArg Sum.inr; apply Fin.ext; dsimp [alignedSlots]; omega
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [heq]
    · right
      right; left
      refine ⟨⟨j, by omega⟩, ⟨s.val + j, hj⟩, s.val, Nat.pos_of_ne_zero hs0,
        selfOverlap_projY_of_yy M symOf hbit, by dsimp; omega, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | XY =>
    right; right; right
    refine ⟨⟨s.val + j, hj⟩, ⟨j, by omega⟩, (s.val : Int),
      crossOverlap_proj_of_xy hreal symOf hbit, by dsimp; omega, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  | YX =>
    right; right; right
    refine ⟨⟨j, by omega⟩, ⟨s.val + j, hj⟩, -(s.val : Int),
      crossOverlap_proj_of_yx hreal symOf hbit, by dsimp; omega, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

private theorem sameComp_lift {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q)
    {R : Slot m → Prop} {Q : Slot m → Prop}
    (hstep_lift : ∀ {a b : Slot m}, R a → Q b →
      OverlapEdge (projX M symOf) (projY M symOf) a b → R b)
    {u v : Slot m} (hsame : SameComp M u v) (hru : R u) (hqu : Q u)
    (hQ_comp : ∀ {a b : Slot m}, compOf M a = compOf M b → Q a → Q b) :
    R v := by
  induction hsame with
  | refl _ => exact hru
  | @step a b _ hstep _ ih =>
    have hqb := hQ_comp (Quotient.sound (SameComp.step hstep (SameComp.refl _))) hqu
    have hrb : R b := by
      rcases oneBitStep_eq_or_overlapEdge hreal symOf hstep with rfl | hedge
      · exact hru
      · exact hstep_lift hru hqb hedge
    exact ih hrb hqb

private theorem targetConn_of_sameComp {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q)
    {u v : Slot m} (hu : symOf (compOf M u) = .target) (hsame : SameComp M u v) :
    TargetConn (projX M symOf) (projY M symOf) u v :=
  sameComp_lift hreal symOf
    (fun ha hb he => TargetConn.step ha he (by rw [pairAt_proj]; exact hb))
    hsame (TargetConn.refl u (by rw [pairAt_proj]; exact hu)) hu (fun heq h => by rwa [← heq])

private theorem colorConn_of_sameComp {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q) (c : Fin q)
    {u v : Slot m} (hu : symOf (compOf M u) = .col c) (hsame : SameComp M u v) :
    ColorConn (projX M symOf) (projY M symOf) c u v :=
  sameComp_lift hreal symOf
    (fun ha hb he => ColorConn.step ha he (by rw [pairAt_proj]; exact hb))
    hsame (ColorConn.refl u (by rw [pairAt_proj]; exact hu)) hu (fun heq h => by rwa [← heq])

private theorem shellReach2_of_compMinDist_le {m q₀ q dstar : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q)
    {u : Slot m} (hnq : symOf (compOf M u) ≠ .hole)
    (hle : compMinDist M (compOf M u) ≤ dstar) :
    ShellReach2 (projX M symOf) (projY M symOf) dstar u := by
  rcases compMinDist_achieved M (compOf M u) with ⟨v, hv_comp, hv_dist⟩
  have hv_nq : symOf (compOf M v) ≠ .hole := by rw [hv_comp]; exact hnq
  exact sameComp_lift hreal symOf
    (fun ha hb he => ShellReach2.step _ _ ha he (by rw [pairAt_proj]; exact hb))
    (Quotient.exact hv_comp)
    (ShellReach2.shell v (by rw [pairAt_proj]; exact hv_nq) (by rw [pairPosDist_eq_slotPosDist, hv_dist]; exact hle))
    hv_nq (fun heq h => by rwa [← heq])

private theorem hasMinTargetDist_proj {m q : Nat} {M : CorrMatrix m}
    (symOf : Component M → MaskedSym q) {C : Component M}
    (hstar : ∀ D : Component M, symOf D = .target ↔ D = C) :
    HasMinTargetDist (projX M symOf) (projY M symOf) (compMinDist M C) := by
  constructor
  · rcases compMinDist_achieved M C with ⟨p, hpC, hpd⟩
    refine ⟨p, ?_, ?_⟩
    · rw [pairAt_proj, hpC]
      exact (hstar C).mpr rfl
    · rw [pairPosDist_eq_slotPosDist, hpd]
  · intro u hu
    rw [pairAt_proj] at hu
    have huC : compOf M u = C := (hstar (compOf M u)).mp hu
    rw [pairPosDist_eq_slotPosDist, ← huC]
    exact compMinDist_le M rfl

private theorem targetConn_proj {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q) {C : Component M}
    (hstar : ∀ D : Component M, symOf D = .target ↔ D = C)
    (u v : PairPos m m)
    (hu : pairAt (projX M symOf) (projY M symOf) u = .target)
    (hv : pairAt (projX M symOf) (projY M symOf) v = .target) :
    TargetConn (projX M symOf) (projY M symOf) u v := by
  rw [pairAt_proj] at hu hv
  have huC : compOf M u = C := (hstar (compOf M u)).mp hu
  have hvC : compOf M v = C := (hstar (compOf M v)).mp hv
  have hsame : SameComp M u v := Quotient.exact (huC.trans hvC.symm)
  exact targetConn_of_sameComp hreal symOf hu hsame

private theorem blocks_of_zeroShift {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → MaskedSym q)
    {E : Entry} {s : Fin m} (hzero : M.get E s = false) (c : Fin q)
    (hall : ∀ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      symOf (compOf M pair.1) ≠ .hole ∧
      symOf (compOf M pair.2) ≠ .hole ∧
      (symOf (compOf M pair.1) = symOf (compOf M pair.2) ∨
        (symOf (compOf M pair.1) = .target ∧ symOf (compOf M pair.2) = .col c) ∨
        (symOf (compOf M pair.1) = .col c ∧ symOf (compOf M pair.2) = .target)))
    (hex : ∃ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      (symOf (compOf M pair.1) = .target ∧ symOf (compOf M pair.2) = .col c) ∨
      (symOf (compOf M pair.1) = .col c ∧ symOf (compOf M pair.2) = .target)) :
    Blocks (projX M symOf) (projY M symOf) c := by
  have hself : ∀ {W : MaskedWord m q} {s : Fin m}
      (hs0 : s.val ≠ 0)
      (h1 : ∀ (j : Nat) (hj : s.val + j < m),
        W ⟨s.val + j, hj⟩ ≠ .hole ∧ W ⟨j, by omega⟩ ≠ .hole ∧
        (W ⟨s.val + j, hj⟩ = W ⟨j, by omega⟩ ∨
          (W ⟨s.val + j, hj⟩ = .target ∧ W ⟨j, by omega⟩ = .col c) ∨
          (W ⟨s.val + j, hj⟩ = .col c ∧ W ⟨j, by omega⟩ = .target)))
      (h2 : ∃ (j : Nat) (hj : s.val + j < m),
        (W ⟨s.val + j, hj⟩ = .target ∧ W ⟨j, by omega⟩ = .col c) ∨
        (W ⟨s.val + j, hj⟩ = .col c ∧ W ⟨j, by omega⟩ = .target)),
      ∃ k, SelfBlocks W c k := by
    intro W s hs0 h1 h2
    refine ⟨s.val, Nat.pos_of_ne_zero hs0, s.isLt, ?_, ?_⟩
    · intro j hj
      have hj' : s.val + j < m := by omega
      rcases h1 j hj' with ⟨hnq1, hnq2, hrel⟩
      rw [show (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ from Fin.ext (by dsimp; omega)]
      refine ⟨hnq2, hnq1, ?_⟩
      rcases hrel with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr hsc.symm)
      · exact Or.inr (Or.inl hcs.symm)
    · rcases h2 with ⟨j, hj', hexj⟩
      refine ⟨j, by omega, ?_⟩
      rw [show (⟨j + s.val, by omega⟩ : Fin m) = ⟨s.val + j, hj'⟩ from Fin.ext (by dsimp; omega)]
      exact hexj.symm.imp And.symm And.symm
  have hm : 0 < m := pos_of_realizable hreal
  cases E with
  | XX =>
    exact Or.inl (hself (fun h0 => by
        change M.xx s = false at hzero
        rw [show s = ⟨0, hm⟩ from Fin.ext h0, xx_zero_eq_true hreal hm] at hzero
        exact Bool.noConfusion hzero)
      hall hex)
  | YY =>
    exact Or.inr (Or.inl (hself (fun h0 => by
        change M.yy s = false at hzero
        rw [show s = ⟨0, hm⟩ from Fin.ext h0, yy_zero_eq_true hreal hm] at hzero
        exact Bool.noConfusion hzero)
      hall hex))
  | XY =>
    refine Or.inr (Or.inr ⟨(s.val : Int), ?_, ?_⟩)
    · intro x hx y hy hrel
      rw [show (⟨x, hx⟩ : Fin m) = ⟨s.val + y, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hall y (by omega)
    · rcases hex with ⟨j, hj, hexj⟩
      exact ⟨s.val + j, hj, j, by omega, by omega, hexj⟩
  | YX =>
    refine Or.inr (Or.inr ⟨-(s.val : Int), ?_, ?_⟩)
    · intro x hx y hy hrel
      rw [show (⟨y, hy⟩ : Fin m) = ⟨s.val + x, by omega⟩ from Fin.ext (by dsimp; omega)]
      rcases hall x (by omega) with ⟨hnq1, hnq2, hrel'⟩
      refine ⟨hnq2, hnq1, ?_⟩
      rcases hrel' with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr hsc.symm)
      · exact Or.inr (Or.inl hcs.symm)
    · rcases hex with ⟨j, hj, hexj⟩
      exact ⟨j, by omega, s.val + j, hj, by omega, hexj.symm.imp And.symm And.symm⟩

/-! ### Part 3: Unified Square Pure-Word Ceiling (`EqLenBlockedBoundAt`) -/

/-- Equal-length blocked-colour target at fixed `(m, dstar)`:
    given `?`-free `(X, Y)` of length `m ≥ 2*d* + 3` (`d* ≥ 1`), connected `*`-component,
    shell reachability of all four candidate blocked colours `c₀..c₃` to `Shell`, and `ColorConn`
    on every non-blocked colour `c ∉ {c₀, c₁, c₂, c₃}`, four distinct colours cannot all
    admit blocking shifts. -/
def EqLenBlockedBoundAt (m dstar : Nat) : Prop :=
  ∀ {q : Nat} {X Y : MaskedWord m q},
    1 ≤ dstar →
    2 * dstar + 3 ≤ m →
    HasMinTargetDist X Y dstar →
    (∀ u : PairPos m m, pairAt X Y u ≠ .hole) →
    (∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v) →
    ∀ {D : Distinct4 q},
      (∀ u : PairPos m m, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u) →
      (∀ c : Fin q, ¬ D.mem c →
        ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
          ColorConn X Y c u v) →
      Blocked4 X Y D → False

/-- Global equal-length blocked-colour bound across all `(m, dstar)`. -/
def EqLenBlockedBound : Prop :=
  ∀ m dstar : Nat, EqLenBlockedBoundAt m dstar

/-- Complete equal-length boundary-shell ceiling combining `d* = 0`, `C_center`, and
    `EqLenBlockedBoundAt m dstar`. -/
private theorem eqLen_shell_at_most_three_of_bound {m q dstar : Nat}
    (hreg2 : EqLenBlockedBoundAt m dstar)
    {X Y : MaskedWord m q}
    (hmin : HasMinTargetDist X Y dstar)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {D : Distinct4 q}
    (hreach : ∀ u : PairPos m m, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, ¬ D.mem c →
      ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb : Blocked4 X Y D) : False := by
  by_cases hd0 : dstar = 0
  · subst hd0
    exact two_word_dstar_zero_of_blk_reach hmin hreach hb
  · have hd_pos : 1 ≤ dstar := Nat.pos_of_ne_zero hd0
    by_cases hm_le : m ≤ 2 * dstar + 2
    · have hvis : ∀ u : PairPos m m, pairAt X Y u ≠ .hole → ShellReach2 X Y dstar u := by
        intro u hnu
        refine ShellReach2.shell u hnu ?_
        cases u with
        | inl i => dsimp [pairPosDist, posDist]; omega
        | inr j => dsimp [pairPosDist, posDist]; omega
      exact two_word_shortShell_at_most_three hmin hm_le hm_le hvis hsconn hb
    · exact hreg2 hd_pos (by omega) hmin hnq hsconn hreach hcolconn hb

/-! ### Part 4: `M2_strong` and `g2_three_degenerate` Bridge Theorems -/

private theorem exists_three_of_no_four_distinct {α : Type} (d : α) (Q : α → Prop)
    (hno4 : ∀ a₀ a₁ a₂ a₃ : α,
      a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      Q a₀ → Q a₁ → Q a₂ → Q a₃ → False) :
    ∃ a₁ a₂ a₃ : α, ∀ x : α, Q x → x = a₁ ∨ x = a₂ ∨ x = a₃ := by
  by_cases h0 : ∃ a₀ : α, Q a₀
  · rcases h0 with ⟨a₀, ha₀⟩
    by_cases h1 : ∃ a₁ : α, a₁ ≠ a₀ ∧ Q a₁
    · rcases h1 with ⟨a₁, h10, ha₁⟩
      by_cases h2 : ∃ a₂ : α, a₂ ≠ a₀ ∧ a₂ ≠ a₁ ∧ Q a₂
      · rcases h2 with ⟨a₂, h20, h21, ha₂⟩
        refine ⟨a₀, a₁, a₂, fun x hx => ?_⟩
        exact Classical.byContradiction fun hno =>
          hno4 a₀ a₁ a₂ x h10.symm h20.symm (fun h => hno (Or.inl h.symm))
            h21.symm (fun h => hno (Or.inr (Or.inl h.symm)))
            (fun h => hno (Or.inr (Or.inr h.symm))) ha₀ ha₁ ha₂ hx
      · refine ⟨a₀, a₁, a₁, fun x hx => ?_⟩
        exact Classical.byContradiction fun hno =>
          h2 ⟨x, fun h => hno (Or.inl h), fun h => hno (Or.inr (Or.inl h)), hx⟩
    · refine ⟨a₀, a₀, a₀, fun x hx => ?_⟩
      exact Classical.byContradiction fun hno =>
        h1 ⟨x, fun h => hno (Or.inl h), hx⟩
  · refine ⟨d, d, d, fun x hx => absurd ⟨x, hx⟩ h0⟩

open Classical in
private noncomputable def m2SymOf {m : Nat} (M : CorrMatrix m) (C D : Component M) :
    MaskedSym (2 * m) :=
  if D = C then .target else .col (compRep M D)

private theorem m2SymOf_star_iff {m : Nat} (M : CorrMatrix m) (C D : Component M) :
    m2SymOf M C D = .target ↔ D = C := by
  unfold m2SymOf
  by_cases h : D = C <;> simp [h]

private theorem blocks_of_g2Edge {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) {C N : Component M} (hedge : G2Edge M C N) :
    Blocks (projX M (m2SymOf M C)) (projY M (m2SymOf M C)) (compRep M N) := by
  rcases hedge with ⟨hne, E, s, hzero, ⟨j₀, hj₀, hne₀⟩, hall⟩
  have hsym_nq : ∀ D, m2SymOf M C D ≠ .hole := by
    intro D
    unfold m2SymOf
    split <;> intro h <;> cases h
  refine blocks_of_zeroShift hreal (m2SymOf M C) hzero (compRep M N) ?_ ?_
  · intro j hj
    refine ⟨hsym_nq _, hsym_nq _, ?_⟩
    rcases hall j hj with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (congrArg (m2SymOf M C) heq)
    · right; left
      unfold m2SymOf
      simp [h1, h2, hne.symm]
    · right; right
      unfold m2SymOf
      simp [h1, h2, hne.symm]
  · refine ⟨j₀, hj₀, ?_⟩
    rcases hall j₀ hj₀ with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd heq hne₀
    · left
      unfold m2SymOf
      simp [h1, h2, hne.symm]
    · right
      unfold m2SymOf
      simp [h1, h2, hne.symm]

/-- `M2_strong` for component `C` reduced to `EqLenBlockedBoundAt m (compMinDist M C)`. -/
private theorem pair_minDist_deg_le_three_of_bound {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (C : Component M)
    (hreg2 : EqLenBlockedBoundAt m (compMinDist M C)) :
    ∃ N₁ N₂ N₃ : Component M, ∀ N : Component M,
      G2Edge M C N → minDistLeComp M N C → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  have h3 := exists_three_of_no_four_distinct C (fun N => G2Edge M C N ∧ minDistLeComp M N C)
    (fun N₀ N₁ N₂ N₃ h01 h02 h03 h12 h13 h23 ⟨he0, hmd0⟩ ⟨he1, hmd1⟩ ⟨he2, hmd2⟩ ⟨he3, hmd3⟩ => by
      let symOf := m2SymOf M C
      let X := projX M symOf
      let Y := projY M symOf
      have hstar : ∀ D, symOf D = .target ↔ D = C := m2SymOf_star_iff M C
      have hmin : HasMinTargetDist X Y (compMinDist M C) := hasMinTargetDist_proj symOf hstar
      have hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole := by
        intro u
        rw [pairAt_proj]
        dsimp [symOf, m2SymOf]
        split <;> intro h <;> cases h
      have hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target →
          TargetConn X Y u v := targetConn_proj hreal symOf hstar
      have hcol_comp : ∀ {u : PairPos m m} {c : Fin (2 * m)},
          pairAt X Y u = .col c → compOf M u ≠ C ∧ compRep M (compOf M u) = c := by
        intro u c hu
        rw [pairAt_proj] at hu
        dsimp [symOf, m2SymOf] at hu
        by_cases hC : compOf M u = C
        · simp [hC] at hu
        · simp only [hC, ↓reduceIte] at hu
          exact ⟨hC, MaskedSym.col_inj hu⟩
      have hrep_ne : ∀ {A B : Component M}, A ≠ B → compRep M A ≠ compRep M B :=
        fun hne heq => hne (compRep_injective heq)
      have hreach : ∀ u : PairPos m m,
          (pairAt X Y u = .col (compRep M N₀) ∨ pairAt X Y u = .col (compRep M N₁) ∨
           pairAt X Y u = .col (compRep M N₂) ∨ pairAt X Y u = .col (compRep M N₃)) →
          ShellReach2 X Y (compMinDist M C) u := by
        intro u hu
        have hcomp_dist : compMinDist M (compOf M u) ≤ compMinDist M C := by
          rcases hu with hu0 | hu1 | hu2 | hu3
          · rcases hcol_comp hu0 with ⟨_, hrep⟩
            rw [compRep_injective hrep]
            exact (minDistLeComp_iff_compMinDist_le N₀ C).mp hmd0
          · rcases hcol_comp hu1 with ⟨_, hrep⟩
            rw [compRep_injective hrep]
            exact (minDistLeComp_iff_compMinDist_le N₁ C).mp hmd1
          · rcases hcol_comp hu2 with ⟨_, hrep⟩
            rw [compRep_injective hrep]
            exact (minDistLeComp_iff_compMinDist_le N₂ C).mp hmd2
          · rcases hcol_comp hu3 with ⟨_, hrep⟩
            rw [compRep_injective hrep]
            exact (minDistLeComp_iff_compMinDist_le N₃ C).mp hmd3
        exact shellReach2_of_compMinDist_le hreal symOf (by rw [← pairAt_proj M symOf]; exact hnq u) hcomp_dist
      have hcolconn : ∀ c : Fin (2 * m), ¬ ({
            c₀ := compRep M N₀, c₁ := compRep M N₁, c₂ := compRep M N₂, c₃ := compRep M N₃
            h01 := hrep_ne h01, h02 := hrep_ne h02, h03 := hrep_ne h03
            h12 := hrep_ne h12, h13 := hrep_ne h13, h23 := hrep_ne h23 } : Distinct4 (2 * m)).mem c →
          ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
            ColorConn X Y c u v := by
        intro c _ u v hu hv
        rcases hcol_comp hu with ⟨_, hru⟩
        rcases hcol_comp hv with ⟨_, hrv⟩
        have hcomp_eq : compOf M u = compOf M v := compRep_injective (hru.trans hrv.symm)
        exact colorConn_of_sameComp hreal symOf c (by rw [← pairAt_proj M symOf]; exact hu) (Quotient.exact hcomp_eq)
      exact eqLen_shell_at_most_three_of_bound hreg2 hmin hnq hsconn
        (D := ⟨compRep M N₀, compRep M N₁, compRep M N₂, compRep M N₃,
          hrep_ne h01, hrep_ne h02, hrep_ne h03, hrep_ne h12, hrep_ne h13, hrep_ne h23⟩)
        hreach hcolconn
        ⟨blocks_of_g2Edge hreal he0, blocks_of_g2Edge hreal he1,
         blocks_of_g2Edge hreal he2, blocks_of_g2Edge hreal he3⟩)
  rcases h3 with ⟨N₁, N₂, N₃, hbound⟩
  exact ⟨N₁, N₂, N₃, fun N he hmd => hbound N ⟨he, hmd⟩⟩

/-- Reduction of `g2_three_degenerate` at length `m` to `∀ dstar, EqLenBlockedBoundAt m dstar`. -/
theorem pair_g2_three_degenerate_of_bound {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    (hreg2 : ∀ dstar : Nat, EqLenBlockedBoundAt m dstar)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ :=
  g2_three_degenerate_of_m2_strong (fun C => pair_minDist_deg_le_three_of_bound hreal C (hreg2 _)) S hne

/-! ### Part 5: Direct Greedy `4`-Colouring Reduction for `pair_saturation_q4` -/

/-- Partial `4`-colouring invariant on a subset `P` of components of `M`:
    every `0`-shift whose disagreeing component pairs all lie in `P × P` already has at
    least one disagreeing aligned pair receiving distinct colours in `Fin 4`. -/
private def ValidPartialColoring {m : Nat} (M : CorrMatrix m)
    (P : Component M → Prop) (c : Component M → Fin 4) : Prop :=
  ∀ (E : Entry) (s : Fin m),
    M.get E s = false →
    (∀ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      compOf M pair.1 ≠ compOf M pair.2 →
      P (compOf M pair.1) ∧ P (compOf M pair.2)) →
    ∃ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      c (compOf M pair.1) ≠ c (compOf M pair.2)

private theorem validPartialColoring_empty {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (c : Component M → Fin 4) :
    ValidPartialColoring M (fun _ => False) c := by
  intro E s hzero hin
  rcases (realizable_iff_validColoring M).mp hreal with ⟨_, _, hcol_zero⟩
  rcases hcol_zero E s hzero with ⟨j, hj, hdiff⟩
  have hcomp_ne : compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 := by
    intro heq
    apply hdiff
    exact congrArg _ heq
  exact False.elim (hin j hj hcomp_ne).1

private theorem realizable_four_of_validPartialColoring_all {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) {c : Component M → Fin 4}
    (hall : ValidPartialColoring M (fun _ => True) c) :
    Realizable m 4 M := by
  apply (realizable_iff_validColoring M).mpr
  refine ⟨c, ?_, ?_⟩
  · have hm : 0 < m := pos_of_realizable hreal
    have hxy0 : M.get .XY ⟨0, hm⟩ = false := xy_zero_eq_false hreal hm
    rcases hall .XY ⟨0, hm⟩ hxy0 (fun _ _ _ => ⟨trivial, trivial⟩) with ⟨j, hj, hdiff⟩
    have hj_lt : j < m := by dsimp at hj; omega
    have h1 : (alignedSlots .XY ⟨0, hm⟩ j hj).1 = .inl ⟨j, hj_lt⟩ := by
      apply congrArg Sum.inl; apply Fin.ext; dsimp [alignedSlots]; omega
    have h2 : (alignedSlots .XY ⟨0, hm⟩ j hj).2 = .inr ⟨j, hj_lt⟩ := by
      apply congrArg Sum.inr; apply Fin.ext; rfl
    dsimp at hdiff
    rw [h1, h2] at hdiff
    exact ⟨⟨j, hj_lt⟩, hdiff⟩
  · intro E s hzero
    exact hall E s hzero (fun _ _ _ => ⟨trivial, trivial⟩)

open Classical in
private noncomputable def extSymOf {m : Nat} (M : CorrMatrix m)
    (P : Component M → Prop) (c : Component M → Fin 4) (C D : Component M) :
    MaskedSym (4 + 2 * m) :=
  if D = C then .target
  else if P D then .col ⟨(c D).val, by omega⟩
  else .col ⟨4 + (compRep M D).val, by omega⟩

private theorem extSymOf_star_iff {m : Nat} (M : CorrMatrix m)
    (P : Component M → Prop) (c : Component M → Fin 4) (C D : Component M) :
    extSymOf M P c C D = .target ↔ D = C := by
  unfold extSymOf
  by_cases hC : D = C
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    by_cases hP : P D <;> simp [hP]

/-- Every `extSymOf` symbol is non-hole. -/
private theorem extSymOf_ne_hole {m : Nat} (M : CorrMatrix m)
    (P : Component M → Prop) (c : Component M → Fin 4) (C D : Component M) :
    extSymOf M P c C D ≠ .hole := by
  unfold extSymOf
  by_cases hC : D = C
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    by_cases hP : P D <;> simp [hP]

/-- Any slot mapped by `extSymOf` to a colour `< 4` lies in the already-coloured set `P`. -/
private theorem extSymOf_col_lt4_mem {m : Nat} {M : CorrMatrix m}
    {P : Component M → Prop} {c : Component M → Fin 4} {C : Component M}
    {u : PairPos m m} {col : Fin (4 + 2 * m)}
    (hu : pairAt (projX M (extSymOf M P c C)) (projY M (extSymOf M P c C)) u = .col col)
    (hlt : col.val < 4) : P (compOf M u) := by
  rw [pairAt_proj] at hu
  unfold extSymOf at hu
  by_cases hC : compOf M u = C
  · simp [hC] at hu
  · simp only [hC, ↓reduceIte] at hu
    by_cases hP : P (compOf M u)
    · exact hP
    · simp only [hP, ↓reduceIte] at hu
      have hv := congrArg Fin.val (MaskedSym.col_inj hu)
      dsimp at hv
      omega

/-- Any slot carrying a colour `≥ 4` under `extSymOf` shares the same component as any other slot
    of that colour, yielding a `ColorConn` path. -/
private theorem extSymOf_colorConn_ge4 {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    {P : Component M → Prop} {c : Component M → Fin 4} {C : Component M}
    {col : Fin (4 + 2 * m)} (hge4 : 4 ≤ col.val)
    {u v : PairPos m m}
    (hu : pairAt (projX M (extSymOf M P c C)) (projY M (extSymOf M P c C)) u = .col col)
    (hv : pairAt (projX M (extSymOf M P c C)) (projY M (extSymOf M P c C)) v = .col col) :
    ColorConn (projX M (extSymOf M P c C)) (projY M (extSymOf M P c C)) col u v := by
  have hrep_of : ∀ {w : PairPos m m},
      pairAt (projX M (extSymOf M P c C)) (projY M (extSymOf M P c C)) w = .col col →
      4 + (compRep M (compOf M w)).val = col.val := by
    intro w hw
    rw [pairAt_proj] at hw
    unfold extSymOf at hw
    by_cases hC : compOf M w = C
    · simp [hC] at hw
    · simp only [hC, ↓reduceIte] at hw
      by_cases hP : P (compOf M w)
      · simp only [hP, ↓reduceIte] at hw
        have hv' := congrArg Fin.val (MaskedSym.col_inj hw)
        have hfin4 := (c (compOf M w)).isLt
        dsimp at hv'
        omega
      · simp only [hP, ↓reduceIte] at hw
        have hv' := congrArg Fin.val (MaskedSym.col_inj hw)
        dsimp at hv'
        exact hv'
  have hru := hrep_of hu
  have hrv := hrep_of hv
  have hcomp_eq : compOf M u = compOf M v := compRep_injective (Fin.ext (by omega))
  exact colorConn_of_sameComp hreal (extSymOf M P c C) col
    (by rw [← pairAt_proj M (extSymOf M P c C)]; exact hu) (Quotient.exact hcomp_eq)

open Classical in
/-- Extract a monochromatic `0`-shift in `P ∪ {C}` when extending `c` by `cv` fails. -/
private theorem exists_monotone_zeroShift_of_not_valid {m : Nat} {M : CorrMatrix m}
    {P : Component M → Prop} {c : Component M → Fin 4} {C : Component M} {cv : Fin 4}
    (hfail : ¬ ValidPartialColoring M (fun D => P D ∨ D = C) (fun D => if D = C then cv else c D)) :
    ∃ (E : Entry) (s : Fin m),
      M.get E s = false ∧
      (∀ (j : Nat) (hj : s.val + j < m),
        compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
        (P (compOf M (alignedSlots E s j hj).1) ∨ compOf M (alignedSlots E s j hj).1 = C) ∧
        (P (compOf M (alignedSlots E s j hj).2) ∨ compOf M (alignedSlots E s j hj).2 = C)) ∧
      (∀ (j : Nat) (hj : s.val + j < m),
        (if compOf M (alignedSlots E s j hj).1 = C then cv else c (compOf M (alignedSlots E s j hj).1)) =
        (if compOf M (alignedSlots E s j hj).2 = C then cv else c (compOf M (alignedSlots E s j hj).2))) := by
  apply Classical.byContradiction
  intro hno_wit
  apply hfail
  intro E s hzero hin
  exact Classical.byContradiction fun hno_diff =>
    hno_wit ⟨E, s, hzero, hin, fun j hj =>
      Classical.byContradiction fun hne => hno_diff ⟨j, hj, hne⟩⟩

open Classical in
/-- If colouring `C` with `cv : Fin 4` violates `ValidPartialColoring`, then `cv` blocks `C` in `extSymOf`. -/
private theorem extSymOf_blocks_of_fail {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    {P : Component M → Prop} {c : Component M → Fin 4}
    (hvalid : ValidPartialColoring M P c)
    {C : Component M} (hnot : ¬ P C) {cv : Fin 4}
    (hfail : ¬ ValidPartialColoring M (fun D => P D ∨ D = C) (fun D => if D = C then cv else c D)) :
    Blocks (projX M (extSymOf M P c C)) (projY M (extSymOf M P c C)) ⟨cv.val, by omega⟩ := by
  let symOf := extSymOf M P c C
  let colCv : Fin (4 + 2 * m) := ⟨cv.val, by omega⟩
  rcases exists_monotone_zeroShift_of_not_valid hfail with ⟨E, s, hzero, hin, hmono⟩
  have hstar_col_of_C : ∀ {j : Nat} (hj : s.val + j < m),
      compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
      (symOf (compOf M (alignedSlots E s j hj).1) = .target ∧
        symOf (compOf M (alignedSlots E s j hj).2) = .col colCv) ∨
      (symOf (compOf M (alignedSlots E s j hj).1) = .col colCv ∧
        symOf (compOf M (alignedSlots E s j hj).2) = .target) ∨
      (compOf M (alignedSlots E s j hj).1 ≠ C ∧
        compOf M (alignedSlots E s j hj).2 ≠ C ∧
        P (compOf M (alignedSlots E s j hj).1) ∧
        P (compOf M (alignedSlots E s j hj).2)) := by
    intro j hj hne_comp
    rcases hin j hj hne_comp with ⟨h1, h2⟩
    have heq_c := hmono j hj
    rcases h1 with hP1 | hC1
    · rcases h2 with hP2 | hC2
      · exact Or.inr (Or.inr ⟨fun h => hnot (h ▸ hP1), fun h => hnot (h ▸ hP2), hP1, hP2⟩)
      · have hne1C : compOf M (alignedSlots E s j hj).1 ≠ C := fun h => hnot (h ▸ hP1)
        simp only [hne1C, hC2, ↓reduceIte] at heq_c
        exact Or.inr (Or.inl ⟨by
          dsimp [symOf, extSymOf]; simp only [hne1C, hP1, ↓reduceIte]
          congr 1; exact Fin.ext (by dsimp [colCv]; exact congrArg Fin.val heq_c),
          by dsimp [symOf, extSymOf]; simp [hC2]⟩)
    · rcases h2 with hP2 | hC2
      · have hne2C : compOf M (alignedSlots E s j hj).2 ≠ C := fun h => hnot (h ▸ hP2)
        simp only [hC1, hne2C, ↓reduceIte] at heq_c
        exact Or.inl ⟨by dsimp [symOf, extSymOf]; simp [hC1], by
          dsimp [symOf, extSymOf]; simp only [hne2C, hP2, ↓reduceIte]
          congr 1; exact Fin.ext (by dsimp [colCv]; exact (congrArg Fin.val heq_c).symm)⟩
      · exact absurd (hC1.trans hC2.symm) hne_comp
  have hex_C : ∃ (j : Nat) (hj : s.val + j < m),
      (symOf (compOf M (alignedSlots E s j hj).1) = .target ∧
        symOf (compOf M (alignedSlots E s j hj).2) = .col colCv) ∨
      (symOf (compOf M (alignedSlots E s j hj).1) = .col colCv ∧
        symOf (compOf M (alignedSlots E s j hj).2) = .target) := by
    apply Classical.byContradiction
    intro hno_ex
    have hinP : ∀ (j : Nat) (hj : s.val + j < m),
        compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
        P (compOf M (alignedSlots E s j hj).1) ∧ P (compOf M (alignedSlots E s j hj).2) := by
      intro j hj hne_comp
      rcases hstar_col_of_C hj hne_comp with hsc | hcs | ⟨_, _, hP1, hP2⟩
      · exact absurd ⟨j, hj, Or.inl hsc⟩ hno_ex
      · exact absurd ⟨j, hj, Or.inr hcs⟩ hno_ex
      · exact ⟨hP1, hP2⟩
    rcases hvalid E s hzero hinP with ⟨j₀, hj₀, hdiff0⟩
    have hne0 : compOf M (alignedSlots E s j₀ hj₀).1 ≠ compOf M (alignedSlots E s j₀ hj₀).2 :=
      fun heq => hdiff0 (congrArg c heq)
    rcases hinP j₀ hj₀ hne0 with ⟨hP1, hP2⟩
    have heqc := hmono j₀ hj₀
    simp only [show compOf M (alignedSlots E s j₀ hj₀).1 ≠ C from fun h => hnot (h ▸ hP1),
               show compOf M (alignedSlots E s j₀ hj₀).2 ≠ C from fun h => hnot (h ▸ hP2),
               ↓reduceIte] at heqc
    exact hdiff0 heqc
  refine blocks_of_zeroShift hreal symOf hzero colCv ?_ hex_C
  intro j hj
  refine ⟨extSymOf_ne_hole M P c C _, extSymOf_ne_hole M P c C _, ?_⟩
  by_cases hcomp : compOf M (alignedSlots E s j hj).1 = compOf M (alignedSlots E s j hj).2
  · exact Or.inl (congrArg symOf hcomp)
  · rcases hstar_col_of_C hj hcomp with hsc | hcs | ⟨hne1C, hne2C, hP1, hP2⟩
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr hcs)
    · left
      have heqc := hmono j hj
      simp only [hne1C, hne2C, ↓reduceIte] at heqc
      dsimp [symOf, extSymOf]
      simp only [hne1C, hne2C, hP1, hP2, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; exact congrArg Fin.val heqc)

open Classical in
/-- Extend a partial `4`-colouring on `P` to `P ∪ {C}` whenever `EqLenBlockedBoundAt m (compMinDist M C)` holds. -/
private theorem extend_validPartialColoring_of_bound {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    {P : Component M → Prop} {c : Component M → Fin 4}
    (hvalid : ValidPartialColoring M P c)
    {C : Component M} (hnot : ¬ P C)
    (hle : ∀ D : Component M, P D → compMinDist M D ≤ compMinDist M C)
    (hreg2 : EqLenBlockedBoundAt m (compMinDist M C)) :
    ∃ cv : Fin 4,
      ValidPartialColoring M (fun D => P D ∨ D = C) (fun D => if D = C then cv else c D) := by
  apply Classical.byContradiction
  intro hno
  let symOf := extSymOf M P c C
  let X := projX M symOf
  let Y := projY M symOf
  let D4 : Distinct4 (4 + 2 * m) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
     by intro h; have := congrArg Fin.val h; dsimp at this; omega,
     by intro h; have := congrArg Fin.val h; dsimp at this; omega,
     by intro h; have := congrArg Fin.val h; dsimp at this; omega,
     by intro h; have := congrArg Fin.val h; dsimp at this; omega,
     by intro h; have := congrArg Fin.val h; dsimp at this; omega,
     by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole := fun u => by
    rw [pairAt_proj]; exact extSymOf_ne_hole M P c C (compOf M u)
  have hreach : ∀ u : PairPos m m, D4.symMem (pairAt X Y u) →
      ShellReach2 X Y (compMinDist M C) u := fun u hu => by
    have hP : P (compOf M u) := by
      rcases hu with h | h | h | h <;> exact extSymOf_col_lt4_mem h (by dsimp [D4]; omega)
    exact shellReach2_of_compMinDist_le hreal symOf
      (by rw [← pairAt_proj M symOf]; exact hnq u) (hle _ hP)
  have hcolconn : ∀ col : Fin (4 + 2 * m), ¬ D4.mem col →
      ∀ u v : PairPos m m, pairAt X Y u = .col col → pairAt X Y v = .col col →
        ColorConn X Y col u v := fun col hn u v hu hv => by
    have hge4 : 4 ≤ col.val := Classical.byContradiction fun hlt => by
      have hcases : col.val = 0 ∨ col.val = 1 ∨ col.val = 2 ∨ col.val = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · exact hn (Or.inl (Fin.ext (by dsimp [D4]; omega)))
      · exact hn (Or.inr (Or.inl (Fin.ext (by dsimp [D4]; omega))))
      · exact hn (Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [D4]; omega)))))
      · exact hn (Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp [D4]; omega)))))
    exact extSymOf_colorConn_ge4 hreal hge4 hu hv
  have hb_of_cv : ∀ cv : Fin 4, Blocks X Y ⟨cv.val, by omega⟩ :=
    fun cv => extSymOf_blocks_of_fail hreal hvalid hnot (fun hok => hno ⟨cv, hok⟩)
  exact eqLen_shell_at_most_three_of_bound hreg2
    (hasMinTargetDist_proj symOf (extSymOf_star_iff M P c C)) hnq
    (targetConn_proj hreal symOf (extSymOf_star_iff M P c C))
    (D := D4) hreach hcolconn
    ⟨hb_of_cv ⟨0, by decide⟩, hb_of_cv ⟨1, by decide⟩,
     hb_of_cv ⟨2, by decide⟩, hb_of_cv ⟨3, by decide⟩⟩

open Classical in
private noncomputable def countUncolored {m : Nat} (M : CorrMatrix m) (P : Component M → Prop) :
    Nat → Nat
  | 0 => 0
  | n + 1 =>
    countUncolored M P n +
      if hn : n < 2 * m then
        if P (compOf M (finToSlot ⟨n, hn⟩)) then 0 else 1
      else 0

open Classical in
private theorem countUncolored_lt_of_extend {m : Nat} (M : CorrMatrix m)
    {P P' : Component M → Prop} (hsub : ∀ D, P D → P' D)
    {C : Component M} (hnot : ¬ P C) (hP' : P' C) :
    ∀ n : Nat, (compRep M C).val < n →
      countUncolored M P' n < countUncolored M P n := by
  have step_le : ∀ k : Nat,
      (if hk : k < 2 * m then if P' (compOf M (finToSlot ⟨k, hk⟩)) then 0 else 1 else 0) ≤
      (if hk : k < 2 * m then if P (compOf M (finToSlot ⟨k, hk⟩)) then 0 else 1 else 0) := by
    intro k
    by_cases hk : k < 2 * m
    · simp only [hk, ↓reduceDIte]
      by_cases hp : P (compOf M (finToSlot ⟨k, hk⟩))
      · simp [hp, hsub _ hp]
      · by_cases hp' : P' (compOf M (finToSlot ⟨k, hk⟩)) <;> simp [hp, hp']
    · simp [hk]
  have hmono : ∀ n : Nat, countUncolored M P' n ≤ countUncolored M P n := fun n => by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ k ih => unfold countUncolored; have := step_le k; omega
  intro n
  induction n with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk
    unfold countUncolored
    by_cases heq : (compRep M C).val = k
    · have hk2m : k < 2 * m := by rw [← heq]; exact (compRep M C).isLt
      have hcomp : compOf M (finToSlot ⟨k, hk2m⟩) = C := by
        rw [show (⟨k, hk2m⟩ : Fin (2 * m)) = compRep M C from Fin.ext heq.symm]
        exact compOf_compRep M C
      have := hmono k
      simp only [hk2m, ↓reduceDIte, hcomp, hnot, hP', ↓reduceIte]
      omega
    · have := ih (by omega); have := step_le k; omega

open Classical in
private theorem pair_saturation_q4_loop {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    (hreg2 : ∀ dstar : Nat, EqLenBlockedBoundAt m dstar) :
    ∀ (cnt : Nat) (P : Component M → Prop) (c : Component M → Fin 4),
      countUncolored M P (2 * m) ≤ cnt →
      ValidPartialColoring M P c →
      (∀ D₁ D₂ : Component M, P D₁ → ¬ P D₂ → compMinDist M D₁ ≤ compMinDist M D₂) →
      Realizable m 4 M := by
  intro cnt
  induction cnt using Nat.strongRecOn with
  | ind cnt ih =>
    intro P c hcnt hvalid hord
    by_cases hall : ∀ D : Component M, P D
    · have hvalid_all : ValidPartialColoring M (fun _ => True) c := by
        intro E s hzero _
        exact hvalid E s hzero (fun _ _ _ => ⟨hall _, hall _⟩)
      exact realizable_four_of_validPartialColoring_all hreal hvalid_all
    · have hex_not : ∃ d : Nat, ∃ D : Component M, ¬ P D ∧ compMinDist M D = d := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro D
        exact Classical.byContradiction fun hn => hno ⟨compMinDist M D, D, hn, rfl⟩
      rcases exists_min_nat hex_not with ⟨d₀, ⟨C, hnotC, hdC⟩, hmin_un⟩
      have hle_P : ∀ D : Component M, P D → compMinDist M D ≤ compMinDist M C :=
        fun D hPD => hord D C hPD hnotC
      rcases extend_validPartialColoring_of_bound hreal hvalid hnotC hle_P (hreg2 _) with
        ⟨cv, hvalid'⟩
      let P' : Component M → Prop := fun D => P D ∨ D = C
      let c' : Component M → Fin 4 := fun D => if D = C then cv else c D
      have hcnt_lt : countUncolored M P' (2 * m) < countUncolored M P (2 * m) :=
        countUncolored_lt_of_extend M (P' := P') (fun _ h => Or.inl h) hnotC (Or.inr rfl) (2 * m) (compRep M C).isLt
      have hord' : ∀ D₁ D₂ : Component M, P' D₁ → ¬ P' D₂ → compMinDist M D₁ ≤ compMinDist M D₂ := by
        intro D₁ D₂ h1 h2
        have hnP2 : ¬ P D₂ := fun hp => h2 (Or.inl hp)
        have hC_le_D2 : compMinDist M C ≤ compMinDist M D₂ := by
          rw [hdC]
          exact hmin_un (compMinDist M D₂) ⟨D₂, hnP2, rfl⟩
        rcases h1 with hP1 | rfl
        · exact Nat.le_trans (hord D₁ C hP1 hnotC) hC_le_D2
        · exact hC_le_D2
      exact ih (countUncolored M P' (2 * m)) (by omega) P' c' (Nat.le_refl _) hvalid' hord'

/-- Direct reduction of `pair_saturation_q4` at length `m` (including all higher-arity
    hyperedges of `H(M)`) to `∀ dstar, EqLenBlockedBoundAt m dstar`. -/
theorem pair_saturation_q4_of_bound {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    (hreg2 : ∀ dstar : Nat, EqLenBlockedBoundAt m dstar) :
    Realizable m 4 M := by
  let P₀ : Component M → Prop := fun _ => False
  let c₀ : Component M → Fin 4 := fun _ => ⟨0, by decide⟩
  exact pair_saturation_q4_loop hreal hreg2 (countUncolored M P₀ (2 * m)) P₀ c₀
    (Nat.le_refl _) (validPartialColoring_empty hreal c₀) (fun _ _ h => False.elim h)

end WordOverlapProofs.Pair
