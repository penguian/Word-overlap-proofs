/-
  Formal bridge between 2x2 word correlation matrices (`CorrMatrix`, `Component`,
  `G2Edge`, `Realizable`) and the pure-word visibility-horizon framework
  (`PWord`, `HasMinStarDist2`, `Reach2`, `StarConn`, `Blocks2`).

  Provides:
    1. Component minimal representatives (`compRep`) and minimal boundary distances
       (`compMinDist`), matching `minDistLeComp`.
    2. Generic slot-level projection (`projX`, `projY`) lifting 1-bit equalities to
       `FullMatchEdge`, `StarConn`, `ColorConn`, and `Reach2`, and lifting `0`-shifts
       to `Blocks2`.
    3. Unconditional `M2_strong` in the centred regime (`pair_m2_strong_ccenter`).
    4. Exact reductions of `M2_strong`, `g2_three_degenerate`, and direct greedy
       `4`-colourability `pair_saturation_q4` (for all hyperedge arities) to the
       single pure-word square Regime 2 ceiling `SquareRegime2BoundAt m dstar`, plus
       unconditional closures for `m ≤ 4` (`pair_g2_three_degenerate_le_four` and
       `pair_saturation_q4_le_four`).

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.HypergraphDefs
import WordOverlapProofs.Pair.MinDist
import WordOverlapProofs.Pair.VisibilityHorizon

namespace WordOverlapProofs.Pair

/-! ### Part 1: Realizability Helpers and Finite Slot/Component Encoding -/

theorem pos_of_realizable {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) : 0 < m := by
  cases m with
  | zero =>
    rcases hreal with ⟨X, Y, hne, _⟩
    exact False.elim (hne (funext fun i => Fin.elim0 i))
  | succ _ => exact Nat.zero_lt_succ _

theorem xx_zero_eq_true {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm : 0 < m) : M.xx ⟨0, hm⟩ = true := by
  rcases hreal with ⟨X, _, _, hM⟩
  have hmatch : overlapMatch X X ⟨0, hm⟩ = true :=
    overlapMatch_eq_true_iff.mpr fun j hj => by
      have hi : (⟨(⟨0, hm⟩ : Fin m).val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi]
  change M.xx ⟨0, hm⟩ = true
  rw [← hM]
  exact hmatch

theorem yy_zero_eq_true {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm : 0 < m) : M.yy ⟨0, hm⟩ = true := by
  rcases hreal with ⟨_, Y, _, hM⟩
  have hmatch : overlapMatch Y Y ⟨0, hm⟩ = true :=
    overlapMatch_eq_true_iff.mpr fun j hj => by
      have hi : (⟨(⟨0, hm⟩ : Fin m).val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi]
  change M.yy ⟨0, hm⟩ = true
  rw [← hM]
  exact hmatch

theorem yx_zero_eq_false_of_realizable {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm : 0 < m) : M.yx ⟨0, hm⟩ = false := by
  have hswap : Realizable m q₀ M.swapWords :=
    realizable_of_sameCorrClass hreal (Or.inr (Or.inr (Or.inl rfl)))
  exact xy_zero_eq_false hswap hm

/-- Biject `Slot m = Fin m ⊕ Fin m` onto `Fin (2 * m)`. -/
def slotToFin {m : Nat} : Slot m → Fin (2 * m)
  | .inl i => ⟨i.val, by omega⟩
  | .inr j => ⟨m + j.val, by omega⟩

/-- Inverse bijection from `Fin (2 * m)` to `Slot m`. -/
def finToSlot {m : Nat} (k : Fin (2 * m)) : Slot m :=
  if hk : k.val < m then .inl ⟨k.val, hk⟩
  else .inr ⟨k.val - m, by omega⟩

theorem finToSlot_slotToFin {m : Nat} (p : Slot m) : finToSlot (slotToFin p) = p := by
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

theorem slotToFin_finToSlot {m : Nat} (k : Fin (2 * m)) : slotToFin (finToSlot k) = k := by
  unfold finToSlot
  split
  · next hk =>
    apply Fin.ext
    rfl
  · next hk =>
    apply Fin.ext
    dsimp [slotToFin]
    omega

theorem compNonempty {m : Nat} {M : CorrMatrix m} (C : Component M) :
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

/-- Canonical representative index in `Fin (2 * m)` for each equivalence component. -/
noncomputable def compRep {m : Nat} (M : CorrMatrix m) (C : Component M) : Fin (2 * m) :=
  ⟨Classical.choose (compRepExists M C),
    Classical.choose (Classical.choose_spec (compRepExists M C)).1⟩

theorem compOf_compRep {m : Nat} (M : CorrMatrix m) (C : Component M) :
    compOf M (finToSlot (compRep M C)) = C :=
  Classical.choose_spec (Classical.choose_spec (compRepExists M C)).1

theorem compRep_injective {m : Nat} {M : CorrMatrix m} {C₁ C₂ : Component M}
    (h : compRep M C₁ = compRep M C₂) : C₁ = C₂ := by
  have h1 := compOf_compRep M C₁
  have h2 := compOf_compRep M C₂
  rw [h] at h1
  exact h1.symm.trans h2

private theorem compMinDistExists {m : Nat} (M : CorrMatrix m) (C : Component M) :
    ∃ d₀ : Nat,
      (∃ p : Slot m, compOf M p = C ∧ slotDist2 m p = d₀) ∧
      ∀ d : Nat, (∃ p : Slot m, compOf M p = C ∧ slotDist2 m p = d) → d₀ ≤ d := by
  apply exists_min_nat
  rcases compNonempty C with ⟨p, hp⟩
  exact ⟨slotDist2 m p, p, hp, rfl⟩

/-- Minimum own-word boundary distance among slots in component `C`. -/
noncomputable def compMinDist {m : Nat} (M : CorrMatrix m) (C : Component M) : Nat :=
  Classical.choose (compMinDistExists M C)

theorem compMinDist_achieved {m : Nat} (M : CorrMatrix m) (C : Component M) :
    ∃ p : Slot m, compOf M p = C ∧ slotDist2 m p = compMinDist M C :=
  (Classical.choose_spec (compMinDistExists M C)).1

theorem compMinDist_le {m : Nat} (M : CorrMatrix m) {C : Component M} {p : Slot m}
    (hp : compOf M p = C) : compMinDist M C ≤ slotDist2 m p :=
  (Classical.choose_spec (compMinDistExists M C)).2 (slotDist2 m p) ⟨p, hp, rfl⟩

theorem minDistLeComp_iff_compMinDist_le {m : Nat} {M : CorrMatrix m} (N C : Component M) :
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

/-! ### Part 2: Component-Constant Projection to Partial Word Pairs -/

/-- Project `X`-slots onto `Sym q` via a component map `symOf`. -/
def projX {m q : Nat} (M : CorrMatrix m) (symOf : Component M → Sym q) : PWord m q :=
  fun i => symOf (compOf M (.inl i))

/-- Project `Y`-slots onto `Sym q` via a component map `symOf`. -/
def projY {m q : Nat} (M : CorrMatrix m) (symOf : Component M → Sym q) : PWord m q :=
  fun j => symOf (compOf M (.inr j))

theorem pairAt_proj {m q : Nat} (M : CorrMatrix m) (symOf : Component M → Sym q)
    (u : VSlot m m) : pairAt (projX M symOf) (projY M symOf) u = symOf (compOf M u) := by
  cases u <;> rfl

theorem vslotDist2_eq_slotDist2 {m : Nat} (u : VSlot m m) :
    vslotDist2 m m u = slotDist2 m u := by
  cases u <;> rfl

/-- Connectivity within slots of colour `c` through exact full-match edges `G_F`. -/
inductive ColorConn {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (c : Fin q) :
    VSlot mX mY → VSlot mX mY → Prop where
  | refl (u : VSlot mX mY) : pairAt X Y u = .col c → ColorConn X Y c u u
  | step {u v w : VSlot mX mY} : ColorConn X Y c u v → FullMatchEdge X Y v w →
      pairAt X Y w = .col c → ColorConn X Y c u w

theorem fullMatch1_projX_of_xx {m q : Nat} (M : CorrMatrix m) (symOf : Component M → Sym q)
    {s : Fin m} (hxx : M.xx s = true) : FullMatch1 (projX M symOf) s.val := by
  intro j hj
  have hj' : s.val + j < m := by omega
  have hidx : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
  rw [projX, hidx]
  apply congrArg symOf
  apply Quotient.sound
  exact SameComp.step ⟨.XX, s, j, hj', hxx, Or.inr ⟨rfl, rfl⟩⟩ (SameComp.refl _)

theorem fullMatch1_projY_of_yy {m q : Nat} (M : CorrMatrix m) (symOf : Component M → Sym q)
    {s : Fin m} (hyy : M.yy s = true) : FullMatch1 (projY M symOf) s.val := by
  intro j hj
  have hj' : s.val + j < m := by omega
  have hidx : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
  rw [projY, hidx]
  apply congrArg symOf
  apply Quotient.sound
  exact SameComp.step ⟨.YY, s, j, hj', hyy, Or.inr ⟨rfl, rfl⟩⟩ (SameComp.refl _)

theorem fullMatchCross_proj_of_xy {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {s : Fin m} (hxy : M.xy s = true) :
    FullMatchCross (projX M symOf) (projY M symOf) (s.val : Int) := by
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

theorem fullMatchCross_proj_of_yx {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {s : Fin m} (hyx : M.yx s = true) :
    FullMatchCross (projX M symOf) (projY M symOf) (-(s.val : Int)) := by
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

theorem oneBitStep_eq_or_fullMatchEdge {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {u v : Slot m} (hstep : OneBitStep M u v) :
    u = v ∨ FullMatchEdge (projX M symOf) (projY M symOf) u v := by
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
        fullMatch1_projX_of_xx M symOf hbit, by dsimp; omega, ?_⟩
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
        fullMatch1_projY_of_yy M symOf hbit, by dsimp; omega, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | XY =>
    right; right; right
    refine ⟨⟨s.val + j, hj⟩, ⟨j, by omega⟩, (s.val : Int),
      fullMatchCross_proj_of_xy hreal symOf hbit, by dsimp; omega, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  | YX =>
    right; right; right
    refine ⟨⟨j, by omega⟩, ⟨s.val + j, hj⟩, -(s.val : Int),
      fullMatchCross_proj_of_yx hreal symOf hbit, by dsimp; omega, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

private theorem starConn_of_sameComp_aux {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {u v : Slot m} (hsame : SameComp M u v) :
    ∀ {w : Slot m},
      StarConn (projX M symOf) (projY M symOf) w u →
      symOf (compOf M u) = .star →
      StarConn (projX M symOf) (projY M symOf) w v := by
  induction hsame with
  | refl _ =>
    intro w hw _
    exact hw
  | @step a b c hstep hbc ih =>
    intro w hw ha_st
    have hab_comp : compOf M a = compOf M b :=
      Quotient.sound (SameComp.step hstep (SameComp.refl _))
    have hb_st : symOf (compOf M b) = .star := by rw [← hab_comp]; exact ha_st
    have hwb : StarConn (projX M symOf) (projY M symOf) w b := by
      rcases oneBitStep_eq_or_fullMatchEdge hreal symOf hstep with rfl | hedge
      · exact hw
      · refine StarConn.step hw hedge ?_
        rw [pairAt_proj]
        exact hb_st
    exact ih hwb hb_st

theorem starConn_of_sameComp {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {u v : Slot m} (hu : symOf (compOf M u) = .star) (hsame : SameComp M u v) :
    StarConn (projX M symOf) (projY M symOf) u v :=
  starConn_of_sameComp_aux hreal symOf hsame
    (StarConn.refl u (by rw [pairAt_proj]; exact hu)) hu

private theorem colorConn_of_sameComp_aux {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q) (c : Fin q)
    {u v : Slot m} (hsame : SameComp M u v) :
    ∀ {w : Slot m},
      ColorConn (projX M symOf) (projY M symOf) c w u →
      symOf (compOf M u) = .col c →
      ColorConn (projX M symOf) (projY M symOf) c w v := by
  induction hsame with
  | refl _ =>
    intro w hw _
    exact hw
  | @step a b d hstep hbd ih =>
    intro w hw ha_col
    have hab_comp : compOf M a = compOf M b :=
      Quotient.sound (SameComp.step hstep (SameComp.refl _))
    have hb_col : symOf (compOf M b) = .col c := by rw [← hab_comp]; exact ha_col
    have hwb : ColorConn (projX M symOf) (projY M symOf) c w b := by
      rcases oneBitStep_eq_or_fullMatchEdge hreal symOf hstep with rfl | hedge
      · exact hw
      · refine ColorConn.step hw hedge ?_
        rw [pairAt_proj]
        exact hb_col
    exact ih hwb hb_col

theorem colorConn_of_sameComp {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q) (c : Fin q)
    {u v : Slot m} (hu : symOf (compOf M u) = .col c) (hsame : SameComp M u v) :
    ColorConn (projX M symOf) (projY M symOf) c u v :=
  colorConn_of_sameComp_aux hreal symOf c hsame
    (ColorConn.refl u (by rw [pairAt_proj]; exact hu)) hu

private theorem reach2_of_sameComp_aux {m q₀ q dstar : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {v u : Slot m} (hsame : SameComp M v u) :
    Reach2 (projX M symOf) (projY M symOf) dstar v →
    symOf (compOf M v) ≠ .qmark →
    Reach2 (projX M symOf) (projY M symOf) dstar u := by
  induction hsame with
  | refl _ =>
    intro hv _
    exact hv
  | @step a b c hstep hbc ih =>
    intro ha ha_nq
    have hab_comp : compOf M a = compOf M b :=
      Quotient.sound (SameComp.step hstep (SameComp.refl _))
    have hb_nq : symOf (compOf M b) ≠ .qmark := by rw [← hab_comp]; exact ha_nq
    have hb : Reach2 (projX M symOf) (projY M symOf) dstar b := by
      rcases oneBitStep_eq_or_fullMatchEdge hreal symOf hstep with rfl | hedge
      · exact ha
      · refine Reach2.step a b ha hedge ?_
        rw [pairAt_proj]
        exact hb_nq
    exact ih hb hb_nq

theorem reach2_of_compMinDist_le {m q₀ q dstar : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {u : Slot m} (hnq : symOf (compOf M u) ≠ .qmark)
    (hle : compMinDist M (compOf M u) ≤ dstar) :
    Reach2 (projX M symOf) (projY M symOf) dstar u := by
  rcases compMinDist_achieved M (compOf M u) with ⟨v, hv_comp, hv_dist⟩
  have hvsame : SameComp M v u := Quotient.exact hv_comp
  have hv_nq : symOf (compOf M v) ≠ .qmark := by rw [hv_comp]; exact hnq
  have hv_shell : Reach2 (projX M symOf) (projY M symOf) dstar v := by
    refine Reach2.shell v ?_ ?_
    · rw [pairAt_proj]; exact hv_nq
    · rw [vslotDist2_eq_slotDist2, hv_dist]; exact hle
  exact reach2_of_sameComp_aux hreal symOf hvsame hv_shell hv_nq

theorem hasMinStarDist2_proj {m q : Nat} {M : CorrMatrix m}
    (symOf : Component M → Sym q) {C : Component M}
    (hstar : ∀ D : Component M, symOf D = .star ↔ D = C) :
    HasMinStarDist2 (projX M symOf) (projY M symOf) (compMinDist M C) := by
  constructor
  · rcases compMinDist_achieved M C with ⟨p, hpC, hpd⟩
    refine ⟨p, ?_, ?_⟩
    · rw [pairAt_proj, hpC]
      exact (hstar C).mpr rfl
    · rw [vslotDist2_eq_slotDist2, hpd]
  · intro u hu
    rw [pairAt_proj] at hu
    have huC : compOf M u = C := (hstar (compOf M u)).mp hu
    rw [vslotDist2_eq_slotDist2, ← huC]
    exact compMinDist_le M rfl

theorem starConn_proj {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q) {C : Component M}
    (hstar : ∀ D : Component M, symOf D = .star ↔ D = C)
    (u v : VSlot m m)
    (hu : pairAt (projX M symOf) (projY M symOf) u = .star)
    (hv : pairAt (projX M symOf) (projY M symOf) v = .star) :
    StarConn (projX M symOf) (projY M symOf) u v := by
  rw [pairAt_proj] at hu hv
  have huC : compOf M u = C := (hstar (compOf M u)).mp hu
  have hvC : compOf M v = C := (hstar (compOf M v)).mp hv
  have hsame : SameComp M u v := Quotient.exact (huC.trans hvC.symm)
  exact starConn_of_sameComp hreal symOf hu hsame

theorem blocks2_of_zeroShift {m q₀ q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (symOf : Component M → Sym q)
    {E : Entry} {s : Fin m} (hzero : M.get E s = false) (c : Fin q)
    (hall : ∀ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      symOf (compOf M pair.1) ≠ .qmark ∧
      symOf (compOf M pair.2) ≠ .qmark ∧
      (symOf (compOf M pair.1) = symOf (compOf M pair.2) ∨
        (symOf (compOf M pair.1) = .star ∧ symOf (compOf M pair.2) = .col c) ∨
        (symOf (compOf M pair.1) = .col c ∧ symOf (compOf M pair.2) = .star)))
    (hex : ∃ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      (symOf (compOf M pair.1) = .star ∧ symOf (compOf M pair.2) = .col c) ∨
      (symOf (compOf M pair.1) = .col c ∧ symOf (compOf M pair.2) = .star)) :
    Blocks2 (projX M symOf) (projY M symOf) c := by
  have hm : 0 < m := pos_of_realizable hreal
  cases E with
  | XX =>
    have hs0 : s.val ≠ 0 := by
      intro h0
      have hs_fin : s = ⟨0, hm⟩ := Fin.ext h0
      change M.xx s = false at hzero
      rw [hs_fin, xx_zero_eq_true hreal hm] at hzero
      exact Bool.noConfusion hzero
    refine Or.inl ⟨s.val, Nat.pos_of_ne_zero hs0, s.isLt, ?_, ?_⟩
    · intro j hj
      have hj' : s.val + j < m := by omega
      rcases hall j hj' with ⟨hnq1, hnq2, hrel⟩
      have hjx : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
      simp only [projX, alignedSlots] at hnq1 hnq2 hrel ⊢
      rw [hjx]
      refine ⟨hnq2, hnq1, ?_⟩
      rcases hrel with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr hsc.symm)
      · exact Or.inr (Or.inl hcs.symm)
    · rcases hex with ⟨j, hj', hexj⟩
      have hj : j + s.val < m := by omega
      have hjx : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
      refine ⟨j, hj, ?_⟩
      simp only [projX, alignedSlots] at hexj ⊢
      rw [hjx]
      rcases hexj with hsc | hcs
      · exact Or.inr hsc.symm
      · exact Or.inl hcs.symm
  | YY =>
    have hs0 : s.val ≠ 0 := by
      intro h0
      have hs_fin : s = ⟨0, hm⟩ := Fin.ext h0
      change M.yy s = false at hzero
      rw [hs_fin, yy_zero_eq_true hreal hm] at hzero
      exact Bool.noConfusion hzero
    refine Or.inr (Or.inl ⟨s.val, Nat.pos_of_ne_zero hs0, s.isLt, ?_, ?_⟩)
    · intro j hj
      have hj' : s.val + j < m := by omega
      rcases hall j hj' with ⟨hnq1, hnq2, hrel⟩
      have hjy : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
      simp only [projY, alignedSlots] at hnq1 hnq2 hrel ⊢
      rw [hjy]
      refine ⟨hnq2, hnq1, ?_⟩
      rcases hrel with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr hsc.symm)
      · exact Or.inr (Or.inl hcs.symm)
    · rcases hex with ⟨j, hj', hexj⟩
      have hj : j + s.val < m := by omega
      have hjy : (⟨j + s.val, hj⟩ : Fin m) = ⟨s.val + j, hj'⟩ := Fin.ext (by dsimp; omega)
      refine ⟨j, hj, ?_⟩
      simp only [projY, alignedSlots] at hexj ⊢
      rw [hjy]
      rcases hexj with hsc | hcs
      · exact Or.inr hsc.symm
      · exact Or.inl hcs.symm
  | XY =>
    refine Or.inr (Or.inr ⟨(s.val : Int), ?_, ?_⟩)
    · intro x hx y hy hrel
      have hxsy : x = s.val + y := by omega
      have hj : s.val + y < m := by omega
      have hx_eq : (⟨x, hx⟩ : Fin m) = ⟨s.val + y, hj⟩ := Fin.ext hxsy
      rw [hx_eq]
      exact hall y hj
    · rcases hex with ⟨j, hj, hexj⟩
      exact ⟨s.val + j, hj, j, by omega, by omega, hexj⟩
  | YX =>
    refine Or.inr (Or.inr ⟨-(s.val : Int), ?_, ?_⟩)
    · intro x hx y hy hrel
      have hysx : y = s.val + x := by omega
      have hj : s.val + x < m := by omega
      have hy_eq : (⟨y, hy⟩ : Fin m) = ⟨s.val + x, hj⟩ := Fin.ext hysx
      rw [hy_eq]
      rcases hall x hj with ⟨hnq1, hnq2, hrel'⟩
      refine ⟨hnq2, hnq1, ?_⟩
      rcases hrel' with heq | hsc | hcs
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr hsc.symm)
      · exact Or.inr (Or.inl hcs.symm)
    · rcases hex with ⟨j, hj, hexj⟩
      refine ⟨j, by omega, s.val + j, hj, by omega, ?_⟩
      rcases hexj with hsc | hcs
      · exact Or.inr hsc.symm
      · exact Or.inl hcs.symm

/-! ### Part 3: Unified Square Pure-Word Ceiling (`SquareRegime2BoundAt`) -/

private theorem sym_col_inj_bridge {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_bridge {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

/-- Boundary pigeonhole for `d* = 0`, requiring `Reach2` only on slots carrying the
    four blocked colours `c₀, c₁, c₂, c₃`. -/
theorem two_word_dstar_zero_of_blk_reach {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y 0)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hr0 : ∀ u : VSlot mX mY, pairAt X Y u = .col c₀ → Reach2 X Y 0 u)
    (hr1 : ∀ u : VSlot mX mY, pairAt X Y u = .col c₁ → Reach2 X Y 0 u)
    (hr2 : ∀ u : VSlot mX mY, pairAt X Y u = .col c₂ → Reach2 X Y 0 u)
    (hr3 : ∀ u : VSlot mX mY, pairAt X Y u = .col c₃ → Reach2 X Y 0 u)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hcol_shell : ∀ {c : Fin q},
      (∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y 0 u) →
      Blocks2 X Y c →
      ∃ v : VSlot mX mY, vslotDist2 mX mY v = 0 ∧ pairAt X Y v = .col c := by
    intro c hrc hbc
    rcases blocks2_color_occurs hbc with ⟨u, hu⟩
    rcases reach2_preserves_sym (hrc u hu) with ⟨v, hv0, hveq⟩
    exact ⟨v, by omega, hveq.trans hu⟩
  rcases hmin.1 with ⟨vstar, hvstar_st, hvstar_d0⟩
  rcases hcol_shell hr0 hb0 with ⟨v₀, hv0_d, hv0_c⟩
  rcases hcol_shell hr1 hb1 with ⟨v₁, hv1_d, hv1_c⟩
  rcases hcol_shell hr2 hb2 with ⟨v₂, hv2_d, hv2_c⟩
  rcases hcol_shell hr3 hb3 with ⟨v₃, hv3_d, hv3_c⟩
  let toB : VSlot mX mY → Nat
    | .inl i => if i.val = 0 then 0 else 1
    | .inr j => if j.val = 0 then 2 else 3
  have toB_lt : ∀ v, toB v < 4 := fun v => by
    cases v with
    | inl i => dsimp [toB]; split <;> omega
    | inr j => dsimp [toB]; split <;> omega
  have toB_eq_imp : ∀ {v w : VSlot mX mY},
      vslotDist2 mX mY v = 0 → vslotDist2 mX mY w = 0 → toB v = toB w → v = w := by
    intro v w hv hw heq
    cases v with
    | inl iv =>
      cases w with
      | inl iw =>
        dsimp [vslotDist2, slotDist] at hv hw
        dsimp [toB] at heq
        by_cases h1 : iv.val = 0 <;> by_cases h2 : iw.val = 0
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · exact congrArg Sum.inl (Fin.ext (by omega))
      | inr jw =>
        dsimp [toB] at heq
        split at heq <;> split at heq <;> omega
    | inr jv =>
      cases w with
      | inl iw =>
        dsimp [toB] at heq
        split at heq <;> split at heq <;> omega
      | inr jw =>
        dsimp [vslotDist2, slotDist] at hv hw
        dsimp [toB] at heq
        by_cases h1 : jv.val = 0 <;> by_cases h2 : jw.val = 0
        · exact congrArg Sum.inr (Fin.ext (by omega))
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · exact congrArg Sum.inr (Fin.ext (by omega))
  have hs_ne : ∀ {w : VSlot mX mY} {c : Fin q},
      vslotDist2 mX mY w = 0 → pairAt X Y w = .col c → toB vstar ≠ toB w := by
    intro w c hw hwc heq
    have := toB_eq_imp hvstar_d0 hw heq
    subst this
    rw [hvstar_st] at hwc
    exact sym_star_ne_col_bridge hwc
  have hc_ne : ∀ {v w : VSlot mX mY} {ca cb : Fin q},
      vslotDist2 mX mY v = 0 → vslotDist2 mX mY w = 0 →
      ca ≠ cb → pairAt X Y v = .col ca → pairAt X Y w = .col cb → toB v ≠ toB w := by
    intro v w ca cb hv hw hne hvc hwc heq
    have := toB_eq_imp hv hw heq
    subst this
    exact hne (sym_col_inj_bridge (hvc.symm.trans hwc))
  have hbs := toB_lt vstar
  have hb0' := toB_lt v₀
  have hb1' := toB_lt v₁
  have hb2' := toB_lt v₂
  have hb3' := toB_lt v₃
  have hs0 := hs_ne hv0_d hv0_c
  have hs1 := hs_ne hv1_d hv1_c
  have hs2 := hs_ne hv2_d hv2_c
  have hs3 := hs_ne hv3_d hv3_c
  have h01' := hc_ne hv0_d hv1_d h01 hv0_c hv1_c
  have h02' := hc_ne hv0_d hv2_d h02 hv0_c hv2_c
  have h03' := hc_ne hv0_d hv3_d h03 hv0_c hv3_c
  have h12' := hc_ne hv1_d hv2_d h12 hv1_c hv2_c
  have h13' := hc_ne hv1_d hv3_d h13 hv1_c hv3_c
  have h23' := hc_ne hv2_d hv3_d h23 hv2_c hv3_c
  omega

/-- Pure-word square Regime 2 target at fixed `(m, dstar)`:
    given `?`-free `(X, Y)` of length `m ≥ 2*d* + 3` (`d* ≥ 1`), connected `*`-component,
    visibility of all four candidate blocked colours `c₀..c₃` to `Shell`, and `ColorConn`
    on every non-blocked colour `c ∉ {c₀, c₁, c₂, c₃}`, four distinct colours cannot all
    admit blocking shifts. -/
def SquareRegime2BoundAt (m dstar : Nat) : Prop :=
  ∀ {q : Nat} {X Y : PWord m q},
    1 ≤ dstar →
    2 * dstar + 3 ≤ m →
    HasMinStarDist2 X Y dstar →
    (∀ u : VSlot m m, pairAt X Y u ≠ .qmark) →
    (∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v) →
    ∀ {c₀ c₁ c₂ c₃ : Fin q},
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      (∀ u : VSlot m m,
        (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
         pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
        Reach2 X Y dstar u) →
      (∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
        ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
          ColorConn X Y c u v) →
      Blocks2 X Y c₀ → Blocks2 X Y c₁ → Blocks2 X Y c₂ → Blocks2 X Y c₃ → False

/-- Global pure-word square Regime 2 bound across all `(m, dstar)`. -/
def SquareRegime2Bound : Prop :=
  ∀ m dstar : Nat, SquareRegime2BoundAt m dstar

theorem squareRegime2BoundAt_ccenter {m dstar : Nat} (hcenter : m ≤ 2 * dstar + 2) :
    SquareRegime2BoundAt m dstar := by
  intro _ _ _ _ hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

theorem squareRegime2BoundAt_le_four {m : Nat} (hm4 : m ≤ 4) (dstar : Nat) :
    SquareRegime2BoundAt m dstar := by
  intro _ _ _ hd hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

/-- Complete square visibility-horizon ceiling combining `d* = 0`, `C_center`, and
    `SquareRegime2BoundAt m dstar`. -/
theorem square_visibility_at_most_three_of_regime2 {m q dstar : Nat}
    (hreg2 : SquareRegime2BoundAt m dstar)
    {X Y : PWord m q}
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  by_cases hd0 : dstar = 0
  · subst hd0
    exact two_word_dstar_zero_of_blk_reach hmin h01 h02 h03 h12 h13 h23
      (fun u hu => hreach u (Or.inl hu))
      (fun u hu => hreach u (Or.inr (Or.inl hu)))
      (fun u hu => hreach u (Or.inr (Or.inr (Or.inl hu))))
      (fun u hu => hreach u (Or.inr (Or.inr (Or.inr hu))))
      hb0 hb1 hb2 hb3
  · have hd_pos : 1 ≤ dstar := Nat.pos_of_ne_zero hd0
    by_cases hm_le : m ≤ 2 * dstar + 2
    · have hvis : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark → Reach2 X Y dstar u := by
        intro u hnu
        refine Reach2.shell u hnu ?_
        cases u with
        | inl i => dsimp [vslotDist2, slotDist]; omega
        | inr j => dsimp [vslotDist2, slotDist]; omega
      exact two_word_ccenter_at_most_three hmin hm_le hm_le hvis hsconn
        h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · have hm_ge : 2 * dstar + 3 ≤ m := by omega
      exact hreg2 hd_pos hm_ge hmin hnq hsconn h01 h02 h03 h12 h13 h23
        hreach hcolconn hb0 hb1 hb2 hb3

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
    Sym (2 * m) :=
  if D = C then .star else .col (compRep M D)

private theorem m2SymOf_star_iff {m : Nat} (M : CorrMatrix m) (C D : Component M) :
    m2SymOf M C D = .star ↔ D = C := by
  unfold m2SymOf
  by_cases h : D = C <;> simp [h]

private theorem blocks2_of_g2Edge {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) {C N : Component M} (hedge : G2Edge M C N) :
    Blocks2 (projX M (m2SymOf M C)) (projY M (m2SymOf M C)) (compRep M N) := by
  rcases hedge with ⟨hne, E, s, hzero, ⟨j₀, hj₀, hne₀⟩, hall⟩
  have hsym_nq : ∀ D, m2SymOf M C D ≠ .qmark := by
    intro D
    unfold m2SymOf
    split <;> intro h <;> cases h
  refine blocks2_of_zeroShift hreal (m2SymOf M C) hzero (compRep M N) ?_ ?_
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

/-- `M2_strong` for component `C` reduced to `SquareRegime2BoundAt m (compMinDist M C)`. -/
theorem pair_m2_strong_of_regime2 {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (C : Component M)
    (hreg2 : SquareRegime2BoundAt m (compMinDist M C)) :
    ∃ N₁ N₂ N₃ : Component M, ∀ N : Component M,
      G2Edge M C N → minDistLeComp M N C → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  have h3 := exists_three_of_no_four_distinct C (fun N => G2Edge M C N ∧ minDistLeComp M N C)
    (fun N₀ N₁ N₂ N₃ h01 h02 h03 h12 h13 h23 ⟨he0, hmd0⟩ ⟨he1, hmd1⟩ ⟨he2, hmd2⟩ ⟨he3, hmd3⟩ => by
      let symOf := m2SymOf M C
      let X := projX M symOf
      let Y := projY M symOf
      have hstar : ∀ D, symOf D = .star ↔ D = C := m2SymOf_star_iff M C
      have hmin : HasMinStarDist2 X Y (compMinDist M C) := hasMinStarDist2_proj symOf hstar
      have hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark := by
        intro u
        rw [pairAt_proj]
        dsimp [symOf, m2SymOf]
        split <;> intro h <;> cases h
      have hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star →
          StarConn X Y u v := starConn_proj hreal symOf hstar
      have hcol_comp : ∀ {u : VSlot m m} {c : Fin (2 * m)},
          pairAt X Y u = .col c → compOf M u ≠ C ∧ compRep M (compOf M u) = c := by
        intro u c hu
        rw [pairAt_proj] at hu
        dsimp [symOf, m2SymOf] at hu
        by_cases hC : compOf M u = C
        · simp [hC] at hu
        · simp only [hC, ↓reduceIte] at hu
          exact ⟨hC, sym_col_inj_bridge hu⟩
      have hrep_ne : ∀ {A B : Component M}, A ≠ B → compRep M A ≠ compRep M B :=
        fun hne heq => hne (compRep_injective heq)
      have hreach : ∀ u : VSlot m m,
          (pairAt X Y u = .col (compRep M N₀) ∨ pairAt X Y u = .col (compRep M N₁) ∨
           pairAt X Y u = .col (compRep M N₂) ∨ pairAt X Y u = .col (compRep M N₃)) →
          Reach2 X Y (compMinDist M C) u := by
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
        exact reach2_of_compMinDist_le hreal symOf (by rw [← pairAt_proj M symOf]; exact hnq u) hcomp_dist
      have hcolconn : ∀ c : Fin (2 * m),
          c ≠ compRep M N₀ → c ≠ compRep M N₁ → c ≠ compRep M N₂ → c ≠ compRep M N₃ →
          ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
            ColorConn X Y c u v := by
        intro c _ _ _ _ u v hu hv
        rcases hcol_comp hu with ⟨_, hru⟩
        rcases hcol_comp hv with ⟨_, hrv⟩
        have hcomp_eq : compOf M u = compOf M v := compRep_injective (hru.trans hrv.symm)
        exact colorConn_of_sameComp hreal symOf c (by rw [← pairAt_proj M symOf]; exact hu) (Quotient.exact hcomp_eq)
      exact square_visibility_at_most_three_of_regime2 hreg2 hmin hnq hsconn
        (hrep_ne h01) (hrep_ne h02) (hrep_ne h03) (hrep_ne h12) (hrep_ne h13) (hrep_ne h23)
        hreach hcolconn
        (blocks2_of_g2Edge hreal he0) (blocks2_of_g2Edge hreal he1)
        (blocks2_of_g2Edge hreal he2) (blocks2_of_g2Edge hreal he3))
  rcases h3 with ⟨N₁, N₂, N₃, hbound⟩
  exact ⟨N₁, N₂, N₃, fun N he hmd => hbound N ⟨he, hmd⟩⟩

/-- Unconditional centred `M2_strong`: whenever `m ≤ 2 * compMinDist M C + 2`,
    component `C` has at most `3` `G_2`-neighbours `N` with `minDist N ≤ minDist C`. -/
theorem pair_m2_strong_ccenter {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (C : Component M)
    (hcenter : m ≤ 2 * compMinDist M C + 2) :
    ∃ N₁ N₂ N₃ : Component M, ∀ N : Component M,
      G2Edge M C N → minDistLeComp M N C → N = N₁ ∨ N = N₂ ∨ N = N₃ :=
  pair_m2_strong_of_regime2 hreal C (squareRegime2BoundAt_ccenter hcenter)

/-- Reduction of `g2_three_degenerate` at length `m` to `∀ dstar, SquareRegime2BoundAt m dstar`. -/
theorem pair_g2_three_degenerate_of_regime2 {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    (hreg2 : ∀ dstar : Nat, SquareRegime2BoundAt m dstar)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ :=
  g2_three_degenerate_of_m2_strong (fun C => pair_m2_strong_of_regime2 hreal C (hreg2 _)) S hne

/-- Unconditional `3`-degeneracy of `G_2(M)` for all lengths `m ≤ 4` and all alphabets `q₀`. -/
theorem pair_g2_three_degenerate_le_four {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm4 : m ≤ 4)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ :=
  pair_g2_three_degenerate_of_regime2 hreal (squareRegime2BoundAt_le_four hm4) S hne

/-! ### Part 5: Direct Greedy `4`-Colouring Reduction for `pair_saturation_q4` -/

/-- Partial `4`-colouring invariant on a subset `P` of components of `M`:
    every `0`-shift whose disagreeing component pairs all lie in `P × P` already has at
    least one disagreeing aligned pair receiving distinct colours in `Fin 4`. -/
def ValidPartialColoring {m : Nat} (M : CorrMatrix m)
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

theorem validPartialColoring_empty {m q₀ : Nat} {M : CorrMatrix m}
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

theorem realizable_four_of_validPartialColoring_all {m q₀ : Nat} {M : CorrMatrix m}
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
    Sym (4 + 2 * m) :=
  if D = C then .star
  else if P D then .col ⟨(c D).val, by omega⟩
  else .col ⟨4 + (compRep M D).val, by omega⟩

private theorem extSymOf_star_iff {m : Nat} (M : CorrMatrix m)
    (P : Component M → Prop) (c : Component M → Fin 4) (C D : Component M) :
    extSymOf M P c C D = .star ↔ D = C := by
  unfold extSymOf
  by_cases hC : D = C
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    by_cases hP : P D <;> simp [hP]

open Classical in
/-- Extend a partial `4`-colouring on `P` to `P ∪ {C}` whenever `SquareRegime2BoundAt m (compMinDist M C)` holds. -/
theorem extend_validPartialColoring_of_regime2 {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    {P : Component M → Prop} {c : Component M → Fin 4}
    (hvalid : ValidPartialColoring M P c)
    {C : Component M} (hnot : ¬ P C)
    (hle : ∀ D : Component M, P D → compMinDist M D ≤ compMinDist M C)
    (hreg2 : SquareRegime2BoundAt m (compMinDist M C)) :
    ∃ cv : Fin 4,
      ValidPartialColoring M (fun D => P D ∨ D = C) (fun D => if D = C then cv else c D) := by
  apply Classical.byContradiction
  intro hno
  let P_ext : Component M → Prop := fun D => P D ∨ D = C
  let symOf := extSymOf M P c C
  let X := projX M symOf
  let Y := projY M symOf
  have hstar : ∀ D, symOf D = .star ↔ D = C := extSymOf_star_iff M P c C
  have hmin : HasMinStarDist2 X Y (compMinDist M C) := hasMinStarDist2_proj symOf hstar
  have hsym_nq : ∀ D : Component M, symOf D ≠ .qmark := by
    intro D
    dsimp [symOf, extSymOf]
    by_cases hC : D = C
    · simp [hC]
    · simp only [hC, ↓reduceIte]
      by_cases hP : P D <;> simp [hP]
  have hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark := by
    intro u
    rw [pairAt_proj]
    exact hsym_nq (compOf M u)
  have hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star →
      StarConn X Y u v := starConn_proj hreal symOf hstar
  let c0 : Fin (4 + 2 * m) := ⟨0, by omega⟩
  let c1 : Fin (4 + 2 * m) := ⟨1, by omega⟩
  let c2 : Fin (4 + 2 * m) := ⟨2, by omega⟩
  let c3 : Fin (4 + 2 * m) := ⟨3, by omega⟩
  have h01 : c0 ≠ c1 := by intro h; have hv := congrArg Fin.val h; dsimp [c0, c1] at hv; omega
  have h02 : c0 ≠ c2 := by intro h; have hv := congrArg Fin.val h; dsimp [c0, c2] at hv; omega
  have h03 : c0 ≠ c3 := by intro h; have hv := congrArg Fin.val h; dsimp [c0, c3] at hv; omega
  have h12 : c1 ≠ c2 := by intro h; have hv := congrArg Fin.val h; dsimp [c1, c2] at hv; omega
  have h13 : c1 ≠ c3 := by intro h; have hv := congrArg Fin.val h; dsimp [c1, c3] at hv; omega
  have h23 : c2 ≠ c3 := by intro h; have hv := congrArg Fin.val h; dsimp [c2, c3] at hv; omega
  have hcol_lt4_P : ∀ {u : VSlot m m} {col : Fin (4 + 2 * m)},
      pairAt X Y u = .col col → col.val < 4 → P (compOf M u) := by
    intro u col hu hlt
    rw [pairAt_proj] at hu
    dsimp [symOf, extSymOf] at hu
    by_cases hC : compOf M u = C
    · simp [hC] at hu
    · simp only [hC, ↓reduceIte] at hu
      by_cases hP : P (compOf M u)
      · exact hP
      · simp only [hP, ↓reduceIte] at hu
        have hv := congrArg Fin.val (sym_col_inj_bridge hu)
        dsimp at hv
        omega
  have hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c0 ∨ pairAt X Y u = .col c1 ∨
       pairAt X Y u = .col c2 ∨ pairAt X Y u = .col c3) →
      Reach2 X Y (compMinDist M C) u := by
    intro u hu
    have hP : P (compOf M u) := by
      rcases hu with h | h | h | h
      · exact hcol_lt4_P h (by dsimp [c0]; omega)
      · exact hcol_lt4_P h (by dsimp [c1]; omega)
      · exact hcol_lt4_P h (by dsimp [c2]; omega)
      · exact hcol_lt4_P h (by dsimp [c3]; omega)
    exact reach2_of_compMinDist_le hreal symOf (by rw [← pairAt_proj M symOf]; exact hnq u) (hle _ hP)
  have hcolconn : ∀ col : Fin (4 + 2 * m),
      col ≠ c0 → col ≠ c1 → col ≠ c2 → col ≠ c3 →
      ∀ u v : VSlot m m, pairAt X Y u = .col col → pairAt X Y v = .col col →
        ColorConn X Y col u v := by
    intro col hn0 hn1 hn2 hn3 u v hu hv
    have hge4 : 4 ≤ col.val := by
      by_cases hlt : col.val < 4
      · exfalso
        by_cases h0 : col.val = 0
        · exact hn0 (Fin.ext (by dsimp [c0]; omega))
        · by_cases h1 : col.val = 1
          · exact hn1 (Fin.ext (by dsimp [c1]; omega))
          · by_cases h2 : col.val = 2
            · exact hn2 (Fin.ext (by dsimp [c2]; omega))
            · exact hn3 (Fin.ext (by dsimp [c3]; omega))
      · omega
    have hrep_of : ∀ {w : VSlot m m}, pairAt X Y w = .col col →
        4 + (compRep M (compOf M w)).val = col.val := by
      intro w hw
      rw [pairAt_proj] at hw
      dsimp [symOf, extSymOf] at hw
      by_cases hC : compOf M w = C
      · simp [hC] at hw
      · simp only [hC, ↓reduceIte] at hw
        by_cases hP : P (compOf M w)
        · simp only [hP, ↓reduceIte] at hw
          have hv' := congrArg Fin.val (sym_col_inj_bridge hw)
          have hfin4 := (c (compOf M w)).isLt
          dsimp at hv'
          omega
        · simp only [hP, ↓reduceIte] at hw
          have hv' := congrArg Fin.val (sym_col_inj_bridge hw)
          dsimp at hv'
          exact hv'
    have hru := hrep_of hu
    have hrv := hrep_of hv
    have hrep_eq : compRep M (compOf M u) = compRep M (compOf M v) := Fin.ext (by omega)
    have hcomp_eq : compOf M u = compOf M v := compRep_injective hrep_eq
    exact colorConn_of_sameComp hreal symOf col (by rw [← pairAt_proj M symOf]; exact hu) (Quotient.exact hcomp_eq)
  have hb_of_cv : ∀ cv : Fin 4, Blocks2 X Y ⟨cv.val, by omega⟩ := by
    intro cv
    have hfail : ¬ ValidPartialColoring M P_ext (fun D => if D = C then cv else c D) :=
      fun hok => hno ⟨cv, hok⟩
    have hwitness : ∃ (E : Entry) (s : Fin m),
        M.get E s = false ∧
        (∀ (j : Nat) (hj : s.val + j < m),
          compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
          P_ext (compOf M (alignedSlots E s j hj).1) ∧ P_ext (compOf M (alignedSlots E s j hj).2)) ∧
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
    rcases hwitness with ⟨E, s, hzero, hin, hmono⟩
    let colCv : Fin (4 + 2 * m) := ⟨cv.val, by omega⟩
    have hstar_col_of_C : ∀ {j : Nat} (hj : s.val + j < m),
        compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
        (compOf M (alignedSlots E s j hj).1 = C ∧
          symOf (compOf M (alignedSlots E s j hj).1) = .star ∧
          symOf (compOf M (alignedSlots E s j hj).2) = .col colCv) ∨
        (compOf M (alignedSlots E s j hj).2 = C ∧
          symOf (compOf M (alignedSlots E s j hj).1) = .col colCv ∧
          symOf (compOf M (alignedSlots E s j hj).2) = .star) ∨
        (compOf M (alignedSlots E s j hj).1 ≠ C ∧
          compOf M (alignedSlots E s j hj).2 ≠ C ∧
          P (compOf M (alignedSlots E s j hj).1) ∧
          P (compOf M (alignedSlots E s j hj).2)) := by
      intro j hj hne_comp
      rcases hin j hj hne_comp with ⟨h1, h2⟩
      have heq_c := hmono j hj
      dsimp only [P_ext] at h1 h2
      rcases h1 with hP1 | hC1
      · rcases h2 with hP2 | hC2
        · exact Or.inr (Or.inr ⟨fun h => hnot (h ▸ hP1), fun h => hnot (h ▸ hP2), hP1, hP2⟩)
        · have hne1C : compOf M (alignedSlots E s j hj).1 ≠ C := fun h => hnot (h ▸ hP1)
          simp only [hne1C, hC2, ↓reduceIte] at heq_c
          have hs1 : symOf (compOf M (alignedSlots E s j hj).1) = .col colCv := by
            dsimp [symOf, extSymOf]
            simp only [hne1C, hP1, ↓reduceIte]
            congr 1; exact Fin.ext (by dsimp [colCv]; exact congrArg Fin.val heq_c)
          have hs2 : symOf (compOf M (alignedSlots E s j hj).2) = .star := by
            dsimp [symOf, extSymOf]; simp [hC2]
          exact Or.inr (Or.inl ⟨hC2, hs1, hs2⟩)
      · rcases h2 with hP2 | hC2
        · have hne2C : compOf M (alignedSlots E s j hj).2 ≠ C := fun h => hnot (h ▸ hP2)
          simp only [hC1, hne2C, ↓reduceIte] at heq_c
          have hs1 : symOf (compOf M (alignedSlots E s j hj).1) = .star := by
            dsimp [symOf, extSymOf]; simp [hC1]
          have hs2 : symOf (compOf M (alignedSlots E s j hj).2) = .col colCv := by
            dsimp [symOf, extSymOf]
            simp only [hne2C, hP2, ↓reduceIte]
            congr 1; exact Fin.ext (by dsimp [colCv]; exact (congrArg Fin.val heq_c).symm)
          exact Or.inl ⟨hC1, hs1, hs2⟩
        · exact absurd (hC1.trans hC2.symm) hne_comp
    have hex_C : ∃ (j : Nat) (hj : s.val + j < m),
        (symOf (compOf M (alignedSlots E s j hj).1) = .star ∧
          symOf (compOf M (alignedSlots E s j hj).2) = .col colCv) ∨
        (symOf (compOf M (alignedSlots E s j hj).1) = .col colCv ∧
          symOf (compOf M (alignedSlots E s j hj).2) = .star) := by
      apply Classical.byContradiction
      intro hno_ex
      have hinP : ∀ (j : Nat) (hj : s.val + j < m),
          compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
          P (compOf M (alignedSlots E s j hj).1) ∧ P (compOf M (alignedSlots E s j hj).2) := by
        intro j hj hne_comp
        rcases hstar_col_of_C hj hne_comp with ⟨_, hs1, hs2⟩ | ⟨_, hs1, hs2⟩ | ⟨_, _, hP1, hP2⟩
        · exact absurd ⟨j, hj, Or.inl ⟨hs1, hs2⟩⟩ hno_ex
        · exact absurd ⟨j, hj, Or.inr ⟨hs1, hs2⟩⟩ hno_ex
        · exact ⟨hP1, hP2⟩
      rcases hvalid E s hzero hinP with ⟨j₀, hj₀, hdiff0⟩
      have hne0 : compOf M (alignedSlots E s j₀ hj₀).1 ≠ compOf M (alignedSlots E s j₀ hj₀).2 :=
        fun heq => hdiff0 (congrArg c heq)
      rcases hinP j₀ hj₀ hne0 with ⟨hP1, hP2⟩
      have hne1C : compOf M (alignedSlots E s j₀ hj₀).1 ≠ C := fun h => hnot (h ▸ hP1)
      have hne2C : compOf M (alignedSlots E s j₀ hj₀).2 ≠ C := fun h => hnot (h ▸ hP2)
      have heqc := hmono j₀ hj₀
      simp only [hne1C, hne2C, ↓reduceIte] at heqc
      exact hdiff0 heqc
    refine blocks2_of_zeroShift hreal symOf hzero colCv ?_ hex_C
    intro j hj
    refine ⟨hsym_nq _, hsym_nq _, ?_⟩
    by_cases hcomp : compOf M (alignedSlots E s j hj).1 = compOf M (alignedSlots E s j hj).2
    · exact Or.inl (congrArg symOf hcomp)
    · rcases hstar_col_of_C hj hcomp with ⟨_, hs1, hs2⟩ | ⟨_, hs1, hs2⟩ | ⟨hne1C, hne2C, hP1, hP2⟩
      · exact Or.inr (Or.inl ⟨hs1, hs2⟩)
      · exact Or.inr (Or.inr ⟨hs1, hs2⟩)
      · left
        have heqc := hmono j hj
        simp only [hne1C, hne2C, ↓reduceIte] at heqc
        dsimp [symOf, extSymOf]
        simp only [hne1C, hne2C, hP1, hP2, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp; exact congrArg Fin.val heqc)
  exact square_visibility_at_most_three_of_regime2 hreg2 hmin hnq hsconn
    h01 h02 h03 h12 h13 h23 hreach hcolconn
    (hb_of_cv ⟨0, by decide⟩) (hb_of_cv ⟨1, by decide⟩)
    (hb_of_cv ⟨2, by decide⟩) (hb_of_cv ⟨3, by decide⟩)

open Classical in
/-- Unconditional greedy `4`-colouring step in the centred or `d* = 0` regime. -/
theorem extend_validPartialColoring_ccenter_or_zero {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    {P : Component M → Prop} {c : Component M → Fin 4}
    (hvalid : ValidPartialColoring M P c)
    {C : Component M} (hnot : ¬ P C)
    (hle : ∀ D : Component M, P D → compMinDist M D ≤ compMinDist M C)
    (hcent : compMinDist M C = 0 ∨ m ≤ 2 * compMinDist M C + 2) :
    ∃ cv : Fin 4,
      ValidPartialColoring M (fun D => P D ∨ D = C) (fun D => if D = C then cv else c D) := by
  have hreg_local : SquareRegime2BoundAt m (compMinDist M C) := by
    intro _ _ _ hd hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rcases hcent with hd0 | hcenter <;> omega
  exact extend_validPartialColoring_of_regime2 hreal hvalid hnot hle hreg_local

open Classical in
private noncomputable def countUncolored {m : Nat} (M : CorrMatrix m) (P : Component M → Prop) :
    Nat → Nat
  | 0 => 0
  | n + 1 =>
    countUncolored M P n +
      if hn : n < 2 * m then
        if P (compOf M (finToSlot ⟨n, hn⟩)) then 0 else 1
      else 0

private theorem countUncolored_lt_of_extend {m : Nat} (M : CorrMatrix m)
    {P P' : Component M → Prop} (hsub : ∀ D, P D → P' D)
    {C : Component M} (hnot : ¬ P C) (hP' : P' C) :
    ∀ n : Nat, (compRep M C).val < n →
      countUncolored M P' n < countUncolored M P n := by
  have hmono : ∀ n : Nat, countUncolored M P' n ≤ countUncolored M P n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      unfold countUncolored
      by_cases hk : k < 2 * m
      · simp only [hk, ↓reduceDIte]
        by_cases hp : P (compOf M (finToSlot ⟨k, hk⟩))
        · have hp' := hsub _ hp
          simp only [hp, hp', ↓reduceIte]
          omega
        · simp only [hp, ↓reduceIte]
          by_cases hp' : P' (compOf M (finToSlot ⟨k, hk⟩)) <;> simp [hp'] <;> omega
      · simp only [hk, ↓reduceDIte]
        omega
  intro n
  induction n with
  | zero =>
    intro hk
    omega
  | succ k ih =>
    intro hk
    unfold countUncolored
    by_cases heq : (compRep M C).val = k
    · have hk2m : k < 2 * m := by rw [← heq]; exact (compRep M C).isLt
      have hfin : (⟨k, hk2m⟩ : Fin (2 * m)) = compRep M C := Fin.ext heq.symm
      have hcomp : compOf M (finToSlot ⟨k, hk2m⟩) = C := by
        rw [hfin]; exact compOf_compRep M C
      have hm := hmono k
      simp only [hk2m, ↓reduceDIte, hcomp, hnot, hP', ↓reduceIte]
      omega
    · have hlt : (compRep M C).val < k := by omega
      have hih := ih hlt
      by_cases hk2m : k < 2 * m
      · simp only [hk2m, ↓reduceDIte]
        by_cases hp : P (compOf M (finToSlot ⟨k, hk2m⟩))
        · have hp' := hsub _ hp
          simp only [hp, hp', ↓reduceIte]
          omega
        · simp only [hp, ↓reduceIte]
          by_cases hp' : P' (compOf M (finToSlot ⟨k, hk2m⟩)) <;> simp [hp'] <;> omega
      · simp only [hk2m, ↓reduceDIte]
        omega

open Classical in
private theorem pair_saturation_q4_loop {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    (hreg2 : ∀ dstar : Nat, SquareRegime2BoundAt m dstar) :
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
      rcases extend_validPartialColoring_of_regime2 hreal hvalid hnotC hle_P (hreg2 _) with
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
    hyperedges of `H(M)`) to `∀ dstar, SquareRegime2BoundAt m dstar`. -/
theorem pair_saturation_q4_of_regime2 {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M)
    (hreg2 : ∀ dstar : Nat, SquareRegime2BoundAt m dstar) :
    Realizable m 4 M := by
  let P₀ : Component M → Prop := fun _ => False
  let c₀ : Component M → Fin 4 := fun _ => ⟨0, by decide⟩
  exact pair_saturation_q4_loop hreal hreg2 (countUncolored M P₀ (2 * m)) P₀ c₀
    (Nat.le_refl _) (validPartialColoring_empty hreal c₀) (fun _ _ h => False.elim h)

/-- Unconditional pair-correlation saturation (`Realizable m 4 M`) for all `m ≤ 4` and all `q₀`. -/
theorem pair_saturation_q4_le_four {m q₀ : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q₀ M) (hm4 : m ≤ 4) : Realizable m 4 M :=
  pair_saturation_q4_of_regime2 hreal (squareRegime2BoundAt_le_four hm4)

end WordOverlapProofs.Pair
