/-
  Foundations, symmetries, same-word closure, and exact Multi-Star Trigger Lemma for
  the general two-sided rectangular multi-star reduction (`TwoSidedMulti`):

    1. Part 1 (`RectTwoSidedInv`, `rectTwoSidedInv_swap`, `rectTwoSidedInv_reverse`):
       rectangular two-sided invariant (`1 ≤ d*`, `2*d* + 1 ≤ mX, mY`, `mX = mY → X ≠ Y`,
       `HasMinStarDist2`, `?`-free, `S ∩ X ≠ ∅`, `S ∩ Y ≠ ∅`, `StarConn`, `Reach2` for
       `{c₀, c₁, c₂, c₃}`, and `Blocks2` for 4 distinct colours) closed under word swap
       and simultaneous reversal.
    2. Part 2 (`one_word_four_blocks_false`, `rect_eq_words_false`): unconditional closure
       whenever a contraction produces a square equal-words configuration `X' = Y'`.
    3. Part 3 (`rect_multi_star_trigger`): exact 6-way classification (`T1`–`T6`) of any
       rectangular two-sided configuration with `|S| ≥ 3` (`mY ≤ mX`), up to simultaneous
       word reversal, ensuring gap-clearance / `XX`-clearance for every contraction.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.CrossOverlap
import WordOverlapProofs.Pair.OneWord2HMin
import WordOverlapProofs.Pair.VisibilityHorizon

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_tm {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_tm {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_tm {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

private theorem fullMatchEdge_symm_tm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : FullMatchEdge X Y u v) : FullMatchEdge X Y v u := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

theorem fullMatch1_reverse_tm {m q p : Nat} {W : PWord m q}
    (hfm : FullMatch1 W p) : FullMatch1 W.reverse p := fun j hj => by
  dsimp [PWord.reverse]
  have h := hfm (m - 1 - p - j) (by omega)
  have ha : (⟨m - 1 - p - j, by omega⟩ : Fin m) = ⟨m - 1 - (j + p), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hb : (⟨m - 1 - p - j + p, by omega⟩ : Fin m) = ⟨m - 1 - j, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [ha, hb] at h
  exact h.symm

/-! ### Part 1: `RectTwoSidedInv` and Symmetries (Swap and Simultaneous Reverse) -/

/-- Rectangular two-sided Regime 2 invariant (without `ColorConn`). -/
structure RectTwoSidedInv {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 1 ≤ mX
  hmY : 2 * dstar + 1 ≤ mY
  hne_sq : ∀ _ : mX = mY, (fun i : Fin mY => X ⟨i.val, by omega⟩) ≠ Y
  hmin : HasMinStarDist2 X Y dstar
  hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark
  hstarX : ∃ i : Fin mX, X i = .star
  hstarY : ∃ j : Fin mY, Y j = .star
  hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v
  h01 : c₀ ≠ c₁
  h02 : c₀ ≠ c₂
  h03 : c₀ ≠ c₃
  h12 : c₁ ≠ c₂
  h13 : c₁ ≠ c₃
  h23 : c₂ ≠ c₃
  hreach : ∀ u : VSlot mX mY,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    Reach2 X Y dstar u
  hb0 : Blocks2 X Y c₀
  hb1 : Blocks2 X Y c₁
  hb2 : Blocks2 X Y c₂
  hb3 : Blocks2 X Y c₃

def swapSlotTm {mX mY : Nat} : VSlot mX mY → VSlot mY mX
  | .inl i => .inr i
  | .inr j => .inl j

theorem swapSlotTm_invol {mX mY : Nat} (u : VSlot mY mX) :
    swapSlotTm (swapSlotTm u) = u := by
  cases u <;> rfl

theorem pairAt_swapTm {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (u : VSlot mX mY) :
    pairAt Y X (swapSlotTm u) = pairAt X Y u := by
  cases u <;> rfl

theorem vslotDist2_swapTm {mX mY : Nat} (u : VSlot mX mY) :
    vslotDist2 mY mX (swapSlotTm u) = vslotDist2 mX mY u := by
  cases u <;> rfl

theorem fullMatchEdge_swapTm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {a b : VSlot mX mY} (he : FullMatchEdge X Y a b) :
    FullMatchEdge Y X (swapSlotTm a) (swapSlotTm b) := by
  rcases he with ⟨ia, ib, p, hp0, hfm, hi, hpair⟩ |
      ⟨ja, jb, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inr (Or.inl ⟨ia, ib, p, hp0, hfm, hi, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine Or.inl ⟨ja, jb, p, hp0, hfm, hj, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨j, i, -delta, ?_, by omega, ?_⟩)
    · exact ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
        fun y hy x hx hrel' => (hfc.2 x hx y hy (by omega)).symm⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩

theorem starConn_swapTm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {u v : VSlot mX mY}
    (hs : StarConn X Y u v) : StarConn Y X (swapSlotTm u) (swapSlotTm v) := by
  induction hs with
  | refl h => exact StarConn.refl _ (by rw [pairAt_swapTm]; exact h)
  | step _ he hw ih =>
    exact StarConn.step ih (fullMatchEdge_swapTm he) (by rw [pairAt_swapTm]; exact hw)

theorem reach2_swapTm {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {u : VSlot mX mY}
    (hr : Reach2 X Y dstar u) : Reach2 Y X dstar (swapSlotTm u) := by
  induction hr with
  | shell u hnq hle =>
    exact Reach2.shell _ (by rw [pairAt_swapTm]; exact hnq) (by rw [vslotDist2_swapTm]; exact hle)
  | step u v _ he hnq ih =>
    exact Reach2.step _ _ ih (fullMatchEdge_swapTm he) (by rw [pairAt_swapTm]; exact hnq)

theorem rectTwoSidedInv_swap {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) :
    RectTwoSidedInv Y X dstar c₀ c₁ c₂ c₃ where
  hd1 := hinv.hd1
  hmX := hinv.hmY
  hmY := hinv.hmX
  hne_sq heq := fun hYX => hinv.hne_sq heq.symm (funext fun i => by
    have h1 := congrFun hYX ⟨i.val, by omega⟩
    exact h1.symm)
  hmin := by
    constructor
    · rcases hinv.hmin.1 with ⟨u, hust, hud⟩
      exact ⟨swapSlotTm u, by rw [pairAt_swapTm]; exact hust, by rw [vslotDist2_swapTm]; exact hud⟩
    · intro u hust
      rw [← swapSlotTm_invol u, pairAt_swapTm] at hust
      rw [← swapSlotTm_invol u, vslotDist2_swapTm]
      exact hinv.hmin.2 (swapSlotTm u) hust
  hnq u := by
    rw [← swapSlotTm_invol u, pairAt_swapTm]
    exact hinv.hnq (swapSlotTm u)
  hstarX := hinv.hstarY
  hstarY := hinv.hstarX
  hsconn u v hu hv := by
    rw [← swapSlotTm_invol u, ← swapSlotTm_invol v]
    rw [← swapSlotTm_invol u, pairAt_swapTm] at hu
    rw [← swapSlotTm_invol v, pairAt_swapTm] at hv
    exact starConn_swapTm (hinv.hsconn (swapSlotTm u) (swapSlotTm v) hu hv)
  h01 := hinv.h01
  h02 := hinv.h02
  h03 := hinv.h03
  h12 := hinv.h12
  h13 := hinv.h13
  h23 := hinv.h23
  hreach u hu := by
    rw [← swapSlotTm_invol u]
    rw [← swapSlotTm_invol u, pairAt_swapTm] at hu
    exact reach2_swapTm (hinv.hreach (swapSlotTm u) hu)
  hb0 := blocks2_swap hinv.hb0
  hb1 := blocks2_swap hinv.hb1
  hb2 := blocks2_swap hinv.hb2
  hb3 := blocks2_swap hinv.hb3

def revSlotTm (mX mY : Nat) : VSlot mX mY → VSlot mX mY
  | .inl i => .inl ⟨mX - 1 - i.val, by omega⟩
  | .inr j => .inr ⟨mY - 1 - j.val, by omega⟩

theorem revSlotTm_invol (mX mY : Nat) (u : VSlot mX mY) :
    revSlotTm mX mY (revSlotTm mX mY u) = u := by
  cases u with
  | inl i => exact congrArg Sum.inl (Fin.ext (by dsimp [revSlotTm]; omega))
  | inr j => exact congrArg Sum.inr (Fin.ext (by dsimp [revSlotTm]; omega))

theorem pairAt_reverseTm {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (u : VSlot mX mY) :
    pairAt X.reverse Y.reverse (revSlotTm mX mY u) = pairAt X Y u := by
  cases u with
  | inl i =>
    dsimp [revSlotTm, pairAt, PWord.reverse]
    congr 1; exact Fin.ext (by dsimp; omega)
  | inr j =>
    dsimp [revSlotTm, pairAt, PWord.reverse]
    congr 1; exact Fin.ext (by dsimp; omega)

theorem vslotDist2_reverseTm (mX mY : Nat) (u : VSlot mX mY) :
    vslotDist2 mX mY (revSlotTm mX mY u) = vslotDist2 mX mY u := by
  cases u with
  | inl i => dsimp [revSlotTm, vslotDist2, slotDist]; omega
  | inr j => dsimp [revSlotTm, vslotDist2, slotDist]; omega

theorem fullMatchCross_reverseTm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (hfc : FullMatchCross X Y delta) :
    FullMatchCross X.reverse Y.reverse ((mX : Int) - (mY : Int) - delta) := by
  constructor
  · intro heq
    have h0 := hfc.1 heq
    omega
  · intro x hx y hy hrel
    dsimp [PWord.reverse]
    exact hfc.2 (mX - 1 - x) (by omega) (mY - 1 - y) (by omega) (by omega)

theorem fullMatchEdge_reverseTm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {a b : VSlot mX mY} (he : FullMatchEdge X Y a b) :
    FullMatchEdge X.reverse Y.reverse (revSlotTm mX mY a) (revSlotTm mX mY b) := by
  rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inl ⟨⟨mX - 1 - i₂.val, by omega⟩, ⟨mX - 1 - i₁.val, by omega⟩, p, hp0,
      fullMatch1_reverse_tm hfm, by dsimp; omega, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨⟨mY - 1 - j₂.val, by omega⟩, ⟨mY - 1 - j₁.val, by omega⟩, p, hp0,
      fullMatch1_reverse_tm hfm, by dsimp; omega, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨⟨mX - 1 - i.val, by omega⟩, ⟨mY - 1 - j.val, by omega⟩,
      (mX : Int) - (mY : Int) - delta, fullMatchCross_reverseTm hfc, by dsimp; omega, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

theorem starConn_reverseTm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {u v : VSlot mX mY}
    (hs : StarConn X Y u v) : StarConn X.reverse Y.reverse (revSlotTm mX mY u) (revSlotTm mX mY v) := by
  induction hs with
  | refl h => exact StarConn.refl _ (by rw [pairAt_reverseTm]; exact h)
  | step _ he hw ih =>
    exact StarConn.step ih (fullMatchEdge_reverseTm he) (by rw [pairAt_reverseTm]; exact hw)

theorem reach2_reverseTm {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {u : VSlot mX mY}
    (hr : Reach2 X Y dstar u) : Reach2 X.reverse Y.reverse dstar (revSlotTm mX mY u) := by
  induction hr with
  | shell u hnq hle =>
    exact Reach2.shell _ (by rw [pairAt_reverseTm]; exact hnq) (by rw [vslotDist2_reverseTm]; exact hle)
  | step u v _ he hnq ih =>
    exact Reach2.step _ _ ih (fullMatchEdge_reverseTm he) (by rw [pairAt_reverseTm]; exact hnq)

theorem pword_reverse_inj {m q : Nat} {X Y : PWord m q} (h : X.reverse = Y.reverse) : X = Y := by
  rw [← PWord.reverse_reverse X, ← PWord.reverse_reverse Y, h]

theorem rectTwoSidedInv_reverse {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) :
    RectTwoSidedInv X.reverse Y.reverse dstar c₀ c₁ c₂ c₃ where
  hd1 := hinv.hd1
  hmX := hinv.hmX
  hmY := hinv.hmY
  hne_sq heq := fun hrev => by
    subst heq
    apply hinv.hne_sq rfl
    funext i
    have h1 := congrFun hrev ⟨mX - 1 - i.val, by omega⟩
    dsimp [PWord.reverse] at h1
    have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    exact h1
  hmin := by
    constructor
    · rcases hinv.hmin.1 with ⟨u, hust, hud⟩
      exact ⟨revSlotTm mX mY u, by rw [pairAt_reverseTm]; exact hust,
        by rw [vslotDist2_reverseTm]; exact hud⟩
    · intro u hust
      rw [← revSlotTm_invol mX mY u, pairAt_reverseTm] at hust
      rw [← revSlotTm_invol mX mY u, vslotDist2_reverseTm]
      exact hinv.hmin.2 (revSlotTm mX mY u) hust
  hnq u := by
    rw [← revSlotTm_invol mX mY u, pairAt_reverseTm]
    exact hinv.hnq (revSlotTm mX mY u)
  hstarX := by
    rcases hinv.hstarX with ⟨i, hi⟩
    refine ⟨⟨mX - 1 - i.val, by omega⟩, ?_⟩
    dsimp [PWord.reverse]
    have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hi
  hstarY := by
    rcases hinv.hstarY with ⟨j, hj⟩
    refine ⟨⟨mY - 1 - j.val, by omega⟩, ?_⟩
    dsimp [PWord.reverse]
    have hidx : (⟨mY - 1 - (mY - 1 - j.val), by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hj
  hsconn u v hu hv := by
    rw [← revSlotTm_invol mX mY u, ← revSlotTm_invol mX mY v]
    rw [← revSlotTm_invol mX mY u, pairAt_reverseTm] at hu
    rw [← revSlotTm_invol mX mY v, pairAt_reverseTm] at hv
    exact starConn_reverseTm (hinv.hsconn (revSlotTm mX mY u) (revSlotTm mX mY v) hu hv)
  h01 := hinv.h01
  h02 := hinv.h02
  h03 := hinv.h03
  h12 := hinv.h12
  h13 := hinv.h13
  h23 := hinv.h23
  hreach u hu := by
    rw [← revSlotTm_invol mX mY u]
    rw [← revSlotTm_invol mX mY u, pairAt_reverseTm] at hu
    exact reach2_reverseTm (hinv.hreach (revSlotTm mX mY u) hu)
  hb0 := blocks2_reverse hinv.hb0
  hb1 := blocks2_reverse hinv.hb1
  hb2 := blocks2_reverse hinv.hb2
  hb3 := blocks2_reverse hinv.hb3

/-! ### Part 2: Same-Word Landing Closure (`one_word_four_blocks_false`, `rect_eq_words_false`) -/

/-- Single-word star connectivity through exact `FullMatch1 W p` (`0 < p`) edges. -/
inductive StarConn1Tm {m q : Nat} (W : PWord m q) : Fin m → Fin m → Prop where
  | refl (u : Fin m) : W u = .star → StarConn1Tm W u u
  | stepRight {u v : Fin m} (p : Nat) (hp0 : 0 < p) (hfm : FullMatch1 W p)
      (hbound : u.val + p < m) :
      StarConn1Tm W v u → W ⟨u.val + p, hbound⟩ = .star →
      StarConn1Tm W v ⟨u.val + p, hbound⟩
  | stepLeft {u v : Fin m} (p : Nat) (hp0 : 0 < p) (hfm : FullMatch1 W p)
      (hbound : p ≤ u.val) :
      StarConn1Tm W v u → W ⟨u.val - p, by omega⟩ = .star →
      StarConn1Tm W v ⟨u.val - p, by omega⟩

private theorem starConn1Tm_reverse {m q : Nat} {W : PWord m q} {u v : Fin m}
    (hs : StarConn1Tm W u v) :
    StarConn1Tm W.reverse ⟨m - 1 - u.val, by omega⟩ ⟨m - 1 - v.val, by omega⟩ := by
  induction hs with
  | refl a ha =>
    apply StarConn1Tm.refl
    dsimp [PWord.reverse]
    have hidx : (⟨m - 1 - (m - 1 - a.val), by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
    rw [hidx]; exact ha
  | @stepRight a b p hp0 hfm hbound hs ha ih =>
    have hfmR := fullMatch1_reverse_tm hfm
    have hle : p ≤ m - 1 - a.val := by omega
    have hstep := StarConn1Tm.stepLeft p hp0 hfmR hle ih ?_
    · have hidx : (⟨m - 1 - a.val - p, by omega⟩ : Fin m) =
          ⟨m - 1 - (a.val + p), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hstep
      exact hstep
    · dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - a.val - p), by omega⟩ : Fin m) = ⟨a.val + p, hbound⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact ha
  | @stepLeft a b p hp0 hfm hbound hs ha ih =>
    have hfmR := fullMatch1_reverse_tm hfm
    have hlt : (m - 1 - a.val) + p < m := by omega
    have hstep := StarConn1Tm.stepRight p hp0 hfmR hlt ih ?_
    · have hidx : (⟨m - 1 - a.val + p, hlt⟩ : Fin m) =
          ⟨m - 1 - (a.val - p), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hstep
      exact hstep
    · dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - a.val + p), by omega⟩ : Fin m) = ⟨a.val - p, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact ha

private theorem reach1_reverse_tm {m q dstar : Nat} {W : PWord m q} {u : Fin m}
    (hr : Reach1 W dstar u) : Reach1 W.reverse dstar ⟨m - 1 - u.val, by omega⟩ := by
  induction hr with
  | shell a hnq hle =>
    apply Reach1.shell
    · dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - a.val), by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hnq
    · dsimp [slotDist] at hle ⊢; omega
  | stepRight a p hp0 hfm hbound hru hnq ih =>
    have hstep := Reach1.stepLeft ⟨m - 1 - a.val, by omega⟩ p hp0 (fullMatch1_reverse_tm hfm)
      (by dsimp; omega) ih ?_
    · have hidx : (⟨m - 1 - a.val - p, by omega⟩ : Fin m) =
          ⟨m - 1 - (a.val + p), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hstep
      exact hstep
    · dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - a.val - p), by omega⟩ : Fin m) = ⟨a.val + p, hbound⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact hnq
  | stepLeft a p hp0 hfm hbound hru hnq ih =>
    have hstep := Reach1.stepRight ⟨m - 1 - a.val, by omega⟩ p hp0 (fullMatch1_reverse_tm hfm)
      (by dsimp; omega) ih ?_
    · have hidx : (⟨m - 1 - a.val + p, by omega⟩ : Fin m) =
          ⟨m - 1 - (a.val - p), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hstep
      exact hstep
    · dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - a.val + p), by omega⟩ : Fin m) = ⟨a.val - p, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact hnq

private theorem reach1_gt_dstar_edge_tm {m q dstar : Nat} {W : PWord m q} {u : Fin m}
    (hgt : dstar < slotDist m u) (hr : Reach1 W dstar u) :
    (∃ p, 0 < p ∧ p ≤ u.val ∧ FullMatch1 W p) ∨
    (∃ p, 0 < p ∧ u.val + p < m ∧ FullMatch1 W p) := by
  cases hr with
  | shell _ _ hle => omega
  | stepRight v p hp0 hfm hbound _ _ =>
    left; exact ⟨p, hp0, by dsimp; omega, hfm⟩
  | stepLeft v p hp0 hfm hbound _ _ =>
    right; exact ⟨p, hp0, by dsimp; omega, hfm⟩

private theorem sort3_distinct {a b c : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : Nat,
      (x = a ∨ x = b ∨ x = c) ∧
      (y = a ∨ y = b ∨ y = c) ∧
      (z = a ∨ z = b ∨ z = c) ∧
      x < y ∧ y < z := by
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h1, h2⟩
    · by_cases h3 : a < c
      · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), h3, by omega⟩
      · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), by omega, h1⟩
  · by_cases h2 : a < c
    · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), by omega, h2⟩
    · by_cases h3 : b < c
      · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, h3, by omega⟩
      · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, by omega, by omega⟩

private theorem four_distinct_top3 {f : Fin 4 → Nat}
    (hf_inj : ∀ i j : Fin 4, i ≠ j → f i ≠ f j) :
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      f a < f b ∧ f b < f c ∧ f c < f d := by
  have fin4_ne : ∀ {a b : Fin 4}, a.val ≠ b.val → a ≠ b := fun h heq => h (congrArg Fin.val heq)
  have hpick : ∀ i : Fin 4,
      (∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) := by
    intro ⟨iv, hiv⟩
    rcases iv with _ | _ | _ | _ | k
    · exact ⟨1, 2, 3, fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega),
        fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega)⟩
    · exact ⟨0, 2, 3, fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega),
        fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega)⟩
    · exact ⟨0, 1, 3, fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega),
        fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega)⟩
    · exact ⟨0, 1, 2, fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega),
        fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega), fin4_ne (by dsimp; omega)⟩
    · omega
  have hmin : ∃ i0 : Fin 4, ∀ j : Fin 4, i0 ≠ j → f i0 < f j := by
    by_cases h0 : f 0 ≤ f 1 ∧ f 0 ≤ f 2 ∧ f 0 ≤ f 3
    · refine ⟨0, fun ⟨jv, hjv⟩ hj => ?_⟩
      have hne := hf_inj 0 ⟨jv, hjv⟩ hj
      rcases jv with _ | _ | _ | _ | k
      · exact absurd rfl hj
      · change f 0 < f 1; have h01 := hf_inj 0 1 (fin4_ne (by dsimp; omega)); omega
      · change f 0 < f 2; have h02 := hf_inj 0 2 (fin4_ne (by dsimp; omega)); omega
      · change f 0 < f 3; have h03 := hf_inj 0 3 (fin4_ne (by dsimp; omega)); omega
      · omega
    · by_cases h1 : f 1 ≤ f 0 ∧ f 1 ≤ f 2 ∧ f 1 ≤ f 3
      · refine ⟨1, fun ⟨jv, hjv⟩ hj => ?_⟩
        rcases jv with _ | _ | _ | _ | k
        · change f 1 < f 0; have h10 := hf_inj 1 0 (fin4_ne (by dsimp; omega)); omega
        · exact absurd rfl hj
        · change f 1 < f 2; have h12 := hf_inj 1 2 (fin4_ne (by dsimp; omega)); omega
        · change f 1 < f 3; have h13 := hf_inj 1 3 (fin4_ne (by dsimp; omega)); omega
        · omega
      · by_cases h2 : f 2 ≤ f 0 ∧ f 2 ≤ f 1 ∧ f 2 ≤ f 3
        · refine ⟨2, fun ⟨jv, hjv⟩ hj => ?_⟩
          rcases jv with _ | _ | _ | _ | k
          · change f 2 < f 0; have h20 := hf_inj 2 0 (fin4_ne (by dsimp; omega)); omega
          · change f 2 < f 1; have h21 := hf_inj 2 1 (fin4_ne (by dsimp; omega)); omega
          · exact absurd rfl hj
          · change f 2 < f 3; have h23 := hf_inj 2 3 (fin4_ne (by dsimp; omega)); omega
          · omega
        · refine ⟨3, fun ⟨jv, hjv⟩ hj => ?_⟩
          rcases jv with _ | _ | _ | _ | k
          · change f 3 < f 0; have h30 := hf_inj 3 0 (fin4_ne (by dsimp; omega)); omega
          · change f 3 < f 1; have h31 := hf_inj 3 1 (fin4_ne (by dsimp; omega)); omega
          · change f 3 < f 2; have h32 := hf_inj 3 2 (fin4_ne (by dsimp; omega)); omega
          · exact absurd rfl hj
          · omega
  rcases hmin with ⟨i0, hi0⟩
  rcases hpick i0 with ⟨j1, j2, j3, hj01, hj02, hj03, h12, h13, h23⟩
  have hsort3 : ∀ {x y z : Fin 4}, x ≠ y → x ≠ z → y ≠ z →
      ∃ p q r : Fin 4, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) ∧ (r = x ∨ r = y ∨ r = z) ∧
        f p < f q ∧ f q < f r := by
    intro x y z hxy hxz hyz
    have hfx := hf_inj x y hxy
    have hfy := hf_inj x z hxz
    have hfz := hf_inj y z hyz
    by_cases h1 : f x < f y
    · by_cases h2 : f y < f z
      · exact ⟨x, y, z, hxy, hxz, hyz, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h1, h2⟩
      · by_cases h3 : f x < f z
        · exact ⟨x, z, y, hxz, hxy, hyz.symm, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), h3, by omega⟩
        · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), by omega, h1⟩
    · by_cases h2 : f x < f z
      · exact ⟨y, x, z, hxy.symm, hyz, hxz, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), by omega, h2⟩
      · by_cases h3 : f y < f z
        · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, h3, by omega⟩
        · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, by omega, by omega⟩
  rcases hsort3 h12 h13 h23 with ⟨b, c, d, hbc, hbd, hcd, hb_mem, hc_mem, hd_mem, hfbc, hfcd⟩
  have hib : i0 ≠ b := fun h => by
    subst h; rcases hb_mem with h | h | h
    · exact hj01 h
    · exact hj02 h
    · exact hj03 h
  have hic : i0 ≠ c := fun h => by
    subst h; rcases hc_mem with h | h | h
    · exact hj01 h
    · exact hj02 h
    · exact hj03 h
  have hid : i0 ≠ d := fun h => by
    subst h; rcases hd_mem with h | h | h
    · exact hj01 h
    · exact hj02 h
    · exact hj03 h
  exact ⟨i0, b, c, d, hib, hic, hid, hbc, hbd, hcd, hi0 b hib, hfbc, hfcd⟩

private theorem blocks1_not_star_eq {m q : Nat} {W : PWord m q} {c : Fin q} {s : Nat}
    (hb : Blocks1 W c s) {j : Nat} (hj : j + s < m)
    (hn1 : W ⟨j, by omega⟩ ≠ .star) (hn2 : W ⟨j + s, hj⟩ ≠ .star) :
    W ⟨j, by omega⟩ = W ⟨j + s, hj⟩ := by
  rcases blocks1_pair_rel hb hj with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd hst hn1
  · exact absurd hst hn2

private theorem one_word_norm_caseB_false {m q dstar : Nat} {W : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 1 ≤ m)
    (hmin : HasMinStarDist1 W dstar)
    (_hnq : ∀ i : Fin m, W i ≠ .qmark)
    (hsconn : ∀ i j : Fin m, W i = .star → W j = .star → StarConn1Tm W i j)
    (hWd : W ⟨dstar, by omega⟩ = .star)
    (hno_short : ∀ p : Nat, 0 < p → p ≤ m - dstar - 2 → ¬ FullMatch1 W p)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : Fin m,
      (W u = .col c₀ ∨ W u = .col c₁ ∨ W u = .col c₂ ∨ W u = .col c₃) → Reach1 W dstar u)
    {s₀ s₁ s₂ s₃ : Nat}
    (hb0 : Blocks1 W c₀ s₀) (hb1 : Blocks1 W c₁ s₁)
    (hb2 : Blocks1 W c₂ s₂) (hb3 : Blocks1 W c₃ s₃) : False := by
  -- 1. No FullMatch1 W p edge can connect two stars, so `dstar` is the unique star in W.
  have hno_star_step : ∀ {a b : Fin m} {p : Nat}, 0 < p → FullMatch1 W p →
      a.val + p < m → b.val = a.val + p → W a = .star → W b = .star → False := by
    intro a b p hp0 hfm _ hsum ha hb
    have hda := hmin.2 a ha
    have hdb := hmin.2 b hb
    dsimp [slotDist] at hda hdb
    exact hno_short p hp0 (by omega) hfm
  have hstar_uniq : ∀ i : Fin m, W i = .star → i.val = dstar := by
    intro i hi
    have hsc := hsconn ⟨dstar, by omega⟩ i hWd hi
    have haux : ∀ {u v : Fin m}, u.val = dstar → StarConn1Tm W u v → v.val = dstar := by
      intro u v hu hscv
      induction hscv with
      | refl _ => exact hu
      | @stepRight a _ p hp0 hfm hbound hsc_a hst ih =>
        have ha : W a = .star := by
          clear hst hbound hfm hp0 ih
          induction hsc_a with
          | refl _ h => exact h
          | stepRight _ _ _ _ _ h => exact h
          | stepLeft _ _ _ _ _ h => exact h
        exact absurd hst (fun hst' => hno_star_step hp0 hfm hbound rfl ha hst')
      | @stepLeft a _ p hp0 hfm hbound hsc_a hst ih =>
        have ha : W a = .star := by
          clear hst hbound hfm hp0 ih
          induction hsc_a with
          | refl _ h => exact h
          | stepRight _ _ _ _ _ h => exact h
          | stepLeft _ _ _ _ _ h => exact h
        have hlt : (a.val - p) + p < m := by omega
        have hsum : a.val = (a.val - p) + p := by omega
        exact absurd ha (fun ha' => hno_star_step hp0 hfm hlt hsum hst ha')
    exact haux rfl hsc
  -- 2. Every Reach1 W dstar u lies in Shell(W) = {u.val ≤ dstar ∨ m - 1 - dstar ≤ u.val}.
  have hreach_shell : ∀ {u : Fin m}, Reach1 W dstar u →
      u.val ≤ dstar ∨ m - 1 - dstar ≤ u.val := by
    intro u hru
    cases hru with
    | shell _ _ hle =>
      dsimp [slotDist] at hle; omega
    | stepRight v p hp0 hfm hbound _ _ =>
      have hpge : m - dstar - 1 ≤ p := Classical.byContradiction fun hlt =>
        hno_short p hp0 (by omega) hfm
      right; dsimp; omega
    | stepLeft v p hp0 hfm hbound _ _ =>
      have hpge : m - dstar - 1 ≤ p := Classical.byContradiction fun hlt =>
        hno_short p hp0 (by omega) hfm
      left; dsimp; omega
  -- 3. Pick 3 of the 4 blocked colours with shifts dstar + 1 ≤ t₁ < t₂ < t₃.
  let cols : Fin 4 → Fin q
    | ⟨0, _⟩ => c₀
    | ⟨1, _⟩ => c₁
    | ⟨2, _⟩ => c₂
    | ⟨3, _⟩ => c₃
  let shs : Fin 4 → Nat
    | ⟨0, _⟩ => s₀
    | ⟨1, _⟩ => s₁
    | ⟨2, _⟩ => s₂
    | ⟨3, _⟩ => s₃
  have hblks : ∀ i : Fin 4, Blocks1 W (cols i) (shs i) := fun i => by
    rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · omega
  have hcols_inj : ∀ i j : Fin 4, i ≠ j → cols i ≠ cols j := fun i j hij => by
    rcases i with ⟨_ | _ | _ | _ | ki, hki⟩ <;> rcases j with ⟨_ | _ | _ | _ | kj, hkj⟩
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h03
    · omega
    · exact h01.symm
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · omega
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hij
    · exact h23
    · omega
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hij
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  have hshs_inj : ∀ i j : Fin 4, i ≠ j → shs i ≠ shs j := fun i j hij heq =>
    hcols_inj i j hij (blocks1_same_shift_eq_col (hblks i) (heq ▸ hblks j))
  rcases four_distinct_top3 hshs_inj with
    ⟨i0, i1, i2, i3, h01i, _, _, h12i, _, _, h01s, h12s, h23s⟩
  let t₁ := shs i1; let t₂ := shs i2; let t₃ := shs i3
  let a₁ := cols i1; let a₂ := cols i2; let a₃ := cols i3
  have ha12 : a₁ ≠ a₂ := hcols_inj i1 i2 h12i
  have ht1_ge : dstar + 1 ≤ t₁ := by
    have := xx_push_lemma (hblks i0) (hblks i1) (hcols_inj i0 i1 h01i) h01s hmin.2
    omega
  -- 4. For k ∈ {1, 2, 3}, the (*, aₖ) pair in `Blocks1 W aₖ tₖ` must start at `dstar`.
  have hcol_at : ∀ {c : Fin q} {t : Nat}, dstar + 1 ≤ t → Blocks1 W c t →
      ∃ hlt : dstar + t < m, W ⟨dstar + t, hlt⟩ = .col c := by
    intro c t ht hb
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
    · have hjd : j = dstar := hstar_uniq ⟨j, by omega⟩ hst
      subst hjd
      exact ⟨hj, hc⟩
    · have hjd : j + t = dstar := hstar_uniq ⟨j + t, hj⟩ hst
      omega
  rcases hcol_at ht1_ge (hblks i1) with ⟨hlt1, hW1⟩
  rcases hcol_at (by omega : dstar + 1 ≤ t₂) (hblks i2) with ⟨hlt2, hW2⟩
  rcases hcol_at (by omega : dstar + 1 ≤ t₃) (hblks i3) with ⟨hlt3, hW3⟩
  -- 5. Since `dstar + t₃ > dstar` and `W[dstar + t₃] = .col a₃`, Reach1 puts `dstar + t₃` in Shell_R.
  have hcol_in : ∀ k : Fin 4, cols k = c₀ ∨ cols k = c₁ ∨ cols k = c₂ ∨ cols k = c₃ := fun k => by
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · omega
  have hr1 := hreach_shell (hreach ⟨dstar + t₁, hlt1⟩ (by
    rw [hW1]; rcases hcol_in i1 with h | h | h | h <;> simp [h]))
  have hr3 := hreach_shell (hreach ⟨dstar + t₃, hlt3⟩ (by
    rw [hW3]; rcases hcol_in i3 with h | h | h | h <;> simp [h]))
  have hspan : t₃ - t₁ ≤ dstar := by
    dsimp at hr1 hr3
    omega
  -- 6. Vcore Window Law 2 on `dstar + 1 ≤ t₁ < t₂ < t₃` with `t₃ - t₁ ≤ dstar`.
  let δ₁ := t₂ - t₁
  let δ₂ := t₃ - t₂
  let k := dstar - (δ₁ + δ₂)
  let k' := dstar - δ₂
  have hk_ne : k ≠ dstar := by dsimp [k, δ₁, δ₂]; omega
  have hk'_ne : k' ≠ dstar := by dsimp [k', δ₂]; omega
  have hkt3 : k + t₃ < m := by dsimp [k, δ₁, δ₂]; omega
  have hkt2 : k + t₂ < m := by dsimp [k, δ₁, δ₂]; omega
  have hk't1 : k' + t₁ < m := by dsimp [k', δ₂]; omega
  have hk't3 : k' + t₃ < m := by dsimp [k', δ₂]; omega
  have hW_k_ne : W ⟨k, by omega⟩ ≠ .star := fun h => hk_ne (hstar_uniq ⟨k, by omega⟩ h)
  have hW_kt2_ne : W ⟨k + t₂, hkt2⟩ ≠ .star := fun h => by
    have := hstar_uniq ⟨k + t₂, hkt2⟩ h
    dsimp [k, δ₁, δ₂] at this; omega
  have hW_kt3_ne : W ⟨k + t₃, hkt3⟩ ≠ .star := fun h => by
    have := hstar_uniq ⟨k + t₃, hkt3⟩ h
    dsimp [k, δ₁, δ₂] at this; omega
  have hW_k'_ne : W ⟨k', by omega⟩ ≠ .star := fun h => hk'_ne (hstar_uniq ⟨k', by omega⟩ h)
  have hW_k't1_ne : W ⟨k' + t₁, hk't1⟩ ≠ .star := fun h => by
    have := hstar_uniq ⟨k' + t₁, hk't1⟩ h
    dsimp [k', δ₂] at this; omega
  have hW_k't3_ne : W ⟨k' + t₃, hk't3⟩ ≠ .star := fun h => by
    have := hstar_uniq ⟨k' + t₃, hk't3⟩ h
    dsimp [k', δ₂] at this; omega
  have eq1 : W ⟨k, by omega⟩ = W ⟨k + t₃, hkt3⟩ :=
    blocks1_not_star_eq (hblks i3) hkt3 hW_k_ne hW_kt3_ne
  have eq2 : W ⟨k, by omega⟩ = W ⟨k + t₂, hkt2⟩ :=
    blocks1_not_star_eq (hblks i2) hkt2 hW_k_ne hW_kt2_ne
  have eq3 : W ⟨k', by omega⟩ = W ⟨k' + t₁, hk't1⟩ :=
    blocks1_not_star_eq (hblks i1) hk't1 hW_k'_ne hW_k't1_ne
  have eq4 : W ⟨k', by omega⟩ = W ⟨k' + t₃, hk't3⟩ :=
    blocks1_not_star_eq (hblks i3) hk't3 hW_k'_ne hW_k't3_ne
  have idx_kt3 : (⟨k + t₃, hkt3⟩ : Fin m) = ⟨dstar + t₁, hlt1⟩ :=
    Fin.ext (by dsimp [k, δ₁, δ₂]; omega)
  have idx_kt2 : (⟨k + t₂, hkt2⟩ : Fin m) = ⟨k' + t₁, hk't1⟩ :=
    Fin.ext (by dsimp [k, k', δ₁, δ₂]; omega)
  have idx_k't3 : (⟨k' + t₃, hk't3⟩ : Fin m) = ⟨dstar + t₂, hlt2⟩ :=
    Fin.ext (by dsimp [k', δ₂]; omega)
  rw [idx_kt3, hW1] at eq1
  rw [idx_kt2] at eq2
  rw [idx_k't3, hW2] at eq4
  have hcol_eq : (Sym.col a₁ : Sym q) = .col a₂ :=
    eq1.symm.trans (eq2.trans (eq3.symm.trans eq4))
  exact ha12 (sym_col_inj_tm hcol_eq)

/-- Unconditional single-word closure for 4 distinct blocked colours with `StarConn1Tm` and `Reach1`. -/
theorem one_word_four_blocks_false :
    ∀ (m : Nat) {q : Nat} (W : PWord m q) (dstar : Nat)
      {c₀ c₁ c₂ c₃ : Fin q} {s₀ s₁ s₂ s₃ : Nat},
      1 ≤ dstar →
      2 * dstar + 1 ≤ m →
      HasMinStarDist1 W dstar →
      (∀ i : Fin m, W i ≠ .qmark) →
      (∀ i j : Fin m, W i = .star → W j = .star → StarConn1Tm W i j) →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      (∀ u : Fin m,
        (W u = .col c₀ ∨ W u = .col c₁ ∨ W u = .col c₂ ∨ W u = .col c₃) →
        Reach1 W dstar u) →
      Blocks1 W c₀ s₀ → Blocks1 W c₁ s₁ → Blocks1 W c₂ s₂ → Blocks1 W c₃ s₃ →
      False := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q W dstar c₀ c₁ c₂ c₃ s₀ s₁ s₂ s₃ hd1 hm hmin hnq hsconn
      h01 h02 h03 h12 h13 h23 hreach hb0 hb1 hb2 hb3
    by_cases hper : ∃ p : Nat, 0 < p ∧ p ≤ m - dstar - 2 ∧ FullMatch1 W p
    · -- Case A: contract minimal `FullMatch1` period `p₀ ≤ m - dstar - 2`.
      rcases exists_min_nat hper with ⟨p₀, ⟨hp0_pos, hp0_le, hp0_fm⟩, hmin_p⟩
      have hp0_ge : dstar + 1 ≤ p₀ := Classical.byContradiction fun hlt =>
        fullMatch1_no_short_period_of_star hmin.2 ⟨hmin.1.choose, hmin.1.choose_spec.1⟩
          hp0_pos (by omega) hp0_fm
      let m' := m - p₀
      let B : PWord m' q := fun i => W ⟨i.val, by omega⟩
      have hm'_lt : m' < m := by dsimp [m']; omega
      have hm'_ge : 2 * dstar + 1 ≤ m' := by
        rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
        have hcases : u₀.val = dstar ∨ m - 1 - u₀.val = dstar := by
          dsimp [slotDist] at hu₀_dist; omega
        rcases hcases with hu_l | hu_r
        · have hidx_st : W ⟨dstar + p₀, by omega⟩ = .star := by
            have h := hp0_fm dstar (by omega)
            have ha : (⟨dstar, by omega⟩ : Fin m) = u₀ := Fin.ext (by dsimp; exact hu_l.symm)
            rw [ha] at h; exact h.symm.trans hu₀_st
          have hd := hmin.2 ⟨dstar + p₀, by omega⟩ hidx_st
          dsimp [slotDist] at hd; dsimp [m']; omega
        · have hidx_st : W ⟨u₀.val - p₀, by omega⟩ = .star := by
            have h := hp0_fm (u₀.val - p₀) (by omega)
            have ha : (⟨(u₀.val - p₀) + p₀, by omega⟩ : Fin m) = u₀ :=
              Fin.ext (by dsimp; omega)
            rw [ha] at h; exact h.trans hu₀_st
          have hd := hmin.2 ⟨u₀.val - p₀, by omega⟩ hidx_st
          dsimp [slotDist] at hd; dsimp [m']; omega
      -- No FullMatch1 W p with `0 < p < m` can hit the gap `[m' .. p₀ - 1]`.
      have hgap_deg0 : ∀ (v : Fin m), m' ≤ v.val → v.val < p₀ →
          ¬ ∃ p : Nat, 0 < p ∧ (p ≤ v.val ∨ v.val + p < m) ∧ FullMatch1 W p := by
        intro v hvm hvp ⟨p, hp0, hside, hfm⟩
        have hp_ge : p₀ ≤ p := by
          apply Classical.byContradiction; intro hlt
          exact absurd (hmin_p p ⟨hp0, by omega, hfm⟩) (by omega)
        rcases hside with h1 | h2
        · omega
        · dsimp [m'] at hvm; omega
      have hgap_nocol : ∀ (v : Fin m), m' ≤ v.val → v.val < p₀ →
          ¬ (W v = .col c₀ ∨ W v = .col c₁ ∨ W v = .col c₂ ∨ W v = .col c₃) := by
        intro v hvm hvp hcol
        have hgt : dstar < slotDist m v := by
          dsimp [slotDist, m'] at hvm ⊢; omega
        rcases reach1_gt_dstar_edge_tm hgt (hreach v hcol) with
          ⟨p, hp0, hle, hfm⟩ | ⟨p, hp0, hlt, hfm⟩
        · exact hgap_deg0 v hvm hvp ⟨p, hp0, Or.inl hle, hfm⟩
        · exact hgap_deg0 v hvm hvp ⟨p, hp0, Or.inr hlt, hfm⟩
      have hgap_nostar : ∀ (v : Fin m), m' ≤ v.val → v.val < p₀ → W v ≠ .star := by
        intro v hvm hvp hvst
        rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
        have hu_sh : slotDist m u₀ ≤ dstar := by omega
        have hv_ne : v ≠ u₀ := fun heq => by
          rw [heq] at hvm hvp
          dsimp [slotDist, m'] at hu_sh; omega
        have hsc := hsconn u₀ v hu₀_st hvst
        have aux : ∀ {w : Fin m}, StarConn1Tm W u₀ w → w ≠ u₀ →
            ∃ p : Nat, 0 < p ∧ (p ≤ w.val ∨ w.val + p < m) ∧ FullMatch1 W p := by
          intro w hscw hne
          cases hscw with
          | refl _ => exact absurd rfl hne
          | stepRight p hp0 hfm _ _ _ => exact ⟨p, hp0, Or.inl (by dsimp; omega), hfm⟩
          | stepLeft p hp0 hfm _ _ _ => exact ⟨p, hp0, Or.inr (by dsimp; omega), hfm⟩
        exact hgap_deg0 v hvm hvp (aux hsc hv_ne)
      have hmin_B : HasMinStarDist1 B dstar := by
        constructor
        · rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
          have hcases : u₀.val = dstar ∨ m - 1 - u₀.val = dstar := by
            dsimp [slotDist] at hu₀_dist; omega
          rcases hcases with hu_l | hu_r
          · refine ⟨⟨dstar, by omega⟩, ?_, ?_⟩
            · dsimp [B]
              have ha : (⟨dstar, by omega⟩ : Fin m) = u₀ := Fin.ext (by dsimp; exact hu_l.symm)
              rw [ha]; exact hu₀_st
            · dsimp [slotDist]; omega
          · refine ⟨⟨u₀.val - p₀, by dsimp [m']; omega⟩, ?_, ?_⟩
            · dsimp [B]
              have h := hp0_fm (u₀.val - p₀) (by omega)
              have ha : (⟨(u₀.val - p₀) + p₀, by omega⟩ : Fin m) = u₀ :=
                Fin.ext (by dsimp; omega)
              rw [ha] at h; exact h.trans hu₀_st
            · dsimp [slotDist, m']; omega
        · intro i hi
          have hd1' := hmin.2 ⟨i.val, by omega⟩ hi
          have hi_suf : W ⟨i.val + p₀, by dsimp [m'] at i; omega⟩ = .star :=
            (hp0_fm i.val (by dsimp [m'] at i; omega)).symm.trans hi
          have hd2' := hmin.2 ⟨i.val + p₀, by dsimp [m'] at i; omega⟩ hi_suf
          dsimp [slotDist] at hd1' hd2' ⊢; omega
      have hnq_B : ∀ i : Fin m', B i ≠ .qmark := fun i => hnq ⟨i.val, by omega⟩
      have hW_to_B_fm : ∀ {p : Nat}, 0 < p → p < m → FullMatch1 W p →
          p = p₀ ∨ (p₀ < p ∧ m' < p ∧ FullMatch1 B (p - p₀)) ∨ (p₀ < p ∧ p ≤ m' ∧ p₀ ∣ p) := by
        intro p hp0 hpm hfm
        have hp_ge : p₀ ≤ p := Classical.byContradiction fun hlt => by
          have := hmin_p p ⟨hp0, by omega, hfm⟩; omega
        by_cases hpeq : p = p₀
        · exact Or.inl hpeq
        · by_cases hpm' : m' < p
          · refine Or.inr (Or.inl ⟨by omega, hpm', fun j hj => ?_⟩)
            dsimp [B]
            have hj1 : j + (p - p₀) < m' := hj
            have heq1 := hfm j (by dsimp [m'] at hj1; omega)
            have heq2 := hp0_fm (j + (p - p₀)) (by dsimp [m'] at hj1; omega)
            have hidx : (⟨j + (p - p₀) + p₀, by dsimp [m'] at hj1; omega⟩ : Fin m) =
                ⟨j + p, by dsimp [m'] at hj1; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at heq2
            exact heq1.trans heq2.symm
          · have hfw : FullMatch1 W (Nat.gcd p₀ p) :=
              fullMatch1_fine_wilf hp0_fm hfm hp0_pos hp0 (by dsimp [m'] at hpm'; omega)
            have hgcd_pos : 0 < Nat.gcd p₀ p := Nat.gcd_pos_of_pos_left p hp0_pos
            have hgcd_le : Nat.gcd p₀ p ≤ p₀ := Nat.le_of_dvd hp0_pos (Nat.gcd_dvd_left p₀ p)
            have hgcd_eq : Nat.gcd p₀ p = p₀ := Classical.byContradiction fun hne => by
              have := hmin_p (Nat.gcd p₀ p) ⟨hgcd_pos, by omega, hfw⟩
              omega
            refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
            rw [← hgcd_eq]
            exact Nat.gcd_dvd_right p₀ p
      -- Project W slots outside `[m' .. p₀ - 1]` to `Fin m'`.
      have hB_p0 : FullMatch1 B p₀ := fun j hj => hp0_fm j (by dsimp [m'] at hj; omega)
      -- Projection of non-gap index in Fin m to Fin m'.
      let piB (v : Fin m) (hv : v.val < m' ∨ p₀ ≤ v.val) : Fin m' :=
        ⟨if v.val < m' then v.val else v.val - p₀, by split <;> omega⟩
      have hB_pi : ∀ (v : Fin m) (hv : v.val < m' ∨ p₀ ≤ v.val), B (piB v hv) = W v := by
        intro v hv
        dsimp [B, piB]
        split
        · rfl
        · have hv_ge : p₀ ≤ v.val := by omega
          have h := hp0_fm (v.val - p₀) (by omega)
          have hidx : (⟨(v.val - p₀) + p₀, by omega⟩ : Fin m) = v :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h
          exact h
      -- Walk helpers in B along `FullMatch1 B p₀`.
      have reach1_walk_r : ∀ (k a : Nat) (ha : a + k * p₀ < m'),
          Reach1 B dstar ⟨a, by omega⟩ → Reach1 B dstar ⟨a + k * p₀, ha⟩ := by
        intro k; induction k with
        | zero => intro a ha hr; simpa using hr
        | succ k ih_k =>
          intro a ha hr
          have hk_mul : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
          have ha0 : a + k * p₀ < m' := by omega
          have h1 := ih_k a ha0 hr
          have hbound : (a + k * p₀) + p₀ < m' := by omega
          have hs := Reach1.stepRight ⟨a + k * p₀, ha0⟩ p₀ hp0_pos hB_p0
            hbound h1 (hnq_B _)
          have hidx : (⟨(a + k * p₀) + p₀, hbound⟩ : Fin m') = ⟨a + (k + 1) * p₀, ha⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hs
      have reach1_walk_l : ∀ (k a : Nat) (hka : k * p₀ ≤ a) (ha : a < m'),
          Reach1 B dstar ⟨a, ha⟩ → Reach1 B dstar ⟨a - k * p₀, by omega⟩ := by
        intro k; induction k with
        | zero => intro a _ ha hr; simpa using hr
        | succ k ih_k =>
          intro a hka ha hr
          have hk_mul : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
          have h1 := ih_k a (by omega) ha hr
          have hs := Reach1.stepLeft ⟨a - k * p₀, by omega⟩ p₀ hp0_pos hB_p0
            (by dsimp; omega) h1 (hnq_B _)
          have hidx : (⟨a - k * p₀ - p₀, by omega⟩ : Fin m') = ⟨a - (k + 1) * p₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hs
      have hB_p0_mul_eq : ∀ (k a : Nat) (ha : a + k * p₀ < m'),
          B ⟨a + k * p₀, ha⟩ = B ⟨a, by omega⟩ := by
        intro k; induction k with
        | zero => intro a ha; simp
        | succ k ih_k =>
          intro a ha
          have hk_mul : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
          have ha0 : a + k * p₀ < m' := by omega
          have he := hB_p0 (a + k * p₀) (by omega)
          have hidx : (⟨(a + k * p₀) + p₀, by omega⟩ : Fin m') = ⟨a + (k + 1) * p₀, ha⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at he
          exact he.symm.trans (ih_k a ha0)
      have starConn_walk_r : ∀ (k a : Nat) (ha : a + k * p₀ < m')
          (st : Fin m'), B ⟨a, by omega⟩ = .star → StarConn1Tm B st ⟨a, by omega⟩ →
          StarConn1Tm B st ⟨a + k * p₀, ha⟩ := by
        intro k; induction k with
        | zero => intro a ha st _ hsc; simpa using hsc
        | succ k ih_k =>
          intro a ha st hBst hsc
          have hk_mul : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
          have ha0 : a + k * p₀ < m' := by omega
          have h1 := ih_k a ha0 st hBst hsc
          have hbound : (a + k * p₀) + p₀ < m' := by omega
          have hst_next : B ⟨(a + k * p₀) + p₀, hbound⟩ = .star := by
            have hidx : (⟨(a + k * p₀) + p₀, hbound⟩ : Fin m') = ⟨a + (k + 1) * p₀, ha⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hB_p0_mul_eq (k + 1) a ha]; exact hBst
          have hstep := StarConn1Tm.stepRight p₀ hp0_pos hB_p0 hbound h1 hst_next
          have hidx : (⟨(a + k * p₀) + p₀, hbound⟩ : Fin m') = ⟨a + (k + 1) * p₀, ha⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
      have starConn_walk_l : ∀ (k a : Nat) (hka : k * p₀ ≤ a) (ha : a < m')
          (st : Fin m'), B ⟨a, ha⟩ = .star → StarConn1Tm B st ⟨a, ha⟩ →
          StarConn1Tm B st ⟨a - k * p₀, by omega⟩ := by
        intro k; induction k with
        | zero => intro a _ ha st _ hsc; simpa using hsc
        | succ k ih_k =>
          intro a hka ha st hBst hsc
          have hk_mul : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
          have h1 := ih_k a (by omega) ha st hBst hsc
          have hst_prev : B ⟨a - k * p₀ - p₀, by omega⟩ = .star := by
            have heq := hB_p0_mul_eq 1 (a - k * p₀ - p₀) (by omega)
            have hidx1 : (⟨(a - k * p₀ - p₀) + 1 * p₀, by omega⟩ : Fin m') =
                ⟨a - k * p₀, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx1] at heq
            have heq2 := hB_p0_mul_eq k (a - k * p₀) (by omega)
            have hidx3 : (⟨(a - k * p₀) + k * p₀, by omega⟩ : Fin m') = ⟨a, ha⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx3] at heq2
            rw [← heq, ← heq2]; exact hBst
          have hstep := StarConn1Tm.stepLeft p₀ hp0_pos hB_p0 (by dsimp; omega) h1 hst_prev
          have hidx : (⟨a - k * p₀ - p₀, by omega⟩ : Fin m') = ⟨a - (k + 1) * p₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
      -- Transfer Reach1 to B for slots outside `[m' .. p₀ - 1]`.
      have hreach_B : ∀ u : Fin m',
          (B u = .col c₀ ∨ B u = .col c₁ ∨ B u = .col c₂ ∨ B u = .col c₃) →
          Reach1 B dstar u := by
        have haux : ∀ {v : Fin m}, Reach1 W dstar v →
            ∀ (hv : v.val < m' ∨ p₀ ≤ v.val), Reach1 B dstar (piB v hv) := by
          intro v hrv
          induction hrv with
          | shell u _ hle =>
            intro hv
            apply Reach1.shell _ (hnq_B _)
            dsimp [slotDist] at hle
            dsimp [piB, slotDist, m']
            split <;> omega
          | stepRight u p hp0 hfm hbound _ _ ih =>
            intro hv_next
            have hu_ok : u.val < m' ∨ p₀ ≤ u.val := Classical.byContradiction fun hbad =>
              hgap_deg0 u (by dsimp [m']; omega) (by omega) ⟨p, hp0, Or.inr hbound, hfm⟩
            have hru := ih hu_ok
            rcases hW_to_B_fm hp0 (by omega) hfm with hp_eq | ⟨hpp0, hpm', hBsub⟩ | ⟨_, _, k, hpk⟩
            · subst hp_eq
              have hu_lt : u.val < m' := by dsimp [m']; omega
              by_cases hsum_lt : u.val + p < m'
              · have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + p, hsum_lt⟩ :=
                  Fin.ext (by dsimp [piB]; simp [hsum_lt])
                rw [h1] at hru; rw [h2]
                exact Reach1.stepRight ⟨u.val, hu_lt⟩ p hp0_pos hB_p0 hsum_lt hru (hnq_B _)
              · have hsame : piB ⟨u.val + p, hbound⟩ hv_next = piB u hu_ok := by
                  dsimp [piB]; apply Fin.ext; dsimp
                  simp [hu_lt, hsum_lt]
                rwa [hsame]
            · have hu_lt : u.val < m' := by dsimp [m'] at hpm' ⊢; omega
              have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
              have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + (p - p₀), by dsimp [m'] at hpm' ⊢; omega⟩ := by
                dsimp [piB]; apply Fin.ext; dsimp
                have hno : ¬ (u.val + p < m') := by dsimp [m'] at hpm' ⊢; omega
                simp [hno]; omega
              rw [h1] at hru; rw [h2]
              exact Reach1.stepRight ⟨u.val, hu_lt⟩ (p - p₀) (by omega) hBsub (by dsimp [m'] at hpm' ⊢; omega) hru (hnq_B _)
            · have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
              by_cases hu_lt : u.val < m'
              · have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                rw [h1] at hru
                by_cases hsum_lt : u.val + p < m'
                · have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + k * p₀, by omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hsum_lt, hpk']
                  rw [h2]; exact reach1_walk_r k u.val (by omega) hru
                · have hk1 : (k - 1) * p₀ + p₀ = p := by
                    rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                  have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + (k - 1) * p₀, by dsimp [m'] at hsum_lt ⊢; omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hsum_lt]; omega
                  rw [h2]; exact reach1_walk_r (k - 1) u.val (by dsimp [m'] at hsum_lt ⊢; omega) hru
              · have hu_ge : p₀ ≤ u.val := by omega
                have h1 : piB u hu_ok = ⟨u.val - p₀, by dsimp [m'] at *; omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hu_lt]
                rw [h1] at hru
                have hno : ¬ (u.val + p < m') := by dsimp [m'] at *; omega
                have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨(u.val - p₀) + k * p₀, by dsimp [m'] at *; omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hno]; omega
                rw [h2]; exact reach1_walk_r k (u.val - p₀) (by dsimp [m'] at *; omega) hru
          | stepLeft u p hp0 hfm hbound _ _ ih =>
            intro hv_next
            have hu_ok : u.val < m' ∨ p₀ ≤ u.val := Classical.byContradiction fun hbad =>
              hgap_deg0 u (by dsimp [m']; omega) (by omega) ⟨p, hp0, Or.inl hbound, hfm⟩
            have hru := ih hu_ok
            rcases hW_to_B_fm hp0 (by omega) hfm with hp_eq | ⟨hpp0, hpm', hBsub⟩ | ⟨_, _, k, hpk⟩
            · subst hp_eq
              have hnext_lt : u.val - p < m' := by dsimp [m']; omega
              by_cases hu_lt : u.val < m'
              · have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨u.val - p, hnext_lt⟩ :=
                  Fin.ext (by dsimp [piB]; simp [hnext_lt])
                rw [h1] at hru; rw [h2]
                exact Reach1.stepLeft ⟨u.val, hu_lt⟩ p hp0_pos hB_p0 (by dsimp; omega) hru (hnq_B _)
              · have hsame : piB ⟨u.val - p, by omega⟩ hv_next = piB u hu_ok := by
                  dsimp [piB]; apply Fin.ext; dsimp
                  simp [hnext_lt, hu_lt]
                rwa [hsame]
            · have hnext_lt : u.val - p < m' := by dsimp [m'] at hpm' ⊢; omega
              have hu_no : ¬ (u.val < m') := by dsimp [m'] at hpm' ⊢; omega
              have h1 : piB u hu_ok = ⟨u.val - p₀, by dsimp [m'] at *; omega⟩ := by
                dsimp [piB]; apply Fin.ext; dsimp; simp [hu_no]
              have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨(u.val - p₀) - (p - p₀), by dsimp [m'] at *; omega⟩ := by
                dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt]; omega
              rw [h1] at hru; rw [h2]
              exact Reach1.stepLeft ⟨u.val - p₀, by dsimp [m'] at *; omega⟩ (p - p₀) (by omega) hBsub (by dsimp [m'] at *; omega) hru (hnq_B _)
            · have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
              by_cases hu_lt : u.val < m'
              · have hnext_lt : u.val - p < m' := by omega
                have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                rw [h1] at hru
                have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨u.val - k * p₀, by omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt, hpk']
                rw [h2]; exact reach1_walk_l k u.val (by omega) hu_lt hru
              · have hu_ge : p₀ ≤ u.val := by omega
                have h1 : piB u hu_ok = ⟨u.val - p₀, by dsimp [m'] at *; omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hu_lt]
                rw [h1] at hru
                by_cases hnext_lt : u.val - p < m'
                · have hk1 : (k - 1) * p₀ + p₀ = p := by
                    rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                  have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨(u.val - p₀) - (k - 1) * p₀, by dsimp [m'] at *; omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt]; omega
                  rw [h2]; exact reach1_walk_l (k - 1) (u.val - p₀) (by omega) (by dsimp [m'] at *; omega) hru
                · have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨(u.val - p₀) - k * p₀, by dsimp [m'] at *; omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt]; omega
                  rw [h2]; exact reach1_walk_l k (u.val - p₀) (by omega) (by dsimp [m'] at *; omega) hru
        intro u hu
        have hr := hreach ⟨u.val, by omega⟩ hu
        have htr := haux hr (Or.inl u.isLt)
        have hidx : piB ⟨u.val, by omega⟩ (Or.inl u.isLt) = u := by
          dsimp [piB]; apply Fin.ext; dsimp; simp [u.isLt]
        rwa [hidx] at htr
      -- Transfer StarConn1Tm to B.
      have hsc_dst : ∀ {a b : Fin m}, StarConn1Tm W a b → W b = .star := by
        intro a b hsc
        induction hsc with
        | refl _ h => exact h
        | stepRight _ _ _ _ _ h _ => exact h
        | stepLeft _ _ _ _ _ h _ => exact h
      have hsconn_B : ∀ i j : Fin m', B i = .star → B j = .star → StarConn1Tm B i j := by
        have haux : ∀ (i₀ : Fin m') (hi₀ : B i₀ = .star) {u₀ v : Fin m},
            u₀ = ⟨i₀.val, by omega⟩ → StarConn1Tm W u₀ v →
            ∀ (hv : v.val < m' ∨ p₀ ≤ v.val), StarConn1Tm B i₀ (piB v hv) := by
          intro i₀ hi₀ u₀ v hu0 hsv
          induction hsv with
          | refl _ =>
            intro hv
            have hsame : piB _ hv = i₀ := by
              subst hu0; dsimp [piB]; apply Fin.ext; dsimp; simp [i₀.isLt]
            rw [hsame]; exact StarConn1Tm.refl i₀ hi₀
          | @stepRight u _ p hp0 hfm hbound hsc_u hw_st ih =>
            intro hv_next
            have hu_ok : u.val < m' ∨ p₀ ≤ u.val := Classical.byContradiction fun hbad =>
              hgap_deg0 u (by dsimp [m']; omega) (by omega) ⟨p, hp0, Or.inr hbound, hfm⟩
            have hcu := ih hu0 hu_ok
            have hu_B_st : B (piB u hu_ok) = .star := by
              rw [hB_pi u hu_ok]; exact hsc_dst hsc_u
            have hw_B_st : B (piB ⟨u.val + p, hbound⟩ hv_next) = .star := by
              rw [hB_pi ⟨u.val + p, hbound⟩ hv_next]; exact hw_st
            rcases hW_to_B_fm hp0 (by omega) hfm with hp_eq | ⟨hpp0, hpm', hBsub⟩ | ⟨_, _, k, hpk⟩
            · subst hp_eq
              have hu_lt : u.val < m' := by dsimp [m']; omega
              by_cases hsum_lt : u.val + p < m'
              · have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + p, hsum_lt⟩ :=
                  Fin.ext (by dsimp [piB]; simp [hsum_lt])
                rw [h1] at hcu; rw [h2] at hw_B_st ⊢
                exact StarConn1Tm.stepRight p hp0_pos hB_p0 hsum_lt hcu hw_B_st
              · have hsame : piB ⟨u.val + p, hbound⟩ hv_next = piB u hu_ok := by
                  dsimp [piB]; apply Fin.ext; dsimp
                  simp [hu_lt, hsum_lt]
                rwa [hsame]
            · have hu_lt : u.val < m' := by dsimp [m'] at hpm' ⊢; omega
              have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
              have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + (p - p₀), by dsimp [m'] at hpm' ⊢; omega⟩ := by
                dsimp [piB]; apply Fin.ext; dsimp
                have hno : ¬ (u.val + p < m') := by dsimp [m'] at hpm' ⊢; omega
                simp [hno]; omega
              rw [h1] at hcu; rw [h2] at hw_B_st ⊢
              exact StarConn1Tm.stepRight (p - p₀) (by omega) hBsub (by dsimp [m'] at hpm' ⊢; omega) hcu hw_B_st
            · have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
              by_cases hu_lt : u.val < m'
              · have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                rw [h1] at hcu hu_B_st
                by_cases hsum_lt : u.val + p < m'
                · have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + k * p₀, by omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hsum_lt, hpk']
                  rw [h2]; exact starConn_walk_r k u.val (by omega) i₀ hu_B_st hcu
                · have hk1 : (k - 1) * p₀ + p₀ = p := by
                    rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                  have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨u.val + (k - 1) * p₀, by dsimp [m'] at hsum_lt ⊢; omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hsum_lt]; omega
                  rw [h2]; exact starConn_walk_r (k - 1) u.val (by dsimp [m'] at hsum_lt ⊢; omega) i₀ hu_B_st hcu
              · have hu_ge : p₀ ≤ u.val := by omega
                have h1 : piB u hu_ok = ⟨u.val - p₀, by dsimp [m'] at *; omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hu_lt]
                rw [h1] at hcu hu_B_st
                have hno : ¬ (u.val + p < m') := by dsimp [m'] at *; omega
                have h2 : piB ⟨u.val + p, hbound⟩ hv_next = ⟨(u.val - p₀) + k * p₀, by dsimp [m'] at *; omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hno]; omega
                rw [h2]; exact starConn_walk_r k (u.val - p₀) (by dsimp [m'] at *; omega) i₀ hu_B_st hcu
          | @stepLeft u _ p hp0 hfm hbound hsc_u hw_st ih =>
            intro hv_next
            have hu_ok : u.val < m' ∨ p₀ ≤ u.val := Classical.byContradiction fun hbad =>
              hgap_deg0 u (by dsimp [m']; omega) (by omega) ⟨p, hp0, Or.inl hbound, hfm⟩
            have hcu := ih hu0 hu_ok
            have hu_B_st : B (piB u hu_ok) = .star := by
              rw [hB_pi u hu_ok]; exact hsc_dst hsc_u
            have hw_B_st : B (piB ⟨u.val - p, by omega⟩ hv_next) = .star := by
              rw [hB_pi ⟨u.val - p, by omega⟩ hv_next]; exact hw_st
            rcases hW_to_B_fm hp0 (by omega) hfm with hp_eq | ⟨hpp0, hpm', hBsub⟩ | ⟨_, _, k, hpk⟩
            · subst hp_eq
              have hnext_lt : u.val - p < m' := by dsimp [m']; omega
              by_cases hu_lt : u.val < m'
              · have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨u.val - p, hnext_lt⟩ :=
                  Fin.ext (by dsimp [piB]; simp [hnext_lt])
                rw [h1] at hcu; rw [h2] at hw_B_st ⊢
                exact StarConn1Tm.stepLeft p hp0_pos hB_p0 (by dsimp; omega) hcu hw_B_st
              · have hsame : piB ⟨u.val - p, by omega⟩ hv_next = piB u hu_ok := by
                  dsimp [piB]; apply Fin.ext; dsimp
                  simp [hnext_lt, hu_lt]
                rwa [hsame]
            · have hnext_lt : u.val - p < m' := by dsimp [m'] at hpm' ⊢; omega
              have hu_no : ¬ (u.val < m') := by dsimp [m'] at hpm' ⊢; omega
              have h1 : piB u hu_ok = ⟨u.val - p₀, by dsimp [m'] at *; omega⟩ := by
                dsimp [piB]; apply Fin.ext; dsimp; simp [hu_no]
              have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨(u.val - p₀) - (p - p₀), by dsimp [m'] at *; omega⟩ := by
                dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt]; omega
              rw [h1] at hcu; rw [h2] at hw_B_st ⊢
              exact StarConn1Tm.stepLeft (p - p₀) (by omega) hBsub (by dsimp [m'] at *; omega) hcu hw_B_st
            · have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
              by_cases hu_lt : u.val < m'
              · have hnext_lt : u.val - p < m' := by omega
                have h1 : piB u hu_ok = ⟨u.val, hu_lt⟩ := Fin.ext (by dsimp [piB]; simp [hu_lt])
                rw [h1] at hcu hu_B_st
                have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨u.val - k * p₀, by omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt, hpk']
                rw [h2]; exact starConn_walk_l k u.val (by omega) hu_lt i₀ hu_B_st hcu
              · have hu_ge : p₀ ≤ u.val := by omega
                have h1 : piB u hu_ok = ⟨u.val - p₀, by dsimp [m'] at *; omega⟩ := by
                  dsimp [piB]; apply Fin.ext; dsimp; simp [hu_lt]
                rw [h1] at hcu hu_B_st
                by_cases hnext_lt : u.val - p < m'
                · have hk1 : (k - 1) * p₀ + p₀ = p := by
                    rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
                  have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨(u.val - p₀) - (k - 1) * p₀, by dsimp [m'] at *; omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt]; omega
                  rw [h2]; exact starConn_walk_l (k - 1) (u.val - p₀) (by omega) (by dsimp [m'] at *; omega) i₀ hu_B_st hcu
                · have h2 : piB ⟨u.val - p, by omega⟩ hv_next = ⟨(u.val - p₀) - k * p₀, by dsimp [m'] at *; omega⟩ := by
                    dsimp [piB]; apply Fin.ext; dsimp; simp [hnext_lt]; omega
                  rw [h2]; exact starConn_walk_l k (u.val - p₀) (by omega) (by dsimp [m'] at *; omega) i₀ hu_B_st hcu
        intro i j hi hj
        have htr := haux i hi rfl (hsconn ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hi hj) (Or.inl j.isLt)
        have hidx : piB ⟨j.val, by omega⟩ (Or.inl j.isLt) = j := by
          dsimp [piB]; apply Fin.ext; dsimp; simp [j.isLt]
        rwa [hidx] at htr
      -- Transfer Blocks1 to B.
      have hblocks_B : ∀ {c : Fin q} {s : Nat},
          (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks1 W c s →
          ∃ s', Blocks1 B c s' := by
        intro c s hc hb
        have hsm : s < m := hb.2.1
        have hne_p0 : s ≠ p₀ := by
          intro heq; subst heq
          rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
          · have := hp0_fm j hj; rw [hst, hcol] at this; exact sym_star_ne_col_tm this
          · have := hp0_fm j hj; rw [hcol, hst] at this; exact sym_col_ne_star_tm this
        by_cases hs_gt : p₀ < s
        · refine ⟨s - p₀, by omega, by omega, ?_, ?_⟩
          · intro j hj
            have hj_m : j + s < m := by dsimp [m'] at hj; omega
            have hrel := hb.2.2.1 j hj_m
            have heqB : B ⟨j + (s - p₀), hj⟩ = W ⟨j + s, hj_m⟩ := by
              dsimp [B]
              have h1 := hp0_fm (j + (s - p₀)) (by dsimp [m'] at hj; omega)
              have hidx : (⟨j + (s - p₀) + p₀, by dsimp [m'] at hj; omega⟩ : Fin m) = ⟨j + s, hj_m⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; exact h1
            simpa [B, heqB] using hrel
          · rcases hb.2.2.2 with ⟨j, hj, hw⟩
            refine ⟨j, by dsimp [m']; omega, ?_⟩
            have heqB : B ⟨j + (s - p₀), by dsimp [m']; omega⟩ = W ⟨j + s, hj⟩ := by
              dsimp [B]
              have h1 := hp0_fm (j + (s - p₀)) (by omega)
              have hidx : (⟨j + (s - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + s, hj⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; exact h1
            simpa [B, heqB] using hw
        · have hs_lt : s < p₀ := by omega
          rcases hb.2.2.2 with ⟨u, hu, huw⟩
          have hu_ok : u < m' ∨ p₀ ≤ u := Classical.byContradiction fun hbad => by
            dsimp [m'] at hbad
            rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
            · exact hgap_nostar ⟨u, by omega⟩ (by dsimp [m']; omega) (by dsimp; omega) hst
            · exact hgap_nocol ⟨u, by omega⟩ (by dsimp [m']; omega) (by dsimp; omega) (by
                rcases hc with rfl | rfl | rfl | rfl <;> simp [hcol])
          have hus_ok : u + s < m' ∨ p₀ ≤ u + s := Classical.byContradiction fun hbad => by
            dsimp [m'] at hbad
            rcases huw with ⟨_, hcol⟩ | ⟨_, hst⟩
            · exact hgap_nocol ⟨u + s, hu⟩ (by dsimp [m']; omega) (by dsimp; omega) (by
                rcases hc with rfl | rfl | rfl | rfl <;> simp [hcol])
            · exact hgap_nostar ⟨u + s, hu⟩ (by dsimp [m']; omega) (by dsimp; omega) hst
          rcases hus_ok with hus_lt | hus_ge
          · refine ⟨s, hb.1, by omega, fun j hj => hb.2.2.1 j (by dsimp [m'] at hj; omega), u, hus_lt, huw⟩
          · rcases hu_ok with hu_lt | hu_ge
            · refine ⟨p₀ - s, by omega, by omega, ?_, ?_⟩
              · intro j hj
                have hjp : j + p₀ < m := by dsimp [m'] at hj; omega
                have hrel := hb.2.2.1 (j + (p₀ - s)) (by dsimp [m'] at hj; omega)
                have hWj : W ⟨j, by dsimp [m'] at hj; omega⟩ = W ⟨j + p₀, hjp⟩ := hp0_fm j hjp
                have hidx1 : (⟨j + (p₀ - s) + s, by dsimp [m'] at hj; omega⟩ : Fin m) =
                    ⟨j + p₀, hjp⟩ := Fin.ext (by dsimp; omega)
                rw [hidx1] at hrel
                dsimp [B]
                rw [hWj]
                rcases hrel with ⟨hnq1, hnq2, hcase⟩
                refine ⟨hnq2, hnq1, ?_⟩
                rcases hcase with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
                · exact Or.inl heq.symm
                · exact Or.inr (Or.inr ⟨hcol, hst⟩)
                · exact Or.inr (Or.inl ⟨hst, hcol⟩)
              · refine ⟨u + s - p₀, by omega, ?_⟩
                have hidx1 : (⟨u + s - p₀ + (p₀ - s), by omega⟩ : Fin m') = ⟨u, hu_lt⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx1]
                have hBr : B ⟨u + s - p₀, by omega⟩ = W ⟨u + s, hu⟩ := by
                  dsimp [B]
                  have h1 := hp0_fm (u + s - p₀) (by omega)
                  have hidx2 : (⟨(u + s - p₀) + p₀, by omega⟩ : Fin m) = ⟨u + s, hu⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx2] at h1; exact h1
                change B ⟨u + s - p₀, by omega⟩ = .star ∧ B ⟨u, hu_lt⟩ = .col c ∨
                  B ⟨u + s - p₀, by omega⟩ = .col c ∧ B ⟨u, hu_lt⟩ = .star
                rw [hBr]
                change W ⟨u + s, hu⟩ = .star ∧ W ⟨u, by omega⟩ = .col c ∨
                  W ⟨u + s, hu⟩ = .col c ∧ W ⟨u, by omega⟩ = .star
                rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
                · exact Or.inl ⟨h2, h1⟩
            · refine ⟨s, hb.1, by dsimp [m']; omega, fun j hj => hb.2.2.1 j (by dsimp [m'] at hj; omega),
                u - p₀, by dsimp [m']; omega, ?_⟩
              have hBu : B ⟨u - p₀, by dsimp [m']; omega⟩ = W ⟨u, by omega⟩ := by
                dsimp [B]
                have h1 := hp0_fm (u - p₀) (by omega)
                have hidx : (⟨(u - p₀) + p₀, by omega⟩ : Fin m) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx] at h1; exact h1
              have hBus : B ⟨u - p₀ + s, by dsimp [m']; omega⟩ = W ⟨u + s, hu⟩ := by
                dsimp [B]
                have h1 := hp0_fm (u - p₀ + s) (by omega)
                have hidx : (⟨(u - p₀ + s) + p₀, by omega⟩ : Fin m) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
                rw [hidx] at h1; exact h1
              change B ⟨u - p₀, by dsimp [m']; omega⟩ = .star ∧ B ⟨u - p₀ + s, by dsimp [m']; omega⟩ = .col c ∨
                B ⟨u - p₀, by dsimp [m']; omega⟩ = .col c ∧ B ⟨u - p₀ + s, by dsimp [m']; omega⟩ = .star
              rw [hBu, hBus]
              exact huw
      rcases hblocks_B (Or.inl rfl) hb0 with ⟨s₀', hb0'⟩
      rcases hblocks_B (Or.inr (Or.inl rfl)) hb1 with ⟨s₁', hb1'⟩
      rcases hblocks_B (Or.inr (Or.inr (Or.inl rfl))) hb2 with ⟨s₂', hb2'⟩
      rcases hblocks_B (Or.inr (Or.inr (Or.inr rfl))) hb3 with ⟨s₃', hb3'⟩
      exact ih m' hm'_lt B dstar hd1 hm'_ge hmin_B hnq_B hsconn_B h01 h02 h03 h12 h13 h23
        hreach_B hb0' hb1' hb2' hb3'
    · -- Case B: no period ≤ m - dstar - 2. Normalize star at dstar or m - 1 - dstar.
      rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
      have hcases : u₀.val = dstar ∨ m - 1 - u₀.val = dstar := by
        dsimp [slotDist] at hu₀_dist; omega
      rcases hcases with hu_l | hu_r
      · have hWd : W ⟨dstar, by omega⟩ = .star := by
          have ha : (⟨dstar, by omega⟩ : Fin m) = u₀ := Fin.ext (by dsimp; exact hu_l.symm)
          rw [ha]; exact hu₀_st
        exact one_word_norm_caseB_false hd1 hm hmin hnq hsconn hWd
          (fun p hp0 hle hfm => hper ⟨p, hp0, hle, hfm⟩)
          h01 h02 h03 h12 h13 h23 hreach hb0 hb1 hb2 hb3
      · have hWd_rev : W.reverse ⟨dstar, by omega⟩ = .star := by
          dsimp [PWord.reverse]
          have ha : (⟨m - 1 - dstar, by omega⟩ : Fin m) = u₀ := Fin.ext (by dsimp; omega)
          rw [ha]; exact hu₀_st
        have hmin_rev : HasMinStarDist1 W.reverse dstar := by
          constructor
          · refine ⟨⟨dstar, by omega⟩, hWd_rev, ?_⟩; dsimp [slotDist]; omega
          · intro u hu
            dsimp [PWord.reverse] at hu
            have hd := hmin.2 ⟨m - 1 - u.val, by omega⟩ hu
            dsimp [slotDist] at hd ⊢; omega
        have hnq_rev : ∀ i : Fin m, W.reverse i ≠ .qmark := fun i => hnq ⟨m - 1 - i.val, by omega⟩
        have hsconn_rev : ∀ i j : Fin m, W.reverse i = .star → W.reverse j = .star →
            StarConn1Tm W.reverse i j := by
          intro i j hi hj
          have hi' : W ⟨m - 1 - i.val, by omega⟩ = .star := hi
          have hj' : W ⟨m - 1 - j.val, by omega⟩ = .star := hj
          have hsc := starConn1Tm_reverse (hsconn _ _ hi' hj')
          have hi_eq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rwa [hi_eq, hj_eq] at hsc
        have hno_rev : ∀ p : Nat, 0 < p → p ≤ m - dstar - 2 → ¬ FullMatch1 W.reverse p := by
          intro p hp0 hle hfm
          exact hper ⟨p, hp0, hle, by rw [← PWord.reverse_reverse W]; exact fullMatch1_reverse_tm hfm⟩
        have hreach_rev : ∀ u : Fin m,
            (W.reverse u = .col c₀ ∨ W.reverse u = .col c₁ ∨
             W.reverse u = .col c₂ ∨ W.reverse u = .col c₃) →
            Reach1 W.reverse dstar u := by
          intro u hu
          have hu' : W ⟨m - 1 - u.val, by omega⟩ = .col c₀ ∨
              W ⟨m - 1 - u.val, by omega⟩ = .col c₁ ∨
              W ⟨m - 1 - u.val, by omega⟩ = .col c₂ ∨
              W ⟨m - 1 - u.val, by omega⟩ = .col c₃ := hu
          have hr := reach1_reverse_tm (hreach ⟨m - 1 - u.val, by omega⟩ hu')
          have hi_eq : (⟨m - 1 - (m - 1 - u.val), by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
          rwa [hi_eq] at hr
        exact one_word_norm_caseB_false hd1 hm hmin_rev hnq_rev hsconn_rev hWd_rev hno_rev
          h01 h02 h03 h12 h13 h23 hreach_rev
          (blocks1_reverse hb0) (blocks1_reverse hb1) (blocks1_reverse hb2) (blocks1_reverse hb3)

/-- Close any square equal-words landing `X = Y` under the two-sided invariants. -/
theorem rect_eq_words_false {m q dstar : Nat} {W : PWord m q} {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 1 ≤ m)
    (hmin : HasMinStarDist2 W W dstar)
    (hnq : ∀ u : VSlot m m, pairAt W W u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt W W u = .star → pairAt W W v = .star → StarConn W W u v)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : VSlot m m,
      (pairAt W W u = .col c₀ ∨ pairAt W W u = .col c₁ ∨
       pairAt W W u = .col c₂ ∨ pairAt W W u = .col c₃) →
      Reach2 W W dstar u)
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
  let projSlot : VSlot m m → Fin m
    | .inl i => i
    | .inr j => j
  have pairAt_proj : ∀ u : VSlot m m, W (projSlot u) = pairAt W W u := by
    intro u; cases u <;> rfl
  have dist_proj : ∀ u : VSlot m m, slotDist m (projSlot u) = vslotDist2 m m u := by
    intro u; cases u <;> rfl
  have edge_to_fm : ∀ {u v : VSlot m m}, FullMatchEdge W W u v →
      ∃ p : Nat, 0 < p ∧ FullMatch1 W p ∧
        ((projSlot u).val + p = (projSlot v).val ∨ (projSlot v).val + p = (projSlot u).val) := by
    intro u v he
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨i, j, delta, hfc, hrel, hpair⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p, hp0, hfm, Or.inl hi.symm⟩
      · exact ⟨p, hp0, hfm, Or.inr hi.symm⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p, hp0, hfm, Or.inl hj.symm⟩
      · exact ⟨p, hp0, hfm, Or.inr hj.symm⟩
    · have hd0 : delta ≠ 0 := hfc.1 rfl
      by_cases hpos : 0 < delta
      · let p := delta.toNat
        have hfmW : FullMatch1 W p := fun x hx => by
          have h := hfc.2 (x + p) (by dsimp [p]; omega) x (by omega) (by dsimp [p]; omega)
          exact h.symm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p, by dsimp [p]; omega, hfmW, Or.inr (by dsimp [projSlot, p]; omega)⟩
        · exact ⟨p, by dsimp [p]; omega, hfmW, Or.inl (by dsimp [projSlot, p]; omega)⟩
      · let p := (-delta).toNat
        have hfmW : FullMatch1 W p := fun x hx => hfc.2 x (by omega) (x + p) hx (by dsimp [p]; omega)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p, by dsimp [p]; omega, hfmW, Or.inl (by dsimp [projSlot, p]; omega)⟩
        · exact ⟨p, by dsimp [p]; omega, hfmW, Or.inr (by dsimp [projSlot, p]; omega)⟩
  have hsconn1 : ∀ i j : Fin m, W i = .star → W j = .star → StarConn1Tm W i j := by
    intro i j hi hj
    have haux : ∀ {v : VSlot m m}, StarConn W W (.inl i) v → StarConn1Tm W i (projSlot v) := by
      intro v hsc
      induction hsc with
      | refl _ => exact StarConn1Tm.refl i hi
      | @step a b _ hedge hwb ih =>
        rcases edge_to_fm hedge with ⟨p, hp0, hfm, hdir⟩
        have hb_st : W (projSlot b) = .star := by rw [pairAt_proj]; exact hwb
        rcases hdir with heq | heq
        · have hbound : (projSlot a).val + p < m := by omega
          have hstep := StarConn1Tm.stepRight p hp0 hfm hbound ih (by
            have hidx : (⟨(projSlot a).val + p, hbound⟩ : Fin m) = projSlot b := Fin.ext heq
            rw [hidx]; exact hb_st)
          have hidx : (⟨(projSlot a).val + p, hbound⟩ : Fin m) = projSlot b := Fin.ext heq
          rwa [hidx] at hstep
        · have hbound : p ≤ (projSlot a).val := by omega
          have hstep := StarConn1Tm.stepLeft p hp0 hfm hbound ih (by
            have hidx : (⟨(projSlot a).val - p, by omega⟩ : Fin m) = projSlot b :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact hb_st)
          have hidx : (⟨(projSlot a).val - p, by omega⟩ : Fin m) = projSlot b :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hstep
    exact haux (hsconn (.inl i) (.inl j) hi hj)
  have hreach1 : ∀ u : Fin m,
      (W u = .col c₀ ∨ W u = .col c₁ ∨ W u = .col c₂ ∨ W u = .col c₃) → Reach1 W dstar u := by
    have haux : ∀ {v : VSlot m m}, Reach2 W W dstar v → Reach1 W dstar (projSlot v) := by
      intro v hrv
      induction hrv with
      | shell u hnq_u hle =>
        exact Reach1.shell (projSlot u) (by rw [pairAt_proj]; exact hnq_u)
          (by rw [dist_proj]; exact hle)
      | step a b _ hedge hnq_b ih =>
        rcases edge_to_fm hedge with ⟨p, hp0, hfm, hdir⟩
        rcases hdir with heq | heq
        · have hbound : (projSlot a).val + p < m := by omega
          have hstep := Reach1.stepRight (projSlot a) p hp0 hfm hbound ih (by
            have hidx : (⟨(projSlot a).val + p, hbound⟩ : Fin m) = projSlot b := Fin.ext heq
            rw [hidx, pairAt_proj]; exact hnq_b)
          have hidx : (⟨(projSlot a).val + p, hbound⟩ : Fin m) = projSlot b := Fin.ext heq
          rwa [hidx] at hstep
        · have hbound : p ≤ (projSlot a).val := by omega
          have hstep := Reach1.stepLeft (projSlot a) p hp0 hfm hbound ih (by
            have hidx : (⟨(projSlot a).val - p, by omega⟩ : Fin m) = projSlot b :=
              Fin.ext (by dsimp; omega)
            rw [hidx, pairAt_proj]; exact hnq_b)
          have hidx : (⟨(projSlot a).val - p, by omega⟩ : Fin m) = projSlot b :=
            Fin.ext (by dsimp; omega)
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
          rw [hxy] at hst; rw [hst] at hc'; exact absurd hc' sym_star_ne_col_tm
        · have hxy : (⟨x, hx⟩ : Fin m) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hxy] at hc'; rw [hc'] at hst; exact absurd hst sym_col_ne_star_tm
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
              Fin.ext (by dsimp [s]; omega)
            rw [hidx]
            exact hw
  rcases hblocks1 hb0 with ⟨s₀, hbs0⟩
  rcases hblocks1 hb1 with ⟨s₁, hbs1⟩
  rcases hblocks1 hb2 with ⟨s₂, hbs2⟩
  rcases hblocks1 hb3 with ⟨s₃, hbs3⟩
  exact one_word_four_blocks_false m W dstar hd1 hm hmin1 hnq1 hsconn1
    h01 h02 h03 h12 h13 h23 hreach1 hbs0 hbs1 hbs2 hbs3

/-! ### Part 3: Rectangular Multi-Star Trigger (`rect_multi_star_trigger`) -/

def ThreeStars {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) : Prop :=
  ∃ u₀ u₁ u₂ : VSlot mX mY, u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
    pairAt X Y u₀ = .star ∧ pairAt X Y u₁ = .star ∧ pairAt X Y u₂ = .star

def TwoSided11Pair {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) : Prop :=
  (∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → i₁ = i₂) ∧
  (∀ j₁ j₂ : Fin mY, Y j₁ = .star → Y j₂ = .star → j₁ = j₂)

theorem threeStars_reverse {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (h3 : ThreeStars X Y) : ThreeStars X.reverse Y.reverse := by
  rcases h3 with ⟨u₀, u₁, u₂, h01, h02, h12, hs0, hs1, hs2⟩
  refine ⟨revSlotTm mX mY u₀, revSlotTm mX mY u₁, revSlotTm mX mY u₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; apply h01
    have h := congrArg (revSlotTm mX mY) heq
    simpa [revSlotTm_invol] using h
  · intro heq; apply h02
    have h := congrArg (revSlotTm mX mY) heq
    simpa [revSlotTm_invol] using h
  · intro heq; apply h12
    have h := congrArg (revSlotTm mX mY) heq
    simpa [revSlotTm_invol] using h
  · simpa [pairAt_reverseTm] using hs0
  · simpa [pairAt_reverseTm] using hs1
  · simpa [pairAt_reverseTm] using hs2

theorem threeStars_swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (h3 : ThreeStars X Y) : ThreeStars Y X := by
  rcases h3 with ⟨u₀, u₁, u₂, h01, h02, h12, hs0, hs1, hs2⟩
  refine ⟨swapSlotTm u₀, swapSlotTm u₁, swapSlotTm u₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; apply h01
    have h := congrArg swapSlotTm heq
    simpa [swapSlotTm_invol] using h
  · intro heq; apply h02
    have h := congrArg swapSlotTm heq
    simpa [swapSlotTm_invol] using h
  · intro heq; apply h12
    have h := congrArg swapSlotTm heq
    simpa [swapSlotTm_invol] using h
  · rw [pairAt_swapTm]; exact hs0
  · rw [pairAt_swapTm]; exact hs1
  · rw [pairAt_swapTm]; exact hs2

theorem not_threeStars_to_11Pair {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hstarX : ∃ i : Fin mX, X i = .star) (hstarY : ∃ j : Fin mY, Y j = .star)
    (hnot : ¬ ThreeStars X Y) : TwoSided11Pair X Y := by
  constructor
  · intro i₁ i₂ h1 h2
    apply Classical.byContradiction
    intro hne
    rcases hstarY with ⟨j₀, hj₀⟩
    exact hnot ⟨.inl i₁, .inl i₂, .inr j₀,
      (fun h => hne (Sum.inl.inj h)), (fun h => nomatch h), (fun h => nomatch h), h1, h2, hj₀⟩
  · intro j₁ j₂ h1 h2
    apply Classical.byContradiction
    intro hne
    rcases hstarX with ⟨i₀, hi₀⟩
    exact hnot ⟨.inl i₀, .inr j₁, .inr j₂,
      (fun h => nomatch h), (fun h => nomatch h), (fun h => hne (Sum.inr.inj h)), hi₀, h1, h2⟩

def StarXXShift {mX q : Nat} (X : PWord mX q) (dstar p : Nat) : Prop :=
  dstar + 1 ≤ p ∧ p ≤ mX - 2 * dstar - 1 ∧ FullMatch1 X p ∧
    ∃ (i : Nat) (_ : i + p < mX), X ⟨i, by omega⟩ = .star

def StarYYShift {mY q : Nat} (Y : PWord mY q) (dstar p : Nat) : Prop :=
  StarXXShift Y dstar p

def StarCrossShift {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (delta : Int) : Prop :=
  FullMatchCross X Y delta ∧
    ∃ (i : Fin mX) (j : Fin mY), (i.val : Int) = (j.val : Int) + delta ∧ X i = .star ∧ Y j = .star

def HitsGap (mX mY pX : Nat) (delta : Int) : Prop :=
  delta ≤ (pX : Int) - 1 ∧ (mX : Int) - pX ≤ delta + (mY : Int) - 1

def SameRegion (mX mY : Nat) (d₁ d₂ : Int) : Prop :=
  (d₁ < 0 ∧ d₂ < 0) ∨
  (0 ≤ d₁ ∧ d₁ ≤ (mX : Int) - mY ∧ 0 ≤ d₂ ∧ d₂ ≤ (mX : Int) - mY) ∨
  ((mX : Int) - mY < d₁ ∧ (mX : Int) - mY < d₂)

def TriggerR1_CX {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : Prop :=
  ∃ pX : Nat, StarXXShift X dstar pX ∧
    (∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p) ∧
    (∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)

def TriggerR2_EmbSplice {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) : Prop :=
  ∃ d₁ d₂ : Int, 0 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ (mX : Int) - mY ∧
    StarCrossShift X Y d₁ ∧ StarCrossShift X Y d₂ ∧
    (∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)

def TriggerR5_StraddlePref {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) : Prop :=
  ∃ d₀ d₁ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ (mX : Int) - mY < d₁ ∧
    StarCrossShift X Y d₀ ∧ StarCrossShift X Y d₁ ∧
    (∀ d : Int, d₀ < d → d < d₁ → ¬ StarCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → FullMatch1 X p → d₁ < (p : Int))

def TriggerR3_C2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) : Prop :=
  (∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d) ∧
  ∃ d₁ d₂ : Int, (mX : Int) - mY < d₁ ∧ d₁ < d₂ ∧
    StarCrossShift X Y d₁ ∧ StarCrossShift X Y d₂ ∧
    (∀ d : Int, d₁ < d → d < d₂ → ¬ StarCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → FullMatch1 X p → d₂ < (p : Int))

def TriggerR4_SimSplice {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : Prop :=
  (¬ ∃ p : Nat, StarXXShift X dstar p) ∧
  (∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ StarCrossShift X Y d₀ ∧
    ∀ d : Int, StarCrossShift X Y d → d = d₀) ∧
  (∃ pY : Nat, StarYYShift Y dstar pY ∧ ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)

def TriggerR4_CY_Ov {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : Prop :=
  (¬ ∃ p : Nat, StarXXShift X dstar p) ∧
  (∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d) ∧
  (∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂) ∧
  (∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
    StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂) ∧
  (∃ pY : Nat, StarYYShift Y dstar pY ∧ ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p)

def AnyRectTrigger {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : Prop :=
  TriggerR1_CX X Y dstar ∨
  TriggerR2_EmbSplice X Y ∨
  TriggerR5_StraddlePref X Y ∨
  TriggerR3_C2 X Y ∨
  TriggerR4_SimSplice X Y dstar ∨
  TriggerR4_CY_Ov X Y dstar

theorem starXXShift_reverse {mX q dstar p : Nat} {X : PWord mX q}
    (h : StarXXShift X dstar p) : StarXXShift X.reverse dstar p := by
  rcases h with ⟨h1, h2, hfm, i, hi, hst⟩
  refine ⟨h1, h2, fullMatch1_reverse_tm hfm, mX - 1 - (i + p), by omega, ?_⟩
  dsimp [PWord.reverse]
  have hrev := hfm i hi
  have hidx1 : (⟨mX - 1 - (mX - 1 - (i + p)), by omega⟩ : Fin mX) = ⟨i + p, hi⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx1, ← hrev]
  exact hst

private theorem pword_rev_rev {m q : Nat} (W : PWord m q) : W.reverse.reverse = W :=
  funext fun i => by
    dsimp [PWord.reverse]
    congr 1; exact Fin.ext (by dsimp; omega)

theorem hasMinStarDist2_reverseTm {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) :
    HasMinStarDist2 X.reverse Y.reverse dstar := by
  constructor
  · rcases hmin.1 with ⟨u, hust, hud⟩
    exact ⟨revSlotTm mX mY u, by rw [pairAt_reverseTm]; exact hust, by rw [vslotDist2_reverseTm]; exact hud⟩
  · intro u hust
    rw [← revSlotTm_invol mX mY u, pairAt_reverseTm] at hust
    rw [← revSlotTm_invol mX mY u, vslotDist2_reverseTm]
    exact hmin.2 (revSlotTm mX mY u) hust

theorem starXXShift_reverse_iff {mX q dstar p : Nat} (X : PWord mX q) :
    StarXXShift X.reverse dstar p ↔ StarXXShift X dstar p := by
  constructor
  · intro h
    have h' := starXXShift_reverse h
    rwa [pword_rev_rev] at h'
  · exact starXXShift_reverse

theorem starCrossShift_reverse {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (h : StarCrossShift X Y delta) :
    StarCrossShift X.reverse Y.reverse ((mX : Int) - (mY : Int) - delta) := by
  rcases h with ⟨hfc, i, j, hrel, hXi, hYj⟩
  refine ⟨fullMatchCross_reverseTm hfc,
    ⟨mX - 1 - i.val, by omega⟩, ⟨mY - 1 - j.val, by omega⟩, by dsimp; omega, ?_, ?_⟩
  · dsimp [PWord.reverse]
    have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hXi
  · dsimp [PWord.reverse]
    have hidx : (⟨mY - 1 - (mY - 1 - j.val), by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hYj

theorem starCrossShift_reverse_iff {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (delta : Int) :
    StarCrossShift X.reverse Y.reverse ((mX : Int) - (mY : Int) - delta) ↔
      StarCrossShift X Y delta := by
  constructor
  · intro h
    have h' := starCrossShift_reverse h
    have hrel : (mX : Int) - (mY : Int) - ((mX : Int) - (mY : Int) - delta) = delta := by omega
    rw [hrel, pword_rev_rev, pword_rev_rev] at h'
    exact h'
  · exact starCrossShift_reverse

theorem hitsGap_reverse_iff (mX mY pX : Nat) (delta : Int) :
    HitsGap mX mY pX ((mX : Int) - (mY : Int) - delta) ↔ HitsGap mX mY pX delta := by
  dsimp [HitsGap]
  omega

private theorem starXXShift_minimal_no_short {m q dstar p₀ : Nat} {W : PWord m q}
    (hmin : ∀ i : Fin m, W i = .star → dstar ≤ slotDist m i)
    (hstar : ∃ i : Fin m, W i = .star)
    (hp0 : StarXXShift W dstar p₀)
    (hleast : ∀ p : Nat, StarXXShift W dstar p → p₀ ≤ p) :
    ∀ p : Nat, 0 < p → p < p₀ → ¬ FullMatch1 W p := by
  intro p hp_pos hp_lt hfm
  rcases hp0 with ⟨_, hp0_le, _, i, hi, hst⟩
  have hge : dstar + 1 ≤ p := Classical.byContradiction fun hle =>
    fullMatch1_no_short_period_of_star hmin hstar hp_pos (by omega) hfm
  have hp_shift : StarXXShift W dstar p :=
    ⟨hge, by omega, hfm, i, by omega, hst⟩
  have := hleast p hp_shift
  omega

private theorem exists_max_nat_le (P : Nat → Prop) :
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
    · have hlt : n ≤ B := by
        apply Classical.byContradiction
        intro hgt
        have heq : n = B + 1 := by omega
        subst heq
        exact htop hpn
      rcases ih n hlt hpn with ⟨k₀, hk₀, hpk₀, hmax⟩
      refine ⟨k₀, by omega, hpk₀, fun k hk hpk => ?_⟩
      by_cases hkeq : k = B + 1
      · subst hkeq; exact absurd hpk htop
      · exact hmax k (by omega) hpk

private theorem starCrossShift_bounds {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (h : StarCrossShift X Y delta) :
    -(mY : Int) ≤ delta ∧ delta ≤ (mX : Int) := by
  rcases h with ⟨_, i, j, hrel, _, _⟩
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem exists_min_int_shift {mX mY : Nat} (Q : Int → Prop)
    (hbnd : ∀ d : Int, Q d → -(mY : Int) ≤ d ∧ d ≤ (mX : Int))
    (hex : ∃ d : Int, Q d) :
    ∃ d₀ : Int, Q d₀ ∧ ∀ d : Int, Q d → d₀ ≤ d := by
  rcases hex with ⟨d, hd⟩
  have hdb := hbnd d hd
  let P : Nat → Prop := fun k => Q ((k : Int) - (mY : Int))
  have hk_ex : P (d + (mY : Int)).toNat := by
    dsimp [P]
    have heq : (((d + (mY : Int)).toNat : Nat) : Int) - (mY : Int) = d := by omega
    rw [heq]; exact hd
  rcases exists_min_nat (P := P) ⟨_, hk_ex⟩ with ⟨k₀, hk₀, hmin⟩
  refine ⟨(k₀ : Int) - (mY : Int), hk₀, fun d' hd' => ?_⟩
  have hd'b := hbnd d' hd'
  have hk' : P (d' + (mY : Int)).toNat := by
    dsimp [P]
    have heq : (((d' + (mY : Int)).toNat : Nat) : Int) - (mY : Int) = d' := by omega
    rw [heq]; exact hd'
  have hle := hmin _ hk'
  omega

private theorem exists_max_int_shift {mX mY : Nat} (Q : Int → Prop)
    (hbnd : ∀ d : Int, Q d → -(mY : Int) ≤ d ∧ d ≤ (mX : Int))
    (hex : ∃ d : Int, Q d) :
    ∃ d₀ : Int, Q d₀ ∧ ∀ d : Int, Q d → d ≤ d₀ := by
  rcases hex with ⟨d, hd⟩
  have hdb := hbnd d hd
  let P : Nat → Prop := fun k => k ≤ mX + mY ∧ Q ((k : Int) - (mY : Int))
  have hk_ex : P (d + (mY : Int)).toNat := by
    refine ⟨by omega, ?_⟩
    have heq : (((d + (mY : Int)).toNat : Nat) : Int) - (mY : Int) = d := by omega
    rw [heq]; exact hd
  rcases exists_max_nat_le P (mX + mY) _ (by omega) hk_ex with ⟨k₀, hk₀_le, ⟨_, hqk₀⟩, hmax⟩
  refine ⟨(k₀ : Int) - (mY : Int), hqk₀, fun d' hd' => ?_⟩
  have hd'b := hbnd d' hd'
  have hk' : P (d' + (mY : Int)).toNat := by
    refine ⟨by omega, ?_⟩
    have heq : (((d' + (mY : Int)).toNat : Nat) : Int) - (mY : Int) = d' := by omega
    rw [heq]; exact hd'
  have hle := hmax _ (by omega) hk'
  omega

private theorem starCrossShift_no_xx_bounds {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (hstarX : ∃ i : Fin mX, X i = .star)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    {d : Int} (hd0 : 0 ≤ d) (hcs : StarCrossShift X Y d) :
    (∀ p : Nat, 0 < p → FullMatch1 X p → d < (p : Int)) ∧
    (d ≤ (mX : Int) - mY → ∀ p : Nat, 0 < p → FullMatch1 X p → (mX : Int) - p < d + mY) := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i :=
    fun i hi => hmin.2 (.inl i) hi
  rcases hcs with ⟨_, i, j, hrel, hXi, hYj⟩
  have hdi := hmin.2 (.inl i) hXi
  have hdj := hmin.2 (.inr j) hYj
  dsimp [vslotDist2, slotDist] at hdi hdj
  constructor
  · intro p hp0 hfm
    apply Classical.byContradiction
    intro hle
    have hp_ge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      fullMatch1_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
    have hi_sub : dstar ≤ i.val - p := by omega
    have hi_lt : i.val - p + p < mX := by omega
    have hst : X ⟨i.val - p, by omega⟩ = .star := by
      have h := hfm (i.val - p) hi_lt
      have hidx : (⟨(i.val - p) + p, hi_lt⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h.trans hXi
    exact hnoXX ⟨p, hp_ge, by omega, hfm, i.val - p, hi_lt, hst⟩
  · intro hle_M p hp0 hfm
    apply Classical.byContradiction
    intro hbad
    have hp_ge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      fullMatch1_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
    have hmY_pos : 1 ≤ mY := by omega
    have hp_lt_mX : (p : Int) < (mX : Int) := by omega
    have hip_lt : i.val + p < mX := by omega
    exact hnoXX ⟨p, hp_ge, by omega, hfm, i.val, hip_lt, hXi⟩

private theorem lr_cross_makes_fm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) {dL dR : Int} (hdL : dL < 0) (hdR : (mX : Int) - mY < dR)
    (hcL : FullMatchCross X Y dL) (hcR : FullMatchCross X Y dR) :
    FullMatch1 X (dR - dL).toNat ∧ FullMatch1 Y (dR - dL).toNat := by
  let p : Nat := (dR - dL).toNat
  have hp_eq : (p : Int) = dR - dL := by dsimp [p]; omega
  constructor
  · intro u hu
    let ju : Nat := ((u : Int) - dL).toNat
    have hju_lt : ju < mY := by dsimp [ju]; omega
    have h1 := hcL.2 u (by omega) ju hju_lt (by dsimp [ju]; omega)
    have h2 := hcR.2 (u + p) hu ju hju_lt (by dsimp [ju]; omega)
    exact h1.trans h2.symm
  · intro v hv
    let iv : Nat := ((v : Int) + dR).toNat
    have hiv_lt : iv < mX := by dsimp [iv]; omega
    have h1 := hcR.2 iv hiv_lt v (by omega) (by dsimp [iv]; omega)
    have h2 := hcL.2 iv hiv_lt (v + p) hv (by dsimp [iv]; omega)
    exact h1.symm.trans h2

private theorem no_three_stars_narrow_cross {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (hmin : HasMinStarDist2 X Y dstar)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hstarX : ∃ i : Fin mX, X i = .star) (hstarY : ∃ j : Fin mY, Y j = .star)
    (hnoXX : ¬ ∃ p : Nat, StarXXShift X dstar p)
    (hnoYY : ¬ ∃ p : Nat, StarYYShift Y dstar p)
    (h3 : ThreeStars X Y)
    (hcross :
      (∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ StarCrossShift X Y d₀ ∧
        ∀ d : Int, StarCrossShift X Y d → d = d₀) ∨
      ((∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d) ∧
       (∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂) ∧
       (∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
         StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂))) : False := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i :=
    fun i hi => hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j :=
    fun j hj => hmin.2 (.inr j) hj
  have hno_xx_edge : ∀ (i₁ i₂ : Fin mX) (p : Nat), 0 < p → FullMatch1 X p → i₂.val = i₁.val + p →
      X i₁ = .star → X i₂ = .star → False := by
    intro i₁ i₂ p hp0 hfm hi2 hs1 hs2
    have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      fullMatch1_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
    have hd1 := hminX i₁ hs1
    have hd2 := hminX i₂ hs2
    dsimp [slotDist] at hd1 hd2
    exact hnoXX ⟨p, hge, by omega, hfm, i₁.val, by omega, hs1⟩
  have hno_yy_edge : ∀ (j₁ j₂ : Fin mY) (p : Nat), 0 < p → FullMatch1 Y p → j₂.val = j₁.val + p →
      Y j₁ = .star → Y j₂ = .star → False := by
    intro j₁ j₂ p hp0 hfm hj2 hs1 hs2
    have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      fullMatch1_no_short_period_of_star hminY hstarY hp0 (by omega) hfm
    have hd1 := hminY j₁ hs1
    have hd2 := hminY j₂ hs2
    dsimp [slotDist] at hd1 hd2
    exact hnoYY ⟨p, hge, by omega, hfm, j₁.val, by omega, hs1⟩
  have hstar_at : ∀ {u v : VSlot mX mY}, StarConn X Y u v → pairAt X Y v = .star := by
    intro u v hc
    induction hc with
    | refl h => exact h
    | step _ _ h => exact h
  have hstep_cross : ∀ {a b : VSlot mX mY},
      FullMatchEdge X Y a b → pairAt X Y a = .star → pairAt X Y b = .star →
      ∃ (i : Fin mX) (j : Fin mY) (d : Int),
        StarCrossShift X Y d ∧ (i.val : Int) = (j.val : Int) + d ∧
        ((a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i)) := by
    intro a b hedge ha hb
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi2, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj2, hpair⟩ |
        ⟨i, j, d, hfc, hrel, hpair⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ha (fun hs1 => hno_xx_edge i₁ i₂ p hp0 hfm hi2 hs1 hb)
      · exact absurd hb (fun hs1 => hno_xx_edge i₁ i₂ p hp0 hfm hi2 hs1 ha)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ha (fun hs1 => hno_yy_edge j₁ j₂ p hp0 hfm hj2 hs1 hb)
      · exact absurd hb (fun hs1 => hno_yy_edge j₁ j₂ p hp0 hfm hj2 hs1 ha)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, j, d, ⟨hfc, i, j, by omega, ha, hb⟩, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨i, j, d, ⟨hfc, i, j, by omega, hb, ha⟩, by omega, Or.inr ⟨rfl, rfl⟩⟩
  have hnot_two_X : ∀ i₁ i₂ : Fin mX, i₁ ≠ i₂ → X i₁ = .star → X i₂ = .star → False := by
    intro i₁ i₂ hne hst1 hst2
    rcases hcross with ⟨d₀, _, _, _, huniq⟩ | ⟨hM0, huniqL, huniqR⟩
    · have hwalk : ∀ {v : VSlot mX mY}, StarConn X Y (.inl i₁) v →
          v = .inl i₁ ∨ ∃ j : Fin mY, v = .inr j ∧ (i₁.val : Int) = j.val + d₀ := by
        intro v hc
        induction hc with
        | refl _ => exact Or.inl rfl
        | @step a b hc_a hedge hwb ih =>
          rcases hstep_cross hedge (hstar_at hc_a) hwb with ⟨i, j, d, hsc, hrel, hpair⟩
          have hd_eq : d = d₀ := huniq d hsc
          subst hd_eq
          rcases ih with rfl | ⟨ja, rfl, h1⟩
          · rcases hpair with ⟨h_eq, rfl⟩ | ⟨h_eq, _⟩
            · have hi_eq := Sum.inl.inj h_eq; subst hi_eq
              exact Or.inr ⟨j, rfl, hrel⟩
            · cases h_eq
          · rcases hpair with ⟨h_eq, _⟩ | ⟨h_eq, rfl⟩
            · cases h_eq
            · have hj_eq := Sum.inr.inj h_eq; subst hj_eq
              exact Or.inl (congrArg Sum.inl (Fin.ext (by omega)))
      rcases hwalk (hsconn (.inl i₁) (.inl i₂) hst1 hst2) with heq | ⟨_, hj, _⟩
      · exact hne (Sum.inl.inj heq).symm
      · cases hj
    · have hwalk : ∀ {v : VSlot mX mY}, StarConn X Y (.inl i₁) v →
          v = .inl i₁ ∨ ∃ (j : Fin mY) (d : Int), v = .inr j ∧ StarCrossShift X Y d ∧
            (i₁.val : Int) = j.val + d ∧ (d < 0 ∨ (mX : Int) - mY < d) := by
        intro v hc
        induction hc with
        | refl _ => exact Or.inl rfl
        | @step a b hc_a hedge hwb ih =>
          rcases hstep_cross hedge (hstar_at hc_a) hwb with ⟨i, j, d, hsc, hrel, hpair⟩
          have hd_lr : d < 0 ∨ (mX : Int) - mY < d := by
            by_cases h1 : d < 0
            · exact Or.inl h1
            · by_cases h2 : (mX : Int) - mY < d
              · exact Or.inr h2
              · exact absurd hsc (hM0 d (by omega) (by omega))
          rcases ih with rfl | ⟨ja, d₁, rfl, hsc1, h1, hd1_lr⟩
          · rcases hpair with ⟨h_eq, rfl⟩ | ⟨h_eq, _⟩
            · have hi_eq := Sum.inl.inj h_eq; subst hi_eq
              exact Or.inr ⟨j, d, rfl, hsc, hrel, hd_lr⟩
            · cases h_eq
          · rcases hpair with ⟨h_eq, _⟩ | ⟨h_eq, rfl⟩
            · cases h_eq
            · have hj_eq := Sum.inr.inj h_eq; subst hj_eq
              rcases hd1_lr with hL1 | hR1 <;> rcases hd_lr with hL2 | hR2
              · have heq := huniqL d₁ d hL1 hL2 hsc1 hsc; subst heq
                exact Or.inl (congrArg Sum.inl (Fin.ext (by omega)))
              · exfalso
                have hfmX := (lr_cross_makes_fm hmy hL1 hR2 hsc1.1 hsc.1).1
                exact hno_xx_edge i₁ i (d - d₁).toNat (by omega) hfmX (by omega) hst1 hwb
              · exfalso
                have hfmX := (lr_cross_makes_fm hmy hL2 hR1 hsc.1 hsc1.1).1
                exact hno_xx_edge i i₁ (d₁ - d).toNat (by omega) hfmX (by omega) hwb hst1
              · have heq := huniqR d₁ d hR1 hR2 hsc1 hsc; subst heq
                exact Or.inl (congrArg Sum.inl (Fin.ext (by omega)))
      rcases hwalk (hsconn (.inl i₁) (.inl i₂) hst1 hst2) with heq | ⟨_, _, hj, _⟩
      · exact hne (Sum.inl.inj heq).symm
      · cases hj
  have hnot_two_Y : ∀ j₁ j₂ : Fin mY, j₁ ≠ j₂ → Y j₁ = .star → Y j₂ = .star → False := by
    intro j₁ j₂ hne hst1 hst2
    rcases hcross with ⟨d₀, _, _, _, huniq⟩ | ⟨hM0, huniqL, huniqR⟩
    · have hwalk : ∀ {v : VSlot mX mY}, StarConn X Y (.inr j₁) v →
          v = .inr j₁ ∨ ∃ i : Fin mX, v = .inl i ∧ (i.val : Int) = j₁.val + d₀ := by
        intro v hc
        induction hc with
        | refl _ => exact Or.inl rfl
        | @step a b hc_a hedge hwb ih =>
          rcases hstep_cross hedge (hstar_at hc_a) hwb with ⟨i, j, d, hsc, hrel, hpair⟩
          have hd_eq : d = d₀ := huniq d hsc
          subst hd_eq
          rcases ih with rfl | ⟨ia, rfl, h1⟩
          · rcases hpair with ⟨h_eq, _⟩ | ⟨h_eq, rfl⟩
            · exact nomatch h_eq
            · have hj_eq := Sum.inr.inj h_eq; subst hj_eq
              exact Or.inr ⟨i, rfl, hrel⟩
          · rcases hpair with ⟨h_eq, rfl⟩ | ⟨h_eq, _⟩
            · have hi_eq := Sum.inl.inj h_eq; subst hi_eq
              exact Or.inl (congrArg Sum.inr (Fin.ext (by omega)))
            · exact nomatch h_eq
      rcases hwalk (hsconn (.inr j₁) (.inr j₂) hst1 hst2) with heq | ⟨_, hi, _⟩
      · exact hne (Sum.inr.inj heq).symm
      · cases hi
    · have hwalk : ∀ {v : VSlot mX mY}, StarConn X Y (.inr j₁) v →
          v = .inr j₁ ∨ ∃ (i : Fin mX) (d : Int), v = .inl i ∧ StarCrossShift X Y d ∧
            (i.val : Int) = j₁.val + d ∧ (d < 0 ∨ (mX : Int) - mY < d) := by
        intro v hc
        induction hc with
        | refl _ => exact Or.inl rfl
        | @step a b hc_a hedge hwb ih =>
          rcases hstep_cross hedge (hstar_at hc_a) hwb with ⟨i, j, d, hsc, hrel, hpair⟩
          have hd_lr : d < 0 ∨ (mX : Int) - mY < d := by
            by_cases h1 : d < 0
            · exact Or.inl h1
            · by_cases h2 : (mX : Int) - mY < d
              · exact Or.inr h2
              · exact absurd hsc (hM0 d (by omega) (by omega))
          rcases ih with rfl | ⟨ia, d₁, rfl, hsc1, h1, hd1_lr⟩
          · rcases hpair with ⟨h_eq, _⟩ | ⟨h_eq, rfl⟩
            · exact nomatch h_eq
            · have hj_eq := Sum.inr.inj h_eq; subst hj_eq
              exact Or.inr ⟨i, d, rfl, hsc, hrel, hd_lr⟩
          · rcases hpair with ⟨h_eq, rfl⟩ | ⟨h_eq, _⟩
            · have hi_eq := Sum.inl.inj h_eq; subst hi_eq
              rcases hd1_lr with hL1 | hR1 <;> rcases hd_lr with hL2 | hR2
              · have heq := huniqL d₁ d hL1 hL2 hsc1 hsc; subst heq
                exact Or.inl (congrArg Sum.inr (Fin.ext (by omega)))
              · exfalso
                have hfmY := (lr_cross_makes_fm hmy hL1 hR2 hsc1.1 hsc.1).2
                exact hno_yy_edge j j₁ (d - d₁).toNat (by omega) hfmY (by omega) hwb hst1
              · exfalso
                have hfmY := (lr_cross_makes_fm hmy hL2 hR1 hsc.1 hsc1.1).2
                exact hno_yy_edge j₁ j (d₁ - d).toNat (by omega) hfmY (by omega) hst1 hwb
              · have heq := huniqR d₁ d hR1 hR2 hsc1 hsc; subst heq
                exact Or.inl (congrArg Sum.inr (Fin.ext (by omega)))
            · exact nomatch h_eq
      rcases hwalk (hsconn (.inr j₁) (.inr j₂) hst1 hst2) with heq | ⟨_, _, hi, _⟩
      · exact hne (Sum.inr.inj heq).symm
      · cases hi
  rcases h3 with ⟨u₀, u₁, u₂, h01, h02, h12, hs0, hs1, hs2⟩
  cases u₀ with
  | inl i₀ =>
    cases u₁ with
    | inl i₁ => exact hnot_two_X i₀ i₁ (fun h => h01 (congrArg Sum.inl h)) hs0 hs1
    | inr j₁ =>
      cases u₂ with
      | inl i₂ => exact hnot_two_X i₀ i₂ (fun h => h02 (congrArg Sum.inl h)) hs0 hs2
      | inr j₂ => exact hnot_two_Y j₁ j₂ (fun h => h12 (congrArg Sum.inr h)) hs1 hs2
  | inr j₀ =>
    cases u₁ with
    | inr j₁ => exact hnot_two_Y j₀ j₁ (fun h => h01 (congrArg Sum.inr h)) hs0 hs1
    | inl i₁ =>
      cases u₂ with
      | inr j₂ => exact hnot_two_Y j₀ j₂ (fun h => h02 (congrArg Sum.inr h)) hs0 hs2
      | inl i₂ => exact hnot_two_X i₁ i₂ (fun h => h12 (congrArg Sum.inl h)) hs1 hs2

private theorem rect_trigger_of_R_gap {mX mY q pX : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    {d₁ d₂ : Int} (hd₁_R : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hsc1 : StarCrossShift X Y d₁) (hsc2 : StarCrossShift X Y d₂)
    (hgap2 : HitsGap mX mY pX d₂) :
    TriggerR5_StraddlePref X Y ∨ TriggerR3_C2 X Y := by
  by_cases hM : ∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ StarCrossShift X Y d₀
  · left
    rcases exists_max_int_shift
        (fun d => 0 ≤ d ∧ d ≤ (mX : Int) - mY ∧ StarCrossShift X Y d)
        (fun d h => starCrossShift_bounds h.2.2) hM with
      ⟨d₀, ⟨hd₀_0, hd₀_M, hsc0⟩, hd₀_max⟩
    rcases exists_min_int_shift
        (fun d => (mX : Int) - mY < d ∧ StarCrossShift X Y d)
        (fun d h => starCrossShift_bounds h.2) ⟨d₁, hd₁_R, hsc1⟩ with
      ⟨dR, ⟨hdR_R, hscR⟩, hdR_min⟩
    have hdR_le : dR ≤ d₂ := hdR_min d₂ ⟨by omega, hsc2⟩
    refine ⟨d₀, dR, hd₀_0, hd₀_M, hdR_R, hsc0, hscR, ?_, ?_⟩
    · intro d h1 h2 hsc
      by_cases hM_d : d ≤ (mX : Int) - mY
      · have := hd₀_max d ⟨by omega, hM_d, hsc⟩; omega
      · have := hdR_min d ⟨by omega, hsc⟩; omega
    · intro p hp0 hfm
      apply Classical.byContradiction
      intro hle
      have hp_lt : p < pX := by
        have := hgap2.1
        omega
      exact hpX_min p hp0 hp_lt hfm
  · right
    have hM0 : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d :=
      fun d h1 h2 h => hM ⟨d, h1, h2, h⟩
    rcases exists_min_int_shift
        (fun d => d₁ < d ∧ StarCrossShift X Y d)
        (fun d h => starCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
      ⟨d₂', ⟨hd2'_gt, hsc2'⟩, hd2'_min⟩
    have hd2'_le : d₂' ≤ d₂ := hd2'_min d₂ ⟨hd12, hsc2⟩
    refine ⟨hM0, d₁, d₂', hd₁_R, hd2'_gt, hsc1, hsc2', ?_, ?_⟩
    · intro d h1 h2 hsc
      have := hd2'_min d ⟨h1, hsc⟩
      omega
    · intro p hp0 hfm
      apply Classical.byContradiction
      intro hle
      have hp_lt : p < pX := by
        have := hgap2.1
        omega
      exact hpX_min p hp0 hp_lt hfm

theorem rect_multi_star_trigger {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX) (hmY : 2 * dstar + 1 ≤ mY)
    (hmin : HasMinStarDist2 X Y dstar)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hstarX : ∃ i : Fin mX, X i = .star) (hstarY : ∃ j : Fin mY, Y j = .star)
    (h3 : ThreeStars X Y) :
    AnyRectTrigger X Y dstar ∨ AnyRectTrigger X.reverse Y.reverse dstar := by
  let _ := hd1; let _ := hmX; let _ := hmY
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i :=
    fun i hi => hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j :=
    fun j hj => hmin.2 (.inr j) hj
  by_cases hXX : ∃ p : Nat, StarXXShift X dstar p
  · rcases hXX with ⟨p_wit, hp_wit⟩
    rcases exists_min_nat (P := StarXXShift X dstar) ⟨p_wit, hp_wit⟩ with ⟨pX, hpX_sh, hpX_least⟩
    have hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p :=
      starXXShift_minimal_no_short hminX hstarX hpX_sh hpX_least
    by_cases hno_pair : ∀ d₁ d₂ : Int, d₁ < d₂ →
        StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
        HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂
    · exact Or.inl (Or.inl ⟨pX, hpX_sh, hpX_min, hno_pair⟩)
    · have hbad : ∃ d₁ d₂ : Int, d₁ < d₂ ∧ StarCrossShift X Y d₁ ∧ StarCrossShift X Y d₂ ∧
          HitsGap mX mY pX d₁ ∧ HitsGap mX mY pX d₂ ∧ SameRegion mX mY d₁ d₂ := by
        apply Classical.byContradiction
        intro hnone
        apply hno_pair
        intro d₁ d₂ hd12 h1 h2 hg1 hg2 hsr
        exact hnone ⟨d₁, d₂, hd12, h1, h2, hg1, hg2, hsr⟩
      rcases hbad with ⟨d₁, d₂, hd12, hsc1, hsc2, hgap1, hgap2, hreg⟩
      rcases hreg with ⟨hd1_L, hd2_L⟩ | ⟨hd1_0, _, _, hd2_M⟩ | ⟨hd1_R, hd2_R⟩
      · right
        have hpX_rev_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X.reverse p := by
          intro p hp0 hplt hfm
          exact hpX_min p hp0 hplt (by simpa [pword_rev_rev] using fullMatch1_reverse_tm hfm)
        have htr := rect_trigger_of_R_gap hpX_rev_min
          (show (mX : Int) - mY < (mX : Int) - mY - d₂ by omega) (by omega)
          (starCrossShift_reverse hsc2) (starCrossShift_reverse hsc1)
          ((hitsGap_reverse_iff mX mY pX d₁).2 hgap1)
        rcases htr with h5 | h3c
        · exact Or.inr (Or.inr (Or.inl h5))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3c)))
      · left
        rcases exists_min_int_shift
            (fun d => d₁ < d ∧ StarCrossShift X Y d)
            (fun d h => starCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
          ⟨d₂', ⟨hd2'_gt, hsc2'⟩, hd2'_min⟩
        have hd2'_le : d₂' ≤ d₂ := hd2'_min d₂ ⟨hd12, hsc2⟩
        refine Or.inr (Or.inl ⟨d₁, d₂', hd1_0, hd2'_gt, by omega, hsc1, hsc2', ?_, ?_⟩)
        · intro d h1 h2 hsc
          have := hd2'_min d ⟨h1, hsc⟩
          omega
        · intro p hp0 hfm
          have hp_ge : pX ≤ p := Classical.byContradiction fun hlt =>
            hpX_min p hp0 (by omega) hfm
          have hg2a := hgap2.1
          have hg1b := hgap1.1
          have hg1c := hgap1.2
          omega
      · left
        rcases rect_trigger_of_R_gap hpX_min hd1_R hd12 hsc1 hsc2 hgap2 with h5 | h3c
        · exact Or.inr (Or.inr (Or.inl h5))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3c)))
  · have hnoXX_rev : ¬ ∃ p : Nat, StarXXShift X.reverse dstar p := fun ⟨p, hp⟩ =>
      hXX ⟨p, (@starXXShift_reverse_iff mX q dstar p X).1 hp⟩
    by_cases hM2 : ∃ d₁ d₂ : Int, 0 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ (mX : Int) - mY ∧
        StarCrossShift X Y d₁ ∧ StarCrossShift X Y d₂
    · left
      rcases hM2 with ⟨d₁, d₂, hd1_0, hd12, hd2_M, hsc1, hsc2⟩
      rcases exists_min_int_shift
          (fun d => d₁ < d ∧ StarCrossShift X Y d)
          (fun d h => starCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
        ⟨d₂', ⟨hd2'_gt, hsc2'⟩, hd2'_min⟩
      have hd2'_le : d₂' ≤ d₂ := hd2'_min d₂ ⟨hd12, hsc2⟩
      refine Or.inr (Or.inl ⟨d₁, d₂', hd1_0, hd2'_gt, by omega, hsc1, hsc2', ?_, ?_⟩)
      · intro d h1 h2 hsc; have := hd2'_min d ⟨h1, hsc⟩; omega
      · intro p hp0 hfm
        refine ⟨(starCrossShift_no_xx_bounds hmin hstarX hXX (by omega) hsc2').1 p hp0 hfm,
          (starCrossShift_no_xx_bounds hmin hstarX hXX hd1_0 hsc1).2 (by omega) p hp0 hfm⟩
    · have hM_uniq : ∀ d₁ d₂ : Int, 0 ≤ d₁ → d₁ ≤ (mX : Int) - mY →
          0 ≤ d₂ → d₂ ≤ (mX : Int) - mY →
          StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂ := by
        intro d₁ d₂ ha1 ha2 hb1 hb2 h1 h2
        apply Classical.byContradiction
        intro hne
        by_cases hlt : d₁ < d₂
        · exact hM2 ⟨d₁, d₂, ha1, hlt, hb2, h1, h2⟩
        · exact hM2 ⟨d₂, d₁, hb1, by omega, ha2, h2, h1⟩
      by_cases hM1 : ∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ StarCrossShift X Y d₀
      · rcases hM1 with ⟨d₀, hd0_0, hd0_M, hsc0⟩
        by_cases hR1 : ∃ d₁ : Int, (mX : Int) - mY < d₁ ∧ StarCrossShift X Y d₁
        · left
          rcases exists_min_int_shift
              (fun d => (mX : Int) - mY < d ∧ StarCrossShift X Y d)
              (fun d h => starCrossShift_bounds h.2) hR1 with
            ⟨d₁, ⟨hd1_R, hsc1⟩, hd1_min⟩
          refine Or.inr (Or.inr (Or.inl ⟨d₀, d₁, hd0_0, hd0_M, hd1_R, hsc0, hsc1, ?_, ?_⟩))
          · intro d h1 h2 hsc
            by_cases hM_d : d ≤ (mX : Int) - mY
            · have := hM_uniq d₀ d hd0_0 hd0_M (by omega) hM_d hsc0 hsc; omega
            · have := hd1_min d ⟨by omega, hsc⟩; omega
          · intro p hp0 hfm
            exact (starCrossShift_no_xx_bounds hmin hstarX hXX (by omega) hsc1).1 p hp0 hfm
        · by_cases hL1 : ∃ d₁ : Int, d₁ < 0 ∧ StarCrossShift X Y d₁
          · right
            rcases hL1 with ⟨d₁_neg, hd1_L, hsc1_neg⟩
            have hM_uniq_rev : ∀ a b : Int, 0 ≤ a → a ≤ (mX : Int) - mY →
                0 ≤ b → b ≤ (mX : Int) - mY →
                StarCrossShift X.reverse Y.reverse a → StarCrossShift X.reverse Y.reverse b → a = b := by
              intro a b ha1 ha2 hb1 hb2 ha hb
              have ha' := starCrossShift_reverse ha
              have hb' := starCrossShift_reverse hb
              rw [pword_rev_rev, pword_rev_rev] at ha' hb'
              have h1 := hM_uniq ((mX : Int) - mY - a) ((mX : Int) - mY - b)
                (by omega) (by omega) (by omega) (by omega) ha' hb'
              omega
            rcases exists_min_int_shift
                (fun d => (mX : Int) - mY < d ∧ StarCrossShift X.reverse Y.reverse d)
                (fun d h => starCrossShift_bounds h.2)
                ⟨(mX : Int) - mY - d₁_neg, by omega, starCrossShift_reverse hsc1_neg⟩ with
              ⟨dR', ⟨hdR'_R, hscR'⟩, hdR'_min⟩
            have hmin_rev : HasMinStarDist2 X.reverse Y.reverse dstar :=
              hasMinStarDist2_reverseTm hmin
            have hstarX_rev : ∃ i : Fin mX, X.reverse i = .star := by
              rcases hstarX with ⟨i, hi⟩
              refine ⟨⟨mX - 1 - i.val, by omega⟩, ?_⟩
              dsimp [PWord.reverse]
              have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
              rw [hidx]; exact hi
            let d₀' : Int := (mX : Int) - mY - d₀
            have hsc0' : StarCrossShift X.reverse Y.reverse d₀' := starCrossShift_reverse hsc0
            refine Or.inr (Or.inr (Or.inl ⟨d₀', dR', by dsimp [d₀']; omega, by dsimp [d₀']; omega,
              hdR'_R, hsc0', hscR', ?_, ?_⟩))
            · intro d h1 h2 hsc
              by_cases hM_d : d ≤ (mX : Int) - mY
              · have := hM_uniq_rev d₀' d (by dsimp [d₀']; omega) (by dsimp [d₀']; omega)
                  (by omega) hM_d hsc0' hsc
                omega
              · have := hdR'_min d ⟨by omega, hsc⟩; omega
            · intro p hp0 hfm
              exact (starCrossShift_no_xx_bounds hmin_rev hstarX_rev hnoXX_rev (by omega) hscR').1 p hp0 hfm
          · left
            have huniq_d0 : ∀ d : Int, StarCrossShift X Y d → d = d₀ := by
              intro d hsc
              by_cases hL : d < 0
              · exact absurd ⟨d, hL, hsc⟩ hL1
              · by_cases hR : (mX : Int) - mY < d
                · exact absurd ⟨d, hR, hsc⟩ hR1
                · exact hM_uniq d d₀ (by omega) (by omega) hd0_0 hd0_M hsc hsc0
            have hYY_ex : ∃ p : Nat, StarYYShift Y dstar p := by
              apply Classical.byContradiction
              intro hnoYY
              exact no_three_stars_narrow_cross hmy hmin hsconn hstarX hstarY hXX hnoYY h3
                (Or.inl ⟨d₀, hd0_0, hd0_M, hsc0, huniq_d0⟩)
            rcases hYY_ex with ⟨p_wit, hp_wit⟩
            rcases exists_min_nat (P := StarYYShift Y dstar) ⟨p_wit, hp_wit⟩ with ⟨pY, hpY_sh, hpY_least⟩
            have hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p :=
              starXXShift_minimal_no_short hminY hstarY hpY_sh hpY_least
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hXX, ⟨d₀, hd0_0, hd0_M, hsc0, huniq_d0⟩, ⟨pY, hpY_sh, hpY_min⟩⟩))))
      · have hM0 : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d :=
          fun d h1 h2 h => hM1 ⟨d, h1, h2, h⟩
        by_cases hR2 : ∃ d₁ d₂ : Int, (mX : Int) - mY < d₁ ∧ d₁ < d₂ ∧
            StarCrossShift X Y d₁ ∧ StarCrossShift X Y d₂
        · left
          rcases hR2 with ⟨d₁, d₂, hd1_R, hd12, hsc1, hsc2⟩
          rcases exists_min_int_shift
              (fun d => d₁ < d ∧ StarCrossShift X Y d)
              (fun d h => starCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
            ⟨d₂', ⟨hd2'_gt, hsc2'⟩, hd2'_min⟩
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hM0, d₁, d₂', hd1_R, hd2'_gt, hsc1, hsc2', ?_, ?_⟩)))
          · intro d h1 h2 hsc; have := hd2'_min d ⟨h1, hsc⟩; omega
          · intro p hp0 hfm
            exact (starCrossShift_no_xx_bounds hmin hstarX hXX (by omega) hsc2').1 p hp0 hfm
        · have hR_uniq : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
              StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂ := by
            intro d₁ d₂ h1 h2 hsc1 hsc2
            apply Classical.byContradiction
            intro hne
            by_cases hlt : d₁ < d₂
            · exact hR2 ⟨d₁, d₂, h1, hlt, hsc1, hsc2⟩
            · exact hR2 ⟨d₂, d₁, h2, by omega, hsc2, hsc1⟩
          by_cases hL2 : ∃ d₁ d₂ : Int, d₁ < d₂ ∧ d₂ < 0 ∧
              StarCrossShift X Y d₁ ∧ StarCrossShift X Y d₂
          · right
            rcases hL2 with ⟨d₁, d₂, hd12, hd2_L, hsc1, hsc2⟩
            have hM0_rev : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY →
                ¬ StarCrossShift X.reverse Y.reverse d := by
              intro d h1 h2 hd
              have := (starCrossShift_reverse_iff X Y ((mX : Int) - mY - d)).1
                (by have hrel : (mX : Int) - mY - ((mX : Int) - mY - d) = d := by omega
                    rw [hrel]; exact hd)
              exact hM0 ((mX : Int) - mY - d) (by omega) (by omega) this
            let d₁' : Int := (mX : Int) - mY - d₂
            let d₂' : Int := (mX : Int) - mY - d₁
            rcases exists_min_int_shift
                (fun d => d₁' < d ∧ StarCrossShift X.reverse Y.reverse d)
                (fun d h => starCrossShift_bounds h.2)
                ⟨d₂', by dsimp [d₁', d₂']; omega, starCrossShift_reverse hsc1⟩ with
              ⟨d_next, ⟨hd_gt, hsc_next⟩, hd_min⟩
            have hmin_rev : HasMinStarDist2 X.reverse Y.reverse dstar :=
              hasMinStarDist2_reverseTm hmin
            have hstarX_rev : ∃ i : Fin mX, X.reverse i = .star := by
              rcases hstarX with ⟨i, hi⟩
              refine ⟨⟨mX - 1 - i.val, by omega⟩, ?_⟩
              dsimp [PWord.reverse]
              have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
              rw [hidx]; exact hi
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hM0_rev, d₁', d_next,
              by dsimp [d₁']; omega, hd_gt, starCrossShift_reverse hsc2, hsc_next, ?_, ?_⟩)))
            · intro d h1 h2 hsc; have := hd_min d ⟨h1, hsc⟩; omega
            · intro p hp0 hfm
              exact (starCrossShift_no_xx_bounds hmin_rev hstarX_rev hnoXX_rev (by omega) hsc_next).1 p hp0 hfm
          · left
            have hL_uniq : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 →
                StarCrossShift X Y d₁ → StarCrossShift X Y d₂ → d₁ = d₂ := by
              intro d₁ d₂ h1 h2 hsc1 hsc2
              apply Classical.byContradiction
              intro hne
              by_cases hlt : d₁ < d₂
              · exact hL2 ⟨d₁, d₂, hlt, h2, hsc1, hsc2⟩
              · exact hL2 ⟨d₂, d₁, by omega, h1, hsc2, hsc1⟩
            have hYY_ex : ∃ p : Nat, StarYYShift Y dstar p := by
              apply Classical.byContradiction
              intro hnoYY
              exact no_three_stars_narrow_cross hmy hmin hsconn hstarX hstarY hXX hnoYY h3
                (Or.inr ⟨hM0, hL_uniq, hR_uniq⟩)
            rcases hYY_ex with ⟨p_wit, hp_wit⟩
            rcases exists_min_nat (P := StarYYShift Y dstar) ⟨p_wit, hp_wit⟩ with ⟨pY, hpY_sh, hpY_least⟩
            have hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ FullMatch1 Y p :=
              starXXShift_minimal_no_short hminY hstarY hpY_sh hpY_least
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hXX, hM0, hL_uniq, hR_uniq, ⟨pY, hpY_sh, hpY_min⟩⟩))))

end WordOverlapProofs.Pair

