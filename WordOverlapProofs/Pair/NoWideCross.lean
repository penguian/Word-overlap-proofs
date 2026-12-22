/-
  First general the two-word blocked-colour bound theorem (`no_wide_cross_at_most_three` and its
  structural corollary `exists_wide_cross_of_bound`):

    1. Single-word shell reachability + connectivity reduction (`split_shell_at_most_three`) for
       arbitrary lengths `(mX, mY)` and `1 ≤ d*` whenever `*` lies in one
       word and each word is internally visible (`SplitShellInv`).
    2. Complete proof (`no_wide_cross_at_most_three`) that any `EqLenBlockedBoundAt m d*`
       configuration whose cross-word full-match shifts all satisfy `overlapWidth ≤ d* + 1`
       admits at most `3` blocked colours.
    3. Structural consequence (`exists_wide_cross_of_bound`): any counterexample to
       `EqLenBlockedBoundAt m d*` must contain a cross-shift `CrossOverlap X Y delta`
       of overlap width at least `d* + 2` (i.e. `1 ≤ delta.natAbs ≤ m - d* - 2`).

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.ShellBridge
import WordOverlapProofs.Pair.UniversalPush
import WordOverlapProofs.Pair.BorderProj
import WordOverlapProofs.Pair.BlocksTransfer

namespace WordOverlapProofs.Pair

/-! ### Part 1: Split-Word Shell Invariant and Degree-0 Isolation -/

/-- Split-word shell invariant (when `*` lies purely inside `X`, with both `X` and `Y`
    `?`-free and internally visible). -/
structure SplitShellInv {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q)
    (dstar : Nat) (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  minX : HasMinTargetDist1 X dstar
  noStarY : ∀ j : Fin mY, Y j ≠ .target
  noQmark : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole
  starConnX : ∀ i₁ i₂ : Fin mX, X i₁ = .target → X i₂ = .target → TargetConn1 X i₁ i₂
  reachX : ∀ i : Fin mX,
    (X i = .col c₀ ∨ X i = .col c₁ ∨ X i = .col c₂ ∨ X i = .col c₃) → ShellReach1 X dstar i
  reachY : ∀ j : Fin mY,
    (Y j = .col c₀ ∨ Y j = .col c₁ ∨ Y j = .col c₂ ∨ Y j = .col c₃) → ShellReach1 Y dstar j
  unreachX : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ i : Fin mX, X i = .col c → ¬ ShellReach1 X dstar i →
      (∀ j : Fin mY, Y j ≠ .col c) ∧
      (∀ i₁ i₂ : Fin mX, X i₁ = .col c → X i₂ = .col c → ColorConn1 X c i₁ i₂)
  unreachY : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ j : Fin mY, Y j = .col c → ¬ ShellReach1 Y dstar j →
      (∀ i : Fin mX, X i ≠ .col c) ∧
      (∀ j₁ j₂ : Fin mY, Y j₁ = .col c → Y j₂ = .col c → ColorConn1 Y c j₁ j₂)

private theorem isolated_slot_unique_side {mA mB q dstar : Nat}
    {A : MaskedWord mA q} {B : MaskedWord mB q} {c₀ c₁ c₂ c₃ : Fin q}
    {i : Fin mA} (hgt : dstar < posDist mA i)
    (hdeg : ∀ p, 0 < p → SelfOverlap A p → ¬ (i.val + p < mA) ∧ ¬ (p ≤ i.val))
    (hnot_st : A i ≠ .target)
    (hreach : (A i = .col c₀ ∨ A i = .col c₁ ∨ A i = .col c₂ ∨ A i = .col c₃) → ShellReach1 A dstar i)
    (hnq : A i ≠ .hole)
    (hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      A i = .col c → ¬ ShellReach1 A dstar i →
      (∀ j : Fin mB, B j ≠ .col c) ∧
      (∀ i₁ i₂ : Fin mA, A i₁ = .col c → A i₂ = .col c → ColorConn1 A c i₁ i₂)) :
    A i ≠ .target ∧
    A i ≠ .col c₀ ∧ A i ≠ .col c₁ ∧ A i ≠ .col c₂ ∧ A i ≠ .col c₃ ∧
    (∀ j : Fin mB, B j ≠ A i) ∧
    (∀ i' : Fin mA, A i' = A i → i' = i) := by
  have hnr : ¬ ShellReach1 A dstar i := reach1_gt_dstar_not_deg0 hgt hdeg
  have hne0 : A i ≠ .col c₀ := fun h => hnr (hreach (Or.inl h))
  have hne1 : A i ≠ .col c₁ := fun h => hnr (hreach (Or.inr (Or.inl h)))
  have hne2 : A i ≠ .col c₂ := fun h => hnr (hreach (Or.inr (Or.inr (Or.inl h))))
  have hne3 : A i ≠ .col c₃ := fun h => hnr (hreach (Or.inr (Or.inr (Or.inr h))))
  cases hAi : A i with
  | target => exact absurd hAi hnot_st
  | hole => exact absurd hAi hnq
  | col c =>
    rcases hunreach c (fun h => hne0 (hAi.trans (congrArg MaskedSym.col h)))
      (fun h => hne1 (hAi.trans (congrArg MaskedSym.col h)))
      (fun h => hne2 (hAi.trans (congrArg MaskedSym.col h)))
      (fun h => hne3 (hAi.trans (congrArg MaskedSym.col h))) hAi hnr with ⟨hnoB, hconn⟩
    exact ⟨hAi ▸ hnot_st, hAi ▸ hne0, hAi ▸ hne1, hAi ▸ hne2, hAi ▸ hne3, hnoB,
      fun i' hi' => symPath1_ne_of_deg0 hdeg (hconn i i' hAi hi')⟩

/-- Any degree-`0` interior slot (`posDist > d*`) of `X` under `SplitShellInv` is not `.target`,
    not in `{c₀..c₃}`, and carries a symbol appearing nowhere else in `(X, Y)`. -/
theorem isolated_slot_unique_X {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    {i : Fin mX} (hgt : dstar < posDist mX i)
    (hdeg : ∀ p, 0 < p → SelfOverlap X p → ¬ (i.val + p < mX) ∧ ¬ (p ≤ i.val)) :
    X i ≠ .target ∧
    X i ≠ .col c₀ ∧ X i ≠ .col c₁ ∧ X i ≠ .col c₂ ∧ X i ≠ .col c₃ ∧
    (∀ j : Fin mY, Y j ≠ X i) ∧
    (∀ i' : Fin mX, X i' = X i → i' = i) :=
  isolated_slot_unique_side hgt hdeg
    (fun hst => by
      rcases hinv.minX.1 with ⟨i₀, hi₀_st, hi₀_d⟩
      exact (show i₀ ≠ i by intro h; subst h; omega)
        (symPath1_ne_of_deg0 hdeg (hinv.starConnX i i₀ hst hi₀_st)))
    (hinv.reachX i) (hinv.noQmark (.inl i))
    (fun c h0 h1 h2 h3 hi hnr => hinv.unreachX c h0 h1 h2 h3 i hi hnr)

/-- Symmetric isolation lemma for `Y`: any degree-`0` interior slot (`posDist > d*`) of `Y`
    under `SplitShellInv` is not `.target`, not in `{c₀..c₃}`, and unique in `(X, Y)`. -/
theorem isolated_slot_unique_Y {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    {j : Fin mY} (hgt : dstar < posDist mY j)
    (hdeg : ∀ p, 0 < p → SelfOverlap Y p → ¬ (j.val + p < mY) ∧ ¬ (p ≤ j.val)) :
    Y j ≠ .target ∧
    Y j ≠ .col c₀ ∧ Y j ≠ .col c₁ ∧ Y j ≠ .col c₂ ∧ Y j ≠ .col c₃ ∧
    (∀ i : Fin mX, X i ≠ Y j) ∧
    (∀ j' : Fin mY, Y j' = Y j → j' = j) :=
  isolated_slot_unique_side hgt hdeg (hinv.noStarY j)
    (hinv.reachY j) (hinv.noQmark (.inr j))
    (fun c h0 h1 h2 h3 hj hnr => hinv.unreachY c h0 h1 h2 h3 j hj hnr)

/-! ### Part 2: Contraction of `SplitShellInv` and `Blocks` Under `X → B_X` and `Y → B_Y` -/

private theorem contractX_splitVisInv {mX mY q dstar p₀ : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : SelfOverlap X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → SelfOverlap X p → p₀ ≤ p)
    (hmd : 2 * dstar + 1 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2) :
    SplitShellInv (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y dstar c₀ c₁ c₂ c₃ := by
  refine ⟨border_preserves_hasMinStarDist1 hp₀ rfl hmd hpd hinv.minX, hinv.noStarY,
    fun u => by cases u with | inl i => exact hinv.noQmark (.inl ⟨i.val, by omega⟩) | inr j => exact hinv.noQmark (.inr j),
    fun i₁ i₂ h1 h2 => border_proj_symPath1_prefix hp₀_pos hp₀_lt hp₀ hmin_p rfl
      (hinv.starConnX ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ h1 h2),
    fun i hi => border_proj_reach1_prefix hp₀_pos hp₀_lt hp₀ hmin_p rfl (by omega)
      (hinv.reachX ⟨i.val, by omega⟩ hi),
    hinv.reachY,
    fun c hn0 hn1 hn2 hn3 i hi hnr => by
      rcases hinv.unreachX c hn0 hn1 hn2 hn3 ⟨i.val, by omega⟩ hi
        (fun hrX => hnr (border_proj_reach1_prefix hp₀_pos hp₀_lt hp₀ hmin_p rfl (by omega) hrX))
        with ⟨hnoY, hconn⟩
      exact ⟨hnoY, fun i₁ i₂ h1 h2 => border_proj_symPath1_prefix hp₀_pos hp₀_lt hp₀ hmin_p rfl
        (hconn ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ h1 h2)⟩,
    fun c hn0 hn1 hn2 hn3 j hj hnr => by
      rcases hinv.unreachY c hn0 hn1 hn2 hn3 j hj hnr with ⟨hnoX, hconn⟩
      exact ⟨fun i => hnoX ⟨i.val, by omega⟩, hconn⟩⟩

private theorem contractX_blocks1 {mX mY q dstar p₀ s : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : SelfOverlap X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → SelfOverlap X p → p₀ ≤ p)
    (hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hb : SelfBlocks X c s) :
    ∃ s', SelfBlocks (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) c s' :=
  have huniq : ∀ v : Fin mX, mX - p₀ ≤ v.val → v.val < p₀ →
      X v ≠ .target ∧ X v ≠ .col c := fun v hge hlt => by
    have hu := isolated_slot_unique_X hinv (i := v) (by dsimp [posDist]; omega)
      (no_step_outside_dom rfl hmin_p hge hlt)
    refine ⟨hu.1, ?_⟩
    rcases hc_mem with rfl | rfl | rfl | rfl
    · exact hu.2.1
    · exact hu.2.2.1
    · exact hu.2.2.2.1
    · exact hu.2.2.2.2.1
  selfBlocks_prefix_transfer hp₀_pos hp₀_lt hp₀ rfl
    (fun v hge hlt => (huniq v hge hlt).1)
    (fun v hge hlt => (huniq v hge hlt).2) hb

private theorem contractX_blocksCross_gen {mX mY q dstar p₀ : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q} {delta : Int}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : SelfOverlap X p₀)
    (_hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hbad_gap : ∀ (x₀ : Fin mX) (y₀ : Fin mY),
      mX - p₀ ≤ x₀.val → x₀.val < p₀ →
      ((X x₀ = .target ∧ Y y₀ = .col c) ∨ (X x₀ = .col c ∧ Y y₀ = .target)) → False)
    (hb : CrossBlocks X Y c delta) :
    ∃ delta', CrossBlocks (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y c delta' := by
  let m' := mX - p₀
  rcases hb.2 with ⟨x₀, hx₀, y₀, hy₀, hrel₀, hw₀⟩
  by_cases hx_lt : x₀ < m'
  · exact ⟨delta, fun x hx y hy hrel => hb.1 x (by omega) y hy hrel,
      ⟨x₀, hx_lt, y₀, hy₀, hrel₀, hw₀⟩⟩
  · have hx₀_ge_p₀ : p₀ ≤ x₀ := Classical.byContradiction fun hlt =>
      hbad_gap ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ (Nat.le_of_not_lt hx_lt) (Nat.lt_of_not_ge hlt) hw₀
    refine ⟨delta - (p₀ : Int), ?_, ?_⟩
    · intro x hx y hy hrel
      have h := hb.1 (x + p₀) (by omega) y hy (by omega)
      dsimp only; rw [hp₀ x (by omega)]; exact h
    · refine ⟨x₀ - p₀, by omega, y₀, hy₀, by omega, ?_⟩
      have heq := hp₀ (x₀ - p₀) (by omega)
      rw [show (⟨(x₀ - p₀) + p₀, by omega⟩ : Fin mX) = ⟨x₀, hx₀⟩ from Fin.ext (by dsimp; omega)] at heq
      dsimp only; rw [heq]; exact hw₀

private theorem contractX_blocks2 {mX mY q dstar p₀ : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : SelfOverlap X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → SelfOverlap X p → p₀ ≤ p)
    (hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hb : Blocks X Y c) :
    Blocks (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact Or.inl (contractX_blocks1 hinv hc_mem hp₀_pos hp₀_lt hp₀ hmin_p hmd hpd hbx)
  · exact Or.inr (Or.inl ⟨s, hby⟩)
  · refine Or.inr (Or.inr (contractX_blocksCross_gen hp₀_pos hp₀_lt hp₀ hmd hpd ?_ hbc))
    intro x₀ y₀ hge hlt hw
    have huniq := isolated_slot_unique_X hinv (i := x₀) (by dsimp [posDist]; omega)
      (no_step_outside_dom rfl hmin_p hge hlt)
    rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
    · exact huniq.1 hst
    · exact absurd hst (hinv.noStarY y₀)

private theorem contractY_splitVisInv {mX mY q dstar pY : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (hpY_pos : 0 < pY) (hpY_lt : pY < mY) (hpY : SelfOverlap Y pY)
    (hmin_p : ∀ p, 0 < p → p < mY → SelfOverlap Y p → pY ≤ p)
    (hmd : dstar + 2 ≤ mY - pY) :
    SplitShellInv X (fun j : Fin (mY - pY) => Y ⟨j.val, by omega⟩) dstar c₀ c₁ c₂ c₃ := by
  refine ⟨hinv.minX, fun j hj => hinv.noStarY ⟨j.val, by omega⟩ hj,
    fun u => by cases u with | inl i => exact hinv.noQmark (.inl i) | inr j => exact hinv.noQmark (.inr ⟨j.val, by omega⟩),
    hinv.starConnX, hinv.reachX,
    fun j hj => border_proj_reach1_prefix hpY_pos hpY_lt hpY hmin_p rfl hmd
      (hinv.reachY ⟨j.val, by omega⟩ hj),
    fun c hn0 hn1 hn2 hn3 i hi hnr => by
      rcases hinv.unreachX c hn0 hn1 hn2 hn3 i hi hnr with ⟨hnoY, hconn⟩
      exact ⟨fun j => hnoY ⟨j.val, by omega⟩, hconn⟩,
    fun c hn0 hn1 hn2 hn3 j hj hnr => by
      rcases hinv.unreachY c hn0 hn1 hn2 hn3 ⟨j.val, by omega⟩ hj
        (fun hrY => hnr (border_proj_reach1_prefix hpY_pos hpY_lt hpY hmin_p rfl hmd hrY))
        with ⟨hnoX, hconn⟩
      exact ⟨hnoX, fun j₁ j₂ h1 h2 => border_proj_symPath1_prefix hpY_pos hpY_lt hpY hmin_p rfl
        (hconn ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ h1 h2)⟩⟩

private theorem contractY_blocks2 {mX mY q dstar pY : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hpY_pos : 0 < pY) (hpY_lt : pY < mY) (hpY : SelfOverlap Y pY)
    (hmin_p : ∀ p, 0 < p → p < mY → SelfOverlap Y p → pY ≤ p)
    (hmd : dstar + 2 ≤ mY - pY) (hpd : pY ≤ mY - dstar - 2)
    (hb : Blocks X Y c) :
    Blocks X (fun j : Fin (mY - pY) => Y ⟨j.val, by omega⟩) c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact Or.inl ⟨s, hbx⟩
  · rcases blocks1_exists_star hby with ⟨j, hj⟩; exact absurd hj (hinv.noStarY j)
  · rcases contractX_blocksCross_gen hpY_pos hpY_lt hpY hmd hpd
      (fun y₀ _ hge hlt hw => by
        have huniq := isolated_slot_unique_Y hinv (j := y₀) (by dsimp [posDist]; omega)
          (no_step_outside_dom rfl hmin_p hge hlt)
        rcases hw with ⟨hst, _⟩ | ⟨hcol, _⟩
        · exact huniq.1 hst
        · rcases hc_mem with rfl | rfl | rfl | rfl
          · exact huniq.2.1 hcol
          · exact huniq.2.2.1 hcol
          · exact huniq.2.2.2.1 hcol
          · exact huniq.2.2.2.2.1 hcol)
      (blocksCross_swap hbc) with ⟨d', hd'⟩
    exact Or.inr (Or.inr ⟨-d', blocksCross_swap hd'⟩)

/-! ### Part 4: Isolated Interior Base Cases and Strong-Induction `split_shell_at_most_three` -/

private theorem split_vis_isolated_X_fwd {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hminX : HasMinTargetDist1 X dstar)
    (hnoStarY : ∀ j : Fin mY, Y j ≠ .target)
    (hstar_uniq : ∀ i : Fin mX, X i = .target → i = ⟨dstar, by omega⟩)
    (huniq :
      X ⟨dstar + 1, by omega⟩ ≠ .target ∧
      X ⟨dstar + 1, by omega⟩ ≠ .col c₀ ∧ X ⟨dstar + 1, by omega⟩ ≠ .col c₁ ∧
      X ⟨dstar + 1, by omega⟩ ≠ .col c₂ ∧ X ⟨dstar + 1, by omega⟩ ≠ .col c₃ ∧
      (∀ j : Fin mY, Y j ≠ X ⟨dstar + 1, by omega⟩) ∧
      (∀ i' : Fin mX, X i' = X ⟨dstar + 1, by omega⟩ → i' = ⟨dstar + 1, by omega⟩))
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁) (hb2 : Blocks X Y c₂) : False := by
  let xIsol : Fin mX := ⟨dstar + 1, by omega⟩
  have hnot_col : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂) → X xIsol ≠ .col c := by
    intro c hcm; rcases hcm with rfl | rfl | rfl
    · exact huniq.2.1
    · exact huniq.2.2.1
    · exact huniq.2.2.2.1
  have hshift_eq_X : ∀ {c : Fin q} {s : Nat},
      (c = c₀ ∨ c = c₁ ∨ c = c₂) → SelfBlocks X c s → s = mX - 1 - dstar := by
    intro c s hcm hbx
    rcases hbx.2.2.2 with ⟨j, hj, ⟨hst, _⟩ | ⟨_, hst⟩⟩
    · have hj_eq : j = dstar := congrArg Fin.val (hstar_uniq ⟨j, by omega⟩ hst)
      have hs_le := blocks1_le_sub_dstar hbx hminX.2
      have hnot_gt : ¬ (s < mX - 1 - dstar) := fun hslt => by
        rcases blocks1_pair_rel hbx (j := dstar + 1) (by omega) with heq | ⟨hst', _⟩ | ⟨hcol', _⟩
        · have hv := congrArg Fin.val (huniq.2.2.2.2.2.2 ⟨dstar + 1 + s, by omega⟩ heq.symm)
          have := hbx.1; dsimp at hv; omega
        · exact huniq.1 hst'
        · exact hnot_col hcm hcol'
      omega
    · have hj_eq : j + s = dstar := congrArg Fin.val (hstar_uniq ⟨j + s, hj⟩ hst)
      have hjs_ge := hbx.1
      have hnot_gt : ¬ (s < mX - 1 - dstar) := fun hslt => by
        have hrel := blocks1_pair_rel hbx (j := dstar + 1 - s) (by omega)
        rw [show (⟨dstar + 1 - s + s, by omega⟩ : Fin mX) = xIsol from Fin.ext (by dsimp [xIsol]; omega)] at hrel
        rcases hrel with heq | ⟨_, hcol'⟩ | ⟨_, hst'⟩
        · have hv := congrArg Fin.val (huniq.2.2.2.2.2.2 ⟨dstar + 1 - s, by omega⟩ heq)
          dsimp [xIsol] at hv; omega
        · exact hnot_col hcm hcol'
        · exact huniq.1 hst'
      omega
  have hdelta_eq : ∀ {c : Fin q} {delta : Int},
      (c = c₀ ∨ c = c₁ ∨ c = c₂) → CrossBlocks X Y c delta →
      delta = (dstar : Int) + 1 - (mY : Int) := by
    intro c delta hcm hbc
    rcases hbc.2 with ⟨x, hx, y, hy, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
    · have hx_eq : x = dstar := congrArg Fin.val (hstar_uniq ⟨x, hx⟩ hst)
      have hy_end : y = mY - 1 := Classical.byContradiction fun hylt => by
        rcases (hbc.1 (dstar + 1) (by omega) (y + 1) (by omega) (by omega)).2.2 with
            heq | ⟨hst', _⟩ | ⟨hcol', _⟩
        · exact huniq.2.2.2.2.2.1 ⟨y + 1, by omega⟩ heq.symm
        · exact huniq.1 hst'
        · exact hnot_col hcm hcol'
      omega
    · exact absurd hst (hnoStarY ⟨y, hy⟩)
  have hb_col_cases : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂) → Blocks X Y c →
      SelfBlocks X c (mX - 1 - dstar) ∨ CrossBlocks X Y c ((dstar : Int) + 1 - (mY : Int)) := by
    intro c hcm hb
    rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
    · exact Or.inl (hshift_eq_X hcm hbx ▸ hbx)
    · rcases blocks1_exists_star hby with ⟨j, hj⟩; exact absurd hj (hnoStarY j)
    · exact Or.inr (hdelta_eq hcm hbc ▸ hbc)
  rcases hb_col_cases (Or.inl rfl) hb0 with h0X | h0C <;>
    rcases hb_col_cases (Or.inr (Or.inl rfl)) hb1 with h1X | h1C <;>
    rcases hb_col_cases (Or.inr (Or.inr rfl)) hb2 with h2X | h2C
  · exact h01 (blocks1_same_shift_eq_col h0X h1X)
  · exact h01 (blocks1_same_shift_eq_col h0X h1X)
  · exact h02 (blocks1_same_shift_eq_col h0X h2X)
  · exact h12 (blocksCross_same_eq_col h1C h2C)
  · exact h12 (blocks1_same_shift_eq_col h1X h2X)
  · exact h02 (blocksCross_same_eq_col h0C h2C)
  · exact h01 (blocksCross_same_eq_col h0C h1C)
  · exact h01 (blocksCross_same_eq_col h0C h1C)

private theorem split_vis_isolated_X {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hnoF : ¬ ∃ p, 0 < p ∧ p < mX - dstar - 1 ∧ SelfOverlap X p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁) (hb2 : Blocks X Y c₂) : False := by
  have hdeg_all : ∀ p, 0 < p → SelfOverlap X p → mX - dstar - 1 ≤ p :=
    fun p hp0 hfm => Classical.byContradiction fun hlt => hnoF ⟨p, hp0, by omega, hfm⟩
  rcases hinv.minX.1 with ⟨i_st, hi_st, hi_d⟩
  have hstar_deg : ∀ p, 0 < p → SelfOverlap X p → ¬ (i_st.val + p < mX) ∧ ¬ (p ≤ i_st.val) := by
    intro p hp0 hfm
    have hp_ge := hdeg_all p hp0 hfm
    have hcases : i_st.val = dstar ∨ i_st.val = mX - 1 - dstar := by dsimp [posDist] at hi_d; omega
    rcases hcases with hiL | hiR
    · refine ⟨fun hdp => ?_, by omega⟩
      have hfm' := hfm i_st.val hdp; rw [hi_st] at hfm'
      have hd_end := hinv.minX.2 ⟨i_st.val + p, hdp⟩ hfm'.symm; dsimp [posDist] at hd_end; omega
    · refine ⟨by omega, fun hle => ?_⟩
      have hfm' := hfm (i_st.val - p) (by omega)
      rw [show (⟨i_st.val - p + p, by omega⟩ : Fin mX) = i_st from Fin.ext (by dsimp; omega), hi_st] at hfm'
      have hd_end := hinv.minX.2 ⟨i_st.val - p, by omega⟩ hfm'; dsimp [posDist] at hd_end; omega
  have hstar_uniq : ∀ i : Fin mX, X i = .target → i = i_st :=
    fun i hi => symPath1_ne_of_deg0 hstar_deg (hinv.starConnX i_st i hi_st hi)
  have hcases : i_st.val = dstar ∨ i_st.val = mX - 1 - dstar := by dsimp [posDist] at hi_d; omega
  rcases hcases with hiL | hiR
  · have huniq := isolated_slot_unique_X hinv (i := ⟨dstar + 1, by omega⟩)
      (by dsimp [posDist]; omega) (fun p hp0 hfm => by have := hdeg_all p hp0 hfm; dsimp; omega)
    exact split_vis_isolated_X_fwd hd1 hmX hinv.minX hinv.noStarY
      (fun i hi => (hstar_uniq i hi).trans (Fin.ext hiL)) huniq h01 h02 h12 hb0 hb1 hb2
  · have huniq_raw := isolated_slot_unique_X hinv (i := ⟨mX - 1 - (dstar + 1), by omega⟩)
      (by dsimp [posDist]; omega) (fun p hp0 hfm => by have := hdeg_all p hp0 hfm; dsimp; omega)
    exact split_vis_isolated_X_fwd hd1 hmX hinv.minX.rev (fun j hj => hinv.noStarY _ hj)
      (fun i hi => by
        have hv := congrArg Fin.val (hstar_uniq ⟨mX - 1 - i.val, by omega⟩ hi)
        exact Fin.ext (by dsimp at hv ⊢; omega))
      ⟨huniq_raw.1, huniq_raw.2.1, huniq_raw.2.2.1, huniq_raw.2.2.2.1, huniq_raw.2.2.2.2.1,
       fun j hj => huniq_raw.2.2.2.2.2.1 _ hj,
       fun i' hi' => by
         have hv := congrArg Fin.val (huniq_raw.2.2.2.2.2.2 ⟨mX - 1 - i'.val, by omega⟩ hi')
         exact Fin.ext (by dsimp at hv ⊢; omega)⟩
      h01 h02 h12 (blocks2_reverse hb0) (blocks2_reverse hb1) (blocks2_reverse hb2)

private theorem ccenter_X_single_star {mX q dstar : Nat} {X : MaskedWord mX q}
    (hd1 : 1 ≤ dstar) (hmin : HasMinTargetDist1 X dstar) (hmX : mX ≤ 2 * dstar + 2)
    (hconn : ∀ i₁ i₂ : Fin mX, X i₁ = .target → X i₂ = .target → TargetConn1 X i₁ i₂)
    {i₁ i₂ : Fin mX} (hi₁ : X i₁ = .target) (hi₂ : X i₂ = .target) : i₁ = i₂ := by
  have hdeg : ∀ p, 0 < p → SelfOverlap X p → ¬ (i₁.val + p < mX) ∧ ¬ (p ≤ i₁.val) := by
    intro p hp0 hfm
    have hdi := hmin.2 i₁ hi₁; dsimp [posDist] at hdi
    constructor
    · intro hadd
      have hfm' := hfm i₁.val hadd; rw [hi₁] at hfm'
      have hd2 := hmin.2 ⟨i₁.val + p, hadd⟩ hfm'.symm; dsimp [posDist] at hd2
      have hp1 : p = 1 := by omega
      subst hp1
      have hfmL := hfm (dstar - 1) (by omega)
      rw [show (⟨dstar - 1 + 1, by omega⟩ : Fin mX) = i₁ from Fin.ext (by dsimp; omega), hi₁] at hfmL
      have hd3 := hmin.2 ⟨dstar - 1, by omega⟩ hfmL; dsimp [posDist] at hd3; omega
    · intro hsub
      have hfm' := hfm (i₁.val - p) (by omega)
      rw [show (⟨i₁.val - p + p, by omega⟩ : Fin mX) = i₁ from Fin.ext (by dsimp; omega), hi₁] at hfm'
      have hd2 := hmin.2 ⟨i₁.val - p, by omega⟩ hfm'; dsimp [posDist] at hd2
      have hp1 : p = 1 := by omega
      subst hp1
      have hfmR := hfm i₁.val (by omega); rw [hi₁] at hfmR
      have hd3 := hmin.2 ⟨i₁.val + 1, by omega⟩ hfmR.symm; dsimp [posDist] at hd3; omega
  exact (symPath1_ne_of_deg0 hdeg (hconn i₁ i₂ hi₁ hi₂)).symm

private theorem split_vis_isolated_Y {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1 : 1 ≤ dstar) (hmX : mX ≤ 2 * dstar + 2) (hmY : 2 * dstar + 3 ≤ mY)
    (hnoF : ¬ ∃ p, 0 < p ∧ p < mY - dstar - 1 ∧ SelfOverlap Y p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have hdegY_all : ∀ p, 0 < p → SelfOverlap Y p → mY - dstar - 1 ≤ p :=
    fun p hp0 hfm => Classical.byContradiction fun hlt => hnoF ⟨p, hp0, by omega, hfm⟩
  let Y_q : MaskedWord mY q := fun j => if dstar < posDist mY j then .hole else Y j
  have hmin2 : HasMinTargetDist X Y_q dstar :=
    ⟨let ⟨i, hi_st, hi_d⟩ := hinv.minX.1; ⟨.inl i, hi_st, hi_d⟩,
     fun u hu => match u with
       | .inl i => hinv.minX.2 i hu
       | .inr j => by
         dsimp [pairAt, Y_q] at hu
         split at hu
         · cases hu
         · exact absurd hu (hinv.noStarY j)⟩
  rcases hinv.minX.1 with ⟨i_st, hi_st, _⟩
  have huniq_star : ∀ u : PairPos mX mY, pairAt X Y_q u = .target → u = .inl i_st := fun u hu =>
    match u with
    | .inl i => congrArg Sum.inl (ccenter_X_single_star hd1 hinv.minX hmX hinv.starConnX hu hi_st)
    | .inr j => by
      dsimp [pairAt, Y_q] at hu
      split at hu
      · cases hu
      · exact absurd hu (hinv.noStarY j)
  have houter : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y_q u = .hole := fun u hgt =>
    match u with
    | .inl i => by dsimp [pairPosDist, posDist] at hgt; omega
    | .inr j => by dsimp [pairPosDist] at hgt; dsimp [pairAt, Y_q]; simp [hgt]
  have hblk_to_Yq : ∀ {c : Fin q},
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks X Y c → Blocks X Y_q c := by
    intro c hcm hb
    rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
    · exact Or.inl ⟨s, hbx⟩
    · rcases blocks1_exists_star hby with ⟨j, hj⟩; exact absurd hj (hinv.noStarY j)
    · have hy_not_gt : ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
          (x : Int) - delta = (y : Int) → ¬ (dstar < posDist mY ⟨y, hy⟩) := by
        intro x hx y hy hrel hgt
        have huq := isolated_slot_unique_Y hinv hgt
          (fun p hp0 hfm => by have := hdegY_all p hp0 hfm; dsimp [posDist] at hgt; dsimp; constructor <;> omega)
        rcases (hbc.1 x hx y hy hrel).2.2 with heq | ⟨_, hcol⟩ | ⟨_, hst⟩
        · exact huq.2.2.2.2.2.1 ⟨x, hx⟩ heq
        · rcases hcm with rfl | rfl | rfl | rfl
          · exact huq.2.1 hcol
          · exact huq.2.2.1 hcol
          · exact huq.2.2.2.1 hcol
          · exact huq.2.2.2.2.1 hcol
        · exact huq.1 hst
      refine Or.inr (Or.inr ⟨delta,
        fun x hx y hy hrel => by
          dsimp [Y_q]; simp only [hy_not_gt x hx y hy hrel, ↓reduceIte]
          exact hbc.1 x hx y hy hrel,
        let ⟨x, hx, y, hy, hrel, hw⟩ := hbc.2
        ⟨x, hx, y, hy, hrel, by
          dsimp [Y_q]; simp only [hy_not_gt x hx y hy hrel, ↓reduceIte]; exact hw⟩⟩)
  exact two_word_1h_at_most_three hmin2 (.inl i_st) huniq_star houter
    h01 h02 h03 h12 h13 h23
    (hblk_to_Yq (Or.inl rfl) hb0) (hblk_to_Yq (Or.inr (Or.inl rfl)) hb1)
    (hblk_to_Yq (Or.inr (Or.inr (Or.inl rfl))) hb2) (hblk_to_Yq (Or.inr (Or.inr (Or.inr rfl))) hb3)

private theorem split_vis_at_most_three_aux :
    ∀ (n mX mY q dstar : Nat) (X : MaskedWord mX q) (Y : MaskedWord mY q) {c₀ c₁ c₂ c₃ : Fin q},
      mX + mY ≤ n → 1 ≤ dstar → SplitShellInv X Y dstar c₀ c₁ c₂ c₃ →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      Blocks X Y c₀ → Blocks X Y c₁ → Blocks X Y c₂ → Blocks X Y c₃ → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro mX mY q dstar X Y c₀ c₁ c₂ c₃ hsum hd1 hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    by_cases hmX_le : mX ≤ 2 * dstar + 2
    · by_cases hmY_le : mY ≤ 2 * dstar + 2
      · have hmin2 : HasMinTargetDist X Y dstar :=
          ⟨let ⟨i, hi_st, hi_d⟩ := hinv.minX.1; ⟨.inl i, hi_st, hi_d⟩,
           fun u hu => match u with
             | .inl i => hinv.minX.2 i hu
             | .inr j => absurd hu (hinv.noStarY j)⟩
        have hvis : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole → ShellReach2 X Y dstar u :=
          fun u hnq => ShellReach2.shell u hnq (by cases u <;> (dsimp [pairPosDist, posDist]; omega))
        have hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target →
            TargetConn X Y u v := fun u v hu hv =>
          match u, v with
          | .inl i₁, .inl i₂ => starConn1_to_starConn Y (hinv.starConnX i₁ i₂ hu hv)
          | .inl _, .inr j => absurd hv (hinv.noStarY j)
          | .inr j, _ => absurd hu (hinv.noStarY j)
        exact two_word_ccenter_at_most_three hmin2 hmX_le hmY_le hvis hsconn
          h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
      · by_cases hexY : ∃ p, 0 < p ∧ p < mY - dstar - 1 ∧ SelfOverlap Y p
        · rcases fullMatch1_min_exists (let ⟨p, h1, h2, h3⟩ := hexY; ⟨p, h1, by omega, h3⟩) with
            ⟨pY, hpY_pos, hpY_lt, hpY, hmin_p⟩
          have hpY_bound : pY < mY - dstar - 1 := by
            rcases hexY with ⟨p, h1, h2, h3⟩; have := hmin_p p h1 (by omega) h3; omega
          have hmdY : dstar + 2 ≤ mY - pY := by omega
          have hpdY : pY ≤ mY - dstar - 2 := by omega
          exact ih (mX + (mY - pY)) (by omega) mX (mY - pY) q dstar X _ (by omega) hd1
            (contractY_splitVisInv hinv hpY_pos hpY_lt hpY hmin_p hmdY)
            h01 h02 h03 h12 h13 h23
            (contractY_blocks2 hinv (Or.inl rfl) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb0)
            (contractY_blocks2 hinv (Or.inr (Or.inl rfl)) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb1)
            (contractY_blocks2 hinv (Or.inr (Or.inr (Or.inl rfl))) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb2)
            (contractY_blocks2 hinv (Or.inr (Or.inr (Or.inr rfl))) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb3)
        · exact split_vis_isolated_Y hinv hd1 hmX_le (by omega) hexY
            h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · by_cases hexX : ∃ p, 0 < p ∧ p < mX - dstar - 1 ∧ SelfOverlap X p
      · rcases fullMatch1_min_exists (let ⟨p, h1, h2, h3⟩ := hexX; ⟨p, h1, by omega, h3⟩) with
          ⟨p₀, hp₀_pos, hp₀_lt, hp₀, hmin_p⟩
        have hp₀_bound : p₀ < mX - dstar - 1 := by
          rcases hexX with ⟨p, h1, h2, h3⟩; have := hmin_p p h1 (by omega) h3; omega
        have hmdX : 2 * dstar + 1 ≤ mX - p₀ := min_period_len_ge hinv.minX hp₀_bound hp₀
        have hmdX' : dstar + 2 ≤ mX - p₀ := by omega
        have hpdX : p₀ ≤ mX - dstar - 2 := by omega
        exact ih ((mX - p₀) + mY) (by omega) (mX - p₀) mY q dstar _ Y (by omega) hd1
          (contractX_splitVisInv hinv hp₀_pos hp₀_lt hp₀ hmin_p hmdX hpdX)
          h01 h02 h03 h12 h13 h23
          (contractX_blocks2 hinv (Or.inl rfl) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb0)
          (contractX_blocks2 hinv (Or.inr (Or.inl rfl)) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb1)
          (contractX_blocks2 hinv (Or.inr (Or.inr (Or.inl rfl))) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb2)
          (contractX_blocks2 hinv (Or.inr (Or.inr (Or.inr rfl))) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb3)
      · exact split_vis_isolated_X hinv hd1 (by omega) hexX h01 h02 h12 hb0 hb1 hb2

/-- General split-word shell ceiling for arbitrary `(mX, mY)` and `1 ≤ dstar`. -/
theorem split_shell_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar)
    (hinv : SplitShellInv X Y dstar c₀ c₁ c₂ c₃)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False :=
  split_vis_at_most_three_aux (mX + mY) mX mY q dstar X Y (Nat.le_refl _) hd1 hinv
    h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3

/-! ### Part 5: Elimination of Narrow/Absent Cross-`F` in `EqLenBlockedBoundAt` -/

private theorem no_wide_cross_endpoints_in_shell {m dstar : Nat} {delta : Int}
    (hnowide : overlapWidth m m delta ≤ dstar + 1)
    {i j : Fin m} (hrel : (i.val : Int) - delta = (j.val : Int)) :
    posDist m i ≤ dstar ∧ posDist m j ≤ dstar := by
  dsimp [overlapWidth] at hnowide; dsimp [posDist]; omega

private theorem no_wide_cross_not_both_star {m q dstar : Nat}
    {X Y : MaskedWord m q} (hd1 : 1 ≤ dstar) (hmin : HasMinTargetDist X Y dstar)
    (hnowide : ∀ delta : Int, CrossOverlap X Y delta → overlapWidth m m delta ≤ dstar + 1)
    {delta : Int} (hfc : CrossOverlap X Y delta)
    {i j : Fin m} (hrel : (i.val : Int) - delta = (j.val : Int)) :
    ¬ (X i = .target ∧ Y j = .target) := by
  rintro ⟨hXi, hYj⟩
  have hd_i := hmin.2 (.inl i) hXi; have hd_j := hmin.2 (.inr j) hYj
  have hcw := hnowide delta hfc
  dsimp [overlapWidth] at hcw; dsimp [pairPosDist, posDist] at hd_i hd_j; omega

private theorem reach1_step_of_same {m q dstar p : Nat} {W : MaskedWord m q}
    {a b : Fin m} (hp0 : 0 < p) (hfm : SelfOverlap W p) (h : b.val = a.val + p) :
    (ShellReach1 W dstar a → W b ≠ .hole → ShellReach1 W dstar b) ∧
    (ShellReach1 W dstar b → W a ≠ .hole → ShellReach1 W dstar a) :=
  ⟨fun hr hnq => by
     have hidx : (⟨a.val + p, by omega⟩ : Fin m) = b := Fin.ext h.symm
     have hs := ShellReach1.stepRight a p hp0 hfm (by omega) hr (by rwa [hidx])
     rwa [hidx] at hs,
   fun hr hnq => by
     have hidx : (⟨b.val - p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
     have hs := ShellReach1.stepLeft b p hp0 hfm (by omega) hr (by rwa [hidx])
     rwa [hidx] at hs⟩

private theorem reach2_to_reach1_of_no_wide_cross {m q dstar : Nat}
    {X Y : MaskedWord m q}
    (hnowide : ∀ delta : Int, CrossOverlap X Y delta → overlapWidth m m delta ≤ dstar + 1)
    {u : PairPos m m} (hr : ShellReach2 X Y dstar u) :
    (∀ i : Fin m, u = .inl i → ShellReach1 X dstar i) ∧
    (∀ j : Fin m, u = .inr j → ShellReach1 Y dstar j) := by
  induction hr with
  | shell a hnq hle =>
    exact ⟨fun i hi => by subst hi; exact ShellReach1.shell i hnq hle,
           fun j hj => by subst hj; exact ShellReach1.shell j hnq hle⟩
  | step a b _ hedge hbnq ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨fun i heq => by cases heq; exact (reach1_step_of_same hp0 hfm hi).1 (ih.1 i₁ rfl) hbnq,
             fun _ h => nomatch h⟩
    · exact ⟨fun i heq => by cases heq; exact (reach1_step_of_same hp0 hfm hi).2 (ih.1 i₂ rfl) hbnq,
             fun _ h => nomatch h⟩
    · exact ⟨fun _ h => (nomatch h),
             fun j heq => by cases heq; exact (reach1_step_of_same hp0 hfm hj).1 (ih.2 j₁ rfl) hbnq⟩
    · exact ⟨fun _ h => (nomatch h),
             fun j heq => by cases heq; exact (reach1_step_of_same hp0 hfm hj).2 (ih.2 j₂ rfl) hbnq⟩
    · exact ⟨fun _ h => (nomatch h),
             fun j' heq => by cases heq; exact ShellReach1.shell j hbnq (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).2⟩
    · exact ⟨fun i' heq => by cases heq; exact ShellReach1.shell i hbnq (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).1,
             fun _ h => nomatch h⟩

private theorem symPath1_step_of_fullMatchEdge_inl {m q : Nat} {X Y : MaskedWord m q}
    {sym : MaskedSym q} {i₀ i₁ : Fin m} {b : PairPos m q}
    {w : PairPos m m} (hp : SameSymPath X sym i₀ i₁)
    (hedge : OverlapEdge X Y (.inl i₁) w) (hw : pairAt X Y w = sym) :
    (∃ i₂ : Fin m, w = .inl i₂ ∧ SameSymPath X sym i₀ i₂) ∨
    (∃ (j : Fin m) (delta : Int), w = .inr j ∧ CrossOverlap X Y delta ∧
      (i₁.val : Int) - delta = (j.val : Int)) := by
  let _ := b
  rcases hedge with ⟨ia, ib, p, hp0, hfm, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · cases h1; subst h2
    have hidx : (⟨i₁.val + p, by omega⟩ : Fin m) = ib := Fin.ext hi.symm
    exact Or.inl ⟨ib, rfl, by
      have hs := SameSymPath.stepRight p hp0 hfm (by omega) hp (by rwa [hidx]); rwa [hidx] at hs⟩
  · cases h1; subst h2
    have hidx : (⟨i₁.val - p, by omega⟩ : Fin m) = ia := Fin.ext (by dsimp; omega)
    exact Or.inl ⟨ia, rfl, by
      have hs := SameSymPath.stepLeft p hp0 hfm (by omega) hp (by rwa [hidx]); rwa [hidx] at hs⟩
  · cases h1
  · cases h1
  · cases h1; subst h2
    exact Or.inr ⟨ja, delta, rfl, hfc, hrel⟩
  · cases h1

private theorem starConn_to_X_of_no_wide_cross {m q dstar : Nat}
    {X Y : MaskedWord m q} (hd1 : 1 ≤ dstar) (hmin : HasMinTargetDist X Y dstar)
    (hnowide : ∀ delta : Int, CrossOverlap X Y delta → overlapWidth m m delta ≤ dstar + 1)
    {i₀ : Fin m} {w : PairPos m m} (hc : TargetConn X Y (.inl i₀) w) :
    ∃ i : Fin m, w = .inl i ∧ TargetConn1 X i₀ i := by
  induction hc with
  | refl hu => exact ⟨i₀, rfl, SameSymPath.refl hu⟩
  | @step _ _ _ hedge hwc ih =>
    rcases ih with ⟨i₁, rfl, hp⟩
    rcases symPath1_step_of_fullMatchEdge_inl (b := .inl i₁) hp hedge hwc with
        ⟨i₂, heq, hp'⟩ | ⟨ja, delta, heq, hfc, hrel⟩
    · exact ⟨i₂, heq, hp'⟩
    · subst heq
      exact absurd ⟨symPath1_dst_eq hp, hwc⟩ (no_wide_cross_not_both_star hd1 hmin hnowide hfc hrel)

private theorem colorConn_unreached_X_of_no_wide_cross {m q dstar : Nat}
    {X Y : MaskedWord m q} {c : Fin q}
    (hnowide : ∀ delta : Int, CrossOverlap X Y delta → overlapWidth m m delta ≤ dstar + 1)
    {i₀ : Fin m} (hnr : ¬ ShellReach1 X dstar i₀) {w : PairPos m m} (hc : ColorConn X Y c (.inl i₀) w) :
    ∃ i : Fin m, w = .inl i ∧ ColorConn1 X c i₀ i := by
  induction hc with
  | refl hu => exact ⟨i₀, rfl, SameSymPath.refl hu⟩
  | @step _ _ _ hedge hwc ih =>
    rcases ih with ⟨i₁, rfl, hp⟩
    rcases symPath1_step_of_fullMatchEdge_inl (b := .inl i₁) hp hedge hwc with
        ⟨i₂, heq, hp'⟩ | ⟨ja, delta, _, hfc, hrel⟩
    · exact ⟨i₂, heq, hp'⟩
    · have hsh := (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).1
      have hria : ShellReach1 X dstar i₁ := ShellReach1.shell i₁ (by rw [symPath1_dst_eq hp]; intro h; cases h) hsh
      exact absurd (reach1_of_symPath1 hria (by intro h; cases h) (symPath1_symm hp)) hnr

private theorem no_wide_cross_swap {m q dstar : Nat} {X Y : MaskedWord m q}
    (hnowide : ∀ delta : Int, CrossOverlap X Y delta → overlapWidth m m delta ≤ dstar + 1) :
    ∀ delta : Int, CrossOverlap Y X delta → overlapWidth m m delta ≤ dstar + 1 :=
  fun delta hfc => by rw [← overlapWidth_swap m m delta]; exact hnowide (-delta) hfc.swap

private theorem build_splitVisInv_of_S_in_X {m q dstar : Nat} {X Y : MaskedWord m q}
    (hd1 : 1 ≤ dstar) (hmin : HasMinTargetDist X Y dstar)
    (hnoY : ∀ j : Fin m, Y j ≠ .target)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (hreach : ∀ u : PairPos m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hnowide : ∀ delta : Int, CrossOverlap X Y delta → overlapWidth m m delta ≤ dstar + 1) :
    SplitShellInv X Y dstar c₀ c₁ c₂ c₃ := by
  have unreach_X : ∀ {A B : MaskedWord m q},
      (∀ delta : Int, CrossOverlap A B delta → overlapWidth m m delta ≤ dstar + 1) →
      ∀ {c : Fin q},
        (∀ u v : PairPos m m, pairAt A B u = .col c → pairAt A B v = .col c → ColorConn A B c u v) →
        ∀ i : Fin m, A i = .col c → ¬ ShellReach1 A dstar i →
          (∀ j : Fin m, B j ≠ .col c) ∧
          (∀ i₁ i₂ : Fin m, A i₁ = .col c → A i₂ = .col c → ColorConn1 A c i₁ i₂) := by
    intro A B hnw c hcc i hi hnr
    refine ⟨fun j hj => by
        rcases colorConn_unreached_X_of_no_wide_cross hnw hnr (hcc (.inl i) (.inr j) hi hj) with ⟨_, h, _⟩
        exact (nomatch h),
      fun i₁ i₂ h1 h2 => by
        rcases colorConn_unreached_X_of_no_wide_cross hnw hnr (hcc (.inl i) (.inl i₁) hi h1) with ⟨_, h1', hc1⟩
        cases h1'
        rcases colorConn_unreached_X_of_no_wide_cross hnw hnr (hcc (.inl i) (.inl i₂) hi h2) with ⟨_, h2', hc2⟩
        cases h2'
        exact symPath1_trans (symPath1_symm hc1) hc2⟩
  refine ⟨⟨let ⟨v, hvst, hvd⟩ := hmin.1
            match v with | .inl i => ⟨i, hvst, hvd⟩ | .inr j => absurd hvst (hnoY j),
           fun i hi => hmin.2 (.inl i) hi⟩,
    hnoY, hnq,
    fun i₁ i₂ h1 h2 => by
      rcases starConn_to_X_of_no_wide_cross hd1 hmin hnowide (hsconn (.inl i₁) (.inl i₂) h1 h2) with
        ⟨_, heq, hc⟩
      cases heq; exact hc,
    fun i hi => (reach2_to_reach1_of_no_wide_cross hnowide (hreach (.inl i) hi)).1 i rfl,
    fun j hj => (reach2_to_reach1_of_no_wide_cross hnowide (hreach (.inr j) hj)).2 j rfl,
    fun c hn0 hn1 hn2 hn3 => unreach_X hnowide (hcolconn c hn0 hn1 hn2 hn3),
    fun c hn0 hn1 hn2 hn3 => unreach_X (no_wide_cross_swap hnowide)
      (fun u v hu hv => by
        have hc := (hcolconn c hn0 hn1 hn2 hn3 u.swap v.swap
          (by rw [pairAt_swap Y X]; exact hu) (by rw [pairAt_swap Y X]; exact hv)).swap
        rwa [u.swap_invol, v.swap_invol] at hc)⟩

/-- **No-Wide-Cross-`F` Ceiling**:
    Under the hypotheses of `EqLenBlockedBoundAt m dstar` (or without even requiring `2*d* + 3 ≤ m`),
    if every cross-word full-match shift `CrossOverlap X Y delta` has overlap width `≤ d* + 1`,
    then at most `3` distinct colours admit blocking shifts. -/
theorem no_wide_cross_at_most_three {m q dstar : Nat} {X Y : MaskedWord m q}
    (hd1 : 1 ≤ dstar)
    (hmin : HasMinTargetDist X Y dstar)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : PairPos m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hnowide : ∀ delta : Int, CrossOverlap X Y delta → overlapWidth m m delta ≤ dstar + 1)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  by_cases hnoY : ∀ j : Fin m, Y j ≠ .target
  · exact split_shell_at_most_three hd1
      (build_splitVisInv_of_S_in_X hd1 hmin hnoY hnq hsconn hreach hcolconn hnowide)
      h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
  · have hexY : ∃ j₀ : Fin m, Y j₀ = .target := Classical.byContradiction fun hno => hnoY fun j hj => hno ⟨j, hj⟩
    rcases hexY with ⟨j₀, hj₀⟩
    have hnoX : ∀ i : Fin m, X i ≠ .target := fun i hi => by
      rcases starConn_to_X_of_no_wide_cross hd1 hmin hnowide (hsconn (.inl i) (.inr j₀) hi hj₀) with
        ⟨_, heq, _⟩
      cases heq
    exact split_shell_at_most_three hd1
      (build_splitVisInv_of_S_in_X hd1 hmin.swap hnoX
        (fun u => by rw [← u.swap_invol, pairAt_swap X Y u.swap]; exact hnq u.swap)
        (fun u v hu hv => by
          have hc := (hsconn u.swap v.swap (by rw [pairAt_swap Y X]; exact hu)
            (by rw [pairAt_swap Y X]; exact hv)).swap
          rwa [u.swap_invol, v.swap_invol] at hc)
        (fun u hu => by
          have hr := (hreach u.swap (by simpa only [pairAt_swap Y X] using hu)).swap
          rwa [u.swap_invol] at hr)
        (fun c hn0 hn1 hn2 hn3 u v hu hv => by
          have hc := (hcolconn c hn0 hn1 hn2 hn3 u.swap v.swap
            (by rw [pairAt_swap Y X]; exact hu) (by rw [pairAt_swap Y X]; exact hv)).swap
          rwa [u.swap_invol, v.swap_invol] at hc)
        (no_wide_cross_swap hnowide))
      h01 h02 h03 h12 h13 h23
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)

/-- Contrapositive structural theorem for the equal-length blocked-colour bound:
    any hypothetical counterexample to `EqLenBlockedBoundAt m dstar` must contain a
    cross-word full-match shift `CrossOverlap X Y delta` of overlap width `≥ d* + 2`
    (equivalently `1 ≤ delta.natAbs ∧ delta.natAbs ≤ m - d* - 2`). -/
theorem exists_wide_cross_of_bound {m q dstar : Nat} {X Y : MaskedWord m q}
    (hd1 : 1 ≤ dstar)
    (_hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinTargetDist X Y dstar)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : PairPos m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) :
    ∃ delta : Int, CrossOverlap X Y delta ∧ dstar + 2 ≤ overlapWidth m m delta :=
  Classical.byContradiction fun hno =>
    no_wide_cross_at_most_three hd1 hmin hnq hsconn h01 h02 h03 h12 h13 h23
      hreach hcolconn
      (fun delta hfc => Classical.byContradiction fun hgt =>
        hno ⟨delta, hfc, by omega⟩)
      hb0 hb1 hb2 hb3

end WordOverlapProofs.Pair
