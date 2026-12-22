/-
  Purpose:
    Foundations, symmetries, single-word closure, and the multi-target trigger
    classification for the arbitrary-length two-sided blocked-colour reduction.

  Main exports:
    `TwoSidedInv`, `twoSidedInv_swap`, `twoSidedInv_reverse`,
    `one_word_four_blocks_false`, `MultiTarget`, `TwoSided11Pair`,
    `not_multiTarget_to_11Pair`, `TargetSelfShiftX`, `TargetSelfShiftY`,
    `TargetCrossShift`, `HitsGap`, `SameRegion`, `SelfPeriodPrefixTrigger`,
    `EmbeddedCrossTrigger`, `StraddlingCrossTrigger`, `DoubleShiftTrigger`,
    `SimultaneousPeriodTrigger`, `AnyMultiTargetTrigger`,
    `targetCrossShift_reverse`, `targetCrossShift_reverse_iff`,
    `targetCrossShift_swap`, `selfOverlap_mul_eq`, `selfOverlap_prefix_decomp`,
    `multi_target_trigger`.

  Key idea:
    Package the arbitrary-length two-sided invariants under swap and reversal,
    close single-word configurations with four distinct self-blocked colours via
    prefix contraction, and classify every multi-target pair (`|S| ≥ 3`,
    `mY ≤ mX`) up to simultaneous reversal into six contraction triggers.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.OverlapBounds
import WordOverlapProofs.Pair.SelfPush
import WordOverlapProofs.Pair.ShellClosure
import WordOverlapProofs.Pair.BorderProj
import WordOverlapProofs.Pair.BlocksTransfer

namespace WordOverlapProofs.Pair

/-! ### Part 1: `TwoSidedInv` and Symmetries (Swap and Simultaneous Reverse) -/

/-- Arbitrary-length two-sided blocked-colour bound invariant (without `ColorConn`). -/
structure TwoSidedInv {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat)
    (D : Distinct4 q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 1 ≤ mX
  hmY : 2 * dstar + 1 ≤ mY
  hne_sq : ∀ _ : mX = mY, (fun i : Fin mY => X ⟨i.val, by omega⟩) ≠ Y
  hmin : HasMinTargetDist X Y dstar
  hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole
  hstarX : ∃ i : Fin mX, X i = .target
  hstarY : ∃ j : Fin mY, Y j = .target
  hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v
  hreach : ∀ u : PairPos mX mY, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u
  hblk : Blocked4 X Y D

section TwoSidedInvSymmetry

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {D : Distinct4 q}

/-- Word-swap symmetry of `TwoSidedInv`. -/
theorem twoSidedInv_swap (hinv : TwoSidedInv X Y dstar D) :
    TwoSidedInv Y X dstar D where
  hd1 := hinv.hd1
  hmX := hinv.hmY
  hmY := hinv.hmX
  hne_sq heq := fun hYX => hinv.hne_sq heq.symm (funext fun i => (congrFun hYX ⟨i.val, by omega⟩).symm)
  hmin := HasMinTargetDist.swap hinv.hmin
  hnq u := by rw [← PairPos.swap_invol u, pairAt_swap]; exact hinv.hnq u.swap
  hstarX := hinv.hstarY
  hstarY := hinv.hstarX
  hsconn u v hu hv := by
    rw [← PairPos.swap_invol u, ← PairPos.swap_invol v]
    rw [← PairPos.swap_invol u, pairAt_swap] at hu
    rw [← PairPos.swap_invol v, pairAt_swap] at hv
    exact (hinv.hsconn u.swap v.swap hu hv).swap
  hreach u hu := by
    rw [← PairPos.swap_invol u]
    rw [← PairPos.swap_invol u, pairAt_swap] at hu
    exact (hinv.hreach u.swap hu).swap
  hblk := hinv.hblk.swap

/-- Simultaneous word-reversal symmetry of `TwoSidedInv`. -/
theorem twoSidedInv_reverse (hinv : TwoSidedInv X Y dstar D) :
    TwoSidedInv X.reverse Y.reverse dstar D where
  hd1 := hinv.hd1
  hmX := hinv.hmX
  hmY := hinv.hmY
  hne_sq heq := fun hrev => by
    subst heq; apply hinv.hne_sq rfl; funext i
    have h1 := congrFun hrev ⟨mX - 1 - i.val, by omega⟩
    dsimp [MaskedWord.reverse] at h1
    rwa [(Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i)] at h1
  hmin := HasMinTargetDist.rev hinv.hmin
  hnq u := by rw [← PairPos.rev_invol u, pairAt_rev]; exact hinv.hnq u.rev
  hstarX := by
    rcases hinv.hstarX with ⟨i, hi⟩
    refine ⟨⟨mX - 1 - i.val, by omega⟩, ?_⟩
    dsimp [MaskedWord.reverse]
    rwa [(Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i)]
  hstarY := by
    rcases hinv.hstarY with ⟨j, hj⟩
    refine ⟨⟨mY - 1 - j.val, by omega⟩, ?_⟩
    dsimp [MaskedWord.reverse]
    rwa [(Fin.ext (by dsimp; omega) : (⟨mY - 1 - (mY - 1 - j.val), by omega⟩ : Fin mY) = j)]
  hsconn u v hu hv := by
    rw [← PairPos.rev_invol u, ← PairPos.rev_invol v]
    rw [← PairPos.rev_invol u, pairAt_rev] at hu
    rw [← PairPos.rev_invol v, pairAt_rev] at hv
    exact (hinv.hsconn u.rev v.rev hu hv).rev
  hreach u hu := by
    rw [← PairPos.rev_invol u]
    rw [← PairPos.rev_invol u, pairAt_rev] at hu
    exact (hinv.hreach u.rev hu).rev
  hblk := hinv.hblk.rev

end TwoSidedInvSymmetry

/-! ### Part 2: Same-Word Landing Closure (`one_word_four_blocks_false`) -/

private theorem selfBlocks_not_star_eq {m q : Nat} {W : MaskedWord m q} {c : Fin q} {s : Nat}
    (hb : SelfBlocks W c s) {j : Nat} (hj : j + s < m)
    (hn1 : W ⟨j, by omega⟩ ≠ .target) (hn2 : W ⟨j + s, hj⟩ ≠ .target) :
    W ⟨j, by omega⟩ = W ⟨j + s, hj⟩ := by
  rcases selfBlocks_pair_rel hb hj with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd hst hn1
  · exact absurd hst hn2

/-- Sort four distinct self-blocked colours in `D` strictly by shift length. -/
private theorem one_word_sort_blocks {m q : Nat} {W : MaskedWord m q} {D : Distinct4 q}
    {s₀ s₁ s₂ s₃ : Nat}
    (hb0 : SelfBlocks W D.c₀ s₀) (hb1 : SelfBlocks W D.c₁ s₁)
    (hb2 : SelfBlocks W D.c₂ s₂) (hb3 : SelfBlocks W D.c₃ s₃) :
    ∃ (a₀ a₁ a₂ a₃ : Fin q) (t₀ t₁ t₂ t₃ : Nat),
      t₀ < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ a₀ ≠ a₁ ∧ a₁ ≠ a₂ ∧
      D.mem a₁ ∧ D.mem a₃ ∧
      SelfBlocks W a₀ t₀ ∧ SelfBlocks W a₁ t₁ ∧ SelfBlocks W a₂ t₂ ∧ SelfBlocks W a₃ t₃ := by
  let P : Fin q → Int → Prop := fun c x =>
    (c = D.c₀ ∧ x = s₀ ∧ SelfBlocks W c s₀) ∨
    (c = D.c₁ ∧ x = s₁ ∧ SelfBlocks W c s₁) ∨
    (c = D.c₂ ∧ x = s₂ ∧ SelfBlocks W c s₂) ∨
    (c = D.c₃ ∧ x = s₃ ∧ SelfBlocks W c s₃)
  have hP_ne_of_x : ∀ {a b : Fin q} {xa xb : Int}, P a xa → P b xb → xa ≠ xb → a ≠ b := by
    intro a b xa xb ha hb hne hab; subst hab
    rcases ha with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rcases hb with ⟨_, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩
      · exact hne rfl
      · exact absurd h D.h01
      · exact absurd h D.h02
      · exact absurd h D.h03
    · rcases hb with ⟨h, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩
      · exact absurd h.symm D.h01
      · exact hne rfl
      · exact absurd h D.h12
      · exact absurd h D.h13
    · rcases hb with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h, rfl, _⟩
      · exact absurd h.symm D.h02
      · exact absurd h.symm D.h12
      · exact hne rfl
      · exact absurd h D.h23
    · rcases hb with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact absurd h.symm D.h03
      · exact absurd h.symm D.h13
      · exact absurd h.symm D.h23
      · exact hne rfl
  have hP_col : ∀ {c : Fin q} {x : Int}, P c x → D.mem c := fun h => by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Distinct4.mem]
  have hP_blk : ∀ {c : Fin q} {x : Int}, P c x → SelfBlocks W c x.toNat := fun h => by
    rcases h with ⟨_, rfl, hb⟩ | ⟨_, rfl, hb⟩ | ⟨_, rfl, hb⟩ | ⟨_, rfl, hb⟩ <;> simpa using hb
  have hneq_s : ∀ {a b : Fin q} {sa sb : Nat}, a ≠ b → SelfBlocks W a sa → SelfBlocks W b sb →
      (sa : Int) ≠ (sb : Int) := fun hab ha hb heq =>
    hab (selfBlocks_same_shift_eq_col ha (by rw [Int.ofNat.inj heq]; exact hb))
  rcases sort4_int (P := P) D.h01 D.h02 D.h03 D.h12 D.h13 D.h23
      (hneq_s D.h01 hb0 hb1) (hneq_s D.h02 hb0 hb2) (hneq_s D.h03 hb0 hb3)
      (hneq_s D.h12 hb1 hb2) (hneq_s D.h13 hb1 hb3) (hneq_s D.h23 hb2 hb3)
      (Or.inl ⟨rfl, rfl, hb0⟩) (Or.inr (Or.inl ⟨rfl, rfl, hb1⟩))
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hb2⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hb3⟩))) with
    ⟨a₀, a₁, a₂, a₃, y₀, y₁, y₂, y₃, hy01, hy12, hy23, _, _, hp0, hp1, hp2, hp3⟩
  have hb0' := hP_blk hp0; have hb1' := hP_blk hp1; have hb2' := hP_blk hp2; have hb3' := hP_blk hp3
  exact ⟨a₀, a₁, a₂, a₃, y₀.toNat, y₁.toNat, y₂.toNat, y₃.toNat,
    by have := hb0'.1; have := hb1'.1; omega,
    by have := hb1'.1; have := hb2'.1; omega,
    by have := hb2'.1; have := hb3'.1; omega,
    hP_ne_of_x hp0 hp1 (by omega), hP_ne_of_x hp1 hp2 (by omega),
    hP_col hp1, hP_col hp3, hb0', hb1', hb2', hb3'⟩

private theorem one_word_norm_caseB_false {m q dstar : Nat} {W : MaskedWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 1 ≤ m)
    (hmin : HasMinTargetDist1 W dstar)
    (_hnq : ∀ i : Fin m, W i ≠ .hole)
    (hsconn : ∀ i j : Fin m, W i = .target → W j = .target → TargetConn1 W i j)
    (hWd : W ⟨dstar, by omega⟩ = .target)
    (hno_short : ∀ p : Nat, 0 < p → p ≤ m - dstar - 2 → ¬ SelfOverlap W p)
    {D : Distinct4 q}
    (hreach : ∀ u : Fin m, D.symMem (W u) → ShellReach1 W dstar u)
    {s₀ s₁ s₂ s₃ : Nat}
    (hb0 : SelfBlocks W D.c₀ s₀) (hb1 : SelfBlocks W D.c₁ s₁)
    (hb2 : SelfBlocks W D.c₂ s₂) (hb3 : SelfBlocks W D.c₃ s₃) : False := by
  have hd_deg : ∀ p, 0 < p → SelfOverlap W p → ¬ (dstar + p < m) ∧ ¬ (p ≤ dstar) := fun p hp0 hfm => by
    have hp_ge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      selfOverlap_no_short_period_of_star hmin.2 ⟨⟨dstar, by omega⟩, hWd⟩ hp0 (by omega) hfm
    refine ⟨fun hlt => ?_, by omega⟩
    have hst := (hfm dstar hlt).symm.trans hWd
    have hd := hmin.2 ⟨dstar + p, hlt⟩ hst
    dsimp [posDist] at hd
    exact hno_short p hp0 (by omega) hfm
  have hstar_uniq : ∀ i : Fin m, W i = .target → i.val = dstar := fun i hi =>
    congrArg Fin.val (sameSymPath_ne_of_deg0 hd_deg (hsconn ⟨dstar, by omega⟩ i hWd hi))
  have hreach_shell : ∀ {u : Fin m}, ShellReach1 W dstar u →
      u.val ≤ dstar ∨ m - 1 - dstar ≤ u.val := fun hru => by
    cases hru with
    | shell _ _ hle => dsimp [posDist] at hle; omega
    | stepRight v p hp0 hfm hb _ _ =>
      have hpge : m - dstar - 1 ≤ p := Classical.byContradiction fun hlt =>
        hno_short p hp0 (by omega) hfm
      right; dsimp; omega
    | stepLeft v p hp0 hfm hb _ _ =>
      have hpge : m - dstar - 1 ≤ p := Classical.byContradiction fun hlt =>
        hno_short p hp0 (by omega) hfm
      have := v.isLt; left; dsimp; omega
  rcases one_word_sort_blocks hb0 hb1 hb2 hb3 with
    ⟨a₀, a₁, a₂, a₃, t₀, t₁, t₂, t₃, ht01, ht12, ht23, ha01, ha12, hm1, hm3, hb0', hb1', hb2', hb3'⟩
  have ht1_ge : dstar + 1 ≤ t₁ := by
    have := xx_push_lemma hb0' hb1' ha01 ht01 hmin.2; omega
  have hcol_at : ∀ {c : Fin q} {t : Nat}, dstar + 1 ≤ t → SelfBlocks W c t →
      ∃ hlt : dstar + t < m, W ⟨dstar + t, hlt⟩ = .col c := by
    intro c t ht hb
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hc⟩ | ⟨_, hst⟩⟩
    · have hjd : j = dstar := hstar_uniq ⟨j, by omega⟩ hst
      subst hjd; exact ⟨hj, hc⟩
    · have hjd : j + t = dstar := hstar_uniq ⟨j + t, hj⟩ hst; omega
  rcases hcol_at ht1_ge hb1' with ⟨hlt1, hW1⟩
  rcases hcol_at (by omega : dstar + 1 ≤ t₂) hb2' with ⟨hlt2, hW2⟩
  rcases hcol_at (by omega : dstar + 1 ≤ t₃) hb3' with ⟨hlt3, hW3⟩
  have hr1 := hreach_shell (hreach ⟨dstar + t₁, hlt1⟩ (by
    rw [hW1]; rcases hm1 with h | h | h | h <;> simp [Distinct4.symMem, h]))
  have hr3 := hreach_shell (hreach ⟨dstar + t₃, hlt3⟩ (by
    rw [hW3]; rcases hm3 with h | h | h | h <;> simp [Distinct4.symMem, h]))
  have hspan : t₃ - t₁ ≤ dstar := by dsimp at hr1 hr3; omega
  let k := dstar - (t₃ - t₁)
  let k' := dstar - (t₃ - t₂)
  have hkt3 : k + t₃ < m := by dsimp [k]; omega
  have hkt2 : k + t₂ < m := by dsimp [k]; omega
  have hk't1 : k' + t₁ < m := by dsimp [k']; omega
  have hk't3 : k' + t₃ < m := by dsimp [k']; omega
  have hns : ∀ (idx : Nat) (hidx : idx < m), idx ≠ dstar → W ⟨idx, hidx⟩ ≠ .target :=
    fun _ _ hne h => hne (hstar_uniq _ h)
  have eq1 := selfBlocks_not_star_eq hb3' hkt3 (hns k (by omega) (by dsimp [k]; omega))
    (hns (k + t₃) hkt3 (by dsimp [k]; omega))
  have eq2 := selfBlocks_not_star_eq hb2' hkt2 (hns k (by omega) (by dsimp [k]; omega))
    (hns (k + t₂) hkt2 (by dsimp [k]; omega))
  have eq3 := selfBlocks_not_star_eq hb1' hk't1 (hns k' (by omega) (by dsimp [k']; omega))
    (hns (k' + t₁) hk't1 (by dsimp [k']; omega))
  have eq4 := selfBlocks_not_star_eq hb3' hk't3 (hns k' (by omega) (by dsimp [k']; omega))
    (hns (k' + t₃) hk't3 (by dsimp [k']; omega))
  rw [(Fin.ext (by dsimp [k]; omega) : (⟨k + t₃, hkt3⟩ : Fin m) = ⟨dstar + t₁, hlt1⟩), hW1] at eq1
  rw [(Fin.ext (by dsimp [k, k']; omega) : (⟨k + t₂, hkt2⟩ : Fin m) = ⟨k' + t₁, hk't1⟩)] at eq2
  rw [(Fin.ext (by dsimp [k']; omega) : (⟨k' + t₃, hk't3⟩ : Fin m) = ⟨dstar + t₂, hlt2⟩), hW2] at eq4
  exact ha12 (MaskedSym.col_inj (eq1.symm.trans (eq2.trans (eq3.symm.trans eq4))))

/-- Unconditional single-word closure for 4 distinct blocked colours with `TargetConn1` and `ShellReach1`. -/
theorem one_word_four_blocks_false :
    ∀ (m : Nat) {q : Nat} (W : MaskedWord m q) (dstar : Nat)
      {D : Distinct4 q} {s₀ s₁ s₂ s₃ : Nat},
      1 ≤ dstar →
      2 * dstar + 1 ≤ m →
      HasMinTargetDist1 W dstar →
      (∀ i : Fin m, W i ≠ .hole) →
      (∀ i j : Fin m, W i = .target → W j = .target → TargetConn1 W i j) →
      (∀ u : Fin m, D.symMem (W u) → ShellReach1 W dstar u) →
      SelfBlocks W D.c₀ s₀ → SelfBlocks W D.c₁ s₁ →
      SelfBlocks W D.c₂ s₂ → SelfBlocks W D.c₃ s₃ →
      False := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q W dstar D s₀ s₁ s₂ s₃ hd1 hm hmin hnq hsconn hreach hb0 hb1 hb2 hb3
    by_cases hper : ∃ p : Nat, 0 < p ∧ p ≤ m - dstar - 2 ∧ SelfOverlap W p
    · rcases exists_min_nat hper with ⟨p₀, ⟨hp0_pos, hp0_le, hp0_fm⟩, hmin_p⟩
      have hmin_p' : ∀ p, 0 < p → p < m → SelfOverlap W p → p₀ ≤ p := fun p hp0 _ hfm =>
        Classical.byContradiction fun hlt => absurd (hmin_p p ⟨hp0, by omega, hfm⟩) (by omega)
      let m' := m - p₀
      let B : MaskedWord m' q := fun i => W ⟨i.val, by omega⟩
      have hm'_ge : 2 * dstar + 1 ≤ m' := min_period_len_ge hmin (by omega) hp0_fm
      have hgap_deg : ∀ v : Fin m, m' ≤ v.val → v.val < p₀ →
          ∀ p, 0 < p → SelfOverlap W p → ¬ (v.val + p < m) ∧ ¬ (p ≤ v.val) :=
        fun _ hge hlt => no_step_outside_dom rfl hmin_p' hge hlt
      have hgap_nocol : ∀ {c : Fin q}, D.mem c →
          ∀ v : Fin m, m' ≤ v.val → v.val < p₀ → W v ≠ .col c := fun hc v hge hlt hv =>
        shellReach1_gt_dstar_not_deg0 (by dsimp [posDist]; omega) (hgap_deg v hge hlt)
          (hreach v (by rcases hc with rfl | rfl | rfl | rfl <;> simp [Distinct4.symMem, hv]))
      have hgap_nostar : ∀ v : Fin m, m' ≤ v.val → v.val < p₀ → W v ≠ .target := fun v hge hlt hvst => by
        rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_d⟩
        have heq := sameSymPath_ne_of_deg0 (hgap_deg v hge hlt) (hsconn v u₀ hvst hu₀_st)
        subst heq; dsimp [posDist] at hu₀_d; omega
      have hbl : ∀ {c : Fin q} {s : Nat}, D.mem c →
          SelfBlocks W c s → ∃ s', SelfBlocks B c s' := fun hc hb =>
        selfBlocks_prefix_transfer hp0_pos (by omega) hp0_fm rfl hgap_nostar (hgap_nocol hc) hb
      rcases hbl (Or.inl rfl) hb0 with ⟨s₀', hb0'⟩
      rcases hbl (Or.inr (Or.inl rfl)) hb1 with ⟨s₁', hb1'⟩
      rcases hbl (Or.inr (Or.inr (Or.inl rfl))) hb2 with ⟨s₂', hb2'⟩
      rcases hbl (Or.inr (Or.inr (Or.inr rfl))) hb3 with ⟨s₃', hb3'⟩
      exact ih m' (by dsimp [m']; omega) B dstar hd1 hm'_ge
        (border_preserves_hasMinTargetDist1 hp0_fm rfl hm'_ge hp0_le hmin)
        (fun i => hnq ⟨i.val, by omega⟩)
        (fun i j hi hj => border_proj_sameSymPath_prefix hp0_pos (by omega) hp0_fm hmin_p' rfl
          (hsconn ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hi hj))
        (fun i hi => border_proj_shellReach1_prefix hp0_pos (by omega) hp0_fm hmin_p' rfl (by omega)
          (hreach ⟨i.val, by omega⟩ hi))
        hb0' hb1' hb2' hb3'
    · rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
      rcases (by dsimp [posDist] at hu₀_dist; omega : u₀.val = dstar ∨ m - 1 - u₀.val = dstar) with hu_l | hu_r
      · have hWd : W ⟨dstar, by omega⟩ = .target := by
          rwa [(Fin.ext hu_l.symm : (⟨dstar, by omega⟩ : Fin m) = u₀)]
        exact one_word_norm_caseB_false hd1 hm hmin hnq hsconn hWd
          (fun p hp0 hle hfm => hper ⟨p, hp0, hle, hfm⟩)
          hreach hb0 hb1 hb2 hb3
      · have hWd_rev : W.reverse ⟨dstar, by omega⟩ = .target := by
          change W ⟨m - 1 - dstar, _⟩ = .target
          rwa [(Fin.ext (by dsimp; omega) : (⟨m - 1 - dstar, by omega⟩ : Fin m) = u₀)]
        have hsconn_rev : ∀ i j : Fin m, W.reverse i = .target → W.reverse j = .target →
            TargetConn1 W.reverse i j := fun i j hi hj => by
          have hsc := (hsconn ⟨m - 1 - i.val, by omega⟩ ⟨m - 1 - j.val, by omega⟩ hi hj).rev
          rwa [(Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i),
               (Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j)] at hsc
        have hreach_rev : ∀ u : Fin m, D.symMem (W.reverse u) → ShellReach1 W.reverse dstar u := fun u hu => by
          have hr := (hreach ⟨m - 1 - u.val, by omega⟩ hu).rev
          rwa [(Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - u.val), by omega⟩ : Fin m) = u)] at hr
        exact one_word_norm_caseB_false hd1 hm hmin.rev (fun i => hnq ⟨m - 1 - i.val, by omega⟩)
          hsconn_rev hWd_rev
          (fun p hp0 hle hfm => hper ⟨p, hp0, hle, by rw [← MaskedWord.reverse_reverse W]; exact hfm.reverse⟩)
          hreach_rev
          (selfBlocks_reverse hb0) (selfBlocks_reverse hb1) (selfBlocks_reverse hb2) (selfBlocks_reverse hb3)

/-! ### Part 3: Arbitrary-Length Multi-Target Trigger (`multi_target_trigger`) -/

/-- Predicate asserting at least three distinct target-symbol positions across `(X, Y)`. -/
def MultiTarget {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) : Prop :=
  ∃ u₀ u₁ u₂ : PairPos mX mY, u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
    pairAt X Y u₀ = .target ∧ pairAt X Y u₁ = .target ∧ pairAt X Y u₂ = .target

/-- Predicate asserting at most one target-symbol position in `X` and at most one in `Y`. -/
def TwoSided11Pair {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) : Prop :=
  (∀ i₁ i₂ : Fin mX, X i₁ = .target → X i₂ = .target → i₁ = i₂) ∧
  (∀ j₁ j₂ : Fin mY, Y j₁ = .target → Y j₂ = .target → j₁ = j₂)

/-- Reduce a two-sided pair with fewer than three target symbols to `TwoSided11Pair`. -/
theorem not_multiTarget_to_11Pair {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hstarX : ∃ i : Fin mX, X i = .target) (hstarY : ∃ j : Fin mY, Y j = .target)
    (hnot : ¬ MultiTarget X Y) : TwoSided11Pair X Y := by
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

/-- Target-carrying self-overlap period `p` of `X` within `[dstar + 1, mX - 2 * dstar - 1]`. -/
def TargetSelfShiftX {mX q : Nat} (X : MaskedWord mX q) (dstar p : Nat) : Prop :=
  dstar + 1 ≤ p ∧ p ≤ mX - 2 * dstar - 1 ∧ SelfOverlap X p ∧
    ∃ (i : Nat) (_ : i + p < mX), X ⟨i, by omega⟩ = .target

/-- Target-carrying self-overlap period `p` of `Y` (alias for `TargetSelfShiftX Y dstar p`). -/
def TargetSelfShiftY {mY q : Nat} (Y : MaskedWord mY q) (dstar p : Nat) : Prop :=
  TargetSelfShiftX Y dstar p

/-- Cross-overlap at shift `delta` aligning a target symbol of `X` with a target symbol of `Y`. -/
def TargetCrossShift {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (delta : Int) : Prop :=
  CrossOverlap X Y delta ∧
    ∃ (i : Fin mX) (j : Fin mY), (i.val : Int) = (j.val : Int) + delta ∧ X i = .target ∧ Y j = .target

/-- Predicate asserting that shift `delta` places `Y` across the prefix-contraction gap `[mX - pX, pX)`. -/
def HitsGap (mX mY pX : Nat) (delta : Int) : Prop :=
  delta ≤ (pX : Int) - 1 ∧ (mX : Int) - pX ≤ delta + (mY : Int) - 1

/-- Predicate asserting that shifts `d₁, d₂` lie in the same left, interior, or right overlap region. -/
def SameRegion (mX mY : Nat) (d₁ d₂ : Int) : Prop :=
  (d₁ < 0 ∧ d₂ < 0) ∨
  (0 ≤ d₁ ∧ d₁ ≤ (mX : Int) - mY ∧ 0 ≤ d₂ ∧ d₂ ≤ (mX : Int) - mY) ∨
  ((mX : Int) - mY < d₁ ∧ (mX : Int) - mY < d₂)

/-- Trigger for prefix contraction of `X` by a minimal target-carrying self-overlap period `pX`. -/
def SelfPeriodPrefixTrigger {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) : Prop :=
  ∃ pX : Nat, TargetSelfShiftX X dstar pX ∧
    (∀ p : Nat, 0 < p → p < pX → ¬ SelfOverlap X p) ∧
    (∀ d₁ d₂ : Int, d₁ < d₂ → TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)

/-- Trigger for factor excision on `X` between two adjacent interior target cross-shifts. -/
def EmbeddedCrossTrigger {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) : Prop :=
  ∃ d₁ d₂ : Int, 0 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ (mX : Int) - mY ∧
    TargetCrossShift X Y d₁ ∧ TargetCrossShift X Y d₂ ∧
    (∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int) ∧ (mX : Int) - p < d₁ + mY)

/-- Trigger for factor excision on `X` between an interior and an overhanging target cross-shift. -/
def StraddlingCrossTrigger {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) : Prop :=
  ∃ d₀ d₁ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ (mX : Int) - mY < d₁ ∧
    TargetCrossShift X Y d₀ ∧ TargetCrossShift X Y d₁ ∧
    (∀ d : Int, d₀ < d → d < d₁ → ¬ TargetCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → SelfOverlap X p → d₁ < (p : Int))

/-- Trigger for overhanging double-shift contraction with no interior target cross-shifts. -/
def DoubleShiftTrigger {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) : Prop :=
  (∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d) ∧
  ∃ d₁ d₂ : Int, (mX : Int) - mY < d₁ ∧ d₁ < d₂ ∧
    TargetCrossShift X Y d₁ ∧ TargetCrossShift X Y d₂ ∧
    (∀ d : Int, d₁ < d → d < d₂ → ¬ TargetCrossShift X Y d) ∧
    (∀ p : Nat, 0 < p → SelfOverlap X p → d₂ < (p : Int))

/-- Trigger for simultaneous contraction of `X` and `Y` along a minimal target-carrying period `pY`. -/
def SimultaneousPeriodTrigger {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) : Prop :=
  (¬ ∃ p : Nat, TargetSelfShiftX X dstar p) ∧
  (∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ TargetCrossShift X Y d₀ ∧
    ∀ d : Int, TargetCrossShift X Y d → d = d₀) ∧
  (∃ pY : Nat, TargetSelfShiftY Y dstar pY ∧ ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p)

/-- Disjunction of the six multi-target contraction triggers (including swapped self-period contraction). -/
def AnyMultiTargetTrigger {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) : Prop :=
  SelfPeriodPrefixTrigger X Y dstar ∨
  EmbeddedCrossTrigger X Y ∨
  StraddlingCrossTrigger X Y ∨
  DoubleShiftTrigger X Y ∨
  SimultaneousPeriodTrigger X Y dstar ∨
  SelfPeriodPrefixTrigger Y X dstar

private theorem targetSelfShiftX_reverse {mX q dstar p : Nat} {X : MaskedWord mX q}
    (h : TargetSelfShiftX X dstar p) : TargetSelfShiftX X.reverse dstar p := by
  rcases h with ⟨h1, h2, hfm, i, hi, hst⟩
  refine ⟨h1, h2, hfm.reverse, mX - 1 - (i + p), by omega, ?_⟩
  dsimp [MaskedWord.reverse]
  have hrev := hfm i hi
  have hidx1 : (⟨mX - 1 - (mX - 1 - (i + p)), by omega⟩ : Fin mX) = ⟨i + p, hi⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx1, ← hrev]
  exact hst

section MultiTargetTriggerSymmetry

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}

private theorem hasMinTargetDist_reverseTm (hmin : HasMinTargetDist X Y dstar) :
    HasMinTargetDist X.reverse Y.reverse dstar :=
  HasMinTargetDist.rev hmin

private theorem targetSelfShiftX_reverse_iff {p : Nat} (X : MaskedWord mX q) :
    TargetSelfShiftX X.reverse dstar p ↔ TargetSelfShiftX X dstar p := by
  constructor
  · intro h
    have h' := targetSelfShiftX_reverse h
    rwa [MaskedWord.reverse_reverse] at h'
  · exact targetSelfShiftX_reverse

/-- Simultaneous reversal maps a target cross-shift `delta` to `mX - mY - delta`. -/
theorem targetCrossShift_reverse {delta : Int} (h : TargetCrossShift X Y delta) :
    TargetCrossShift X.reverse Y.reverse ((mX : Int) - (mY : Int) - delta) := by
  rcases h with ⟨hfc, i, j, hrel, hXi, hYj⟩
  refine ⟨hfc.rev, ⟨mX - 1 - i.val, by omega⟩, ⟨mY - 1 - j.val, by omega⟩, by dsimp; omega, ?_, ?_⟩
  · dsimp [MaskedWord.reverse]
    rwa [(Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i)]
  · dsimp [MaskedWord.reverse]
    rwa [(Fin.ext (by dsimp; omega) : (⟨mY - 1 - (mY - 1 - j.val), by omega⟩ : Fin mY) = j)]

/-- Equivalence characterizing target cross-shifts under simultaneous word reversal. -/
theorem targetCrossShift_reverse_iff (X : MaskedWord mX q) (Y : MaskedWord mY q)
    (delta : Int) :
    TargetCrossShift X.reverse Y.reverse ((mX : Int) - (mY : Int) - delta) ↔
      TargetCrossShift X Y delta := by
  constructor
  · intro h
    have h' := targetCrossShift_reverse h
    have hrel : (mX : Int) - (mY : Int) - ((mX : Int) - (mY : Int) - delta) = delta := by omega
    rw [hrel, MaskedWord.reverse_reverse, MaskedWord.reverse_reverse] at h'
    exact h'
  · exact targetCrossShift_reverse

/-- Word swap negates the shift of a target cross-shift. -/
theorem targetCrossShift_swap {delta : Int} (hsc : TargetCrossShift X Y delta) :
    TargetCrossShift Y X (-delta) := by
  refine ⟨hsc.1.swap, ?_⟩
  rcases hsc.2 with ⟨i, j, hrel, hxi, hyj⟩
  exact ⟨j, i, by omega, hyj, hxi⟩

end MultiTargetTriggerSymmetry

/-- Iterate a self-overlap period `p` by any multiple `k`. -/
theorem selfOverlap_mul_eq {m q p : Nat} {W : MaskedWord m q} (hfm : SelfOverlap W p) :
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

/-- Classify any self-overlap period relative to the minimal self-overlap period `p₀` via Fine–Wilf. -/
theorem selfOverlap_prefix_decomp {m p₀ q : Nat} {W : MaskedWord m q}
    (hp0_pos : 0 < p₀) (hp0_fm : SelfOverlap W p₀)
    (hp0_min : ∀ p : Nat, 0 < p → p < p₀ → ¬ SelfOverlap W p)
    {p : Nat} (hp0 : 0 < p) (hpm : p < m) (hfm : SelfOverlap W p) :
    p = p₀ ∨ (p₀ < p ∧ m - p₀ < p ∧ SelfOverlap (fun j : Fin (m - p₀) => W ⟨j.val, by omega⟩) (p - p₀)) ∨
      (p₀ < p ∧ p ≤ m - p₀ ∧ p₀ ∣ p) := by
  have hp_ge : p₀ ≤ p := Classical.byContradiction fun hlt => hp0_min p hp0 (by omega) hfm
  by_cases hpeq : p = p₀
  · exact Or.inl hpeq
  · have hgt : p₀ < p := by omega
    by_cases hpm' : m - p₀ < p
    · refine Or.inr (Or.inl ⟨hgt, hpm', fun j hj => ?_⟩)
      have h1 := hfm j (by omega)
      have h2 := hp0_fm (j + (p - p₀)) (by omega)
      have hidx : (⟨j + (p - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + p, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h2
      exact h1.trans h2.symm
    · have hfw : SelfOverlap W (Nat.gcd p₀ p) :=
        selfOverlap_fine_wilf hp0_fm hfm hp0_pos hp0 (by omega)
      have hgcd_pos : 0 < Nat.gcd p₀ p := Nat.gcd_pos_of_pos_left p hp0_pos
      have hgcd_le : Nat.gcd p₀ p ≤ p₀ := Nat.le_of_dvd hp0_pos (Nat.gcd_dvd_left p₀ p)
      rcases (by omega : Nat.gcd p₀ p < p₀ ∨ Nat.gcd p₀ p = p₀) with hlt | hgcd_eq
      · exact absurd hfw (hp0_min _ hgcd_pos hlt)
      · refine Or.inr (Or.inr ⟨hgt, by omega, ?_⟩)
        rw [← hgcd_eq]; exact Nat.gcd_dvd_right p₀ p

private theorem hitsGap_reverse_iff (mX mY pX : Nat) (delta : Int) :
    HitsGap mX mY pX ((mX : Int) - (mY : Int) - delta) ↔ HitsGap mX mY pX delta := by
  dsimp [HitsGap]
  omega

private theorem targetSelfShiftX_minimal_no_short {m q dstar p₀ : Nat} {W : MaskedWord m q}
    (hmin : ∀ i : Fin m, W i = .target → dstar ≤ posDist m i)
    (hstar : ∃ i : Fin m, W i = .target)
    (hp0 : TargetSelfShiftX W dstar p₀)
    (hleast : ∀ p : Nat, TargetSelfShiftX W dstar p → p₀ ≤ p) :
    ∀ p : Nat, 0 < p → p < p₀ → ¬ SelfOverlap W p := by
  intro p hp_pos hp_lt hfm
  rcases hp0 with ⟨_, hp0_le, _, i, hi, hst⟩
  have hge : dstar + 1 ≤ p := Classical.byContradiction fun hle =>
    selfOverlap_no_short_period_of_star hmin hstar hp_pos (by omega) hfm
  have hp_shift : TargetSelfShiftX W dstar p :=
    ⟨hge, by omega, hfm, i, by omega, hst⟩
  have := hleast p hp_shift
  omega

private theorem targetCrossShift_bounds {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {delta : Int} (h : TargetCrossShift X Y delta) :
    -(mY : Int) ≤ delta ∧ delta ≤ (mX : Int) := by
  rcases h with ⟨_, i, j, _, _, _⟩
  have := i.isLt; have := j.isLt; omega

private theorem exists_min_int_shift {mX mY : Nat} (Q : Int → Prop)
    (hbnd : ∀ d : Int, Q d → -(mY : Int) ≤ d ∧ d ≤ (mX : Int))
    (hex : ∃ d : Int, Q d) :
    ∃ d₀ : Int, Q d₀ ∧ ∀ d : Int, Q d → d₀ ≤ d := by
  rcases hex with ⟨d, hd⟩
  have := hbnd d hd
  let P : Nat → Prop := fun k => Q ((k : Int) - (mY : Int))
  rcases exists_min_nat (P := P) ⟨(d + (mY : Int)).toNat, by
    dsimp [P]; rwa [(by omega : (((d + (mY : Int)).toNat : Nat) : Int) - (mY : Int) = d)]⟩
    with ⟨k₀, hk₀, hmin⟩
  refine ⟨(k₀ : Int) - (mY : Int), hk₀, fun d' hd' => ?_⟩
  have := hbnd d' hd'
  have := hmin (d' + (mY : Int)).toNat (by
    dsimp [P]; rwa [(by omega : (((d' + (mY : Int)).toNat : Nat) : Int) - (mY : Int) = d')])
  omega

private theorem exists_max_int_shift {mX mY : Nat} (Q : Int → Prop)
    (hbnd : ∀ d : Int, Q d → -(mY : Int) ≤ d ∧ d ≤ (mX : Int))
    (hex : ∃ d : Int, Q d) :
    ∃ d₀ : Int, Q d₀ ∧ ∀ d : Int, Q d → d ≤ d₀ := by
  rcases hex with ⟨d, hd⟩
  rcases exists_min_int_shift (mX := mY) (mY := mX) (fun x => Q (-x))
      (fun x hx => by have := hbnd (-x) hx; omega)
      ⟨-d, by simpa using hd⟩ with ⟨x₀, hx₀, hmin⟩
  exact ⟨-x₀, hx₀, fun d' hd' => by have := hmin (-d') (by simpa using hd'); omega⟩

private theorem targetCrossShift_no_xx_bounds {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) (hstarX : ∃ i : Fin mX, X i = .target)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    {d : Int} (hd0 : 0 ≤ d) (hcs : TargetCrossShift X Y d) :
    (∀ p : Nat, 0 < p → SelfOverlap X p → d < (p : Int)) ∧
    (d ≤ (mX : Int) - mY → ∀ p : Nat, 0 < p → SelfOverlap X p → (mX : Int) - p < d + mY) := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i :=
    fun i hi => hmin.2 (.inl i) hi
  rcases hcs with ⟨_, i, j, hrel, hXi, hYj⟩
  have hdi := hmin.2 (.inl i) hXi
  have hdj := hmin.2 (.inr j) hYj
  dsimp [pairPosDist, posDist] at hdi hdj
  constructor
  · intro p hp0 hfm
    apply Classical.byContradiction
    intro hle
    have hp_ge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      selfOverlap_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
    have hi_sub : dstar ≤ i.val - p := by omega
    have hi_lt : i.val - p + p < mX := by omega
    have hst : X ⟨i.val - p, by omega⟩ = .target := by
      have h := hfm (i.val - p) hi_lt
      have hidx : (⟨(i.val - p) + p, hi_lt⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact h.trans hXi
    exact hnoXX ⟨p, hp_ge, by omega, hfm, i.val - p, hi_lt, hst⟩
  · intro hle_M p hp0 hfm
    apply Classical.byContradiction
    intro hbad
    have hp_ge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      selfOverlap_no_short_period_of_star hminX hstarX hp0 (by omega) hfm
    have hmY_pos : 1 ≤ mY := by omega
    have hp_lt_mX : (p : Int) < (mX : Int) := by omega
    have hip_lt : i.val + p < mX := by omega
    exact hnoXX ⟨p, hp_ge, by omega, hfm, i.val, hip_lt, hXi⟩

private theorem no_two_same_side_narrow_cross {mA mB q dstar : Nat}
    {A : MaskedWord mA q} {B : MaskedWord mB q}
    (hmin : HasMinTargetDist A B dstar)
    (hsconn : ∀ u v : PairPos mA mB, pairAt A B u = .target → pairAt A B v = .target → TargetConn A B u v)
    (hstarA : ∃ i : Fin mA, A i = .target) (hstarB : ∃ j : Fin mB, B j = .target)
    (hnoAA : ¬ ∃ p : Nat, TargetSelfShiftX A dstar p)
    (hnoBB : ¬ ∃ p : Nat, TargetSelfShiftX B dstar p)
    (hcross : ∀ d₁ d₂ : Int, TargetCrossShift A B d₁ → TargetCrossShift A B d₂ →
      d₁ = d₂ ∨
      (d₁ < 0 ∧ d₁ < (mA : Int) - mB ∧ 0 < d₂ ∧ (mA : Int) - mB < d₂) ∨
      (d₂ < 0 ∧ d₂ < (mA : Int) - mB ∧ 0 < d₁ ∧ (mA : Int) - mB < d₁))
    {i₁ i₂ : Fin mA} (hne : i₁ ≠ i₂) (hst1 : A i₁ = .target) (hst2 : A i₂ = .target) : False := by
  have hno_self : ∀ {m q : Nat} {W : MaskedWord m q},
      (∀ i : Fin m, W i = .target → dstar ≤ posDist m i) → (∃ i : Fin m, W i = .target) →
      (¬ ∃ p : Nat, TargetSelfShiftX W dstar p) →
      ∀ (a b : Fin m) (p : Nat), 0 < p → SelfOverlap W p → b.val = a.val + p →
        W a = .target → W b = .target → False := fun hminW hstW hnoW a b p hp0 hfm hb hsa hsb => by
    have hge : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      selfOverlap_no_short_period_of_star hminW hstW hp0 (by omega) hfm
    have hda := hminW a hsa; have hdb := hminW b hsb
    dsimp [posDist] at hda hdb
    exact hnoW ⟨p, hge, by omega, hfm, a.val, by omega, hsa⟩
  have hno_aa := hno_self (fun i hi => hmin.2 (.inl i) hi) hstarA hnoAA
  have hno_bb := hno_self (fun j hj => hmin.2 (.inr j) hj) hstarB hnoBB
  have hwalk : ∀ {v : PairPos mA mB}, TargetConn A B (.inl i₁) v →
      v = .inl i₁ ∨ ∃ (j : Fin mB) (d : Int), v = .inr j ∧ TargetCrossShift A B d ∧
        (i₁.val : Int) = j.val + d := by
    intro v hc
    induction hc with
    | refl _ => exact Or.inl rfl
    | @step a b hc_a hedge hwb ih =>
      have ha : pairAt A B a = .target := hc_a.dst_target
      rcases hedge with ⟨ia, ib, p, hp0, hfm, hib, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨ja, jb, p, hp0, hfm, hjb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨i, j, d, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact absurd hwb (fun h => hno_aa ia ib p hp0 hfm hib ha h)
      · exact absurd ha (fun h => hno_aa ia ib p hp0 hfm hib hwb h)
      · exact absurd hwb (fun h => hno_bb ja jb p hp0 hfm hjb ha h)
      · exact absurd ha (fun h => hno_bb ja jb p hp0 hfm hjb hwb h)
      · rcases ih with heq | ⟨_, _, hcon, _⟩
        · have hi := Sum.inl.inj heq; subst hi
          exact Or.inr ⟨j, d, rfl, ⟨hfc, i, j, by omega, ha, hwb⟩, by omega⟩
        · cases hcon
      · rcases ih with hcon | ⟨ja, d₁, heq, hsc1, h1⟩
        · cases hcon
        · have hj := Sum.inr.inj heq; subst hj
          have hsc : TargetCrossShift A B d := ⟨hfc, i, j, by omega, hwb, ha⟩
          rcases hcross d₁ d hsc1 hsc with heq | ⟨hL1, hL1', hR2', hR2⟩ | ⟨hL2, hL2', hR1', hR1⟩
          · subst heq; exact Or.inl (congrArg Sum.inl (Fin.ext (by omega)))
          · exfalso
            have hfmA : SelfOverlap A (d - d₁).toNat := fun u hu => by
              have hju : ((u : Int) - d₁).toNat < mB := by omega
              exact (hsc1.1.2 u (by omega) ((u : Int) - d₁).toNat hju (by omega)).trans
                (hfc.2 (u + (d - d₁).toNat) hu ((u : Int) - d₁).toNat hju (by omega)).symm
            exact hno_aa i₁ i (d - d₁).toNat (by omega) hfmA (by omega) hst1 hwb
          · exfalso
            have hfmA : SelfOverlap A (d₁ - d).toNat := fun u hu => by
              have hju : ((u : Int) - d).toNat < mB := by omega
              exact (hfc.2 u (by omega) ((u : Int) - d).toNat hju (by omega)).trans
                (hsc1.1.2 (u + (d₁ - d).toNat) hu ((u : Int) - d).toNat hju (by omega)).symm
            exact hno_aa i i₁ (d₁ - d).toNat (by omega) hfmA (by omega) hwb hst1
  rcases hwalk (hsconn (.inl i₁) (.inl i₂) hst1 hst2) with heq | ⟨_, _, hcon, _⟩
  · exact hne (Sum.inl.inj heq).symm
  · cases hcon

private theorem no_three_stars_narrow_cross {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmy : mY ≤ mX) (hmin : HasMinTargetDist X Y dstar)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hstarX : ∃ i : Fin mX, X i = .target) (hstarY : ∃ j : Fin mY, Y j = .target)
    (hnoXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (hnoYY : ¬ ∃ p : Nat, TargetSelfShiftY Y dstar p)
    (h3 : MultiTarget X Y)
    (hcross :
      (∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ TargetCrossShift X Y d₀ ∧
        ∀ d : Int, TargetCrossShift X Y d → d = d₀) ∨
      ((∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d) ∧
       (∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ → d₁ = d₂) ∧
       (∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
         TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ → d₁ = d₂))) : False := by
  have hcrX : ∀ d₁ d₂ : Int, TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ →
      d₁ = d₂ ∨
      (d₁ < 0 ∧ d₁ < (mX : Int) - mY ∧ 0 < d₂ ∧ (mX : Int) - mY < d₂) ∨
      (d₂ < 0 ∧ d₂ < (mX : Int) - mY ∧ 0 < d₁ ∧ (mX : Int) - mY < d₁) := by
    intro d₁ d₂ h1 h2
    rcases hcross with ⟨d₀, _, _, _, hu⟩ | ⟨hM0, hL, hR⟩
    · exact Or.inl ((hu d₁ h1).trans (hu d₂ h2).symm)
    · by_cases h1L : d₁ < 0
      · by_cases h2L : d₂ < 0
        · exact Or.inl (hL d₁ d₂ h1L h2L h1 h2)
        · by_cases h2R : (mX : Int) - mY < d₂
          · exact Or.inr (Or.inl ⟨h1L, by omega, by omega, h2R⟩)
          · exact absurd h2 (hM0 d₂ (by omega) (by omega))
      · by_cases h1R : (mX : Int) - mY < d₁
        · by_cases h2L : d₂ < 0
          · exact Or.inr (Or.inr ⟨h2L, by omega, by omega, h1R⟩)
          · by_cases h2R : (mX : Int) - mY < d₂
            · exact Or.inl (hR d₁ d₂ h1R h2R h1 h2)
            · exact absurd h2 (hM0 d₂ (by omega) (by omega))
        · exact absurd h1 (hM0 d₁ (by omega) (by omega))
  have hcrY : ∀ d₁ d₂ : Int, TargetCrossShift Y X d₁ → TargetCrossShift Y X d₂ →
      d₁ = d₂ ∨
      (d₁ < 0 ∧ d₁ < (mY : Int) - mX ∧ 0 < d₂ ∧ (mY : Int) - mX < d₂) ∨
      (d₂ < 0 ∧ d₂ < (mY : Int) - mX ∧ 0 < d₁ ∧ (mY : Int) - mX < d₁) := by
    intro d₁ d₂ h1 h2
    rcases hcrX (-d₁) (-d₂) (targetCrossShift_swap h1) (targetCrossShift_swap h2) with
      heq | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  have hnot_two_X : ∀ i₁ i₂ : Fin mX, i₁ ≠ i₂ → X i₁ = .target → X i₂ = .target → False :=
    fun _ _ hne h1 h2 => no_two_same_side_narrow_cross hmin hsconn hstarX hstarY hnoXX hnoYY hcrX hne h1 h2
  have hnot_two_Y : ∀ j₁ j₂ : Fin mY, j₁ ≠ j₂ → Y j₁ = .target → Y j₂ = .target → False :=
    fun _ _ hne h1 h2 => no_two_same_side_narrow_cross hmin.swap
      (fun u v hu hv => by
        have hc := (hsconn u.swap v.swap (by rw [pairAt_swap Y X]; exact hu)
          (by rw [pairAt_swap Y X]; exact hv)).swap
        rwa [u.swap_invol, v.swap_invol] at hc)
      hstarY hstarX hnoYY hnoXX hcrY hne h1 h2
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

private theorem trigger_of_R_gap {mX mY q pX : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ SelfOverlap X p)
    {d₁ d₂ : Int} (hd₁_R : (mX : Int) - mY < d₁) (hd12 : d₁ < d₂)
    (hsc1 : TargetCrossShift X Y d₁) (hsc2 : TargetCrossShift X Y d₂)
    (hgap2 : HitsGap mX mY pX d₂) :
    StraddlingCrossTrigger X Y ∨ DoubleShiftTrigger X Y := by
  by_cases hM : ∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ TargetCrossShift X Y d₀
  · left
    rcases exists_max_int_shift
        (fun d => 0 ≤ d ∧ d ≤ (mX : Int) - mY ∧ TargetCrossShift X Y d)
        (fun d h => targetCrossShift_bounds h.2.2) hM with
      ⟨d₀, ⟨hd₀_0, hd₀_M, hsc0⟩, hd₀_max⟩
    rcases exists_min_int_shift
        (fun d => (mX : Int) - mY < d ∧ TargetCrossShift X Y d)
        (fun d h => targetCrossShift_bounds h.2) ⟨d₁, hd₁_R, hsc1⟩ with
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
    have hM0 : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d :=
      fun d h1 h2 h => hM ⟨d, h1, h2, h⟩
    rcases exists_min_int_shift
        (fun d => d₁ < d ∧ TargetCrossShift X Y d)
        (fun d h => targetCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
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

section MultiTargetTriggerProof

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}

/-- Classify a multi-target pair when `X` admits a target-carrying self-shift. -/
private theorem multi_target_trigger_with_XX
    (hmin : HasMinTargetDist X Y dstar) (hstarX : ∃ i : Fin mX, X i = .target)
    (hXX : ∃ p : Nat, TargetSelfShiftX X dstar p) :
    AnyMultiTargetTrigger X Y dstar ∨ AnyMultiTargetTrigger X.reverse Y.reverse dstar := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hmin.2 (.inl i) hi
  rcases hXX with ⟨p_wit, hp_wit⟩
  rcases exists_min_nat (P := TargetSelfShiftX X dstar) ⟨p_wit, hp_wit⟩ with ⟨pX, hpX_sh, hpX_least⟩
  have hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ SelfOverlap X p :=
    targetSelfShiftX_minimal_no_short hminX hstarX hpX_sh hpX_least
  by_cases hno_pair : ∀ d₁ d₂ : Int, d₁ < d₂ →
      TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂
  · exact Or.inl (Or.inl ⟨pX, hpX_sh, hpX_min, hno_pair⟩)
  · have hbad : ∃ d₁ d₂ : Int, d₁ < d₂ ∧ TargetCrossShift X Y d₁ ∧ TargetCrossShift X Y d₂ ∧
        HitsGap mX mY pX d₁ ∧ HitsGap mX mY pX d₂ ∧ SameRegion mX mY d₁ d₂ := by
      apply Classical.byContradiction
      intro hnone
      apply hno_pair
      intro d₁ d₂ hd12 h1 h2 hg1 hg2 hsr
      exact hnone ⟨d₁, d₂, hd12, h1, h2, hg1, hg2, hsr⟩
    rcases hbad with ⟨d₁, d₂, hd12, hsc1, hsc2, hgap1, hgap2, hreg⟩
    rcases hreg with ⟨hd1_L, hd2_L⟩ | ⟨hd1_0, _, _, hd2_M⟩ | ⟨hd1_R, hd2_R⟩
    · right
      have hpX_rev_min : ∀ p : Nat, 0 < p → p < pX → ¬ SelfOverlap X.reverse p := by
        intro p hp0 hplt hfm
        exact hpX_min p hp0 hplt (by simpa [MaskedWord.reverse_reverse] using hfm.reverse)
      have htr := trigger_of_R_gap hpX_rev_min
        (show (mX : Int) - mY < (mX : Int) - mY - d₂ by omega) (by omega)
        (targetCrossShift_reverse hsc2) (targetCrossShift_reverse hsc1)
        ((hitsGap_reverse_iff mX mY pX d₁).2 hgap1)
      rcases htr with h5 | h3c
      · exact Or.inr (Or.inr (Or.inl h5))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3c)))
    · left
      rcases exists_min_int_shift
          (fun d => d₁ < d ∧ TargetCrossShift X Y d)
          (fun d h => targetCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
        ⟨d₂', ⟨hd2'_gt, hsc2'⟩, hd2'_min⟩
      have hd2'_le : d₂' ≤ d₂ := hd2'_min d₂ ⟨hd12, hsc2⟩
      refine Or.inr (Or.inl ⟨d₁, d₂', hd1_0, hd2'_gt, by omega, hsc1, hsc2', ?_, ?_⟩)
      · intro d h1 h2 hsc
        have := hd2'_min d ⟨h1, hsc⟩
        omega
      · intro p hp0 hfm
        have hp_ge : pX ≤ p := Classical.byContradiction fun hlt =>
          hpX_min p hp0 (by omega) hfm
        have hg2a := hgap2.1; have hg1b := hgap1.1; have hg1c := hgap1.2
        omega
    · left
      rcases trigger_of_R_gap hpX_min hd1_R hd12 hsc1 hsc2 hgap2 with h5 | h3c
      · exact Or.inr (Or.inr (Or.inl h5))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3c)))

/-- Classify a multi-target pair with no `X` self-shift and a unique interior target cross-shift. -/
private theorem multi_target_trigger_no_XX_with_M
    (hmy : mY ≤ mX) (hmin : HasMinTargetDist X Y dstar)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hstarX : ∃ i : Fin mX, X i = .target) (hstarY : ∃ j : Fin mY, Y j = .target)
    (h3 : MultiTarget X Y)
    (hXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (hM_uniq : ∀ d₁ d₂ : Int, 0 ≤ d₁ → d₁ ≤ (mX : Int) - mY →
      0 ≤ d₂ → d₂ ≤ (mX : Int) - mY →
      TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ → d₁ = d₂)
    {d₀ : Int} (hd0_0 : 0 ≤ d₀) (hd0_M : d₀ ≤ (mX : Int) - mY) (hsc0 : TargetCrossShift X Y d₀) :
    AnyMultiTargetTrigger X Y dstar ∨ AnyMultiTargetTrigger X.reverse Y.reverse dstar := by
  have hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j := fun j hj => hmin.2 (.inr j) hj
  have hnoXX_rev : ¬ ∃ p : Nat, TargetSelfShiftX X.reverse dstar p := fun ⟨p, hp⟩ =>
    hXX ⟨p, (@targetSelfShiftX_reverse_iff mX q dstar p X).1 hp⟩
  by_cases hR1 : ∃ d₁ : Int, (mX : Int) - mY < d₁ ∧ TargetCrossShift X Y d₁
  · left
    rcases exists_min_int_shift
        (fun d => (mX : Int) - mY < d ∧ TargetCrossShift X Y d)
        (fun d h => targetCrossShift_bounds h.2) hR1 with
      ⟨d₁, ⟨hd1_R, hsc1⟩, hd1_min⟩
    refine Or.inr (Or.inr (Or.inl ⟨d₀, d₁, hd0_0, hd0_M, hd1_R, hsc0, hsc1, ?_, ?_⟩))
    · intro d h1 h2 hsc
      by_cases hM_d : d ≤ (mX : Int) - mY
      · have := hM_uniq d₀ d hd0_0 hd0_M (by omega) hM_d hsc0 hsc; omega
      · have := hd1_min d ⟨by omega, hsc⟩; omega
    · intro p hp0 hfm
      exact (targetCrossShift_no_xx_bounds hmin hstarX hXX (by omega) hsc1).1 p hp0 hfm
  · by_cases hL1 : ∃ d₁ : Int, d₁ < 0 ∧ TargetCrossShift X Y d₁
    · right
      rcases hL1 with ⟨d₁_neg, hd1_L, hsc1_neg⟩
      have hM_uniq_rev : ∀ a b : Int, 0 ≤ a → a ≤ (mX : Int) - mY →
          0 ≤ b → b ≤ (mX : Int) - mY →
          TargetCrossShift X.reverse Y.reverse a → TargetCrossShift X.reverse Y.reverse b → a = b := by
        intro a b ha1 ha2 hb1 hb2 ha hb
        have ha' := targetCrossShift_reverse ha
        have hb' := targetCrossShift_reverse hb
        rw [MaskedWord.reverse_reverse, MaskedWord.reverse_reverse] at ha' hb'
        have h1 := hM_uniq ((mX : Int) - mY - a) ((mX : Int) - mY - b)
          (by omega) (by omega) (by omega) (by omega) ha' hb'
        omega
      rcases exists_min_int_shift
          (fun d => (mX : Int) - mY < d ∧ TargetCrossShift X.reverse Y.reverse d)
          (fun d h => targetCrossShift_bounds h.2)
          ⟨(mX : Int) - mY - d₁_neg, by omega, targetCrossShift_reverse hsc1_neg⟩ with
        ⟨dR', ⟨hdR'_R, hscR'⟩, hdR'_min⟩
      have hmin_rev := hasMinTargetDist_reverseTm hmin
      have hstarX_rev : ∃ i : Fin mX, X.reverse i = .target := by
        rcases hstarX with ⟨i, hi⟩
        refine ⟨⟨mX - 1 - i.val, by omega⟩, ?_⟩
        dsimp [MaskedWord.reverse]
        rwa [(Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i)]
      let d₀' : Int := (mX : Int) - mY - d₀
      have hsc0' : TargetCrossShift X.reverse Y.reverse d₀' := targetCrossShift_reverse hsc0
      refine Or.inr (Or.inr (Or.inl ⟨d₀', dR', by dsimp [d₀']; omega, by dsimp [d₀']; omega,
        hdR'_R, hsc0', hscR', ?_, ?_⟩))
      · intro d h1 h2 hsc
        by_cases hM_d : d ≤ (mX : Int) - mY
        · have := hM_uniq_rev d₀' d (by dsimp [d₀']; omega) (by dsimp [d₀']; omega)
            (by omega) hM_d hsc0' hsc
          omega
        · have := hdR'_min d ⟨by omega, hsc⟩; omega
      · intro p hp0 hfm
        exact (targetCrossShift_no_xx_bounds hmin_rev hstarX_rev hnoXX_rev (by omega) hscR').1 p hp0 hfm
    · left
      have huniq_d0 : ∀ d : Int, TargetCrossShift X Y d → d = d₀ := by
        intro d hsc
        by_cases hL : d < 0
        · exact absurd ⟨d, hL, hsc⟩ hL1
        · by_cases hR : (mX : Int) - mY < d
          · exact absurd ⟨d, hR, hsc⟩ hR1
          · exact hM_uniq d d₀ (by omega) (by omega) hd0_0 hd0_M hsc hsc0
      have hYY_ex : ∃ p : Nat, TargetSelfShiftY Y dstar p :=
        Classical.byContradiction fun hnoYY =>
          no_three_stars_narrow_cross hmy hmin hsconn hstarX hstarY hXX hnoYY h3
            (Or.inl ⟨d₀, hd0_0, hd0_M, hsc0, huniq_d0⟩)
      rcases hYY_ex with ⟨p_wit, hp_wit⟩
      rcases exists_min_nat (P := TargetSelfShiftY Y dstar) ⟨p_wit, hp_wit⟩ with ⟨pY, hpY_sh, hpY_least⟩
      have hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p :=
        targetSelfShiftX_minimal_no_short hminY hstarY hpY_sh hpY_least
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hXX, ⟨d₀, hd0_0, hd0_M, hsc0, huniq_d0⟩, ⟨pY, hpY_sh, hpY_min⟩⟩))))

/-- Classify a multi-target pair with no `X` self-shift and no interior target cross-shift. -/
private theorem multi_target_trigger_no_XX_no_M
    (hmy : mY ≤ mX) (hmin : HasMinTargetDist X Y dstar)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hstarX : ∃ i : Fin mX, X i = .target) (hstarY : ∃ j : Fin mY, Y j = .target)
    (h3 : MultiTarget X Y)
    (hXX : ¬ ∃ p : Nat, TargetSelfShiftX X dstar p)
    (hM0 : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ TargetCrossShift X Y d) :
    AnyMultiTargetTrigger X Y dstar ∨ AnyMultiTargetTrigger X.reverse Y.reverse dstar := by
  have hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j := fun j hj => hmin.2 (.inr j) hj
  have hnoXX_rev : ¬ ∃ p : Nat, TargetSelfShiftX X.reverse dstar p := fun ⟨p, hp⟩ =>
    hXX ⟨p, (@targetSelfShiftX_reverse_iff mX q dstar p X).1 hp⟩
  by_cases hR2 : ∃ d₁ d₂ : Int, (mX : Int) - mY < d₁ ∧ d₁ < d₂ ∧
      TargetCrossShift X Y d₁ ∧ TargetCrossShift X Y d₂
  · left
    rcases hR2 with ⟨d₁, d₂, hd1_R, hd12, hsc1, hsc2⟩
    rcases exists_min_int_shift
        (fun d => d₁ < d ∧ TargetCrossShift X Y d)
        (fun d h => targetCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
      ⟨d₂', ⟨hd2'_gt, hsc2'⟩, hd2'_min⟩
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hM0, d₁, d₂', hd1_R, hd2'_gt, hsc1, hsc2', ?_, ?_⟩)))
    · intro d h1 h2 hsc; have := hd2'_min d ⟨h1, hsc⟩; omega
    · intro p hp0 hfm
      exact (targetCrossShift_no_xx_bounds hmin hstarX hXX (by omega) hsc2').1 p hp0 hfm
  · have hR_uniq : ∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
        TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ → d₁ = d₂ := by
      intro d₁ d₂ h1 h2 hsc1 hsc2
      apply Classical.byContradiction
      intro hne
      by_cases hlt : d₁ < d₂
      · exact hR2 ⟨d₁, d₂, h1, hlt, hsc1, hsc2⟩
      · exact hR2 ⟨d₂, d₁, h2, by omega, hsc2, hsc1⟩
    by_cases hL2 : ∃ d₁ d₂ : Int, d₁ < d₂ ∧ d₂ < 0 ∧
        TargetCrossShift X Y d₁ ∧ TargetCrossShift X Y d₂
    · right
      rcases hL2 with ⟨d₁, d₂, hd12, hd2_L, hsc1, hsc2⟩
      have hM0_rev : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY →
          ¬ TargetCrossShift X.reverse Y.reverse d := by
        intro d h1 h2 hd
        have := (targetCrossShift_reverse_iff X Y ((mX : Int) - mY - d)).1
          (by have hrel : (mX : Int) - mY - ((mX : Int) - mY - d) = d := by omega
              rw [hrel]; exact hd)
        exact hM0 ((mX : Int) - mY - d) (by omega) (by omega) this
      let d₁' : Int := (mX : Int) - mY - d₂
      let d₂' : Int := (mX : Int) - mY - d₁
      rcases exists_min_int_shift
          (fun d => d₁' < d ∧ TargetCrossShift X.reverse Y.reverse d)
          (fun d h => targetCrossShift_bounds h.2)
          ⟨d₂', by dsimp [d₁', d₂']; omega, targetCrossShift_reverse hsc1⟩ with
        ⟨d_next, ⟨hd_gt, hsc_next⟩, hd_min⟩
      have hmin_rev := hasMinTargetDist_reverseTm hmin
      have hstarX_rev : ∃ i : Fin mX, X.reverse i = .target := by
        rcases hstarX with ⟨i, hi⟩
        refine ⟨⟨mX - 1 - i.val, by omega⟩, ?_⟩
        dsimp [MaskedWord.reverse]
        rwa [(Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i)]
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hM0_rev, d₁', d_next,
        by dsimp [d₁']; omega, hd_gt, targetCrossShift_reverse hsc2, hsc_next, ?_, ?_⟩)))
      · intro d h1 h2 hsc; have := hd_min d ⟨h1, hsc⟩; omega
      · intro p hp0 hfm
        exact (targetCrossShift_no_xx_bounds hmin_rev hstarX_rev hnoXX_rev (by omega) hsc_next).1 p hp0 hfm
    · left
      have hL_uniq : ∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 →
          TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ → d₁ = d₂ := by
        intro d₁ d₂ h1 h2 hsc1 hsc2
        apply Classical.byContradiction
        intro hne
        by_cases hlt : d₁ < d₂
        · exact hL2 ⟨d₁, d₂, hlt, h2, hsc1, hsc2⟩
        · exact hL2 ⟨d₂, d₁, by omega, h1, hsc2, hsc1⟩
      have hYY_ex : ∃ p : Nat, TargetSelfShiftY Y dstar p :=
        Classical.byContradiction fun hnoYY =>
          no_three_stars_narrow_cross hmy hmin hsconn hstarX hstarY hXX hnoYY h3
            (Or.inr ⟨hM0, hL_uniq, hR_uniq⟩)
      rcases hYY_ex with ⟨p_wit, hp_wit⟩
      rcases exists_min_nat (P := TargetSelfShiftY Y dstar) ⟨p_wit, hp_wit⟩ with ⟨pY, hpY_sh, hpY_least⟩
      have hpY_min : ∀ p : Nat, 0 < p → p < pY → ¬ SelfOverlap Y p :=
        targetSelfShiftX_minimal_no_short hminY hstarY hpY_sh hpY_least
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨pY, hpY_sh, hpY_min, fun d₁ d₂ hd12 hsc1 hsc2 _ _ hsame => by
          have h1 := targetCrossShift_swap hsc1
          have h2 := targetCrossShift_swap hsc2
          rcases hsame with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
          · by_cases hm1 : -d₁ ≤ (mX : Int) - mY
            · exact hM0 (-d₁) (by omega) hm1 h1
            · by_cases hm2 : -d₂ ≤ (mX : Int) - mY
              · exact hM0 (-d₂) (by omega) hm2 h2
              · have := hR_uniq (-d₁) (-d₂) (by omega) (by omega) h1 h2; omega
          · omega
          · by_cases hm1 : 0 ≤ -d₁
            · exact hM0 (-d₁) hm1 (by omega) h1
            · by_cases hm2 : 0 ≤ -d₂
              · exact hM0 (-d₂) hm2 (by omega) h2
              · have := hL_uniq (-d₁) (-d₂) (by omega) (by omega) h1 h2; omega⟩))))

/-- Classify any multi-target pair (`|S| ≥ 3`, `mY ≤ mX`) into one of six contraction triggers up to reversal. -/
theorem multi_target_trigger
    (hmy : mY ≤ mX) (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX) (hmY : 2 * dstar + 1 ≤ mY)
    (hmin : HasMinTargetDist X Y dstar)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hstarX : ∃ i : Fin mX, X i = .target) (hstarY : ∃ j : Fin mY, Y j = .target)
    (h3 : MultiTarget X Y) :
    AnyMultiTargetTrigger X Y dstar ∨ AnyMultiTargetTrigger X.reverse Y.reverse dstar := by
  let _ := hd1; let _ := hmX; let _ := hmY
  by_cases hXX : ∃ p : Nat, TargetSelfShiftX X dstar p
  · exact multi_target_trigger_with_XX hmin hstarX hXX
  · by_cases hM2 : ∃ d₁ d₂ : Int, 0 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ (mX : Int) - mY ∧
        TargetCrossShift X Y d₁ ∧ TargetCrossShift X Y d₂
    · left
      rcases hM2 with ⟨d₁, d₂, hd1_0, hd12, hd2_M, hsc1, hsc2⟩
      rcases exists_min_int_shift
          (fun d => d₁ < d ∧ TargetCrossShift X Y d)
          (fun d h => targetCrossShift_bounds h.2) ⟨d₂, hd12, hsc2⟩ with
        ⟨d₂', ⟨hd2'_gt, hsc2'⟩, hd2'_min⟩
      have hd2'_le : d₂' ≤ d₂ := hd2'_min d₂ ⟨hd12, hsc2⟩
      refine Or.inr (Or.inl ⟨d₁, d₂', hd1_0, hd2'_gt, by omega, hsc1, hsc2', ?_, ?_⟩)
      · intro d h1 h2 hsc; have := hd2'_min d ⟨h1, hsc⟩; omega
      · intro p hp0 hfm
        refine ⟨(targetCrossShift_no_xx_bounds hmin hstarX hXX (by omega) hsc2').1 p hp0 hfm,
          (targetCrossShift_no_xx_bounds hmin hstarX hXX hd1_0 hsc1).2 (by omega) p hp0 hfm⟩
    · have hM_uniq : ∀ d₁ d₂ : Int, 0 ≤ d₁ → d₁ ≤ (mX : Int) - mY →
          0 ≤ d₂ → d₂ ≤ (mX : Int) - mY →
          TargetCrossShift X Y d₁ → TargetCrossShift X Y d₂ → d₁ = d₂ := by
        intro d₁ d₂ ha1 ha2 hb1 hb2 h1 h2
        apply Classical.byContradiction
        intro hne
        by_cases hlt : d₁ < d₂
        · exact hM2 ⟨d₁, d₂, ha1, hlt, hb2, h1, h2⟩
        · exact hM2 ⟨d₂, d₁, hb1, by omega, ha2, h2, h1⟩
      by_cases hM1 : ∃ d₀ : Int, 0 ≤ d₀ ∧ d₀ ≤ (mX : Int) - mY ∧ TargetCrossShift X Y d₀
      · rcases hM1 with ⟨d₀, hd0_0, hd0_M, hsc0⟩
        exact multi_target_trigger_no_XX_with_M hmy hmin hsconn hstarX hstarY h3 hXX hM_uniq hd0_0 hd0_M hsc0
      · exact multi_target_trigger_no_XX_no_M hmy hmin hsconn hstarX hstarY h3 hXX
          (fun d h1 h2 h => hM1 ⟨d, h1, h2, h⟩)

end MultiTargetTriggerProof

end WordOverlapProofs.Pair

