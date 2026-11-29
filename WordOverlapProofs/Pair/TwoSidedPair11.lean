/-
  Two-Sided `1+1` (`|S ∩ X| = 1 ∧ |S ∩ Y| = 1`, `?`-free, Square Regime 2 `m ≥ 2*d* + 3`,
  `1 ≤ d*`) foundations and reduction, together with the exact Multi-Star Trigger Lemma:

    1. Part 1 (`TwoSided11Inv` & `two_sided_11_normalize`): normalizes any `?`-free `1+1`
       square configuration via swap and simultaneous reverse+swap so that the unique star of
       `Y` sits at `Y[d*]`, the unique star of `X` sits at `X[d* + delta₀]` (`1 ≤ delta₀ ≤ m - 2*d* - 1`),
       and `FullMatchCross X Y delta₀` holds.
    2. Part 2: Exact full-match bounds `ts11_no_wide_yy`, `ts11_no_wide_xy_pos`,
       `ts11_xx_bounds`, and `ts11_yx_bounds`.
    3. Part 3 (`superW`, `BlocksDisp11`, `ts11_blocks2_to_disp`, `ts11_short_disp_at_most_one`):
       embeds `(X, Y)` into the single-star superword `P · V · Q` of length `m + delta₀`,
       proving every blocking shift maps to a valid displacement `t ∈ [1, m - 1 - d*]` and
       at most one colour can be blocked at short displacements `1 ≤ t ≤ d*`.
    4. Part 4 (`ts11_small_delta_not_reach`, `ts11_large_delta_forces_yx`): proves exact
       reachability isolation when `delta₀ ≤ d* + 1` and `2*(d* + delta₀) + 2 ≤ m`, and
       forces a tight minimal `YX(r₀)` full-match (`m - d* ≤ r₀ + delta₀ ≤ m`) when
       `delta₀ ≥ d* + 2`.
    5. Part 5 (`multi_star_trigger`): proves that any connected two-sided configuration
       with `|S| ≥ 3` triggers either a star-aligning `XX`/`YY` shift in `[d* + 1, m - 2*d* - 1]`
       or two distinct same-direction star-aligning cross shifts (`XY` or `YX`).

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.CrossOverlap
import WordOverlapProofs.Pair.SingleStarClose
import WordOverlapProofs.Pair.VisibilityBridge

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_ts11 {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_ts11 {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_ts11 {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

private theorem fullMatchCross_congr {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {d₁ d₂ : Int} (h : d₁ = d₂) (hfc : FullMatchCross X Y d₁) : FullMatchCross X Y d₂ :=
  h ▸ hfc

/-! ### Part 1: Normalization (`TwoSided11Inv` and `two_sided_11_normalize`) -/

/-- Canonical normalized invariant for a `?`-free `1+1` square pair `(X, Y)` in Regime 2:
    unique `*` of `Y` at `dstar`, unique `*` of `X` at `dstar + delta₀` (`delta₀ ≥ 1`),
    and star-aligning cross full-match `FullMatchCross X Y delta₀`. -/
structure TwoSided11Inv {m q : Nat} (X Y : PWord m q) (dstar delta₀ : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hm : 2 * dstar + 3 ≤ m
  hdelta_pos : 1 ≤ delta₀
  hdelta_le : delta₀ ≤ m - 2 * dstar - 1
  hstarY : ∀ j : Fin m, Y j = .star ↔ j.val = dstar
  hstarX : ∀ i : Fin m, X i = .star ↔ i.val = dstar + delta₀
  hfc0 : FullMatchCross X Y delta₀
  hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark
  hreach : ∀ u : VSlot m m,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    Reach2 X Y dstar u
  hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c → ColorConn X Y c u v

private def swapSlot11 {m : Nat} : VSlot m m → VSlot m m
  | .inl i => .inr i
  | .inr j => .inl j

private theorem swapSlot11_invol {m : Nat} (w : VSlot m m) : swapSlot11 (swapSlot11 w) = w := by
  cases w <;> rfl

private theorem pairAt_swap_11 {m q : Nat} (X Y : PWord m q) (w : VSlot m m) :
    pairAt Y X (swapSlot11 w) = pairAt X Y w := by
  cases w <;> rfl

private theorem fullMatchEdge_swap_11 {m q : Nat} {X Y : PWord m q}
    {a b : VSlot m m} (he : FullMatchEdge X Y a b) :
    FullMatchEdge Y X (swapSlot11 a) (swapSlot11 b) := by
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

private theorem hasMinStarDist2_swap_11 {m q dstar : Nat} {X Y : PWord m q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 Y X dstar := by
  constructor
  · rcases hmin.1 with ⟨v, hvst, hvd⟩
    cases v with
    | inl i => exact ⟨.inr i, hvst, hvd⟩
    | inr j => exact ⟨.inl j, hvst, hvd⟩
  · intro v hv
    cases v with
    | inl j => exact hmin.2 (.inr j) hv
    | inr i => exact hmin.2 (.inl i) hv

private theorem starConn_swap_11 {m q : Nat} {X Y : PWord m q} {u v : VSlot m m}
    (hs : StarConn X Y u v) : StarConn Y X (swapSlot11 u) (swapSlot11 v) := by
  induction hs with
  | refl ha => exact StarConn.refl _ (by rw [pairAt_swap_11]; exact ha)
  | step _ he hst ih =>
    exact StarConn.step ih (fullMatchEdge_swap_11 he) (by rw [pairAt_swap_11]; exact hst)

private theorem reach2_swap_11 {m q dstar : Nat} {X Y : PWord m q} {u : VSlot m m}
    (hr : Reach2 X Y dstar u) : Reach2 Y X dstar (swapSlot11 u) := by
  induction hr with
  | shell a hnq hle =>
    refine Reach2.shell _ (by rw [pairAt_swap_11]; exact hnq) ?_
    cases a <;> exact hle
  | step a b _ he hnq ih =>
    exact Reach2.step _ _ ih (fullMatchEdge_swap_11 he) (by rw [pairAt_swap_11]; exact hnq)

private theorem colorConn_swap_11 {m q : Nat} {X Y : PWord m q} {c : Fin q} {u v : VSlot m m}
    (hc : ColorConn X Y c u v) :
    ColorConn Y X c (swapSlot11 u) (swapSlot11 v) := by
  induction hc with
  | refl ha => exact ColorConn.refl _ (by rw [pairAt_swap_11]; exact ha)
  | step _ he hw ih =>
    exact ColorConn.step ih (fullMatchEdge_swap_11 he) (by rw [pairAt_swap_11]; exact hw)

private def revSlot11 (m : Nat) : VSlot m m → VSlot m m
  | .inl i => .inl ⟨m - 1 - i.val, by omega⟩
  | .inr j => .inr ⟨m - 1 - j.val, by omega⟩

private theorem revSlot11_invol {m : Nat} (w : VSlot m m) : revSlot11 m (revSlot11 m w) = w := by
  cases w with
  | inl i => dsimp [revSlot11]; congr 1; apply Fin.ext; dsimp; omega
  | inr j => dsimp [revSlot11]; congr 1; apply Fin.ext; dsimp; omega

private theorem pairAt_reverse_11 {m q : Nat} (X Y : PWord m q) (w : VSlot m m) :
    pairAt X.reverse Y.reverse (revSlot11 m w) = pairAt X Y w := by
  cases w with
  | inl i => dsimp [revSlot11, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
  | inr j => dsimp [revSlot11, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem fullMatchEdge_reverse_11 {m q : Nat} {X Y : PWord m q} {a b : VSlot m m}
    (he : FullMatchEdge X Y a b) :
    FullMatchEdge X.reverse Y.reverse (revSlot11 m a) (revSlot11 m b) := by
  rcases he with ⟨ia, ib, p, hp0, hfm, hi, hpair⟩ |
      ⟨ja, jb, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inl ⟨⟨m - 1 - ib.val, by omega⟩, ⟨m - 1 - ia.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
      by dsimp; omega, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨⟨m - 1 - jb.val, by omega⟩, ⟨m - 1 - ja.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
      by dsimp; omega, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨⟨m - 1 - i.val, by omega⟩, ⟨m - 1 - j.val, by omega⟩, -delta, ?_, by dsimp; omega, ?_⟩)
    · constructor
      · intro _ h0; exact hfc.1 rfl (by omega)
      · intro x hx y hy hrel'
        dsimp [PWord.reverse]
        exact hfc.2 (m - 1 - x) (by omega) (m - 1 - y) (by omega) (by omega)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

private theorem hasMinStarDist2_reverse_11 {m q dstar : Nat} {X Y : PWord m q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 X.reverse Y.reverse dstar := by
  have hdist : ∀ w : VSlot m m, vslotDist2 m m (revSlot11 m w) = vslotDist2 m m w := fun w => by
    cases w with
    | inl i => exact slotDist_reverse i
    | inr j => exact slotDist_reverse j
  constructor
  · rcases hmin.1 with ⟨v, hvst, hvd⟩
    exact ⟨revSlot11 m v, by rw [pairAt_reverse_11]; exact hvst, by rw [hdist]; exact hvd⟩
  · intro v hv
    have hv' : pairAt X Y (revSlot11 m v) = .star := by
      rw [← pairAt_reverse_11 X Y (revSlot11 m v), revSlot11_invol]; exact hv
    have hd := hmin.2 (revSlot11 m v) hv'
    rw [← hdist (revSlot11 m v), revSlot11_invol] at hd
    exact hd

private theorem reach2_reverse_11 {m q dstar : Nat} {X Y : PWord m q} {u : VSlot m m}
    (hr : Reach2 X Y dstar u) : Reach2 X.reverse Y.reverse dstar (revSlot11 m u) := by
  induction hr with
  | shell a hnq hle =>
    refine Reach2.shell _ (by rw [pairAt_reverse_11]; exact hnq) ?_
    cases a with
    | inl i => dsimp [revSlot11, vslotDist2] at hle ⊢; rw [slotDist_reverse]; exact hle
    | inr j => dsimp [revSlot11, vslotDist2] at hle ⊢; rw [slotDist_reverse]; exact hle
  | step a b _ he hnq ih =>
    exact Reach2.step _ _ ih (fullMatchEdge_reverse_11 he) (by rw [pairAt_reverse_11]; exact hnq)

private theorem colorConn_reverse_11 {m q : Nat} {X Y : PWord m q} {c : Fin q} {u v : VSlot m m}
    (hc : ColorConn X Y c u v) :
    ColorConn X.reverse Y.reverse c (revSlot11 m u) (revSlot11 m v) := by
  induction hc with
  | refl ha => exact ColorConn.refl _ (by rw [pairAt_reverse_11]; exact ha)
  | step _ he hw ih =>
    exact ColorConn.step ih (fullMatchEdge_reverse_11 he) (by rw [pairAt_reverse_11]; exact hw)

private theorem two_sided_11_norm_ordered {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    {c₀ c₁ c₂ c₃ : Fin q}
    (hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃)
    {i₀ j₀ : Fin m}
    (hunqX : ∀ i : Fin m, X i = .star ↔ i = i₀)
    (hunqY : ∀ j : Fin m, Y j = .star ↔ j = j₀)
    (hlt : j₀.val < i₀.val)
    (hfc : FullMatchCross X Y ((i₀.val : Int) - (j₀.val : Int))) :
    ∃ (X' Y' : PWord m q) (delta₀ : Nat),
      TwoSided11Inv X' Y' dstar delta₀ c₀ c₁ c₂ c₃ ∧
      Blocks2 X' Y' c₀ ∧ Blocks2 X' Y' c₁ ∧ Blocks2 X' Y' c₂ ∧ Blocks2 X' Y' c₃ := by
  have hdi : dstar ≤ slotDist m i₀ := hmin.2 (.inl i₀) ((hunqX i₀).mpr rfl)
  have hdj : dstar ≤ slotDist m j₀ := hmin.2 (.inr j₀) ((hunqY j₀).mpr rfl)
  dsimp [slotDist] at hdi hdj
  have hcase : j₀.val = dstar ∨ i₀.val = m - 1 - dstar := by
    rcases hmin.1 with ⟨v, hvst, hvd⟩
    cases v with
    | inl i =>
      have heq : i = i₀ := (hunqX i).mp hvst
      subst heq
      dsimp [vslotDist2, slotDist] at hvd
      omega
    | inr j =>
      have heq : j = j₀ := (hunqY j).mp hvst
      subst heq
      dsimp [vslotDist2, slotDist] at hvd
      omega
  rcases hcase with hjd | hid
  · refine ⟨X, Y, i₀.val - j₀.val, ?_, hb0, hb1, hb2, hb3⟩
    refine ⟨hd1, hm, by omega, by omega, ?_, ?_, ?_, hnq, hreach, hcolconn⟩
    · intro j; constructor
      · intro hj; exact (congrArg Fin.val ((hunqY j).mp hj)).trans hjd
      · intro hj; exact (hunqY j).mpr (Fin.ext (hj.trans hjd.symm))
    · intro i; constructor
      · intro hi; have := congrArg Fin.val ((hunqX i).mp hi); omega
      · intro hi; exact (hunqX i).mpr (Fin.ext (by omega))
    · exact fullMatchCross_congr (by omega) hfc
  · let X' := Y.reverse
    let Y' := X.reverse
    let delta₀ := i₀.val - j₀.val
    refine ⟨X', Y', delta₀, ?_, blocks2_swap (blocks2_reverse hb0),
      blocks2_swap (blocks2_reverse hb1), blocks2_swap (blocks2_reverse hb2),
      blocks2_swap (blocks2_reverse hb3)⟩
    refine ⟨hd1, hm, by dsimp [delta₀]; omega, by dsimp [delta₀]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp [Y', PWord.reverse]
      constructor
      · intro hj
        have := congrArg Fin.val ((hunqX ⟨m - 1 - j.val, by omega⟩).mp hj)
        dsimp at this; omega
      · intro hj
        exact (hunqX ⟨m - 1 - j.val, by omega⟩).mpr (Fin.ext (by dsimp; omega))
    · intro i
      dsimp [X', PWord.reverse, delta₀]
      constructor
      · intro hi
        have := congrArg Fin.val ((hunqY ⟨m - 1 - i.val, by omega⟩).mp hi)
        dsimp at this; omega
      · intro hi
        exact (hunqY ⟨m - 1 - i.val, by omega⟩).mpr (Fin.ext (by dsimp; omega))
    · constructor
      · intro _ h0; dsimp [delta₀] at h0; omega
      · intro x hx y hy hrel
        dsimp [X', Y', PWord.reverse, delta₀] at hrel ⊢
        exact (hfc.2 (m - 1 - y) (by omega) (m - 1 - x) (by omega) (by omega)).symm
    · intro u
      have hu : u = swapSlot11 (revSlot11 m (revSlot11 m (swapSlot11 u))) := by
        rw [revSlot11_invol, swapSlot11_invol]
      rw [hu, pairAt_swap_11, pairAt_reverse_11]
      exact hnq _
    · intro u hu
      have hu' : u = swapSlot11 (revSlot11 m (revSlot11 m (swapSlot11 u))) := by
        rw [revSlot11_invol, swapSlot11_invol]
      rw [hu'] at hu ⊢
      rw [pairAt_swap_11, pairAt_reverse_11] at hu
      exact reach2_swap_11 (reach2_reverse_11 (hreach _ hu))
    · intro c hc0 hc1 hc2 hc3 u v hu hv
      have hu' : u = swapSlot11 (revSlot11 m (revSlot11 m (swapSlot11 u))) := by
        rw [revSlot11_invol, swapSlot11_invol]
      have hv' : v = swapSlot11 (revSlot11 m (revSlot11 m (swapSlot11 v))) := by
        rw [revSlot11_invol, swapSlot11_invol]
      rw [hu'] at hu ⊢
      rw [hv'] at hv ⊢
      rw [pairAt_swap_11, pairAt_reverse_11] at hu hv
      exact colorConn_swap_11 (colorConn_reverse_11 (hcolconn c hc0 hc1 hc2 hc3 _ _ hu hv))

/-- Normalize any `?`-free `1+1` square configuration in Regime 2 into canonical `TwoSided11Inv`. -/
theorem two_sided_11_normalize {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃)
    (hunqX : ∃ i₀ : Fin m, ∀ i : Fin m, X i = .star ↔ i = i₀)
    (hunqY : ∃ j₀ : Fin m, ∀ j : Fin m, Y j = .star ↔ j = j₀) :
    ∃ (X' Y' : PWord m q) (delta₀ : Nat),
      TwoSided11Inv X' Y' dstar delta₀ c₀ c₁ c₂ c₃ ∧
      Blocks2 X' Y' c₀ ∧ Blocks2 X' Y' c₁ ∧ Blocks2 X' Y' c₂ ∧ Blocks2 X' Y' c₃ := by
  rcases hunqX with ⟨i₀, hi₀⟩
  rcases hunqY with ⟨j₀, hj₀⟩
  rcases starConn_exists_star_cross hsconn ⟨i₀, (hi₀ i₀).mpr rfl⟩ ⟨j₀, (hj₀ j₀).mpr rfl⟩ with
    ⟨delta, i, j, hfc, hrel, hXi, hYj⟩
  have hieq : i = i₀ := (hi₀ i).mp hXi
  have hjeq : j = j₀ := (hj₀ j).mp hYj
  subst hieq
  subst hjeq
  have hne0 : delta ≠ 0 := hfc.1 rfl
  have hne_ij : i.val ≠ j.val := by omega
  by_cases hlt : j.val < i.val
  · exact two_sided_11_norm_ordered hd1 hm hmin hnq hreach hcolconn hb0 hb1 hb2 hb3 hi₀ hj₀ hlt
      (fullMatchCross_congr (by omega) hfc)
  · have hlt' : i.val < j.val := by omega
    have hfc_sw : FullMatchCross Y X ((j.val : Int) - (i.val : Int)) :=
      ⟨fun _ h0 => by omega,
       fun y hy x hx hrel' => (hfc.2 x hx y hy (by omega)).symm⟩
    refine two_sided_11_norm_ordered hd1 hm (hasMinStarDist2_swap_11 hmin) ?_ ?_ ?_
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3) hj₀ hi₀ hlt' hfc_sw
    · intro u
      rw [← swapSlot11_invol u, pairAt_swap_11]
      exact hnq _
    · intro u hu
      rw [← swapSlot11_invol u] at hu ⊢
      rw [pairAt_swap_11] at hu
      exact reach2_swap_11 (hreach _ hu)
    · intro c hc0 hc1 hc2 hc3 u v hu hv
      rw [← swapSlot11_invol u] at hu ⊢
      rw [← swapSlot11_invol v] at hv ⊢
      rw [pairAt_swap_11] at hu hv
      exact colorConn_swap_11 (hcolconn c hc0 hc1 hc2 hc3 _ _ hu hv)

/-! ### Part 2: Exact `1+1` Full-Match No-Go Lemmas -/

private theorem twoSided11Inv_hasMin {m q dstar delta₀ : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : TwoSided11Inv X Y dstar delta₀ c₀ c₁ c₂ c₃) :
    ∀ u : VSlot m m, pairAt X Y u = .star → dstar ≤ vslotDist2 m m u := by
  intro u hu
  cases u with
  | inl i =>
    have hi := (hinv.hstarX i).mp hu
    have hdelta_le := hinv.hdelta_le
    have hm := hinv.hm
    dsimp [vslotDist2, slotDist]
    omega
  | inr j =>
    have hj := (hinv.hstarY j).mp hu
    have hm := hinv.hm
    dsimp [vslotDist2, slotDist]
    omega

/-- Under `hstarY`, `Y` cannot have a `FullMatch1` period `< m - dstar`. -/
theorem ts11_no_wide_yy {m q dstar p : Nat} {Y : PWord m q}
    (hstarY : ∀ j : Fin m, Y j = .star ↔ j.val = dstar)
    (hp0 : 0 < p) (hfm : FullMatch1 Y p) :
    m - dstar ≤ p := by
  apply Classical.byContradiction
  intro hlt
  have hdp : dstar + p < m := by omega
  have h1 := hfm dstar hdp
  have hst : Y ⟨dstar, by omega⟩ = .star := (hstarY ⟨dstar, by omega⟩).mpr rfl
  rw [hst] at h1
  have h2 := (hstarY ⟨dstar + p, hdp⟩).mp h1.symm
  dsimp at h2
  omega

/-- Under `hstarX` and `hstarY`, any distinct positive cross full match has width `≤ dstar`. -/
theorem ts11_no_wide_xy_pos {m q dstar delta₀ : Nat} {X Y : PWord m q}
    (hm : 2 * dstar + 3 ≤ m)
    (hstarY : ∀ j : Fin m, Y j = .star ↔ j.val = dstar)
    (hstarX : ∀ i : Fin m, X i = .star ↔ i.val = dstar + delta₀)
    {delta : Int} (hpos : 0 < delta) (hne : delta ≠ (delta₀ : Int))
    (hfc : FullMatchCross X Y delta) :
    crossWidth m m delta ≤ dstar := by
  apply Classical.byContradiction
  intro hlt
  dsimp [crossWidth] at hlt
  have hdx : dstar + delta.toNat < m := by omega
  have heq := hfc.2 (dstar + delta.toNat) hdx dstar (by omega) (by omega)
  have hst : Y ⟨dstar, by omega⟩ = .star := (hstarY ⟨dstar, by omega⟩).mpr rfl
  rw [hst] at heq
  have hx := (hstarX ⟨dstar + delta.toNat, hdx⟩).mp heq
  dsimp at hx
  omega

/-- Under `hstarX`, any `FullMatch1 X p` (`0 < p < m`) clears both sides of `dstar + delta₀`. -/
theorem ts11_xx_bounds {m q dstar delta₀ p : Nat} {X : PWord m q}
    (hdelta_le : delta₀ ≤ m - 2 * dstar - 1) (hm : 2 * dstar + 3 ≤ m)
    (hstarX : ∀ i : Fin m, X i = .star ↔ i.val = dstar + delta₀)
    (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    dstar + delta₀ < p ∧ m - 1 - (dstar + delta₀) < p := by
  constructor
  · apply Classical.byContradiction
    intro hle
    have hid : (dstar + delta₀) - p + p = dstar + delta₀ := by omega
    have hb : (dstar + delta₀) - p + p < m := by omega
    have h1 := hfm ((dstar + delta₀) - p) hb
    have hidx : (⟨(dstar + delta₀) - p + p, hb⟩ : Fin m) = ⟨dstar + delta₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    have hst : X ⟨dstar + delta₀, by omega⟩ = .star := (hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl
    rw [hst] at h1
    have h2 := (hstarX ⟨(dstar + delta₀) - p, by omega⟩).mp h1
    dsimp at h2
    omega
  · apply Classical.byContradiction
    intro hle
    have hb : dstar + delta₀ + p < m := by omega
    have h1 := hfm (dstar + delta₀) hb
    have hst : X ⟨dstar + delta₀, by omega⟩ = .star := (hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl
    rw [hst] at h1
    have h2 := (hstarX ⟨dstar + delta₀ + p, hb⟩).mp h1.symm
    dsimp at h2
    omega

/-- Under `hstarX` and `hstarY`, any negative cross full match `-(r : Int)` (`1 ≤ r < m`)
    avoids aligning either unique star inside the overlap. -/
theorem ts11_yx_bounds {m q dstar delta₀ r : Nat} {X Y : PWord m q}
    (hdelta_pos : 1 ≤ delta₀) (hm : 2 * dstar + 3 ≤ m)
    (hstarY : ∀ j : Fin m, Y j = .star ↔ j.val = dstar)
    (hstarX : ∀ i : Fin m, X i = .star ↔ i.val = dstar + delta₀)
    (hr1 : 1 ≤ r) (hfc : FullMatchCross X Y (-(r : Int))) :
    m - (dstar + delta₀) ≤ r ∧ dstar < r := by
  constructor
  · apply Classical.byContradiction
    intro hlt
    have heq := hfc.2 (dstar + delta₀) (by omega) (dstar + delta₀ + r) (by omega) (by omega)
    have hst : X ⟨dstar + delta₀, by omega⟩ = .star := (hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl
    rw [hst] at heq
    have hy := (hstarY ⟨dstar + delta₀ + r, by omega⟩).mp heq.symm
    dsimp at hy
    omega
  · apply Classical.byContradiction
    intro hle
    have heq := hfc.2 (dstar - r) (by omega) dstar (by omega) (by omega)
    have hst : Y ⟨dstar, by omega⟩ = .star := (hstarY ⟨dstar, by omega⟩).mpr rfl
    rw [hst] at heq
    have hx := (hstarX ⟨dstar - r, by omega⟩).mp heq
    dsimp at hx
    omega

/-! ### Part 3: Merged Superword `superW` and Short-Displacement Ceiling -/

/-- Merged single-star superword `W = P · V · Q` of length `m + delta₀`. -/
def superW {m q : Nat} (X Y : PWord m q) (delta₀ : Nat) : PWord (m + delta₀) q :=
  fun k =>
    if h : k.val < m then X ⟨k.val, h⟩
    else if h' : k.val - delta₀ < m then Y ⟨k.val - delta₀, h'⟩
    else .qmark

theorem superW_eq_X {m q delta₀ : Nat} {X Y : PWord m q}
    (k : Nat) (hk : k < m) :
    superW X Y delta₀ ⟨k, by omega⟩ = X ⟨k, hk⟩ := by
  simp [superW, hk]

theorem superW_eq_Y {m q delta₀ : Nat} {X Y : PWord m q}
    (hfc0 : FullMatchCross X Y delta₀) (j : Nat) (hj : j < m) :
    superW X Y delta₀ ⟨j + delta₀, by omega⟩ = Y ⟨j, hj⟩ := by
  dsimp [superW]
  split
  · rename_i hlt
    exact hfc0.2 (j + delta₀) hlt j hj (by omega)
  · split
    · congr 1
      exact Fin.ext (by dsimp; omega)
    · rename_i hnot
      exfalso
      apply hnot
      omega

/-- Displacement-indexed blocking predicate on normalized `1+1` pairs: `t` measures the
    shift distance inside `superW X Y delta₀`. -/
def BlocksDisp11 {m q : Nat} (X Y : PWord m q) (delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  Blocks1 X c t ∨
  Blocks1 Y c t ∨
  BlocksCross X Y c ((delta₀ + t : Nat) : Int) ∨
  BlocksCross X Y c ((delta₀ : Int) - (t : Int))

/-- Every `Blocks2` colour under `TwoSided11Inv` has a blocking displacement `t ∈ [1, m - 1 - dstar]`. -/
theorem ts11_blocks2_to_disp {m q dstar delta₀ : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : TwoSided11Inv X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hb : Blocks2 X Y c) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ m - 1 - dstar ∧ BlocksDisp11 X Y delta₀ c t := by
  have hm := hinv.hm
  have hdelta_le := hinv.hdelta_le
  have hmin := twoSided11Inv_hasMin hinv
  have hminX : ∀ i : Fin m, X i = .star → dstar ≤ slotDist m i := fun i hi => hmin (.inl i) hi
  have hminY : ∀ j : Fin m, Y j = .star → dstar ≤ slotDist m j := fun j hj => hmin (.inr j) hj
  rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
  · have hs_le := blocks1_le_sub_dstar hbX hminX
    exact ⟨s, hbX.1, hs_le, Or.inl hbX⟩
  · have hs_le := blocks1_le_sub_dstar hbY hminY
    exact ⟨s, hbY.1, hs_le, Or.inr (Or.inl hbY)⟩
  · by_cases hgt : (delta₀ : Int) < delta
    · let t : Nat := (delta - (delta₀ : Int)).toNat
      have ht1 : 1 ≤ t := by dsimp [t]; omega
      have hdeq : ((delta₀ + t : Nat) : Int) = delta := by dsimp [t]; omega
      have ht_le : t ≤ m - 1 - dstar := by
        rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, _⟩ | ⟨_, hyst⟩⟩
        · have hxd := (hinv.hstarX ⟨x, hx⟩).mp hxst
          dsimp at hxd
          omega
        · have hyd := (hinv.hstarY ⟨y, hy⟩).mp hyst
          dsimp at hyd
          omega
      exact ⟨t, ht1, ht_le, Or.inr (Or.inr (Or.inl (hdeq ▸ hbC)))⟩
    · by_cases heq : delta = (delta₀ : Int)
      · exfalso
        rcases hbC.2 with ⟨x, hx, y, hy, hrel, hpair⟩
        have hfm := hinv.hfc0.2 x hx y hy (by omega)
        rcases hpair with ⟨hxst, hyc⟩ | ⟨hxc, hyst⟩
        · rw [hxst, hyc] at hfm; exact sym_star_ne_col_ts11 hfm
        · rw [hxc, hyst] at hfm; exact sym_col_ne_star_ts11 hfm
      · let t : Nat := ((delta₀ : Int) - delta).toNat
        have ht1 : 1 ≤ t := by dsimp [t]; omega
        have hdeq : (delta₀ : Int) - (t : Int) = delta := by dsimp [t]; omega
        have ht_le : t ≤ m - 1 - dstar := by
          rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, _⟩ | ⟨_, hyst⟩⟩
          · have hxd := (hinv.hstarX ⟨x, hx⟩).mp hxst
            dsimp at hxd
            omega
          · have hyd := (hinv.hstarY ⟨y, hy⟩).mp hyst
            dsimp at hyd
            omega
        exact ⟨t, ht1, ht_le, Or.inr (Or.inr (Or.inr (hdeq ▸ hbC)))⟩

private theorem blocks1_of_rel_ts11 {L q dstar t : Nat} {V : PWord L q} {col : Fin q}
    (hminV : ∀ k : Fin L, V k = .star → dstar ≤ slotDist L k)
    (hstarV : ∃ k : Fin L, V k = .star)
    (ht1 : 1 ≤ t) (htd : t ≤ dstar) (hL : 2 * dstar + 1 ≤ L)
    (hrel : ∀ (j : Nat) (hj : j + t < L),
      V ⟨j, by omega⟩ ≠ .qmark ∧
      V ⟨j + t, hj⟩ ≠ .qmark ∧
      (V ⟨j, by omega⟩ = V ⟨j + t, hj⟩ ∨
        (V ⟨j, by omega⟩ = .star ∧ V ⟨j + t, hj⟩ = .col col) ∨
        (V ⟨j, by omega⟩ = .col col ∧ V ⟨j + t, hj⟩ = .star))) :
    Blocks1 V col t := by
  refine ⟨ht1, by omega, hrel, ?_⟩
  apply Classical.byContradiction
  intro hno
  have hfm : FullMatch1 V t := by
    intro j hj
    rcases (hrel j hj).2.2 with heq | hsc | hcs
    · exact heq
    · exact absurd ⟨j, hj, Or.inl hsc⟩ hno
    · exact absurd ⟨j, hj, Or.inr hcs⟩ hno
  exact fullMatch1_no_short_period_of_star hminV hstarV ht1 htd hfm

private theorem blocksDisp11_to_vcore {m q dstar delta₀ t : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : TwoSided11Inv X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht1 : 1 ≤ t) (htd : t ≤ dstar)
    (hb : BlocksDisp11 X Y delta₀ c t) :
    Blocks1 (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by have := hinv.hm; omega⟩) c t := by
  have hm := hinv.hm
  have hdelta_le := hinv.hdelta_le
  let Vcore : PWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
  have hminV : ∀ k : Fin (2 * dstar + 1), Vcore k = .star → dstar ≤ slotDist (2 * dstar + 1) k := by
    intro k hk
    have hkd := (hinv.hstarY ⟨k.val, by omega⟩).mp hk
    dsimp [slotDist] at hkd ⊢
    omega
  have hstarV : ∃ k : Fin (2 * dstar + 1), Vcore k = .star :=
    ⟨⟨dstar, by omega⟩, (hinv.hstarY ⟨dstar, by omega⟩).mpr rfl⟩
  apply blocks1_of_rel_ts11 hminV hstarV ht1 htd (Nat.le_refl _)
  intro j hj
  rcases hb with hbX | hbY | hbC | hbC
  · have hj' : delta₀ + j + t < m := by omega
    have h1 := hinv.hfc0.2 (delta₀ + j) (by omega) j (by omega) (by omega)
    have h2 := hinv.hfc0.2 (delta₀ + j + t) hj' (j + t) (by omega) (by omega)
    have hrel := hbX.2.2.1 (delta₀ + j) hj'
    dsimp [Vcore]
    rw [← h1, ← h2]
    exact hrel
  · have hj' : j + t < m := by omega
    exact hbY.2.2.1 j hj'
  · have hx' : delta₀ + t + j < m := by omega
    have h1 := hinv.hfc0.2 (delta₀ + t + j) hx' (j + t) (by omega) (by omega)
    have hrel := hbC.1 (delta₀ + t + j) hx' j (by omega) (by omega)
    rcases hrel with ⟨hnqx, hnqy, hcase⟩
    dsimp [Vcore]
    rw [← h1]
    refine ⟨hnqy, hnqx, ?_⟩
    rcases hcase with heq | hsc | hcs
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨hsc.2, hsc.1⟩)
    · exact Or.inr (Or.inl ⟨hcs.2, hcs.1⟩)
  · have hx' : delta₀ + j < m := by omega
    have hy' : j + t < m := by omega
    have h1 := hinv.hfc0.2 (delta₀ + j) hx' j (by omega) (by omega)
    have hrel := hbC.1 (delta₀ + j) hx' (j + t) hy' (by omega)
    dsimp [Vcore]
    rw [← h1]
    exact hrel

/-- At short displacements `1 ≤ t ≤ dstar`, at most one colour can be blocked under `TwoSided11Inv`. -/
theorem ts11_short_disp_at_most_one {m q dstar delta₀ t₁ t₂ : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ a b : Fin q}
    (hinv : TwoSided11Inv X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht1 : 1 ≤ t₁) (ht1d : t₁ ≤ dstar)
    (ht2 : 1 ≤ t₂) (ht2d : t₂ ≤ dstar)
    (ha : BlocksDisp11 X Y delta₀ a t₁) (hb : BlocksDisp11 X Y delta₀ b t₂) :
    a = b := by
  have hm := hinv.hm
  let Vcore : PWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
  have hminV : ∀ k : Fin (2 * dstar + 1), Vcore k = .star → dstar ≤ slotDist (2 * dstar + 1) k := by
    intro k hk
    have hkd := (hinv.hstarY ⟨k.val, by omega⟩).mp hk
    dsimp [slotDist] at hkd ⊢
    omega
  have haV := blocksDisp11_to_vcore hinv ht1 ht1d ha
  have hbV := blocksDisp11_to_vcore hinv ht2 ht2d hb
  apply Classical.byContradiction
  intro hne
  have hbd := blocks1_ge_dstar_add_one_of_two hminV hne haV hbV
  omega

/-! ### Part 4: Regime Dichotomy Theorems -/

private theorem ts11_small_delta_closed {m q dstar delta₀ : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSided11Inv X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hdelta_small : delta₀ ≤ dstar + 1)
    (hm_big : 2 * (dstar + delta₀) + 2 ≤ m)
    {u v : VSlot m m} (hedge : FullMatchEdge X Y u v)
    (hu : u = .inl ⟨dstar + delta₀ + 1, by omega⟩ ∨ u = .inr ⟨dstar + 1, by have := hinv.hm; omega⟩) :
    v = .inl ⟨dstar + delta₀ + 1, by omega⟩ ∨ v = .inr ⟨dstar + 1, by have := hinv.hm; omega⟩ := by
  have hd1 := hinv.hd1
  have hm := hinv.hm
  have hdp := hinv.hdelta_pos
  have hdl := hinv.hdelta_le
  rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfmY, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · have hxb := ts11_xx_bounds hdl hm hinv.hstarX hp0 hfmX
    exfalso
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hu with hu | hu
      · have hval := congrArg Fin.val (Sum.inl.inj hu)
        dsimp at hval
        have hi2 := i₂.isLt
        omega
      · cases hu
    · rcases hu with hu | hu
      · have hval := congrArg Fin.val (Sum.inl.inj hu)
        dsimp at hval
        omega
      · cases hu
  · have hyb := ts11_no_wide_yy hinv.hstarY hp0 hfmY
    exfalso
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hu with hu | hu
      · cases hu
      · have hval := congrArg Fin.val (Sum.inr.inj hu)
        dsimp at hval
        have hj2 := j₂.isLt
        omega
    · rcases hu with hu | hu
      · cases hu
      · have hval := congrArg Fin.val (Sum.inr.inj hu)
        dsimp at hval
        omega
  · by_cases hpos : 0 < delta
    · by_cases hdeq : delta = (delta₀ : Int)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hu with hu | hu
          · have hval := congrArg Fin.val (Sum.inl.inj hu)
            dsimp at hval
            right
            exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
          · cases hu
        · rcases hu with hu | hu
          · cases hu
          · have hval := congrArg Fin.val (Sum.inr.inj hu)
            dsimp at hval
            left
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · have hcw := ts11_no_wide_xy_pos hm hinv.hstarY hinv.hstarX hpos hdeq hfc
        dsimp [crossWidth] at hcw
        exfalso
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hu with hu | hu
          · have hval := congrArg Fin.val (Sum.inl.inj hu)
            dsimp at hval
            omega
          · cases hu
        · rcases hu with hu | hu
          · cases hu
          · have hval := congrArg Fin.val (Sum.inr.inj hu)
            dsimp at hval
            have hi := i.isLt
            omega
    · by_cases h0 : delta = 0
      · exact absurd h0 (hfc.1 rfl)
      · have hneg : delta < 0 := by omega
        let r : Nat := (-delta).toNat
        have hr1 : 1 ≤ r := by dsimp [r]; omega
        have hyxb := ts11_yx_bounds hdp hm hinv.hstarY hinv.hstarX hr1
          (fullMatchCross_congr (by dsimp [r]; omega) hfc)
        exfalso
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hu with hu | hu
          · have hval := congrArg Fin.val (Sum.inl.inj hu)
            dsimp at hval
            have hj := j.isLt
            dsimp [r] at hyxb
            omega
          · cases hu
        · rcases hu with hu | hu
          · cases hu
          · have hval := congrArg Fin.val (Sum.inr.inj hu)
            dsimp at hval
            have hi := i.isLt
            dsimp [r] at hyxb
            omega

private theorem fullMatchEdge_symm_11 {m q : Nat} {X Y : PWord m q} {u v : VSlot m m}
    (h : FullMatchEdge X Y u v) : FullMatchEdge X Y v u := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi,
      by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj,
      by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel,
      by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩⟩)

/-- When `delta₀ ≤ dstar + 1` and `m ≥ 2 * (dstar + delta₀) + 2`, the interior slot `Y[dstar + 1]`
    lies in a 2-element isolated component `{X[dstar + delta₀ + 1], Y[dstar + 1]}` and cannot reach `Shell`. -/
theorem ts11_small_delta_not_reach {m q dstar delta₀ : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSided11Inv X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hdelta_small : delta₀ ≤ dstar + 1)
    (hm_big : 2 * (dstar + delta₀) + 2 ≤ m) :
    ¬ Reach2 X Y dstar (.inr ⟨dstar + 1, by have := hinv.hm; omega⟩) := by
  have hd1 := hinv.hd1
  have hm := hinv.hm
  have havoid : ∀ w : VSlot m m, Reach2 X Y dstar w →
      w ≠ .inl ⟨dstar + delta₀ + 1, by omega⟩ ∧
      w ≠ .inr ⟨dstar + 1, by omega⟩ := by
    intro w hw
    induction hw with
    | shell u _ hle =>
      constructor
      · intro h; rw [h] at hle
        dsimp [vslotDist2, slotDist] at hle
        omega
      · intro h; rw [h] at hle
        dsimp [vslotDist2, slotDist] at hle
        omega
    | step u v _ hedge _ ih =>
      constructor
      · intro hvi
        have hu := ts11_small_delta_closed hinv hdelta_small hm_big (fullMatchEdge_symm_11 hedge) (Or.inl hvi)
        rcases hu with h1 | h2
        · exact ih.1 h1
        · exact ih.2 h2
      · intro hvj
        have hu := ts11_small_delta_closed hinv hdelta_small hm_big (fullMatchEdge_symm_11 hedge) (Or.inr hvj)
        rcases hu with h1 | h2
        · exact ih.1 h1
        · exact ih.2 h2
  intro hr
  exact (havoid _ hr).2 rfl

/-- When `dstar + 2 ≤ delta₀` and `Y[m - delta₀]` reaches `Shell`, there exists a minimal `r₀`
    with `m - (dstar + delta₀) ≤ r₀ ≤ m - delta₀` and `FullMatchCross X Y (-(r₀ : Int))`. -/
theorem ts11_large_delta_forces_yx {m q dstar delta₀ : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoSided11Inv X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hdelta_big : dstar + 2 ≤ delta₀)
    (hreach_y : Reach2 X Y dstar (.inr ⟨m - delta₀, by have := hinv.hdelta_pos; have := hinv.hm; omega⟩)) :
    ∃ r₀ : Nat, m - (dstar + delta₀) ≤ r₀ ∧ r₀ ≤ m - delta₀ ∧
      FullMatchCross X Y (-(r₀ : Int)) ∧
      ∀ r : Nat, 1 ≤ r → r < r₀ → ¬ FullMatchCross X Y (-(r : Int)) := by
  have hd1 := hinv.hd1
  have hm := hinv.hm
  have hdp := hinv.hdelta_pos
  have hdl := hinv.hdelta_le
  have hex : ∃ r : Nat, 1 ≤ r ∧ r ≤ m - delta₀ ∧ FullMatchCross X Y (-(r : Int)) := by
    have haux : ∀ w : VSlot m m, Reach2 X Y dstar w →
        w = .inr ⟨m - delta₀, by omega⟩ →
        ∃ r : Nat, 1 ≤ r ∧ r ≤ m - delta₀ ∧ FullMatchCross X Y (-(r : Int)) := by
      intro w hw
      induction hw with
      | shell u _ hle =>
        intro hw_eq
        rw [hw_eq] at hle
        dsimp [vslotDist2, slotDist] at hle
        omega
      | step u v _ hedge _ _ =>
        intro hw_eq
        rw [hw_eq] at hedge
        rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, hpair⟩ |
            ⟨j₁, j₂, p, hp0, hfmY, hj, hpair⟩ |
            ⟨i, j, delta, hfc, hrel, hpair⟩
        · rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · have hyb := ts11_no_wide_yy hinv.hstarY hp0 hfmY
          rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
          · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega
          · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv
            have hj2 := j₂.isLt
            omega
        · rcases hpair with ⟨_, h⟩ | ⟨_, h⟩
          · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv
            by_cases hpos : 0 < delta
            · by_cases hdeq : delta = (delta₀ : Int)
              · exfalso; have hi := i.isLt; omega
              · exfalso
                have hcw := ts11_no_wide_xy_pos hm hinv.hstarY hinv.hstarX hpos hdeq hfc
                dsimp [crossWidth] at hcw
                have hi := i.isLt
                omega
            · by_cases h0 : delta = 0
              · exact absurd h0 (hfc.1 rfl)
              · let r : Nat := (-delta).toNat
                refine ⟨r, by dsimp [r]; omega, by dsimp [r]; omega,
                  fullMatchCross_congr (by dsimp [r]; omega) hfc⟩
          · cases h
    exact haux (.inr ⟨m - delta₀, by omega⟩) hreach_y rfl
  rcases exists_min_nat hex with ⟨r₀, ⟨hr1, hrle, hfc⟩, hmin⟩
  have hr_ge := (ts11_yx_bounds hdp hm hinv.hstarY hinv.hstarX hr1 hfc).1
  refine ⟨r₀, hr_ge, hrle, hfc, ?_⟩
  intro r hr1' hrlt hf
  have := hmin r ⟨hr1', by omega, hf⟩
  omega

/-! ### Part 5: Exact Multi-Star Trigger Lemma -/

private def StarXYShift {m q : Nat} (X Y : PWord m q) (d : Nat) : Prop :=
  0 < d ∧ FullMatchCross X Y (d : Int) ∧
  ∃ (j : Fin m) (hj : j.val + d < m), X ⟨j.val + d, hj⟩ = .star ∧ Y j = .star

private def StarYXShift {m q : Nat} (X Y : PWord m q) (r : Nat) : Prop :=
  0 < r ∧ FullMatchCross X Y (-(r : Int)) ∧
  ∃ (i : Fin m) (hi : i.val + r < m), X i = .star ∧ Y ⟨i.val + r, hi⟩ = .star

private def CrossStarPair {m q : Nat} (X Y : PWord m q) : Prop :=
  ∃ (d₀ r₀ : Nat) (ia ic jb : Fin m),
    0 < d₀ ∧ 0 < r₀ ∧
    ia.val = jb.val + d₀ ∧ jb.val = ic.val + r₀ ∧
    FullMatchCross X Y (d₀ : Int) ∧ FullMatchCross X Y (-(r₀ : Int)) ∧
    X ia = .star ∧ X ic = .star ∧ Y jb = .star

private theorem xx_period_of_crossStarPair {m q dstar : Nat} {X Y : PWord m q}
    (hmin : ∀ u : VSlot m m, pairAt X Y u = .star → dstar ≤ vslotDist2 m m u)
    (hcsp : CrossStarPair X Y) :
    ∃ p : Nat, dstar + 1 ≤ p ∧ p ≤ m - 2 * dstar - 1 ∧ FullMatch1 X p ∧
      ∃ (i : Nat) (hi : i + p < m), X ⟨i, by omega⟩ = .star := by
  rcases hcsp with ⟨d₀, r₀, ia, ic, jb, hd0, hr0, hia, hjb, hfcD, hfcR, hXia, hXic, _⟩
  have hfm : FullMatch1 X (d₀ + r₀) := by
    intro x hx
    have h1 := hfcR.2 x (by omega) (x + r₀) (by omega) (by omega)
    have h2 := hfcD.2 (x + d₀ + r₀) (by omega) (x + r₀) (by omega) (by omega)
    have hidx : (⟨x + (d₀ + r₀), hx⟩ : Fin m) = ⟨x + d₀ + r₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact h1.trans h2.symm
  have hminX : ∀ k : Fin m, X k = .star → dstar ≤ slotDist m k := fun k hk => hmin (.inl k) hk
  have hdp_ge : dstar + 1 ≤ d₀ + r₀ := Classical.byContradiction fun hlt =>
    fullMatch1_no_short_period_of_star hminX ⟨ic, hXic⟩ (by omega) (by omega) hfm
  have hdic := hminX ic hXic
  have hdia := hminX ia hXia
  dsimp [slotDist] at hdic hdia
  have hdp_le : d₀ + r₀ ≤ m - 2 * dstar - 1 := by omega
  have hic_lt : ic.val + (d₀ + r₀) < m := by omega
  refine ⟨d₀ + r₀, hdp_ge, hdp_le, hfm, ic.val, hic_lt, ?_⟩
  exact hXic

private theorem multi_star_trigger_aux {m q dstar : Nat} {X Y : PWord m q}
    (hmin : ∀ u : VSlot m m, pairAt X Y u = .star → dstar ≤ vslotDist2 m m u)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hx2 : ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ X i₁ = .star ∧ X i₂ = .star)
    (hnoXX : ¬ ∃ p : Nat, dstar + 1 ≤ p ∧ p ≤ m - 2 * dstar - 1 ∧ FullMatch1 X p ∧
      ∃ (i : Nat) (hi : i + p < m), X ⟨i, by omega⟩ = .star)
    (hnoYY : ¬ ∃ p : Nat, dstar + 1 ≤ p ∧ p ≤ m - 2 * dstar - 1 ∧ FullMatch1 Y p ∧
      ∃ (j : Nat) (hj : j + p < m), Y ⟨j, by omega⟩ = .star)
    (huniqXY : ∀ d₁ d₂, StarXYShift X Y d₁ → StarXYShift X Y d₂ → d₁ = d₂)
    (huniqYX : ∀ r₁ r₂, StarYXShift X Y r₁ → StarYXShift X Y r₂ → r₁ = r₂) :
    False := by
  rcases hx2 with ⟨i₁, i₂, hne12, hst1, hst2⟩
  have hminX : ∀ k : Fin m, X k = .star → dstar ≤ slotDist m k := fun k hk => hmin (.inl k) hk
  have hminY : ∀ k : Fin m, Y k = .star → dstar ≤ slotDist m k := fun k hk => hmin (.inr k) hk
  have no_xx_star_edge : ∀ (ia ib : Fin m) (p : Nat), 0 < p → FullMatch1 X p →
      ib.val = ia.val + p → X ia = .star → X ib = .star → False := by
    intro ia ib p hp0 hfmX hi hia hib
    have hdp : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      fullMatch1_no_short_period_of_star hminX ⟨ia, hia⟩ hp0 (by omega) hfmX
    have hda := hminX ia hia
    have hdb := hminX ib hib
    have hda1 : dstar ≤ ia.val := Nat.le_trans hda (Nat.min_le_left _ _)
    have hdb1 : dstar ≤ m - 1 - ib.val := Nat.le_trans hdb (Nat.min_le_right _ _)
    exact hnoXX ⟨p, hdp, by omega, hfmX, ia.val, by have := ib.isLt; omega, hia⟩
  have no_yy_star_edge : ∀ (ja jb : Fin m) (p : Nat), 0 < p → FullMatch1 Y p →
      jb.val = ja.val + p → Y ja = .star → Y jb = .star → False := by
    intro ja jb p hp0 hfmY hj hja hjb
    have hdp : dstar + 1 ≤ p := Classical.byContradiction fun hlt =>
      fullMatch1_no_short_period_of_star hminY ⟨ja, hja⟩ hp0 (by omega) hfmY
    have hda := hminY ja hja
    have hdb := hminY jb hjb
    have hda1 : dstar ≤ ja.val := Nat.le_trans hda (Nat.min_le_left _ _)
    have hdb1 : dstar ≤ m - 1 - jb.val := Nat.le_trans hdb (Nat.min_le_right _ _)
    exact hnoYY ⟨p, hdp, by omega, hfmY, ja.val, by have := jb.isLt; omega, hja⟩
  have hstar_step : ∀ {a b : VSlot m m}, FullMatchEdge X Y a b →
      pairAt X Y a = .star → pairAt X Y b = .star →
      (∃ (ia : Fin m) (jb : Fin m), a = .inl ia ∧ b = .inr jb ∧
        ((∃ d, StarXYShift X Y d ∧ ia.val = jb.val + d) ∨
         (∃ r, StarYXShift X Y r ∧ jb.val = ia.val + r))) ∨
      (∃ (ja : Fin m) (ib : Fin m), a = .inr ja ∧ b = .inl ib ∧
        ((∃ d, StarXYShift X Y d ∧ ib.val = ja.val + d) ∨
         (∃ r, StarYXShift X Y r ∧ ja.val = ib.val + r))) := by
    intro a b hedge ha hb
    rcases hedge with ⟨ia, ib, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨ja, jb, p, hp0, hfmY, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd ha (fun ha' => no_xx_star_edge ia ib p hp0 hfmX hi ha' hb)
    · exact absurd hb (fun hb' => no_xx_star_edge ia ib p hp0 hfmX hi hb' ha)
    · exact absurd ha (fun ha' => no_yy_star_edge ja jb p hp0 hfmY hj ha' hb)
    · exact absurd hb (fun hb' => no_yy_star_edge ja jb p hp0 hfmY hj hb' ha)
    · left
      refine ⟨i, j, rfl, rfl, ?_⟩
      by_cases hpos : 0 < delta
      · left
        let d : Nat := delta.toNat
        have hj' : j.val + d < m := by dsimp [d]; have := i.isLt; omega
        have hidx : (⟨j.val + d, hj'⟩ : Fin m) = i := Fin.ext (by dsimp [d]; omega)
        refine ⟨d, ⟨by dsimp [d]; omega, fullMatchCross_congr (by dsimp [d]; omega) hfc, j, hj', ?_, hb⟩,
          by dsimp [d]; omega⟩
        rw [hidx]; exact ha
      · right
        have h0 : delta ≠ 0 := hfc.1 rfl
        let r : Nat := (-delta).toNat
        have hi' : i.val + r < m := by dsimp [r]; have := j.isLt; omega
        have hidx : (⟨i.val + r, hi'⟩ : Fin m) = j := Fin.ext (by dsimp [r]; omega)
        refine ⟨r, ⟨by dsimp [r]; omega, fullMatchCross_congr (by dsimp [r]; omega) hfc, i, hi', ha, ?_⟩,
          by dsimp [r]; omega⟩
        rw [hidx]; exact hb
    · right
      refine ⟨j, i, rfl, rfl, ?_⟩
      by_cases hpos : 0 < delta
      · left
        let d : Nat := delta.toNat
        have hj' : j.val + d < m := by dsimp [d]; have := i.isLt; omega
        have hidx : (⟨j.val + d, hj'⟩ : Fin m) = i := Fin.ext (by dsimp [d]; omega)
        refine ⟨d, ⟨by dsimp [d]; omega, fullMatchCross_congr (by dsimp [d]; omega) hfc, j, hj', ?_, ha⟩,
          by dsimp [d]; omega⟩
        rw [hidx]; exact hb
      · right
        have h0 : delta ≠ 0 := hfc.1 rfl
        let r : Nat := (-delta).toNat
        have hi' : i.val + r < m := by dsimp [r]; have := j.isLt; omega
        have hidx : (⟨i.val + r, hi'⟩ : Fin m) = j := Fin.ext (by dsimp [r]; omega)
        refine ⟨r, ⟨by dsimp [r]; omega, fullMatchCross_congr (by dsimp [r]; omega) hfc, i, hi', hb, ?_⟩,
          by dsimp [r]; omega⟩
        rw [hidx]; exact ha
  have hstar_at : ∀ {u v : VSlot m m}, StarConn X Y u v → pairAt X Y v = .star := by
    intro u v hc
    induction hc with
    | refl h => exact h
    | step _ _ h => exact h
  have hreach_inv : ∀ {v : VSlot m m}, StarConn X Y (.inl i₁) v →
      CrossStarPair X Y ∨
      v = .inl i₁ ∨
      ∃ j : Fin m, v = .inr j ∧
        ((∃ d, StarXYShift X Y d ∧ i₁.val = j.val + d) ∨
         (∃ r, StarYXShift X Y r ∧ j.val = i₁.val + r)) := by
    intro v hc
    induction hc with
    | refl _ => exact Or.inr (Or.inl rfl)
    | @step a b hc_a hedge hwb ih =>
      have ha_st : pairAt X Y a = .star := hstar_at hc_a
      rcases ih with hcsp | rfl | ⟨ja, rfl, hshift⟩
      · exact Or.inl hcsp
      · rcases hstar_step hedge ha_st hwb with
          ⟨ia, jb, ha_eq, rfl, hcase⟩ | ⟨ja, ib, ha_eq, _, _⟩
        · have hieq : ia = i₁ := Sum.inl.inj ha_eq.symm
          subst hieq
          exact Or.inr (Or.inr ⟨jb, rfl, hcase⟩)
        · cases ha_eq
      · rcases hstar_step hedge ha_st hwb with
          ⟨ia, jb, ha_eq, _, _⟩ | ⟨ja', ib, ha_eq, rfl, hcase⟩
        · cases ha_eq
        · have hjeq : ja' = ja := Sum.inr.inj ha_eq.symm
          subst ja'
          rcases hshift with ⟨d₁, hs1, h1⟩ | ⟨r₁, hr1, h1⟩ <;>
            rcases hcase with ⟨d₂, hs2, h2⟩ | ⟨r₂, hr2, h2⟩
          · have heqd := huniqXY d₁ d₂ hs1 hs2
            subst heqd
            have : ib = i₁ := Fin.ext (by omega)
            subst this
            exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨d₁, r₂, i₁, ib, ja, hs1.1, hr2.1, h1, h2, hs1.2.1, hr2.2.1, hst1, hwb, ha_st⟩
          · exact Or.inl ⟨d₂, r₁, ib, i₁, ja, hs2.1, hr1.1, h2, h1, hs2.2.1, hr1.2.1, hwb, hst1, ha_st⟩
          · have heqr := huniqYX r₁ r₂ hr1 hr2
            subst heqr
            have : ib = i₁ := Fin.ext (by omega)
            subst this
            exact Or.inr (Or.inl rfl)
  rcases hreach_inv (hsconn (.inl i₁) (.inl i₂) hst1 hst2) with hcsp | heq | ⟨j, hj, _⟩
  · exact hnoXX (xx_period_of_crossStarPair hmin hcsp)
  · exact hne12 (Sum.inl.inj heq).symm
  · cases hj

/-- Multi-Star Trigger Lemma: any connected two-sided configuration with `|S| ≥ 3`
    triggers at least one contraction/splitting period (`XX`, `YY`, two `XY`s, or two `YX`s). -/
theorem multi_star_trigger {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (h3 : (∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ X i₁ = .star ∧ X i₂ = .star) ∨
          (∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ Y j₁ = .star ∧ Y j₂ = .star)) :
    (∃ p : Nat, dstar + 1 ≤ p ∧ p ≤ m - 2 * dstar - 1 ∧ FullMatch1 X p ∧
      ∃ (i : Nat) (hi : i + p < m), X ⟨i, by omega⟩ = .star) ∨
    (∃ p : Nat, dstar + 1 ≤ p ∧ p ≤ m - 2 * dstar - 1 ∧ FullMatch1 Y p ∧
      ∃ (j : Nat) (hj : j + p < m), Y ⟨j, by omega⟩ = .star) ∨
    (∃ d₁ d₂ : Nat, 0 < d₁ ∧ d₁ < d₂ ∧
      FullMatchCross X Y (d₁ : Int) ∧ (∃ j₁ : Fin m, ∃ hj : j₁.val + d₁ < m, X ⟨j₁.val + d₁, hj⟩ = .star ∧ Y j₁ = .star) ∧
      FullMatchCross X Y (d₂ : Int) ∧ (∃ j₂ : Fin m, ∃ hj : j₂.val + d₂ < m, X ⟨j₂.val + d₂, hj⟩ = .star ∧ Y j₂ = .star)) ∨
    (∃ r₁ r₂ : Nat, 0 < r₁ ∧ r₁ < r₂ ∧
      FullMatchCross X Y (-(r₁ : Int)) ∧ (∃ i₁ : Fin m, ∃ hi : i₁.val + r₁ < m, X i₁ = .star ∧ Y ⟨i₁.val + r₁, hi⟩ = .star) ∧
      FullMatchCross X Y (-(r₂ : Int)) ∧ (∃ i₂ : Fin m, ∃ hi : i₂.val + r₂ < m, X i₂ = .star ∧ Y ⟨i₂.val + r₂, hi⟩ = .star)) := by
  let _ := hd1
  let _ := hm
  apply Classical.byContradiction
  intro hnot
  have hnoXX : ¬ ∃ p : Nat, dstar + 1 ≤ p ∧ p ≤ m - 2 * dstar - 1 ∧ FullMatch1 X p ∧
      ∃ (i : Nat) (hi : i + p < m), X ⟨i, by omega⟩ = .star := fun h => hnot (Or.inl h)
  have hnoYY : ¬ ∃ p : Nat, dstar + 1 ≤ p ∧ p ≤ m - 2 * dstar - 1 ∧ FullMatch1 Y p ∧
      ∃ (j : Nat) (hj : j + p < m), Y ⟨j, by omega⟩ = .star := fun h => hnot (Or.inr (Or.inl h))
  have huniqXY : ∀ d₁ d₂, StarXYShift X Y d₁ → StarXYShift X Y d₂ → d₁ = d₂ := by
    intro d₁ d₂ h1 h2
    apply Classical.byContradiction
    intro hne
    by_cases hlt : d₁ < d₂
    · exact hnot (Or.inr (Or.inr (Or.inl ⟨d₁, d₂, h1.1, hlt, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩)))
    · exact hnot (Or.inr (Or.inr (Or.inl ⟨d₂, d₁, h2.1, by omega, h2.2.1, h2.2.2, h1.2.1, h1.2.2⟩)))
  have huniqYX : ∀ r₁ r₂, StarYXShift X Y r₁ → StarYXShift X Y r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2
    apply Classical.byContradiction
    intro hne
    by_cases hlt : r₁ < r₂
    · exact hnot (Or.inr (Or.inr (Or.inr ⟨r₁, r₂, h1.1, hlt, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩)))
    · exact hnot (Or.inr (Or.inr (Or.inr ⟨r₂, r₁, h2.1, by omega, h2.2.1, h2.2.2, h1.2.1, h1.2.2⟩)))
  rcases h3 with hx2 | hy2
  · exact multi_star_trigger_aux hmin.2 hsconn hx2 hnoXX hnoYY huniqXY huniqYX
  · have hsconn_sw : ∀ u v : VSlot m m, pairAt Y X u = .star → pairAt Y X v = .star → StarConn Y X u v := by
      intro u v hu hv
      rw [← swapSlot11_invol u, ← swapSlot11_invol v]
      rw [← swapSlot11_invol u, pairAt_swap_11] at hu
      rw [← swapSlot11_invol v, pairAt_swap_11] at hv
      exact starConn_swap_11 (hsconn _ _ hu hv)
    have huniqXY_sw : ∀ d₁ d₂, StarXYShift Y X d₁ → StarXYShift Y X d₂ → d₁ = d₂ := by
      intro d₁ d₂ ⟨hd1', hfc1, j1, hj1, hY1, hX1⟩ ⟨hd2', hfc2, j2, hj2, hY2, hX2⟩
      have hfc1' : FullMatchCross X Y (-(d₁ : Int)) :=
        ⟨fun heq h0 => hfc1.1 heq.symm (by omega),
         fun x hx y hy hrel => (hfc1.2 y hy x hx (by omega)).symm⟩
      have hfc2' : FullMatchCross X Y (-(d₂ : Int)) :=
        ⟨fun heq h0 => hfc2.1 heq.symm (by omega),
         fun x hx y hy hrel => (hfc2.2 y hy x hx (by omega)).symm⟩
      exact huniqYX d₁ d₂ ⟨hd1', hfc1', j1, hj1, hX1, hY1⟩ ⟨hd2', hfc2', j2, hj2, hX2, hY2⟩
    have huniqYX_sw : ∀ r₁ r₂, StarYXShift Y X r₁ → StarYXShift Y X r₂ → r₁ = r₂ := by
      intro r₁ r₂ ⟨hr1', hfc1, i1, hi1, hY1, hX1⟩ ⟨hr2', hfc2, i2, hi2, hY2, hX2⟩
      have hfc1' : FullMatchCross X Y (r₁ : Int) :=
        ⟨fun heq h0 => hfc1.1 heq.symm (by omega),
         fun x hx y hy hrel => (hfc1.2 y hy x hx (by omega)).symm⟩
      have hfc2' : FullMatchCross X Y (r₂ : Int) :=
        ⟨fun heq h0 => hfc2.1 heq.symm (by omega),
         fun x hx y hy hrel => (hfc2.2 y hy x hx (by omega)).symm⟩
      exact huniqXY r₁ r₂ ⟨hr1', hfc1', i1, hi1, hX1, hY1⟩ ⟨hr2', hfc2', i2, hi2, hX2, hY2⟩
    exact multi_star_trigger_aux (hasMinStarDist2_swap_11 hmin).2 hsconn_sw hy2 hnoYY hnoXX
      huniqXY_sw huniqYX_sw

end WordOverlapProofs.Pair
