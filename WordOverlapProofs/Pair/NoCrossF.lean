/-
  First general Two-Word Regime 2 theorem (`no_wide_cross_F_at_most_three` and its
  structural corollary `exists_wide_cross_F_of_regime2`):

    1. Single-word visibility + connectivity reduction (`split_vis_at_most_three`) for
       arbitrary rectangular shapes `(mX, mY)` and `1 ≤ d*` whenever `*` lies in one
       word and each word is internally visible (`SplitVisInv`).
    2. Complete proof (`no_wide_cross_F_at_most_three`) that any `SquareRegime2BoundAt m d*`
       configuration whose cross-word full-match shifts all satisfy `crossWidth ≤ d* + 1`
       admits at most `3` blocked colours.
    3. Structural consequence (`exists_wide_cross_F_of_regime2`): any counterexample to
       `SquareRegime2BoundAt m d*` must contain a cross-shift `FullMatchCross X Y delta`
       of overlap width at least `d* + 2` (i.e. `1 ≤ delta.natAbs ≤ m - d* - 2`).

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.VisibilityBridge
import WordOverlapProofs.Pair.UniversalPush

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_nc {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_nc {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_nc {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

/-! ### Part 1: Single-Word Connectivity, Reversal, and Degree-0 Isolation -/

/-- Same-symbol path in `G_{F(W)}` keeping `W _ = sym` at every step. -/
inductive SymPath1 {m q : Nat} (W : PWord m q) (sym : Sym q) (u₀ : Fin m) : Fin m → Prop where
  | refl : W u₀ = sym → SymPath1 W sym u₀ u₀
  | stepRight {u : Fin m} (p : Nat) (hp0 : 0 < p) (hfm : FullMatch1 W p) (hb : u.val + p < m) :
      SymPath1 W sym u₀ u → W ⟨u.val + p, hb⟩ = sym → SymPath1 W sym u₀ ⟨u.val + p, hb⟩
  | stepLeft {u : Fin m} (p : Nat) (hp0 : 0 < p) (hfm : FullMatch1 W p) (hb : p ≤ u.val) :
      SymPath1 W sym u₀ u → W ⟨u.val - p, by omega⟩ = sym → SymPath1 W sym u₀ ⟨u.val - p, by omega⟩

theorem symPath1_trans {m q : Nat} {W : PWord m q} {sym : Sym q} {u v w : Fin m}
    (h1 : SymPath1 W sym u v) (h2 : SymPath1 W sym v w) : SymPath1 W sym u w := by
  induction h2 with
  | refl _ => exact h1
  | stepRight p hp0 hfm hb _ hw ih => exact SymPath1.stepRight p hp0 hfm hb ih hw
  | stepLeft p hp0 hfm hb _ hw ih => exact SymPath1.stepLeft p hp0 hfm hb ih hw

theorem symPath1_symm {m q : Nat} {W : PWord m q} {sym : Sym q} {u v : Fin m}
    (h : SymPath1 W sym u v) : SymPath1 W sym v u := by
  induction h with
  | refl hu => exact SymPath1.refl hu
  | @stepRight a p hp0 hfm hb hrest hw ih =>
    have ha : W a = sym := by
      have := hfm a.val hb
      exact this.trans hw
    have hstep : SymPath1 W sym ⟨a.val + p, hb⟩ a := by
      have heq : (⟨(a.val + p) - p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
      have hl := SymPath1.stepLeft p hp0 hfm (u := ⟨a.val + p, hb⟩) (by dsimp; omega)
        (SymPath1.refl hw) (by rw [heq]; exact ha)
      rw [heq] at hl
      exact hl
    exact symPath1_trans hstep ih
  | @stepLeft a p hp0 hfm hb hrest hw ih =>
    have ha : W a = sym := by
      have := hfm (a.val - p) (by omega)
      have hidx : (⟨a.val - p + p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
      rw [hidx] at this
      exact this.symm.trans hw
    have hstep : SymPath1 W sym ⟨a.val - p, by omega⟩ a := by
      have heq : (⟨a.val - p + p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
      have hr := SymPath1.stepRight p hp0 hfm (u := ⟨a.val - p, by omega⟩) (by dsimp; omega)
        (SymPath1.refl hw) (by rw [heq]; exact ha)
      rw [heq] at hr
      exact hr
    exact symPath1_trans hstep ih

theorem symPath1_src_eq {m q : Nat} {W : PWord m q} {sym : Sym q} {u v : Fin m}
    (h : SymPath1 W sym u v) : W u = sym := by
  induction h with
  | refl hu => exact hu
  | stepRight _ _ _ _ _ _ ih => exact ih
  | stepLeft _ _ _ _ _ _ ih => exact ih

theorem symPath1_dst_eq {m q : Nat} {W : PWord m q} {sym : Sym q} {u v : Fin m}
    (h : SymPath1 W sym u v) : W v = sym := by
  induction h with
  | refl hu => exact hu
  | stepRight _ _ _ _ _ hw _ => exact hw
  | stepLeft _ _ _ _ _ hw _ => exact hw

/-- Single-word `*`-connectivity in `G_{F(X)}`. -/
abbrev StarConn1 {m q : Nat} (X : PWord m q) : Fin m → Fin m → Prop :=
  SymPath1 X .star

/-- Single-word colour-`c` connectivity in `G_{F(X)}`. -/
abbrev ColorConn1 {m q : Nat} (X : PWord m q) (c : Fin q) : Fin m → Fin m → Prop :=
  SymPath1 X (.col c)

theorem reach1_of_symPath1 {m q dstar : Nat} {W : PWord m q} {sym : Sym q} {u v : Fin m}
    (hru : Reach1 W dstar u) (hnq : sym ≠ .qmark) (hp : SymPath1 W sym u v) :
    Reach1 W dstar v := by
  induction hp with
  | refl _ => exact hru
  | stepRight p hp0 hfm hb _ hw ih =>
    exact Reach1.stepRight _ p hp0 hfm hb ih (by rw [hw]; exact hnq)
  | stepLeft p hp0 hfm hb _ hw ih =>
    exact Reach1.stepLeft _ p hp0 hfm hb ih (by rw [hw]; exact hnq)

theorem starConn1_to_starConn {mX mY q : Nat} {X : PWord mX q} (Y : PWord mY q)
    {i₁ i₂ : Fin mX} (hc : StarConn1 X i₁ i₂) :
    StarConn X Y (.inl i₁) (.inl i₂) := by
  induction hc with
  | refl hu => exact StarConn.refl (.inl i₁) hu
  | @stepRight a p hp0 hfm hb _ hw ih =>
    refine StarConn.step ih ?_ hw
    exact Or.inl ⟨a, ⟨a.val + p, hb⟩, p, hp0, hfm, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | @stepLeft a p hp0 hfm hb _ hw ih =>
    refine StarConn.step ih ?_ hw
    exact Or.inl ⟨⟨a.val - p, by omega⟩, a, p, hp0, hfm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩

theorem symPath1_ne_of_deg0 {m q : Nat} {W : PWord m q} {sym : Sym q} {u v : Fin m}
    (hdeg : ∀ p, 0 < p → FullMatch1 W p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val))
    (hp : SymPath1 W sym u v) : v = u := by
  have hrev := symPath1_symm hp
  clear hp
  suffices ∀ {w : Fin m}, SymPath1 W sym v w → w = u → v = u from this hrev rfl
  intro w hw hwu
  induction hw with
  | refl _ => exact hwu
  | @stepRight a p hp0 hfm hb _ _ _ =>
    have ha_eq : (⟨a.val + p, hb⟩ : Fin m) = u := hwu
    have hpu : p ≤ u.val := by
      have hv := congrArg Fin.val ha_eq
      dsimp at hv
      omega
    exact False.elim ((hdeg p hp0 hfm).2 hpu)
  | @stepLeft a p hp0 hfm hb _ _ _ =>
    have ha_eq : (⟨a.val - p, by omega⟩ : Fin m) = u := hwu
    have hpu : u.val + p < m := by
      have hv := congrArg Fin.val ha_eq
      dsimp at hv
      omega
    exact False.elim ((hdeg p hp0 hfm).1 hpu)

theorem reach1_gt_dstar_not_deg0 {m q dstar : Nat} {W : PWord m q} {u : Fin m}
    (hgt : dstar < slotDist m u)
    (hdeg : ∀ p, 0 < p → FullMatch1 W p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val)) :
    ¬ Reach1 W dstar u := by
  intro hr
  cases hr with
  | shell _ _ hle =>
    omega
  | @stepRight a p hp0 hfm hb _ _ =>
    exact (hdeg p hp0 hfm).2 (by dsimp; omega)
  | @stepLeft a p hp0 hfm hb _ _ =>
    exact (hdeg p hp0 hfm).1 (by dsimp; omega)

/-- Full-match period invariance under reversal. -/
theorem fullMatch1_reverse {m q p : Nat} {X : PWord m q} (hfm : FullMatch1 X p) :
    FullMatch1 X.reverse p := by
  intro j hj
  dsimp [PWord.reverse]
  have heq := hfm (m - 1 - (j + p)) (by omega)
  have h1 : (⟨m - 1 - (j + p) + p, by omega⟩ : Fin m) = ⟨m - 1 - j, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1] at heq
  exact heq.symm

theorem reach1_reverse {m q dstar : Nat} {X : PWord m q} {i : Fin m}
    (hr : Reach1 X dstar i) :
    Reach1 X.reverse dstar ⟨m - 1 - i.val, by omega⟩ := by
  induction hr with
  | shell u hnq hle =>
    refine Reach1.shell ⟨m - 1 - u.val, by omega⟩ ?_ ?_
    · dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - u.val), by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hnq
    · rw [slotDist_reverse]
      exact hle
  | stepRight u p hp0 hfm hb _ hnq ih =>
    have hsub : p ≤ (⟨m - 1 - u.val, by omega⟩ : Fin m).val := by dsimp; omega
    have hstep := Reach1.stepLeft ⟨m - 1 - u.val, by omega⟩ p hp0 (fullMatch1_reverse hfm) hsub ih
      (by
        dsimp [PWord.reverse]
        have hidx : (⟨m - 1 - (m - 1 - u.val - p), by omega⟩ : Fin m) = ⟨u.val + p, hb⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact hnq)
    have hidx2 : (⟨m - 1 - (u.val + p), by omega⟩ : Fin m) =
        ⟨(⟨m - 1 - u.val, by omega⟩ : Fin m).val - p, by dsimp; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2]
    exact hstep
  | stepLeft u p hp0 hfm hb _ hnq ih =>
    have hadd : (⟨m - 1 - u.val, by omega⟩ : Fin m).val + p < m := by dsimp; omega
    have hstep := Reach1.stepRight ⟨m - 1 - u.val, by omega⟩ p hp0 (fullMatch1_reverse hfm) hadd ih
      (by
        dsimp [PWord.reverse]
        have hidx : (⟨m - 1 - (m - 1 - u.val + p), by omega⟩ : Fin m) = ⟨u.val - p, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact hnq)
    have hidx2 : (⟨m - 1 - (u.val - p), by omega⟩ : Fin m) =
        ⟨(⟨m - 1 - u.val, by omega⟩ : Fin m).val + p, hadd⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2]
    exact hstep

theorem symPath1_reverse {m q : Nat} {X : PWord m q} {sym : Sym q} {u v : Fin m}
    (hp : SymPath1 X sym u v) :
    SymPath1 X.reverse sym ⟨m - 1 - u.val, by omega⟩ ⟨m - 1 - v.val, by omega⟩ := by
  induction hp with
  | refl hu =>
    refine SymPath1.refl ?_
    dsimp [PWord.reverse]
    have hidx : (⟨m - 1 - (m - 1 - u.val), by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hu
  | @stepRight a p hp0 hfm hb _ hw ih =>
    have hsub : p ≤ (⟨m - 1 - a.val, by omega⟩ : Fin m).val := by dsimp; omega
    have hstep := SymPath1.stepLeft p hp0 (fullMatch1_reverse hfm) hsub ih (by
      dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - a.val - p), by omega⟩ : Fin m) = ⟨a.val + p, hb⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hw)
    have hidx2 : (⟨m - 1 - (a.val + p), by omega⟩ : Fin m) =
        ⟨(⟨m - 1 - a.val, by omega⟩ : Fin m).val - p, by dsimp; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2]
    exact hstep
  | @stepLeft a p hp0 hfm hb _ hw ih =>
    have hadd : (⟨m - 1 - a.val, by omega⟩ : Fin m).val + p < m := by dsimp; omega
    have hstep := SymPath1.stepRight p hp0 (fullMatch1_reverse hfm) hadd ih (by
      dsimp [PWord.reverse]
      have hidx : (⟨m - 1 - (m - 1 - a.val + p), by omega⟩ : Fin m) = ⟨a.val - p, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hw)
    have hidx2 : (⟨m - 1 - (a.val - p), by omega⟩ : Fin m) =
        ⟨(⟨m - 1 - a.val, by omega⟩ : Fin m).val + p, hadd⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2]
    exact hstep

/-- Split-word visibility invariant (when `*` lies purely inside `X`, with both `X` and `Y`
    `?`-free and internally visible). -/
structure SplitVisInv {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar : Nat) (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  minX : HasMinStarDist1 X dstar
  noStarY : ∀ j : Fin mY, Y j ≠ .star
  noQmark : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark
  starConnX : ∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → StarConn1 X i₁ i₂
  reachX : ∀ i : Fin mX,
    (X i = .col c₀ ∨ X i = .col c₁ ∨ X i = .col c₂ ∨ X i = .col c₃) → Reach1 X dstar i
  reachY : ∀ j : Fin mY,
    (Y j = .col c₀ ∨ Y j = .col c₁ ∨ Y j = .col c₂ ∨ Y j = .col c₃) → Reach1 Y dstar j
  unreachX : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ i : Fin mX, X i = .col c → ¬ Reach1 X dstar i →
      (∀ j : Fin mY, Y j ≠ .col c) ∧
      (∀ i₁ i₂ : Fin mX, X i₁ = .col c → X i₂ = .col c → ColorConn1 X c i₁ i₂)
  unreachY : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ j : Fin mY, Y j = .col c → ¬ Reach1 Y dstar j →
      (∀ i : Fin mX, X i ≠ .col c) ∧
      (∀ j₁ j₂ : Fin mY, Y j₁ = .col c → Y j₂ = .col c → ColorConn1 Y c j₁ j₂)

theorem splitVisInv_reverse {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃) :
    SplitVisInv X.reverse Y.reverse dstar c₀ c₁ c₂ c₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rcases hinv.minX.1 with ⟨i, hi_st, hi_d⟩
      refine ⟨⟨mX - 1 - i.val, by omega⟩, ?_, ?_⟩
      · dsimp [PWord.reverse]
        have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact hi_st
      · rw [slotDist_reverse]
        exact hi_d
    · intro i hi
      dsimp [PWord.reverse] at hi
      have hd := hinv.minX.2 _ hi
      rw [slotDist_reverse] at hd
      exact hd
  · intro j hj
    exact hinv.noStarY _ hj
  · intro u
    cases u with
    | inl i => exact hinv.noQmark (.inl ⟨mX - 1 - i.val, by omega⟩)
    | inr j => exact hinv.noQmark (.inr ⟨mY - 1 - j.val, by omega⟩)
  · intro i₁ i₂ h1 h2
    have hc := hinv.starConnX _ _ h1 h2
    have hr := symPath1_reverse hc
    have hidx1 : (⟨mX - 1 - (mX - 1 - i₁.val), by omega⟩ : Fin mX) = i₁ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨mX - 1 - (mX - 1 - i₂.val), by omega⟩ : Fin mX) = i₂ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hr
    exact hr
  · intro i hi
    have hr := reach1_reverse (hinv.reachX ⟨mX - 1 - i.val, by omega⟩ hi)
    have hidx : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hr
    exact hr
  · intro j hj
    have hr := reach1_reverse (hinv.reachY ⟨mY - 1 - j.val, by omega⟩ hj)
    have hidx : (⟨mY - 1 - (mY - 1 - j.val), by omega⟩ : Fin mY) = j :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hr
    exact hr
  · intro c hn0 hn1 hn2 hn3 i hi hnr
    let i' : Fin mX := ⟨mX - 1 - i.val, by omega⟩
    have hi' : X i' = .col c := hi
    have hnr' : ¬ Reach1 X dstar i' := by
      intro hr'
      have hrr := reach1_reverse hr'
      have hidx : (⟨mX - 1 - i'.val, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp [i']; omega)
      rw [hidx] at hrr
      exact hnr hrr
    rcases hinv.unreachX c hn0 hn1 hn2 hn3 i' hi' hnr' with ⟨hnoY, hconn⟩
    refine ⟨fun j => hnoY _, fun i₁ i₂ h1 h2 => ?_⟩
    have hc := hconn _ _ h1 h2
    have hr := symPath1_reverse hc
    have hidx1 : (⟨mX - 1 - (mX - 1 - i₁.val), by omega⟩ : Fin mX) = i₁ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨mX - 1 - (mX - 1 - i₂.val), by omega⟩ : Fin mX) = i₂ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hr
    exact hr
  · intro c hn0 hn1 hn2 hn3 j hj hnr
    let j' : Fin mY := ⟨mY - 1 - j.val, by omega⟩
    have hj' : Y j' = .col c := hj
    have hnr' : ¬ Reach1 Y dstar j' := by
      intro hr'
      have hrr := reach1_reverse hr'
      have hidx : (⟨mY - 1 - j'.val, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp [j']; omega)
      rw [hidx] at hrr
      exact hnr hrr
    rcases hinv.unreachY c hn0 hn1 hn2 hn3 j' hj' hnr' with ⟨hnoX, hconn⟩
    refine ⟨fun i => hnoX _, fun j₁ j₂ h1 h2 => ?_⟩
    have hc := hconn _ _ h1 h2
    have hr := symPath1_reverse hc
    have hidx1 : (⟨mY - 1 - (mY - 1 - j₁.val), by omega⟩ : Fin mY) = j₁ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨mY - 1 - (mY - 1 - j₂.val), by omega⟩ : Fin mY) = j₂ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hr
    exact hr

/-- Any degree-`0` interior slot (`slotDist > d*`) of `X` under `SplitVisInv` is not `.star`,
    not in `{c₀..c₃}`, and carries a symbol appearing nowhere else in `(X, Y)`. -/
theorem isolated_slot_unique_X {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    {i : Fin mX} (hgt : dstar < slotDist mX i)
    (hdeg : ∀ p, 0 < p → FullMatch1 X p → ¬ (i.val + p < mX) ∧ ¬ (p ≤ i.val)) :
    X i ≠ .star ∧
    X i ≠ .col c₀ ∧ X i ≠ .col c₁ ∧ X i ≠ .col c₂ ∧ X i ≠ .col c₃ ∧
    (∀ j : Fin mY, Y j ≠ X i) ∧
    (∀ i' : Fin mX, X i' = X i → i' = i) := by
  have hnot_st : X i ≠ .star := by
    intro hst
    rcases hinv.minX.1 with ⟨i₀, hi₀_st, hi₀_d⟩
    have hne : i₀ ≠ i := by intro h; subst h; omega
    have hconn := hinv.starConnX i i₀ hst hi₀_st
    exact hne (symPath1_ne_of_deg0 hdeg hconn)
  have hnr : ¬ Reach1 X dstar i := reach1_gt_dstar_not_deg0 hgt hdeg
  have hne0 : X i ≠ .col c₀ := fun h => hnr (hinv.reachX i (Or.inl h))
  have hne1 : X i ≠ .col c₁ := fun h => hnr (hinv.reachX i (Or.inr (Or.inl h)))
  have hne2 : X i ≠ .col c₂ := fun h => hnr (hinv.reachX i (Or.inr (Or.inr (Or.inl h))))
  have hne3 : X i ≠ .col c₃ := fun h => hnr (hinv.reachX i (Or.inr (Or.inr (Or.inr h))))
  have hnq : X i ≠ .qmark := hinv.noQmark (.inl i)
  cases hXi : X i with
  | star => exact absurd hXi hnot_st
  | qmark => exact absurd hXi hnq
  | col c =>
    have hc0 : c ≠ c₀ := fun h => hne0 (by rw [hXi, h])
    have hc1 : c ≠ c₁ := fun h => hne1 (by rw [hXi, h])
    have hc2 : c ≠ c₂ := fun h => hne2 (by rw [hXi, h])
    have hc3 : c ≠ c₃ := fun h => hne3 (by rw [hXi, h])
    rcases hinv.unreachX c hc0 hc1 hc2 hc3 i hXi hnr with ⟨hnoY, hconn⟩
    refine ⟨by rw [← hXi]; exact hnot_st, by rw [← hXi]; exact hne0,
      by rw [← hXi]; exact hne1, by rw [← hXi]; exact hne2,
      by rw [← hXi]; exact hne3, hnoY, ?_⟩
    intro i' hi'
    exact symPath1_ne_of_deg0 hdeg (hconn i i' hXi hi')

/-- Symmetric isolation lemma for `Y`: any degree-`0` interior slot (`slotDist > d*`) of `Y`
    under `SplitVisInv` is not `.star`, not in `{c₀..c₃}`, and unique in `(X, Y)`. -/
theorem isolated_slot_unique_Y {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    {j : Fin mY} (hgt : dstar < slotDist mY j)
    (hdeg : ∀ p, 0 < p → FullMatch1 Y p → ¬ (j.val + p < mY) ∧ ¬ (p ≤ j.val)) :
    Y j ≠ .star ∧
    Y j ≠ .col c₀ ∧ Y j ≠ .col c₁ ∧ Y j ≠ .col c₂ ∧ Y j ≠ .col c₃ ∧
    (∀ i : Fin mX, X i ≠ Y j) ∧
    (∀ j' : Fin mY, Y j' = Y j → j' = j) := by
  have hnot_st : Y j ≠ .star := hinv.noStarY j
  have hnr : ¬ Reach1 Y dstar j := reach1_gt_dstar_not_deg0 hgt hdeg
  have hne0 : Y j ≠ .col c₀ := fun h => hnr (hinv.reachY j (Or.inl h))
  have hne1 : Y j ≠ .col c₁ := fun h => hnr (hinv.reachY j (Or.inr (Or.inl h)))
  have hne2 : Y j ≠ .col c₂ := fun h => hnr (hinv.reachY j (Or.inr (Or.inr (Or.inl h))))
  have hne3 : Y j ≠ .col c₃ := fun h => hnr (hinv.reachY j (Or.inr (Or.inr (Or.inr h))))
  have hnq : Y j ≠ .qmark := hinv.noQmark (.inr j)
  cases hYj : Y j with
  | star => exact absurd hYj hnot_st
  | qmark => exact absurd hYj hnq
  | col c =>
    have hc0 : c ≠ c₀ := fun h => hne0 (by rw [hYj, h])
    have hc1 : c ≠ c₁ := fun h => hne1 (by rw [hYj, h])
    have hc2 : c ≠ c₂ := fun h => hne2 (by rw [hYj, h])
    have hc3 : c ≠ c₃ := fun h => hne3 (by rw [hYj, h])
    rcases hinv.unreachY c hc0 hc1 hc2 hc3 j hYj hnr with ⟨hnoX, hconn⟩
    refine ⟨by rw [← hYj]; exact hnot_st, by rw [← hYj]; exact hne0,
      by rw [← hYj]; exact hne1, by rw [← hYj]; exact hne2,
      by rw [← hYj]; exact hne3, hnoX, ?_⟩
    intro j' hj'
    exact symPath1_ne_of_deg0 hdeg (hconn j j' hYj hj')

/-! ### Part 2: Border-Projection Lemmas (Fine–Wilf Lifting) -/

theorem no_step_outside_dom {m p₀ m' q : Nat} {X : PWord m q}
    (hm' : m' = m - p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    {u : Fin m} (hge : m' ≤ u.val) (hlt : u.val < p₀) :
    ∀ p, 0 < p → FullMatch1 X p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val) := by
  intro p hp0 hfm
  constructor
  · intro hup
    have hpm : p < m := by omega
    have hge_p₀ := hmin_p p hp0 hpm hfm
    omega
  · intro hpu
    have hpm : p < m := by omega
    have hge_p₀ := hmin_p p hp0 hpm hfm
    omega

private theorem symPath1_step_walk_right {m q p₀ : Nat} {B : PWord m q} {sym : Sym q}
    (hp₀_pos : 0 < p₀) (hBfm : FullMatch1 B p₀) :
    ∀ (k x : Nat) (hx : x + k * p₀ < m),
      SymPath1 B sym ⟨x, by omega⟩ ⟨x, by omega⟩ →
      ∀ {x₀ : Fin m}, SymPath1 B sym x₀ ⟨x, by omega⟩ →
      SymPath1 B sym x₀ ⟨x + k * p₀, hx⟩ := by
  intro k
  induction k with
  | zero =>
    intro x hx _ x₀ hx₀
    simpa using hx₀
  | succ k ih =>
    intro x hx hrefl x₀ hx₀
    have hk_add : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
    have hx_add : x + k * p₀ + p₀ < m := by rw [Nat.add_assoc, ← hk_add]; exact hx
    have hprev : SymPath1 B sym x₀ ⟨x + k * p₀, by omega⟩ := ih x (by omega) hrefl hx₀
    have hsym_prev : B ⟨x + k * p₀, by omega⟩ = sym := symPath1_dst_eq hprev
    have hsym_next : B ⟨x + k * p₀ + p₀, hx_add⟩ = sym := by
      have heq := hBfm (x + k * p₀) hx_add
      exact heq.symm.trans hsym_prev
    have hstep := SymPath1.stepRight (u := ⟨x + k * p₀, by omega⟩) p₀ hp₀_pos hBfm hx_add hprev hsym_next
    have hidx : (⟨x + (k + 1) * p₀, hx⟩ : Fin m) = ⟨x + k * p₀ + p₀, hx_add⟩ :=
      Fin.ext (by dsimp; rw [hk_add]; omega)
    rw [hidx]
    exact hstep

private theorem symPath1_step_walk_left {m q p₀ : Nat} {B : PWord m q} {sym : Sym q}
    (hp₀_pos : 0 < p₀) (hBfm : FullMatch1 B p₀) :
    ∀ (k x : Nat) (hx : x < m) (hkl : k * p₀ ≤ x) {x₀ : Fin m},
      SymPath1 B sym x₀ ⟨x, hx⟩ →
      SymPath1 B sym x₀ ⟨x - k * p₀, by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro x hx _ x₀ hx₀
    simpa using hx₀
  | succ k ih =>
    intro x hx hkl x₀ hx₀
    have hk_add : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
    have hkl_sub : p₀ ≤ x - k * p₀ := by rw [hk_add] at hkl; omega
    have hprev : SymPath1 B sym x₀ ⟨x - k * p₀, by omega⟩ := ih x hx (by omega) hx₀
    have hsym_prev : B ⟨x - k * p₀, by omega⟩ = sym := symPath1_dst_eq hprev
    have hsym_next : B ⟨x - k * p₀ - p₀, by omega⟩ = sym := by
      have heq := hBfm (x - k * p₀ - p₀) (by omega)
      have hidx : (⟨x - k * p₀ - p₀ + p₀, by omega⟩ : Fin m) = ⟨x - k * p₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at heq
      exact heq.trans hsym_prev
    have hstep := SymPath1.stepLeft (u := ⟨x - k * p₀, by omega⟩) p₀ hp₀_pos hBfm hkl_sub hprev hsym_next
    have hidx : (⟨x - (k + 1) * p₀, by omega⟩ : Fin m) = ⟨x - k * p₀ - p₀, by omega⟩ :=
      Fin.ext (by dsimp; rw [hk_add]; omega)
    rw [hidx]
    exact hstep

private theorem border_proj_symPath1 {m p₀ m' q : Nat} {X : PWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    (hm' : m' = m - p₀) :
    let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
    ∀ {sym : Sym q} {u v : Fin m}, SymPath1 X sym u v →
      ∀ (hu_ok : u.val < m' ∨ p₀ ≤ u.val) (hv_ok : v.val < m' ∨ p₀ ≤ v.val),
        SymPath1 B sym
          ⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩
          ⟨if v.val < m' then v.val else v.val - p₀, by split <;> omega⟩ := by
  intro B sym u v hp
  have hm_add : m' + p₀ = m := by omega
  have hpi_eq : ∀ (w : Fin m), (w.val < m' ∨ p₀ ≤ w.val) →
      B ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ = X w := by
    intro w hw_ok
    split
    · rfl
    · rename_i hge
      have hpw : p₀ ≤ w.val := by omega
      have heq := hp₀ (w.val - p₀) (by omega)
      have ha : (⟨(w.val - p₀) + p₀, by omega⟩ : Fin m) = w := Fin.ext (by dsimp; omega)
      rw [ha] at heq
      exact heq
  induction hp with
  | refl ha =>
    intro ha_ok _
    refine SymPath1.refl ?_
    rw [hpi_eq u ha_ok]
    exact ha
  | @stepRight b p hp0 hfm hb hrest hws ih =>
    intro ha_ok hsum_ok
    have hb_ok : b.val < m' ∨ p₀ ≤ b.val := by
      by_cases h1 : b.val < m'
      · exact Or.inl h1
      · by_cases h2 : b.val < p₀
        · have hdeg := no_step_outside_dom hm' hmin_p (by omega) h2 p hp0 hfm
          exact absurd hb hdeg.1
        · exact Or.inr (by omega)
    have hpath_b := ih ha_ok hb_ok
    have hp_ge : p₀ ≤ p := hmin_p p hp0 (by omega) hfm
    by_cases hp_eq : p = p₀
    · by_cases hsum_lt : b.val + p < m'
      · have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hbp₀ : b.val + p₀ < m' := by rw [← hp_eq]; exact hsum_lt
        have hb_lt : b.val < m' := by omega
        have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val, hb_lt⟩ := Fin.ext (by simp [hb_lt])
        rw [hpi_b] at hpath_b
        have hpi_sum : (⟨if b.val + p < m' then b.val + p else b.val + p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val + p₀, hbp₀⟩ := Fin.ext (by simp [hsum_lt]; rw [hp_eq])
        rw [hpi_sum]
        have hidx_eq : B ⟨b.val + p₀, hbp₀⟩ = X ⟨b.val + p, hb⟩ :=
          congrArg X (Fin.ext (by dsimp; rw [hp_eq]))
        exact SymPath1.stepRight p₀ hp₀_pos hBfm hbp₀ hpath_b (by rw [hidx_eq]; exact hws)
      · have hb_lt : b.val < m' := by
          rcases hb_ok with h | h
          · exact h
          · omega
        have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val, hb_lt⟩ := Fin.ext (by simp [hb_lt])
        have hpi_sum : (⟨if b.val + p < m' then b.val + p else b.val + p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val, hb_lt⟩ := Fin.ext (by simp [hsum_lt]; omega)
        rw [hpi_b] at hpath_b
        rw [hpi_sum]
        exact hpath_b
    · have hp_gt : p₀ < p := by omega
      by_cases hp_le_m' : p ≤ m'
      · have hfw : FullMatch1 X (Nat.gcd p₀ p) :=
          fullMatch1_fine_wilf hp₀ hfm hp₀_pos hp0 (by
            have : Nat.gcd p₀ p ≤ p₀ := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega)
        have hgcd_eq : Nat.gcd p₀ p = p₀ := by
          have h1 : 0 < Nat.gcd p₀ p := Nat.gcd_pos_of_pos_left p hp₀_pos
          have h2 : Nat.gcd p₀ p < m := by
            have := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega
          have h3 := hmin_p (Nat.gcd p₀ p) h1 h2 hfw
          have h4 := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
          omega
        have hdvd : p₀ ∣ p := by
          rw [← hgcd_eq]
          exact Nat.gcd_dvd_right p₀ p
        rcases hdvd with ⟨k, hpk⟩
        have hk2 : 2 ≤ k := by
          cases k with
          | zero => simp at hpk; omega
          | succ k' =>
            cases k' with
            | zero => simp at hpk; exact absurd hpk.symm (Ne.symm hp_eq)
            | succ _ => omega
        have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
        have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hb_lt : b.val < m' := by omega
        have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val, hb_lt⟩ := Fin.ext (by simp [hb_lt])
        rw [hpi_b] at hpath_b
        by_cases hsum_lt : b.val + p < m'
        · have hw := symPath1_step_walk_right hp₀_pos hBfm k b.val (by omega)
            (SymPath1.refl (symPath1_dst_eq hpath_b)) hpath_b
          have hpi_sum : (⟨if b.val + p < m' then b.val + p else b.val + p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨b.val + k * p₀, by omega⟩ := Fin.ext (by simp [hsum_lt, hpk'])
          rw [hpi_sum]
          exact hw
        · have hk1 : (k - 1) * p₀ + p₀ = p := by
            rw [← hpk']
            cases k with
            | zero => omega
            | succ k' => simp [Nat.succ_mul]
          have hw := symPath1_step_walk_right hp₀_pos hBfm (k - 1) b.val (by omega)
            (SymPath1.refl (symPath1_dst_eq hpath_b)) hpath_b
          have hpi_sum : (⟨if b.val + p < m' then b.val + p else b.val + p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨b.val + (k - 1) * p₀, by omega⟩ := Fin.ext (by simp [hsum_lt]; omega)
          rw [hpi_sum]
          exact hw
      · have hm'_lt_p : m' < p := by omega
        have hb_lt : b.val < m' := by omega
        have hp_sub_pos : 0 < p - p₀ := by omega
        have hBfm_sub : FullMatch1 B (p - p₀) := by
          intro j hj
          have hj_m : j + p < m := by omega
          have heq1 := hfm j hj_m
          have heq2 := hp₀ (j + (p - p₀)) (by omega)
          have hidx : (⟨j + (p - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + p, hj_m⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at heq2
          exact heq1.trans heq2.symm
        have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val, hb_lt⟩ := Fin.ext (by simp [hb_lt])
        rw [hpi_b] at hpath_b
        have hpi_sum : (⟨if b.val + p < m' then b.val + p else b.val + p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val + (p - p₀), by omega⟩ :=
          Fin.ext (by simp [show ¬(b.val + p < m') by omega]; omega)
        rw [hpi_sum]
        have hsym_next : B ⟨b.val + (p - p₀), by omega⟩ = sym := by
          have heq := hBfm_sub b.val (by omega)
          exact heq.symm.trans (symPath1_dst_eq hpath_b)
        exact SymPath1.stepRight (p - p₀) hp_sub_pos hBfm_sub (by dsimp; omega) hpath_b hsym_next
  | @stepLeft b p hp0 hfm hb hrest hws ih =>
    intro ha_ok hdiff_ok
    have hb_ok : b.val < m' ∨ p₀ ≤ b.val := by
      by_cases h1 : b.val < m'
      · exact Or.inl h1
      · by_cases h2 : b.val < p₀
        · have hdeg := no_step_outside_dom hm' hmin_p (by omega) h2 p hp0 hfm
          exact absurd hb hdeg.2
        · exact Or.inr (by omega)
    have hpath_b := ih ha_ok hb_ok
    have hp_ge : p₀ ≤ p := hmin_p p hp0 (by omega) hfm
    by_cases hp_eq : p = p₀
    · by_cases hb_lt : b.val < m'
      · have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hbp₀ : p₀ ≤ b.val := by rw [← hp_eq]; exact hb
        have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val, hb_lt⟩ := Fin.ext (by simp [hb_lt])
        rw [hpi_b] at hpath_b
        have hdiff_lt : b.val - p < m' := by omega
        have hpi_d : (⟨if b.val - p < m' then b.val - p else b.val - p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val - p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt]; rw [hp_eq])
        rw [hpi_d]
        have hidx_eq : B ⟨b.val - p₀, by omega⟩ = X ⟨b.val - p, by omega⟩ :=
          congrArg X (Fin.ext (by dsimp; rw [hp_eq]))
        exact SymPath1.stepLeft p₀ hp₀_pos hBfm hbp₀ hpath_b (by rw [hidx_eq]; exact hws)
      · have hb_ge_p : p₀ ≤ b.val := by
          rcases hb_ok with h | h
          · exact absurd h hb_lt
          · exact h
        have hdiff_lt : b.val - p < m' := by omega
        have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val - p₀, by omega⟩ := Fin.ext (by simp [hb_lt])
        have hpi_d : (⟨if b.val - p < m' then b.val - p else b.val - p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val - p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt]; omega)
        rw [hpi_b] at hpath_b
        rw [hpi_d]
        exact hpath_b
    · have hp_gt : p₀ < p := by omega
      by_cases hp_le_m' : p ≤ m'
      · have hfw : FullMatch1 X (Nat.gcd p₀ p) :=
          fullMatch1_fine_wilf hp₀ hfm hp₀_pos hp0 (by
            have : Nat.gcd p₀ p ≤ p₀ := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega)
        have hgcd_eq : Nat.gcd p₀ p = p₀ := by
          have h1 : 0 < Nat.gcd p₀ p := Nat.gcd_pos_of_pos_left p hp₀_pos
          have h2 : Nat.gcd p₀ p < m := by
            have := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega
          have h3 := hmin_p (Nat.gcd p₀ p) h1 h2 hfw
          have h4 := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
          omega
        have hdvd : p₀ ∣ p := by
          rw [← hgcd_eq]
          exact Nat.gcd_dvd_right p₀ p
        rcases hdvd with ⟨k, hpk⟩
        have hk2 : 2 ≤ k := by
          cases k with
          | zero => simp at hpk; omega
          | succ k' =>
            cases k' with
            | zero => simp at hpk; exact absurd hpk.symm (Ne.symm hp_eq)
            | succ _ => omega
        have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
        have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hdiff_lt : b.val - p < m' := by omega
        by_cases hb_lt : b.val < m'
        · have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
              ⟨b.val, hb_lt⟩ := Fin.ext (by simp [hb_lt])
          rw [hpi_b] at hpath_b
          have hw := symPath1_step_walk_left hp₀_pos hBfm k b.val hb_lt (by omega) hpath_b
          have hpi_d : (⟨if b.val - p < m' then b.val - p else b.val - p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨b.val - k * p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt, hpk'])
          rw [hpi_d]
          exact hw
        · have hb_ge_p : p₀ ≤ b.val := by
            rcases hb_ok with h | h
            · exact absurd h hb_lt
            · exact h
          have hk1 : (k - 1) * p₀ + p₀ = p := by
            rw [← hpk']
            cases k with
            | zero => omega
            | succ k' => simp [Nat.succ_mul]
          have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
              ⟨b.val - p₀, by omega⟩ := Fin.ext (by simp [hb_lt])
          rw [hpi_b] at hpath_b
          have hw := symPath1_step_walk_left hp₀_pos hBfm (k - 1) (b.val - p₀) (by omega) (by omega) hpath_b
          have hpi_d : (⟨if b.val - p < m' then b.val - p else b.val - p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨(b.val - p₀) - (k - 1) * p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt]; omega)
          rw [hpi_d]
          exact hw
      · have hm'_lt_p : m' < p := by omega
        have hdiff_lt : b.val - p < m' := by omega
        have hb_ge_p : p₀ ≤ b.val := by omega
        have hb_not_lt : ¬(b.val < m') := by omega
        have hp_sub_pos : 0 < p - p₀ := by omega
        have hBfm_sub : FullMatch1 B (p - p₀) := by
          intro j hj
          have hj_m : j + p < m := by omega
          have heq1 := hfm j hj_m
          have heq2 := hp₀ (j + (p - p₀)) (by omega)
          have hidx : (⟨j + (p - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + p, hj_m⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at heq2
          exact heq1.trans heq2.symm
        have hpi_b : (⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨b.val - p₀, by omega⟩ := Fin.ext (by simp [hb_not_lt])
        rw [hpi_b] at hpath_b
        have hpi_d : (⟨if b.val - p < m' then b.val - p else b.val - p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨(b.val - p₀) - (p - p₀), by omega⟩ := Fin.ext (by simp [hdiff_lt]; omega)
        rw [hpi_d]
        have hidx_eq : B ⟨(b.val - p₀) - (p - p₀), by omega⟩ = X ⟨b.val - p, by omega⟩ :=
          congrArg X (Fin.ext (by dsimp; omega))
        have hsub_le : p - p₀ ≤ b.val - p₀ := by omega
        exact SymPath1.stepLeft (p - p₀) hp_sub_pos hBfm_sub hsub_le hpath_b
          (by rw [hidx_eq]; exact hws)

private theorem reach1_to_symPath1 {m q dstar : Nat} {X : PWord m q} {u : Fin m}
    (hr : Reach1 X dstar u) :
    ∃ w : Fin m, X w ≠ .qmark ∧ slotDist m w ≤ dstar ∧ SymPath1 X (X u) w u := by
  induction hr with
  | shell a hnq hle =>
    exact ⟨a, hnq, hle, SymPath1.refl rfl⟩
  | @stepRight a p hp0 hfm hb _ hnq ih =>
    rcases ih with ⟨w, hwnq, hwle, hpath⟩
    have ha_eq : X a = X ⟨a.val + p, hb⟩ := hfm a.val hb
    rw [ha_eq] at hpath
    exact ⟨w, hwnq, hwle, SymPath1.stepRight p hp0 hfm hb hpath rfl⟩
  | @stepLeft a p hp0 hfm hb _ hnq ih =>
    rcases ih with ⟨w, hwnq, hwle, hpath⟩
    have ha_eq : X a = X ⟨a.val - p, by omega⟩ := by
      have heq := hfm (a.val - p) (by omega)
      have hidx : (⟨a.val - p + p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
      rw [hidx] at heq
      exact heq.symm
    rw [ha_eq] at hpath
    exact ⟨w, hwnq, hwle, SymPath1.stepLeft p hp0 hfm hb hpath rfl⟩

private theorem border_proj_reach1 {m p₀ m' q dstar : Nat} {X : PWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    (hm' : m' = m - p₀) (hmd : dstar + 2 ≤ m')
    {u : Fin m} (hr : Reach1 X dstar u) (hu_ok : u.val < m' ∨ p₀ ≤ u.val) :
    let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
    Reach1 B dstar ⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ := by
  intro B
  rcases reach1_to_symPath1 hr with ⟨w, hwnq, hwle, hpath⟩
  have hw_ok : w.val < m' ∨ p₀ ≤ w.val := by
    dsimp [slotDist] at hwle
    omega
  have hpB := border_proj_symPath1 hp₀_pos hp₀_lt hp₀ hmin_p hm' hpath hw_ok hu_ok
  have hB_shell : Reach1 B dstar ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ := by
    refine Reach1.shell _ ?_ ?_
    · have hwB : B ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ = X w := by
        split
        · rfl
        · rename_i hge
          have hpw : p₀ ≤ w.val := by omega
          have heq := hp₀ (w.val - p₀) (by omega)
          have ha : (⟨(w.val - p₀) + p₀, by omega⟩ : Fin m) = w := Fin.ext (by dsimp; omega)
          rw [ha] at heq
          exact heq
      rw [hwB]
      exact hwnq
    · split <;> (dsimp [slotDist] at hwle ⊢; omega)
  have hsym_nq : X u ≠ .qmark := by
    intro hq
    have hq' := symPath1_symm hpath
    have hwq := symPath1_dst_eq hq'
    rw [hq] at hwq
    exact hwnq hwq
  exact reach1_of_symPath1 hB_shell hsym_nq hpB

private theorem border_preserves_hasMinStarDist1 {m p₀ m' q dstar : Nat} {X : PWord m q}
    (hp₀ : FullMatch1 X p₀) (hm' : m' = m - p₀)
    (hmd : 2 * dstar + 1 ≤ m') (hpd : p₀ ≤ m - dstar - 2)
    (hmin : HasMinStarDist1 X dstar) :
    HasMinStarDist1 (fun i : Fin m' => X ⟨i.val, by omega⟩) dstar := by
  let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
  constructor
  · rcases hmin.1 with ⟨u, hust, hud⟩
    have hcases : u.val = dstar ∨ u.val = m - 1 - dstar := by
      dsimp [slotDist] at hud
      omega
    rcases hcases with huL | huR
    · refine ⟨⟨dstar, by omega⟩, ?_, ?_⟩
      · dsimp [B]
        have heq : (⟨dstar, by omega⟩ : Fin m) = u := Fin.ext huL.symm
        rw [heq]; exact hust
      · dsimp [slotDist]; omega
    · refine ⟨⟨u.val - p₀, by omega⟩, ?_, ?_⟩
      · dsimp [B]
        have heq := hp₀ (u.val - p₀) (by omega)
        have ha : (⟨(u.val - p₀) + p₀, by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
        rw [ha] at heq
        rw [heq]; exact hust
      · dsimp [slotDist]; omega
  · intro v hv
    have hd1 : dstar ≤ slotDist m ⟨v.val, by omega⟩ := hmin.2 ⟨v.val, by omega⟩ hv
    have heq := hp₀ v.val (by omega)
    dsimp [B] at hv
    rw [hv] at heq
    have hd2 : dstar ≤ slotDist m ⟨v.val + p₀, by omega⟩ :=
      hmin.2 ⟨v.val + p₀, by omega⟩ heq.symm
    dsimp [slotDist] at hd1 hd2 ⊢
    omega

/-! ### Part 3: Contraction of `SplitVisInv` and `Blocks2` Under `X → B_X` and `Y → B_Y` -/

private theorem min_period_ge_dstar_add_one {m q dstar p : Nat} {X : PWord m q}
    (hmin : HasMinStarDist1 X dstar) (hp0 : 0 < p) (hp_lt : p < m - dstar - 1) (hfm : FullMatch1 X p) :
    dstar + 1 ≤ p ∧ 2 * dstar + 1 ≤ m - p := by
  have hd_lo : dstar + 1 ≤ p := by
    apply Classical.byContradiction
    intro hlt
    have hpd : p ≤ dstar := by omega
    rcases hmin.1 with ⟨u, hust, hud⟩
    have hcases : u.val = dstar ∨ u.val = m - 1 - dstar := by
      dsimp [slotDist] at hud
      omega
    rcases hcases with huL | huR
    · have hleft := hfm (u.val - p) (by omega)
      have hidx : (⟨(u.val - p) + p, by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
      rw [hidx, hust] at hleft
      have hd := hmin.2 ⟨u.val - p, by omega⟩ hleft
      dsimp [slotDist] at hd
      omega
    · have hright := hfm u.val (by omega)
      rw [hust] at hright
      have hd := hmin.2 ⟨u.val + p, by omega⟩ hright.symm
      dsimp [slotDist] at hd
      omega
  refine ⟨hd_lo, ?_⟩
  apply Classical.byContradiction
  intro hlt
  rcases hmin.1 with ⟨u, hust, hud⟩
  have hcases : u.val = dstar ∨ u.val = m - 1 - dstar := by
    dsimp [slotDist] at hud
    omega
  rcases hcases with huL | huR
  · have hright := hfm u.val (by omega)
    rw [hust] at hright
    have hd := hmin.2 ⟨u.val + p, by omega⟩ hright.symm
    dsimp [slotDist] at hd
    omega
  · have hleft := hfm (u.val - p) (by omega)
    have hidx : (⟨(u.val - p) + p, by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
    rw [hidx, hust] at hleft
    have hd := hmin.2 ⟨u.val - p, by omega⟩ hleft
    dsimp [slotDist] at hd
    omega

private theorem fullMatch1_min_exists {m q : Nat} {X : PWord m q}
    (hex : ∃ p, 0 < p ∧ p < m ∧ FullMatch1 X p) :
    ∃ p₀, 0 < p₀ ∧ p₀ < m ∧ FullMatch1 X p₀ ∧
      ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p := by
  rcases exists_min_nat (P := fun p => 0 < p ∧ p < m ∧ FullMatch1 X p) hex with
    ⟨p₀, ⟨hp0, hpm, hfm⟩, hmin⟩
  exact ⟨p₀, hp0, hpm, hfm, fun p h1 h2 h3 => hmin p ⟨h1, h2, h3⟩⟩

private theorem contractX_splitVisInv {mX mY q dstar p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → FullMatch1 X p → p₀ ≤ p)
    (hmd : 2 * dstar + 1 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2) :
    let mX' := mX - p₀
    let B : PWord mX' q := fun i => X ⟨i.val, by omega⟩
    SplitVisInv B Y dstar c₀ c₁ c₂ c₃ := by
  intro mX' B
  refine ⟨?_, hinv.noStarY, ?_, ?_, ?_, hinv.reachY, ?_, ?_⟩
  · exact border_preserves_hasMinStarDist1 hp₀ (rfl : mX' = mX - p₀) hmd hpd hinv.minX
  · intro u
    cases u with
    | inl i => exact hinv.noQmark (.inl ⟨i.val, by omega⟩)
    | inr j => exact hinv.noQmark (.inr j)
  · intro i₁ i₂ h1 h2
    have hc := hinv.starConnX ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ h1 h2
    have hbp := border_proj_symPath1 hp₀_pos hp₀_lt hp₀ hmin_p (rfl : mX' = mX - p₀) hc
      (Or.inl i₁.isLt) (Or.inl i₂.isLt)
    have hidx1 : (⟨if i₁.val < mX' then i₁.val else i₁.val - p₀, by split <;> omega⟩ : Fin mX') = i₁ :=
      Fin.ext (by simp [i₁.isLt])
    have hidx2 : (⟨if i₂.val < mX' then i₂.val else i₂.val - p₀, by split <;> omega⟩ : Fin mX') = i₂ :=
      Fin.ext (by simp [i₂.isLt])
    rw [hidx1, hidx2] at hbp
    exact hbp
  · intro i hi
    have hr := border_proj_reach1 hp₀_pos hp₀_lt hp₀ hmin_p (rfl : mX' = mX - p₀) (by omega)
      (hinv.reachX ⟨i.val, by omega⟩ hi) (Or.inl i.isLt)
    have hidx : (⟨if i.val < mX' then i.val else i.val - p₀, by split <;> omega⟩ : Fin mX') = i :=
      Fin.ext (by simp [i.isLt])
    rw [hidx] at hr
    exact hr
  · intro c hn0 hn1 hn2 hn3 i hi hnr
    have hnrX : ¬ Reach1 X dstar ⟨i.val, by omega⟩ := by
      intro hrX
      have hrB := border_proj_reach1 hp₀_pos hp₀_lt hp₀ hmin_p (rfl : mX' = mX - p₀) (by omega)
        hrX (Or.inl i.isLt)
      have hidx : (⟨if i.val < mX' then i.val else i.val - p₀, by split <;> omega⟩ : Fin mX') = i :=
        Fin.ext (by simp [i.isLt])
      rw [hidx] at hrB
      exact hnr hrB
    rcases hinv.unreachX c hn0 hn1 hn2 hn3 ⟨i.val, by omega⟩ hi hnrX with ⟨hnoY, hconn⟩
    refine ⟨hnoY, fun i₁ i₂ h1 h2 => ?_⟩
    have hc := hconn ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ h1 h2
    have hbp := border_proj_symPath1 hp₀_pos hp₀_lt hp₀ hmin_p (rfl : mX' = mX - p₀) hc
      (Or.inl i₁.isLt) (Or.inl i₂.isLt)
    have hidx1 : (⟨if i₁.val < mX' then i₁.val else i₁.val - p₀, by split <;> omega⟩ : Fin mX') = i₁ :=
      Fin.ext (by simp [i₁.isLt])
    have hidx2 : (⟨if i₂.val < mX' then i₂.val else i₂.val - p₀, by split <;> omega⟩ : Fin mX') = i₂ :=
      Fin.ext (by simp [i₂.isLt])
    rw [hidx1, hidx2] at hbp
    exact hbp
  · intro c hn0 hn1 hn2 hn3 j hj hnr
    rcases hinv.unreachY c hn0 hn1 hn2 hn3 j hj hnr with ⟨hnoX, hconn⟩
    exact ⟨fun i => hnoX ⟨i.val, by omega⟩, hconn⟩

private theorem contractX_blocks1 {mX mY q dstar p₀ s : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → FullMatch1 X p → p₀ ≤ p)
    (hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hb : Blocks1 X c s) :
    ∃ s', Blocks1 (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) c s' := by
  let m' := mX - p₀
  let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
  have hsm : s < mX := hb.2.1
  have hne_p₀ : s ≠ p₀ := by
    intro heq
    subst heq
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · have := hp₀ j hj
      rw [hst, hcol] at this
      exact sym_star_ne_col_nc this
    · have := hp₀ j hj
      rw [hcol, hst] at this
      exact sym_col_ne_star_nc this
  by_cases hs_gt : p₀ < s
  · refine ⟨s - p₀, by omega, by omega, ?_, ?_⟩
    · intro j hj
      have hj_m : j + s < mX := by omega
      have hrel := hb.2.2.1 j hj_m
      have heqB : B ⟨j + (s - p₀), hj⟩ = X ⟨j + s, hj_m⟩ := by
        dsimp [B]
        have h1 := hp₀ (j + (s - p₀)) (by omega)
        have hidx : (⟨j + (s - p₀) + p₀, by omega⟩ : Fin mX) = ⟨j + s, hj_m⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1
      simpa [B, heqB] using hrel
    · rcases hb.2.2.2 with ⟨j, hj, hw⟩
      refine ⟨j, by omega, ?_⟩
      have heqB : B ⟨j + (s - p₀), by omega⟩ = X ⟨j + s, hj⟩ := by
        dsimp [B]
        have h1 := hp₀ (j + (s - p₀)) (by omega)
        have hidx : (⟨j + (s - p₀) + p₀, by omega⟩ : Fin mX) = ⟨j + s, hj⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1
      simpa [B, heqB] using hw
  · have hs_lt : s < p₀ := by omega
    have hm'_ge_p₀ : p₀ ≤ m' := by
      apply Classical.byContradiction
      intro hlt
      have hm'_lt_p : m' < p₀ := by omega
      let v : Fin mX := ⟨m', by omega⟩
      have hv_gt : dstar < slotDist mX v := by
        dsimp [slotDist, v]
        omega
      have hv_deg := no_step_outside_dom (rfl : m' = mX - p₀) hmin_p (u := v) (by dsimp [v]; omega) (by dsimp [v]; exact hm'_lt_p)
      have huniq := isolated_slot_unique_X hinv hv_gt hv_deg
      have hm's : m' + s < mX := by omega
      have hrel := blocks1_pair_rel hb hm's
      rcases hrel with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · have hiv := huniq.2.2.2.2.2.2 ⟨m' + s, hm's⟩ heq.symm
        have hv2 := congrArg Fin.val hiv
        have := hb.1
        dsimp [v] at hv2
        omega
      · exact absurd hst huniq.1
      · rcases hc_mem with rfl | rfl | rfl | rfl
        · exact huniq.2.1 hcol
        · exact huniq.2.2.1 hcol
        · exact huniq.2.2.2.1 hcol
        · exact huniq.2.2.2.2.1 hcol
    rcases hb.2.2.2 with ⟨u, hu, huw⟩
    let r := u % p₀
    have hr_lt : r < p₀ := Nat.mod_lt u hp₀_pos
    have hr_m' : r < m' := by omega
    have hX_u_r : X ⟨u, by omega⟩ = X ⟨r, by omega⟩ := by
      have hmod : u % p₀ = r % p₀ := by simp [r, Nat.mod_eq_of_lt hr_lt]
      have htot := hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod X p₀).mp hp₀)
        ⟨u, by omega⟩ ⟨r, by omega⟩ hmod
      exact Sym.toFin_injective htot
    have hX_us_rs : X ⟨u + s, hu⟩ = X ⟨r + s, by omega⟩ := by
      have hmod : (u + s) % p₀ = (r + s) % p₀ := by
        dsimp [r]
        exact (Nat.mod_add_mod u p₀ s).symm
      have htot := hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod X p₀).mp hp₀)
        ⟨u + s, hu⟩ ⟨r + s, by omega⟩ hmod
      exact Sym.toFin_injective htot
    by_cases hrs_lt : r + s < m'
    · refine ⟨s, hb.1, by omega, ?_, ?_⟩
      · intro j hj
        exact hb.2.2.1 j (by omega)
      · refine ⟨r, hrs_lt, ?_⟩
        dsimp [B]
        rw [← hX_u_r, ← hX_us_rs]
        exact huw
    · refine ⟨p₀ - s, by omega, by omega, ?_, ?_⟩
      · intro j hj
        have hjp : j + p₀ < mX := by omega
        have hrel := hb.2.2.1 (j + (p₀ - s)) (by omega)
        have hXj : X ⟨j, by omega⟩ = X ⟨j + p₀, hjp⟩ := hp₀ j (by omega)
        have hidx1 : (⟨j + (p₀ - s) + s, by omega⟩ : Fin mX) = ⟨j + p₀, hjp⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hrel
        dsimp [B]
        rw [hXj]
        rcases hrel with ⟨hnq1, hnq2, hcase⟩
        refine ⟨hnq2, hnq1, ?_⟩
        rcases hcase with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inr ⟨hcol, hst⟩)
        · exact Or.inr (Or.inl ⟨hst, hcol⟩)
      · refine ⟨r + s - p₀, by omega, ?_⟩
        have hidx1 : (⟨(r + s - p₀) + (p₀ - s), by omega⟩ : Fin m') = ⟨r, hr_m'⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1]
        have hBr' : B ⟨r + s - p₀, by omega⟩ = X ⟨r + s, by omega⟩ := by
          dsimp [B]
          have heq := hp₀ (r + s - p₀) (by omega)
          have hidx2 : (⟨(r + s - p₀) + p₀, by omega⟩ : Fin mX) = ⟨r + s, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx2] at heq
          exact heq
        have hBr : B ⟨r, hr_m'⟩ = X ⟨r, by omega⟩ := rfl
        change B ⟨r + s - p₀, by omega⟩ = .star ∧ B ⟨r, hr_m'⟩ = .col c ∨
          B ⟨r + s - p₀, by omega⟩ = .col c ∧ B ⟨r, hr_m'⟩ = .star
        rw [hBr', hBr, ← hX_us_rs, ← hX_u_r]
        rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩

private theorem contractX_blocksCross {mX mY q dstar p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → FullMatch1 X p → p₀ ≤ p)
    (hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hb : BlocksCross X Y c delta) :
    ∃ delta', BlocksCross (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y c delta' := by
  let m' := mX - p₀
  let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
  rcases hb.2 with ⟨x₀, hx₀, y₀, hy₀, hrel₀, hw₀⟩
  by_cases hx_lt : x₀ < m'
  · refine ⟨delta, ?_, ?_⟩
    · intro x hx y hy hrel
      exact hb.1 x (by omega) y hy hrel
    · exact ⟨x₀, hx_lt, y₀, hy₀, hrel₀, hw₀⟩
  · have hx₀_ge_p₀ : p₀ ≤ x₀ := by
      apply Classical.byContradiction
      intro hx_lt_p₀
      have hx_gt : dstar < slotDist mX ⟨x₀, hx₀⟩ := by
        dsimp [slotDist]
        omega
      have hx_deg := no_step_outside_dom (rfl : m' = mX - p₀) hmin_p (u := ⟨x₀, hx₀⟩)
        (by dsimp; omega) (by dsimp; omega)
      have huniq := isolated_slot_unique_X hinv hx_gt hx_deg
      rcases hw₀ with ⟨hst, _⟩ | ⟨_, hst⟩
      · exact huniq.1 hst
      · exact absurd hst (hinv.noStarY ⟨y₀, hy₀⟩)
    refine ⟨delta - (p₀ : Int), ?_, ?_⟩
    · intro x hx y hy hrel
      have hxp : x + p₀ < mX := by omega
      have hB_eq : X ⟨x, by omega⟩ = X ⟨x + p₀, hxp⟩ := hp₀ x hxp
      have h := hb.1 (x + p₀) hxp y hy (by omega)
      dsimp only
      rw [hB_eq]
      exact h
    · refine ⟨x₀ - p₀, by omega, y₀, hy₀, by omega, ?_⟩
      have hB_eq : X ⟨x₀ - p₀, by omega⟩ = X ⟨x₀, hx₀⟩ := by
        have heq := hp₀ (x₀ - p₀) (by omega)
        have hidx : (⟨(x₀ - p₀) + p₀, by omega⟩ : Fin mX) = ⟨x₀, hx₀⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at heq
        exact heq
      dsimp only
      rw [hB_eq]
      exact hw₀

private theorem contractX_blocks2 {mX mY q dstar p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → FullMatch1 X p → p₀ ≤ p)
    (hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hb : Blocks2 X Y c) :
    Blocks2 (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · rcases contractX_blocks1 hinv hc_mem hp₀_pos hp₀_lt hp₀ hmin_p hmd hpd hbx with ⟨s', hs'⟩
    exact Or.inl ⟨s', hs'⟩
  · exact Or.inr (Or.inl ⟨s, hby⟩)
  · rcases contractX_blocksCross hinv hp₀_pos hp₀_lt hp₀ hmin_p hmd hpd hbc with ⟨d', hd'⟩
    exact Or.inr (Or.inr ⟨d', hd'⟩)

private theorem contractY_splitVisInv {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hpY_pos : 0 < pY) (hpY_lt : pY < mY) (hpY : FullMatch1 Y pY)
    (hmin_p : ∀ p, 0 < p → p < mY → FullMatch1 Y p → pY ≤ p)
    (hmd : dstar + 2 ≤ mY - pY) :
    let mY' := mY - pY
    let B : PWord mY' q := fun j => Y ⟨j.val, by omega⟩
    SplitVisInv X B dstar c₀ c₁ c₂ c₃ := by
  intro mY' B
  refine ⟨hinv.minX, ?_, ?_, hinv.starConnX, hinv.reachX, ?_, ?_, ?_⟩
  · intro j hj
    exact hinv.noStarY ⟨j.val, by omega⟩ hj
  · intro u
    cases u with
    | inl i => exact hinv.noQmark (.inl i)
    | inr j => exact hinv.noQmark (.inr ⟨j.val, by omega⟩)
  · intro j hj
    have hr := border_proj_reach1 hpY_pos hpY_lt hpY hmin_p (rfl : mY' = mY - pY) hmd
      (hinv.reachY ⟨j.val, by omega⟩ hj) (Or.inl j.isLt)
    have hidx : (⟨if j.val < mY' then j.val else j.val - pY, by split <;> omega⟩ : Fin mY') = j :=
      Fin.ext (by simp [j.isLt])
    rw [hidx] at hr
    exact hr
  · intro c hn0 hn1 hn2 hn3 i hi hnr
    rcases hinv.unreachX c hn0 hn1 hn2 hn3 i hi hnr with ⟨hnoY, hconn⟩
    exact ⟨fun j => hnoY ⟨j.val, by omega⟩, hconn⟩
  · intro c hn0 hn1 hn2 hn3 j hj hnr
    have hnrY : ¬ Reach1 Y dstar ⟨j.val, by omega⟩ := by
      intro hrY
      have hrB := border_proj_reach1 hpY_pos hpY_lt hpY hmin_p (rfl : mY' = mY - pY) hmd
        hrY (Or.inl j.isLt)
      have hidx : (⟨if j.val < mY' then j.val else j.val - pY, by split <;> omega⟩ : Fin mY') = j :=
        Fin.ext (by simp [j.isLt])
      rw [hidx] at hrB
      exact hnr hrB
    rcases hinv.unreachY c hn0 hn1 hn2 hn3 ⟨j.val, by omega⟩ hj hnrY with ⟨hnoX, hconn⟩
    refine ⟨hnoX, fun j₁ j₂ h1 h2 => ?_⟩
    have hc := hconn ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ h1 h2
    have hbp := border_proj_symPath1 hpY_pos hpY_lt hpY hmin_p (rfl : mY' = mY - pY) hc
      (Or.inl j₁.isLt) (Or.inl j₂.isLt)
    have hidx1 : (⟨if j₁.val < mY' then j₁.val else j₁.val - pY, by split <;> omega⟩ : Fin mY') = j₁ :=
      Fin.ext (by simp [j₁.isLt])
    have hidx2 : (⟨if j₂.val < mY' then j₂.val else j₂.val - pY, by split <;> omega⟩ : Fin mY') = j₂ :=
      Fin.ext (by simp [j₂.isLt])
    rw [hidx1, hidx2] at hbp
    exact hbp

private theorem contractY_blocks2 {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hpY_pos : 0 < pY) (hpY_lt : pY < mY) (hpY : FullMatch1 Y pY)
    (hmin_p : ∀ p, 0 < p → p < mY → FullMatch1 Y p → pY ≤ p)
    (hmd : dstar + 2 ≤ mY - pY) (hpd : pY ≤ mY - dstar - 2)
    (hb : Blocks2 X Y c) :
    Blocks2 X (fun j : Fin (mY - pY) => Y ⟨j.val, by omega⟩) c := by
  let m' := mY - pY
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact Or.inl ⟨s, hbx⟩
  · rcases blocks1_exists_star hby with ⟨j, hj⟩
    exact absurd hj (hinv.noStarY j)
  · rcases hbc.2 with ⟨x₀, hx₀, y₀, hy₀, hrel₀, hw₀⟩
    by_cases hy_lt : y₀ < m'
    · refine Or.inr (Or.inr ⟨delta, ?_, ?_⟩)
      · intro x hx y hy hrel
        exact hbc.1 x hx y (by omega) hrel
      · exact ⟨x₀, hx₀, y₀, hy_lt, hrel₀, hw₀⟩
    · have hy₀_ge_pY : pY ≤ y₀ := by
        apply Classical.byContradiction
        intro hy_lt_pY
        have hy_gt : dstar < slotDist mY ⟨y₀, hy₀⟩ := by
          dsimp [slotDist]
          omega
        have hy_deg := no_step_outside_dom (rfl : m' = mY - pY) hmin_p (u := ⟨y₀, hy₀⟩)
          (by dsimp; omega) (by dsimp; omega)
        have huniq := isolated_slot_unique_Y hinv hy_gt hy_deg
        rcases hw₀ with ⟨_, hcol⟩ | ⟨_, hst⟩
        · rcases hc_mem with rfl | rfl | rfl | rfl
          · exact huniq.2.1 hcol
          · exact huniq.2.2.1 hcol
          · exact huniq.2.2.2.1 hcol
          · exact huniq.2.2.2.2.1 hcol
        · exact huniq.1 hst
      refine Or.inr (Or.inr ⟨delta + (pY : Int), ?_, ?_⟩)
      · intro x hx y hy hrel
        have hyp : y + pY < mY := by omega
        have hB_eq : Y ⟨y, by omega⟩ = Y ⟨y + pY, hyp⟩ := hpY y hyp
        have h := hbc.1 x hx (y + pY) hyp (by omega)
        dsimp only
        rw [hB_eq]
        exact h
      · refine ⟨x₀, hx₀, y₀ - pY, by omega, by omega, ?_⟩
        have hB_eq : Y ⟨y₀ - pY, by omega⟩ = Y ⟨y₀, hy₀⟩ := by
          have heq := hpY (y₀ - pY) (by omega)
          have hidx : (⟨(y₀ - pY) + pY, by omega⟩ : Fin mY) = ⟨y₀, hy₀⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at heq
          exact heq
        dsimp only
        rw [hB_eq]
        exact hw₀

/-! ### Part 4: Isolated Interior Base Cases and Strong-Induction `split_vis_at_most_three` -/

private theorem split_vis_isolated_X_fwd {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hst_L : X ⟨dstar, by omega⟩ = .star)
    (hdeg_all : ∀ p, 0 < p → FullMatch1 X p → mX - dstar - 1 ≤ p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  let xIsol : Fin mX := ⟨dstar + 1, by omega⟩
  have hxIsol_gt : dstar < slotDist mX xIsol := by
    dsimp [slotDist, xIsol]; omega
  have hxIsol_deg : ∀ p, 0 < p → FullMatch1 X p → ¬ (xIsol.val + p < mX) ∧ ¬ (p ≤ xIsol.val) := by
    intro p hp0 hfm
    have hp_ge := hdeg_all p hp0 hfm
    dsimp [xIsol]; omega
  have huniq := isolated_slot_unique_X hinv hxIsol_gt hxIsol_deg
  have hstar_deg : ∀ p, 0 < p → FullMatch1 X p →
      ¬ (dstar + p < mX) ∧ ¬ (p ≤ dstar) := by
    intro p hp0 hfm
    have hp_ge := hdeg_all p hp0 hfm
    constructor
    · intro hdp
      have hpeq : p = mX - 1 - dstar := by omega
      have hfm' := hfm dstar hdp
      rw [hst_L] at hfm'
      have hd_end := hinv.minX.2 ⟨dstar + p, hdp⟩ hfm'.symm
      dsimp [slotDist] at hd_end
      omega
    · omega
  have hstar_uniq : ∀ i : Fin mX, X i = .star → i = ⟨dstar, by omega⟩ := by
    intro i hi
    exact symPath1_ne_of_deg0 hstar_deg (hinv.starConnX ⟨dstar, by omega⟩ i hst_L hi)
  have hshift_eq_X : ∀ {c : Fin q} {s : Nat},
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks1 X c s → s = mX - 1 - dstar := by
    intro c s hcm hbx
    rcases hbx.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · have hij := hstar_uniq ⟨j, by omega⟩ hst
      have hj_eq : j = dstar := congrArg Fin.val hij
      have hs_le := blocks1_le_sub_dstar hbx hinv.minX.2
      have hnot_gt : ¬ (s < mX - 1 - dstar) := by
        intro hslt
        have hm' : dstar + 1 + s < mX := by omega
        have hrel := blocks1_pair_rel hbx (j := dstar + 1) hm'
        rcases hrel with heq | ⟨hst', _⟩ | ⟨hcol', _⟩
        · have hi := huniq.2.2.2.2.2.2 ⟨dstar + 1 + s, hm'⟩ heq.symm
          have hv := congrArg Fin.val hi
          have := hbx.1
          dsimp [xIsol] at hv; omega
        · exact huniq.1 hst'
        · rcases hcm with rfl | rfl | rfl | rfl
          · exact huniq.2.1 hcol'
          · exact huniq.2.2.1 hcol'
          · exact huniq.2.2.2.1 hcol'
          · exact huniq.2.2.2.2.1 hcol'
      omega
    · have hij := hstar_uniq ⟨j + s, hj⟩ hst
      have hj_eq : j + s = dstar := congrArg Fin.val hij
      have hjs_ge := hbx.1
      have hnot_gt : ¬ (s < mX - 1 - dstar) := by
        intro hslt
        have hle_d : s ≤ dstar := by omega
        have hm' : (dstar + 1 - s) + s < mX := by omega
        have hrel := blocks1_pair_rel hbx (j := dstar + 1 - s) hm'
        have hidx1 : (⟨dstar + 1 - s + s, hm'⟩ : Fin mX) = xIsol := Fin.ext (by dsimp [xIsol]; omega)
        rw [hidx1] at hrel
        rcases hrel with heq | ⟨_, hcol'⟩ | ⟨_, hst'⟩
        · have hi := huniq.2.2.2.2.2.2 ⟨dstar + 1 - s, by omega⟩ heq
          have hv := congrArg Fin.val hi
          dsimp [xIsol] at hv; omega
        · rcases hcm with rfl | rfl | rfl | rfl
          · exact huniq.2.1 hcol'
          · exact huniq.2.2.1 hcol'
          · exact huniq.2.2.2.1 hcol'
          · exact huniq.2.2.2.2.1 hcol'
        · exact huniq.1 hst'
      omega
  have hdelta_eq : ∀ {c : Fin q} {delta : Int},
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → BlocksCross X Y c delta →
      delta = (dstar : Int) + 1 - (mY : Int) := by
    intro c delta hcm hbc
    rcases hbc.2 with ⟨x, hx, y, hy, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
    · have hix := hstar_uniq ⟨x, hx⟩ hst
      have hx_eq : x = dstar := congrArg Fin.val hix
      have hy_end : y = mY - 1 := by
        apply Classical.byContradiction
        intro hylt
        have hx1 : dstar + 1 < mX := by omega
        have hy1 : y + 1 < mY := by omega
        have hrel1 := (hbc.1 (dstar + 1) hx1 (y + 1) hy1 (by omega)).2.2
        rcases hrel1 with heq | ⟨hst', _⟩ | ⟨hcol', _⟩
        · exact huniq.2.2.2.2.2.1 ⟨y + 1, hy1⟩ heq.symm
        · exact huniq.1 hst'
        · rcases hcm with rfl | rfl | rfl | rfl
          · exact huniq.2.1 hcol'
          · exact huniq.2.2.1 hcol'
          · exact huniq.2.2.2.1 hcol'
          · exact huniq.2.2.2.2.1 hcol'
      omega
    · exact absurd hst (hinv.noStarY ⟨y, hy⟩)
  have hb_col_cases : ∀ {c : Fin q},
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      Blocks1 X c (mX - 1 - dstar) ∨ BlocksCross X Y c ((dstar : Int) + 1 - (mY : Int)) := by
    intro c hcm hb
    rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
    · have hs := hshift_eq_X hcm hbx
      subst hs
      exact Or.inl hbx
    · rcases blocks1_exists_star hby with ⟨j, hj⟩
      exact absurd hj (hinv.noStarY j)
    · have hd := hdelta_eq hcm hbc
      subst hd
      exact Or.inr hbc
  have hp0 := hb_col_cases (Or.inl rfl) hb0
  have hp1 := hb_col_cases (Or.inr (Or.inl rfl)) hb1
  have hp2 := hb_col_cases (Or.inr (Or.inr (Or.inl rfl))) hb2
  have hp3 := hb_col_cases (Or.inr (Or.inr (Or.inr rfl))) hb3
  rcases hp0 with h0X | h0C
  · rcases hp1 with h1X | h1C
    · exact h01 (blocks1_same_shift_eq_col h0X h1X)
    · rcases hp2 with h2X | h2C
      · exact h02 (blocks1_same_shift_eq_col h0X h2X)
      · exact h12 (blocksCross_same_eq_col h1C h2C)
  · rcases hp1 with h1X | h1C
    · rcases hp2 with h2X | h2C
      · exact h12 (blocks1_same_shift_eq_col h1X h2X)
      · exact h02 (blocksCross_same_eq_col h0C h2C)
    · exact h01 (blocksCross_same_eq_col h0C h1C)

private theorem split_vis_isolated_X {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hnoF : ¬ ∃ p, 0 < p ∧ p < mX - dstar - 1 ∧ FullMatch1 X p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hdeg_all : ∀ p, 0 < p → FullMatch1 X p → mX - dstar - 1 ≤ p := by
    intro p hp0 hfm
    exact Classical.byContradiction fun hlt => hnoF ⟨p, hp0, by omega, hfm⟩
  rcases hinv.minX.1 with ⟨i_st, hi_st, hi_d⟩
  have hcases : i_st.val = dstar ∨ i_st.val = mX - 1 - dstar := by
    dsimp [slotDist] at hi_d
    omega
  rcases hcases with hiL | hiR
  · have hst_L : X ⟨dstar, by omega⟩ = .star := by
      have heq : (⟨dstar, by omega⟩ : Fin mX) = i_st := Fin.ext hiL.symm
      rw [heq]; exact hi_st
    exact split_vis_isolated_X_fwd hinv hd1 hmX hst_L hdeg_all h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
  · have hst_rev : X.reverse ⟨dstar, by omega⟩ = .star := by
      dsimp [PWord.reverse]
      have heq : (⟨mX - 1 - dstar, by omega⟩ : Fin mX) = i_st := Fin.ext hiR.symm
      rw [heq]; exact hi_st
    have hdeg_rev : ∀ p, 0 < p → FullMatch1 X.reverse p → mX - dstar - 1 ≤ p := by
      intro p hp0 hfm
      have hfm' := fullMatch1_reverse hfm
      rw [PWord.reverse_reverse] at hfm'
      exact hdeg_all p hp0 hfm'
    exact split_vis_isolated_X_fwd (splitVisInv_reverse hinv) hd1 hmX hst_rev hdeg_rev
      h01 h02 h03 h12 h13 h23
      (blocks2_reverse hb0) (blocks2_reverse hb1) (blocks2_reverse hb2) (blocks2_reverse hb3)

private theorem ccenter_X_single_star {mX q dstar : Nat} {X : PWord mX q}
    (hd1 : 1 ≤ dstar) (hmin : HasMinStarDist1 X dstar) (hmX : mX ≤ 2 * dstar + 2)
    (hconn : ∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → StarConn1 X i₁ i₂)
    {i₁ i₂ : Fin mX} (hi₁ : X i₁ = .star) (hi₂ : X i₂ = .star) : i₁ = i₂ := by
  have hdeg : ∀ {i : Fin mX}, X i = .star →
      ∀ p, 0 < p → FullMatch1 X p → ¬ (i.val + p < mX) ∧ ¬ (p ≤ i.val) := by
    intro i hi p hp0 hfm
    have hdi := hmin.2 i hi
    dsimp [slotDist] at hdi
    constructor
    · intro hadd
      have hfm' := hfm i.val hadd
      rw [hi] at hfm'
      have hd2 := hmin.2 ⟨i.val + p, hadd⟩ hfm'.symm
      dsimp [slotDist] at hd2
      have hp1 : p = 1 := by omega
      subst hp1
      have hsub : dstar - 1 + 1 < mX := by omega
      have hfmL := hfm (dstar - 1) hsub
      have hidx : (⟨dstar - 1 + 1, hsub⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
      rw [hidx, hi] at hfmL
      have hd3 := hmin.2 ⟨dstar - 1, by omega⟩ hfmL
      dsimp [slotDist] at hd3
      omega
    · intro hsub
      have hfm' := hfm (i.val - p) (by omega)
      have hidx : (⟨i.val - p + p, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
      rw [hidx, hi] at hfm'
      have hd2 := hmin.2 ⟨i.val - p, by omega⟩ hfm'
      dsimp [slotDist] at hd2
      have hp1 : p = 1 := by omega
      subst hp1
      have hadd : i.val + 1 < mX := by omega
      have hfmR := hfm i.val hadd
      rw [hi] at hfmR
      have hd3 := hmin.2 ⟨i.val + 1, hadd⟩ hfmR.symm
      dsimp [slotDist] at hd3
      omega
  exact (symPath1_ne_of_deg0 (hdeg hi₁) (hconn i₁ i₂ hi₁ hi₂)).symm

private theorem split_vis_isolated_Y {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1 : 1 ≤ dstar) (hmX : mX ≤ 2 * dstar + 2) (hmY : 2 * dstar + 3 ≤ mY)
    (hnoF : ¬ ∃ p, 0 < p ∧ p < mY - dstar - 1 ∧ FullMatch1 Y p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hdegY_all : ∀ p, 0 < p → FullMatch1 Y p → mY - dstar - 1 ≤ p := by
    intro p hp0 hfm
    exact Classical.byContradiction fun hlt => hnoF ⟨p, hp0, by omega, hfm⟩
  have huniq_Y : ∀ {j : Fin mY}, dstar < slotDist mY j →
      Y j ≠ .star ∧
      Y j ≠ .col c₀ ∧ Y j ≠ .col c₁ ∧ Y j ≠ .col c₂ ∧ Y j ≠ .col c₃ ∧
      (∀ i : Fin mX, X i ≠ Y j) ∧
      (∀ j' : Fin mY, Y j' = Y j → j' = j) := by
    intro j hj_gt
    have hdeg_j : ∀ p, 0 < p → FullMatch1 Y p → ¬ (j.val + p < mY) ∧ ¬ (p ≤ j.val) := by
      intro p hp0 hfm
      have hp_ge := hdegY_all p hp0 hfm
      dsimp [slotDist] at hj_gt
      omega
    exact isolated_slot_unique_Y hinv hj_gt hdeg_j
  let Y_q : PWord mY q := fun j => if dstar < slotDist mY j then .qmark else Y j
  have hYq_ne : ∀ {j : Fin mY}, ¬ (dstar < slotDist mY j) → Y_q j = Y j := by
    intro j hle
    dsimp [Y_q]
    simp [hle]
  have hmin2 : HasMinStarDist2 X Y_q dstar := by
    constructor
    · rcases hinv.minX.1 with ⟨i, hi_st, hi_d⟩
      exact ⟨.inl i, hi_st, hi_d⟩
    · intro u hu
      cases u with
      | inl i => exact hinv.minX.2 i hu
      | inr j =>
        dsimp [pairAt, Y_q] at hu
        by_cases hgt : dstar < slotDist mY j
        · simp [hgt] at hu
        · simp only [hgt, ↓reduceIte] at hu
          exact absurd hu (hinv.noStarY j)
  rcases hinv.minX.1 with ⟨i_st, hi_st, _⟩
  have huniq_star : ∀ u : VSlot mX mY, pairAt X Y_q u = .star → u = .inl i_st := by
    intro u hu
    cases u with
    | inl i =>
      exact congrArg Sum.inl (ccenter_X_single_star hd1 hinv.minX hmX hinv.starConnX hu hi_st)
    | inr j =>
      dsimp [pairAt, Y_q] at hu
      by_cases hgt : dstar < slotDist mY j
      · simp [hgt] at hu
      · simp only [hgt, ↓reduceIte] at hu
        exact absurd hu (hinv.noStarY j)
  have houter : ∀ u : VSlot mX mY, dstar < vslotDist2 mX mY u → pairAt X Y_q u = .qmark := by
    intro u hgt
    cases u with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hgt
      omega
    | inr j =>
      dsimp [vslotDist2] at hgt
      dsimp [pairAt, Y_q]
      simp [hgt]
  have hblk_to_Yq : ∀ {c : Fin q},
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c → Blocks2 X Y_q c := by
    intro c hcm hb
    rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
    · exact Or.inl ⟨s, hbx⟩
    · rcases blocks1_exists_star hby with ⟨j, hj⟩
      exact absurd hj (hinv.noStarY j)
    · have hy_not_gt : ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
          (x : Int) - delta = (y : Int) → ¬ (dstar < slotDist mY ⟨y, hy⟩) := by
        intro x hx y hy hrel hgt
        have huq := huniq_Y hgt
        have hrel_p := (hbc.1 x hx y hy hrel).2.2
        rcases hrel_p with heq | ⟨_, hcol⟩ | ⟨hcol, hst⟩
        · exact huq.2.2.2.2.2.1 ⟨x, hx⟩ heq
        · rcases hcm with rfl | rfl | rfl | rfl
          · exact huq.2.1 hcol
          · exact huq.2.2.1 hcol
          · exact huq.2.2.2.1 hcol
          · exact huq.2.2.2.2.1 hcol
        · exact huq.1 hst
      refine Or.inr (Or.inr ⟨delta, ?_, ?_⟩)
      · intro x hx y hy hrel
        have hng := hy_not_gt x hx y hy hrel
        have hYeq : Y_q ⟨y, hy⟩ = Y ⟨y, hy⟩ := hYq_ne hng
        rw [hYeq]
        exact hbc.1 x hx y hy hrel
      · rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
        have hng := hy_not_gt x hx y hy hrel
        have hYeq : Y_q ⟨y, hy⟩ = Y ⟨y, hy⟩ := hYq_ne hng
        refine ⟨x, hx, y, hy, hrel, ?_⟩
        rw [hYeq]
        exact hw
  exact two_word_1h_at_most_three hmin2 (.inl i_st) huniq_star houter
    h01 h02 h03 h12 h13 h23
    (hblk_to_Yq (Or.inl rfl) hb0)
    (hblk_to_Yq (Or.inr (Or.inl rfl)) hb1)
    (hblk_to_Yq (Or.inr (Or.inr (Or.inl rfl))) hb2)
    (hblk_to_Yq (Or.inr (Or.inr (Or.inr rfl))) hb3)

private theorem split_vis_at_most_three_aux :
    ∀ (n mX mY q dstar : Nat) (X : PWord mX q) (Y : PWord mY q) {c₀ c₁ c₂ c₃ : Fin q},
      mX + mY ≤ n →
      1 ≤ dstar →
      SplitVisInv X Y dstar c₀ c₁ c₂ c₃ →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      Blocks2 X Y c₀ → Blocks2 X Y c₁ → Blocks2 X Y c₂ → Blocks2 X Y c₃ → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro mX mY q dstar X Y c₀ c₁ c₂ c₃ hsum hd1 hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    by_cases hmX_le : mX ≤ 2 * dstar + 2
    · by_cases hmY_le : mY ≤ 2 * dstar + 2
      · have hmin2 : HasMinStarDist2 X Y dstar := by
          constructor
          · rcases hinv.minX.1 with ⟨i, hi_st, hi_d⟩
            exact ⟨.inl i, hi_st, hi_d⟩
          · intro u hu
            cases u with
            | inl i => exact hinv.minX.2 i hu
            | inr j => exact absurd hu (hinv.noStarY j)
        have hvis : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark → Reach2 X Y dstar u := by
          intro u hnq
          refine Reach2.shell u hnq ?_
          cases u with
          | inl i => dsimp [vslotDist2, slotDist]; omega
          | inr j => dsimp [vslotDist2, slotDist]; omega
        have hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star →
            StarConn X Y u v := by
          intro u v hu hv
          cases u with
          | inl i₁ =>
            cases v with
            | inl i₂ => exact starConn1_to_starConn Y (hinv.starConnX i₁ i₂ hu hv)
            | inr j => exact absurd hv (hinv.noStarY j)
          | inr j => exact absurd hu (hinv.noStarY j)
        exact two_word_ccenter_at_most_three hmin2 hmX_le hmY_le hvis hsconn
          h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
      · have hmY_gt : 2 * dstar + 3 ≤ mY := by omega
        by_cases hexY : ∃ p, 0 < p ∧ p < mY - dstar - 1 ∧ FullMatch1 Y p
        · rcases fullMatch1_min_exists (by
              rcases hexY with ⟨p, h1, h2, h3⟩
              exact ⟨p, h1, by omega, h3⟩) with ⟨pY, hpY_pos, hpY_lt, hpY, hmin_p⟩
          have hpY_bound : pY < mY - dstar - 1 := by
            rcases hexY with ⟨p, h1, h2, h3⟩
            have := hmin_p p h1 (by omega) h3
            omega
          have hmdY : dstar + 2 ≤ mY - pY := by omega
          have hpdY : pY ≤ mY - dstar - 2 := by omega
          have hinv' := contractY_splitVisInv hinv hpY_pos hpY_lt hpY hmin_p hmdY
          exact ih (mX + (mY - pY)) (by omega) mX (mY - pY) q dstar X _ (by omega) hd1 hinv'
            h01 h02 h03 h12 h13 h23
            (contractY_blocks2 hinv (Or.inl rfl) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb0)
            (contractY_blocks2 hinv (Or.inr (Or.inl rfl)) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb1)
            (contractY_blocks2 hinv (Or.inr (Or.inr (Or.inl rfl))) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb2)
            (contractY_blocks2 hinv (Or.inr (Or.inr (Or.inr rfl))) hpY_pos hpY_lt hpY hmin_p hmdY hpdY hb3)
        · exact split_vis_isolated_Y hinv hd1 hmX_le hmY_gt hexY
            h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · have hmX_gt : 2 * dstar + 3 ≤ mX := by omega
      by_cases hexX : ∃ p, 0 < p ∧ p < mX - dstar - 1 ∧ FullMatch1 X p
      · rcases fullMatch1_min_exists (by
            rcases hexX with ⟨p, h1, h2, h3⟩
            exact ⟨p, h1, by omega, h3⟩) with ⟨p₀, hp₀_pos, hp₀_lt, hp₀, hmin_p⟩
        have hp₀_bound : p₀ < mX - dstar - 1 := by
          rcases hexX with ⟨p, h1, h2, h3⟩
          have := hmin_p p h1 (by omega) h3
          omega
        have hmdX : 2 * dstar + 1 ≤ mX - p₀ :=
          (min_period_ge_dstar_add_one hinv.minX hp₀_pos hp₀_bound hp₀).2
        have hmdX' : dstar + 2 ≤ mX - p₀ := by omega
        have hpdX : p₀ ≤ mX - dstar - 2 := by omega
        have hinv' := contractX_splitVisInv hinv hp₀_pos hp₀_lt hp₀ hmin_p hmdX hpdX
        exact ih ((mX - p₀) + mY) (by omega) (mX - p₀) mY q dstar _ Y (by omega) hd1 hinv'
          h01 h02 h03 h12 h13 h23
          (contractX_blocks2 hinv (Or.inl rfl) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb0)
          (contractX_blocks2 hinv (Or.inr (Or.inl rfl)) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb1)
          (contractX_blocks2 hinv (Or.inr (Or.inr (Or.inl rfl))) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb2)
          (contractX_blocks2 hinv (Or.inr (Or.inr (Or.inr rfl))) hp₀_pos hp₀_lt hp₀ hmin_p hmdX' hpdX hb3)
      · exact split_vis_isolated_X hinv hd1 hmX_gt hexX
          h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3

/-- General split-word visibility ceiling for arbitrary `(mX, mY)` and `1 ≤ dstar`. -/
theorem split_vis_at_most_three {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar)
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False :=
  split_vis_at_most_three_aux (mX + mY) mX mY q dstar X Y (Nat.le_refl _) hd1 hinv
    h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3

/-! ### Part 5: Elimination of Narrow/Absent Cross-`F` in `SquareRegime2BoundAt` -/

private theorem no_wide_cross_endpoints_in_shell {m dstar : Nat} {delta : Int}
    (hnowide : crossWidth m m delta ≤ dstar + 1)
    {i j : Fin m} (hrel : (i.val : Int) - delta = (j.val : Int)) :
    slotDist m i ≤ dstar ∧ slotDist m j ≤ dstar := by
  dsimp [crossWidth] at hnowide
  dsimp [slotDist]
  omega

private theorem no_wide_cross_not_both_star {m q dstar : Nat}
    {X Y : PWord m q} (hd1 : 1 ≤ dstar)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {delta : Int} (hfc : FullMatchCross X Y delta)
    {i j : Fin m} (hrel : (i.val : Int) - delta = (j.val : Int)) :
    ¬ (X i = .star ∧ Y j = .star) := by
  rintro ⟨hXi, hYj⟩
  have hd_i : dstar ≤ slotDist m i := hmin.2 (.inl i) hXi
  have hd_j : dstar ≤ slotDist m j := hmin.2 (.inr j) hYj
  have hcw := hnowide delta hfc
  dsimp [crossWidth] at hcw
  dsimp [slotDist] at hd_i hd_j
  omega

private theorem reach2_to_reach1_of_no_wide_cross {m q dstar : Nat}
    {X Y : PWord m q}
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {u : VSlot m m} (hr : Reach2 X Y dstar u) :
    (∀ i : Fin m, u = .inl i → Reach1 X dstar i) ∧
    (∀ j : Fin m, u = .inr j → Reach1 Y dstar j) := by
  induction hr with
  | shell a hnq hle =>
    constructor
    · intro i hi; subst hi; exact Reach1.shell i hnq hle
    · intro j hj; subst hj; exact Reach1.shell j hnq hle
  | step a b _ hedge hbnq ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · constructor
      · intro i heq
        have hieq : i₂ = i := Sum.inl.inj heq
        subst hieq
        have hr₁ := ih.1 i₁ rfl
        have hidx : (⟨i₁.val + p, by omega⟩ : Fin m) = i₂ := Fin.ext hi.symm
        have hstep := Reach1.stepRight i₁ p hp0 hfm (by omega) hr₁ (by rw [hidx]; exact hbnq)
        rw [hidx] at hstep
        exact hstep
      · intro j heq; exact absurd heq (fun h => by cases h)
    · constructor
      · intro i heq
        have hile : i₁ = i := Sum.inl.inj heq
        subst hile
        have hr₂ := ih.1 i₂ rfl
        have hsub : p ≤ i₂.val := by omega
        have hidx : (⟨i₂.val - p, by omega⟩ : Fin m) = i₁ := Fin.ext (by dsimp; omega)
        have hstep := Reach1.stepLeft i₂ p hp0 hfm hsub hr₂ (by rw [hidx]; exact hbnq)
        rw [hidx] at hstep
        exact hstep
      · intro j heq; exact absurd heq (fun h => by cases h)
    · constructor
      · intro i heq; exact absurd heq (fun h => by cases h)
      · intro j heq
        have hjeq : j₂ = j := Sum.inr.inj heq
        subst hjeq
        have hr₁ := ih.2 j₁ rfl
        have hidx : (⟨j₁.val + p, by omega⟩ : Fin m) = j₂ := Fin.ext hj.symm
        have hstep := Reach1.stepRight j₁ p hp0 hfm (by omega) hr₁ (by rw [hidx]; exact hbnq)
        rw [hidx] at hstep
        exact hstep
    · constructor
      · intro i heq; exact absurd heq (fun h => by cases h)
      · intro j heq
        have hjeq : j₁ = j := Sum.inr.inj heq
        subst hjeq
        have hr₂ := ih.2 j₂ rfl
        have hsub : p ≤ j₂.val := by omega
        have hidx : (⟨j₂.val - p, by omega⟩ : Fin m) = j₁ := Fin.ext (by dsimp; omega)
        have hstep := Reach1.stepLeft j₂ p hp0 hfm hsub hr₂ (by rw [hidx]; exact hbnq)
        rw [hidx] at hstep
        exact hstep
    · have hs := (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).2
      constructor
      · intro i' heq; exact absurd heq (fun h => by cases h)
      · intro j' heq
        have hjeq : j = j' := Sum.inr.inj heq
        subst hjeq
        exact Reach1.shell j hbnq hs
    · have hs := (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).1
      constructor
      · intro i' heq
        have hieq : i = i' := Sum.inl.inj heq
        subst hieq
        exact Reach1.shell i hbnq hs
      · intro j' heq; exact absurd heq (fun h => by cases h)

private theorem starConn_to_X_of_no_wide_cross {m q dstar : Nat}
    {X Y : PWord m q} (hd1 : 1 ≤ dstar)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {i₀ : Fin m} {w : VSlot m m} (hc : StarConn X Y (.inl i₀) w) :
    ∃ i : Fin m, w = .inl i ∧ StarConn1 X i₀ i := by
  induction hc with
  | refl hu =>
    exact ⟨i₀, rfl, SymPath1.refl hu⟩
  | @step _ b _ hedge hwc ih =>
    rcases ih with ⟨i₁, rfl, hp⟩
    rcases hedge with ⟨ia, ib, p, hp0, hfm, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨ja, jb, p, hp0, hfm, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hia : ia = i₁ := Sum.inl.inj h1.symm
      subst hia
      subst h2
      have hidx : (⟨ia.val + p, by omega⟩ : Fin m) = ib := Fin.ext hi.symm
      refine ⟨ib, rfl, ?_⟩
      have hstep := SymPath1.stepRight p hp0 hfm (by omega) hp (by rw [hidx]; exact hwc)
      rw [hidx] at hstep
      exact hstep
    · have hib : ib = i₁ := Sum.inl.inj h1.symm
      subst hib
      subst h2
      have hsub : p ≤ ib.val := by omega
      have hidx : (⟨ib.val - p, by omega⟩ : Fin m) = ia := Fin.ext (by dsimp; omega)
      refine ⟨ia, rfl, ?_⟩
      have hstep := SymPath1.stepLeft p hp0 hfm hsub hp (by rw [hidx]; exact hwc)
      rw [hidx] at hstep
      exact hstep
    · exact absurd h1 (fun h => by cases h)
    · exact absurd h1 (fun h => by cases h)
    · have hia : ia = i₁ := Sum.inl.inj h1.symm
      subst hia
      subst h2
      have hst₁ : X ia = .star := symPath1_dst_eq hp
      exact absurd ⟨hst₁, hwc⟩ (no_wide_cross_not_both_star hd1 hmin hnowide hfc hrel)
    · exact absurd h1 (fun h => by cases h)

private theorem colorConn_unreached_X_of_no_wide_cross {m q dstar : Nat}
    {X Y : PWord m q} {c : Fin q}
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {i₀ : Fin m} (hnr : ¬ Reach1 X dstar i₀) {w : VSlot m m} (hc : ColorConn X Y c (.inl i₀) w) :
    ∃ i : Fin m, w = .inl i ∧ ColorConn1 X c i₀ i := by
  induction hc with
  | refl hu =>
    exact ⟨i₀, rfl, SymPath1.refl hu⟩
  | @step _ b _ hedge hwc ih =>
    rcases ih with ⟨i₁, rfl, hp⟩
    rcases hedge with ⟨ia, ib, p, hp0, hfm, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨ja, jb, p, hp0, hfm, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hia : ia = i₁ := Sum.inl.inj h1.symm
      subst hia
      subst h2
      have hidx : (⟨ia.val + p, by omega⟩ : Fin m) = ib := Fin.ext hi.symm
      refine ⟨ib, rfl, ?_⟩
      have hstep := SymPath1.stepRight p hp0 hfm (by omega) hp (by rw [hidx]; exact hwc)
      rw [hidx] at hstep
      exact hstep
    · have hib : ib = i₁ := Sum.inl.inj h1.symm
      subst hib
      subst h2
      have hsub : p ≤ ib.val := by omega
      have hidx : (⟨ib.val - p, by omega⟩ : Fin m) = ia := Fin.ext (by dsimp; omega)
      refine ⟨ia, rfl, ?_⟩
      have hstep := SymPath1.stepLeft p hp0 hfm hsub hp (by rw [hidx]; exact hwc)
      rw [hidx] at hstep
      exact hstep
    · exact absurd h1 (fun h => by cases h)
    · exact absurd h1 (fun h => by cases h)
    · have hia : ia = i₁ := Sum.inl.inj h1.symm
      subst hia
      have hsh := (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).1
      have hcol₁ : X ia = .col c := symPath1_dst_eq hp
      have hria : Reach1 X dstar ia := Reach1.shell ia (by rw [hcol₁]; intro h; cases h) hsh
      have hri₀ : Reach1 X dstar i₀ :=
        reach1_of_symPath1 hria (by intro h; cases h) (symPath1_symm hp)
      exact absurd hri₀ hnr
    · exact absurd h1 (fun h => by cases h)

private theorem colorConn_unreached_Y_of_no_wide_cross {m q dstar : Nat}
    {X Y : PWord m q} {c : Fin q}
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {j₀ : Fin m} (hnr : ¬ Reach1 Y dstar j₀) {w : VSlot m m} (hc : ColorConn X Y c (.inr j₀) w) :
    ∃ j : Fin m, w = .inr j ∧ ColorConn1 Y c j₀ j := by
  induction hc with
  | refl hu =>
    exact ⟨j₀, rfl, SymPath1.refl hu⟩
  | @step _ b _ hedge hwc ih =>
    rcases ih with ⟨j₁, rfl, hp⟩
    rcases hedge with ⟨ia, ib, p, hp0, hfm, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨ja, jb, p, hp0, hfm, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact absurd h1 (fun h => by cases h)
    · exact absurd h1 (fun h => by cases h)
    · have hja : ja = j₁ := Sum.inr.inj h1.symm
      subst hja
      subst h2
      have hidx : (⟨ja.val + p, by omega⟩ : Fin m) = jb := Fin.ext hj.symm
      refine ⟨jb, rfl, ?_⟩
      have hstep := SymPath1.stepRight p hp0 hfm (by omega) hp (by rw [hidx]; exact hwc)
      rw [hidx] at hstep
      exact hstep
    · have hjb : jb = j₁ := Sum.inr.inj h1.symm
      subst hjb
      subst h2
      have hsub : p ≤ jb.val := by omega
      have hidx : (⟨jb.val - p, by omega⟩ : Fin m) = ja := Fin.ext (by dsimp; omega)
      refine ⟨ja, rfl, ?_⟩
      have hstep := SymPath1.stepLeft p hp0 hfm hsub hp (by rw [hidx]; exact hwc)
      rw [hidx] at hstep
      exact hstep
    · exact absurd h1 (fun h => by cases h)
    · have hja : ja = j₁ := Sum.inr.inj h1.symm
      subst hja
      have hsh := (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).2
      have hcol₁ : Y ja = .col c := symPath1_dst_eq hp
      have hrja : Reach1 Y dstar ja := Reach1.shell ja (by rw [hcol₁]; intro h; cases h) hsh
      have hrj₀ : Reach1 Y dstar j₀ :=
        reach1_of_symPath1 hrja (by intro h; cases h) (symPath1_symm hp)
      exact absurd hrj₀ hnr

private theorem hasMinStarDist2_swap_sq {m q dstar : Nat} {X Y : PWord m q}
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

private theorem starConn_swap_sq {m q : Nat} {X Y : PWord m q}
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (u v : VSlot m m)
    (hu : pairAt Y X u = .star) (hv : pairAt Y X v = .star) :
    StarConn Y X u v := by
  let sw : VSlot m m → VSlot m m
    | .inl i => .inr i
    | .inr j => .inl j
  have hsw_invol : ∀ w, sw (sw w) = w := fun w => by cases w <;> rfl
  have hedge_sw : ∀ {a b}, FullMatchEdge X Y a b → FullMatchEdge Y X (sw a) (sw b) := by
    intro a b he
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
  have hpair_sw : ∀ w, pairAt Y X (sw w) = pairAt X Y w := fun w => by cases w <;> rfl
  have hc := hsconn (sw u) (sw v) (by rw [← hpair_sw, hsw_invol]; exact hu)
    (by rw [← hpair_sw, hsw_invol]; exact hv)
  have lift : ∀ {a b}, StarConn X Y a b → StarConn Y X (sw a) (sw b) := by
    intro a b h
    induction h with
    | refl h0 => exact StarConn.refl _ (by rw [hpair_sw]; exact h0)
    | step _ he hw ih => exact StarConn.step ih (hedge_sw he) (by rw [hpair_sw]; exact hw)
  have res := lift hc
  rw [hsw_invol, hsw_invol] at res
  exact res

private theorem colorConn_swap_sq {m q : Nat} {X Y : PWord m q} {c : Fin q}
    (hcc : ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c → ColorConn X Y c u v)
    (u v : VSlot m m)
    (hu : pairAt Y X u = .col c) (hv : pairAt Y X v = .col c) :
    ColorConn Y X c u v := by
  let sw : VSlot m m → VSlot m m
    | .inl i => .inr i
    | .inr j => .inl j
  have hsw_invol : ∀ w, sw (sw w) = w := fun w => by cases w <;> rfl
  have hedge_sw : ∀ {a b}, FullMatchEdge X Y a b → FullMatchEdge Y X (sw a) (sw b) := by
    intro a b he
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
  have hpair_sw : ∀ w, pairAt Y X (sw w) = pairAt X Y w := fun w => by cases w <;> rfl
  have hc := hcc (sw u) (sw v) (by rw [← hpair_sw, hsw_invol]; exact hu)
    (by rw [← hpair_sw, hsw_invol]; exact hv)
  have lift : ∀ {a b}, ColorConn X Y c a b → ColorConn Y X c (sw a) (sw b) := by
    intro a b h
    induction h with
    | refl h0 => exact ColorConn.refl _ (by rw [hpair_sw]; exact h0)
    | step _ he hw ih => exact ColorConn.step ih (hedge_sw he) (by rw [hpair_sw]; exact hw)
  have res := lift hc
  rw [hsw_invol, hsw_invol] at res
  exact res

private theorem build_splitVisInv_of_S_in_X {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnoY : ∀ j : Fin m, Y j ≠ .star)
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
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1) :
    SplitVisInv X Y dstar c₀ c₁ c₂ c₃ := by
  refine ⟨?_, hnoY, hnq, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rcases hmin.1 with ⟨v, hvst, hvd⟩
      cases v with
      | inl i => exact ⟨i, hvst, hvd⟩
      | inr j => exact absurd hvst (hnoY j)
    · intro i hi
      exact hmin.2 (.inl i) hi
  · intro i₁ i₂ h1 h2
    rcases starConn_to_X_of_no_wide_cross hd1 hmin hnowide (hsconn (.inl i₁) (.inl i₂) h1 h2) with
      ⟨i', heq, hc⟩
    have hi2' : i₂ = i' := Sum.inl.inj heq
    subst hi2'
    exact hc
  · intro i hi
    exact (reach2_to_reach1_of_no_wide_cross hnowide (hreach (.inl i) hi)).1 i rfl
  · intro j hj
    exact (reach2_to_reach1_of_no_wide_cross hnowide (hreach (.inr j) hj)).2 j rfl
  · intro c hn0 hn1 hn2 hn3 i hi hnr
    constructor
    · intro j hj
      rcases colorConn_unreached_X_of_no_wide_cross hnowide hnr
          (hcolconn c hn0 hn1 hn2 hn3 (.inl i) (.inr j) hi hj) with ⟨i', heq, _⟩
      exact absurd heq (fun h => by cases h)
    · intro i₁ i₂ h1 h2
      rcases colorConn_unreached_X_of_no_wide_cross hnowide hnr
          (hcolconn c hn0 hn1 hn2 hn3 (.inl i) (.inl i₁) hi h1) with ⟨i₁', heq1, hc1⟩
      have h_eq1 : i₁ = i₁' := Sum.inl.inj heq1
      subst h_eq1
      rcases colorConn_unreached_X_of_no_wide_cross hnowide hnr
          (hcolconn c hn0 hn1 hn2 hn3 (.inl i) (.inl i₂) hi h2) with ⟨i₂', heq2, hc2⟩
      have h_eq2 : i₂ = i₂' := Sum.inl.inj heq2
      subst h_eq2
      exact symPath1_trans (symPath1_symm hc1) hc2
  · intro c hn0 hn1 hn2 hn3 j hj hnr
    constructor
    · intro i hi
      rcases colorConn_unreached_Y_of_no_wide_cross hnowide hnr
          (hcolconn c hn0 hn1 hn2 hn3 (.inr j) (.inl i) hj hi) with ⟨j', heq, _⟩
      exact absurd heq (fun h => by cases h)
    · intro j₁ j₂ h1 h2
      rcases colorConn_unreached_Y_of_no_wide_cross hnowide hnr
          (hcolconn c hn0 hn1 hn2 hn3 (.inr j) (.inr j₁) hj h1) with ⟨j₁', heq1, hc1⟩
      have h_eq1 : j₁ = j₁' := Sum.inr.inj heq1
      subst h_eq1
      rcases colorConn_unreached_Y_of_no_wide_cross hnowide hnr
          (hcolconn c hn0 hn1 hn2 hn3 (.inr j) (.inr j₂) hj h2) with ⟨j₂', heq2, hc2⟩
      have h_eq2 : j₂ = j₂' := Sum.inr.inj heq2
      subst h_eq2
      exact symPath1_trans (symPath1_symm hc1) hc2

/-- **No-Wide-Cross-`F` Ceiling**:
    Under the hypotheses of `SquareRegime2BoundAt m dstar` (or without even requiring `2*d* + 3 ≤ m`),
    if every cross-word full-match shift `FullMatchCross X Y delta` has overlap width `≤ d* + 1`,
    then at most `3` distinct colours admit blocking shifts. -/
theorem no_wide_cross_F_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar)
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
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  by_cases hnoY : ∀ j : Fin m, Y j ≠ .star
  · exact split_vis_at_most_three hd1
      (build_splitVisInv_of_S_in_X hd1 hmin hnoY hnq hsconn hreach hcolconn hnowide)
      h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
  · have hexY : ∃ j₀ : Fin m, Y j₀ = .star :=
      Classical.byContradiction fun hno => hnoY fun j hj => hno ⟨j, hj⟩
    rcases hexY with ⟨j₀, hj₀⟩
    have hnoX : ∀ i : Fin m, X i ≠ .star := by
      intro i hi
      rcases starConn_to_X_of_no_wide_cross hd1 hmin hnowide (hsconn (.inl i) (.inr j₀) hi hj₀) with
        ⟨_, heq, _⟩
      exact absurd heq (fun h => by cases h)
    let sw : VSlot m m → VSlot m m
      | .inl i => .inr i
      | .inr j => .inl j
    have hsw_invol : ∀ w, sw (sw w) = w := fun w => by cases w <;> rfl
    have hpair_sw : ∀ w, pairAt Y X (sw w) = pairAt X Y w := fun w => by cases w <;> rfl
    have hnq_sw : ∀ u : VSlot m m, pairAt Y X u ≠ .qmark := fun u => by
      rw [← hsw_invol u, hpair_sw (sw u)]; exact hnq (sw u)
    have hedge_sw : ∀ {a b}, FullMatchEdge X Y a b → FullMatchEdge Y X (sw a) (sw b) := by
      intro a b he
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
    have hreach_sw : ∀ u : VSlot m m,
        (pairAt Y X u = .col c₀ ∨ pairAt Y X u = .col c₁ ∨
         pairAt Y X u = .col c₂ ∨ pairAt Y X u = .col c₃) →
        Reach2 Y X dstar u := by
      intro u hu
      have hu' : pairAt X Y (sw u) = .col c₀ ∨ pairAt X Y (sw u) = .col c₁ ∨
          pairAt X Y (sw u) = .col c₂ ∨ pairAt X Y (sw u) = .col c₃ := by
        simpa only [← hpair_sw, hsw_invol] using hu
      have hr := hreach (sw u) hu'
      have hlift : ∀ {w}, Reach2 X Y dstar w → Reach2 Y X dstar (sw w) := by
        intro w hw
        induction hw with
        | shell a hnq_a hle_a =>
          refine Reach2.shell (sw a) (by rw [hpair_sw]; exact hnq_a) ?_
          cases a <;> exact hle_a
        | step a b _ he hnq_b ih =>
          exact Reach2.step (sw a) (sw b) ih (hedge_sw he) (by rw [hpair_sw]; exact hnq_b)
      have res := hlift hr
      rw [hsw_invol] at res
      exact res
    have hnowide_sw : ∀ delta : Int, FullMatchCross Y X delta → crossWidth m m delta ≤ dstar + 1 := by
      intro delta hfc
      have hfc' : FullMatchCross X Y (-delta) :=
        ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
         fun x hx y hy hrel => (hfc.2 y hy x hx (by omega)).symm⟩
      rw [← crossWidth_swap m m delta]
      exact hnowide (-delta) hfc'
    exact split_vis_at_most_three hd1
      (build_splitVisInv_of_S_in_X hd1 (hasMinStarDist2_swap_sq hmin) hnoX hnq_sw
        (starConn_swap_sq hsconn) hreach_sw
        (fun c hn0 hn1 hn2 hn3 => colorConn_swap_sq (hcolconn c hn0 hn1 hn2 hn3))
        hnowide_sw)
      h01 h02 h03 h12 h13 h23
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)

/-- Specialization when no cross-word full-match shift exists (`F ∩ {XY, YX} = ∅`). -/
theorem no_cross_F_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar)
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
    (hnocross : ∀ delta : Int, ¬ FullMatchCross X Y delta)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False :=
  no_wide_cross_F_at_most_three hd1 hmin hnq hsconn h01 h02 h03 h12 h13 h23
    hreach hcolconn (fun delta hfc => absurd hfc (hnocross delta)) hb0 hb1 hb2 hb3

/-- Contrapositive structural theorem for Square Regime 2:
    any hypothetical counterexample to `SquareRegime2BoundAt m dstar` must contain a
    cross-word full-match shift `FullMatchCross X Y delta` of overlap width `≥ d* + 2`
    (equivalently `1 ≤ delta.natAbs ∧ delta.natAbs ≤ m - d* - 2`). -/
theorem exists_wide_cross_F_of_regime2 {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar)
    (_hm : 2 * dstar + 3 ≤ m)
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
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    ∃ delta : Int, FullMatchCross X Y delta ∧ dstar + 2 ≤ crossWidth m m delta := by
  apply Classical.byContradiction
  intro hno
  exact no_wide_cross_F_at_most_three hd1 hmin hnq hsconn h01 h02 h03 h12 h13 h23
    hreach hcolconn
    (fun delta hfc => Classical.byContradiction fun hgt =>
      hno ⟨delta, hfc, by omega⟩)
    hb0 hb1 hb2 hb3

end WordOverlapProofs.Pair

