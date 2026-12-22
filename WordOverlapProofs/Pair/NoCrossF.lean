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
  | @stepRight a p hp0 hfm hb _ hw ih =>
    have ha : W a = sym := (hfm a.val hb).trans hw
    have heq : (⟨(a.val + p) - p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
    have hstep := SymPath1.stepLeft p hp0 hfm (u := ⟨a.val + p, hb⟩) (by dsimp; omega)
      (SymPath1.refl hw) (by rw [heq]; exact ha)
    rw [heq] at hstep
    exact symPath1_trans hstep ih
  | @stepLeft a p hp0 hfm hb _ hw ih =>
    have hidx : (⟨a.val - p + p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
    have ha : W a = sym := by
      have := hfm (a.val - p) (by omega); rw [hidx] at this; exact this.symm.trans hw
    have hstep := SymPath1.stepRight p hp0 hfm (u := ⟨a.val - p, by omega⟩) (by dsimp; omega)
      (SymPath1.refl hw) (by rw [hidx]; exact ha)
    rw [hidx] at hstep
    exact symPath1_trans hstep ih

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
    exact StarConn.step ih (Or.inl ⟨a, ⟨a.val + p, hb⟩, p, hp0, hfm, rfl, Or.inl ⟨rfl, rfl⟩⟩) hw
  | @stepLeft a p hp0 hfm hb _ hw ih =>
    exact StarConn.step ih
      (Or.inl ⟨⟨a.val - p, by omega⟩, a, p, hp0, hfm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩) hw

theorem symPath1_ne_of_deg0 {m q : Nat} {W : PWord m q} {sym : Sym q} {u v : Fin m}
    (hdeg : ∀ p, 0 < p → FullMatch1 W p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val))
    (hp : SymPath1 W sym u v) : v = u := by
  suffices ∀ {w : Fin m}, SymPath1 W sym v w → w = u → v = u from this (symPath1_symm hp) rfl
  intro w hw hwu
  induction hw with
  | refl _ => exact hwu
  | @stepRight a p hp0 hfm hb _ _ _ =>
    have hv := congrArg Fin.val hwu; dsimp at hv
    exact False.elim ((hdeg p hp0 hfm).2 (by omega))
  | @stepLeft a p hp0 hfm hb _ _ _ =>
    have hv := congrArg Fin.val hwu; dsimp at hv
    exact False.elim ((hdeg p hp0 hfm).1 (by omega))

theorem reach1_gt_dstar_not_deg0 {m q dstar : Nat} {W : PWord m q} {u : Fin m}
    (hgt : dstar < slotDist m u)
    (hdeg : ∀ p, 0 < p → FullMatch1 W p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val)) :
    ¬ Reach1 W dstar u := by
  intro hr
  cases hr with
  | shell _ _ hle => omega
  | @stepRight a p hp0 hfm hb _ _ => exact (hdeg p hp0 hfm).2 (by dsimp; omega)
  | @stepLeft a p hp0 hfm hb _ _ => exact (hdeg p hp0 hfm).1 (by dsimp; omega)

/-- Full-match period invariance under reversal. -/
theorem fullMatch1_reverse {m q p : Nat} {X : PWord m q} (hfm : FullMatch1 X p) :
    FullMatch1 X.reverse p :=
  hfm.reverse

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

private theorem isolated_slot_unique_side {mA mB q dstar : Nat}
    {A : PWord mA q} {B : PWord mB q} {c₀ c₁ c₂ c₃ : Fin q}
    {i : Fin mA} (hgt : dstar < slotDist mA i)
    (hdeg : ∀ p, 0 < p → FullMatch1 A p → ¬ (i.val + p < mA) ∧ ¬ (p ≤ i.val))
    (hnot_st : A i ≠ .star)
    (hreach : (A i = .col c₀ ∨ A i = .col c₁ ∨ A i = .col c₂ ∨ A i = .col c₃) → Reach1 A dstar i)
    (hnq : A i ≠ .qmark)
    (hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      A i = .col c → ¬ Reach1 A dstar i →
      (∀ j : Fin mB, B j ≠ .col c) ∧
      (∀ i₁ i₂ : Fin mA, A i₁ = .col c → A i₂ = .col c → ColorConn1 A c i₁ i₂)) :
    A i ≠ .star ∧
    A i ≠ .col c₀ ∧ A i ≠ .col c₁ ∧ A i ≠ .col c₂ ∧ A i ≠ .col c₃ ∧
    (∀ j : Fin mB, B j ≠ A i) ∧
    (∀ i' : Fin mA, A i' = A i → i' = i) := by
  have hnr : ¬ Reach1 A dstar i := reach1_gt_dstar_not_deg0 hgt hdeg
  have hne0 : A i ≠ .col c₀ := fun h => hnr (hreach (Or.inl h))
  have hne1 : A i ≠ .col c₁ := fun h => hnr (hreach (Or.inr (Or.inl h)))
  have hne2 : A i ≠ .col c₂ := fun h => hnr (hreach (Or.inr (Or.inr (Or.inl h))))
  have hne3 : A i ≠ .col c₃ := fun h => hnr (hreach (Or.inr (Or.inr (Or.inr h))))
  cases hAi : A i with
  | star => exact absurd hAi hnot_st
  | qmark => exact absurd hAi hnq
  | col c =>
    rcases hunreach c (fun h => hne0 (hAi.trans (congrArg Sym.col h)))
      (fun h => hne1 (hAi.trans (congrArg Sym.col h)))
      (fun h => hne2 (hAi.trans (congrArg Sym.col h)))
      (fun h => hne3 (hAi.trans (congrArg Sym.col h))) hAi hnr with ⟨hnoB, hconn⟩
    exact ⟨hAi ▸ hnot_st, hAi ▸ hne0, hAi ▸ hne1, hAi ▸ hne2, hAi ▸ hne3, hnoB,
      fun i' hi' => symPath1_ne_of_deg0 hdeg (hconn i i' hAi hi')⟩

/-- Any degree-`0` interior slot (`slotDist > d*`) of `X` under `SplitVisInv` is not `.star`,
    not in `{c₀..c₃}`, and carries a symbol appearing nowhere else in `(X, Y)`. -/
theorem isolated_slot_unique_X {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    {i : Fin mX} (hgt : dstar < slotDist mX i)
    (hdeg : ∀ p, 0 < p → FullMatch1 X p → ¬ (i.val + p < mX) ∧ ¬ (p ≤ i.val)) :
    X i ≠ .star ∧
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

/-- Symmetric isolation lemma for `Y`: any degree-`0` interior slot (`slotDist > d*`) of `Y`
    under `SplitVisInv` is not `.star`, not in `{c₀..c₃}`, and unique in `(X, Y)`. -/
theorem isolated_slot_unique_Y {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    {j : Fin mY} (hgt : dstar < slotDist mY j)
    (hdeg : ∀ p, 0 < p → FullMatch1 Y p → ¬ (j.val + p < mY) ∧ ¬ (p ≤ j.val)) :
    Y j ≠ .star ∧
    Y j ≠ .col c₀ ∧ Y j ≠ .col c₁ ∧ Y j ≠ .col c₂ ∧ Y j ≠ .col c₃ ∧
    (∀ i : Fin mX, X i ≠ Y j) ∧
    (∀ j' : Fin mY, Y j' = Y j → j' = j) :=
  isolated_slot_unique_side hgt hdeg (hinv.noStarY j)
    (hinv.reachY j) (hinv.noQmark (.inr j))
    (fun c h0 h1 h2 h3 hj hnr => hinv.unreachY c h0 h1 h2 h3 j hj hnr)

/-! ### Part 2: Border-Projection Lemmas (Fine–Wilf Lifting) -/

theorem no_step_outside_dom {m p₀ m' q : Nat} {X : PWord m q}
    (hm' : m' = m - p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    {u : Fin m} (hge : m' ≤ u.val) (hlt : u.val < p₀) :
    ∀ p, 0 < p → FullMatch1 X p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val) := by
  intro p hp0 hfm
  constructor <;> intro h <;> have := hmin_p p hp0 (by omega) hfm <;> omega

private theorem symPath1_step_walk_right {m q p₀ : Nat} {B : PWord m q} {sym : Sym q}
    (hp₀_pos : 0 < p₀) (hBfm : FullMatch1 B p₀) :
    ∀ (k x : Nat) (hx : x + k * p₀ < m) {x₀ : Fin m},
      SymPath1 B sym x₀ ⟨x, by omega⟩ →
      SymPath1 B sym x₀ ⟨x + k * p₀, hx⟩ := by
  intro k
  induction k with
  | zero => intro x hx x₀ hx₀; simpa using hx₀
  | succ k ih =>
    intro x hx x₀ hx₀
    have hk_add : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
    have hx_add : x + k * p₀ + p₀ < m := by rw [Nat.add_assoc, ← hk_add]; exact hx
    have hprev := ih x (by omega) hx₀
    have hsym_next : B ⟨x + k * p₀ + p₀, hx_add⟩ = sym :=
      (hBfm (x + k * p₀) hx_add).symm.trans (symPath1_dst_eq hprev)
    have hstep := SymPath1.stepRight (u := ⟨x + k * p₀, by omega⟩) p₀ hp₀_pos hBfm hx_add hprev hsym_next
    rwa [show (⟨x + (k + 1) * p₀, hx⟩ : Fin m) = ⟨x + k * p₀ + p₀, hx_add⟩ from
      Fin.ext (by dsimp; rw [hk_add]; omega)]

private theorem border_proj_stepRight {m p₀ m' q : Nat} {X : PWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    (hm' : m' = m - p₀) :
    let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
    let pi : (w : Fin m) → (w.val < m' ∨ p₀ ≤ w.val) → Fin m' :=
      fun w _ => ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩
    ∀ {sym : Sym q} {b : Fin m} {p : Nat} (_hp0 : 0 < p) (_hfm : FullMatch1 X p) (hb : b.val + p < m)
      (hb_ok : b.val < m' ∨ p₀ ≤ b.val) (hsum_ok : b.val + p < m' ∨ p₀ ≤ b.val + p),
      X b = sym → SymPath1 B sym (pi b hb_ok) (pi ⟨b.val + p, hb⟩ hsum_ok) := by
  intro B pi sym b p hp0 hfm hb hb_ok hsum_ok hbs
  have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
  have hpi_eq : ∀ (w : Fin m) (hw : w.val < m' ∨ p₀ ≤ w.val), B (pi w hw) = X w := by
    intro w hw; dsimp [B, pi]; split
    · rfl
    · have heq := hp₀ (w.val - p₀) (by omega)
      rw [show (⟨(w.val - p₀) + p₀, by omega⟩ : Fin m) = w from Fin.ext (by dsimp; omega)] at heq
      exact heq
  have hrefl : SymPath1 B sym (pi b hb_ok) (pi b hb_ok) := SymPath1.refl (by rw [hpi_eq b hb_ok]; exact hbs)
  have hp_ge : p₀ ≤ p := hmin_p p hp0 (by omega) hfm
  have hb_lt : b.val < m' := by rcases hb_ok with h | h <;> omega
  have hpi_b : pi b hb_ok = ⟨b.val, hb_lt⟩ := Fin.ext (by dsimp [pi]; simp [hb_lt])
  by_cases hp_eq : p = p₀
  · by_cases hsum_lt : b.val + p < m'
    · have hbp₀ : b.val + p₀ < m' := by omega
      have hpi_s : pi ⟨b.val + p, hb⟩ hsum_ok = ⟨b.val + p₀, hbp₀⟩ :=
        Fin.ext (by dsimp [pi]; simp [hsum_lt]; omega)
      rw [hpi_s, hpi_b]; rw [hpi_b] at hrefl
      exact SymPath1.stepRight p₀ hp₀_pos hBfm hbp₀ hrefl
        (by rw [show B ⟨b.val + p₀, hbp₀⟩ = X b from (hBfm b.val hbp₀).symm.trans (by
          change X ⟨b.val, _⟩ = X b; rfl)]; exact hbs)
    · have hpi_s : pi ⟨b.val + p, hb⟩ hsum_ok = pi b hb_ok :=
        Fin.ext (by dsimp [pi]; simp [hsum_lt, hb_lt]; omega)
      rw [hpi_s]; exact hrefl
  · have hp_gt : p₀ < p := by omega
    by_cases hp_le_m' : p ≤ m'
    · have hfw := fullMatch1_fine_wilf hp₀ hfm hp₀_pos hp0
        (by have := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p); omega)
      have hgcd_eq : Nat.gcd p₀ p = p₀ := by
        have h1 := Nat.gcd_pos_of_pos_left p hp₀_pos
        have h4 := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
        have h3 := hmin_p (Nat.gcd p₀ p) h1 (by omega) hfw
        omega
      rcases (hgcd_eq ▸ Nat.gcd_dvd_right p₀ p) with ⟨k, hpk⟩
      have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
      rw [hpi_b] at hrefl
      by_cases hsum_lt : b.val + p < m'
      · have hw := symPath1_step_walk_right hp₀_pos hBfm k b.val (by omega) hrefl
        rw [show pi ⟨b.val + p, hb⟩ hsum_ok = ⟨b.val + k * p₀, by omega⟩ from
          Fin.ext (by dsimp [pi]; simp [hsum_lt, hpk'])]
        rw [hpi_b]; exact hw
      · have hk1 : (k - 1) * p₀ + p₀ = p := by
          rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
        have hw := symPath1_step_walk_right hp₀_pos hBfm (k - 1) b.val (by omega) hrefl
        rw [show pi ⟨b.val + p, hb⟩ hsum_ok = ⟨b.val + (k - 1) * p₀, by omega⟩ from
          Fin.ext (by dsimp [pi]; simp [hsum_lt]; omega)]
        rw [hpi_b]; exact hw
    · have hBfm_sub : FullMatch1 B (p - p₀) := by
        intro j hj
        have heq1 := hfm j (by omega)
        have heq2 := hp₀ (j + (p - p₀)) (by omega)
        rw [show (⟨j + (p - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + p, by omega⟩ from
          Fin.ext (by dsimp; omega)] at heq2
        exact heq1.trans heq2.symm
      rw [hpi_b] at hrefl
      have hsum_s : b.val + (p - p₀) < m' := by omega
      rw [show pi ⟨b.val + p, hb⟩ hsum_ok = ⟨b.val + (p - p₀), hsum_s⟩ from
        Fin.ext (by dsimp [pi]; simp [show ¬(b.val + p < m') by omega]; omega)]
      rw [hpi_b]
      exact SymPath1.stepRight (p - p₀) (by omega) hBfm_sub hsum_s hrefl
        ((hBfm_sub b.val hsum_s).symm.trans (by
          change X ⟨b.val, _⟩ = sym; exact hbs))

theorem border_proj_symPath1 {m p₀ m' q : Nat} {X : PWord m q}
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
  have hpi_eq : ∀ (w : Fin m), (w.val < m' ∨ p₀ ≤ w.val) →
      B ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ = X w := by
    intro w hw; dsimp [B]; split
    · rfl
    · have heq := hp₀ (w.val - p₀) (by omega)
      rw [show (⟨(w.val - p₀) + p₀, by omega⟩ : Fin m) = w from Fin.ext (by dsimp; omega)] at heq
      exact heq
  induction hp with
  | refl ha =>
    intro ha_ok _; exact SymPath1.refl (by rw [hpi_eq u ha_ok]; exact ha)
  | @stepRight b p hp0 hfm hb _ hws ih =>
    intro ha_ok hsum_ok
    have hb_ok : b.val < m' ∨ p₀ ≤ b.val := by
      by_cases h1 : b.val < m'
      · exact Or.inl h1
      · by_cases h2 : b.val < p₀
        · exact absurd hb (no_step_outside_dom hm' hmin_p (by omega) h2 p hp0 hfm).1
        · exact Or.inr (by omega)
    have hpath_b := ih ha_ok hb_ok
    have hbs : X b = sym := (hfm b.val hb).trans hws
    exact symPath1_trans hpath_b
      (border_proj_stepRight hp₀_pos hp₀_lt hp₀ hmin_p hm' hp0 hfm hb hb_ok hsum_ok hbs)
  | @stepLeft b p hp0 hfm hb _ hws ih =>
    intro ha_ok hdiff_ok
    have hb_ok : b.val < m' ∨ p₀ ≤ b.val := by
      by_cases h1 : b.val < m'
      · exact Or.inl h1
      · by_cases h2 : b.val < p₀
        · exact absurd hb (no_step_outside_dom hm' hmin_p (by omega) h2 p hp0 hfm).2
        · exact Or.inr (by omega)
    have hpath_b := ih ha_ok hb_ok
    have hstep := border_proj_stepRight (b := ⟨b.val - p, by omega⟩)
      hp₀_pos hp₀_lt hp₀ hmin_p hm' hp0 hfm (by dsimp; omega) hdiff_ok
      (by dsimp; rwa [Nat.sub_add_cancel hb]) hws
    have hidx : (⟨if (⟨b.val - p, by omega⟩ : Fin m).val + p < m' then (⟨b.val - p, by omega⟩ : Fin m).val + p
          else (⟨b.val - p, by omega⟩ : Fin m).val + p - p₀,
        by split <;> (dsimp at *; omega)⟩ : Fin m') =
        ⟨if b.val < m' then b.val else b.val - p₀, by split <;> omega⟩ :=
      Fin.ext (by dsimp; by_cases hlt : b.val < m' <;> simp [Nat.sub_add_cancel hb, hlt])
    dsimp at hstep
    rw [hidx] at hstep
    exact symPath1_trans hpath_b (symPath1_symm hstep)

private theorem border_proj_symPath1_prefix {m p₀ m' q : Nat} {X : PWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    (hm' : m' = m - p₀) {sym : Sym q} {i₁ i₂ : Fin m'}
    (hc : SymPath1 X sym ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩) :
    SymPath1 (fun i : Fin m' => X ⟨i.val, by omega⟩) sym i₁ i₂ := by
  have hbp := border_proj_symPath1 hp₀_pos hp₀_lt hp₀ hmin_p hm' hc (Or.inl i₁.isLt) (Or.inl i₂.isLt)
  rwa [show (⟨if i₁.val < m' then i₁.val else i₁.val - p₀, by split <;> omega⟩ : Fin m') = i₁ from
        Fin.ext (by simp [i₁.isLt]),
       show (⟨if i₂.val < m' then i₂.val else i₂.val - p₀, by split <;> omega⟩ : Fin m') = i₂ from
        Fin.ext (by simp [i₂.isLt])] at hbp

private theorem reach1_to_symPath1 {m q dstar : Nat} {X : PWord m q} {u : Fin m}
    (hr : Reach1 X dstar u) :
    ∃ w : Fin m, X w ≠ .qmark ∧ slotDist m w ≤ dstar ∧ SymPath1 X (X u) w u := by
  induction hr with
  | shell a hnq hle => exact ⟨a, hnq, hle, SymPath1.refl rfl⟩
  | @stepRight a p hp0 hfm hb _ _ ih =>
    rcases ih with ⟨w, hwnq, hwle, hpath⟩
    rw [hfm a.val hb] at hpath
    exact ⟨w, hwnq, hwle, SymPath1.stepRight p hp0 hfm hb hpath rfl⟩
  | @stepLeft a p hp0 hfm hb _ _ ih =>
    rcases ih with ⟨w, hwnq, hwle, hpath⟩
    have ha_eq : X a = X ⟨a.val - p, by omega⟩ := by
      have heq := hfm (a.val - p) (by omega)
      rw [show (⟨a.val - p + p, by omega⟩ : Fin m) = a from Fin.ext (by dsimp; omega)] at heq
      exact heq.symm
    rw [ha_eq] at hpath
    exact ⟨w, hwnq, hwle, SymPath1.stepLeft p hp0 hfm hb hpath rfl⟩

private theorem border_proj_reach1_prefix {m p₀ m' q dstar : Nat} {X : PWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    (hm' : m' = m - p₀) (hmd : dstar + 2 ≤ m')
    {i : Fin m'} (hr : Reach1 X dstar ⟨i.val, by omega⟩) :
    Reach1 (fun j : Fin m' => X ⟨j.val, by omega⟩) dstar i := by
  let B : PWord m' q := fun j => X ⟨j.val, by omega⟩
  rcases reach1_to_symPath1 hr with ⟨w, hwnq, hwle, hpath⟩
  have hw_ok : w.val < m' ∨ p₀ ≤ w.val := by dsimp [slotDist] at hwle; omega
  have hpB := border_proj_symPath1 hp₀_pos hp₀_lt hp₀ hmin_p hm' hpath hw_ok (Or.inl i.isLt)
  rw [show (⟨if i.val < m' then i.val else i.val - p₀, by split <;> omega⟩ : Fin m') = i from
    Fin.ext (by simp [i.isLt])] at hpB
  have hwB : B ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ = X w := by
    dsimp [B]; split
    · rfl
    · have heq := hp₀ (w.val - p₀) (by omega)
      rw [show (⟨(w.val - p₀) + p₀, by omega⟩ : Fin m) = w from Fin.ext (by dsimp; omega)] at heq
      exact heq
  have hB_shell : Reach1 B dstar ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ :=
    Reach1.shell _ (by rw [hwB]; exact hwnq) (by split <;> (dsimp [slotDist] at hwle ⊢; omega))
  have hsym_nq : X ⟨i.val, by omega⟩ ≠ .qmark := fun hq =>
    hwnq (by have := symPath1_dst_eq (symPath1_symm hpath); rwa [hq] at this)
  exact reach1_of_symPath1 hB_shell hsym_nq hpB

private theorem border_preserves_hasMinStarDist1 {m p₀ m' q dstar : Nat} {X : PWord m q}
    (hp₀ : FullMatch1 X p₀) (hm' : m' = m - p₀)
    (hmd : 2 * dstar + 1 ≤ m') (hpd : p₀ ≤ m - dstar - 2)
    (hmin : HasMinStarDist1 X dstar) :
    HasMinStarDist1 (fun i : Fin m' => X ⟨i.val, by omega⟩) dstar := by
  let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
  constructor
  · rcases hmin.1 with ⟨u, hust, hud⟩
    have hcases : u.val = dstar ∨ u.val = m - 1 - dstar := by dsimp [slotDist] at hud; omega
    rcases hcases with huL | huR
    · exact ⟨⟨dstar, by omega⟩,
        by change X ⟨dstar, _⟩ = .star; rw [show (⟨dstar, by omega⟩ : Fin m) = u from Fin.ext huL.symm]; exact hust,
        by dsimp [slotDist]; omega⟩
    · refine ⟨⟨u.val - p₀, by omega⟩, ?_, by dsimp [slotDist]; omega⟩
      have heq := hp₀ (u.val - p₀) (by omega)
      rw [show (⟨(u.val - p₀) + p₀, by omega⟩ : Fin m) = u from Fin.ext (by dsimp; omega)] at heq
      change X ⟨u.val - p₀, _⟩ = .star; rw [heq]; exact hust
  · intro v hv
    have hd1 := hmin.2 ⟨v.val, by omega⟩ hv
    have heq := hp₀ v.val (by omega); dsimp [B] at hv; rw [hv] at heq
    have hd2 := hmin.2 ⟨v.val + p₀, by omega⟩ heq.symm
    dsimp [slotDist] at hd1 hd2 ⊢; omega

/-! ### Part 3: Contraction of `SplitVisInv` and `Blocks2` Under `X → B_X` and `Y → B_Y` -/

private theorem min_period_len_ge {m q dstar p : Nat} {X : PWord m q}
    (hmin : HasMinStarDist1 X dstar) (hp_lt : p < m - dstar - 1) (hfm : FullMatch1 X p) :
    2 * dstar + 1 ≤ m - p :=
  Classical.byContradiction fun hlt => by
    rcases hmin.1 with ⟨u, hust, hud⟩
    have hcases : u.val = dstar ∨ u.val = m - 1 - dstar := by dsimp [slotDist] at hud; omega
    rcases hcases with huL | huR
    · have hright := hfm u.val (by omega); rw [hust] at hright
      have hd := hmin.2 ⟨u.val + p, by omega⟩ hright.symm; dsimp [slotDist] at hd; omega
    · have hleft := hfm (u.val - p) (by omega)
      rw [show (⟨(u.val - p) + p, by omega⟩ : Fin m) = u from Fin.ext (by dsimp; omega), hust] at hleft
      have hd := hmin.2 ⟨u.val - p, by omega⟩ hleft; dsimp [slotDist] at hd; omega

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
    SplitVisInv (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y dstar c₀ c₁ c₂ c₃ := by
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
    rintro rfl
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · exact Sym.star_ne_col (hst.symm.trans ((hp₀ j hj).trans hcol))
    · exact Sym.col_ne_star (hcol.symm.trans ((hp₀ j hj).trans hst))
  by_cases hs_gt : p₀ < s
  · have hshift : ∀ (j : Nat) (hj : j + (s - p₀) < m'), B ⟨j + (s - p₀), hj⟩ = X ⟨j + s, by omega⟩ := by
      intro j hj
      have h1 := hp₀ (j + (s - p₀)) (by omega)
      rwa [show (⟨j + (s - p₀) + p₀, by omega⟩ : Fin mX) = ⟨j + s, by omega⟩ from
        Fin.ext (by dsimp; omega)] at h1
    refine ⟨s - p₀, by omega, by omega,
      fun j hj => by simpa [B, hshift j hj] using hb.2.2.1 j (by omega),
      let ⟨j, hj, hw⟩ := hb.2.2.2; ⟨j, by omega, by simpa [B, hshift j (by omega)] using hw⟩⟩
  · have hs_lt : s < p₀ := by omega
    have hm'_ge_p₀ : p₀ ≤ m' := Classical.byContradiction fun hlt => by
      let v : Fin mX := ⟨m', by omega⟩
      have huniq := isolated_slot_unique_X hinv (i := v) (by dsimp [slotDist, v]; omega)
        (no_step_outside_dom (rfl : m' = mX - p₀) hmin_p (by dsimp [v]; omega) (by dsimp [v]; omega))
      have hrel := blocks1_pair_rel hb (j := m') (by omega)
      rcases hrel with heq | ⟨hst, _⟩ | ⟨hcol, _⟩
      · have hv2 := congrArg Fin.val (huniq.2.2.2.2.2.2 ⟨m' + s, by omega⟩ heq.symm)
        have := hb.1; dsimp [v] at hv2; omega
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
    have hX_u_r : X ⟨u, by omega⟩ = X ⟨r, by omega⟩ :=
      Sym.toFin_injective (hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod X p₀).mp hp₀)
        ⟨u, by omega⟩ ⟨r, by omega⟩ (by simp [r, Nat.mod_eq_of_lt hr_lt]))
    have hX_us_rs : X ⟨u + s, hu⟩ = X ⟨r + s, by omega⟩ :=
      Sym.toFin_injective (hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod X p₀).mp hp₀)
        ⟨u + s, hu⟩ ⟨r + s, by omega⟩ (Nat.mod_add_mod u p₀ s).symm)
    by_cases hrs_lt : r + s < m'
    · exact ⟨s, hb.1, by omega, fun j hj => hb.2.2.1 j (by omega),
        ⟨r, hrs_lt, by dsimp [B]; rw [← hX_u_r, ← hX_us_rs]; exact huw⟩⟩
    · refine ⟨p₀ - s, by omega, by omega, ?_, ?_⟩
      · intro j hj
        have hrel := hb.2.2.1 (j + (p₀ - s)) (by omega)
        rw [show (⟨j + (p₀ - s) + s, by omega⟩ : Fin mX) = ⟨j + p₀, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hrel
        dsimp [B]; rw [hp₀ j (by omega)]
        rcases hrel with ⟨hnq1, hnq2, hcase⟩
        refine ⟨hnq2, hnq1, ?_⟩
        rcases hcase with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inr ⟨hcol, hst⟩)
        · exact Or.inr (Or.inl ⟨hst, hcol⟩)
      · refine ⟨r + s - p₀, by omega, ?_⟩
        have hidx1 : (⟨(r + s - p₀) + (p₀ - s), by omega⟩ : Fin m') = ⟨r, hr_m'⟩ :=
          Fin.ext (by dsimp; omega)
        have hBr' : B ⟨r + s - p₀, by omega⟩ = X ⟨r + s, by omega⟩ := by
          dsimp [B]; have heq := hp₀ (r + s - p₀) (by omega)
          rwa [show (⟨(r + s - p₀) + p₀, by omega⟩ : Fin mX) = ⟨r + s, by omega⟩ from
            Fin.ext (by dsimp; omega)] at heq
        rw [hidx1]
        change B ⟨r + s - p₀, by omega⟩ = .star ∧ B ⟨r, hr_m'⟩ = .col c ∨
          B ⟨r + s - p₀, by omega⟩ = .col c ∧ B ⟨r, hr_m'⟩ = .star
        rw [hBr', show B ⟨r, hr_m'⟩ = X ⟨r, by omega⟩ from rfl, ← hX_us_rs, ← hX_u_r]
        exact huw.symm.imp And.symm And.symm

private theorem contractX_blocksCross_gen {mX mY q dstar p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q} {delta : Int}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : FullMatch1 X p₀)
    (_hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hbad_gap : ∀ (x₀ : Fin mX) (y₀ : Fin mY),
      mX - p₀ ≤ x₀.val → x₀.val < p₀ →
      ((X x₀ = .star ∧ Y y₀ = .col c) ∨ (X x₀ = .col c ∧ Y y₀ = .star)) → False)
    (hb : BlocksCross X Y c delta) :
    ∃ delta', BlocksCross (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y c delta' := by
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
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < mX → FullMatch1 X p → p₀ ≤ p)
    (hmd : dstar + 2 ≤ mX - p₀) (hpd : p₀ ≤ mX - dstar - 2)
    (hb : Blocks2 X Y c) :
    Blocks2 (fun i : Fin (mX - p₀) => X ⟨i.val, by omega⟩) Y c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact Or.inl (contractX_blocks1 hinv hc_mem hp₀_pos hp₀_lt hp₀ hmin_p hmd hpd hbx)
  · exact Or.inr (Or.inl ⟨s, hby⟩)
  · refine Or.inr (Or.inr (contractX_blocksCross_gen hp₀_pos hp₀_lt hp₀ hmd hpd ?_ hbc))
    intro x₀ y₀ hge hlt hw
    have huniq := isolated_slot_unique_X hinv (i := x₀) (by dsimp [slotDist]; omega)
      (no_step_outside_dom rfl hmin_p hge hlt)
    rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
    · exact huniq.1 hst
    · exact absurd hst (hinv.noStarY y₀)

private theorem contractY_splitVisInv {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hpY_pos : 0 < pY) (hpY_lt : pY < mY) (hpY : FullMatch1 Y pY)
    (hmin_p : ∀ p, 0 < p → p < mY → FullMatch1 Y p → pY ≤ p)
    (hmd : dstar + 2 ≤ mY - pY) :
    SplitVisInv X (fun j : Fin (mY - pY) => Y ⟨j.val, by omega⟩) dstar c₀ c₁ c₂ c₃ := by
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
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hpY_pos : 0 < pY) (hpY_lt : pY < mY) (hpY : FullMatch1 Y pY)
    (hmin_p : ∀ p, 0 < p → p < mY → FullMatch1 Y p → pY ≤ p)
    (hmd : dstar + 2 ≤ mY - pY) (hpd : pY ≤ mY - dstar - 2)
    (hb : Blocks2 X Y c) :
    Blocks2 X (fun j : Fin (mY - pY) => Y ⟨j.val, by omega⟩) c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact Or.inl ⟨s, hbx⟩
  · rcases blocks1_exists_star hby with ⟨j, hj⟩; exact absurd hj (hinv.noStarY j)
  · rcases contractX_blocksCross_gen hpY_pos hpY_lt hpY hmd hpd
      (fun y₀ _ hge hlt hw => by
        have huniq := isolated_slot_unique_Y hinv (j := y₀) (by dsimp [slotDist]; omega)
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

/-! ### Part 4: Isolated Interior Base Cases and Strong-Induction `split_vis_at_most_three` -/

private theorem split_vis_isolated_X_fwd {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hminX : HasMinStarDist1 X dstar)
    (hnoStarY : ∀ j : Fin mY, Y j ≠ .star)
    (hstar_uniq : ∀ i : Fin mX, X i = .star → i = ⟨dstar, by omega⟩)
    (huniq :
      X ⟨dstar + 1, by omega⟩ ≠ .star ∧
      X ⟨dstar + 1, by omega⟩ ≠ .col c₀ ∧ X ⟨dstar + 1, by omega⟩ ≠ .col c₁ ∧
      X ⟨dstar + 1, by omega⟩ ≠ .col c₂ ∧ X ⟨dstar + 1, by omega⟩ ≠ .col c₃ ∧
      (∀ j : Fin mY, Y j ≠ X ⟨dstar + 1, by omega⟩) ∧
      (∀ i' : Fin mX, X i' = X ⟨dstar + 1, by omega⟩ → i' = ⟨dstar + 1, by omega⟩))
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁) (hb2 : Blocks2 X Y c₂) : False := by
  let xIsol : Fin mX := ⟨dstar + 1, by omega⟩
  have hnot_col : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂) → X xIsol ≠ .col c := by
    intro c hcm; rcases hcm with rfl | rfl | rfl
    · exact huniq.2.1
    · exact huniq.2.2.1
    · exact huniq.2.2.2.1
  have hshift_eq_X : ∀ {c : Fin q} {s : Nat},
      (c = c₀ ∨ c = c₁ ∨ c = c₂) → Blocks1 X c s → s = mX - 1 - dstar := by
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
      (c = c₀ ∨ c = c₁ ∨ c = c₂) → BlocksCross X Y c delta →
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
  have hb_col_cases : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂) → Blocks2 X Y c →
      Blocks1 X c (mX - 1 - dstar) ∨ BlocksCross X Y c ((dstar : Int) + 1 - (mY : Int)) := by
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
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hnoF : ¬ ∃ p, 0 < p ∧ p < mX - dstar - 1 ∧ FullMatch1 X p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁) (hb2 : Blocks2 X Y c₂) : False := by
  have hdeg_all : ∀ p, 0 < p → FullMatch1 X p → mX - dstar - 1 ≤ p :=
    fun p hp0 hfm => Classical.byContradiction fun hlt => hnoF ⟨p, hp0, by omega, hfm⟩
  rcases hinv.minX.1 with ⟨i_st, hi_st, hi_d⟩
  have hstar_deg : ∀ p, 0 < p → FullMatch1 X p → ¬ (i_st.val + p < mX) ∧ ¬ (p ≤ i_st.val) := by
    intro p hp0 hfm
    have hp_ge := hdeg_all p hp0 hfm
    have hcases : i_st.val = dstar ∨ i_st.val = mX - 1 - dstar := by dsimp [slotDist] at hi_d; omega
    rcases hcases with hiL | hiR
    · refine ⟨fun hdp => ?_, by omega⟩
      have hfm' := hfm i_st.val hdp; rw [hi_st] at hfm'
      have hd_end := hinv.minX.2 ⟨i_st.val + p, hdp⟩ hfm'.symm; dsimp [slotDist] at hd_end; omega
    · refine ⟨by omega, fun hle => ?_⟩
      have hfm' := hfm (i_st.val - p) (by omega)
      rw [show (⟨i_st.val - p + p, by omega⟩ : Fin mX) = i_st from Fin.ext (by dsimp; omega), hi_st] at hfm'
      have hd_end := hinv.minX.2 ⟨i_st.val - p, by omega⟩ hfm'; dsimp [slotDist] at hd_end; omega
  have hstar_uniq : ∀ i : Fin mX, X i = .star → i = i_st :=
    fun i hi => symPath1_ne_of_deg0 hstar_deg (hinv.starConnX i_st i hi_st hi)
  have hcases : i_st.val = dstar ∨ i_st.val = mX - 1 - dstar := by dsimp [slotDist] at hi_d; omega
  rcases hcases with hiL | hiR
  · have huniq := isolated_slot_unique_X hinv (i := ⟨dstar + 1, by omega⟩)
      (by dsimp [slotDist]; omega) (fun p hp0 hfm => by have := hdeg_all p hp0 hfm; dsimp; omega)
    exact split_vis_isolated_X_fwd hd1 hmX hinv.minX hinv.noStarY
      (fun i hi => (hstar_uniq i hi).trans (Fin.ext hiL)) huniq h01 h02 h12 hb0 hb1 hb2
  · have huniq_raw := isolated_slot_unique_X hinv (i := ⟨mX - 1 - (dstar + 1), by omega⟩)
      (by dsimp [slotDist]; omega) (fun p hp0 hfm => by have := hdeg_all p hp0 hfm; dsimp; omega)
    have hmin_rev : HasMinStarDist1 X.reverse dstar :=
      ⟨⟨⟨mX - 1 - i_st.val, by omega⟩,
        by change X ⟨mX - 1 - (mX - 1 - i_st.val), _⟩ = .star
           rwa [show (⟨mX - 1 - (mX - 1 - i_st.val), by omega⟩ : Fin mX) = i_st from
             Fin.ext (by dsimp; omega)],
        by rw [slotDist_reverse]; exact hi_d⟩,
       fun i hi => by have := hinv.minX.2 _ hi; rwa [slotDist_reverse] at this⟩
    exact split_vis_isolated_X_fwd hd1 hmX hmin_rev (fun j hj => hinv.noStarY _ hj)
      (fun i hi => by
        have hv := congrArg Fin.val (hstar_uniq ⟨mX - 1 - i.val, by omega⟩ hi)
        exact Fin.ext (by dsimp at hv ⊢; omega))
      ⟨huniq_raw.1, huniq_raw.2.1, huniq_raw.2.2.1, huniq_raw.2.2.2.1, huniq_raw.2.2.2.2.1,
       fun j hj => huniq_raw.2.2.2.2.2.1 _ hj,
       fun i' hi' => by
         have hv := congrArg Fin.val (huniq_raw.2.2.2.2.2.2 ⟨mX - 1 - i'.val, by omega⟩ hi')
         exact Fin.ext (by dsimp at hv ⊢; omega)⟩
      h01 h02 h12 (blocks2_reverse hb0) (blocks2_reverse hb1) (blocks2_reverse hb2)

private theorem ccenter_X_single_star {mX q dstar : Nat} {X : PWord mX q}
    (hd1 : 1 ≤ dstar) (hmin : HasMinStarDist1 X dstar) (hmX : mX ≤ 2 * dstar + 2)
    (hconn : ∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → StarConn1 X i₁ i₂)
    {i₁ i₂ : Fin mX} (hi₁ : X i₁ = .star) (hi₂ : X i₂ = .star) : i₁ = i₂ := by
  have hdeg : ∀ p, 0 < p → FullMatch1 X p → ¬ (i₁.val + p < mX) ∧ ¬ (p ≤ i₁.val) := by
    intro p hp0 hfm
    have hdi := hmin.2 i₁ hi₁; dsimp [slotDist] at hdi
    constructor
    · intro hadd
      have hfm' := hfm i₁.val hadd; rw [hi₁] at hfm'
      have hd2 := hmin.2 ⟨i₁.val + p, hadd⟩ hfm'.symm; dsimp [slotDist] at hd2
      have hp1 : p = 1 := by omega
      subst hp1
      have hfmL := hfm (dstar - 1) (by omega)
      rw [show (⟨dstar - 1 + 1, by omega⟩ : Fin mX) = i₁ from Fin.ext (by dsimp; omega), hi₁] at hfmL
      have hd3 := hmin.2 ⟨dstar - 1, by omega⟩ hfmL; dsimp [slotDist] at hd3; omega
    · intro hsub
      have hfm' := hfm (i₁.val - p) (by omega)
      rw [show (⟨i₁.val - p + p, by omega⟩ : Fin mX) = i₁ from Fin.ext (by dsimp; omega), hi₁] at hfm'
      have hd2 := hmin.2 ⟨i₁.val - p, by omega⟩ hfm'; dsimp [slotDist] at hd2
      have hp1 : p = 1 := by omega
      subst hp1
      have hfmR := hfm i₁.val (by omega); rw [hi₁] at hfmR
      have hd3 := hmin.2 ⟨i₁.val + 1, by omega⟩ hfmR.symm; dsimp [slotDist] at hd3; omega
  exact (symPath1_ne_of_deg0 hdeg (hconn i₁ i₂ hi₁ hi₂)).symm

private theorem split_vis_isolated_Y {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : SplitVisInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1 : 1 ≤ dstar) (hmX : mX ≤ 2 * dstar + 2) (hmY : 2 * dstar + 3 ≤ mY)
    (hnoF : ¬ ∃ p, 0 < p ∧ p < mY - dstar - 1 ∧ FullMatch1 Y p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hdegY_all : ∀ p, 0 < p → FullMatch1 Y p → mY - dstar - 1 ≤ p :=
    fun p hp0 hfm => Classical.byContradiction fun hlt => hnoF ⟨p, hp0, by omega, hfm⟩
  let Y_q : PWord mY q := fun j => if dstar < slotDist mY j then .qmark else Y j
  have hmin2 : HasMinStarDist2 X Y_q dstar :=
    ⟨let ⟨i, hi_st, hi_d⟩ := hinv.minX.1; ⟨.inl i, hi_st, hi_d⟩,
     fun u hu => match u with
       | .inl i => hinv.minX.2 i hu
       | .inr j => by
         dsimp [pairAt, Y_q] at hu
         split at hu
         · cases hu
         · exact absurd hu (hinv.noStarY j)⟩
  rcases hinv.minX.1 with ⟨i_st, hi_st, _⟩
  have huniq_star : ∀ u : VSlot mX mY, pairAt X Y_q u = .star → u = .inl i_st := fun u hu =>
    match u with
    | .inl i => congrArg Sum.inl (ccenter_X_single_star hd1 hinv.minX hmX hinv.starConnX hu hi_st)
    | .inr j => by
      dsimp [pairAt, Y_q] at hu
      split at hu
      · cases hu
      · exact absurd hu (hinv.noStarY j)
  have houter : ∀ u : VSlot mX mY, dstar < vslotDist2 mX mY u → pairAt X Y_q u = .qmark := fun u hgt =>
    match u with
    | .inl i => by dsimp [vslotDist2, slotDist] at hgt; omega
    | .inr j => by dsimp [vslotDist2] at hgt; dsimp [pairAt, Y_q]; simp [hgt]
  have hblk_to_Yq : ∀ {c : Fin q},
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c → Blocks2 X Y_q c := by
    intro c hcm hb
    rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
    · exact Or.inl ⟨s, hbx⟩
    · rcases blocks1_exists_star hby with ⟨j, hj⟩; exact absurd hj (hinv.noStarY j)
    · have hy_not_gt : ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
          (x : Int) - delta = (y : Int) → ¬ (dstar < slotDist mY ⟨y, hy⟩) := by
        intro x hx y hy hrel hgt
        have huq := isolated_slot_unique_Y hinv hgt
          (fun p hp0 hfm => by have := hdegY_all p hp0 hfm; dsimp [slotDist] at hgt; dsimp; constructor <;> omega)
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
    ∀ (n mX mY q dstar : Nat) (X : PWord mX q) (Y : PWord mY q) {c₀ c₁ c₂ c₃ : Fin q},
      mX + mY ≤ n → 1 ≤ dstar → SplitVisInv X Y dstar c₀ c₁ c₂ c₃ →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      Blocks2 X Y c₀ → Blocks2 X Y c₁ → Blocks2 X Y c₂ → Blocks2 X Y c₃ → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro mX mY q dstar X Y c₀ c₁ c₂ c₃ hsum hd1 hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    by_cases hmX_le : mX ≤ 2 * dstar + 2
    · by_cases hmY_le : mY ≤ 2 * dstar + 2
      · have hmin2 : HasMinStarDist2 X Y dstar :=
          ⟨let ⟨i, hi_st, hi_d⟩ := hinv.minX.1; ⟨.inl i, hi_st, hi_d⟩,
           fun u hu => match u with
             | .inl i => hinv.minX.2 i hu
             | .inr j => absurd hu (hinv.noStarY j)⟩
        have hvis : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark → Reach2 X Y dstar u :=
          fun u hnq => Reach2.shell u hnq (by cases u <;> (dsimp [vslotDist2, slotDist]; omega))
        have hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star →
            StarConn X Y u v := fun u v hu hv =>
          match u, v with
          | .inl i₁, .inl i₂ => starConn1_to_starConn Y (hinv.starConnX i₁ i₂ hu hv)
          | .inl _, .inr j => absurd hv (hinv.noStarY j)
          | .inr j, _ => absurd hu (hinv.noStarY j)
        exact two_word_ccenter_at_most_three hmin2 hmX_le hmY_le hvis hsconn
          h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
      · by_cases hexY : ∃ p, 0 < p ∧ p < mY - dstar - 1 ∧ FullMatch1 Y p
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
    · by_cases hexX : ∃ p, 0 < p ∧ p < mX - dstar - 1 ∧ FullMatch1 X p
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
  dsimp [crossWidth] at hnowide; dsimp [slotDist]; omega

private theorem no_wide_cross_not_both_star {m q dstar : Nat}
    {X Y : PWord m q} (hd1 : 1 ≤ dstar) (hmin : HasMinStarDist2 X Y dstar)
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {delta : Int} (hfc : FullMatchCross X Y delta)
    {i j : Fin m} (hrel : (i.val : Int) - delta = (j.val : Int)) :
    ¬ (X i = .star ∧ Y j = .star) := by
  rintro ⟨hXi, hYj⟩
  have hd_i := hmin.2 (.inl i) hXi; have hd_j := hmin.2 (.inr j) hYj
  have hcw := hnowide delta hfc
  dsimp [crossWidth] at hcw; dsimp [vslotDist2, slotDist] at hd_i hd_j; omega

private theorem reach1_step_of_same {m q dstar p : Nat} {W : PWord m q}
    {a b : Fin m} (hp0 : 0 < p) (hfm : FullMatch1 W p) (h : b.val = a.val + p) :
    (Reach1 W dstar a → W b ≠ .qmark → Reach1 W dstar b) ∧
    (Reach1 W dstar b → W a ≠ .qmark → Reach1 W dstar a) :=
  ⟨fun hr hnq => by
     have hidx : (⟨a.val + p, by omega⟩ : Fin m) = b := Fin.ext h.symm
     have hs := Reach1.stepRight a p hp0 hfm (by omega) hr (by rwa [hidx])
     rwa [hidx] at hs,
   fun hr hnq => by
     have hidx : (⟨b.val - p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
     have hs := Reach1.stepLeft b p hp0 hfm (by omega) hr (by rwa [hidx])
     rwa [hidx] at hs⟩

private theorem reach2_to_reach1_of_no_wide_cross {m q dstar : Nat}
    {X Y : PWord m q}
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {u : VSlot m m} (hr : Reach2 X Y dstar u) :
    (∀ i : Fin m, u = .inl i → Reach1 X dstar i) ∧
    (∀ j : Fin m, u = .inr j → Reach1 Y dstar j) := by
  induction hr with
  | shell a hnq hle =>
    exact ⟨fun i hi => by subst hi; exact Reach1.shell i hnq hle,
           fun j hj => by subst hj; exact Reach1.shell j hnq hle⟩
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
             fun j' heq => by cases heq; exact Reach1.shell j hbnq (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).2⟩
    · exact ⟨fun i' heq => by cases heq; exact Reach1.shell i hbnq (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).1,
             fun _ h => nomatch h⟩

private theorem symPath1_step_of_fullMatchEdge_inl {m q : Nat} {X Y : PWord m q}
    {sym : Sym q} {i₀ i₁ : Fin m} {b : VSlot m q}
    {w : VSlot m m} (hp : SymPath1 X sym i₀ i₁)
    (hedge : FullMatchEdge X Y (.inl i₁) w) (hw : pairAt X Y w = sym) :
    (∃ i₂ : Fin m, w = .inl i₂ ∧ SymPath1 X sym i₀ i₂) ∨
    (∃ (j : Fin m) (delta : Int), w = .inr j ∧ FullMatchCross X Y delta ∧
      (i₁.val : Int) - delta = (j.val : Int)) := by
  let _ := b
  rcases hedge with ⟨ia, ib, p, hp0, hfm, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · cases h1; subst h2
    have hidx : (⟨i₁.val + p, by omega⟩ : Fin m) = ib := Fin.ext hi.symm
    exact Or.inl ⟨ib, rfl, by
      have hs := SymPath1.stepRight p hp0 hfm (by omega) hp (by rwa [hidx]); rwa [hidx] at hs⟩
  · cases h1; subst h2
    have hidx : (⟨i₁.val - p, by omega⟩ : Fin m) = ia := Fin.ext (by dsimp; omega)
    exact Or.inl ⟨ia, rfl, by
      have hs := SymPath1.stepLeft p hp0 hfm (by omega) hp (by rwa [hidx]); rwa [hidx] at hs⟩
  · cases h1
  · cases h1
  · cases h1; subst h2
    exact Or.inr ⟨ja, delta, rfl, hfc, hrel⟩
  · cases h1

private theorem starConn_to_X_of_no_wide_cross {m q dstar : Nat}
    {X Y : PWord m q} (hd1 : 1 ≤ dstar) (hmin : HasMinStarDist2 X Y dstar)
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {i₀ : Fin m} {w : VSlot m m} (hc : StarConn X Y (.inl i₀) w) :
    ∃ i : Fin m, w = .inl i ∧ StarConn1 X i₀ i := by
  induction hc with
  | refl hu => exact ⟨i₀, rfl, SymPath1.refl hu⟩
  | @step _ _ _ hedge hwc ih =>
    rcases ih with ⟨i₁, rfl, hp⟩
    rcases symPath1_step_of_fullMatchEdge_inl (b := .inl i₁) hp hedge hwc with
        ⟨i₂, heq, hp'⟩ | ⟨ja, delta, heq, hfc, hrel⟩
    · exact ⟨i₂, heq, hp'⟩
    · subst heq
      exact absurd ⟨symPath1_dst_eq hp, hwc⟩ (no_wide_cross_not_both_star hd1 hmin hnowide hfc hrel)

private theorem colorConn_unreached_X_of_no_wide_cross {m q dstar : Nat}
    {X Y : PWord m q} {c : Fin q}
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1)
    {i₀ : Fin m} (hnr : ¬ Reach1 X dstar i₀) {w : VSlot m m} (hc : ColorConn X Y c (.inl i₀) w) :
    ∃ i : Fin m, w = .inl i ∧ ColorConn1 X c i₀ i := by
  induction hc with
  | refl hu => exact ⟨i₀, rfl, SymPath1.refl hu⟩
  | @step _ _ _ hedge hwc ih =>
    rcases ih with ⟨i₁, rfl, hp⟩
    rcases symPath1_step_of_fullMatchEdge_inl (b := .inl i₁) hp hedge hwc with
        ⟨i₂, heq, hp'⟩ | ⟨ja, delta, _, hfc, hrel⟩
    · exact ⟨i₂, heq, hp'⟩
    · have hsh := (no_wide_cross_endpoints_in_shell (hnowide delta hfc) hrel).1
      have hria : Reach1 X dstar i₁ := Reach1.shell i₁ (by rw [symPath1_dst_eq hp]; intro h; cases h) hsh
      exact absurd (reach1_of_symPath1 hria (by intro h; cases h) (symPath1_symm hp)) hnr

private theorem no_wide_cross_swap {m q dstar : Nat} {X Y : PWord m q}
    (hnowide : ∀ delta : Int, FullMatchCross X Y delta → crossWidth m m delta ≤ dstar + 1) :
    ∀ delta : Int, FullMatchCross Y X delta → crossWidth m m delta ≤ dstar + 1 :=
  fun delta hfc => by rw [← crossWidth_swap m m delta]; exact hnowide (-delta) hfc.swap

private theorem build_splitVisInv_of_S_in_X {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hmin : HasMinStarDist2 X Y dstar)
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
  have unreach_X : ∀ {A B : PWord m q},
      (∀ delta : Int, FullMatchCross A B delta → crossWidth m m delta ≤ dstar + 1) →
      ∀ {c : Fin q},
        (∀ u v : VSlot m m, pairAt A B u = .col c → pairAt A B v = .col c → ColorConn A B c u v) →
        ∀ i : Fin m, A i = .col c → ¬ Reach1 A dstar i →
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
  · have hexY : ∃ j₀ : Fin m, Y j₀ = .star := Classical.byContradiction fun hno => hnoY fun j hj => hno ⟨j, hj⟩
    rcases hexY with ⟨j₀, hj₀⟩
    have hnoX : ∀ i : Fin m, X i ≠ .star := fun i hi => by
      rcases starConn_to_X_of_no_wide_cross hd1 hmin hnowide (hsconn (.inl i) (.inr j₀) hi hj₀) with
        ⟨_, heq, _⟩
      cases heq
    exact split_vis_at_most_three hd1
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
    ∃ delta : Int, FullMatchCross X Y delta ∧ dstar + 2 ≤ crossWidth m m delta :=
  Classical.byContradiction fun hno =>
    no_wide_cross_F_at_most_three hd1 hmin hnq hsconn h01 h02 h03 h12 h13 h23
      hreach hcolconn
      (fun delta hfc => Classical.byContradiction fun hgt =>
        hno ⟨delta, hfc, by omega⟩)
      hb0 hb1 hb2 hb3

end WordOverlapProofs.Pair
