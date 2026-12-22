/-
  Purpose:
    Single-word same-symbol paths, target and colour connectivity, reversal
    symmetries, and Fine–Wilf border-projection lemmas.

  Main exports:
    - `SameSymPath`, `TargetConn1`, `ColorConn1`
    - `sameSymPath_trans`, `sameSymPath_symm`, `sameSymPath_dst_eq`,
      `SameSymPath.rev`, `ShellReach1.rev`, `HasMinTargetDist1.rev`
    - `shellReach1_of_sameSymPath`, `targetConn1_to_targetConn`,
      `sameSymPath_ne_of_deg0`, `shellReach1_gt_dstar_not_deg0`, `no_step_outside_dom`
    - `border_proj_sameSymPath_prefix`, `border_proj_shellReach1_prefix`,
      `border_preserves_hasMinTargetDist1`, `min_period_len_ge`, `selfOverlap_min_exists`

  Key idea:
    For the least positive self-overlap `p₀`, Fine–Wilf folds every longer
    self-overlap step onto the prefix of length `m - p₀`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.MaskedWordDefs

namespace WordOverlapProofs.Pair

/-! ### Single-Word Connectivity and Reversal -/

/-- Same-symbol path in `G_{F(W)}` keeping `W _ = sym` at every step. -/
inductive SameSymPath {m q : Nat} (W : MaskedWord m q) (sym : MaskedSym q) (u₀ : Fin m) : Fin m → Prop where
  | refl : W u₀ = sym → SameSymPath W sym u₀ u₀
  | stepRight {u : Fin m} (p : Nat) (hp0 : 0 < p) (hfm : SelfOverlap W p) (hb : u.val + p < m) :
      SameSymPath W sym u₀ u → W ⟨u.val + p, hb⟩ = sym → SameSymPath W sym u₀ ⟨u.val + p, hb⟩
  | stepLeft {u : Fin m} (p : Nat) (hp0 : 0 < p) (hfm : SelfOverlap W p) (hb : p ≤ u.val) :
      SameSymPath W sym u₀ u → W ⟨u.val - p, by omega⟩ = sym → SameSymPath W sym u₀ ⟨u.val - p, by omega⟩

/-- Transitivity of single-word same-symbol paths. -/
theorem sameSymPath_trans {m q : Nat} {W : MaskedWord m q} {sym : MaskedSym q} {u v w : Fin m}
    (h1 : SameSymPath W sym u v) (h2 : SameSymPath W sym v w) : SameSymPath W sym u w := by
  induction h2 with
  | refl _ => exact h1
  | stepRight p hp0 hfm hb _ hw ih => exact SameSymPath.stepRight p hp0 hfm hb ih hw
  | stepLeft p hp0 hfm hb _ hw ih => exact SameSymPath.stepLeft p hp0 hfm hb ih hw

/-- Symmetry of single-word same-symbol paths. -/
theorem sameSymPath_symm {m q : Nat} {W : MaskedWord m q} {sym : MaskedSym q} {u v : Fin m}
    (h : SameSymPath W sym u v) : SameSymPath W sym v u := by
  induction h with
  | refl hu => exact SameSymPath.refl hu
  | @stepRight a p hp0 hfm hb _ hw ih =>
    have ha : W a = sym := (hfm a.val hb).trans hw
    have heq : (⟨(a.val + p) - p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
    have hstep := SameSymPath.stepLeft p hp0 hfm (u := ⟨a.val + p, hb⟩) (by dsimp; omega)
      (SameSymPath.refl hw) (by rw [heq]; exact ha)
    rw [heq] at hstep
    exact sameSymPath_trans hstep ih
  | @stepLeft a p hp0 hfm hb _ hw ih =>
    have hidx : (⟨a.val - p + p, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
    have ha : W a = sym := by
      have := hfm (a.val - p) (by omega); rw [hidx] at this; exact this.symm.trans hw
    have hstep := SameSymPath.stepRight p hp0 hfm (u := ⟨a.val - p, by omega⟩) (by dsimp; omega)
      (SameSymPath.refl hw) (by rw [hidx]; exact ha)
    rw [hidx] at hstep
    exact sameSymPath_trans hstep ih

/-- The endpoint of a `SameSymPath W sym` carries symbol `sym`. -/
theorem sameSymPath_dst_eq {m q : Nat} {W : MaskedWord m q} {sym : MaskedSym q} {u v : Fin m}
    (h : SameSymPath W sym u v) : W v = sym := by
  induction h with
  | refl hu => exact hu
  | stepRight _ _ _ _ _ hw _ => exact hw
  | stepLeft _ _ _ _ _ hw _ => exact hw

/-- Reverse a single-word same-symbol path. -/
theorem SameSymPath.rev {m q : Nat} {W : MaskedWord m q} {sym : MaskedSym q} {u v : Fin m}
    (h : SameSymPath W sym u v) :
    SameSymPath W.reverse sym ⟨m - 1 - u.val, by omega⟩ ⟨m - 1 - v.val, by omega⟩ := by
  induction h with
  | refl hu =>
    refine SameSymPath.refl ?_
    change W ⟨m - 1 - (m - 1 - u.val), _⟩ = sym
    rwa [show (⟨m - 1 - (m - 1 - u.val), by omega⟩ : Fin m) = u from Fin.ext (by dsimp; omega)]
  | @stepRight a p hp0 hfm hb _ hw ih =>
    have hidx : (⟨m - 1 - a.val - p, by omega⟩ : Fin m) = ⟨m - 1 - (a.val + p), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hstep := SameSymPath.stepLeft p hp0 hfm.reverse (u := ⟨m - 1 - a.val, by omega⟩)
      (by dsimp; omega) ih (by
        change W ⟨m - 1 - (m - 1 - a.val - p), _⟩ = sym
        rwa [show (⟨m - 1 - (m - 1 - a.val - p), by omega⟩ : Fin m) = ⟨a.val + p, hb⟩ from
          Fin.ext (by dsimp; omega)])
    rwa [hidx] at hstep
  | @stepLeft a p hp0 hfm hb _ hw ih =>
    have hidx : (⟨m - 1 - a.val + p, by omega⟩ : Fin m) = ⟨m - 1 - (a.val - p), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hstep := SameSymPath.stepRight p hp0 hfm.reverse (u := ⟨m - 1 - a.val, by omega⟩)
      (by dsimp; omega) ih (by
        change W ⟨m - 1 - (m - 1 - a.val + p), _⟩ = sym
        rwa [show (⟨m - 1 - (m - 1 - a.val + p), by omega⟩ : Fin m) = ⟨a.val - p, by omega⟩ from
          Fin.ext (by dsimp; omega)])
    rwa [hidx] at hstep

/-- Reverse a single-word reachability derivation. -/
theorem ShellReach1.rev {m q dstar : Nat} {W : MaskedWord m q} {u : Fin m}
    (hr : ShellReach1 W dstar u) : ShellReach1 W.reverse dstar ⟨m - 1 - u.val, by omega⟩ := by
  induction hr with
  | shell a hnq hle =>
    refine ShellReach1.shell _ ?_ (by rw [posDist_reverse]; exact hle)
    change W ⟨m - 1 - (m - 1 - a.val), _⟩ ≠ .hole
    rwa [show (⟨m - 1 - (m - 1 - a.val), by omega⟩ : Fin m) = a from Fin.ext (by dsimp; omega)]
  | stepRight a p hp0 hfm hb _ hnq ih =>
    have hidx : (⟨m - 1 - a.val - p, by omega⟩ : Fin m) = ⟨m - 1 - (a.val + p), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hstep := ShellReach1.stepLeft ⟨m - 1 - a.val, by omega⟩ p hp0 hfm.reverse (by dsimp; omega) ih (by
      change W ⟨m - 1 - (m - 1 - a.val - p), _⟩ ≠ .hole
      rwa [show (⟨m - 1 - (m - 1 - a.val - p), by omega⟩ : Fin m) = ⟨a.val + p, hb⟩ from
        Fin.ext (by dsimp; omega)])
    rwa [hidx] at hstep
  | stepLeft a p hp0 hfm hb _ hnq ih =>
    have hidx : (⟨m - 1 - a.val + p, by omega⟩ : Fin m) = ⟨m - 1 - (a.val - p), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hstep := ShellReach1.stepRight ⟨m - 1 - a.val, by omega⟩ p hp0 hfm.reverse (by dsimp; omega) ih (by
      change W ⟨m - 1 - (m - 1 - a.val + p), _⟩ ≠ .hole
      rwa [show (⟨m - 1 - (m - 1 - a.val + p), by omega⟩ : Fin m) = ⟨a.val - p, by omega⟩ from
        Fin.ext (by dsimp; omega)])
    rwa [hidx] at hstep

/-- Reversal preserves single-word minimum target boundary distance `HasMinTargetDist1`. -/
theorem HasMinTargetDist1.rev {m q dstar : Nat} {W : MaskedWord m q}
    (hmin : HasMinTargetDist1 W dstar) : HasMinTargetDist1 W.reverse dstar :=
  ⟨let ⟨u, hust, hud⟩ := hmin.1
   ⟨⟨m - 1 - u.val, by omega⟩, by
     change W ⟨m - 1 - (m - 1 - u.val), _⟩ = .target
     rwa [show (⟨m - 1 - (m - 1 - u.val), by omega⟩ : Fin m) = u from Fin.ext (by dsimp; omega)],
    by rw [posDist_reverse]; exact hud⟩,
   fun u hu => by
     have := hmin.2 ⟨m - 1 - u.val, by omega⟩ hu
     rwa [posDist_reverse] at this⟩

/-- Single-word `*`-connectivity in `G_{F(X)}`. -/
abbrev TargetConn1 {m q : Nat} (X : MaskedWord m q) : Fin m → Fin m → Prop :=
  SameSymPath X .target

/-- Single-word colour-`c` connectivity in `G_{F(X)}`. -/
abbrev ColorConn1 {m q : Nat} (X : MaskedWord m q) (c : Fin q) : Fin m → Fin m → Prop :=
  SameSymPath X (.col c)

/-- Transport `ShellReach1` along a same-symbol path of non-hole symbols. -/
theorem shellReach1_of_sameSymPath {m q dstar : Nat} {W : MaskedWord m q} {sym : MaskedSym q} {u v : Fin m}
    (hru : ShellReach1 W dstar u) (hnq : sym ≠ .hole) (hp : SameSymPath W sym u v) :
    ShellReach1 W dstar v := by
  induction hp with
  | refl _ => exact hru
  | stepRight p hp0 hfm hb _ hw ih =>
    exact ShellReach1.stepRight _ p hp0 hfm hb ih (by rw [hw]; exact hnq)
  | stepLeft p hp0 hfm hb _ hw ih =>
    exact ShellReach1.stepLeft _ p hp0 hfm hb ih (by rw [hw]; exact hnq)

/-- Lift single-word target connectivity in `X` into two-word `TargetConn X Y`. -/
theorem targetConn1_to_targetConn {mX mY q : Nat} {X : MaskedWord mX q} (Y : MaskedWord mY q)
    {i₁ i₂ : Fin mX} (hc : TargetConn1 X i₁ i₂) :
    TargetConn X Y (.inl i₁) (.inl i₂) := by
  induction hc with
  | refl hu => exact TargetConn.refl (.inl i₁) hu
  | @stepRight a p hp0 hfm hb _ hw ih =>
    exact TargetConn.step ih (Or.inl ⟨a, ⟨a.val + p, hb⟩, p, hp0, hfm, rfl, Or.inl ⟨rfl, rfl⟩⟩) hw
  | @stepLeft a p hp0 hfm hb _ hw ih =>
    exact TargetConn.step ih
      (Or.inl ⟨⟨a.val - p, by omega⟩, a, p, hp0, hfm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩) hw

/-- A degree-`0` position has no non-trivial `SameSymPath` neighbours. -/
theorem sameSymPath_ne_of_deg0 {m q : Nat} {W : MaskedWord m q} {sym : MaskedSym q} {u v : Fin m}
    (hdeg : ∀ p, 0 < p → SelfOverlap W p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val))
    (hp : SameSymPath W sym u v) : v = u := by
  suffices ∀ {w : Fin m}, SameSymPath W sym v w → w = u → v = u from this (sameSymPath_symm hp) rfl
  intro w hw hwu
  induction hw with
  | refl _ => exact hwu
  | @stepRight a p hp0 hfm hb _ _ _ =>
    have hv := congrArg Fin.val hwu; dsimp at hv
    exact False.elim ((hdeg p hp0 hfm).2 (by omega))
  | @stepLeft a p hp0 hfm hb _ _ _ =>
    have hv := congrArg Fin.val hwu; dsimp at hv
    exact False.elim ((hdeg p hp0 hfm).1 (by omega))

/-- A degree-`0` position strictly outside the boundary shell cannot reach it. -/
theorem shellReach1_gt_dstar_not_deg0 {m q dstar : Nat} {W : MaskedWord m q} {u : Fin m}
    (hgt : dstar < posDist m u)
    (hdeg : ∀ p, 0 < p → SelfOverlap W p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val)) :
    ¬ ShellReach1 W dstar u := by
  intro hr
  cases hr with
  | shell _ _ hle => omega
  | @stepRight a p hp0 hfm hb _ _ => exact (hdeg p hp0 hfm).2 (by dsimp; omega)
  | @stepLeft a p hp0 hfm hb _ _ => exact (hdeg p hp0 hfm).1 (by dsimp; omega)

/-! ### Border-Projection Lemmas (Fine–Wilf Lifting) -/

/-- Any position in the gap `[m - p₀, p₀)` for least self-overlap `p₀` has degree `0`. -/
theorem no_step_outside_dom {m p₀ m' q : Nat} {X : MaskedWord m q}
    (hm' : m' = m - p₀)
    (hmin_p : ∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p)
    {u : Fin m} (hge : m' ≤ u.val) (hlt : u.val < p₀) :
    ∀ p, 0 < p → SelfOverlap X p → ¬ (u.val + p < m) ∧ ¬ (p ≤ u.val) := by
  intro p hp0 hfm
  constructor <;> intro h <;> have := hmin_p p hp0 (by omega) hfm <;> omega

private theorem sameSymPath_step_walk_right {m q p₀ : Nat} {B : MaskedWord m q} {sym : MaskedSym q}
    (hp₀_pos : 0 < p₀) (hBfm : SelfOverlap B p₀) :
    ∀ (k x : Nat) (hx : x + k * p₀ < m) {x₀ : Fin m},
      SameSymPath B sym x₀ ⟨x, by omega⟩ →
      SameSymPath B sym x₀ ⟨x + k * p₀, hx⟩ := by
  intro k
  induction k with
  | zero => intro x hx x₀ hx₀; simpa using hx₀
  | succ k ih =>
    intro x hx x₀ hx₀
    have hk_add : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
    have hx_add : x + k * p₀ + p₀ < m := by rw [Nat.add_assoc, ← hk_add]; exact hx
    have hprev := ih x (by omega) hx₀
    have hsym_next : B ⟨x + k * p₀ + p₀, hx_add⟩ = sym :=
      (hBfm (x + k * p₀) hx_add).symm.trans (sameSymPath_dst_eq hprev)
    have hstep := SameSymPath.stepRight (u := ⟨x + k * p₀, by omega⟩) p₀ hp₀_pos hBfm hx_add hprev hsym_next
    rwa [show (⟨x + (k + 1) * p₀, hx⟩ : Fin m) = ⟨x + k * p₀ + p₀, hx_add⟩ from
      Fin.ext (by dsimp; rw [hk_add]; omega)]

private theorem border_proj_stepRight {m p₀ m' q : Nat} {X : MaskedWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : SelfOverlap X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p)
    (hm' : m' = m - p₀) :
    let B : MaskedWord m' q := fun i => X ⟨i.val, by omega⟩
    let pi : (w : Fin m) → (w.val < m' ∨ p₀ ≤ w.val) → Fin m' :=
      fun w _ => ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩
    ∀ {sym : MaskedSym q} {b : Fin m} {p : Nat} (_hp0 : 0 < p) (_hfm : SelfOverlap X p) (hb : b.val + p < m)
      (hb_ok : b.val < m' ∨ p₀ ≤ b.val) (hsum_ok : b.val + p < m' ∨ p₀ ≤ b.val + p),
      X b = sym → SameSymPath B sym (pi b hb_ok) (pi ⟨b.val + p, hb⟩ hsum_ok) := by
  intro B pi sym b p hp0 hfm hb hb_ok hsum_ok hbs
  have hBfm : SelfOverlap B p₀ := fun j hj => hp₀ j (by omega)
  have hpi_eq : ∀ (w : Fin m) (hw : w.val < m' ∨ p₀ ≤ w.val), B (pi w hw) = X w := by
    intro w hw; dsimp [B, pi]; split
    · rfl
    · have heq := hp₀ (w.val - p₀) (by omega)
      rw [show (⟨(w.val - p₀) + p₀, by omega⟩ : Fin m) = w from Fin.ext (by dsimp; omega)] at heq
      exact heq
  have hrefl : SameSymPath B sym (pi b hb_ok) (pi b hb_ok) := SameSymPath.refl (by rw [hpi_eq b hb_ok]; exact hbs)
  have hp_ge : p₀ ≤ p := hmin_p p hp0 (by omega) hfm
  have hb_lt : b.val < m' := by rcases hb_ok with h | h <;> omega
  have hpi_b : pi b hb_ok = ⟨b.val, hb_lt⟩ := Fin.ext (by dsimp [pi]; simp [hb_lt])
  by_cases hp_eq : p = p₀
  · by_cases hsum_lt : b.val + p < m'
    · have hbp₀ : b.val + p₀ < m' := by omega
      have hpi_s : pi ⟨b.val + p, hb⟩ hsum_ok = ⟨b.val + p₀, hbp₀⟩ :=
        Fin.ext (by dsimp [pi]; simp [hsum_lt]; omega)
      rw [hpi_s, hpi_b]; rw [hpi_b] at hrefl
      exact SameSymPath.stepRight p₀ hp₀_pos hBfm hbp₀ hrefl
        (by rw [show B ⟨b.val + p₀, hbp₀⟩ = X b from (hBfm b.val hbp₀).symm.trans (by
          change X ⟨b.val, _⟩ = X b; rfl)]; exact hbs)
    · have hpi_s : pi ⟨b.val + p, hb⟩ hsum_ok = pi b hb_ok :=
        Fin.ext (by dsimp [pi]; simp [hsum_lt, hb_lt]; omega)
      rw [hpi_s]; exact hrefl
  · have hp_gt : p₀ < p := by omega
    by_cases hp_le_m' : p ≤ m'
    · have hfw := selfOverlap_fine_wilf hp₀ hfm hp₀_pos hp0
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
      · have hw := sameSymPath_step_walk_right hp₀_pos hBfm k b.val (by omega) hrefl
        rw [show pi ⟨b.val + p, hb⟩ hsum_ok = ⟨b.val + k * p₀, by omega⟩ from
          Fin.ext (by dsimp [pi]; simp [hsum_lt, hpk'])]
        rw [hpi_b]; exact hw
      · have hk1 : (k - 1) * p₀ + p₀ = p := by
          rw [← hpk']; cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
        have hw := sameSymPath_step_walk_right hp₀_pos hBfm (k - 1) b.val (by omega) hrefl
        rw [show pi ⟨b.val + p, hb⟩ hsum_ok = ⟨b.val + (k - 1) * p₀, by omega⟩ from
          Fin.ext (by dsimp [pi]; simp [hsum_lt]; omega)]
        rw [hpi_b]; exact hw
    · have hBfm_sub : SelfOverlap B (p - p₀) := by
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
      exact SameSymPath.stepRight (p - p₀) (by omega) hBfm_sub hsum_s hrefl
        ((hBfm_sub b.val hsum_s).symm.trans (by
          change X ⟨b.val, _⟩ = sym; exact hbs))

private theorem border_proj_sameSymPath {m p₀ m' q : Nat} {X : MaskedWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : SelfOverlap X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p)
    (hm' : m' = m - p₀) :
    let B : MaskedWord m' q := fun i => X ⟨i.val, by omega⟩
    ∀ {sym : MaskedSym q} {u v : Fin m}, SameSymPath X sym u v →
      ∀ (hu_ok : u.val < m' ∨ p₀ ≤ u.val) (hv_ok : v.val < m' ∨ p₀ ≤ v.val),
        SameSymPath B sym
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
    intro ha_ok _; exact SameSymPath.refl (by rw [hpi_eq u ha_ok]; exact ha)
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
    exact sameSymPath_trans hpath_b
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
    exact sameSymPath_trans hpath_b (sameSymPath_symm hstep)

/-- Project a `SameSymPath` between positions inside the prefix `[0, m - p₀)` onto the border word. -/
theorem border_proj_sameSymPath_prefix {m p₀ m' q : Nat} {X : MaskedWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : SelfOverlap X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p)
    (hm' : m' = m - p₀) {sym : MaskedSym q} {i₁ i₂ : Fin m'}
    (hc : SameSymPath X sym ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩) :
    SameSymPath (fun i : Fin m' => X ⟨i.val, by omega⟩) sym i₁ i₂ := by
  have hbp := border_proj_sameSymPath hp₀_pos hp₀_lt hp₀ hmin_p hm' hc (Or.inl i₁.isLt) (Or.inl i₂.isLt)
  rwa [show (⟨if i₁.val < m' then i₁.val else i₁.val - p₀, by split <;> omega⟩ : Fin m') = i₁ from
        Fin.ext (by simp [i₁.isLt]),
       show (⟨if i₂.val < m' then i₂.val else i₂.val - p₀, by split <;> omega⟩ : Fin m') = i₂ from
        Fin.ext (by simp [i₂.isLt])] at hbp

private theorem shellReach1_to_sameSymPath {m q dstar : Nat} {X : MaskedWord m q} {u : Fin m}
    (hr : ShellReach1 X dstar u) :
    ∃ w : Fin m, X w ≠ .hole ∧ posDist m w ≤ dstar ∧ SameSymPath X (X u) w u := by
  induction hr with
  | shell a hnq hle => exact ⟨a, hnq, hle, SameSymPath.refl rfl⟩
  | @stepRight a p hp0 hfm hb _ _ ih =>
    rcases ih with ⟨w, hwnq, hwle, hpath⟩
    rw [hfm a.val hb] at hpath
    exact ⟨w, hwnq, hwle, SameSymPath.stepRight p hp0 hfm hb hpath rfl⟩
  | @stepLeft a p hp0 hfm hb _ _ ih =>
    rcases ih with ⟨w, hwnq, hwle, hpath⟩
    have ha_eq : X a = X ⟨a.val - p, by omega⟩ := by
      have heq := hfm (a.val - p) (by omega)
      rw [show (⟨a.val - p + p, by omega⟩ : Fin m) = a from Fin.ext (by dsimp; omega)] at heq
      exact heq.symm
    rw [ha_eq] at hpath
    exact ⟨w, hwnq, hwle, SameSymPath.stepLeft p hp0 hfm hb hpath rfl⟩

/-- Project single-word shell reachability of a prefix position onto the border word. -/
theorem border_proj_shellReach1_prefix {m p₀ m' q dstar : Nat} {X : MaskedWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : SelfOverlap X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p)
    (hm' : m' = m - p₀) (hmd : dstar + 2 ≤ m')
    {i : Fin m'} (hr : ShellReach1 X dstar ⟨i.val, by omega⟩) :
    ShellReach1 (fun j : Fin m' => X ⟨j.val, by omega⟩) dstar i := by
  let B : MaskedWord m' q := fun j => X ⟨j.val, by omega⟩
  rcases shellReach1_to_sameSymPath hr with ⟨w, hwnq, hwle, hpath⟩
  have hw_ok : w.val < m' ∨ p₀ ≤ w.val := by dsimp [posDist] at hwle; omega
  have hpB := border_proj_sameSymPath hp₀_pos hp₀_lt hp₀ hmin_p hm' hpath hw_ok (Or.inl i.isLt)
  rw [show (⟨if i.val < m' then i.val else i.val - p₀, by split <;> omega⟩ : Fin m') = i from
    Fin.ext (by simp [i.isLt])] at hpB
  have hwB : B ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ = X w := by
    dsimp [B]; split
    · rfl
    · have heq := hp₀ (w.val - p₀) (by omega)
      rw [show (⟨(w.val - p₀) + p₀, by omega⟩ : Fin m) = w from Fin.ext (by dsimp; omega)] at heq
      exact heq
  have hB_shell : ShellReach1 B dstar ⟨if w.val < m' then w.val else w.val - p₀, by split <;> omega⟩ :=
    ShellReach1.shell _ (by rw [hwB]; exact hwnq) (by split <;> (dsimp [posDist] at hwle ⊢; omega))
  have hsym_nq : X ⟨i.val, by omega⟩ ≠ .hole := fun hq =>
    hwnq (by have := sameSymPath_dst_eq (sameSymPath_symm hpath); rwa [hq] at this)
  exact shellReach1_of_sameSymPath hB_shell hsym_nq hpB

/-- Border contraction preserves `HasMinTargetDist1` whenever `2 * d* + 1 ≤ m - p₀`. -/
theorem border_preserves_hasMinTargetDist1 {m p₀ m' q dstar : Nat} {X : MaskedWord m q}
    (hp₀ : SelfOverlap X p₀) (hm' : m' = m - p₀)
    (hmd : 2 * dstar + 1 ≤ m') (hpd : p₀ ≤ m - dstar - 2)
    (hmin : HasMinTargetDist1 X dstar) :
    HasMinTargetDist1 (fun i : Fin m' => X ⟨i.val, by omega⟩) dstar := by
  let B : MaskedWord m' q := fun i => X ⟨i.val, by omega⟩
  constructor
  · rcases hmin.1 with ⟨u, hust, hud⟩
    have hcases : u.val = dstar ∨ u.val = m - 1 - dstar := by dsimp [posDist] at hud; omega
    rcases hcases with huL | huR
    · exact ⟨⟨dstar, by omega⟩,
        by change X ⟨dstar, _⟩ = .target; rw [show (⟨dstar, by omega⟩ : Fin m) = u from Fin.ext huL.symm]; exact hust,
        by dsimp [posDist]; omega⟩
    · refine ⟨⟨u.val - p₀, by omega⟩, ?_, by dsimp [posDist]; omega⟩
      have heq := hp₀ (u.val - p₀) (by omega)
      rw [show (⟨(u.val - p₀) + p₀, by omega⟩ : Fin m) = u from Fin.ext (by dsimp; omega)] at heq
      change X ⟨u.val - p₀, _⟩ = .target; rw [heq]; exact hust
  · intro v hv
    have hd1 := hmin.2 ⟨v.val, by omega⟩ hv
    have heq := hp₀ v.val (by omega); dsimp [B] at hv; rw [hv] at heq
    have hd2 := hmin.2 ⟨v.val + p₀, by omega⟩ heq.symm
    dsimp [posDist] at hd1 hd2 ⊢; omega

/-- A self-overlap with `p < m - d* - 1` leaves border length at least `2 * d* + 1`. -/
theorem min_period_len_ge {m q dstar p : Nat} {X : MaskedWord m q}
    (hmin : HasMinTargetDist1 X dstar) (hp_lt : p < m - dstar - 1) (hfm : SelfOverlap X p) :
    2 * dstar + 1 ≤ m - p :=
  Classical.byContradiction fun hlt => by
    rcases hmin.1 with ⟨u, hust, hud⟩
    have hcases : u.val = dstar ∨ u.val = m - 1 - dstar := by dsimp [posDist] at hud; omega
    rcases hcases with huL | huR
    · have hright := hfm u.val (by omega); rw [hust] at hright
      have hd := hmin.2 ⟨u.val + p, by omega⟩ hright.symm; dsimp [posDist] at hd; omega
    · have hleft := hfm (u.val - p) (by omega)
      rw [show (⟨(u.val - p) + p, by omega⟩ : Fin m) = u from Fin.ext (by dsimp; omega), hust] at hleft
      have hd := hmin.2 ⟨u.val - p, by omega⟩ hleft; dsimp [posDist] at hd; omega

/-- Any word admitting a proper positive self-overlap has a least such self-overlap `p₀`. -/
theorem selfOverlap_min_exists {m q : Nat} {X : MaskedWord m q}
    (hex : ∃ p, 0 < p ∧ p < m ∧ SelfOverlap X p) :
    ∃ p₀, 0 < p₀ ∧ p₀ < m ∧ SelfOverlap X p₀ ∧
      ∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p := by
  rcases exists_min_nat (P := fun p => 0 < p ∧ p < m ∧ SelfOverlap X p) hex with
    ⟨p₀, ⟨hp0, hpm, hfm⟩, hmin⟩
  exact ⟨p₀, hp0, hpm, hfm, fun p h1 h2 h3 => hmin p ⟨h1, h2, h3⟩⟩

end WordOverlapProofs.Pair
