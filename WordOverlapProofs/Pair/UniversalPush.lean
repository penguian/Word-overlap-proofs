/-
  Formalization of the three sharp Universal Push Lemmas for Two-Word Regime 2:
    1. `xx_yy_cross_push`: `XX(t)[c0] + YY(r)[c1] + S(delta)[c2]` with `t, r ≤ d*` and
       overlap width `crossWidth mX mY delta ≥ t + r` is impossible.
    2. `xx_2cross_push`: `XX(t)[c0] + S(d1)[c1] + S(d2)[c2]` with `t ≤ d*`, `1 ≤ d2 - d1 ≤ d*`,
       and `t ≤ mY` is impossible.
    3. `three_cross_push_staggered` & `three_cross_push_square`: `S(d1)[c1] + S(d2)[c2] + S(d3)[c3]`
       with `1 ≤ d2 - d1, d3 - d2 ≤ d*` and `S(d2)` staggered (unconditional when `mX = mY`) is impossible.
  Zero external dependencies (Lean 4 core only).
-/
import WordOverlapProofs.Pair.VisibilityHorizon

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_up {q : Nat} {c₁ c₂ : Fin q} (h : (Sym.col c₁ : Sym q) = .col c₂) :
    c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_up {q : Nat} {c : Fin q} (h : (Sym.star : Sym q) = .col c) :
    False := by
  cases h

/-! ### Overlap Width, End Bounds, and Cyclic Propagation -/

/-- Exact number of aligned pairs in cross-shift `S(delta)` between `PWord mX q` and `PWord mY q`. -/
def crossWidth (mX mY : Nat) (delta : Int) : Nat :=
  (min (mX : Int) ((mY : Int) + delta) - max 0 delta).toNat

theorem crossWidth_swap (mX mY : Nat) (delta : Int) :
    crossWidth mY mX (-delta) = crossWidth mX mY delta := by
  dsimp [crossWidth]
  omega

theorem blocksCross_bound_hi {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (hbc : BlocksCross X Y c delta) :
    (dstar : Int) + 1 ≤ (mX : Int) - delta := by
  rcases hbc.2 with ⟨x, hx, y, hy, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · have hd := hmin (.inl ⟨x, hx⟩) hst
    dsimp [vslotDist2, slotDist] at hd
    omega
  · have hd := hmin (.inr ⟨y, hy⟩) hst
    dsimp [vslotDist2, slotDist] at hd
    omega

theorem blocks1_exists_star {m q s : Nat} {X : PWord m q} {c : Fin q}
    (hb : Blocks1 X c s) : ∃ u : Fin m, X u = .star := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · exact ⟨⟨j, by omega⟩, hst⟩
  · exact ⟨⟨j + s, hj⟩, hst⟩

theorem blocksCross_other_col {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c : Fin q} {delta : Int}
    (hb : BlocksCross X Y c₀ delta) (hne : c ≠ c₀)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY) (hrel : (x : Int) - delta = (y : Int)) :
    X ⟨x, hx⟩ = .col c ↔ Y ⟨y, hy⟩ = .col c := by
  rcases (hb.1 x hx y hy hrel).2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
  · rw [heq]
  · constructor
    · intro h; rw [hst] at h; exact absurd h sym_star_ne_col_up
    · intro h; exact absurd (sym_col_inj_up (h.symm.trans hcol)) hne
  · constructor
    · intro h; exact absurd (sym_col_inj_up (h.symm.trans hcol)) hne
    · intro h; rw [hst] at h; exact absurd h sym_star_ne_col_up

open Classical in
/-- If a predicate on `{0, ..., t - 1}` is closed under `+r mod t`, then it is constant on
    every residue class modulo `Nat.gcd t r`. Uses `fine_wilf` on a binary indicator word
    of length `t + r`. -/
private theorem cyclic_closure_gcd {t r : Nat} (ht : 0 < t) (hr : 0 < r)
    {P : Nat → Prop}
    (hstep : ∀ i : Nat, i < t → P i → P ((i + r) % t)) :
    ∀ a b : Nat, a < t → b < t → a % Nat.gcd t r = b % Nat.gcd t r → P a → P b := by
  have hiter : ∀ (n i : Nat), i < t → P i → P ((i + n * r) % t) := by
    intro n
    induction n with
    | zero =>
      intro i hi hp
      simpa [Nat.mod_eq_of_lt hi] using hp
    | succ n ih =>
      intro i hi hp
      have hprev := ih i hi hp
      have hn := hstep ((i + n * r) % t) (Nat.mod_lt _ ht) hprev
      have hmod : ((i + n * r) % t + r) % t = (i + (n + 1) * r) % t := by
        rw [Nat.mod_add_mod, Nat.succ_mul]
        congr 1
        omega
      rw [hmod] at hn
      exact hn
  have hback : ∀ i : Nat, i < t → P ((i + r) % t) → P i := by
    intro i hi hp
    have h1 := hiter (t - 1) ((i + r) % t) (Nat.mod_lt _ ht) hp
    have hmod : ((i + r) % t + (t - 1) * r) % t = i := by
      rw [Nat.mod_add_mod]
      have heq : i + r + (t - 1) * r = i + r * t := by
        have hmul : (t - 1 + 1) * r = t * r := by rw [Nat.sub_add_cancel ht]
        rw [Nat.succ_mul] at hmul
        rw [Nat.mul_comm r t]
        omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rw [hmod] at h1
    exact h1
  let W : Word (t + r) 2 := fun k => ⟨if P (k.val % t) then 1 else 0, by
    by_cases h : P (k.val % t) <;> simp [h]⟩
  have hWt : HasPeriod W t := by
    intro j hj
    dsimp [W]
    have hmod : (t + j) % t = j % t := by
      have : t + j = j + 1 * t := by omega
      rw [this, Nat.add_mul_mod_self_right]
    simp [hmod]
  have hWr : HasPeriod W r := by
    intro j hj
    have hjt : j < t := by omega
    have hmod_j : j % t = j := Nat.mod_eq_of_lt hjt
    have hmod_rj : (r + j) % t = (j + r) % t := by congr 1; omega
    dsimp [W]
    rw [hmod_j, hmod_rj]
    congr 1
    by_cases hpj : P j
    · have hp_step := hstep j hjt hpj
      simp [hpj, hp_step]
    · have hp_step : ¬ P ((j + r) % t) := fun h => hpj (hback j hjt h)
      simp [hpj, hp_step]
  have hW_fw : HasPeriod W (Nat.gcd t r) := by
    have hlen : t + r - Nat.gcd t r ≤ t + r := Nat.sub_le _ _
    exact fine_wilf hWt hWr ht hr hlen
  intro a b ha hb hmod hpa
  have heq := hasPeriod_eq_of_mod_eq hW_fw ⟨a, Nat.lt_of_lt_of_le ha (Nat.le_add_right t r)⟩
    ⟨b, Nat.lt_of_lt_of_le hb (Nat.le_add_right t r)⟩ (by simpa using hmod)
  dsimp [W] at heq
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  simp only [Fin.mk.injEq] at heq
  by_cases hpb : P b
  · exact hpb
  · simp [hpa, hpb] at heq

private theorem cyclic_closure_sub_gcd {t r : Nat} (ht : 0 < t) (hr : 0 < r)
    {P : Nat → Prop}
    (hsub : ∀ i : Nat, i < t → P ((i + r) % t) → P i) :
    ∀ a b : Nat, a < t → b < t → a % Nat.gcd t r = b % Nat.gcd t r → P a → P b := by
  have hiter_sub : ∀ (n i : Nat), i < t → P ((i + n * r) % t) → P i := by
    intro n
    induction n with
    | zero =>
      intro i hi hp
      simpa [Nat.mod_eq_of_lt hi] using hp
    | succ n ih =>
      intro i hi hp
      have h1 : P (((i + r) % t + n * r) % t) := by
        have hmod : ((i + r) % t + n * r) % t = (i + (n + 1) * r) % t := by
          rw [Nat.mod_add_mod, Nat.succ_mul]
          congr 1
          omega
        rw [hmod]
        exact hp
      exact hsub i hi (ih ((i + r) % t) (Nat.mod_lt _ ht) h1)
  have hstep : ∀ i : Nat, i < t → P i → P ((i + r) % t) := by
    intro i hi hp
    apply hiter_sub (t - 1) ((i + r) % t) (Nat.mod_lt _ ht)
    have hmod : ((i + r) % t + (t - 1) * r) % t = i := by
      rw [Nat.mod_add_mod]
      have heq : i + r + (t - 1) * r = i + r * t := by
        have hmul : (t - 1 + 1) * r = t * r := by rw [Nat.sub_add_cancel ht]
        rw [Nat.succ_mul] at hmul
        rw [Nat.mul_comm r t]
        omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rw [hmod]
    exact hp
  exact cyclic_closure_gcd ht hr hstep

/-! ### Part 3: Universal `3`-Cross Push Lemma (Staggered & Equal-Length) -/

private theorem three_cross_staggered_right {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₁ c₂ c₃ : Fin q} {d₁ d₂ d₃ : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (h13_c : c₁ ≠ c₃) (h23_c : c₂ ≠ c₃)
    (hb1 : BlocksCross X Y c₁ d₁) (hb2 : BlocksCross X Y c₂ d₂) (hb3 : BlocksCross X Y c₃ d₃)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hp : d₂ - d₁ ≤ (dstar : Int)) (hr : d₃ - d₂ ≤ (dstar : Int))
    (hd2_ge : 0 ≤ d₂) (hstag : (mX : Int) ≤ (mY : Int) + d₂) : False := by
  let d2n := d₂.toNat
  let p := (d₂ - d₁).toNat
  let r := (d₃ - d₂).toNat
  let L := mX - d2n
  have hp_pos : 0 < p := by dsimp [p]; omega
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hp_le : p ≤ dstar := by dsimp [p]; omega
  have hr_le : r ≤ dstar := by dsimp [r]; omega
  have hbd3 := blocksCross_bound_hi hmin hb3
  have hL_ge : dstar + 1 + r ≤ L := by dsimp [L, d2n, r]; omega
  have hL_le_Y : L ≤ mY := by dsimp [L, d2n]; omega
  have hpr_lt : p + r < L := by omega
  have hXY_c3 : ∀ (k : Nat) (hk : k < L),
      X ⟨d2n + k, by dsimp [L, d2n] at hk ⊢; omega⟩ = .col c₃ ↔
      Y ⟨k, by omega⟩ = .col c₃ := by
    intro k hk
    exact blocksCross_other_col hb2 h23_c.symm
      (x := d2n + k) (by dsimp [L, d2n] at hk ⊢; omega)
      (y := k) (by omega) (by dsimp [d2n]; omega)
  have hY_p_step : ∀ (k : Nat) (hkp : k + p < L),
      Y ⟨k, by omega⟩ = .col c₃ ↔ Y ⟨k + p, by omega⟩ = .col c₃ := by
    intro k hkp
    have h1 := (hXY_c3 k (by omega)).symm
    have h2 := blocksCross_other_col hb1 h13_c.symm
      (x := d2n + k) (by dsimp [L, d2n] at hkp ⊢; omega)
      (y := k + p) (by omega) (by dsimp [d2n, p]; omega)
    exact h1.trans h2
  have hY_mod : ∀ (k : Nat) (hk : k < L),
      Y ⟨k, by omega⟩ = .col c₃ ↔
      Y ⟨k % p, by have := Nat.mod_lt k hp_pos; omega⟩ = .col c₃ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hlt : k < p
      · have hmod : k % p = k := Nat.mod_eq_of_lt hlt
        have hidx : (⟨k % p, by have := Nat.mod_lt k hp_pos; omega⟩ : Fin mY) =
            ⟨k, by omega⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx]
      · have hp_le_k : p ≤ k := by omega
        have hstep := hY_p_step (k - p) (by omega)
        have hidx1 : (⟨k - p + p, by omega⟩ : Fin mY) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hstep
        have hih := ih (k - p) (by omega) (by omega)
        have hmod_eq : (k - p) % p = k % p := by
          have h := Nat.add_mod_right (k - p) p
          have hadd : k - p + p = k := by omega
          rw [hadd] at h
          exact h.symm
        have hidx2 : (⟨(k - p) % p, by have := Nat.mod_lt (k - p) hp_pos; omega⟩ : Fin mY) =
            ⟨k % p, by have := Nat.mod_lt k hp_pos; omega⟩ :=
          Fin.ext (by dsimp; exact hmod_eq)
        rw [hidx2] at hih
        exact hstep.symm.trans hih
  let C₃ : Nat → Prop := fun i => i < p ∧ ∀ (hi : i < mY), Y ⟨i, hi⟩ = .col c₃
  have hC₃_step : ∀ i : Nat, i < p → C₃ ((i + r) % p) → C₃ i := by
    intro i hip ⟨_, hY_next⟩
    have hir_lt : i + r < L := by omega
    have hY_ir : Y ⟨i + r, by omega⟩ = .col c₃ :=
      (hY_mod (i + r) hir_lt).mpr (hY_next (by have := Nat.mod_lt (i + r) hp_pos; omega))
    have hX_dir : X ⟨d2n + (i + r), by dsimp [L, d2n] at hir_lt ⊢; omega⟩ = .col c₃ :=
      (hXY_c3 (i + r) hir_lt).mpr hY_ir
    have hY_nq : Y ⟨i, by omega⟩ ≠ .star := by
      intro hst
      have hd := hmin (.inr ⟨i, by omega⟩) hst
      dsimp [vslotDist2, slotDist] at hd
      omega
    refine ⟨hip, fun hiY => ?_⟩
    rcases (hb3.1 (d2n + (i + r)) (by dsimp [L, d2n] at hir_lt ⊢; omega) i hiY
        (by dsimp [d2n, r]; omega)).2.2 with heq | ⟨_, hcol⟩ | ⟨_, hst⟩
    · exact (hX_dir.symm.trans heq).symm
    · exact hcol
    · exact absurd hst hY_nq
  have hC₃_gcd := cyclic_closure_sub_gcd hp_pos hr_pos hC₃_step
  have hC₃_iff_next : ∀ u : Nat, u < p → (C₃ u ↔ C₃ ((u + r) % p)) := by
    intro u hu
    have hmod : u % Nat.gcd p r = ((u + r) % p) % Nat.gcd p r := by
      have hd_p : Nat.gcd p r ∣ p := Nat.gcd_dvd_left p r
      have hd_r : Nat.gcd p r ∣ r := Nat.gcd_dvd_right p r
      have h1 : ((u + r) % p) % Nat.gcd p r = (u + r) % Nat.gcd p r :=
        Nat.mod_mod_of_dvd (u + r) hd_p
      rcases hd_r with ⟨kr, hkr⟩
      let g := Nat.gcd p r
      have hg_eq : g = Nat.gcd p r := rfl
      have h2 : (u + r) % g = u % g := by
        have heq_r : r = kr * g := by
          calc r = Nat.gcd p r * kr := hkr
            _ = kr * g := by rw [hg_eq, Nat.mul_comm]
        rw [heq_r]
        exact Nat.add_mul_mod_self_right u kr g
      exact (h1.trans h2).symm
    exact ⟨fun h => hC₃_gcd u ((u + r) % p) hu (Nat.mod_lt _ hp_pos) hmod h,
           fun h => hC₃_step u hu h⟩
  rcases hb3.2 with ⟨xw, hxw, yw, hyw, hrelw, ⟨hx_st, hy_c3⟩ | ⟨hx_c3, hy_st⟩⟩
  · have hyr_lt : yw + r < L := by dsimp [L, d2n, r]; omega
    have hCy : C₃ (yw % p) := ⟨Nat.mod_lt _ hp_pos, fun _ => (hY_mod yw (by omega)).mp hy_c3⟩
    have hCyr : C₃ ((yw % p + r) % p) :=
      (hC₃_iff_next (yw % p) (Nat.mod_lt _ hp_pos)).mp hCy
    have hmod_eq : (yw % p + r) % p = (yw + r) % p := by rw [Nat.mod_add_mod]
    have hidx : (⟨(yw + r) % p, by have := Nat.mod_lt (yw + r) hp_pos; omega⟩ : Fin mY) =
        ⟨(yw % p + r) % p, by have := Nat.mod_lt (yw % p + r) hp_pos; omega⟩ :=
      Fin.ext (by dsimp; exact hmod_eq.symm)
    have hY_yr : Y ⟨yw + r, by omega⟩ = .col c₃ :=
      (hY_mod (yw + r) hyr_lt).mpr (by rw [hidx]; exact hCyr.2 (by have := Nat.mod_lt (yw % p + r) hp_pos; omega))
    have hX_xw : X ⟨d2n + (yw + r), by dsimp [L, d2n] at hyr_lt ⊢; omega⟩ = .col c₃ :=
      (hXY_c3 (yw + r) hyr_lt).mpr hY_yr
    have hidx_x : (⟨d2n + (yw + r), by dsimp [L, d2n] at hyr_lt ⊢; omega⟩ : Fin mX) = ⟨xw, hxw⟩ :=
      Fin.ext (by dsimp [d2n, r]; omega)
    rw [hidx_x, hx_st] at hX_xw
    exact sym_star_ne_col_up hX_xw
  · have hyr_lt : yw + r < L := by dsimp [L, d2n, r]; omega
    have hidx_x : (⟨d2n + (yw + r), by dsimp [L, d2n] at hyr_lt ⊢; omega⟩ : Fin mX) = ⟨xw, hxw⟩ :=
      Fin.ext (by dsimp [d2n, r]; omega)
    have hX_dir : X ⟨d2n + (yw + r), by dsimp [L, d2n] at hyr_lt ⊢; omega⟩ = .col c₃ := by
      rw [hidx_x]; exact hx_c3
    have hY_yr : Y ⟨yw + r, by omega⟩ = .col c₃ := (hXY_c3 (yw + r) hyr_lt).mp hX_dir
    have hmod_eq : (yw % p + r) % p = (yw + r) % p := by rw [Nat.mod_add_mod]
    have hidx : (⟨(yw % p + r) % p, by have := Nat.mod_lt (yw % p + r) hp_pos; omega⟩ : Fin mY) =
        ⟨(yw + r) % p, by have := Nat.mod_lt (yw + r) hp_pos; omega⟩ :=
      Fin.ext (by dsimp; exact hmod_eq)
    have hCyr : C₃ ((yw % p + r) % p) :=
      ⟨Nat.mod_lt _ hp_pos, fun _ => by rw [hidx]; exact (hY_mod (yw + r) hyr_lt).mp hY_yr⟩
    have hCy : C₃ (yw % p) := (hC₃_iff_next (yw % p) (Nat.mod_lt _ hp_pos)).mpr hCyr
    have hYw_c3 : Y ⟨yw, hyw⟩ = .col c₃ :=
      (hY_mod yw (by omega)).mpr (hCy.2 (by have := Nat.mod_lt yw hp_pos; omega))
    rw [hy_st] at hYw_c3
    exact sym_star_ne_col_up hYw_c3

/-- **Universal Staggered `3`-Cross Push Lemma**:
    If `S(d1)[c1]`, `S(d2)[c2]`, `S(d3)[c3]` (`d1 < d2 < d3`) block three distinct colours
    with `d2 - d1 ≤ d*`, `d3 - d2 ≤ d*`, and middle shift `S(d2)` staggered
    (`0 ≤ d2 ∧ mX ≤ mY + d2`, or `d2 ≤ 0 ∧ mY + d2 ≤ mX`), then `False`. -/
theorem three_cross_push_staggered {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₁ c₂ c₃ : Fin q} {d₁ d₂ d₃ : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (_h12_c : c₁ ≠ c₂) (h13_c : c₁ ≠ c₃) (h23_c : c₂ ≠ c₃)
    (hb1 : BlocksCross X Y c₁ d₁) (hb2 : BlocksCross X Y c₂ d₂) (hb3 : BlocksCross X Y c₃ d₃)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hp : d₂ - d₁ ≤ (dstar : Int)) (hr : d₃ - d₂ ≤ (dstar : Int))
    (hstag : (0 ≤ d₂ ∧ (mX : Int) ≤ (mY : Int) + d₂) ∨
             (d₂ ≤ 0 ∧ (mY : Int) + d₂ ≤ (mX : Int))) : False := by
  rcases hstag with ⟨hd2_ge, hst⟩ | ⟨hd2_le, hst⟩
  · exact three_cross_staggered_right hmin h13_c h23_c hb1 hb2 hb3 h12 h23 hp hr hd2_ge hst
  · have hmin_sw : ∀ u : VSlot mY mX, pairAt Y X u = .star → dstar ≤ vslotDist2 mY mX u := by
      intro u hu
      cases u with
      | inl j => exact hmin (.inr j) hu
      | inr i => exact hmin (.inl i) hu
    exact three_cross_staggered_right hmin_sw (Ne.symm h13_c) (Ne.symm _h12_c)
      (blocksCross_swap hb3) (blocksCross_swap hb2) (blocksCross_swap hb1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end WordOverlapProofs.Pair

