/-
  Cross-width bounds and staggered three-cross push lemma for the two-word blocked-colour bound:
    1. `overlapWidth` & `overlapWidth_swap`: signed overlap width between `X` and `Y`.
    2. `blocksCross_bound_hi`, `blocks1_exists_star`, `blocksCross_other_col`: basic
       target-witness and blocking-shift separation bounds.
    3. `three_cross_push_staggered`: `S(d1)[c1] + S(d2)[c2] + S(d3)[c3]` with
       `1 ≤ d2 - d1, d3 - d2 ≤ d*` and `S(d2)` staggered is impossible.
  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.ShellClosure

namespace WordOverlapProofs.Pair

/-! ### Overlap Width, End Bounds, and Cyclic Propagation -/

/-- Exact number of aligned pairs in cross-shift `S(delta)` between `MaskedWord mX q` and `MaskedWord mY q`. -/
def overlapWidth (mX mY : Nat) (delta : Int) : Nat :=
  (min (mX : Int) ((mY : Int) + delta) - max 0 delta).toNat

theorem overlapWidth_swap (mX mY : Nat) (delta : Int) :
    overlapWidth mY mX (-delta) = overlapWidth mX mY delta := by
  dsimp [overlapWidth]
  omega

theorem blocksCross_bound_hi {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c : Fin q} {delta : Int}
    (hmin : ∀ u : PairPos mX mY, pairAt X Y u = .target → dstar ≤ pairPosDist mX mY u)
    (hbc : CrossBlocks X Y c delta) :
    (dstar : Int) + 1 ≤ (mX : Int) - delta := by
  rcases hbc.2 with ⟨x, hx, y, hy, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · have hd := hmin (.inl ⟨x, hx⟩) hst
    dsimp [pairPosDist, posDist] at hd
    omega
  · have hd := hmin (.inr ⟨y, hy⟩) hst
    dsimp [pairPosDist, posDist] at hd
    omega

theorem blocks1_exists_star {m q s : Nat} {X : MaskedWord m q} {c : Fin q}
    (hb : SelfBlocks X c s) : ∃ u : Fin m, X u = .target := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · exact ⟨⟨j, by omega⟩, hst⟩
  · exact ⟨⟨j + s, hj⟩, hst⟩

theorem blocksCross_other_col {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c : Fin q} {delta : Int}
    (hb : CrossBlocks X Y c₀ delta) (hne : c ≠ c₀)
    {x : Nat} (hx : x < mX) {y : Nat} (hy : y < mY) (hrel : (x : Int) - delta = (y : Int)) :
    X ⟨x, hx⟩ = .col c ↔ Y ⟨y, hy⟩ = .col c := by
  rcases (hb.1 x hx y hy hrel).2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
  · rw [heq]
  · constructor
    · intro h; rw [hst] at h; exact absurd h MaskedSym.target_ne_col
    · intro h; exact absurd (MaskedSym.col_inj (h.symm.trans hcol)) hne
  · constructor
    · intro h; exact absurd (MaskedSym.col_inj (h.symm.trans hcol)) hne
    · intro h; rw [hst] at h; exact absurd h MaskedSym.target_ne_col

/-- If a predicate on `{0, ..., t - 1}` is closed under `(i + r) % t ↦ i`, then it is
    also closed forward under `i ↦ (i + r) % t` (by iterating `t - 1` steps). -/
private theorem cyclic_sub_to_add {t r : Nat} (ht : 0 < t)
    {P : Nat → Prop} (hsub : ∀ i : Nat, i < t → P ((i + r) % t) → P i) :
    ∀ i : Nat, i < t → P i → P ((i + r) % t) := by
  have hiter : ∀ (n i : Nat), i < t → P ((i + n * r) % t) → P i := by
    intro n
    induction n with
    | zero => intro i hi hp; simpa [Nat.mod_eq_of_lt hi] using hp
    | succ n ih =>
      intro i hi hp
      apply hsub i hi
      apply ih ((i + r) % t) (Nat.mod_lt _ ht)
      rwa [show ((i + r) % t + n * r) % t = (i + (n + 1) * r) % t by
        rw [Nat.mod_add_mod, Nat.succ_mul]; congr 1; omega]
  intro i hi hp
  apply hiter (t - 1) ((i + r) % t) (Nat.mod_lt _ ht)
  have heq : i + r + (t - 1) * r = i + r * t := by
    have hmul : (t - 1 + 1) * r = t * r := by rw [Nat.sub_add_cancel ht]
    rw [Nat.succ_mul] at hmul; rw [Nat.mul_comm r t]; omega
  rwa [show ((i + r) % t + (t - 1) * r) % t = i by
    rw [Nat.mod_add_mod, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]]

/-! ### Part 3: Universal `3`-Cross Push Lemma (Staggered & Equal-Length) -/

private theorem three_cross_staggered_right {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₁ c₂ c₃ : Fin q} {d₁ d₂ d₃ : Int}
    (hmin : ∀ u : PairPos mX mY, pairAt X Y u = .target → dstar ≤ pairPosDist mX mY u)
    (h13_c : c₁ ≠ c₃) (h23_c : c₂ ≠ c₃)
    (hb1 : CrossBlocks X Y c₁ d₁) (hb2 : CrossBlocks X Y c₂ d₂) (hb3 : CrossBlocks X Y c₃ d₃)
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
    have hY_nq : Y ⟨i, by omega⟩ ≠ .target := by
      intro hst
      have hd := hmin (.inr ⟨i, by omega⟩) hst
      dsimp [pairPosDist, posDist] at hd
      omega
    refine ⟨hip, fun hiY => ?_⟩
    rcases (hb3.1 (d2n + (i + r)) (by dsimp [L, d2n] at hir_lt ⊢; omega) i hiY
        (by dsimp [d2n, r]; omega)).2.2 with heq | ⟨_, hcol⟩ | ⟨_, hst⟩
    · exact (hX_dir.symm.trans heq).symm
    · exact hcol
    · exact absurd hst hY_nq
  have hC₃_add := cyclic_sub_to_add hp_pos hC₃_step
  have hC₃_iff_next : ∀ u : Nat, u < p → (C₃ u ↔ C₃ ((u + r) % p)) :=
    fun u hu => ⟨hC₃_add u hu, hC₃_step u hu⟩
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
    exact MaskedSym.target_ne_col hX_xw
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
    exact MaskedSym.target_ne_col hYw_c3

/-- **Universal Staggered `3`-Cross Push Lemma**:
    If `S(d1)[c1]`, `S(d2)[c2]`, `S(d3)[c3]` (`d1 < d2 < d3`) block three distinct colours
    with `d2 - d1 ≤ d*`, `d3 - d2 ≤ d*`, and middle shift `S(d2)` staggered
    (`0 ≤ d2 ∧ mX ≤ mY + d2`, or `d2 ≤ 0 ∧ mY + d2 ≤ mX`), then `False`. -/
theorem three_cross_push_staggered {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₁ c₂ c₃ : Fin q} {d₁ d₂ d₃ : Int}
    (hmin : ∀ u : PairPos mX mY, pairAt X Y u = .target → dstar ≤ pairPosDist mX mY u)
    (_h12_c : c₁ ≠ c₂) (h13_c : c₁ ≠ c₃) (h23_c : c₂ ≠ c₃)
    (hb1 : CrossBlocks X Y c₁ d₁) (hb2 : CrossBlocks X Y c₂ d₂) (hb3 : CrossBlocks X Y c₃ d₃)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hp : d₂ - d₁ ≤ (dstar : Int)) (hr : d₃ - d₂ ≤ (dstar : Int))
    (hstag : (0 ≤ d₂ ∧ (mX : Int) ≤ (mY : Int) + d₂) ∨
             (d₂ ≤ 0 ∧ (mY : Int) + d₂ ≤ (mX : Int))) : False := by
  rcases hstag with ⟨hd2_ge, hst⟩ | ⟨hd2_le, hst⟩
  · exact three_cross_staggered_right hmin h13_c h23_c hb1 hb2 hb3 h12 h23 hp hr hd2_ge hst
  · have hmin_sw : ∀ u : PairPos mY mX, pairAt Y X u = .target → dstar ≤ pairPosDist mY mX u := by
      intro u hu
      cases u with
      | inl j => exact hmin (.inr j) hu
      | inr i => exact hmin (.inl i) hu
    exact three_cross_staggered_right hmin_sw (Ne.symm h13_c) (Ne.symm _h12_c)
      (blocksCross_swap hb3) (blocksCross_swap hb2) (blocksCross_swap hb1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end WordOverlapProofs.Pair

