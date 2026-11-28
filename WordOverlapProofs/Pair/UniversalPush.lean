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

private theorem sym_col_ne_star_up {q : Nat} {c : Fin q} (h : (Sym.col c : Sym q) = .star) :
    False := by
  cases h

private theorem sym_col_ne_qmark_up {q : Nat} {c : Fin q} (h : (Sym.col c : Sym q) = .qmark) :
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

theorem crossWidth_reverse (mX mY : Nat) (delta : Int) :
    crossWidth mX mY ((mX : Int) - (mY : Int) - delta) = crossWidth mX mY delta := by
  dsimp [crossWidth]
  omega

theorem blocksCross_bound_lo {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (hbc : BlocksCross X Y c delta) :
    (dstar : Int) + 1 ≤ (mY : Int) + delta := by
  rcases hbc.2 with ⟨x, hx, y, hy, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · have hd := hmin (.inl ⟨x, hx⟩) hst
    dsimp [vslotDist2, slotDist] at hd
    omega
  · have hd := hmin (.inr ⟨y, hy⟩) hst
    dsimp [vslotDist2, slotDist] at hd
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

theorem blocks1_min_len {m q dstar s : Nat} {X : PWord m q} {c : Fin q}
    (hb : Blocks1 X c s) (hmin : ∀ u : Fin m, X u = .star → dstar ≤ slotDist m u) :
    2 * dstar + 1 ≤ m := by
  rcases blocks1_exists_star hb with ⟨u, hu⟩
  have hd := hmin u hu
  dsimp [slotDist] at hd
  omega

theorem blocks1_other_col_step {m q s : Nat} {X : PWord m q} {c₀ c : Fin q}
    (hb : Blocks1 X c₀ s) (hne : c ≠ c₀)
    {j : Nat} (hj : j + s < m) :
    X ⟨j, by omega⟩ = .col c ↔ X ⟨j + s, hj⟩ = .col c := by
  rcases blocks1_pair_rel hb hj with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
  · rw [heq]
  · constructor
    · intro h; rw [hst] at h; exact absurd h sym_star_ne_col_up
    · intro h; exact absurd (sym_col_inj_up (h.symm.trans hcol)) hne
  · constructor
    · intro h; exact absurd (sym_col_inj_up (h.symm.trans hcol)) hne
    · intro h; rw [hst] at h; exact absurd h sym_star_ne_col_up

theorem blocks1_other_col_mod {m q s : Nat} {X : PWord m q} {c₀ c : Fin q}
    (hb : Blocks1 X c₀ s) (hne : c ≠ c₀) :
    ∀ (u : Nat) (hu : u < m), X ⟨u, hu⟩ = .col c ↔ X ⟨u % s, by
      have : u % s < s := Nat.mod_lt u hb.1
      have := hb.2.1
      omega⟩ = .col c := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    by_cases hlt : u < s
    · have hmod : u % s = u := Nat.mod_eq_of_lt hlt
      have hidx : (⟨u % s, by
          have : u % s < s := Nat.mod_lt u hb.1
          have := hb.2.1
          omega⟩ : Fin m) = ⟨u, hu⟩ := Fin.ext (by dsimp; exact hmod)
      rw [hidx]
    · have hs_le : s ≤ u := by omega
      have hstep := blocks1_other_col_step hb hne (j := u - s) (by omega)
      have hidx1 : (⟨u - s + s, by omega⟩ : Fin m) = ⟨u, hu⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hstep
      have hih := ih (u - s) (by have := hb.1; omega) (by omega)
      have hmod_eq : (u - s) % s = u % s := by
        have h := Nat.add_mod_right (u - s) s
        have hadd : u - s + s = u := by omega
        rw [hadd] at h
        exact h.symm
      have hidx2 : (⟨(u - s) % s, by
          have : (u - s) % s < s := Nat.mod_lt _ hb.1
          have := hb.2.1
          omega⟩ : Fin m) = ⟨u % s, by
          have : u % s < s := Nat.mod_lt u hb.1
          have := hb.2.1
          omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
      rw [hidx2] at hih
      exact hstep.symm.trans hih

theorem blocks1_star_or_col_step {m q s : Nat} {X : PWord m q} {c₀ : Fin q}
    (hb : Blocks1 X c₀ s) {j : Nat} (hj : j + s < m) :
    (X ⟨j, by omega⟩ = .star ∨ X ⟨j, by omega⟩ = .col c₀) ↔
    (X ⟨j + s, hj⟩ = .star ∨ X ⟨j + s, hj⟩ = .col c₀) := by
  rcases blocks1_pair_rel hb hj with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
  · rw [heq]
  · exact ⟨fun _ => Or.inr hcol, fun _ => Or.inl hst⟩
  · exact ⟨fun _ => Or.inl hst, fun _ => Or.inr hcol⟩

theorem blocks1_star_or_col_mod {m q s : Nat} {X : PWord m q} {c₀ : Fin q}
    (hb : Blocks1 X c₀ s) :
    ∀ (u : Nat) (hu : u < m),
      (X ⟨u, hu⟩ = .star ∨ X ⟨u, hu⟩ = .col c₀) ↔
      (X ⟨u % s, by
        have : u % s < s := Nat.mod_lt u hb.1
        have := hb.2.1
        omega⟩ = .star ∨
       X ⟨u % s, by
        have : u % s < s := Nat.mod_lt u hb.1
        have := hb.2.1
        omega⟩ = .col c₀) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    by_cases hlt : u < s
    · have hmod : u % s = u := Nat.mod_eq_of_lt hlt
      have hidx : (⟨u % s, by
          have : u % s < s := Nat.mod_lt u hb.1
          have := hb.2.1
          omega⟩ : Fin m) = ⟨u, hu⟩ := Fin.ext (by dsimp; exact hmod)
      rw [hidx]
    · have hs_le : s ≤ u := by omega
      have hstep := blocks1_star_or_col_step hb (j := u - s) (by omega)
      have hidx1 : (⟨u - s + s, by omega⟩ : Fin m) = ⟨u, hu⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hstep
      have hih := ih (u - s) (by have := hb.1; omega) (by omega)
      have hmod_eq : (u - s) % s = u % s := by
        have h := Nat.add_mod_right (u - s) s
        have hadd : u - s + s = u := by omega
        rw [hadd] at h
        exact h.symm
      have hidx2 : (⟨(u - s) % s, by
          have : (u - s) % s < s := Nat.mod_lt _ hb.1
          have := hb.2.1
          omega⟩ : Fin m) = ⟨u % s, by
          have : u % s < s := Nat.mod_lt u hb.1
          have := hb.2.1
          omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
      rw [hidx2] at hih
      exact hstep.symm.trans hih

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

/-! ### Part 1: Universal `XX + YY + Cross` Push Lemma (`t + r ≤ width(delta)`) -/

private theorem xx_yy_cross_left_zero {mX mY q dstar t r : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ : Fin q} {delta : Int}
    (hminX : ∀ u : Fin mX, X u = .star → dstar ≤ slotDist mX u)
    (_hminY : ∀ v : Fin mY, Y v = .star → dstar ≤ slotDist mY v)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hbx : Blocks1 X c₀ t) (hby : Blocks1 Y c₁ r) (hbc : BlocksCross X Y c₂ delta)
    (ht : t ≤ dstar) (hr : r ≤ dstar)
    (hd_le : delta ≤ 0) (hw : t + r ≤ crossWidth mX mY delta)
    (kw : Nat) (hkw_lt : kw < crossWidth mX mY delta) (hkw_st : X ⟨kw, by
      dsimp [crossWidth] at hkw_lt
      omega⟩ = .star) : False := by
  let yL := (-delta).toNat
  let L := crossWidth mX mY delta
  have hyL_eq : (yL : Int) = -delta := by dsimp [yL]; omega
  have htr_le : t + r ≤ L := hw
  have ht_pos : 0 < t := hbx.1
  have hr_pos : 0 < r := hby.1
  have hL_le_X : L ≤ mX := by dsimp [L, crossWidth] at htr_le ⊢; omega
  have hL_le_Y : yL + L ≤ mY := by dsimp [L, crossWidth, yL] at htr_le ⊢; omega
  let SX : Nat → Prop := fun i => ∃ (_ : i < t), X ⟨i, by omega⟩ = .col c₀
  have hSX_step : ∀ i : Nat, i < t → SX i → SX ((i + r) % t) := by
    intro i hit ⟨_, hXi⟩
    have hir_lt : i + r < L := by omega
    have hYi : Y ⟨yL + i, by omega⟩ = .col c₀ :=
      (blocksCross_other_col hbc h02 (x := i) (by omega) (y := yL + i) (by omega)
        (by dsimp [yL]; omega)).mp hXi
    have hYir : Y ⟨yL + i + r, by omega⟩ = .col c₀ :=
      (blocks1_other_col_step hby h01 (j := yL + i) (by omega)).mp hYi
    have hXir : X ⟨i + r, by omega⟩ = .col c₀ :=
      (blocksCross_other_col hbc h02 (x := i + r) (by omega) (y := yL + i + r) (by omega)
        (by dsimp [yL]; omega)).mpr hYir
    have hmod_lt : (i + r) % t < t := Nat.mod_lt _ ht_pos
    have hmod_sc := (blocks1_star_or_col_mod hbx (i + r) (by omega)).mp (Or.inr hXir)
    refine ⟨hmod_lt, ?_⟩
    rcases hmod_sc with hst | hcol
    · have hbad := hminX ⟨(i + r) % t, by omega⟩ hst
      dsimp [slotDist] at hbad
      omega
    · exact hcol
  have hkw_mod : SX (kw % t) := by
    have hmod_lt : kw % t < t := Nat.mod_lt _ ht_pos
    have hmod_sc := (blocks1_star_or_col_mod hbx kw (by omega)).mp (Or.inl hkw_st)
    refine ⟨hmod_lt, ?_⟩
    rcases hmod_sc with hst | hcol
    · have hbad := hminX ⟨kw % t, by omega⟩ hst
      dsimp [slotDist] at hbad
      omega
    · exact hcol
  let j := kw % r
  have hj_lt : j < r := Nat.mod_lt kw hr_pos
  have hj_L : j < L := by omega
  have hmod_gcd : (kw % t) % Nat.gcd t r = (j % t) % Nat.gcd t r := by
    let g := Nat.gcd t r
    have hdg_t : g ∣ t := Nat.gcd_dvd_left t r
    have hdg_r : g ∣ r := Nat.gcd_dvd_right t r
    have h1 : (kw % t) % g = kw % g := Nat.mod_mod_of_dvd kw hdg_t
    have h2 : (j % t) % g = j % g := Nat.mod_mod_of_dvd j hdg_t
    have h3 : j % g = kw % g := Nat.mod_mod_of_dvd kw hdg_r
    exact h1.trans (h3.symm.trans h2.symm)
  have hSj : SX (j % t) :=
    cyclic_closure_gcd ht_pos hr_pos hSX_step (kw % t) (j % t)
      (Nat.mod_lt _ ht_pos) (Nat.mod_lt _ ht_pos) hmod_gcd hkw_mod
  have hXj_col : X ⟨j, by omega⟩ = .col c₀ := by
    have hj_mt := Nat.mod_lt j ht_pos
    have hsc := (blocks1_star_or_col_mod hbx j (by omega)).mpr (Or.inr hSj.2)
    rcases hsc with hst | hcol
    · have hbad := hminX ⟨j, by omega⟩ hst
      dsimp [slotDist] at hbad
      omega
    · exact hcol
  have heq_rem : (yL + j) % r = (yL + kw) % r := by
    dsimp [j]
    exact Nat.add_mod_mod yL kw r
  have hYkw : Y ⟨yL + kw, by omega⟩ = .star ∨ Y ⟨yL + kw, by omega⟩ = .col c₂ := by
    rcases (hbc.1 kw (by omega) (yL + kw) (by omega) (by dsimp [yL]; omega)).2.2 with
        heq | ⟨_, hcol⟩ | ⟨hcol, _⟩
    · rw [hkw_st] at heq
      exact Or.inl heq.symm
    · exact Or.inr hcol
    · rw [hkw_st] at hcol
      exact absurd hcol sym_star_ne_col_up
  rcases hYkw with hYkw_st | hYkw_c2
  · have h1 := (blocks1_star_or_col_mod hby (yL + kw) (by omega)).mp (Or.inl hYkw_st)
    have hidx : (⟨(yL + j) % r, by
        have := Nat.mod_lt (yL + j) hby.1; have := hby.2.1; omega⟩ : Fin mY) =
        ⟨(yL + kw) % r, by
        have := Nat.mod_lt (yL + kw) hby.1; have := hby.2.1; omega⟩ :=
      Fin.ext (by dsimp; exact heq_rem)
    have hYj_sc : Y ⟨yL + j, by omega⟩ = .star ∨ Y ⟨yL + j, by omega⟩ = .col c₁ :=
      (blocks1_star_or_col_mod hby (yL + j) (by omega)).mpr (by rw [hidx]; exact h1)
    rcases (hbc.1 j (by omega) (yL + j) (by omega) (by dsimp [yL]; omega)).2.2 with
        heq | ⟨_, hcol⟩ | ⟨hcol, _⟩
    · rw [hXj_col] at heq
      rcases hYj_sc with hst | hcol
      · rw [hst] at heq; exact absurd heq sym_col_ne_star_up
      · rw [hcol] at heq; exact h01 (sym_col_inj_up heq)
    · rcases hYj_sc with hst | hcol'
      · rw [hst] at hcol; exact absurd hcol sym_star_ne_col_up
      · exact h12 (sym_col_inj_up (hcol'.symm.trans hcol))
    · rw [hXj_col] at hcol
      exact h02 (sym_col_inj_up hcol)
  · have h1 := (blocks1_other_col_mod hby h12.symm (yL + kw) (by omega)).mp hYkw_c2
    have hidx : (⟨(yL + j) % r, by
        have := Nat.mod_lt (yL + j) hby.1; have := hby.2.1; omega⟩ : Fin mY) =
        ⟨(yL + kw) % r, by
        have := Nat.mod_lt (yL + kw) hby.1; have := hby.2.1; omega⟩ :=
      Fin.ext (by dsimp; exact heq_rem)
    have hY_mod : Y ⟨yL + j, by omega⟩ = .col c₂ :=
      (blocks1_other_col_mod hby h12.symm (yL + j) (by omega)).mpr (by rw [hidx]; exact h1)
    rcases (hbc.1 j (by omega) (yL + j) (by omega) (by dsimp [yL]; omega)).2.2 with
        heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · rw [hXj_col, hY_mod] at heq
      exact h02 (sym_col_inj_up heq)
    · rw [hXj_col] at hst
      exact absurd hst sym_col_ne_star_up
    · rw [hY_mod] at hst
      exact absurd hst sym_col_ne_star_up

private theorem xx_yy_cross_star_in_X {mX mY q dstar t r : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ : Fin q} {delta : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hbx : Blocks1 X c₀ t) (hby : Blocks1 Y c₁ r) (hbc : BlocksCross X Y c₂ delta)
    (ht : t ≤ dstar) (hr : r ≤ dstar)
    (hw : t + r ≤ crossWidth mX mY delta)
    (xw : Nat) (hxw : xw < mX) (yw : Nat) (hyw : yw < mY) (hrel : (xw : Int) - delta = (yw : Int))
    (hst_X : X ⟨xw, hxw⟩ = .star) : False := by
  have hminX : ∀ u : Fin mX, X u = .star → dstar ≤ slotDist mX u := fun u hu => hmin (.inl u) hu
  have hminY : ∀ v : Fin mY, Y v = .star → dstar ≤ slotDist mY v := fun v hv => hmin (.inr v) hv
  by_cases hle0 : delta ≤ 0
  · have hxw_lt : xw < crossWidth mX mY delta := by
      dsimp [crossWidth]
      omega
    exact xx_yy_cross_left_zero hminX hminY h01 h02 h12 hbx hby hbc ht hr hle0 hw xw hxw_lt hst_X
  · have hd_pos : 0 < delta := by omega
    by_cases hright : (mX : Int) ≤ (mY : Int) + delta
    · have hbx_rev := blocks1_reverse hbx
      have hby_rev := blocks1_reverse hby
      have hbc_rev := blocksCross_reverse hbc
      have hminX_rev : ∀ u : Fin mX, X.reverse u = .star → dstar ≤ slotDist mX u := by
        intro u hu
        have h := hminX ⟨mX - 1 - u.val, by omega⟩ hu
        rw [slotDist_reverse] at h
        exact h
      have hminY_rev : ∀ v : Fin mY, Y.reverse v = .star → dstar ≤ slotDist mY v := by
        intro v hv
        have h := hminY ⟨mY - 1 - v.val, by omega⟩ hv
        rw [slotDist_reverse] at h
        exact h
      have hw_rev : t + r ≤ crossWidth mX mY ((mX : Int) - (mY : Int) - delta) := by
        rw [crossWidth_reverse]
        exact hw
      have hxw_rev_lt : mX - 1 - xw < crossWidth mX mY ((mX : Int) - (mY : Int) - delta) := by
        rw [crossWidth_reverse]
        dsimp [crossWidth]
        omega
      have hst_rev : X.reverse ⟨mX - 1 - xw, by
          dsimp [crossWidth] at hxw_rev_lt
          omega⟩ = .star := by
        dsimp [PWord.reverse]
        have hidx : (⟨mX - 1 - (mX - 1 - xw), by omega⟩ : Fin mX) = ⟨xw, hxw⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact hst_X
      exact xx_yy_cross_left_zero hminX_rev hminY_rev h01 h02 h12
        hbx_rev hby_rev hbc_rev ht hr (by omega) hw_rev (mX - 1 - xw) hxw_rev_lt hst_rev
    · have hwide : (mY : Int) + delta < (mX : Int) := by omega
      have hw_sw : r + t ≤ crossWidth mY mX (-delta) := by
        rw [crossWidth_swap]
        omega
      rcases blocks1_exists_star hby with ⟨ky, hky_st⟩
      have hky_lt : ky.val < crossWidth mY mX (-delta) := by
        dsimp [crossWidth]
        omega
      exact xx_yy_cross_left_zero hminY hminX (Ne.symm h01) h12 h02
        hby hbx (blocksCross_swap hbc) hr ht (by omega) hw_sw ky.val hky_lt
        (by exact hky_st)

/-- **Universal `XX + YY + Cross` Push Lemma**:
    If `XX(t)[c0]`, `YY(r)[c1]`, and `S(delta)[c2]` block three distinct colours with
    `t, r ≤ d*` and cross-overlap width `crossWidth mX mY delta ≥ t + r`, then `False`.
    Sharp threshold: fails at `(11, 9)` when `width = 5 < 7 = t + r`. -/
theorem xx_yy_cross_push {mX mY q dstar t r : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ : Fin q} {delta : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hbx : Blocks1 X c₀ t) (hby : Blocks1 Y c₁ r) (hbc : BlocksCross X Y c₂ delta)
    (ht : t ≤ dstar) (hr : r ≤ dstar)
    (hw : t + r ≤ crossWidth mX mY delta) : False := by
  rcases hbc.2 with ⟨xw, hxw, yw, hyw, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · exact xx_yy_cross_star_in_X hmin h01 h02 h12 hbx hby hbc ht hr hw xw hxw yw hyw hrel hst
  · have hmin_sw : ∀ u : VSlot mY mX, pairAt Y X u = .star → dstar ≤ vslotDist2 mY mX u := by
      intro u hu
      cases u with
      | inl j => exact hmin (.inr j) hu
      | inr i => exact hmin (.inl i) hu
    have hw_sw : r + t ≤ crossWidth mY mX (-delta) := by
      rw [crossWidth_swap]
      omega
    exact xx_yy_cross_star_in_X hmin_sw (Ne.symm h01) h12 h02 hby hbx (blocksCross_swap hbc)
      hr ht hw_sw yw hyw xw hxw (by omega) hst

/-! ### Part 2: Universal `XX + 2-Cross` Push Lemma (`t ≤ mY`) -/

private theorem xx_2cross_d1_nonneg {mX mY q dstar t : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ : Fin q} {d₁ d₂ : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (_h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hbx : Blocks1 X c₀ t) (hb1 : BlocksCross X Y c₁ d₁) (hb2 : BlocksCross X Y c₂ d₂)
    (h12_lt : d₁ < d₂) (hd1_ge : 0 ≤ d₁)
    (ht : t ≤ dstar) (hp : d₂ - d₁ ≤ (dstar : Int))
    (hmY : t ≤ mY) : False := by
  let d1n := d₁.toNat
  let p := (d₂ - d₁).toNat
  have hp_pos : 0 < p := by dsimp [p]; omega
  have hp_le : p ≤ dstar := by dsimp [p]; omega
  have ht_pos : 0 < t := hbx.1
  have hbd2 : (dstar : Int) + 1 ≤ (mX : Int) - d₂ := blocksCross_bound_hi hmin hb2
  have ht_le_mX : t < mX := hbx.2.1
  let S₂ : Nat → Prop := fun i => ∃ (_ : i < t), X ⟨i, by omega⟩ = .col c₂
  have hS₂_step : ∀ i : Nat, i < t → S₂ ((i + p) % t) → S₂ i := by
    intro i hit ⟨_, hX_next⟩
    let r1 := d1n % t
    let y := (i + t - r1) % t
    have hy_lt : y < t := Nat.mod_lt _ ht_pos
    have hy_mY : y < mY := by omega
    have hrel_y : (d1n + y) % t = i := by
      dsimp [y, r1]
      have hsub_le : d1n % t < t := Nat.mod_lt d1n ht_pos
      have heq : d1n % t + (i + t - d1n % t) = i + 1 * t := by omega
      calc (d1n + (i + t - d1n % t) % t) % t
          = (d1n + (i + t - d1n % t)) % t := Nat.add_mod_mod _ _ _
        _ = (d1n % t + (i + t - d1n % t)) % t := (Nat.mod_add_mod _ _ _).symm
        _ = (i + 1 * t) % t := by rw [heq]
        _ = i := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hit]
    have hrel_yp : (d1n + y + p) % t = (i + p) % t := by
      calc (d1n + y + p) % t
          = ((d1n + y) % t + p) % t := (Nat.mod_add_mod _ _ _).symm
        _ = (i + p) % t := by rw [hrel_y]
    have hX_yp_lt : d1n + y + p < mX := by dsimp [d1n, p]; omega
    have hX_yp_c2 : X ⟨d1n + y + p, hX_yp_lt⟩ = .col c₂ := by
      have h1 := (blocks1_other_col_mod hbx h02.symm (d1n + y + p) hX_yp_lt).mpr
      have hidx : (⟨(d1n + y + p) % t, by
          have := Nat.mod_lt (d1n + y + p) ht_pos; omega⟩ : Fin mX) =
          ⟨(i + p) % t, by
          have := Nat.mod_lt (i + p) ht_pos; omega⟩ := Fin.ext (by dsimp; exact hrel_yp)
      rw [hidx] at h1
      exact h1 hX_next
    have hY_nq_star : Y ⟨y, hy_mY⟩ ≠ .star := by
      intro hst
      have hd := hmin (.inr ⟨y, hy_mY⟩) hst
      dsimp [vslotDist2, slotDist] at hd
      omega
    have hY_y_c2 : Y ⟨y, hy_mY⟩ = .col c₂ := by
      rcases (hb2.1 (d1n + y + p) hX_yp_lt y hy_mY (by dsimp [d1n, p]; omega)).2.2 with
          heq | ⟨_, hcol⟩ | ⟨_, hst⟩
      · exact (hX_yp_c2.symm.trans heq).symm
      · exact hcol
      · exact absurd hst hY_nq_star
    have hX_y_c2 : X ⟨d1n + y, by omega⟩ = .col c₂ :=
      (blocksCross_other_col hb1 h12.symm (x := d1n + y) (by omega) (y := y) hy_mY
        (by dsimp [d1n]; omega)).mpr hY_y_c2
    have hmod_c2 := (blocks1_other_col_mod hbx h02.symm (d1n + y) (by omega)).mp hX_y_c2
    have hidx : (⟨(d1n + y) % t, by
        have := Nat.mod_lt (d1n + y) ht_pos; omega⟩ : Fin mX) = ⟨i, by omega⟩ :=
      Fin.ext (by dsimp; exact hrel_y)
    rw [hidx] at hmod_c2
    exact ⟨hit, hmod_c2⟩
  have hS₂_gcd := cyclic_closure_sub_gcd ht_pos hp_pos hS₂_step
  have hS₂_iff_next : ∀ u : Nat, u < t → (S₂ u ↔ S₂ ((u + p) % t)) := by
    intro u hu
    have hmod : u % Nat.gcd t p = ((u + p) % t) % Nat.gcd t p := by
      have hd_t : Nat.gcd t p ∣ t := Nat.gcd_dvd_left t p
      have hd_p : Nat.gcd t p ∣ p := Nat.gcd_dvd_right t p
      have h1 : ((u + p) % t) % Nat.gcd t p = (u + p) % Nat.gcd t p :=
        Nat.mod_mod_of_dvd (u + p) hd_t
      rcases hd_p with ⟨kp, hkp⟩
      let g := Nat.gcd t p
      have hg_eq : g = Nat.gcd t p := rfl
      have h2 : (u + p) % g = u % g := by
        have heq_p : p = kp * g := by
          calc p = Nat.gcd t p * kp := hkp
            _ = kp * g := by rw [hg_eq, Nat.mul_comm]
        rw [heq_p]
        exact Nat.add_mul_mod_self_right u kp g
      exact (h1.trans h2).symm
    exact ⟨fun h => hS₂_gcd u ((u + p) % t) hu (Nat.mod_lt _ ht_pos) hmod h,
           fun h => hS₂_step u hu h⟩
  rcases hb2.2 with ⟨xw, hxw, yw, hyw, hrelw, ⟨hx_st, hy_c2⟩ | ⟨hx_c2, hy_st⟩⟩
  · have hxp_lt : xw - p < mX := by dsimp [p]; omega
    have hrel1 : ((xw - p) % t + p) % t = xw % t := by
      rw [Nat.mod_add_mod]
      have : xw - p + p = xw := by dsimp [p]; omega
      rw [this]
    have hx_c2_prev : X ⟨xw - p, hxp_lt⟩ = .col c₂ :=
      (blocksCross_other_col hb1 h12.symm (x := xw - p) hxp_lt (y := yw) hyw
        (by dsimp [p]; omega)).mpr hy_c2
    have hm := (blocks1_other_col_mod hbx h02.symm (xw - p) hxp_lt).mp hx_c2_prev
    have hS_prev : S₂ ((xw - p) % t) := ⟨Nat.mod_lt _ ht_pos, hm⟩
    have h_next : S₂ (((xw - p) % t + p) % t) :=
      (hS₂_iff_next ((xw - p) % t) (Nat.mod_lt _ ht_pos)).mp hS_prev
    have hidx1 : (⟨xw % t, by have := Nat.mod_lt xw ht_pos; omega⟩ : Fin mX) =
        ⟨((xw - p) % t + p) % t, by
        have := Nat.mod_lt ((xw - p) % t + p) ht_pos; omega⟩ :=
      Fin.ext (by dsimp; exact hrel1.symm)
    have hXw_c2_mod : X ⟨xw % t, by have := Nat.mod_lt xw ht_pos; omega⟩ = .col c₂ := by
      rw [hidx1]
      exact h_next.2
    have hXw_c2 := (blocks1_other_col_mod hbx h02.symm xw hxw).mpr hXw_c2_mod
    rw [hx_st] at hXw_c2
    exact sym_star_ne_col_up hXw_c2
  · have hxp_lt : xw - p < mX := by dsimp [p]; omega
    have hrel1 : ((xw - p) % t + p) % t = xw % t := by
      rw [Nat.mod_add_mod]
      have : xw - p + p = xw := by dsimp [p]; omega
      rw [this]
    have hXw_c2_mod : X ⟨xw % t, by have := Nat.mod_lt xw ht_pos; omega⟩ = .col c₂ :=
      (blocks1_other_col_mod hbx h02.symm xw hxw).mp hx_c2
    have hidx1 : (⟨((xw - p) % t + p) % t, by
        have := Nat.mod_lt ((xw - p) % t + p) ht_pos; omega⟩ : Fin mX) =
        ⟨xw % t, by have := Nat.mod_lt xw ht_pos; omega⟩ :=
      Fin.ext (by dsimp; exact hrel1)
    have hS_next : S₂ (((xw - p) % t + p) % t) := ⟨Nat.mod_lt _ ht_pos, by rw [hidx1]; exact hXw_c2_mod⟩
    have hS_prev : S₂ ((xw - p) % t) :=
      (hS₂_iff_next ((xw - p) % t) (Nat.mod_lt _ ht_pos)).mpr hS_next
    have hX_prev_c2 : X ⟨xw - p, hxp_lt⟩ = .col c₂ :=
      (blocks1_other_col_mod hbx h02.symm (xw - p) hxp_lt).mpr hS_prev.2
    rcases (hb1.1 (xw - p) hxp_lt yw hyw (by dsimp [p]; omega)).2.2 with heq | ⟨_, _⟩ | ⟨hcol, _⟩
    · rw [hX_prev_c2, hy_st] at heq; exact sym_col_ne_star_up heq
    · rw [hy_st] at *; exact sym_star_ne_col_up ‹_›
    · exact h12 (sym_col_inj_up (hX_prev_c2.symm.trans hcol)).symm

/-- **Universal `XX + 2-Cross` Push Lemma**:
    If `XX(t)[c0]`, `S(d1)[c1]`, and `S(d2)[c2]` block three distinct colours with
    `t ≤ d*`, `1 ≤ d2 - d1 ≤ d*`, and `t ≤ mY`, then `False`.
    Sharp threshold: fails at `(9, 3)` when `mY = 3 < 4 = t`. -/
theorem xx_2cross_push {mX mY q dstar t : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ : Fin q} {d₁ d₂ : Int}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hbx : Blocks1 X c₀ t) (hb1 : BlocksCross X Y c₁ d₁) (hb2 : BlocksCross X Y c₂ d₂)
    (h12_lt : d₁ < d₂) (ht : t ≤ dstar) (hp : d₂ - d₁ ≤ (dstar : Int))
    (hmY : t ≤ mY) : False := by
  by_cases hd1_ge : 0 ≤ d₁
  · exact xx_2cross_d1_nonneg hmin h01 h02 h12 hbx hb1 hb2 h12_lt hd1_ge ht hp hmY
  · have hd1_lt : d₁ < 0 := by omega
    by_cases hrev : (mY : Int) + d₂ ≤ (mX : Int)
    · have hmin_rev : ∀ u : VSlot mX mY, pairAt X.reverse Y.reverse u = .star →
          dstar ≤ vslotDist2 mX mY u := by
        intro u hu
        cases u with
        | inl i =>
          have h := hmin (.inl ⟨mX - 1 - i.val, by omega⟩) hu
          dsimp [vslotDist2] at h ⊢
          rw [slotDist_reverse] at h
          exact h
        | inr j =>
          have h := hmin (.inr ⟨mY - 1 - j.val, by omega⟩) hu
          dsimp [vslotDist2] at h ⊢
          rw [slotDist_reverse] at h
          exact h
      exact xx_2cross_d1_nonneg hmin_rev h02 h01 (Ne.symm h12)
        (blocks1_reverse hbx) (blocksCross_reverse hb2) (blocksCross_reverse hb1)
        (by omega) (by omega) ht (by omega) hmY
    · have hwide : (mX : Int) < (mY : Int) + d₂ := by omega
      have hminX : ∀ u : Fin mX, X u = .star → dstar ≤ slotDist mX u :=
        fun u hu => hmin (.inl u) hu
      have hmX_ge : 2 * dstar + 1 ≤ mX := blocks1_min_len hbx hminX
      let p := (d₂ - d₁).toNat
      have hp_pos : 1 ≤ p := by dsimp [p]; omega
      have hp_le : p ≤ dstar := by dsimp [p]; omega
      have ht_pos : 0 < t := hbx.1
      have htp_lt : t + p < mX := by omega
      have ht_le_mX : t < mX := hbx.2.1
      let SX : Nat → Prop := fun i => ∃ (_ : i < t), X ⟨i, by omega⟩ = .col c₀
      have hSX_step : ∀ i : Nat, i < t → SX i → SX ((i + p) % t) := by
        intro i hit ⟨_, hXi⟩
        have hip_lt : i + p < mX := by omega
        have hyi_hi : (i : Int) - d₁ < (mY : Int) := by dsimp [p] at hip_lt ⊢; omega
        let yi := ((i : Int) - d₁).toNat
        have hyi_lt : yi < mY := by dsimp [yi]; omega
        have hYi_c0 : Y ⟨yi, hyi_lt⟩ = .col c₀ :=
          (blocksCross_other_col hb1 h01 (x := i) (by omega) (y := yi) hyi_lt
            (by dsimp [yi]; omega)).mp hXi
        have hXip_c0 : X ⟨i + p, hip_lt⟩ = .col c₀ :=
          (blocksCross_other_col hb2 h02 (x := i + p) hip_lt (y := yi) hyi_lt
            (by dsimp [p, yi]; omega)).mpr hYi_c0
        have hmod_lt : (i + p) % t < t := Nat.mod_lt _ ht_pos
        have hsc := (blocks1_star_or_col_mod hbx (i + p) hip_lt).mp (Or.inr hXip_c0)
        refine ⟨hmod_lt, ?_⟩
        rcases hsc with hst | hcol
        · have hbad := hminX ⟨(i + p) % t, by omega⟩ hst
          dsimp [slotDist] at hbad
          omega
        · exact hcol
      have hwalk : ∀ (k u : Nat) (hk : k = mX - 1 - u) (hu : u < mX),
          X ⟨u, hu⟩ = .star → False := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro u hk hu hu_st
          have hu_sd := hminX ⟨u, hu⟩ hu_st
          have hu_hi : u + p < mX := by
            dsimp [slotDist] at hu_sd
            omega
          have hyu_hi : (u : Int) - d₁ < (mY : Int) := by dsimp [p] at hu_hi ⊢; omega
          let yu := ((u : Int) - d₁).toNat
          have hyu_lt : yu < mY := by dsimp [yu]; omega
          have hyu_eq : (u : Int) - d₁ = (yu : Int) := by dsimp [yu]; omega
          have hSu : SX (u % t) := by
            have hmod_lt : u % t < t := Nat.mod_lt _ ht_pos
            have hsc := (blocks1_star_or_col_mod hbx u hu).mp (Or.inl hu_st)
            refine ⟨hmod_lt, ?_⟩
            rcases hsc with hst | hcol
            · have hbad := hminX ⟨u % t, by omega⟩ hst
              dsimp [slotDist] at hbad
              omega
            · exact hcol
          have hSup := hSX_step (u % t) (Nat.mod_lt u ht_pos) hSu
          have hmod_up : (u % t + p) % t = (u + p) % t := by rw [Nat.mod_add_mod]
          have hmod_up_lt : (u + p) % t < t := Nat.mod_lt _ ht_pos
          have hX_up_mod : X ⟨(u + p) % t, by omega⟩ = .col c₀ := by
            have hidx : (⟨(u + p) % t, by omega⟩ : Fin mX) =
                ⟨(u % t + p) % t, by have := Nat.mod_lt (u % t + p) ht_pos; omega⟩ :=
              Fin.ext (by dsimp; exact hmod_up.symm)
            rw [hidx]
            exact hSup.2
          have hX_up_sc := (blocks1_star_or_col_mod hbx (u + p) hu_hi).mpr (Or.inr hX_up_mod)
          have hYu_sc : Y ⟨yu, hyu_lt⟩ = .star ∨ Y ⟨yu, hyu_lt⟩ = .col c₁ := by
            rcases (hb1.1 u hu yu hyu_lt hyu_eq).2.2 with heq | ⟨_, hcol⟩ | ⟨hcol, _⟩
            · rw [hu_st] at heq; exact Or.inl heq.symm
            · exact Or.inr hcol
            · rw [hu_st] at hcol; exact absurd hcol sym_star_ne_col_up
          rcases hYu_sc with hy_st | hy_c1
          · have hX_up_2 : X ⟨u + p, hu_hi⟩ = .star ∨ X ⟨u + p, hu_hi⟩ = .col c₂ := by
              rcases (hb2.1 (u + p) hu_hi yu hyu_lt (by dsimp [p, yu]; omega)).2.2 with
                  heq | ⟨hst, _⟩ | ⟨hcol, _⟩
              · rw [hy_st] at heq; exact Or.inl heq
              · exact Or.inl hst
              · exact Or.inr hcol
            have hX_up_st : X ⟨u + p, hu_hi⟩ = .star := by
              rcases hX_up_2 with hst | hcol2
              · exact hst
              · rcases hX_up_sc with hst | hcol0
                · exact hst
                · exact absurd (sym_col_inj_up (hcol0.symm.trans hcol2)) h02
            exact ih (mX - 1 - (u + p)) (by omega) (u + p) rfl hu_hi hX_up_st
          · have hX_up_c1 : X ⟨u + p, hu_hi⟩ = .col c₁ := by
              rcases (hb2.1 (u + p) hu_hi yu hyu_lt (by dsimp [p, yu]; omega)).2.2 with
                  heq | ⟨_, hcol⟩ | ⟨_, hst⟩
              · exact heq.trans hy_c1
              · rw [hy_c1] at hcol; exact absurd (sym_col_inj_up hcol) h12
              · rw [hy_c1] at hst; exact absurd hst sym_col_ne_star_up
            rcases hX_up_sc with hst | hcol
            · rw [hX_up_c1] at hst; exact sym_col_ne_star_up hst
            · rw [hX_up_c1] at hcol; exact h01 (sym_col_inj_up hcol).symm
      rcases blocks1_exists_star hbx with ⟨u_fin, hu_st⟩
      exact hwalk (mX - 1 - u_fin.val) u_fin.val rfl u_fin.isLt hu_st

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

/-- **Square (`mX = mY`) Universal `3`-Cross Push Lemma**: unconditional on the middle shift `d2`. -/
theorem three_cross_push_square {m q dstar : Nat} {X Y : PWord m q}
    {c₁ c₂ c₃ : Fin q} {d₁ d₂ d₃ : Int}
    (hmin : ∀ u : VSlot m m, pairAt X Y u = .star → dstar ≤ vslotDist2 m m u)
    (h12_c : c₁ ≠ c₂) (h13_c : c₁ ≠ c₃) (h23_c : c₂ ≠ c₃)
    (hb1 : BlocksCross X Y c₁ d₁) (hb2 : BlocksCross X Y c₂ d₂) (hb3 : BlocksCross X Y c₃ d₃)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hp : d₂ - d₁ ≤ (dstar : Int)) (hr : d₃ - d₂ ≤ (dstar : Int)) : False := by
  refine three_cross_push_staggered hmin h12_c h13_c h23_c hb1 hb2 hb3 h12 h23 hp hr ?_
  rcases Int.le_total 0 d₂ with h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩

end WordOverlapProofs.Pair

