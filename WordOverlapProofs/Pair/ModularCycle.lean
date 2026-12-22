/-
  Purpose:
    Shared pigeonhole, modular-cycle, rotation, and contraction helpers for the
    one-sided equal-length blocked-colour bound (`1 ≤ d*`, `2*d* + 3 ≤ m`).

  Main exports:
    `Blocked4.blocks_of_mem`, `Distinct4.symMem_col_iff`, `pigeonhole_four_2_2`,
    `pigeonhole_four_1_1_2`, `pigeonhole_four_1_2_2`, `pure_rotation_hits_break`,
    `period_on_fin_eq_mod`, `cycle_eq_three_colors`, `contractX_ss`,
    `selfOverlap_V_min_exists`, `pairRel_eq_of_nonstar`, and
    `cross_neg_window_at_most_two`.

  Key idea:
    Finite case-splits classify four distinct blocked colours into bounded
    buckets, while pure-rotation and modular-descent lemmas force colour
    coincidences along periodic windows and overlap-induced cycles.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.NoWideCross

namespace WordOverlapProofs.Pair

/-! ### Part 1: Pigeonhole, Modular Cycle & Rotation Helpers -/

/-- Every colour listed in `D` is blocked under `Blocked4 X Y D`. -/
theorem Blocked4.blocks_of_mem {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {D : Distinct4 q} (hb : Blocked4 X Y D) {c : Fin q} (hc : D.mem c) : Blocks X Y c := by
  rcases hc with rfl | rfl | rfl | rfl
  · exact hb.hb0
  · exact hb.hb1
  · exact hb.hb2
  · exact hb.hb3

/-- Membership of a colour symbol `.col c` in `D` agrees with `D.mem c`. -/
theorem Distinct4.symMem_col_iff {q : Nat} {D : Distinct4 q} {c : Fin q} :
    D.symMem (.col c) ↔ D.mem c := by
  simp [Distinct4.symMem, Distinct4.mem]

/-- Splits four distinct colours across two predicates of size at most two into a `2 + 2` partition. -/
theorem pigeonhole_four_2_2 {q : Nat} {P₁ P₂ : Fin q → Prop} (D : Distinct4 q)
    (h1_le2 : ∀ a b c, P₁ a → P₁ b → P₁ c → a = b ∨ a = c ∨ b = c)
    (h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c)
    (hclass : ∀ c, D.mem c → P₁ c ∨ P₂ c) :
    ∃ a b c d : Fin q, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      P₁ a ∧ P₁ b ∧ P₂ c ∧ P₂ d := by
  have hc0 := hclass D.c₀ (Or.inl rfl)
  have hc1 := hclass D.c₁ (Or.inr (Or.inl rfl))
  have hc2 := hclass D.c₂ (Or.inr (Or.inr (Or.inl rfl)))
  have hc3 := hclass D.c₃ (Or.inr (Or.inr (Or.inr rfl)))
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;>
    rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3
  · rcases h1_le2 _ _ _ h0 h1 h2 with e | e | e <;> exact absurd e (by first | exact D.h01 | exact D.h02 | exact D.h12)
  · rcases h1_le2 _ _ _ h0 h1 h2 with e | e | e <;> exact absurd e (by first | exact D.h01 | exact D.h02 | exact D.h12)
  · rcases h1_le2 _ _ _ h0 h1 h3 with e | e | e <;> exact absurd e (by first | exact D.h01 | exact D.h03 | exact D.h13)
  · exact ⟨D.c₀, D.c₁, D.c₂, D.c₃, D.h01, D.h02, D.h03, D.h12, D.h13, D.h23, h0, h1, h2, h3⟩
  · rcases h1_le2 _ _ _ h0 h2 h3 with e | e | e <;> exact absurd e (by first | exact D.h02 | exact D.h03 | exact D.h23)
  · exact ⟨D.c₀, D.c₂, D.c₁, D.c₃, D.h02, D.h01, D.h03, D.h12.symm, D.h23, D.h13, h0, h2, h1, h3⟩
  · exact ⟨D.c₀, D.c₃, D.c₁, D.c₂, D.h03, D.h01, D.h02, D.h13.symm, D.h23.symm, D.h12, h0, h3, h1, h2⟩
  · rcases h2_le2 _ _ _ h1 h2 h3 with e | e | e <;> exact absurd e (by first | exact D.h12 | exact D.h13 | exact D.h23)
  · rcases h1_le2 _ _ _ h1 h2 h3 with e | e | e <;> exact absurd e (by first | exact D.h12 | exact D.h13 | exact D.h23)
  · exact ⟨D.c₁, D.c₂, D.c₀, D.c₃, D.h12, D.h01.symm, D.h13, D.h02.symm, D.h23, D.h03, h1, h2, h0, h3⟩
  · exact ⟨D.c₁, D.c₃, D.c₀, D.c₂, D.h13, D.h01.symm, D.h12, D.h03.symm, D.h23.symm, D.h02, h1, h3, h0, h2⟩
  · rcases h2_le2 _ _ _ h0 h2 h3 with e | e | e <;> exact absurd e (by first | exact D.h02 | exact D.h03 | exact D.h23)
  · exact ⟨D.c₂, D.c₃, D.c₀, D.c₁, D.h23, D.h02.symm, D.h12.symm, D.h03.symm, D.h13.symm, D.h01, h2, h3, h0, h1⟩
  · rcases h2_le2 _ _ _ h0 h1 h3 with e | e | e <;> exact absurd e (by first | exact D.h01 | exact D.h03 | exact D.h13)
  · rcases h2_le2 _ _ _ h0 h1 h2 with e | e | e <;> exact absurd e (by first | exact D.h01 | exact D.h02 | exact D.h12)
  · rcases h2_le2 _ _ _ h0 h1 h2 with e | e | e <;> exact absurd e (by first | exact D.h01 | exact D.h02 | exact D.h12)

private theorem pigeonhole_three_1_2 {α : Type} {P₁ P₂ : α → Prop} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1_le1 : ∀ a b, P₁ a → P₁ b → a = b)
    (h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c)
    (hx : P₁ x ∨ P₂ x) (hy : P₁ y ∨ P₂ y) (hz : P₁ z ∨ P₂ z) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P₁ a ∧ P₂ b ∧ P₂ c := by
  rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2 <;> rcases hz with hz1 | hz2
  · exact absurd (h1_le1 _ _ hx1 hy1) hxy
  · exact absurd (h1_le1 _ _ hx1 hy1) hxy
  · exact absurd (h1_le1 _ _ hx1 hz1) hxz
  · exact ⟨x, y, z, hxy, hxz, hyz, hx1, hy2, hz2⟩
  · exact absurd (h1_le1 _ _ hy1 hz1) hyz
  · exact ⟨y, x, z, hxy.symm, hyz, hxz, hy1, hx2, hz2⟩
  · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, hz1, hx2, hy2⟩
  · rcases h2_le2 _ _ _ hx2 hy2 hz2 with e | e | e <;> contradiction

/-- Extracts one `P₁` colour and two `P₂` colours from four distinct colours with size bounds `1, 1, 2`. -/
theorem pigeonhole_four_1_1_2 {q : Nat} {P₀ P₁ P₂ : Fin q → Prop} (D : Distinct4 q)
    (h0_le1 : ∀ a b, P₀ a → P₀ b → a = b)
    (h1_le1 : ∀ a b, P₁ a → P₁ b → a = b)
    (h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c)
    (hclass : ∀ c, D.mem c → P₀ c ∨ P₁ c ∨ P₂ c) :
    ∃ a b c : Fin q, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P₁ a ∧ P₂ b ∧ P₂ c := by
  have hc0 := hclass D.c₀ (Or.inl rfl)
  have hc1 := hclass D.c₁ (Or.inr (Or.inl rfl))
  have hc2 := hclass D.c₂ (Or.inr (Or.inr (Or.inl rfl)))
  have hc3 := hclass D.c₃ (Or.inr (Or.inr (Or.inr rfl)))
  rcases hc0 with h0 | h012
  · have hn1 : P₁ D.c₁ ∨ P₂ D.c₁ := by rcases hc1 with h | h; exact absurd (h0_le1 _ _ h0 h) D.h01; exact h
    have hn2 : P₁ D.c₂ ∨ P₂ D.c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h0 h) D.h02; exact h
    have hn3 : P₁ D.c₃ ∨ P₂ D.c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h0 h) D.h03; exact h
    exact pigeonhole_three_1_2 D.h12 D.h13 D.h23 h1_le1 h2_le2 hn1 hn2 hn3
  · rcases hc1 with h1 | h112
    · have hn2 : P₁ D.c₂ ∨ P₂ D.c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h1 h) D.h12; exact h
      have hn3 : P₁ D.c₃ ∨ P₂ D.c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h1 h) D.h13; exact h
      exact pigeonhole_three_1_2 D.h02 D.h03 D.h23 h1_le1 h2_le2 h012 hn2 hn3
    · rcases hc2 with h2 | h212
      · have hn3 : P₁ D.c₃ ∨ P₂ D.c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h2 h) D.h23; exact h
        exact pigeonhole_three_1_2 D.h01 D.h03 D.h13 h1_le1 h2_le2 h012 h112 hn3
      · rcases hc3 with h3 | h312
        · exact pigeonhole_three_1_2 D.h01 D.h02 D.h12 h1_le1 h2_le2 h012 h112 h212
        · exact pigeonhole_three_1_2 D.h01 D.h02 D.h12 h1_le1 h2_le2 h012 h112 h212

private theorem pigeonhole_three_two {α : Type} {P₀ P₁ P₂ : α → Prop} {a x y z : α}
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha0 : P₀ a) (hx : P₁ x ∨ P₂ x) (hy : P₁ y ∨ P₂ y) (hz : P₁ z ∨ P₂ z) :
    ∃ b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P₀ a ∧ ((P₁ b ∧ P₁ c) ∨ (P₂ b ∧ P₂ c)) := by
  rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2 <;> rcases hz with hz1 | hz2
  · exact ⟨x, y, hax, hay, hxy, ha0, Or.inl ⟨hx1, hy1⟩⟩
  · exact ⟨x, y, hax, hay, hxy, ha0, Or.inl ⟨hx1, hy1⟩⟩
  · exact ⟨x, z, hax, haz, hxz, ha0, Or.inl ⟨hx1, hz1⟩⟩
  · exact ⟨y, z, hay, haz, hyz, ha0, Or.inr ⟨hy2, hz2⟩⟩
  · exact ⟨y, z, hay, haz, hyz, ha0, Or.inl ⟨hy1, hz1⟩⟩
  · exact ⟨x, z, hax, haz, hxz, ha0, Or.inr ⟨hx2, hz2⟩⟩
  · exact ⟨x, y, hax, hay, hxy, ha0, Or.inr ⟨hx2, hy2⟩⟩
  · exact ⟨x, y, hax, hay, hxy, ha0, Or.inr ⟨hx2, hy2⟩⟩

/-- Classifies four distinct colours across `P₀` (size `≤ 1`) and `P₁, P₂` (each size `≤ 2`). -/
theorem pigeonhole_four_1_2_2 {q : Nat} {P₀ P₁ P₂ : Fin q → Prop} (D : Distinct4 q)
    (h0_le1 : ∀ a b, P₀ a → P₀ b → a = b)
    (h1_le2 : ∀ a b c, P₁ a → P₁ b → P₁ c → a = b ∨ a = c ∨ b = c)
    (h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c)
    (hclass : ∀ c, D.mem c → P₀ c ∨ P₁ c ∨ P₂ c) :
    (∃ a b c d : Fin q, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      P₁ a ∧ P₁ b ∧ P₂ c ∧ P₂ d) ∨
    (∃ a b c : Fin q, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P₀ a ∧ ((P₁ b ∧ P₁ c) ∨ (P₂ b ∧ P₂ c))) := by
  have hc0 := hclass D.c₀ (Or.inl rfl)
  have hc1 := hclass D.c₁ (Or.inr (Or.inl rfl))
  have hc2 := hclass D.c₂ (Or.inr (Or.inr (Or.inl rfl)))
  have hc3 := hclass D.c₃ (Or.inr (Or.inr (Or.inr rfl)))
  rcases hc0 with h0 | h012
  · have hn1 : P₁ D.c₁ ∨ P₂ D.c₁ := by rcases hc1 with h | h; exact absurd (h0_le1 _ _ h0 h) D.h01; exact h
    have hn2 : P₁ D.c₂ ∨ P₂ D.c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h0 h) D.h02; exact h
    have hn3 : P₁ D.c₃ ∨ P₂ D.c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h0 h) D.h03; exact h
    rcases pigeonhole_three_two D.h01 D.h02 D.h03 D.h12 D.h13 D.h23 h0 hn1 hn2 hn3 with ⟨b, c, hab, hac, hbc, ha0, hp⟩
    exact Or.inr ⟨D.c₀, b, c, hab, hac, hbc, ha0, hp⟩
  · rcases hc1 with h1 | h112
    · have hn2 : P₁ D.c₂ ∨ P₂ D.c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h1 h) D.h12; exact h
      have hn3 : P₁ D.c₃ ∨ P₂ D.c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h1 h) D.h13; exact h
      rcases pigeonhole_three_two D.h01.symm D.h12 D.h13 D.h02 D.h03 D.h23 h1 h012 hn2 hn3 with
        ⟨b, c, hab, hac, hbc, ha0, hp⟩
      exact Or.inr ⟨D.c₁, b, c, hab, hac, hbc, ha0, hp⟩
    · rcases hc2 with h2 | h212
      · have hn3 : P₁ D.c₃ ∨ P₂ D.c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h2 h) D.h23; exact h
        rcases pigeonhole_three_two D.h02.symm D.h12.symm D.h23 D.h01 D.h03 D.h13 h2 h012 h112 hn3 with
          ⟨b, c, hab, hac, hbc, ha0, hp⟩
        exact Or.inr ⟨D.c₂, b, c, hab, hac, hbc, ha0, hp⟩
      · rcases hc3 with h3 | h312
        · rcases pigeonhole_three_two D.h03.symm D.h13.symm D.h23.symm D.h01 D.h02 D.h12 h3 h012 h112 h212 with
            ⟨b, c, hab, hac, hbc, ha0, hp⟩
          exact Or.inr ⟨D.c₃, b, c, hab, hac, hbc, ha0, hp⟩
        · exact Or.inl (pigeonhole_four_2_2 D h1_le2 h2_le2 (by
            intro c hc; rcases hc with rfl | rfl | rfl | rfl
            · exact h012
            · exact h112
            · exact h212
            · exact h312))

private theorem mod_add_mod_l {a b n : Nat} : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod a b n, Nat.add_mod (a % n) b n, Nat.mod_mod]

private theorem per_eq_of_mod {α : Type} {m : Nat} (hm : 0 < m) {f : Int → α}
    (hper : ∀ x : Int, f (x + m) = f x) {x y : Int} (h : x % m = y % m) :
    f x = f y := by
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hnat : ∀ (a : Int) (k : Nat), f (a + (m : Int) * k) = f a := by
    intro a k; induction k with
    | zero => simp
    | succ k ih =>
      have : a + (m : Int) * ↑(k + 1) = (a + (m : Int) * k) + m := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one, Int.add_assoc]
      rw [this, hper, ih]
  have hneg : ∀ (a : Int) (k : Nat), f (a - (m : Int) * k) = f a := by
    intro a k; induction k with
    | zero => simp
    | succ k ih =>
      have : a - (m : Int) * ↑(k + 1) + m = a - (m : Int) * k := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
      rw [← hper (a - (m : Int) * ↑(k + 1)), this, ih]
  have hred : ∀ z : Int, f z = f (z % m) := fun z => by
    have hd : (m : Int) * (z / m) + z % m = z := Int.mul_ediv_add_emod z m
    cases hq : z / m with
    | ofNat k =>
      have hz : z = z % m + (m : Int) * k := by
        rw [hq] at hd; change (m : Int) * (k : Int) + z % m = z at hd; omega
      have hfm := hnat (z % m) k; rw [← hz] at hfm; exact hfm
    | negSucc k =>
      have hz : z = z % m - (m : Int) * ↑(k + 1) := by
        rw [hq] at hd
        have : (m : Int) * Int.negSucc k = -((m : Int) * ↑(k + 1)) := by
          rw [Int.negSucc_eq, Int.mul_neg, Int.natCast_add, Int.natCast_one]
        omega
      have hfm := hneg (z % m) (k + 1); rw [← hz] at hfm; exact hfm
  rw [hred x, hred y, h]

/-- Along a cycle of length `n` where every vertex except `z₀` equals its `+step (mod n)`
    successor, `f ((z₀ + step) % n) = f z₀`. -/
theorem pure_rotation_hits_break {n : Nat} {α : Type} (hn : 0 < n)
    (f : Fin n → α) (step z₀ : Nat) (hz₀ : z₀ < n)
    (hrot : ∀ z : Nat, (hz : z < n) → z ≠ z₀ →
      f ⟨z, hz⟩ = f ⟨(z + step) % n, Nat.mod_lt _ hn⟩) :
    f ⟨(z₀ + step) % n, Nat.mod_lt _ hn⟩ = f ⟨z₀, hz₀⟩ := by
  let val (k : Nat) : Nat := (z₀ + k * step) % n
  have hval_lt : ∀ k, val k < n := fun k => Nat.mod_lt _ hn
  have hval_step : ∀ k, (val k + step) % n = val (k + 1) := by
    intro k; dsimp [val]; rw [mod_add_mod_l]; congr 1; rw [Nat.succ_mul]; omega
  have hval_n : val n = z₀ := by
    dsimp [val]; rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hz₀
  have hex : ∃ k, 1 ≤ k ∧ val k = z₀ := ⟨n, hn, hval_n⟩
  rcases exists_min_nat hex with ⟨k₀, ⟨hk0_pos, hk0_eq⟩, hk0_min⟩
  have hwalk : ∀ j, 1 ≤ j → j ≤ k₀ → f ⟨val 1, hval_lt 1⟩ = f ⟨val j, hval_lt j⟩ := by
    intro j hj1; induction j with
    | zero => omega
    | succ j' ih =>
      intro hj_le
      by_cases hj0 : j' = 0
      · subst j'; rfl
      · have hne : val j' ≠ z₀ := fun heq => by have := hk0_min j' ⟨by omega, heq⟩; omega
        have hstep := hrot (val j') (hval_lt j') hne
        have hidx : (⟨(val j' + step) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨val (j' + 1), hval_lt (j' + 1)⟩ :=
          Fin.ext (hval_step j')
        rw [hidx] at hstep; exact (ih (by omega) (by omega)).trans hstep
  have hfin := hwalk k₀ hk0_pos (Nat.le_refl k₀)
  have h1 : (⟨val 1, hval_lt 1⟩ : Fin n) = ⟨(z₀ + step) % n, Nat.mod_lt _ hn⟩ :=
    Fin.ext (by dsimp [val]; rw [Nat.one_mul])
  have hk : (⟨val k₀, hval_lt k₀⟩ : Fin n) = ⟨z₀, hz₀⟩ := Fin.ext hk0_eq
  rw [h1, hk] at hfin; exact hfin

private theorem per_rot_hits_break {n : Nat} {α : Type} (hn : 0 < n)
    (f : Int → α) (hper : ∀ x : Int, f (x + n) = f x) (step z₀ : Int)
    (hrot : ∀ z : Int, z % n ≠ z₀ % n → f z = f (z + step)) :
    f (z₀ + step) = f z₀ := by
  have hm_pos : (0 : Int) < n := by omega
  let g : Fin n → α := fun k => f k.val
  let s' := (step % n).toNat
  let z' := (z₀ % n).toNat
  have hz' : z' < n := by have := Int.emod_lt_of_pos z₀ hm_pos; have := Int.emod_nonneg z₀ (by omega : (n : Int) ≠ 0); dsimp [z']; omega
  have hs'_eq : (s' : Int) = step % n := Int.toNat_of_nonneg (Int.emod_nonneg step (by omega))
  have hz'_eq : (z' : Int) = z₀ % n := Int.toNat_of_nonneg (Int.emod_nonneg z₀ (by omega))
  have hrot_g : ∀ z : Nat, (hz : z < n) → z ≠ z' →
      g ⟨z, hz⟩ = g ⟨(z + s') % n, Nat.mod_lt _ hn⟩ := by
    intro z hz hne
    have hmod_ne : (z : Int) % n ≠ z₀ % n := fun heq => hne (by
      have := Int.emod_eq_of_lt (by omega : (0 : Int) ≤ z) (by omega : (z : Int) < n)
      omega)
    have hstep := hrot z hmod_ne
    have harg : (((z + s') % n : Nat) : Int) % n = ((z : Int) + step) % n := by
      have h1 : (((z + s') % n : Nat) : Int) = ((z : Int) + s') % n := by
        rw [Int.natCast_emod, Int.natCast_add]
      rw [h1, Int.emod_emod, hs'_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    exact hstep.trans (per_eq_of_mod hn hper harg.symm)
  have hpr := pure_rotation_hits_break hn g s' z' hz' hrot_g
  have hlhs : g ⟨(z' + s') % n, Nat.mod_lt _ hn⟩ = f (z₀ + step) := by
    apply per_eq_of_mod hn hper
    have h1 : (((z' + s') % n : Nat) : Int) = ((z' : Int) + s') % n := by
      rw [Int.natCast_emod, Int.natCast_add]
    rw [h1, Int.emod_emod, hz'_eq, hs'_eq, ← Int.add_emod]
  have hrhs : g ⟨z', hz'⟩ = f z₀ := by
    apply per_eq_of_mod hn hper; rw [hz'_eq, Int.emod_emod]
  rw [hlhs, hrhs] at hpr; exact hpr

/-- Reduces every index of a length-`n` sequence with period `p ≤ n` modulo `p`. -/
theorem period_on_fin_eq_mod {n p : Nat} {α : Type} (hp : 0 < p) (hpn : p ≤ n)
    (W : Fin n → α)
    (hfm : ∀ k : Nat, (hk : k + p < n) → W ⟨k, by omega⟩ = W ⟨k + p, hk⟩) :
    ∀ (k : Nat) (hk : k < n), W ⟨k, hk⟩ = W ⟨k % p, by have := Nat.mod_lt k hp; omega⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hlt : k < p
    · have hidx : (⟨k % p, by have := Nat.mod_lt k hp; omega⟩ : Fin n) = ⟨k, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hidx]
    · have hstep := hfm (k - p) (by omega)
      have hidx1 : (⟨k - p + p, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hstep
      have hih := ih (k - p) (by omega) (by omega)
      have hmod : (k - p) % p = k % p := by
        have h := Nat.add_mod_right (k - p) p
        rw [show k - p + p = k by omega] at h; exact h.symm
      have hidx2 : (⟨(k - p) % p, by have := Nat.mod_lt (k - p) hp; omega⟩ : Fin n) =
          ⟨k % p, by have := Nat.mod_lt k hp; omega⟩ := Fin.ext hmod
      rw [hidx2] at hih; exact hstep.symm.trans hih

private theorem per_interval_eq_mod {α : Type} {u r : Nat} (hu : 0 < u) (base : Int) (h : Int → α)
    (hfm : ∀ k : Nat, k + u < r → h (base + k) = h (base + (k + u : Nat))) :
    ∀ k : Nat, k < r → h (base + k) = h (base + ((k : Int) % u)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hlt : k < u
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · have hstep := hfm (k - u) (by omega)
      have hidx : (k - u + u : Nat) = k := by omega
      rw [hidx] at hstep
      have hih := ih (k - u) (by omega) (by omega)
      have hmod : ((k - u : Nat) : Int) % u = (k : Int) % u := by
        have : (k : Int) = ((k - u : Nat) : Int) + u := by omega
        rw [this, Int.add_emod_right]
      rw [hmod] at hih; exact hstep.symm.trans hih

private theorem period_on_pos_eq_mod {s a : Nat} {α : Type} (ha : a + 2 ≤ s)
    (h : Fin s → α)
    (h2 : ∀ k : Nat, (hk1 : 1 ≤ k) → (hka : k ≤ a) → h ⟨k, by omega⟩ = h ⟨k + (s - 1 - a), by omega⟩) :
    ∀ (x y : Nat), 1 ≤ x → (hx : x < s) → 1 ≤ y → (hy : y < s) →
      x % (s - 1 - a) = y % (s - 1 - a) → h ⟨x, hx⟩ = h ⟨y, hy⟩ := by
  let r := s - 1 - a
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hred : ∀ (x : Nat) (hx1 : 1 ≤ x) (hx : x < s),
      h ⟨x, hx⟩ = h ⟨1 + (x - 1) % r, by have := Nat.mod_lt (x - 1) hr; omega⟩ := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx1 hx
      by_cases hxr : x ≤ r
      · have hidx : (⟨1 + (x - 1) % r, by have := Nat.mod_lt (x - 1) hr; omega⟩ : Fin s) = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [hidx]
      · have hstep := h2 (x - r) (by omega) (by dsimp [r] at *; omega)
        have hidx1 : (⟨x - r + (s - 1 - a), by omega⟩ : Fin s) = ⟨x, hx⟩ :=
          Fin.ext (by dsimp [r] at *; omega)
        rw [hidx1] at hstep
        have hih := ih (x - r) (by omega) (by omega) (by omega)
        have hmod : (x - r - 1) % r = (x - 1) % r := by
          have h1 := Nat.add_mod_right (x - r - 1) r
          rw [show x - r - 1 + r = x - 1 by omega] at h1; exact h1.symm
        have hidx2 : (⟨1 + (x - r - 1) % r, by have := Nat.mod_lt (x - r - 1) hr; omega⟩ : Fin s) =
            ⟨1 + (x - 1) % r, by have := Nat.mod_lt (x - 1) hr; omega⟩ :=
          Fin.ext (by dsimp; exact congrArg (1 + ·) hmod)
        rw [hidx2] at hih; exact hstep.symm.trans hih
  intro x y hx1 hx hy1 hy hmod
  have hxy_sub : (x - 1) % r = (y - 1) % r := by
    have h1 : (x - 1) % r = (x + (r - 1)) % r := by
      have := Nat.add_mod_right (x - 1) r
      rw [show x - 1 + r = x + (r - 1) by omega] at this; exact this.symm
    have h2' : (y - 1) % r = (y + (r - 1)) % r := by
      have := Nat.add_mod_right (y - 1) r
      rw [show y - 1 + r = y + (r - 1) by omega] at this; exact this.symm
    rw [h1, h2', Nat.add_mod, hmod, ← Nat.add_mod]
  rw [hred x hx1 hx, hred y hy1 hy]
  congr 1; exact Fin.ext (by dsimp; exact congrArg (1 + ·) hxy_sub)

/-- Setup identities for the main case `1 ≤ u < s - 1 - a` of `H_cycle_int`. -/
private theorem H_cycle_int_setup {s a u : Nat} {α : Type}
    (hs : 2 ≤ s) (ha : a + 2 ≤ s) (hu_pos : 1 ≤ u) (hu_lt_r : u < s - 1 - a)
    (h : Int → α) (hper : ∀ x : Int, h (x + s) = h x)
    (h1 : ∀ k : Nat, a + 1 ≤ k → k < s → h k = h ((k : Int) + u))
    (h2 : ∀ k : Nat, 1 ≤ k → k ≤ a → h k = h ((k : Int) + ↑(s - 1 - a))) :
    let r := s - 1 - a
    let f : Int → α := fun z => h ((a + 1 : Nat) + z % u)
    let q := (a + 1) % r
    h 0 = f r ∧
    h ((u : Int) + a + 1) = f 0 ∧
    (∀ y : Nat, 1 ≤ y → y < u → h y = f ((y : Int) + r)) ∧
    (∀ x : Nat, 1 ≤ x → x < r → h x = f (((x : Int) + r - q) % r)) := by
  intro r f q
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hmod_h : ∀ {x y : Int}, x % s = y % s → h x = h y :=
    fun hxy => per_eq_of_mod (by omega) hper hxy
  have hpos_mod : ∀ (x y : Nat), 1 ≤ x → x < s → 1 ≤ y → y < s →
      x % r = y % r → h x = h y := by
    intro x y hx1 hx hy1 hy hxy
    let hF : Fin s → α := fun k => h k.val
    exact period_on_pos_eq_mod ha hF (fun k hk1 hka => by
      dsimp [hF]; simpa using h2 k hk1 hka) x y hx1 hx hy1 hy hxy
  have hper_f : ∀ z : Int, f (z + u) = f z := fun z => by
    dsimp [f]; rw [Int.add_emod_right]
  have hmod_f : ∀ {x y : Int}, x % u = y % u → f x = f y :=
    fun hxy => per_eq_of_mod hu_pos hper_f hxy
  have hf_eq : ∀ k : Nat, k < r → h ((a + 1 : Nat) + k) = f k :=
    per_interval_eq_mod hu_pos (a + 1 : Nat) h (fun k hk => by
      have hstep := h1 (a + 1 + k) (by omega) (by dsimp [r] at *; omega)
      have h1' : (((a + 1 + k : Nat) : Int)) = ((a + 1 : Nat) : Int) + k := by omega
      have h2' : (((a + 1 + k : Nat) : Int) + u) = ((a + 1 : Nat) : Int) + ((k + u : Nat) : Int) := by omega
      rw [← h1', ← h2']; exact hstep)
  have hh0_eq : h 0 = f r := by
    have h1s := h1 (s - u) (by dsimp [r] at *; omega) (by omega)
    have hlhs : h 0 = h (s - u : Nat) :=
      (h1s.trans (hmod_h (by have : ((s - u : Nat) : Int) + u = s := by omega
                             rw [this, Int.emod_self, Int.zero_emod]))).symm
    have hmid : h (s - u : Nat) = f (r - u : Nat) := by
      have hadd : ((s - u : Nat) : Int) = ((a + 1 : Nat) : Int) + ((r - u : Nat) : Int) := by dsimp [r] at *; omega
      rw [hadd]; exact hf_eq (r - u) (by omega)
    have hrf : f (r - u : Nat) = f r := hmod_f (by
      have : (r : Int) = ((r - u : Nat) : Int) + u := by omega
      rw [this, Int.add_emod_right])
    exact hlhs.trans (hmid.trans hrf)
  have hhcP_eq : h ((u : Int) + a + 1) = f 0 := by
    have hadd : ((u : Int) + a + 1) = ((a + 1 : Nat) : Int) + u := by omega
    rw [hadd, hf_eq u hu_lt_r]
    exact hmod_f (by rw [Int.emod_self, Int.zero_emod])
  have hhy_rot : ∀ y : Nat, 1 ≤ y → y < u → h y = f ((y : Int) + r) := by
    intro y hy1 hyu
    have h1y := h1 (s - u + y) (by dsimp [r] at *; omega) (by omega)
    have hlhs : h y = h (s - u + y : Nat) :=
      (h1y.trans (hmod_h (by have : ((s - u + y : Nat) : Int) + u = (y : Int) + s := by omega
                             rw [this, Int.add_emod_right]))).symm
    have hmid : h (s - u + y : Nat) = f (r - u + y : Nat) := by
      have hadd : ((s - u + y : Nat) : Int) = ((a + 1 : Nat) : Int) + (r - u + y : Nat) := by dsimp [r] at *; omega
      rw [hadd]; exact hf_eq (r - u + y) (by omega)
    have hrf : f ((r - u + y : Nat) : Int) = f ((y : Int) + r) := hmod_f (by
      have : (y : Int) + r = ((r - u + y : Nat) : Int) + u := by omega
      rw [this, Int.add_emod_right])
    exact hlhs.trans (hmid.trans hrf)
  have hh_pos_f : ∀ x : Nat, 1 ≤ x → x < r → h x = f (((x : Int) + r - q) % r) := by
    intro x hx1 hxr
    let t0 := (((x : Int) + r - q) % r).toNat
    have ht0_lt : t0 < r := by
      have h1' := Int.emod_lt_of_pos ((x : Int) + r - q) (by omega : (0 : Int) < r)
      have h2' := Int.emod_nonneg ((x : Int) + r - q) (by omega : (r : Int) ≠ 0)
      dsimp [t0]; omega
    have ht0_eq : (t0 : Int) = ((x : Int) + r - q) % r :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hxm : x % r = (a + 1 + t0) % r := by
      have h1' : ((a + 1 + t0 : Nat) : Int) % r = (x : Int) % r := by
        have h2' : ((a + 1 + t0 : Nat) : Int) = (a + 1 : Nat) + ((x : Int) + r - q) % r := by omega
        rw [h2', Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have h3' : ((a + 1 : Nat) : Int) + ((x : Int) + r - q) =
            ((x : Int) + r) + (((a + 1 : Nat) : Int) - q) := by omega
        have h4' : (((a + 1 : Nat) : Int) - q) % r = 0 := by
          have hdiv : ((a + 1 : Nat) : Int) = (r : Int) * ↑((a + 1) / r) + q := by
            have h := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod (a + 1) r)
            rw [Int.natCast_add, Int.natCast_mul] at h; dsimp [q]; exact h.symm
          rw [show ((a + 1 : Nat) : Int) - q = (r : Int) * ↑((a + 1) / r) by omega, Int.mul_emod_right]
        rw [h3', Int.add_emod, h4', Int.add_zero, Int.emod_emod, Int.add_emod_right]
      omega
    have hpos := hpos_mod x (a + 1 + t0) hx1 (by dsimp [r] at *; omega) (by omega) (by dsimp [r] at *; omega) hxm
    have hadd : ((a + 1 + t0 : Nat) : Int) = ((a + 1 : Nat) : Int) + t0 := by omega
    rw [hpos, hadd, hf_eq t0 ht0_lt, ht0_eq]
  exact ⟨hh0_eq, hhcP_eq, hhy_rot, hh_pos_f⟩

/-- Pure-rotation subcase `u < q < r` of `H_cycle_int`, yielding `h 0 = h u`. -/
private theorem H_cycle_int_rot_case {u r q : Nat} {α : Type}
    (hu_pos : 1 ≤ u) (hu_lt_r : u < r) (huq : u < q) (hq_lt : q < r)
    (h : Int → α) (f : Int → α) (hper_f : ∀ z : Int, f (z + u) = f z)
    (hh0_eq : h 0 = f r)
    (hhy_rot : ∀ y : Nat, 1 ≤ y → y < u → h y = f ((y : Int) + r))
    (hh_pos_f : ∀ x : Nat, 1 ≤ x → x < r → h x = f (((x : Int) + r - q) % r)) :
    h 0 = h u := by
  have hmod_f : ∀ {x y : Int}, x % u = y % u → f x = f y :=
    fun hxy => per_eq_of_mod hu_pos hper_f hxy
  have hrot_f : ∀ z : Int, z % u ≠ (r : Int) % u → f z = f (z - q) := by
    intro z hne
    let y := ((z - r) % u).toNat
    have hy_eq : (y : Int) = (z - r) % u := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hy_lt : y < u := by
      have := Int.emod_lt_of_pos (z - r) (by omega : (0 : Int) < u); omega
    have hy1 : 1 ≤ y := Classical.byContradiction fun h0 => by
      have hy0 : (z - r) % u = 0 := by omega
      have : z % u = (r : Int) % u := by
        have hd := Int.mul_ediv_add_emod (z - r) u
        rw [hy0, Int.add_zero] at hd
        have hz : z = (r : Int) + (u : Int) * ((z - r) / u) := by omega
        rw [hz, Int.add_mul_emod_self_left]
      exact hne this
    have hf1 : f z = f ((y : Int) + r) :=
      hmod_f (by rw [hy_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod,
                     show z - r + r = z by omega])
    have hf2 : f ((y : Int) + r) = f ((y : Int) + r - q) := by
      rw [← hhy_rot y hy1 hy_lt, hh_pos_f y hy1 (by omega)]
      rw [Int.emod_eq_of_lt (a := (y : Int) + r - q) (b := r) (by omega) (by omega)]
    have hf3 : f ((y : Int) + r - q) = f (z - q) :=
      hmod_f (by rw [hy_eq]
                 have : ((z - r) % u + r - q) % u = (((z - r) % u) + ((r : Int) - q)) % u := by congr 1; omega
                 rw [this, Int.add_emod, Int.emod_emod, ← Int.add_emod]
                 congr 1; omega)
    exact hf1.trans (hf2.trans hf3)
  have hpr := per_rot_hits_break hu_pos f hper_f (-(q : Int)) r (fun z hz => by
    simpa [Int.sub_eq_add_neg] using hrot_f z hz)
  rw [hh0_eq, hh_pos_f u hu_pos hu_lt_r, Int.emod_eq_of_lt (by omega) (by omega)]
  have hf_eq' : f ((u : Int) + r - q) = f ((r : Int) + -(q : Int)) :=
    hmod_f (by rw [show (u : Int) + r - q = ((r : Int) + -(q : Int)) + u by omega, Int.add_emod_right])
  rw [hf_eq', hpr]

/-- Descent step `1 ≤ q < u < r` of `H_cycle_int`, shrinking the cycle length from `s` to `u`. -/
private theorem H_cycle_int_descent_step {a u r q : Nat} {α : Type}
    (hu_pos : 1 ≤ u) (hu_lt_r : u < r) (hq_pos : 1 ≤ q) (hq_lt_u : q < u)
    (h : Int → α) (f : Int → α) (hper_f : ∀ z : Int, f (z + u) = f z)
    (hh0_eq : h 0 = f r) (hhcP_eq : h ((u : Int) + a + 1) = f 0)
    (hhy_rot : ∀ y : Nat, 1 ≤ y → y < u → h y = f ((y : Int) + r))
    (hh_pos_f : ∀ x : Nat, 1 ≤ x → x < r → h x = f (((x : Int) + r - q) % r)) :
    ∃ (H : Int → α) (a' u' : Nat), a' + 2 ≤ u ∧ u' < u ∧
      (∀ x : Int, H (x + u) = H x) ∧
      (∀ k : Nat, a' + 1 ≤ k → k < u → H k = H ((k : Int) + u')) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ a' → H k = H ((k : Int) + ↑(u - 1 - a'))) ∧
      H 0 = h 0 ∧ H u' = h u ∧ H ((u' : Int) + a' + 1) = h ((u : Int) + a + 1) := by
  have hmod_f : ∀ {x y : Int}, x % u = y % u → f x = f y :=
    fun hxy => per_eq_of_mod hu_pos hper_f hxy
  let H : Int → α := fun k => f (k + r)
  have hper_H : ∀ k : Int, H (k + u) = H k := fun k => by
    dsimp [H]; rw [show k + u + r = (k + r) + u by omega, hper_f]
  let a' := q - 1
  let u' := (2 * u - q - r % u) % u
  have hsum_u' : ((u' : Int) + q + r) % u = 0 := by
    have : (u' : Int) = ((2 * u - q - r % u : Nat) : Int) % u := Int.natCast_emod _ _
    rw [show (u' : Int) + q + r = (u' : Int) + ((q : Int) + r) by omega,
        this, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hrm : (r : Int) = ↑(r % u) + (u : Int) * ↑(r / u) := by
      have h := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod r u)
      rw [Int.natCast_add, Int.natCast_mul] at h; omega
    have hadd : ((2 * u - q - r % u : Nat) : Int) + ((q : Int) + r) =
        (u : Int) * ↑(2 + r / u) := by
      rw [Int.natCast_add, Int.mul_add]; have := Nat.mod_lt r hu_pos; omega
    rw [hadd, Int.mul_emod_right]
  have hH1 : ∀ k : Nat, a' + 1 ≤ k → k < u → H k = H ((k : Int) + u') := by
    intro k hk1 hku
    dsimp [H]
    rw [← hhy_rot k (by omega) hku, hh_pos_f k (by omega) (by omega)]
    apply hmod_f
    have hkq : ((k : Int) + r - q) % r = (k : Int) - q := by
      rw [show (k : Int) + r - q = ((k : Int) - q) + r by omega, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hkq]
    have : (k : Int) + u' + r = ((k : Int) - q) + ((u' : Int) + q + r) := by omega
    rw [this, Int.add_emod, hsum_u', Int.add_zero, Int.emod_emod]
  have hH2 : ∀ k : Nat, 1 ≤ k → k ≤ a' → H k = H ((k : Int) + ↑(u - 1 - a')) := by
    intro k hk1 hka
    dsimp [H]
    rw [← hhy_rot k hk1 (by omega), hh_pos_f k hk1 (by omega)]
    apply hmod_f
    rw [Int.emod_eq_of_lt (a := (k : Int) + r - q) (b := r) (by omega) (by omega)]
    have : (k : Int) + ↑(u - 1 - a') + r = ((k : Int) + r - q) + u := by omega
    rw [this, Int.add_emod_right]
  have hH0 : H 0 = h 0 := by dsimp [H]; rw [Int.zero_add, hh0_eq]
  have hHu : H u' = h u := by
    dsimp [H]
    rw [hh_pos_f u hu_pos hu_lt_r]
    apply hmod_f
    have h1' : ((u : Int) + r - q) % r = (u : Int) - q := by
      rw [show (u : Int) + r - q = ((u : Int) - q) + r by omega, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1']
    have h3' : (((u' : Int) + r) - ((u : Int) - q)) % u = 0 := by
      have : ((u' : Int) + r) - ((u : Int) - q) = ((u' : Int) + q + r) - u := by omega
      rw [this, Int.sub_emod, hsum_u', Int.emod_self, Int.sub_zero, Int.zero_emod]
    have hd := Int.mul_ediv_add_emod (((u' : Int) + r) - ((u : Int) - q)) u
    rw [h3', Int.add_zero] at hd
    have : (u' : Int) + r = ((u : Int) - q) + (u : Int) * ((((u' : Int) + r) - ((u : Int) - q)) / u) := by omega
    rw [this, Int.add_mul_emod_self_left]
  have hHcP : H ((u' : Int) + a' + 1) = h ((u : Int) + a + 1) := by
    dsimp [H]; rw [hhcP_eq]; apply hmod_f
    rw [show (u' : Int) + a' + 1 + r = (u' : Int) + q + r by omega, hsum_u', Int.zero_emod]
  exact ⟨H, a', u', by omega, Nat.mod_lt _ hu_pos, hper_H, hH1, hH2, hH0, hHu, hHcP⟩

private theorem H_cycle_int :
    ∀ (s : Nat) {α : Type} (_hs : 2 ≤ s) (a u : Nat) (_ha : a + 2 ≤ s) (_hu : u < s)
      (h : Int → α),
      (∀ x : Int, h (x + s) = h x) →
      (∀ k : Nat, a + 1 ≤ k → k < s → h k = h ((k : Int) + u)) →
      (∀ k : Nat, 1 ≤ k → k ≤ a → h k = h ((k : Int) + ↑(s - 1 - a))) →
      h 0 = h u ∨ h 0 = h ((u : Int) + a + 1) ∨ h u = h ((u : Int) + a + 1) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro α hs a u ha hu h hper h1 h2
    have hmod_h : ∀ {x y : Int}, x % s = y % s → h x = h y :=
      fun hxy => per_eq_of_mod (by omega) hper hxy
    let r := s - 1 - a
    have hr : 1 ≤ r := by dsimp [r]; omega
    by_cases hu0 : u = 0
    · subst u; exact Or.inl rfl
    · by_cases hur : u = r
      · right; left
        exact hmod_h (by have : (u : Int) + a + 1 = s := by dsimp [r] at hur; omega
                         rw [this, Int.emod_self, Int.zero_emod])
      · by_cases hru : r < u
        · right; right
          have hstep := h2 (u - r) (by omega) (by dsimp [r] at *; omega)
          have hlhs : h ((u : Int) + a + 1) = h (u - r : Nat) :=
            hmod_h (by have : (u : Int) + a + 1 = ((u - r : Nat) : Int) + s := by dsimp [r] at *; omega
                       rw [this, Int.add_emod_right])
          have hrhs : h u = h (((u - r : Nat) : Int) + ↑(s - 1 - a)) :=
            congrArg h (by dsimp [r] at *; omega)
          rw [hlhs, hrhs]; exact hstep.symm
        · have hu_pos : 1 ≤ u := by omega
          have hu_lt_r : u < r := by omega
          let f : Int → α := fun z => h ((a + 1 : Nat) + z % u)
          have hper_f : ∀ z : Int, f (z + u) = f z := fun z => by
            dsimp [f]; rw [Int.add_emod_right]
          have hmod_f : ∀ {x y : Int}, x % u = y % u → f x = f y :=
            fun hxy => per_eq_of_mod hu_pos hper_f hxy
          let q := (a + 1) % r
          have hq_lt : q < r := Nat.mod_lt _ hr
          rcases H_cycle_int_setup hs ha hu_pos hu_lt_r h hper h1 h2 with
            ⟨hh0_eq, hhcP_eq, hhy_rot, hh_pos_f⟩
          change h 0 = f r at hh0_eq
          change h ((u : Int) + a + 1) = f 0 at hhcP_eq
          change ∀ y : Nat, 1 ≤ y → y < u → h y = f ((y : Int) + r) at hhy_rot
          change ∀ x : Nat, 1 ≤ x → x < r → h x = f (((x : Int) + r - q) % r) at hh_pos_f
          by_cases hq0 : q = 0
          · right; right
            rw [hh_pos_f u hu_pos hu_lt_r, hhcP_eq]; apply hmod_f
            rw [hq0, show (u : Int) + r - (0 : Nat) = (u : Int) + r by omega, Int.add_emod_right,
                Int.emod_eq_of_lt (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < r),
                Int.emod_self, Int.zero_emod]
          · by_cases hqu : q = u
            · right; right
              rw [hh_pos_f u hu_pos hu_lt_r, hhcP_eq]; apply hmod_f
              rw [hqu, show (u : Int) + r - u = r by omega, Int.emod_self]
            · by_cases huq : u < q
              · exact Or.inl (H_cycle_int_rot_case hu_pos hu_lt_r huq hq_lt h f hper_f
                  hh0_eq hhy_rot hh_pos_f)
              · rcases H_cycle_int_descent_step hu_pos hu_lt_r (by omega) (by omega) h f hper_f
                    hh0_eq hhcP_eq hhy_rot hh_pos_f with
                  ⟨H, a', u', ha', hu', hper_H, hH1, hH2, hH0, hHu, hHcP⟩
                have hrec := ih u (by omega) (by omega) a' u' ha' hu' H hper_H hH1 hH2
                rwa [hH0, hHu, hHcP] at hrec

/-- Inductive modular relation `H(s, a, u)`: if `h : Fin s → α` has `h(k) = h((k + u) % s)`
    for `k ∈ [a + 1, s - 1]` and `h(k) = h(k + s - 1 - a)` for `k ∈ [1, a]` (`a + 2 ≤ s`),
    then two of `h(0)`, `h(u)`, `h((u + a + 1) % s)` coincide. -/
private theorem H_cycle_three_colors :
    ∀ (s : Nat) {α : Type} (hs : 2 ≤ s) (a u : Nat) (ha : a + 2 ≤ s) (hu : u < s)
      (h : Fin s → α),
      (∀ k : Nat, a + 1 ≤ k → (hk : k < s) →
        h ⟨k, hk⟩ = h ⟨(k + u) % s, Nat.mod_lt _ (by omega)⟩) →
      (∀ k : Nat, (hk1 : 1 ≤ k) → (hka : k ≤ a) →
        h ⟨k, by omega⟩ = h ⟨k + (s - 1 - a), by omega⟩) →
      h ⟨0, by omega⟩ = h ⟨u, hu⟩ ∨
      h ⟨0, by omega⟩ = h ⟨(u + a + 1) % s, Nat.mod_lt _ (by omega)⟩ ∨
      h ⟨u, hu⟩ = h ⟨(u + a + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
  intro s α hs a u ha hu h h1 h2
  let hZ : Int → α := fun x => h ⟨(x % s).toNat, by
    have := Int.emod_lt_of_pos x (by omega : (0 : Int) < s)
    have := Int.emod_nonneg x (by omega : (s : Int) ≠ 0); omega⟩
  have hZ_nat : ∀ (x : Nat) (hx : x < s), hZ x = h ⟨x, hx⟩ := fun x hx => by
    dsimp [hZ]; congr 1; apply Fin.ext; dsimp only
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  have hZ_mod : ∀ (x : Nat), hZ x = h ⟨x % s, Nat.mod_lt _ (by omega)⟩ := fun x => by
    dsimp [hZ]; congr 1
  have hres := H_cycle_int s hs a u ha hu hZ
    (fun x => by dsimp [hZ]; congr 1; apply Fin.ext; dsimp; rw [Int.add_emod_right])
    (fun k hk1 hks => by
      rw [hZ_nat k hks, show (k : Int) + u = (k + u : Nat) by omega, hZ_mod]; exact h1 k hk1 hks)
    (fun k hk1 hka => by
      rw [hZ_nat k (by omega), show (k : Int) + ↑(s - 1 - a) = ↑(k + (s - 1 - a)) by omega, hZ_nat _ (by omega)]
      exact h2 k hk1 hka)
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, hZ_nat 0 (by omega), hZ_nat u hu,
      show (u : Int) + a + 1 = (u + a + 1 : Nat) by omega, hZ_mod] at hres
  exact hres

/-- Helper for the `t ≤ a` case of `cycle_eq_three_colors`. -/
private theorem cycle_eq_ge_case {pV t : Nat} {α : Type}
    (ht1 : 1 ≤ t) (htp : t < pV) {a : Nat} (ha : a < pV) (ha_ge_t : t ≤ a)
    (v : Fin pV → α) (vZ P : Int → α)
    (hvZ_nat : ∀ (x : Nat) (hx : x < pV), vZ x = v ⟨x, hx⟩)
    (hmod_v : ∀ {x y : Int}, x % pV = y % pV → vZ x = vZ y)
    (hper_P : ∀ x : Int, P (x + t) = P x)
    (hW_mod : ∀ k : Nat, k < pV → vZ ((a : Int) + k) = P k)
    (hc1 : v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ = P pV)
    (hv_j : ∀ (j : Nat) (hj : j + 1 < t), v ⟨j, by omega⟩ = P ((pV : Int) + 1 + j)) :
    v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ = v ⟨t - 1, by omega⟩ := by
  have hmod_P : ∀ {x y : Int}, x % t = y % t → P x = P y :=
    fun hxy => per_eq_of_mod ht1 hper_P hxy
  have hv_all_j : ∀ (j : Nat) (hj : j < t), v ⟨j, by omega⟩ = P ((pV : Int) - a + j) := by
    intro j hj
    have h1 : v ⟨j, by omega⟩ = vZ ((a : Int) + ((pV - a + j : Nat) : Int)) := by
      rw [← hvZ_nat j (by omega)]
      exact hmod_v (by rw [show (a : Int) + ((pV - a + j : Nat) : Int) = (j : Int) + pV by omega, Int.add_emod_right])
    exact h1.trans ((hW_mod (pV - a + j) (by omega)).trans (hmod_P (by congr 1; omega)))
  have hrot : ∀ z : Int, z % t ≠ (pV : Int) % t → P z = P (z + -((a : Int) + 1)) := by
    intro z hne
    let j := ((z - ((pV : Int) + 1)) % t).toNat
    have hj_eq : (j : Int) = (z - ((pV : Int) + 1)) % t := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hj_lt : j < t := by have := Int.emod_lt_of_pos (z - ((pV : Int) + 1)) (by omega : (0 : Int) < t); omega
    have hj1 : j + 1 < t := Classical.byContradiction fun hge => by
      have hje : j = t - 1 := by omega
      have h0 : (z - ((pV : Int) + 1)) % t = ((t - 1 : Nat) : Int) := by rw [← hj_eq, hje]
      have hd := Int.mul_ediv_add_emod (z - ((pV : Int) + 1)) t
      rw [h0] at hd
      have hz : z = (pV : Int) + (t : Int) * (1 + (z - ((pV : Int) + 1)) / t) := by
        rw [Int.mul_add, Int.mul_one]; omega
      exact hne (by rw [hz, Int.add_mul_emod_self_left])
    have hp1 : P z = P ((pV : Int) + 1 + j) :=
      hmod_P (by rw [hj_eq, show (pV : Int) + 1 + (z - ((pV : Int) + 1)) % t =
                              ((z - ((pV : Int) + 1)) % t) + ((pV : Int) + 1) by omega,
                     Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; omega)
    have hp2 : P ((pV : Int) - a + j) = P (z + -((a : Int) + 1)) :=
      hmod_P (by rw [hj_eq, show (pV : Int) - a + (z - ((pV : Int) + 1)) % t =
                              ((z - ((pV : Int) + 1)) % t) + ((pV : Int) - a) by omega,
                     Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; omega)
    exact hp1.trans ((hv_j j hj1).symm.trans ((hv_all_j j hj_lt).trans hp2))
  have hpr := per_rot_hits_break ht1 P hper_P (-((a : Int) + 1)) pV hrot
  have hlhs : P ((pV : Int) + -((a : Int) + 1)) = v ⟨t - 1, by omega⟩ := by
    rw [hv_all_j (t - 1) (by omega)]
    exact hmod_P (by rw [show (pV : Int) - a + (t - 1 : Nat) = ((pV : Int) + -((a : Int) + 1)) + t by omega,
                         Int.add_emod_right])
  rw [hlhs, ← hc1] at hpr; exact hpr.symm

/-- Helper for the `1 ≤ a < t - 1` case of `cycle_eq_three_colors`, reducing to `H_cycle_int`. -/
private theorem cycle_eq_mid_case {pV t : Nat} {α : Type}
    (ht1 : 1 ≤ t) (htp : t < pV) {a : Nat} (ha : a < pV) (ha1 : 1 ≤ a) (ha_lt : a < t - 1)
    (v : Fin pV → α) (vZ P : Int → α)
    (hP_def : ∀ x : Int, P x = vZ ((a : Int) + x % t))
    (hvZ_nat : ∀ (x : Nat) (hx : x < pV), vZ x = v ⟨x, hx⟩)
    (hmod_v : ∀ {x y : Int}, x % pV = y % pV → vZ x = vZ y)
    (hper_P : ∀ x : Int, P (x + t) = P x)
    (hW_mod : ∀ k : Nat, k < pV → vZ ((a : Int) + k) = P k)
    (hcP : v ⟨a, ha⟩ = P 0)
    (hc1 : v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ = P pV)
    (hv_j : ∀ (j : Nat) (hj : j + 1 < t), v ⟨j, by omega⟩ = P ((pV : Int) + 1 + j)) :
    v ⟨a, ha⟩ = v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ ∨
    v ⟨a, ha⟩ = v ⟨t - 1, by omega⟩ ∨
    v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ = v ⟨t - 1, by omega⟩ := by
  have hmod_P : ∀ {x y : Int}, x % t = y % t → P x = P y :=
    fun hxy => per_eq_of_mod ht1 hper_P hxy
  let Q : Int → α := fun w => P (w + pV)
  have hper_Q : ∀ w : Int, Q (w + t) = Q w := fun w => by
    dsimp [Q]; rw [show w + t + pV = (w + pV) + t by omega, hper_P]
  let u := (2 * t - 1 - a - pV % t) % t
  have hu_lt : u < t := Nat.mod_lt _ ht1
  have hsum_u : ((u : Int) + a + 1 + pV) % t = 0 := by
    have : (u : Int) = ((2 * t - 1 - a - pV % t : Nat) : Int) % t := Int.natCast_emod _ _
    rw [show (u : Int) + a + 1 + pV = (u : Int) + ((a : Int) + 1 + pV) by omega,
        this, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hpm : (pV : Int) = ↑(pV % t) + (t : Int) * ↑(pV / t) := by
      have h := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod pV t)
      rw [Int.natCast_add, Int.natCast_mul] at h; omega
    have hadd : ((2 * t - 1 - a - pV % t : Nat) : Int) + ((a : Int) + 1 + pV) =
        (t : Int) * ↑(2 + pV / t) := by
      rw [Int.natCast_add, Int.mul_add]; have := Nat.mod_lt pV ht1; omega
    rw [hadd, Int.mul_emod_right]
  have hQ1 : ∀ k : Nat, a + 1 ≤ k → k < t → Q k = Q ((k : Int) + u) := by
    intro k hk1 hkt; dsimp [Q]
    let x := k - a - 1
    have h1_eq := hv_j (a + x) (by omega)
    have hP_x : P x = v ⟨a + x, by omega⟩ := by
      rw [hP_def, Int.emod_eq_of_lt (by omega) (by omega), ← hvZ_nat (a + x) (by omega), Int.natCast_add]
    have hlhs : P ((k : Int) + pV) = P ((pV : Int) + 1 + (a + x : Nat)) := hmod_P (by congr 1; omega)
    have hrhs : P x = P ((k : Int) + u + pV) := hmod_P (by
      have : (k : Int) + u + pV = (x : Int) + ((u : Int) + a + 1 + pV) := by omega
      rw [this, Int.add_emod, hsum_u, Int.add_zero, Int.emod_emod])
    exact hlhs.trans (h1_eq.symm.trans (hP_x.symm.trans hrhs))
  have hQ2 : ∀ k : Nat, 1 ≤ k → k ≤ a → Q k = Q ((k : Int) + ↑(t - 1 - a)) := by
    intro k hk1 hka; dsimp [Q]
    let j := k - 1
    have h1_eq := hv_j j (by omega)
    have hW_eq : v ⟨j, by omega⟩ = P (pV - a + j : Nat) := by
      rw [← hvZ_nat j (by omega)]
      have hmod' := hmod_v (x := j) (y := (a : Int) + (pV - a + j : Nat))
        (by rw [show (a : Int) + (pV - a + j : Nat) = (j : Int) + pV by omega, Int.add_emod_right])
      exact hmod'.trans (hW_mod (pV - a + j) (by omega))
    have hlhs : P ((k : Int) + pV) = P ((pV : Int) + 1 + j) := hmod_P (by congr 1; omega)
    have hrhs : P (pV - a + j : Nat) = P ((k : Int) + (t - 1 - a : Nat) + pV) :=
      hmod_P (by rw [show (k : Int) + (t - 1 - a : Nat) + pV = ((pV - a + j : Nat) : Int) + t by omega,
                     Int.add_emod_right])
    exact hlhs.trans (h1_eq.symm.trans (hW_eq.trans hrhs))
  have hrec := H_cycle_int t (by omega) a u (by omega) hu_lt Q hper_Q hQ1 hQ2
  have hQ0 : Q 0 = v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ := by
    dsimp [Q]; rw [Int.zero_add, hc1]
  have hQu : Q u = v ⟨t - 1, by omega⟩ := by
    dsimp [Q]
    have hm1 : P ((u : Int) + pV) = P (t - 1 - a : Nat) := hmod_P (by
      have : (u : Int) + pV - (t - 1 - a : Nat) = ((u : Int) + a + 1 + pV) - t := by omega
      have h0 : (((u : Int) + pV) - (t - 1 - a : Nat)) % t = 0 := by
        rw [this, Int.sub_emod, hsum_u, Int.emod_self, Int.sub_zero, Int.zero_emod]
      have hd := Int.mul_ediv_add_emod (((u : Int) + pV) - (t - 1 - a : Nat)) t
      rw [h0, Int.add_zero] at hd
      have : (u : Int) + pV = (t - 1 - a : Nat) + (t : Int) * ((((u : Int) + pV) - (t - 1 - a : Nat)) / t) := by omega
      rw [this, Int.add_mul_emod_self_left])
    have hm2 : P (t - 1 - a : Nat) = v ⟨t - 1, by omega⟩ := by
      rw [← hW_mod (t - 1 - a) (by omega), ← hvZ_nat (t - 1) (by omega)]; congr 1; omega
    exact hm1.trans hm2
  have hQcP : Q ((u : Int) + a + 1) = v ⟨a, ha⟩ := by
    dsimp [Q]; rw [hcP]; apply hmod_P; rw [hsum_u, Int.zero_emod]
  rw [hQ0, hQu, hQcP] at hrec
  rcases hrec with h12 | h1p | h2p
  · exact Or.inr (Or.inr h12)
  · exact Or.inl h1p.symm
  · exact Or.inr (Or.inl h2p.symm)

/-- Three-colour cycle lemma arising when comparing Bucket 0 (`v a`) with a close
    `UVZ`-pair `(t, v((a + pV - t) % pV), v(t - 1))` (`t < pV`). -/
theorem cycle_eq_three_colors {pV t : Nat} {α : Type}
    (ht1 : 1 ≤ t) (htp : t < pV) (a : Nat) (ha : a < pV)
    (v : Fin pV → α)
    (hW : ∀ k : Nat, (hk : k + t < pV) →
      v ⟨(a + k) % pV, Nat.mod_lt _ (by omega)⟩ =
      v ⟨(a + k + t) % pV, Nat.mod_lt _ (by omega)⟩)
    (hUV : ∀ j : Nat, (hj : j + 1 < t) →
      v ⟨(a + (pV - t + 1 + j)) % pV, Nat.mod_lt _ (by omega)⟩ = v ⟨j, by omega⟩) :
    v ⟨a, ha⟩ = v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ ∨
    v ⟨a, ha⟩ = v ⟨t - 1, by omega⟩ ∨
    v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ (by omega)⟩ = v ⟨t - 1, by omega⟩ := by
  have hpV_pos : 0 < pV := by omega
  let vZ : Int → α := fun x => v ⟨(x % pV).toNat, by
    have := Int.emod_lt_of_pos x (by omega : (0 : Int) < pV)
    have := Int.emod_nonneg x (by omega : (pV : Int) ≠ 0); omega⟩
  have hvZ_nat : ∀ (x : Nat) (hx : x < pV), vZ x = v ⟨x, hx⟩ := fun x hx => by
    dsimp [vZ]; congr 1; apply Fin.ext; dsimp only
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  have hvZ_mod : ∀ (x : Nat), vZ x = v ⟨x % pV, Nat.mod_lt _ hpV_pos⟩ := fun x => by
    dsimp [vZ]; congr 1
  have hper_v : ∀ x : Int, vZ (x + pV) = vZ x := fun x => by
    dsimp [vZ]; congr 1; apply Fin.ext; dsimp; rw [Int.add_emod_right]
  have hmod_v : ∀ {x y : Int}, x % pV = y % pV → vZ x = vZ y :=
    fun hxy => per_eq_of_mod hpV_pos hper_v hxy
  let P : Int → α := fun x => vZ ((a : Int) + x % t)
  have hper_P : ∀ x : Int, P (x + t) = P x := fun x => by
    dsimp [P]; rw [Int.add_emod_right]
  have hmod_P : ∀ {x y : Int}, x % t = y % t → P x = P y :=
    fun hxy => per_eq_of_mod ht1 hper_P hxy
  have hW_mod : ∀ k : Nat, k < pV → vZ ((a : Int) + k) = P k :=
    per_interval_eq_mod ht1 (a : Int) vZ (fun k hk => by
      have h := hW k hk
      rw [← hvZ_mod (a + k), ← hvZ_mod (a + k + t)] at h
      simpa [show ((a + k : Nat) : Int) = (a : Int) + k by omega,
             show ((a + k + t : Nat) : Int) = (a : Int) + (k + t : Nat) by omega] using h)
  have hcP : v ⟨a, ha⟩ = P 0 := by
    rw [← hvZ_nat a ha, show (a : Int) = (a : Int) + ((0 : Nat) : Int) by omega, hW_mod 0 hpV_pos]; rfl
  have hc1 : v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ hpV_pos⟩ = P pV := by
    rw [← hvZ_mod (a + (pV - t)), show ((a + (pV - t) : Nat) : Int) = (a : Int) + ((pV - t : Nat) : Int) by omega,
        hW_mod (pV - t) (by omega)]
    exact hmod_P (by rw [show (pV : Int) = ((pV - t : Nat) : Int) + t by omega, Int.add_emod_right])
  have hv_j : ∀ (j : Nat) (hj : j + 1 < t), v ⟨j, by omega⟩ = P ((pV : Int) + 1 + j) := by
    intro j hj
    have h1 := (hUV j hj).symm
    rw [← hvZ_mod (a + (pV - t + 1 + j)),
        show ((a + (pV - t + 1 + j) : Nat) : Int) = (a : Int) + ((pV - t + 1 + j : Nat) : Int) by omega,
        hW_mod (pV - t + 1 + j) (by omega)] at h1
    exact h1.trans (hmod_P (by
      rw [show (pV : Int) + 1 + j = ((pV - t + 1 + j : Nat) : Int) + t by omega, Int.add_emod_right]))
  by_cases ha_ge_t : t ≤ a
  · exact Or.inr (Or.inr (cycle_eq_ge_case ht1 htp ha ha_ge_t v vZ P hvZ_nat hmod_v hper_P hW_mod hc1 hv_j))
  · by_cases ha0 : a = 0
    · subst a
      by_cases ht_eq : t = 1
      · subst t; exact Or.inr (Or.inl rfl)
      · have hrot : ∀ z : Int, z % t ≠ ((t - 1 : Nat) : Int) % t → P z = P (z + ((pV : Int) + 1)) := by
          intro z hne
          let j := (z % t).toNat
          have hj_eq : (j : Int) = z % t := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have hj_lt : j < t := by have := Int.emod_lt_of_pos z (by omega : (0 : Int) < t); omega
          have hj1 : j + 1 < t := Classical.byContradiction fun hge => by
            have hje : j = t - 1 := by omega
            exact hne (by rw [← hj_eq, hje]; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm)
          have hP_j : P j = v ⟨j, by omega⟩ := by
            dsimp [P]; rw [Int.zero_add, Int.emod_eq_of_lt (by omega) (by omega), hvZ_nat j (by omega)]
          exact (hmod_P (by rw [hj_eq, Int.emod_emod])).trans
            (hP_j.trans ((hv_j j hj1).trans (hmod_P (by
              rw [show (pV : Int) + 1 + j = (j : Int) + ((pV : Int) + 1) by omega,
                  hj_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod]))))
        have hpr := per_rot_hits_break ht1 P hper_P ((pV : Int) + 1) (t - 1 : Nat) hrot
        have hP_t1 : P (t - 1 : Nat) = v ⟨t - 1, by omega⟩ := by
          dsimp [P]; rw [Int.zero_add, Int.emod_eq_of_lt (by omega) (by omega), hvZ_nat (t - 1) (by omega)]
        have hP_pV : P (((t - 1 : Nat) : Int) + ((pV : Int) + 1)) = P pV :=
          hmod_P (by rw [show ((t - 1 : Nat) : Int) + ((pV : Int) + 1) = (pV : Int) + t by omega, Int.add_emod_right])
        rw [hP_pV, hP_t1, ← hc1] at hpr; exact Or.inr (Or.inr hpr)
    · by_cases ha_t1 : a = t - 1
      · subst a; exact Or.inr (Or.inl rfl)
      · exact cycle_eq_mid_case ht1 htp ha (by omega) (by omega) v vZ P (fun _ => rfl) hvZ_nat hmod_v hper_P hW_mod hcP hc1 hv_j


/-! ### Part 2: Shared Contraction & Pair-Relation Helpers -/

/-- Contracted first word `X' = X[:m - pV]`. -/
def contractX_ss {m q : Nat} (X : MaskedWord m q) (pV : Nat) : MaskedWord (m - pV) q :=
  fun i => X ⟨i.val, by omega⟩

/-- Extracts a least positive proper self-overlap period of a masked word `V`. -/
theorem selfOverlap_V_min_exists {L q : Nat} {V : MaskedWord L q}
    (h : ∃ p, 0 < p ∧ p < L ∧ SelfOverlap V p) :
    ∃ p₀, 0 < p₀ ∧ p₀ < L ∧ SelfOverlap V p₀ ∧ ∀ p, 0 < p → p < L → SelfOverlap V p → p₀ ≤ p := by
  rcases exists_min_nat h with ⟨p₀, ⟨hp0, hpm, hfm⟩, hmin⟩
  exact ⟨p₀, hp0, hpm, hfm, fun p hp0' hpm' hfm' => hmin p ⟨hp0', hpm', hfm'⟩⟩

/-- A blocking-shift symbol relation between two non-target symbols forces equality. -/
theorem pairRel_eq_of_nonstar {q : Nat} {c : Fin q} {x y : MaskedSym q}
    (hx : x ≠ .target) (hy : y ≠ .target)
    (h : x = y ∨ (x = .target ∧ y = .col c) ∨ (x = .col c ∧ y = .target)) :
    x = y := by
  rcases h with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd hst hx
  · exact absurd hst hy


/-- At most two distinct colours can have negative cross-blocking shifts within a width-`d*` window. -/
theorem cross_neg_window_at_most_two {mX mY q dstar lo hi : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hYle : mY ≤ mX)
    (hmin : ∀ u : PairPos mX mY, pairAt X Y u = .target → dstar ≤ pairPosDist mX mY u)
    {ca cb cc : Fin q}
    (ha : ∃ r, lo ≤ r ∧ r ≤ hi ∧ CrossBlocks X Y ca (-(r : Int)))
    (hb : ∃ r, lo ≤ r ∧ r ≤ hi ∧ CrossBlocks X Y cb (-(r : Int)))
    (hc : ∃ r, lo ≤ r ∧ r ≤ hi ∧ CrossBlocks X Y cc (-(r : Int)))
    (hspan : hi ≤ lo + dstar) :
    ca = cb ∨ ca = cc ∨ cb = cc := by
  rcases ha with ⟨ra, hra1, hra2, hba⟩
  rcases hb with ⟨rb, hrb1, hrb2, hbb⟩
  rcases hc with ⟨rc, hrc1, hrc2, hbc⟩
  by_cases hab : ca = cb
  · exact Or.inl hab
  · by_cases hac : ca = cc
    · exact Or.inr (Or.inl hac)
    · by_cases hbc_eq : cb = cc
      · exact Or.inr (Or.inr hbc_eq)
      · have hra_ne_rb : ra ≠ rb := fun h => hab (crossBlocks_same_eq_col hba (h ▸ hbb))
        have hra_ne_rc : ra ≠ rc := fun h => hac (crossBlocks_same_eq_col hba (h ▸ hbc))
        have hrb_ne_rc : rb ≠ rc := fun h => hbc_eq (crossBlocks_same_eq_col hbb (h ▸ hbc))
        suffices h3 : ∀ {xa xb xc : Fin q} {s1 s2 s3 : Nat},
            lo ≤ s1 → s1 < s2 → s2 < s3 → s3 ≤ hi →
            xa ≠ xb → xa ≠ xc → xb ≠ xc →
            CrossBlocks X Y xa (-(s1 : Int)) →
            CrossBlocks X Y xb (-(s2 : Int)) →
            CrossBlocks X Y xc (-(s3 : Int)) → False by
          rcases Nat.lt_trichotomy ra rb with hab_l | heq | hab_g
          · rcases Nat.lt_trichotomy rb rc with hbc_l | heq2 | hbc_g
            · exact absurd (h3 hra1 hab_l hbc_l hrc2 hab hac hbc_eq hba hbb hbc) id
            · exact absurd heq2 hrb_ne_rc
            · rcases Nat.lt_trichotomy ra rc with hac_l | heq3 | hac_g
              · exact absurd (h3 hra1 hac_l hbc_g hrb2 hac hab (Ne.symm hbc_eq) hba hbc hbb) id
              · exact absurd heq3 hra_ne_rc
              · exact absurd (h3 hrc1 hac_g hab_l hrb2 (Ne.symm hac) (Ne.symm hbc_eq) hab hbc hba hbb) id
          · exact absurd heq hra_ne_rb
          · rcases Nat.lt_trichotomy ra rc with hac_l | heq2 | hac_g
            · exact absurd (h3 hrb1 hab_g hac_l hrc2 (Ne.symm hab) hbc_eq hac hbb hba hbc) id
            · exact absurd heq2 hra_ne_rc
            · rcases Nat.lt_trichotomy rb rc with hbc_l | heq3 | hbc_g
              · exact absurd (h3 hrb1 hbc_l hac_g hra2 hbc_eq (Ne.symm hab) (Ne.symm hac) hbb hbc hba) id
              · exact absurd heq3 hrb_ne_rc
              · exact absurd (h3 hrc1 hbc_g hab_g hra2 (Ne.symm hbc_eq) (Ne.symm hac) (Ne.symm hab) hbc hbb hba) id
        intro xa xb xc s1 s2 s3 hs1 hs12 hs23 hs3 hxy hxz hyz ha' hb' hc'
        exact three_cross_push_staggered hmin (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hc' hb' ha'
          (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)


end WordOverlapProofs.Pair
