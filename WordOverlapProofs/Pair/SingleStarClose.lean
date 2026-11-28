/-
  Closure of the `2H_single` (`|S| = 1`, `?`-free) branch for Square Regime 2
  (`1 ≤ d*`, `2*d* + 3 ≤ m`):
    - Eliminates Core 1a (`1 ≤ pV ≤ d*`), Core 1c (Case 3: no period `≤ L - d* - 1` of `V`),
      and Core 1b (Subcase 2c / unified `V`-contraction), proving `single_star_inv_at_most_three`
      and the unconditional theorem `single_star_at_most_three : ... → False`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.SingleStar

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_sc {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_sc {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_sc {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

/-! ### Part 1: Pigeonhole, Modular Cycle & Rotation Helpers -/

private theorem pigeonhole_four_2_2 {α : Type} {P₁ P₂ : α → Prop} {c₀ c₁ c₂ c₃ : α}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h1_le2 : ∀ a b c, P₁ a → P₁ b → P₁ c → a = b ∨ a = c ∨ b = c)
    (h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c)
    (hc0 : P₁ c₀ ∨ P₂ c₀) (hc1 : P₁ c₁ ∨ P₂ c₁)
    (hc2 : P₁ c₂ ∨ P₂ c₂) (hc3 : P₁ c₃ ∨ P₂ c₃) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      P₁ a ∧ P₁ b ∧ P₂ c ∧ P₂ d := by
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;>
    rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3
  · rcases h1_le2 _ _ _ h0 h1 h2 with e | e | e <;> contradiction
  · rcases h1_le2 _ _ _ h0 h1 h2 with e | e | e <;> contradiction
  · rcases h1_le2 _ _ _ h0 h1 h3 with e | e | e <;> contradiction
  · exact ⟨c₀, c₁, c₂, c₃, h01, h02, h03, h12, h13, h23, h0, h1, h2, h3⟩
  · rcases h1_le2 _ _ _ h0 h2 h3 with e | e | e <;> contradiction
  · exact ⟨c₀, c₂, c₁, c₃, h02, h01, h03, h12.symm, h23, h13, h0, h2, h1, h3⟩
  · exact ⟨c₀, c₃, c₁, c₂, h03, h01, h02, h13.symm, h23.symm, h12, h0, h3, h1, h2⟩
  · rcases h2_le2 _ _ _ h1 h2 h3 with e | e | e <;> contradiction
  · rcases h1_le2 _ _ _ h1 h2 h3 with e | e | e <;> contradiction
  · exact ⟨c₁, c₂, c₀, c₃, h12, h01.symm, h13, h02.symm, h23, h03, h1, h2, h0, h3⟩
  · exact ⟨c₁, c₃, c₀, c₂, h13, h01.symm, h12, h03.symm, h23.symm, h02, h1, h3, h0, h2⟩
  · rcases h2_le2 _ _ _ h0 h2 h3 with e | e | e <;> contradiction
  · exact ⟨c₂, c₃, c₀, c₁, h23, h02.symm, h12.symm, h03.symm, h13.symm, h01, h2, h3, h0, h1⟩
  · rcases h2_le2 _ _ _ h0 h1 h3 with e | e | e <;> contradiction
  · rcases h2_le2 _ _ _ h0 h1 h2 with e | e | e <;> contradiction
  · rcases h2_le2 _ _ _ h0 h1 h2 with e | e | e <;> contradiction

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

private theorem pigeonhole_four_1_1_2 {α : Type} {P₀ P₁ P₂ : α → Prop} {c₀ c₁ c₂ c₃ : α}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h0_le1 : ∀ a b, P₀ a → P₀ b → a = b)
    (h1_le1 : ∀ a b, P₁ a → P₁ b → a = b)
    (h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c)
    (hc0 : P₀ c₀ ∨ P₁ c₀ ∨ P₂ c₀) (hc1 : P₀ c₁ ∨ P₁ c₁ ∨ P₂ c₁)
    (hc2 : P₀ c₂ ∨ P₁ c₂ ∨ P₂ c₂) (hc3 : P₀ c₃ ∨ P₁ c₃ ∨ P₂ c₃) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P₁ a ∧ P₂ b ∧ P₂ c := by
  rcases hc0 with h0 | h012
  · have hn1 : P₁ c₁ ∨ P₂ c₁ := by rcases hc1 with h | h; exact absurd (h0_le1 _ _ h0 h) h01; exact h
    have hn2 : P₁ c₂ ∨ P₂ c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h0 h) h02; exact h
    have hn3 : P₁ c₃ ∨ P₂ c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h0 h) h03; exact h
    exact pigeonhole_three_1_2 h12 h13 h23 h1_le1 h2_le2 hn1 hn2 hn3
  · rcases hc1 with h1 | h112
    · have hn2 : P₁ c₂ ∨ P₂ c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h1 h) h12; exact h
      have hn3 : P₁ c₃ ∨ P₂ c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h1 h) h13; exact h
      exact pigeonhole_three_1_2 h02 h03 h23 h1_le1 h2_le2 h012 hn2 hn3
    · rcases hc2 with h2 | h212
      · have hn3 : P₁ c₃ ∨ P₂ c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h2 h) h23; exact h
        exact pigeonhole_three_1_2 h01 h03 h13 h1_le1 h2_le2 h012 h112 hn3
      · rcases hc3 with h3 | h312
        · exact pigeonhole_three_1_2 h01 h02 h12 h1_le1 h2_le2 h012 h112 h212
        · exact pigeonhole_three_1_2 h01 h02 h12 h1_le1 h2_le2 h012 h112 h212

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

private theorem pigeonhole_four_1_2_2 {α : Type} {P₀ P₁ P₂ : α → Prop} {c₀ c₁ c₂ c₃ : α}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h0_le1 : ∀ a b, P₀ a → P₀ b → a = b)
    (h1_le2 : ∀ a b c, P₁ a → P₁ b → P₁ c → a = b ∨ a = c ∨ b = c)
    (h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c)
    (hc0 : P₀ c₀ ∨ P₁ c₀ ∨ P₂ c₀) (hc1 : P₀ c₁ ∨ P₁ c₁ ∨ P₂ c₁)
    (hc2 : P₀ c₂ ∨ P₁ c₂ ∨ P₂ c₂) (hc3 : P₀ c₃ ∨ P₁ c₃ ∨ P₂ c₃) :
    (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      P₁ a ∧ P₁ b ∧ P₂ c ∧ P₂ d) ∨
    (∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P₀ a ∧ ((P₁ b ∧ P₁ c) ∨ (P₂ b ∧ P₂ c))) := by
  rcases hc0 with h0 | h012
  · have hn1 : P₁ c₁ ∨ P₂ c₁ := by rcases hc1 with h | h; exact absurd (h0_le1 _ _ h0 h) h01; exact h
    have hn2 : P₁ c₂ ∨ P₂ c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h0 h) h02; exact h
    have hn3 : P₁ c₃ ∨ P₂ c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h0 h) h03; exact h
    rcases pigeonhole_three_two h01 h02 h03 h12 h13 h23 h0 hn1 hn2 hn3 with ⟨b, c, hab, hac, hbc, ha0, hp⟩
    exact Or.inr ⟨c₀, b, c, hab, hac, hbc, ha0, hp⟩
  · rcases hc1 with h1 | h112
    · have hn2 : P₁ c₂ ∨ P₂ c₂ := by rcases hc2 with h | h; exact absurd (h0_le1 _ _ h1 h) h12; exact h
      have hn3 : P₁ c₃ ∨ P₂ c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h1 h) h13; exact h
      rcases pigeonhole_three_two h01.symm h12 h13 h02 h03 h23 h1 h012 hn2 hn3 with
        ⟨b, c, hab, hac, hbc, ha0, hp⟩
      exact Or.inr ⟨c₁, b, c, hab, hac, hbc, ha0, hp⟩
    · rcases hc2 with h2 | h212
      · have hn3 : P₁ c₃ ∨ P₂ c₃ := by rcases hc3 with h | h; exact absurd (h0_le1 _ _ h2 h) h23; exact h
        rcases pigeonhole_three_two h02.symm h12.symm h23 h01 h03 h13 h2 h012 h112 hn3 with
          ⟨b, c, hab, hac, hbc, ha0, hp⟩
        exact Or.inr ⟨c₂, b, c, hab, hac, hbc, ha0, hp⟩
      · rcases hc3 with h3 | h312
        · rcases pigeonhole_three_two h03.symm h13.symm h23.symm h01 h02 h12 h3 h012 h112 h212 with
            ⟨b, c, hab, hac, hbc, ha0, hp⟩
          exact Or.inr ⟨c₃, b, c, hab, hac, hbc, ha0, hp⟩
        · exact Or.inl (pigeonhole_four_2_2 h01 h02 h03 h12 h13 h23 h1_le2 h2_le2 h012 h112 h212 h312)

private theorem mod_add_mod_l {a b n : Nat} : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod a b n, Nat.add_mod (a % n) b n, Nat.mod_mod]

private theorem add_mod_mod_r {a b n : Nat} : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod a (b % n) n, Nat.mod_mod, ← Nat.add_mod a b n]

private theorem add_mod_eq_add_mod {a b c n : Nat} (h : a % n = b % n) :
    (a + c) % n = (b + c) % n := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

/-- Along a cycle of length `n` where every vertex except `z₀` equals its `+step (mod n)`
    successor, `f ((z₀ + step) % n) = f z₀`. -/
private theorem pure_rotation_hits_break {n : Nat} {α : Type} (hn : 0 < n)
    (f : Fin n → α) (step z₀ : Nat) (hz₀ : z₀ < n)
    (hrot : ∀ z : Nat, (hz : z < n) → z ≠ z₀ →
      f ⟨z, hz⟩ = f ⟨(z + step) % n, Nat.mod_lt _ hn⟩) :
    f ⟨(z₀ + step) % n, Nat.mod_lt _ hn⟩ = f ⟨z₀, hz₀⟩ := by
  let val (k : Nat) : Nat := (z₀ + k * step) % n
  have hval_lt : ∀ k, val k < n := fun k => Nat.mod_lt _ hn
  have hval_step : ∀ k, (val k + step) % n = val (k + 1) := by
    intro k
    dsimp [val]
    rw [mod_add_mod_l]
    congr 1
    rw [Nat.succ_mul]
    omega
  have hval_n : val n = z₀ := by
    dsimp [val]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hz₀
  have hex : ∃ k, 1 ≤ k ∧ val k = z₀ := ⟨n, hn, hval_n⟩
  rcases exists_min_nat hex with ⟨k₀, ⟨hk0_pos, hk0_eq⟩, hk0_min⟩
  have hwalk : ∀ j, 1 ≤ j → j ≤ k₀ →
      f ⟨val 1, hval_lt 1⟩ = f ⟨val j, hval_lt j⟩ := by
    intro j hj1
    induction j with
    | zero => omega
    | succ j' ih =>
      intro hj_le
      by_cases hj0 : j' = 0
      · subst j'; rfl
      · have hj'_pos : 1 ≤ j' := by omega
        have hih := ih hj'_pos (by omega)
        have hne : val j' ≠ z₀ := by
          intro heq
          have hle := hk0_min j' ⟨hj'_pos, heq⟩
          omega
        have hstep := hrot (val j') (hval_lt j') hne
        have hidx : (⟨(val j' + step) % n, Nat.mod_lt _ hn⟩ : Fin n) =
            ⟨val (j' + 1), hval_lt (j' + 1)⟩ :=
          Fin.ext (by dsimp; exact hval_step j')
        rw [hidx] at hstep
        exact hih.trans hstep
  have hfin := hwalk k₀ hk0_pos (Nat.le_refl k₀)
  have h1 : (⟨val 1, hval_lt 1⟩ : Fin n) = ⟨(z₀ + step) % n, Nat.mod_lt _ hn⟩ :=
    Fin.ext (by dsimp [val]; rw [Nat.one_mul])
  have hk : (⟨val k₀, hval_lt k₀⟩ : Fin n) = ⟨z₀, hz₀⟩ :=
    Fin.ext (by dsimp; exact hk0_eq)
  rw [h1, hk] at hfin
  exact hfin

private theorem period_on_fin_eq_mod {n p : Nat} {α : Type} (hp : 0 < p) (hpn : p ≤ n)
    (W : Fin n → α)
    (hfm : ∀ k : Nat, (hk : k + p < n) → W ⟨k, by omega⟩ = W ⟨k + p, hk⟩) :
    ∀ (k : Nat) (hk : k < n), W ⟨k, hk⟩ = W ⟨k % p, by have := Nat.mod_lt k hp; omega⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hlt : k < p
    · have hidx : (⟨k % p, by have := Nat.mod_lt k hp; omega⟩ : Fin n) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hlt)
      rw [hidx]
    · have hstep := hfm (k - p) (by omega)
      have hidx1 : (⟨k - p + p, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hstep
      have hih := ih (k - p) (by omega) (by omega)
      have hmod : (k - p) % p = k % p := by
        have h := Nat.add_mod_right (k - p) p
        have hadd : k - p + p = k := by omega
        rw [hadd] at h
        exact h.symm
      have hidx2 : (⟨(k - p) % p, by have := Nat.mod_lt (k - p) hp; omega⟩ : Fin n) =
          ⟨k % p, by have := Nat.mod_lt k hp; omega⟩ := Fin.ext (by dsimp; exact hmod)
      rw [hidx2] at hih
      exact hstep.symm.trans hih

private theorem period_on_pos_eq_mod {s a : Nat} {α : Type} (ha : a + 2 ≤ s)
    (h : Fin s → α)
    (h2 : ∀ k : Nat, (hk1 : 1 ≤ k) → (hka : k ≤ a) → h ⟨k, by omega⟩ = h ⟨k + (s - 1 - a), by omega⟩) :
    ∀ (x y : Nat), 1 ≤ x → (hx : x < s) → 1 ≤ y → (hy : y < s) →
      x % (s - 1 - a) = y % (s - 1 - a) → h ⟨x, hx⟩ = h ⟨y, hy⟩ := by
  have hr : 1 ≤ s - 1 - a := by omega
  have hred : ∀ (x : Nat) (hx1 : 1 ≤ x) (hx : x < s),
      h ⟨x, hx⟩ = h ⟨1 + (x - 1) % (s - 1 - a),
        by have := Nat.mod_lt (x - 1) hr; omega⟩ := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx1 hx
      by_cases hxr : x ≤ s - 1 - a
      · have hmod : (x - 1) % (s - 1 - a) = x - 1 := Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨1 + (x - 1) % (s - 1 - a),
            by have := Nat.mod_lt (x - 1) hr; omega⟩ : Fin s) = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
      · have hstep := h2 (x - (s - 1 - a)) (by omega) (by omega)
        have hidx1 : (⟨x - (s - 1 - a) + (s - 1 - a), by omega⟩ : Fin s) = ⟨x, hx⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hstep
        have hih := ih (x - (s - 1 - a)) (by omega) (by omega) (by omega)
        have hmod : (x - (s - 1 - a) - 1) % (s - 1 - a) = (x - 1) % (s - 1 - a) := by
          have h1 := Nat.add_mod_right (x - (s - 1 - a) - 1) (s - 1 - a)
          have hadd : x - (s - 1 - a) - 1 + (s - 1 - a) = x - 1 := by omega
          rw [hadd] at h1
          exact h1.symm
        have hidx2 : (⟨1 + (x - (s - 1 - a) - 1) % (s - 1 - a),
            by have := Nat.mod_lt (x - (s - 1 - a) - 1) hr; omega⟩ : Fin s) =
            ⟨1 + (x - 1) % (s - 1 - a), by have := Nat.mod_lt (x - 1) hr; omega⟩ :=
          Fin.ext (by dsimp; exact congrArg (1 + ·) hmod)
        rw [hidx2] at hih
        exact hstep.symm.trans hih
  intro x y hx1 hx hy1 hy hmod
  let r := s - 1 - a
  have hr' : 1 ≤ r := hr
  have hxy_sub : (x - 1) % r = (y - 1) % r := by
    have hr1 : r = 1 ∨ 2 ≤ r := by dsimp [r] at *; omega
    rcases hr1 with hr1 | hr2
    · have hm1 : (x - 1) % r = 0 := by rw [hr1]; exact Nat.mod_one _
      have hm2 : (y - 1) % r = 0 := by rw [hr1]; exact Nat.mod_one _
      exact hm1.trans hm2.symm
    · have hxeq : (x - 1 + 1) % r = x % r := by congr 1; omega
      have hyeq : (y - 1 + 1) % r = y % r := by congr 1; omega
      have hx_add : (x - 1 + 1) % r = ((x - 1) % r + 1) % r := mod_add_mod_l.symm
      have hy_add : (y - 1 + 1) % r = ((y - 1) % r + 1) % r := mod_add_mod_l.symm
      have h1 : ((x - 1) % r + 1) % r = ((y - 1) % r + 1) % r := by
        rw [← hx_add, hxeq, ← hy_add, hyeq]; exact hmod
      have hl1 := Nat.mod_lt (x - 1) hr'
      have hl2 := Nat.mod_lt (y - 1) hr'
      by_cases hxa : (x - 1) % r + 1 < r <;> by_cases hya : (y - 1) % r + 1 < r
      · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hya] at h1; omega
      · have hya_eq : (y - 1) % r + 1 = r := by omega
        rw [Nat.mod_eq_of_lt hxa, hya_eq, Nat.mod_self] at h1; omega
      · have hxa_eq : (x - 1) % r + 1 = r := by omega
        rw [hxa_eq, Nat.mod_self, Nat.mod_eq_of_lt hya] at h1; omega
      · omega
  rw [hred x hx1 hx, hred y hy1 hy]
  congr 1; exact Fin.ext (by dsimp; exact congrArg (1 + ·) hxy_sub)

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
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro α hs a u ha hu h h1 h2
    let r := s - 1 - a
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hr_def : r = s - 1 - a := rfl
    by_cases ha0 : a = 0
    · subst a
      have hrot : ∀ z : Nat, (hz : z < s) → z ≠ 0 →
          h ⟨z, hz⟩ = h ⟨(z + u) % s, Nat.mod_lt _ (by omega)⟩ :=
        fun z hz _ => h1 z (by omega) hz
      have hpr := pure_rotation_hits_break (by omega) h u 0 (by omega) hrot
      have hidx : (⟨(0 + u) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨u, hu⟩ :=
        Fin.ext (by dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hu)
      rw [hidx] at hpr
      exact Or.inl hpr.symm
    · by_cases hu0 : u = 0
      · subst u; exact Or.inl rfl
      · by_cases hur : u = r
        · have hmod : (u + a + 1) % s = 0 := by
            have heq : u + a + 1 = s := by dsimp [r] at hur; omega
            rw [heq, Nat.mod_self]
          have hidx : (⟨(u + a + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; exact hmod)
          rw [hidx]
          exact Or.inr (Or.inl rfl)
        · by_cases hru : r < u
          · have hmod : (u + a + 1) % s = u - r := by
              have hadd : u + a + 1 = s + (u - r) := by dsimp [r] at *; omega
              rw [hadd, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by dsimp [r] at *; omega)
            have hidx1 : (⟨(u + a + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
                ⟨u - r, by dsimp [r] at *; omega⟩ := Fin.ext (by dsimp; exact hmod)
            have hstep := h2 (u - r) (by dsimp [r] at *; omega) (by dsimp [r] at *; omega)
            have hidx2 : (⟨u - r + (s - 1 - a), by dsimp [r] at *; omega⟩ : Fin s) = ⟨u, hu⟩ :=
              Fin.ext (by dsimp [r] at *; omega)
            rw [hidx2] at hstep
            rw [hidx1]
            exact Or.inr (Or.inr hstep.symm)
          · -- Main case: `1 ≤ u < r`, `1 ≤ a`, `a + 2 ≤ s`.
            have hu_pos : 1 ≤ u := by omega
            have hu_lt_r : u < r := by dsimp [r] at *; omega
            have hua_lt : u + a + 1 < s := by dsimp [r] at *; omega
            let g : Fin r → α := fun x => h ⟨a + 1 + x.val, by dsimp [r] at *; omega⟩
            have hg_fm : ∀ x : Nat, (hx : x + u < r) →
                g ⟨x, by omega⟩ = g ⟨x + u, hx⟩ := by
              intro x hx
              dsimp [g]
              have hk_lt : a + 1 + x < s := by dsimp [r] at *; omega
              have h1x := h1 (a + 1 + x) (by omega) hk_lt
              have hmod : (a + 1 + x + u) % s = a + 1 + (x + u) := by
                rw [Nat.mod_eq_of_lt (by dsimp [r] at *; omega)]; omega
              have hidx : (⟨(a + 1 + x + u) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
                  ⟨a + 1 + (x + u), by dsimp [r] at *; omega⟩ :=
                Fin.ext (by dsimp; exact hmod)
              rw [hidx] at h1x
              exact h1x
            let f : Fin u → α := fun z => g ⟨z.val, by omega⟩
            have hg_eq_f : ∀ (k : Nat) (hk : k < r),
                g ⟨k, hk⟩ = f ⟨k % u, Nat.mod_lt k hu_pos⟩ :=
              fun k hk => period_on_fin_eq_mod hu_pos (by omega) g hg_fm k hk
            have hh0_eq : h ⟨0, by omega⟩ = f ⟨r % u, Nat.mod_lt r hu_pos⟩ := by
              have hk_lo : a + 1 ≤ s - u := by dsimp [r] at *; omega
              have h1s := h1 (s - u) hk_lo (by omega)
              have hmod : (s - u + u) % s = 0 := by
                have hadd : s - u + u = s := by omega
                rw [hadd, Nat.mod_self]
              have hidx1 : (⟨(s - u + u) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
                  ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hmod)
              have hidx2 : (⟨s - u, by omega⟩ : Fin s) = ⟨a + 1 + (r - u), by dsimp [r] at *; omega⟩ :=
                Fin.ext (by dsimp [r] at *; omega)
              rw [hidx1] at h1s
              rw [← h1s, hidx2]
              change g ⟨r - u, by omega⟩ = f ⟨r % u, Nat.mod_lt r hu_pos⟩
              rw [hg_eq_f (r - u) (by omega)]
              have hmod_r : (r - u) % u = r % u := by
                have h' := Nat.add_mod_right (r - u) u
                have hadd : r - u + u = r := by omega
                rw [hadd] at h'
                exact h'.symm
              congr 1; exact Fin.ext hmod_r
            have hhcP_eq : h ⟨(u + a + 1) % s, Nat.mod_lt _ (by omega)⟩ = f ⟨0, hu_pos⟩ := by
              have hidx1 : (⟨(u + a + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
                  ⟨a + 1 + u, by dsimp [r] at *; omega⟩ :=
                Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hua_lt]; omega)
              rw [hidx1]
              change g ⟨u, hu_lt_r⟩ = f ⟨0, hu_pos⟩
              rw [hg_eq_f u hu_lt_r]
              congr 1; exact Fin.ext (Nat.mod_self u)
            have hhy_rot : ∀ (y : Nat) (hy1 : 1 ≤ y) (hyu : y < u),
                h ⟨y, by omega⟩ = f ⟨(y + r) % u, Nat.mod_lt _ hu_pos⟩ := by
              intro y hy1 hyu
              have hk_lo : a + 1 ≤ s - u + y := by dsimp [r] at *; omega
              have h1y := h1 (s - u + y) hk_lo (by omega)
              have hmod : (s - u + y + u) % s = y := by
                have hadd : s - u + y + u = s + y := by omega
                rw [hadd, Nat.add_mod_left]
                exact Nat.mod_eq_of_lt (by omega)
              have hidx1 : (⟨(s - u + y + u) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
                  ⟨y, by omega⟩ := Fin.ext (by dsimp; exact hmod)
              have hidx2 : (⟨s - u + y, by omega⟩ : Fin s) =
                  ⟨a + 1 + (r - u + y), by dsimp [r] at *; omega⟩ :=
                Fin.ext (by dsimp [r] at *; omega)
              rw [hidx1] at h1y
              rw [← h1y, hidx2]
              change g ⟨r - u + y, by omega⟩ = f ⟨(y + r) % u, Nat.mod_lt _ hu_pos⟩
              rw [hg_eq_f (r - u + y) (by omega)]
              have hmod_r : (r - u + y) % u = (y + r) % u := by
                have h' := Nat.add_mod_right (r - u + y) u
                have hadd : r - u + y + u = y + r := by omega
                rw [hadd] at h'
                exact h'.symm
              congr 1; exact Fin.ext hmod_r
            let q := (a + 1) % r
            have hq_lt : q < r := Nat.mod_lt _ hr
            have hh_pos_f : ∀ (x : Nat) (hx1 : 1 ≤ x) (hx_r : x < r),
                h ⟨x, by dsimp [r] at *; omega⟩ = f ⟨((x + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ := by
              intro x hx1 hx_r
              let t0 := (x + r - q) % r
              have ht0_lt : t0 < r := Nat.mod_lt _ hr
              have hmod_x : x % (s - 1 - a) = (a + 1 + t0) % (s - 1 - a) := by
                rw [← hr_def]
                symm
                dsimp [t0]
                rw [add_mod_mod_r]
                have heq1 : a + 1 + (x + r - q) = (x + r - q) + (a + 1) := by omega
                rw [heq1, ← add_mod_mod_r (b := a + 1)]
                change (x + r - q + q) % r = x % r
                have hle : q ≤ x + r := by dsimp [q]; have := Nat.mod_lt (a + 1) hr; omega
                have hadd : x + r - q + q = x + r := by omega
                rw [hadd, Nat.add_mod_right]
              have hpos_eq := period_on_pos_eq_mod ha h h2 x (a + 1 + t0) hx1 (by dsimp [r] at *; omega)
                (by omega) (by dsimp [r, t0] at *; omega) hmod_x
              rw [hpos_eq]
              change g ⟨t0, ht0_lt⟩ = f ⟨t0 % u, Nat.mod_lt _ hu_pos⟩
              exact hg_eq_f t0 ht0_lt
            by_cases hq0 : q = 0
            · have hhu := hh_pos_f u hu_pos hu_lt_r
              have hmod : ((u + r - q) % r) % u = 0 := by
                rw [hq0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt_r, Nat.mod_self]
              have hidx : (⟨((u + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) = ⟨0, hu_pos⟩ :=
                Fin.ext (by dsimp; exact hmod)
              rw [hidx, ← hhcP_eq] at hhu
              exact Or.inr (Or.inr hhu)
            · by_cases hqu : q = u
              · have hhu := hh_pos_f u hu_pos hu_lt_r
                have hmod : ((u + r - q) % r) % u = 0 := by
                  have hsub : u + r - q = r := by omega
                  rw [hsub, Nat.mod_self, Nat.zero_mod]
                have hidx : (⟨((u + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) = ⟨0, hu_pos⟩ :=
                  Fin.ext (by dsimp; exact hmod)
                rw [hidx, ← hhcP_eq] at hhu
                exact Or.inr (Or.inr hhu)
              · by_cases huq : u < q
                · -- Case `u < q < r`: pure rotation on `Fin u` hits break `r % u`!
                  let step := (u - q % u) % u
                  have hstep_rel : ∀ (w : Nat), (w + step) % u = (w + u - q % u) % u := by
                    intro w
                    dsimp [step]
                    rw [add_mod_mod_r]
                    congr 1
                    have := Nat.mod_lt q hu_pos
                    omega
                  have hrot_f : ∀ z : Nat, (hz : z < u) → z ≠ r % u →
                      f ⟨z, hz⟩ = f ⟨(z + step) % u, Nat.mod_lt _ hu_pos⟩ := by
                    intro z hz hne
                    let y := (z + u - r % u) % u
                    have hy1 : 1 ≤ y := by
                      dsimp [y]
                      have hrm := Nat.mod_lt r hu_pos
                      by_cases hsum : r % u ≤ z
                      · have hlt : z - r % u + u = z + u - r % u := by omega
                        have heq : (z + u - r % u) % u = z - r % u := by
                          rw [← hlt, Nat.add_mod_right]
                          exact Nat.mod_eq_of_lt (by omega)
                        omega
                      · have hlt : z + u - r % u < u := by omega
                        rw [Nat.mod_eq_of_lt hlt]
                        omega
                    have hyu : y < u := Nat.mod_lt _ hu_pos
                    have hz_eq : (y + r) % u = z := by
                      dsimp [y]
                      rw [mod_add_mod_l]
                      have hrm := Nat.mod_lt r hu_pos
                      have h1' : z + u - r % u + r = z + u + (r - r % u) := by
                        have hle : r % u ≤ r := Nat.mod_le r u
                        omega
                      rw [h1', Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub_mod r),
                        Nat.add_zero, Nat.mod_mod, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt hz
                    have hy_lhs := hhy_rot y hy1 hyu
                    have hy_rhs := hh_pos_f y hy1 (by omega)
                    have hmod_r : (y + r - q) % r = y + r - q := Nat.mod_eq_of_lt (by omega)
                    have hz_step_eq : (y + r - q) % u = (z + step) % u := by
                      rw [hstep_rel z]
                      have hqm := Nat.mod_lt q hu_pos
                      have hdvd : u ∣ (q - q % u) := Nat.dvd_sub_mod q
                      rcases hdvd with ⟨k, hk⟩
                      have h1' : (y + r - q) % u = ((y + r - q) + u) % u := (Nat.add_mod_right _ u).symm
                      rw [h1']
                      have hadd2 : (y + r - q + u) + k * u = y + r + (u - q % u) := by
                        have hle1 : q % u ≤ q := Nat.mod_le q u
                        have hle2 : q ≤ y + r := by omega
                        have hmul : k * u = u * k := Nat.mul_comm k u
                        omega
                      have h2' : (y + r - q + u) % u = ((y + r - q + u) + k * u) % u :=
                        (Nat.add_mul_mod_self_right _ _ _).symm
                      rw [h2', hadd2, ← mod_add_mod_l, hz_eq]
                      congr 1; omega
                    have hres := hy_lhs.symm.trans hy_rhs
                    have hidx1 : (⟨(y + r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) = ⟨z, hz⟩ :=
                      Fin.ext (by dsimp; exact hz_eq)
                    have hidx2 : (⟨((y + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨(z + step) % u, Nat.mod_lt _ hu_pos⟩ :=
                      Fin.ext (by dsimp; rw [hmod_r]; exact hz_step_eq)
                    rw [hidx1, hidx2] at hres
                    exact hres
                  have hpr := pure_rotation_hits_break hu_pos f step (r % u) (Nat.mod_lt r hu_pos) hrot_f
                  have hhu := hh_pos_f u hu_pos hu_lt_r
                  have hmod_urq : (u + r - q) % r = u + r - q := Nat.mod_eq_of_lt (by omega)
                  have hmod_step : ((r % u) + step) % u = (u + r - q) % u := by
                    rw [hstep_rel (r % u)]
                    have hqm := Nat.mod_lt q hu_pos
                    have hrm := Nat.mod_lt r hu_pos
                    have hdvd_r : u ∣ (r - r % u) := Nat.dvd_sub_mod r
                    have hdvd_q : u ∣ (q - q % u) := Nat.dvd_sub_mod q
                    rcases hdvd_r with ⟨kr, hkr⟩
                    rcases hdvd_q with ⟨kq, hkq⟩
                    have hmul_r : u * kr = kr * u := Nat.mul_comm u kr
                    have hmul_q : u * kq = kq * u := Nat.mul_comm u kq
                    have hkr_ge : kq ≤ kr := by
                      by_cases hlt_k : kr < kq
                      · have h1'' : (kr + 1) * u ≤ kq * u := Nat.mul_le_mul_right u hlt_k
                        rw [Nat.succ_mul] at h1''
                        have : r - r % u = kr * u := hkr.trans hmul_r
                        have : q - q % u = kq * u := hkq.trans hmul_q
                        omega
                      · omega
                    have hadd_eq : r % u + u - q % u + (kr - kq) * u = u + r - q := by
                      rw [Nat.sub_mul]
                      have := Nat.mul_le_mul_right u hkr_ge
                      have := Nat.mod_le r u
                      have := Nat.mod_le q u
                      omega
                    rw [← hadd_eq, Nat.add_mul_mod_self_right]
                  have hidx1 : (⟨((r % u) + step) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                      ⟨((u + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ :=
                    Fin.ext (by dsimp; rw [hmod_urq]; exact hmod_step)
                  rw [hidx1] at hpr
                  rw [hh0_eq, hhu, ← hpr]
                  exact Or.inl rfl
                · -- Case `1 ≤ q < u < r`: descend by strong induction to `(u, q - 1, u')`!
                  have hq_pos : 1 ≤ q := by omega
                  have hq_lt_u : q < u := by omega
                  have hs_u : 2 ≤ u := by omega
                  let H : Fin u → α := fun k => f ⟨(k.val + r % u) % u, Nat.mod_lt _ hu_pos⟩
                  let a' := q - 1
                  let u' := (u - (q + r % u) % u) % u
                  have ha' : a' + 2 ≤ u := by dsimp [a']; omega
                  have hu' : u' < u := Nat.mod_lt _ hu_pos
                  have hsum_u'_mod : (u' + q + r % u) % u = 0 := by
                    dsimp [u']
                    have hlt := Nat.mod_lt (q + r % u) hu_pos
                    have heq : ((u - (q + r % u) % u) % u + q + r % u) % u =
                        (((u - (q + r % u) % u) % u + (q + r % u) % u) + (q + r % u) / u * u) % u := by
                      congr 1
                      have hdiv := Nat.div_add_mod (q + r % u) u
                      have hmul : (q + r % u) / u * u = u * ((q + r % u) / u) := Nat.mul_comm _ _
                      omega
                    rw [heq, Nat.add_mul_mod_self_right, mod_add_mod_l]
                    have hadd2 : u - (q + r % u) % u + (q + r % u) % u = u := by omega
                    rw [hadd2, Nat.mod_self]
                  have hH1 : ∀ k : Nat, a' + 1 ≤ k → (hk : k < u) →
                      H ⟨k, hk⟩ = H ⟨(k + u') % u, Nat.mod_lt _ hu_pos⟩ := by
                    intro k hk1 hku
                    have hkq : q ≤ k := by dsimp [a'] at hk1; omega
                    have hk_rot := hhy_rot k (by omega) hku
                    have hk_pos := hh_pos_f k (by omega) (by omega)
                    have hmod_kr : (k + r) % u = (k + r % u) % u := add_mod_mod_r.symm
                    have hmod_kq : (k + r - q) % r = k - q := by
                      have hadd : k + r - q = (k - q) + r := by omega
                      rw [hadd, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt (by omega)
                    have hmod_u' : ((k + u') % u + r % u) % u = (k - q) % u := by
                      rw [mod_add_mod_l]
                      have hadd : k + u' + r % u = (k - q) + (u' + q + r % u) := by omega
                      rw [hadd, Nat.add_mod (k - q), hsum_u'_mod, Nat.add_zero, Nat.mod_mod]
                    have heq := hk_rot.symm.trans hk_pos
                    have hidx1 : (⟨(k + r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨(k + r % u) % u, Nat.mod_lt _ hu_pos⟩ := Fin.ext (by dsimp; exact hmod_kr)
                    have hidx2 : (⟨((k + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨((k + u') % u + r % u) % u, Nat.mod_lt _ hu_pos⟩ :=
                      Fin.ext (by dsimp; rw [hmod_kq]; exact hmod_u'.symm)
                    rw [hidx1, hidx2] at heq
                    exact heq
                  have hH2 : ∀ k : Nat, (hk1 : 1 ≤ k) → (hka : k ≤ a') →
                      H ⟨k, by dsimp [a'] at *; omega⟩ = H ⟨k + (u - 1 - a'), by dsimp [a'] at *; omega⟩ := by
                    intro k hk1 hka
                    have hk_lt_q : k < q := by dsimp [a'] at hka; omega
                    have hk_rot := hhy_rot k hk1 (by omega)
                    have hk_pos := hh_pos_f k hk1 (by omega)
                    have hmod_kr : (k + r) % u = (k + r % u) % u := add_mod_mod_r.symm
                    have hmod_kq : (k + r - q) % r = k + r - q := Nat.mod_eq_of_lt (by omega)
                    have hmod_rhs : (k + (u - 1 - a') + r % u) % u = (k + r - q) % u := by
                      have hadd1 : k + (u - 1 - a') = k + u - q := by dsimp [a']; omega
                      rw [hadd1]
                      have hdvd_r : u ∣ (r - r % u) := Nat.dvd_sub_mod r
                      rcases hdvd_r with ⟨kr, hkr⟩
                      have hmul_r : u * kr = kr * u := Nat.mul_comm u kr
                      have hadd2 : k + r - q + u = (k + u - q + r % u) + kr * u := by
                        have := Nat.mod_le r u; omega
                      rw [← Nat.add_mod_right (k + r - q) u, hadd2, Nat.add_mul_mod_self_right]
                    have heq := hk_rot.symm.trans hk_pos
                    have hidx1 : (⟨(k + r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨(k + r % u) % u, Nat.mod_lt _ hu_pos⟩ := Fin.ext (by dsimp; exact hmod_kr)
                    have hidx2 : (⟨((k + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨(k + (u - 1 - a') + r % u) % u, Nat.mod_lt _ hu_pos⟩ :=
                      Fin.ext (by dsimp; rw [hmod_kq]; exact hmod_rhs.symm)
                    rw [hidx1, hidx2] at heq
                    exact heq
                  have hrec := ih u (by omega) hs_u a' u' ha' hu' H hH1 hH2
                  have hH0 : H ⟨0, by omega⟩ = h ⟨0, by omega⟩ := by
                    dsimp [H]
                    have hidx : (⟨(0 + r % u) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨r % u, Nat.mod_lt r hu_pos⟩ := by
                      apply Fin.ext; dsimp
                      rw [Nat.zero_add, Nat.mod_mod]
                    rw [hidx, ← hh0_eq]
                  have hHcP : H ⟨(u' + a' + 1) % u, Nat.mod_lt _ hu_pos⟩ =
                      h ⟨(u + a + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
                    dsimp [H]
                    have hmod : ((u' + a' + 1) % u + r % u) % u = 0 := by
                      rw [mod_add_mod_l]
                      have hadd : u' + a' + 1 + r % u = u' + q + r % u := by dsimp [a']; omega
                      rw [hadd]; exact hsum_u'_mod
                    have hidx : (⟨((u' + a' + 1) % u + r % u) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨0, hu_pos⟩ := Fin.ext (by dsimp; exact hmod)
                    rw [hidx, ← hhcP_eq]
                  have hHu : H ⟨u', hu'⟩ = h ⟨u, hu⟩ := by
                    have hhu := hh_pos_f u hu_pos hu_lt_r
                    have hmod_urq : (u + r - q) % r = u - q := by
                      have hadd : u + r - q = r + (u - q) := by omega
                      rw [hadd, Nat.add_mod_left]
                      exact Nat.mod_eq_of_lt (by omega)
                    have hmod_uq : (u' + r % u) % u = (u - q) % u := by
                      have hadd : u' + r % u + q = u' + q + r % u := by omega
                      have h1' : (u' + r % u + q) % u = (u' + q + r % u) % u := by rw [hadd]
                      rw [hsum_u'_mod] at h1'
                      have h2' : ((u' + r % u) % u + q) % u = 0 := by
                        rw [mod_add_mod_l]; exact h1'
                      have hlt_u1 := Nat.mod_lt (u' + r % u) hu_pos
                      by_cases hsum_u : (u' + r % u) % u + q < u
                      · rw [Nat.mod_eq_of_lt hsum_u] at h2'; omega
                      · have hsub : (u' + r % u) % u + q = ((u' + r % u) % u + q - u) + u := by omega
                        have hm2 : ((u' + r % u) % u + q) % u = (u' + r % u) % u + q - u := by
                          have h1'' : (((u' + r % u) % u + q - u) + u) % u = (u' + r % u) % u + q - u := by
                            rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                          rw [← hsub] at h1''
                          exact h1''
                        rw [hm2] at h2'
                        have heq_uq : (u' + r % u) % u = u - q := by omega
                        rw [heq_uq, Nat.mod_eq_of_lt (by omega)]
                    dsimp [H]
                    have hidx : (⟨(u' + r % u) % u, Nat.mod_lt _ hu_pos⟩ : Fin u) =
                        ⟨((u + r - q) % r) % u, Nat.mod_lt _ hu_pos⟩ :=
                      Fin.ext (by dsimp; rw [hmod_urq]; exact hmod_uq)
                    rw [hidx, ← hhu]
                  rw [hH0, hHu, hHcP] at hrec
                  exact hrec

/-- Three-colour cycle lemma arising when comparing Bucket 0 (`v a`) with a close
    `UVZ`-pair `(t, v((a + pV - t) % pV), v(t - 1))` (`t < pV`). -/
private theorem cycle_eq_three_colors {pV t : Nat} {α : Type}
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
  let W : Fin pV → α := fun k => v ⟨(a + k.val) % pV, Nat.mod_lt _ hpV_pos⟩
  have hW_fm : ∀ k : Nat, (hk : k + t < pV) → W ⟨k, by omega⟩ = W ⟨k + t, hk⟩ := by
    intro k hk
    dsimp [W]
    have hidx : (⟨(a + (k + t)) % pV, Nat.mod_lt _ hpV_pos⟩ : Fin pV) =
        ⟨(a + k + t) % pV, Nat.mod_lt _ hpV_pos⟩ := by
      apply Fin.ext; dsimp; congr 1; omega
    rw [hidx]
    exact hW k hk
  let P : Fin t → α := fun k => W ⟨k.val, by omega⟩
  have hW_mod : ∀ (k : Nat) (hk : k < pV),
      v ⟨(a + k) % pV, Nat.mod_lt _ hpV_pos⟩ = P ⟨k % t, Nat.mod_lt k ht1⟩ :=
    fun k hk => period_on_fin_eq_mod ht1 (by omega) W hW_fm k hk
  let r := pV % t
  have hr_lt : r < t := Nat.mod_lt pV ht1
  have hr_def : r = pV % t := rfl
  have hcP : v ⟨a, ha⟩ = P ⟨0, ht1⟩ := by
    have h0 := hW_mod 0 hpV_pos
    have hidx1 : v ⟨(a + 0) % pV, Nat.mod_lt _ hpV_pos⟩ = v ⟨a, ha⟩ := by
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt ha)
    have hidx2 : P ⟨0 % t, Nat.mod_lt 0 ht1⟩ = P ⟨0, ht1⟩ := rfl
    rw [← hidx1, ← hidx2]; exact h0
  have hc1 : v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ hpV_pos⟩ = P ⟨r, hr_lt⟩ := by
    have hm := hW_mod (pV - t) (by omega)
    have hmod_r : (pV - t) % t = r := by
      have h' := Nat.add_mod_right (pV - t) t
      have hadd : pV - t + t = pV := by omega
      rw [hadd] at h'
      exact h'.symm
    have hidx : P ⟨(pV - t) % t, Nat.mod_lt _ ht1⟩ = P ⟨r, hr_lt⟩ := by
      congr 1; exact Fin.ext hmod_r
    rw [← hidx]; exact hm
  have hv_j : ∀ (j : Nat) (hj : j + 1 < t),
      v ⟨j, by omega⟩ = P ⟨(r + 1 + j) % t, Nat.mod_lt _ ht1⟩ := by
    intro j hj
    have h1 := (hUV j hj).symm
    have hm := hW_mod (pV - t + 1 + j) (by omega)
    have hmod : (pV - t + 1 + j) % t = (r + 1 + j) % t := by
      have hadd : pV - t + 1 + j = (pV - t) + (1 + j) := by omega
      rw [hadd, Nat.add_mod (pV - t)]
      have hpt : (pV - t) % t = r := by
        have h' := Nat.add_mod_right (pV - t) t
        have hadd' : pV - t + t = pV := by omega
        rw [hadd'] at h'; exact h'.symm
      rw [hpt, add_mod_mod_r]
      congr 1; omega
    have hidx : P ⟨(pV - t + 1 + j) % t, Nat.mod_lt _ ht1⟩ =
        P ⟨(r + 1 + j) % t, Nat.mod_lt _ ht1⟩ := by
      congr 1; exact Fin.ext hmod
    rw [← hidx]
    exact h1.trans hm
  by_cases ha_ge_t : t ≤ a
  · -- Subcase `a ≥ t`: pure rotation on `Fin t` hits `r`!
    let step := (t - (a + 1) % t) % t
    have hadd_cancel : ∀ x y : Nat, x < t → y < t →
        (x + (a + 1)) % t = (y + (a + 1)) % t → x = y := by
      intro x y hx hy hxy
      have hlt_a := Nat.mod_lt (a + 1) ht1
      have h1' := add_mod_eq_add_mod (c := t - (a + 1) % t) hxy
      have hm_clean : ∀ w : Nat, w < t → (w + (a + 1) + (t - (a + 1) % t)) % t = w := by
        intro w hw
        have h2' : (w + (a + 1) % t + (t - (a + 1) % t)) % t = w := by
          have : w + (a + 1) % t + (t - (a + 1) % t) = w + t := by omega
          rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hw
        have h3' : (w + (a + 1) + (t - (a + 1) % t)) % t =
            (w + (a + 1) % t + (t - (a + 1) % t)) % t :=
          add_mod_eq_add_mod add_mod_mod_r.symm
        exact h3'.trans h2'
      rw [hm_clean x hx, hm_clean y hy] at h1'
      exact h1'
    have hsum_step : ∀ w : Nat, ((w + step) + (a + 1)) % t = w % t := by
      intro w
      dsimp [step]
      have hlt_a := Nat.mod_lt (a + 1) ht1
      have h1' : (w + (t - (a + 1) % t) % t + (a + 1)) % t =
          (w + (t - (a + 1) % t) + (a + 1)) % t :=
        add_mod_eq_add_mod add_mod_mod_r
      have h3' : (w + (t - (a + 1) % t) + (a + 1)) % t =
          (w + (t - (a + 1) % t) + (a + 1) % t) % t := add_mod_mod_r.symm
      have h2' : (w + (t - (a + 1) % t) + (a + 1) % t) % t = w % t := by
        have : w + (t - (a + 1) % t) + (a + 1) % t = w + t := by omega
        rw [this, Nat.add_mod_right]
      exact h1'.trans (h3'.trans h2')
    have hv_all_j : ∀ (j : Nat) (hj : j < t),
        v ⟨j, by omega⟩ = P ⟨(pV - a + j) % t, Nat.mod_lt _ ht1⟩ := by
      intro j hj
      have hlt_pV : pV - a + j < pV := by omega
      have hm := hW_mod (pV - a + j) hlt_pV
      have hmod_j : (a + (pV - a + j)) % pV = j := by
        have hadd : a + (pV - a + j) = pV + j := by omega
        rw [hadd, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨(a + (pV - a + j)) % pV, Nat.mod_lt _ hpV_pos⟩ : Fin pV) =
          ⟨j, by omega⟩ := Fin.ext (by dsimp; exact hmod_j)
      rw [hidx] at hm
      exact hm
    have hrot : ∀ z : Nat, (hz : z < t) → z ≠ r →
        P ⟨z, hz⟩ = P ⟨(z + step) % t, Nat.mod_lt _ ht1⟩ := by
      intro z hz hne
      let j := (z + t - 1 - r) % t
      have hj_lt : j < t := Nat.mod_lt _ ht1
      have hj_ne : j ≠ t - 1 := by
        intro heq
        have h3' : ((z + t - 1 - r) % t + (r + 1)) % t = z := by
          rw [mod_add_mod_l]
          have : (z + t - 1 - r) + (r + 1) = z + t := by omega
          rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hz
        have h4' : ((t - 1) + (r + 1)) % t = r := by
          have : t - 1 + (r + 1) = t + r := by omega
          rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt hr_lt
        have heq_zr : ((t - 1) + (r + 1)) % t = z := by
          rw [← heq]; exact h3'
        rw [h4'] at heq_zr
        exact hne heq_zr.symm
      have hj1 : j + 1 < t := by omega
      have h1_eq := hv_j j hj1
      have h2_eq := hv_all_j j hj_lt
      have hz_eq : (r + 1 + j) % t = z := by
        dsimp [j]
        rw [add_mod_mod_r]
        have hadd : r + 1 + (z + t - 1 - r) = z + t := by omega
        rw [hadd, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hz
      have hstep_eq : (pV - a + j) % t = (z + step) % t := by
        have hsum1 : ((pV - a + j) + (a + 1)) % t = z := by
          have heq_pa : pV - a + j + (a + 1) = pV + 1 + j := by omega
          rw [heq_pa]
          have hadd_m : (pV + 1 + j) % t = (r + 1 + j) % t := by
            have heq1 : pV + 1 + j = pV + (1 + j) := by omega
            have heq2 : r + 1 + j = r + (1 + j) := by omega
            rw [heq1, heq2, ← mod_add_mod_l]
          rw [hadd_m, hz_eq]
        have hsum2 : ((z + step) + (a + 1)) % t = z := by
          rw [hsum_step z, Nat.mod_eq_of_lt hz]
        have hm1 : (((pV - a + j) % t) + (a + 1)) % t = (((z + step) % t) + (a + 1)) % t := by
          rw [mod_add_mod_l, mod_add_mod_l, hsum1, hsum2]
        exact hadd_cancel _ _ (Nat.mod_lt _ ht1) (Nat.mod_lt _ ht1) hm1
      have heq := h1_eq.symm.trans h2_eq
      have hidx1 : (⟨(r + 1 + j) % t, Nat.mod_lt _ ht1⟩ : Fin t) = ⟨z, hz⟩ :=
        Fin.ext (by dsimp; exact hz_eq)
      have hidx2 : (⟨(pV - a + j) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
          ⟨(z + step) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hstep_eq)
      rw [hidx1, hidx2] at heq
      exact heq
    have hpr := pure_rotation_hits_break ht1 P step r hr_lt hrot
    have hv_t1 := hv_all_j (t - 1) (by omega)
    have hmod_rstep : (r + step) % t = (pV - a + (t - 1)) % t := by
      have hsum1 : ((r + step) + (a + 1)) % t = r := by
        rw [hsum_step r]; exact Nat.mod_eq_of_lt hr_lt
      have hsum2 : ((pV - a + (t - 1)) + (a + 1)) % t = r := by
        have hadd : pV - a + (t - 1) + (a + 1) = pV + t := by omega
        rw [hadd, Nat.add_mod_right]
      have hm1 : (((r + step) % t) + (a + 1)) % t = (((pV - a + (t - 1)) % t) + (a + 1)) % t := by
        rw [mod_add_mod_l, mod_add_mod_l, hsum1, hsum2]
      exact hadd_cancel _ _ (Nat.mod_lt _ ht1) (Nat.mod_lt _ ht1) hm1
    have hidx : (⟨(r + step) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
        ⟨(pV - a + (t - 1)) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod_rstep)
    rw [hidx, ← hv_t1, ← hc1] at hpr
    exact Or.inr (Or.inr hpr.symm)
  · -- Subcase `a < t`: handle `a = 0`, `a = t - 1`, and `1 ≤ a ≤ t - 2`.
    by_cases ha0 : a = 0
    · subst a
      by_cases ht_eq : t = 1
      · subst t; exact Or.inr (Or.inl rfl)
      · have hrot : ∀ z : Nat, (hz : z < t) → z ≠ t - 1 →
            P ⟨z, hz⟩ = P ⟨(z + (r + 1)) % t, Nat.mod_lt _ ht1⟩ := by
          intro z hz hne
          have h1_eq := hv_j z (by omega)
          have hP_z : v ⟨z, by omega⟩ = P ⟨z, hz⟩ := by
            dsimp [P, W]
            have hidx : (⟨(0 + z) % pV, Nat.mod_lt _ hpV_pos⟩ : Fin pV) = ⟨z, by omega⟩ :=
              Fin.ext (by dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
            rw [hidx]
          have hmod : (r + 1 + z) % t = (z + (r + 1)) % t := by congr 1; omega
          have hidx : (⟨(r + 1 + z) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
              ⟨(z + (r + 1)) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod)
          rw [hidx] at h1_eq
          exact hP_z.symm.trans h1_eq
        have hpr := pure_rotation_hits_break ht1 P (r + 1) (t - 1) (by omega) hrot
        have hmod : ((t - 1) + (r + 1)) % t = r := by
          have hadd : t - 1 + (r + 1) = t + r := by omega
          rw [hadd, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt hr_lt
        have hidx : (⟨((t - 1) + (r + 1)) % t, Nat.mod_lt _ ht1⟩ : Fin t) = ⟨r, hr_lt⟩ :=
          Fin.ext (by dsimp; exact hmod)
        have hP_t1 : P ⟨t - 1, by omega⟩ = v ⟨t - 1, by omega⟩ := by
          dsimp [P, W]
          have hidx2 : (⟨(0 + (t - 1)) % pV, Nat.mod_lt _ hpV_pos⟩ : Fin pV) =
              ⟨t - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
          rw [hidx2]
        rw [hidx, hP_t1, ← hc1] at hpr
        exact Or.inr (Or.inr hpr)
    · by_cases ha_t1 : a = t - 1
      · subst a
        exact Or.inr (Or.inl rfl)
      · -- `1 ≤ a ≤ t - 2`, so `3 ≤ t`! Apply `H_cycle_three_colors` to `Q(w) = P((w + r) % t)`.
        let Q : Fin t → α := fun w => P ⟨(w.val + r) % t, Nat.mod_lt _ ht1⟩
        let u := (2 * t - 1 - a - r) % t
        have ha_le : a + 2 ≤ t := by omega
        have hu_lt : u < t := Nat.mod_lt _ ht1
        have hQ0 : Q ⟨0, ht1⟩ = v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ hpV_pos⟩ := by
          dsimp [Q]
          have hidx : (⟨(0 + r) % t, Nat.mod_lt _ ht1⟩ : Fin t) = ⟨r, hr_lt⟩ :=
            Fin.ext (by dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hr_lt)
          rw [hidx, hc1]
        have hQu : Q ⟨u, hu_lt⟩ = v ⟨t - 1, by omega⟩ := by
          dsimp [Q, u]
          have hmod_u : ((2 * t - 1 - a - r) % t + r) % t = t - 1 - a := by
            rw [mod_add_mod_l]
            have hadd : 2 * t - 1 - a - r + r = t + (t - 1 - a) := by omega
            rw [hadd, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          have hidx : P ⟨((2 * t - 1 - a - r) % t + r) % t, Nat.mod_lt _ ht1⟩ =
              P ⟨t - 1 - a, by omega⟩ := by
            congr 1; exact Fin.ext hmod_u
          rw [hidx]
          have hm := hW_mod (t - 1 - a) (by omega)
          have hidx2 : (⟨(a + (t - 1 - a)) % pV, Nat.mod_lt _ hpV_pos⟩ : Fin pV) =
              ⟨t - 1, by omega⟩ := by
            apply Fin.ext; dsimp
            have hadd : a + (t - 1 - a) = t - 1 := by omega
            rw [hadd]; exact Nat.mod_eq_of_lt (by omega)
          have hidx3 : (⟨(t - 1 - a) % t, Nat.mod_lt _ ht1⟩ : Fin t) = ⟨t - 1 - a, by omega⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
          rw [hidx2, hidx3] at hm
          exact hm.symm
        have hQcP : Q ⟨(u + a + 1) % t, Nat.mod_lt _ ht1⟩ = v ⟨a, ha⟩ := by
          dsimp [Q, u]
          have hmod_q : (((2 * t - 1 - a - r) % t + a + 1) % t + r) % t = 0 := by
            rw [mod_add_mod_l]
            have h1' : (2 * t - 1 - a - r) % t + a + 1 + r =
                (2 * t - 1 - a - r) % t + (a + 1 + r) := by omega
            rw [h1', mod_add_mod_l]
            have hadd : 2 * t - 1 - a - r + (a + 1 + r) = 2 * t := by omega
            rw [hadd]; exact Nat.mul_mod_left 2 t
          have hidx : P ⟨(((2 * t - 1 - a - r) % t + a + 1) % t + r) % t, Nat.mod_lt _ ht1⟩ =
              P ⟨0, ht1⟩ := by
            congr 1; exact Fin.ext hmod_q
          rw [hidx, ← hcP]
        have hQ1 : ∀ k : Nat, a + 1 ≤ k → (hk : k < t) →
            Q ⟨k, hk⟩ = Q ⟨(k + u) % t, Nat.mod_lt _ ht1⟩ := by
          intro k hk1 hkt
          dsimp [Q]
          let x := k - a - 1
          have hxj : a + x + 1 < t := by dsimp [x]; omega
          have h1_eq := hv_j (a + x) hxj
          have hP_x : P ⟨x, by dsimp [x]; omega⟩ = v ⟨a + x, by dsimp [x]; omega⟩ := by
            dsimp [P, W]
            have hidx : (⟨(a + x) % pV, Nat.mod_lt _ hpV_pos⟩ : Fin pV) =
                ⟨a + x, by dsimp [x]; omega⟩ :=
              Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by dsimp [x]; omega))
            rw [hidx]
          have hmod_lhs : (r + 1 + (a + x)) % t = (k + r) % t := by
            congr 1; dsimp [x]; omega
          have hmod_rhs : ((k + u) % t + r) % t = x := by
            dsimp [u]
            rw [mod_add_mod_l]
            have h1' : k + (2 * t - 1 - a - r) % t + r = (k + r) + (2 * t - 1 - a - r) % t := by omega
            rw [h1', add_mod_mod_r]
            have hadd : k + r + (2 * t - 1 - a - r) = x + 2 * t := by dsimp [x]; omega
            rw [hadd, Nat.add_mul_mod_self_right]
            exact Nat.mod_eq_of_lt (by dsimp [x]; omega)
          have heq := h1_eq.symm.trans hP_x.symm
          have hidx1 : (⟨(r + 1 + (a + x)) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
              ⟨(k + r) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod_lhs)
          have hidx2 : (⟨x, by dsimp [x]; omega⟩ : Fin t) =
              ⟨((k + u) % t + r) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod_rhs.symm)
          rw [hidx1, hidx2] at heq
          exact heq
        have hQ2 : ∀ k : Nat, (hk1 : 1 ≤ k) → (hka : k ≤ a) →
            Q ⟨k, by omega⟩ = Q ⟨k + (t - 1 - a), by omega⟩ := by
          intro k hk1 hka
          dsimp [Q]
          let j := k - 1
          have hj1 : j + 1 < t := by dsimp [j]; omega
          have hj_lt_pV : pV - a + j < pV := by dsimp [j]; omega
          have h1_eq := hv_j j hj1
          have hW_eq := hW_mod (pV - a + j) hj_lt_pV
          have hidx_v : (⟨(a + (pV - a + j)) % pV, Nat.mod_lt _ hpV_pos⟩ : Fin pV) =
              ⟨j, by dsimp [j]; omega⟩ := by
            apply Fin.ext; dsimp
            have hadd : a + (pV - a + j) = pV + j := by dsimp [j] at *; omega
            rw [hadd, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by dsimp [j]; omega)
          rw [hidx_v] at hW_eq
          have hmod_lhs : (r + 1 + j) % t = (k + r) % t := by congr 1; dsimp [j]; omega
          have hmod_rhs : (pV - a + j) % t = (k + (t - 1 - a) + r) % t := by
            have hdvd_pV : t ∣ (pV - r) := Nat.dvd_sub_mod pV
            rcases hdvd_pV with ⟨kp, hkp⟩
            have hmul_pV : t * kp = kp * t := Nat.mul_comm t kp
            have hadd : pV - a + j + t = (k + (t - 1 - a) + r) + kp * t := by
              have := Nat.mod_le pV t
              dsimp [j]; omega
            rw [← Nat.add_mod_right (pV - a + j) t, hadd, Nat.add_mul_mod_self_right]
          have heq := h1_eq.symm.trans hW_eq
          have hidx1 : (⟨(r + 1 + j) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
              ⟨(k + r) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod_lhs)
          have hidx2 : (⟨(pV - a + j) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
              ⟨(k + (t - 1 - a) + r) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod_rhs)
          rw [hidx1, hidx2] at heq
          exact heq
        have hrec := H_cycle_three_colors t (by omega) a u ha_le hu_lt Q hQ1 hQ2
        rw [hQ0, hQu, hQcP] at hrec
        rcases hrec with h12 | h1p | h2p
        · exact Or.inr (Or.inr h12)
        · exact Or.inl h1p.symm
        · exact Or.inr (Or.inl h2p.symm)

/-! ### Part 2: Lightweight UVZ Helpers (`2*d* + 2 ≤ m`), `CloseUVZPair`, and Exclusion -/

private theorem uvz_basic_no_yy {m q dstar : Nat} {X Y : PWord m q}
    (hm : dstar < m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hm⟩)
    {c : Fin q} {s : Nat} : ¬ Blocks1 Y c s := by
  intro hbY
  rcases blocks1_exists_star hbY with ⟨j, hjst⟩
  cases (hstar (.inr j)).mp hjst

private theorem uvz_basic_blocks1_info {m q dstar s : Nat} {X Y : PWord m q}
    (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {c : Fin q} (hb : Blocks1 X c s) :
    s ≤ m - 1 - dstar ∧
    FullMatch1 (uvzV Y dstar (by omega)) s ∧
    ∃ hds : dstar + s < m, X ⟨dstar + s, hds⟩ = .col c := by
  have hminX : ∀ i : Fin m, X i = .star → dstar ≤ slotDist m i := fun i hi => by
    have hu := Sum.inl.inj ((hstar (.inl i)).mp hi)
    have hv := congrArg Fin.val hu
    unfold slotDist
    dsimp at hv
    rw [hv]
    omega
  have hs_le : s ≤ m - 1 - dstar := blocks1_le_sub_dstar hb hminX
  have hds : dstar + s < m := by omega
  have hV : FullMatch1 (uvzV Y dstar (by omega)) s := by
    intro k hk
    rw [uvzV_eq_X huvz (by omega), uvzV_eq_X huvz (by omega)]
    have hrel := hb.2.2.1 (dstar + 1 + k) (by omega)
    have hidx : (⟨dstar + 1 + (k + s), by omega⟩ : Fin m) = ⟨dstar + 1 + k + s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    rcases hrel.2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact heq
    · have hu := Sum.inl.inj ((hstar (.inl _)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
    · have hu := Sum.inl.inj ((hstar (.inl _)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
  have hXcol : X ⟨dstar + s, hds⟩ = .col c := by
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · have hjd : j = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨j, by omega⟩)).mp hst))
      have hidx : (⟨dstar + s, hds⟩ : Fin m) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hcol
    · have hjs : j + s = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨j + s, hj⟩)).mp hst))
      have hrel := (hb.2.2.1 dstar hds).2.2
      have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
      rw [hdst] at hrel
      rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
      · have hu := Sum.inl.inj ((hstar (.inl ⟨dstar + s, hds⟩)).mp heq.symm)
        have hv := congrArg Fin.val hu
        have hs0 := hb.1
        dsimp at hv
        omega
      · exact hc
      · exact absurd hc sym_star_ne_col_sc
  exact ⟨hs_le, hV, hds, hXcol⟩

private theorem uvz_basic_cross_range {m q dstar : Nat} {X Y : PWord m q}
    (hm : dstar < m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hm⟩)
    {c : Fin q} {delta : Int} (hb : BlocksCross X Y c delta) :
    -((m - 1 - dstar : Nat) : Int) ≤ delta ∧ delta ≤ (dstar : Int) := by
  rcases hb.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, _⟩ | ⟨_, hyst⟩⟩
  · have hxd : x = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hx⟩)).mp hxst))
    omega
  · exact absurd ((hstar (.inr ⟨y, hy⟩)).mp hyst) (fun h => by cases h)

private theorem uvz_basic_cross_nonpos_info {m q dstar r : Nat} {X Y : PWord m q}
    (hm : dstar < m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hm⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {c : Fin q} (hr : r ≤ m - 1 - dstar) (hb : BlocksCross X Y c (-(r : Int))) :
    dstar + r < m ∧ Y ⟨dstar + r, by omega⟩ = .col c ∧ FullMatch1 Y (dstar + 1 + r) := by
  have hdr : dstar + r < m := by omega
  have hYc : Y ⟨dstar + r, hdr⟩ = .col c := by
    have hrel := (hb.1 dstar hm (dstar + r) hdr (by omega)).2.2
    have hdst : X ⟨dstar, hm⟩ = .star := (hstar (.inl ⟨dstar, hm⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd ((hstar (.inr ⟨dstar + r, hdr⟩)).mp heq.symm) (fun h => by cases h)
    · exact hc
    · exact absurd hc sym_star_ne_col_sc
  have hfm : FullMatch1 Y (dstar + 1 + r) := by
    intro k hk
    have hXk := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have hrel := (hb.1 (dstar + 1 + k) (by omega) (k + (dstar + 1 + r)) hk (by omega)).2.2
    rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact hXk.symm.trans heq
    · have hu := Sum.inl.inj ((hstar (.inl ⟨dstar + 1 + k, by omega⟩)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
    · exact absurd ((hstar (.inr ⟨k + (dstar + 1 + r), hk⟩)).mp hst) (fun h => by cases h)
  exact ⟨hdr, hYc, hfm⟩

private theorem uvz_basic_cross_pos_info {m q dstar : Nat} {X Y : PWord m q}
    (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {c : Fin q} {delta : Int} (hd_pos : 1 ≤ delta) (hd_le : delta ≤ (dstar : Int))
    (hb : BlocksCross X Y c delta) :
    let d := delta.toNat
    let p := dstar + 1 - d
    1 ≤ p ∧ p ≤ dstar ∧
    (∃ hp_lt : p - 1 < m, Y ⟨p - 1, hp_lt⟩ = .col c) ∧
    (∀ (k : Nat) (hk : k < m - dstar - 1),
      Y ⟨k, by omega⟩ = Y ⟨k + p, by omega⟩) ∧
    FullMatch1 (uvzV Y dstar (by omega)) p ∧
    (∀ (k : Nat) (hk : k + 1 < p),
      X ⟨dstar + 1 - p + k, by omega⟩ = Y ⟨k, by omega⟩) := by
  dsimp
  let d := delta.toNat
  let p := dstar + 1 - d
  have hp1 : 1 ≤ p := by dsimp [p, d]; omega
  have hpd : p ≤ dstar := by dsimp [p, d]; omega
  have hp_lt : p - 1 < m := by omega
  have hYc : Y ⟨p - 1, hp_lt⟩ = .col c := by
    have hrel := (hb.1 dstar (by omega) (p - 1) hp_lt (by dsimp [p, d]; omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd ((hstar (.inr ⟨p - 1, hp_lt⟩)).mp heq.symm) (fun h => by cases h)
    · exact hc
    · exact absurd hc sym_star_ne_col_sc
  have hshift : ∀ (k : Nat) (hk : k < m - dstar - 1),
      Y ⟨k, by omega⟩ = Y ⟨k + p, by omega⟩ := by
    intro k hk
    have hXk := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have hrel := (hb.1 (dstar + 1 + k) (by omega) (k + p) (by omega) (by dsimp [p, d]; omega)).2.2
    rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact hXk.symm.trans heq
    · have hu := Sum.inl.inj ((hstar (.inl ⟨dstar + 1 + k, by omega⟩)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
    · exact absurd ((hstar (.inr ⟨k + p, by omega⟩)).mp hst) (fun h => by cases h)
  have hVfm : FullMatch1 (uvzV Y dstar (by omega)) p := fun k hk => hshift k (by omega)
  have hUV : ∀ (k : Nat) (hk : k + 1 < p),
      X ⟨dstar + 1 - p + k, by omega⟩ = Y ⟨k, by omega⟩ := by
    intro k hk
    have hrel := (hb.1 (dstar + 1 - p + k) (by omega) k (by omega) (by dsimp [p, d]; omega)).2.2
    rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact heq
    · have hu := Sum.inl.inj ((hstar (.inl ⟨dstar + 1 - p + k, by omega⟩)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
    · exact absurd ((hstar (.inr ⟨k, by omega⟩)).mp hst) (fun h => by cases h)
  exact ⟨hp1, hpd, ⟨hp_lt, hYc⟩, hshift, hVfm, hUV⟩

private theorem uvz_basic_xy_pos_at_most_one {m q dstar : Nat} {X Y : PWord m q}
    (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {ca cb : Fin q} {d₁ d₂ : Int}
    (hd1_lo : 1 ≤ d₁) (hd1_hi : d₁ ≤ (dstar : Int))
    (hd2_lo : 1 ≤ d₂) (hd2_hi : d₂ ≤ (dstar : Int))
    (hba : BlocksCross X Y ca d₁) (hbb : BlocksCross X Y cb d₂) : ca = cb := by
  by_cases heq_d : d₁ = d₂
  · subst heq_d
    exact blocksCross_same_eq_col hba hbb
  · suffices hordered : ∀ {ca' cb' : Fin q} {da db : Int},
        1 ≤ da → da ≤ (dstar : Int) → 1 ≤ db → db ≤ (dstar : Int) → da < db →
        BlocksCross X Y ca' da → BlocksCross X Y cb' db → ca' = cb' by
      rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
      · exact hordered hd1_lo hd1_hi hd2_lo hd2_hi hlt hba hbb
      · exact absurd heq heq_d
      · exact (hordered hd2_lo hd2_hi hd1_lo hd1_hi hgt hbb hba).symm
    intro ca' cb' da db hda_lo hda_hi hdb_lo hdb_hi hlt hbA hbB
    let L := m - dstar - 1
    let p₁ := dstar + 1 - da.toNat
    let p₂ := dstar + 1 - db.toNat
    rcases uvz_basic_cross_pos_info hm hstar huvz hda_lo hda_hi hbA with
      ⟨hp1_pos, hp1_le, ⟨hpa, hYa⟩, hsh1, _, _⟩
    rcases uvz_basic_cross_pos_info hm hstar huvz hdb_lo hdb_hi hbB with
      ⟨hp2_pos, hp2_le, ⟨hpb, hYb⟩, hsh2, _, _⟩
    have hp_lt : p₂ < p₁ := by dsimp [p₁, p₂]; omega
    have hLp2_le : L + p₂ ≤ m := by dsimp [L, p₂]; omega
    let W : PWord (L + p₂) q := fun k => Y ⟨k.val, by omega⟩
    have hW1 : FullMatch1 W p₁ := fun k hk => hsh1 k (by omega)
    have hW2 : FullMatch1 W p₂ := fun k hk => hsh2 k (by omega)
    have hlen : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ L + p₂ := by dsimp [L, p₁, p₂]; omega
    have hfw := fullMatch1_fine_wilf hW1 hW2 hp1_pos hp2_pos hlen
    let g := Nat.gcd p₁ p₂
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left p₂ hp1_pos
    have hg_le_p1 : g ≤ p₁ := Nat.le_of_dvd hp1_pos (Nat.gcd_dvd_left p₁ p₂)
    have hg_le_p2 : g ≤ p₂ := Nat.le_of_dvd hp2_pos (Nat.gcd_dvd_right p₁ p₂)
    have hmod_p1 := period_on_fin_eq_mod hg0 (by omega) W hfw (p₁ - 1) (by omega)
    have hmod_p2 := period_on_fin_eq_mod hg0 (by omega) W hfw (p₂ - 1) (by omega)
    have hdvd_diff : g ∣ (p₁ - p₂) := Nat.dvd_sub (Nat.gcd_dvd_left p₁ p₂) (Nat.gcd_dvd_right p₁ p₂)
    rcases hdvd_diff with ⟨t, ht⟩
    have hmod_eq : (p₁ - 1) % g = (p₂ - 1) % g := by
      have hadd : p₁ - 1 = (p₂ - 1) + t * g := by
        have hmul : g * t = t * g := Nat.mul_comm g t
        omega
      rw [hadd, Nat.add_mul_mod_self_right]
    have hidx_eq : (⟨(p₁ - 1) % g, by have := Nat.mod_lt (p₁ - 1) hg0; omega⟩ : Fin (L + p₂)) =
        ⟨(p₂ - 1) % g, by have := Nat.mod_lt (p₂ - 1) hg0; omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
    have hW_eq : W ⟨p₁ - 1, by omega⟩ = W ⟨p₂ - 1, by omega⟩ := by
      rw [hmod_p1, hidx_eq, ← hmod_p2]
    have hY_eq : Y ⟨p₁ - 1, hpa⟩ = Y ⟨p₂ - 1, hpb⟩ := hW_eq
    rw [hYa, hYb] at hY_eq
    exact sym_col_inj_sc hY_eq

private theorem blocksCross_XV_of_blocks1 {m q dstar s : Nat} {X Y : PWord m q}
    (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {c : Fin q} (hs_lo : dstar + 1 ≤ s) (_hs_hi : s ≤ m - 1 - dstar)
    (hb : Blocks1 X c s) :
    BlocksCross X (uvzV Y dstar (by omega)) c (-((s - dstar - 1 : Nat) : Int)) := by
  rcases uvz_basic_blocks1_info hm hstar huvz hb with ⟨_, _, hds, hXc⟩
  constructor
  · intro x hx y hy hrel
    have hxs_lt : x + s < m := by omega
    have hVy : uvzV Y dstar (by omega) ⟨y, hy⟩ = X ⟨x + s, hxs_lt⟩ := by
      rw [uvzV_eq_X huvz (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [hVy]
    exact hb.2.2.1 x hxs_lt
  · refine ⟨dstar, by omega, s - 1, by omega, by omega, Or.inl ?_⟩
    have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    have hVa : uvzV Y dstar (by omega) ⟨s - 1, by omega⟩ = .col c := by
      rw [uvzV_eq_X huvz (by omega)]
      have hidx : (⟨dstar + 1 + (s - 1), by omega⟩ : Fin m) = ⟨dstar + s, hds⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact hXc
    exact ⟨hdst, hVa⟩

private theorem blocksCross_XV_of_cross {m q dstar r : Nat} {X Y : PWord m q}
    (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {c : Fin q} (hr_lt : dstar + r < m - dstar - 1) (hb : BlocksCross X Y c (-(r : Int))) :
    BlocksCross X (uvzV Y dstar (by omega)) c (-(r : Int)) := by
  rcases uvz_basic_cross_nonpos_info (by omega) hstar huvz (by omega) hb with ⟨hdr, hYc, _⟩
  constructor
  · intro x hx y hy hrel
    exact hb.1 x hx y (by omega) hrel
  · refine ⟨dstar, by omega, dstar + r, hr_lt, by omega, Or.inl ?_⟩
    exact ⟨(hstar (.inl ⟨dstar, by omega⟩)).mpr rfl, hYc⟩

/-- A close `UVZ`-pair of span `p` (`1 ≤ p ≤ d*`) between colours `ca` and `cb`. -/
private structure CloseUVZPair {m q : Nat} (X Y : PWord m q) (dstar p : Nat)
    (ca cb : Fin q) : Prop where
  hp1 : 1 ≤ p
  hpd : p ≤ dstar
  hm : 2 * dstar + 2 ≤ m
  hU : ∀ x : Nat, (hx : x + p < dstar) → X ⟨x, by omega⟩ = X ⟨x + p, by omega⟩
  hca : X ⟨dstar - p, by omega⟩ = .col ca
  hUV : ∀ k : Nat, (hk : k + 1 < p) →
    X ⟨dstar + 1 - p + k, by omega⟩ = Y ⟨k, by omega⟩
  hcb : Y ⟨p - 1, by omega⟩ = .col cb

private theorem pairRel_eq_of_nonstar {q : Nat} {c : Fin q} {x y : Sym q}
    (hx : x ≠ .star) (hy : y ≠ .star)
    (h : x = y ∨ (x = .star ∧ y = .col c) ∨ (x = .col c ∧ y = .star)) :
    x = y := by
  rcases h with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd hst hx
  · exact absurd hst hy

private theorem closeUVZPair_of_cross_XY {m q dstar r₁ r₂ : Nat} {X Y : PWord m q}
    {ca cb : Fin q}
    (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (_huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hr12 : r₁ < r₂) (hr2_le : r₂ ≤ m - 1 - dstar) (hdiff : r₂ - r₁ ≤ dstar)
    (hb1 : BlocksCross X Y ca (-(r₁ : Int))) (hb2 : BlocksCross X Y cb (-(r₂ : Int))) :
    CloseUVZPair X Y dstar (r₂ - r₁) ca cb := by
  rcases uvz_basic_cross_nonpos_info (by omega) hstar _huvz (by omega) hb1 with ⟨hdr1, hYc1, hfm1⟩
  rcases uvz_basic_cross_nonpos_info (by omega) hstar _huvz hr2_le hb2 with ⟨hdr2, hYc2, _⟩
  have hX_ns : ∀ (x : Nat) (hx : x < dstar), X ⟨x, by omega⟩ ≠ .star := by
    intro x hx hst
    have hu := Sum.inl.inj ((hstar (.inl ⟨x, by omega⟩)).mp hst)
    have hv := congrArg Fin.val hu; dsimp at hv; omega
  have hY_ns : ∀ (y : Nat) (hy : y < m), Y ⟨y, hy⟩ ≠ .star := by
    intro y hy hst
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  refine ⟨by omega, hdiff, hm, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have heq2 := (hb2.1 x (by omega) (x + r₂) (by omega) (by omega)).2.2
    have hX1 : X ⟨x, by omega⟩ = Y ⟨x + r₂, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns x (by omega)) (hY_ns _ _) heq2
    have hxp_lt : x + (r₂ - r₁) < dstar := hx
    have heq1 := (hb1.1 (x + (r₂ - r₁)) (by omega) (x + r₂) (by omega) (by omega)).2.2
    have hX2 : X ⟨x + (r₂ - r₁), by omega⟩ = Y ⟨x + r₂, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns (x + (r₂ - r₁)) hxp_lt) (hY_ns _ _) heq1
    exact hX1.trans hX2.symm
  · have hdp : dstar - (r₂ - r₁) < dstar := by omega
    have heq2 := (hb2.1 (dstar - (r₂ - r₁)) (by omega) (dstar + r₁) hdr1 (by omega)).2.2
    have hX1 : X ⟨dstar - (r₂ - r₁), by omega⟩ = Y ⟨dstar + r₁, hdr1⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ hdp) (hY_ns _ hdr1) heq2
    exact hX1.trans hYc1
  · intro k hk
    have hx_lt : dstar + 1 - (r₂ - r₁) + k < dstar := by omega
    have heq2 := (hb2.1 (dstar + 1 - (r₂ - r₁) + k) (by omega) (k + (dstar + 1 + r₁))
      (by omega) (by omega)).2.2
    have hX1 : X ⟨dstar + 1 - (r₂ - r₁) + k, by omega⟩ = Y ⟨k + (dstar + 1 + r₁), by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ hx_lt) (hY_ns _ _) heq2
    have hY_eq := (hfm1 k (by omega)).symm
    exact hX1.trans hY_eq
  · have hY_eq := hfm1 (r₂ - r₁ - 1) (by omega)
    have hidx : (⟨r₂ - r₁ - 1 + (dstar + 1 + r₁), by omega⟩ : Fin m) = ⟨dstar + r₂, hdr2⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hYc2] at hY_eq
    exact hY_eq

private theorem closeUVZPair_of_cross_XV {m q dstar a₁ a₂ : Nat} {X Y : PWord m q}
    {ca cb : Fin q}
    (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (ha12 : a₁ < a₂) (ha2_le : a₂ ≤ m - dstar - 1 - dstar - 1) (hdiff : a₂ - a₁ ≤ dstar)
    (hb1 : BlocksCross X (uvzV Y dstar (by omega)) ca (-(a₁ : Int)))
    (hb2 : BlocksCross X (uvzV Y dstar (by omega)) cb (-(a₂ : Int))) :
    CloseUVZPair X Y dstar (a₂ - a₁) ca cb := by
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < m), X ⟨x, hxm⟩ ≠ .star := by
    intro x hx hxm hst
    have hu := Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst)
    have hv := congrArg Fin.val hu; dsimp at hv; exact hx hv
  have hV_ns : ∀ (y : Nat) (hy : y < m - dstar - 1), uvzV Y dstar (by omega) ⟨y, hy⟩ ≠ .star := by
    intro y hy hst
    cases (hstar (.inr ⟨y, by omega⟩)).mp hst
  have hVa1 : uvzV Y dstar (by omega) ⟨dstar + a₁, by omega⟩ = .col ca := by
    have hrel := (hb1.1 dstar (by omega) (dstar + a₁) (by omega) (by omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd heq.symm (hV_ns _ _)
    · exact hc
    · exact absurd hc sym_star_ne_col_sc
  have hVa2 : uvzV Y dstar (by omega) ⟨dstar + a₂, by omega⟩ = .col cb := by
    have hrel := (hb2.1 dstar (by omega) (dstar + a₂) (by omega) (by omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd heq.symm (hV_ns _ _)
    · exact hc
    · exact absurd hc sym_star_ne_col_sc
  refine ⟨by omega, hdiff, hm, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have heq2 := (hb2.1 x (by omega) (x + a₂) (by omega) (by omega)).2.2
    have hX1 : X ⟨x, by omega⟩ = uvzV Y dstar (by omega) ⟨x + a₂, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns x (by omega) _) (hV_ns _ _) heq2
    have heq1 := (hb1.1 (x + (a₂ - a₁)) (by omega) (x + a₂) (by omega) (by omega)).2.2
    have hX2 : X ⟨x + (a₂ - a₁), by omega⟩ = uvzV Y dstar (by omega) ⟨x + a₂, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns (x + (a₂ - a₁)) (by omega) _) (hV_ns _ _) heq1
    exact hX1.trans hX2.symm
  · have heq2 := (hb2.1 (dstar - (a₂ - a₁)) (by omega) (dstar + a₁) (by omega) (by omega)).2.2
    have hX1 : X ⟨dstar - (a₂ - a₁), by omega⟩ = uvzV Y dstar (by omega) ⟨dstar + a₁, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hV_ns _ _) heq2
    exact hX1.trans hVa1
  · intro k hk
    have heq2 := (hb2.1 (dstar + 1 - (a₂ - a₁) + k) (by omega) (dstar + 1 + a₁ + k)
      (by omega) (by omega)).2.2
    have hX1 : X ⟨dstar + 1 - (a₂ - a₁) + k, by omega⟩ =
        uvzV Y dstar (by omega) ⟨dstar + 1 + a₁ + k, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hV_ns _ _) heq2
    have heq1 := (hb1.1 (dstar + 1 + k) (by omega) (dstar + 1 + a₁ + k)
      (by omega) (by omega)).2.2
    have hX2 : X ⟨dstar + 1 + k, by omega⟩ =
        uvzV Y dstar (by omega) ⟨dstar + 1 + a₁ + k, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns (dstar + 1 + k) (by omega) _) (hV_ns _ _) heq1
    have hXY := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    exact hX1.trans (hX2.symm.trans hXY)
  · have hXY := (huvz.2 (dstar + (a₂ - a₁)) (by omega) (a₂ - a₁ - 1) (by omega) (by omega)).symm
    have heq1 := (hb1.1 (dstar + (a₂ - a₁)) (by omega) (dstar + a₂) (by omega) (by omega)).2.2
    have hX2 : X ⟨dstar + (a₂ - a₁), by omega⟩ = uvzV Y dstar (by omega) ⟨dstar + a₂, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hV_ns _ _) heq1
    exact hXY.trans (hX2.trans hVa2)

private theorem uvz_two_close_pairs_contra {m q dstar p t : Nat} {X Y : PWord m q}
    {c₁ c₂ c₃ c₄ : Fin q}
    (hp : CloseUVZPair X Y dstar p c₁ c₂)
    (ht : CloseUVZPair X Y dstar t c₃ c₄) :
    c₁ = c₃ ∨ c₂ = c₃ ∨ c₁ = c₄ := by
  have hp1 := hp.hp1; have hpd := hp.hpd; have hm := hp.hm
  have ht1 := ht.hp1; have htd := ht.hpd
  by_cases hpt : p = t
  · subst t
    have heq := hp.hca.symm.trans ht.hca
    exact Or.inl (sym_col_inj_sc heq)
  · by_cases hlt : p < t
    · have h1 := ht.hca
      have h2 := hp.hU (dstar - t) (by omega)
      have h3 := ht.hUV (p - 1) (by omega)
      have hidx : (⟨dstar - t + p, by omega⟩ : Fin m) =
          ⟨dstar + 1 - t + (p - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, h3, hp.hcb] at h2
      exact Or.inr (Or.inl (sym_col_inj_sc (h2.symm.trans h1)))
    · have htl : t < p := by omega
      have h1 := hp.hca
      have h2 := ht.hU (dstar - p) (by omega)
      have h3 := hp.hUV (t - 1) (by omega)
      have hidx : (⟨dstar - p + t, by omega⟩ : Fin m) =
          ⟨dstar + 1 - p + (t - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, h3, ht.hcb] at h2
      exact Or.inr (Or.inr (sym_col_inj_sc (h1.symm.trans h2)))

private theorem uvz_xy_pos_close_pair_contra {m q dstar t : Nat} {X Y : PWord m q}
    {cXY c₃ c₄ : Fin q} {delta : Int}
    (hpair : CloseUVZPair X Y dstar t c₃ c₄)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by have := hpair.hm; omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hd_pos : 1 ≤ delta) (hd_le : delta ≤ (dstar : Int))
    (hbXY : BlocksCross X Y cXY delta) :
    cXY = c₄ ∨ c₃ = c₄ := by
  have hm := hpair.hm
  have htd := hpair.hpd
  rcases uvz_basic_cross_pos_info hm hstar huvz hd_pos hd_le hbXY with
    ⟨hp1, hpd, ⟨hp_lt, hYp⟩, hshV, hVfm, hUVp⟩
  let p := dstar + 1 - delta.toNat
  have hp_def : p = dstar + 1 - delta.toNat := rfl
  by_cases hpt : p = t
  · have hidx : (⟨p - 1, hp_lt⟩ : Fin m) = ⟨t - 1, by dsimp [p] at *; omega⟩ :=
      Fin.ext (by dsimp [p] at *; omega)
    have hYp' : Y ⟨t - 1, by dsimp [p] at *; omega⟩ = .col cXY := hidx ▸ hYp
    exact Or.inl (sym_col_inj_sc (hYp'.symm.trans hpair.hcb))
  · by_cases hlt : p < t
    · -- `p < t`: pure rotation by `+t` on `Fin p` hits break `p - 1`!
      let h : Fin p → Sym q := fun r => Y ⟨r.val, by dsimp [p] at *; omega⟩
      have hV_mod : ∀ (k : Nat) (hk : k < m - dstar - 1),
          Y ⟨k, by omega⟩ = h ⟨k % p, Nat.mod_lt k hp1⟩ :=
        fun k hk => period_on_fin_eq_mod hp1 (by dsimp [p] at *; omega) (uvzV Y dstar (by omega)) hVfm k hk
      have hrot : ∀ z : Nat, (hz : z < p) → z ≠ p - 1 →
          h ⟨z, hz⟩ = h ⟨(z + t) % p, Nat.mod_lt _ hp1⟩ := by
        intro z hz hne
        have hz1 : z + 1 < p := by omega
        have h1_eq := (hUVp z hz1).symm
        have h2_eq := hpair.hUV (t - p + z) (by dsimp [p] at *; omega)
        have hidx : (⟨dstar + 1 - p + z, by dsimp [p] at *; omega⟩ : Fin m) =
            ⟨dstar + 1 - t + (t - p + z), by omega⟩ := Fin.ext (by dsimp [p]; omega)
        rw [hidx, h2_eq] at h1_eq
        have hmY := hV_mod (t - p + z) (by dsimp [p] at *; omega)
        have hmod : (t - p + z) % p = (z + t) % p := by
          have h' := Nat.add_mod_left p (t - p + z)
          have hadd : p + (t - p + z) = z + t := by omega
          rw [hadd] at h'
          exact h'.symm
        have hidx2 : (⟨(t - p + z) % p, Nat.mod_lt _ hp1⟩ : Fin p) =
            ⟨(z + t) % p, Nat.mod_lt _ hp1⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx2] at hmY
        exact h1_eq.trans hmY
      have hpr := pure_rotation_hits_break hp1 h t (p - 1) (by dsimp [p] at *; omega) hrot
      have hYt := hV_mod (t - 1) (by omega)
      have hidx_mod : (⟨(t - 1) % p, Nat.mod_lt _ hp1⟩ : Fin p) =
          ⟨((p - 1) + t) % p, Nat.mod_lt _ hp1⟩ := by
        apply Fin.ext; dsimp
        have h' := Nat.add_mod_right (t - 1) p
        have hadd : t - 1 + p = (p - 1) + t := by dsimp [p] at *; omega
        rw [hadd] at h'
        exact h'.symm
      rw [hidx_mod] at hYt
      have hc4_eq : Y ⟨p - 1, hp_lt⟩ = .col c₄ := by
        change h ⟨p - 1, by dsimp [p] at *; omega⟩ = .col c₄
        rw [← hpr, ← hYt, hpair.hcb]
      exact Or.inl (sym_col_inj_sc (hYp.symm.trans hc4_eq))
    · -- `t < p`: pure rotation by `+(t - p % t)` on `Fin t` hits break `0`!
      have htp : t < p := by dsimp [p] at *; omega
      have ht1 : 1 ≤ t := hpair.hp1
      let h : Fin t → Sym q := fun r => X ⟨dstar - t + r.val, by omega⟩
      have hU_rev : ∀ (k : Nat) (hk : k < dstar),
          X ⟨dstar - 1 - k, by omega⟩ = h ⟨(dstar - 1 - k + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk
          by_cases hk_lt : k < t
          · have hlt_t : dstar - 1 - k - (dstar - t) < t := by omega
            have hmod_x : (dstar - 1 - k + t - (dstar - t) % t) % t = dstar - 1 - k - (dstar - t) := by
              have hdvd : t ∣ ((dstar - t) - (dstar - t) % t) := Nat.dvd_sub_mod (dstar - t)
              rcases hdvd with ⟨kd, hkd⟩
              have hmul_kd : t * kd = kd * t := Nat.mul_comm t kd
              have hle_m := Nat.mod_le (dstar - t) t
              have hadd : dstar - 1 - k + t - (dstar - t) % t =
                  (dstar - 1 - k - (dstar - t)) + (kd + 1) * t := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hadd, Nat.add_mul_mod_self_right]
              exact Nat.mod_eq_of_lt hlt_t
            have hidx1 : (⟨(dstar - 1 - k + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
                ⟨dstar - 1 - k - (dstar - t), hlt_t⟩ := Fin.ext (by dsimp; exact hmod_x)
            rw [hidx1]
            dsimp [h]
            congr 1; exact Fin.ext (by dsimp; omega)
          · have hstep := hpair.hU (dstar - 1 - k) (by omega)
            have hih := ih (k - t) (by omega) (by omega)
            have hidx_l : (⟨dstar - 1 - k + t, by omega⟩ : Fin m) = ⟨dstar - 1 - (k - t), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx_l] at hstep
            have hmod : (dstar - 1 - (k - t) + t - (dstar - t) % t) % t =
                (dstar - 1 - k + t - (dstar - t) % t) % t := by
              have hle_m := Nat.mod_le (dstar - t) t
              have hlt_m := Nat.mod_lt (dstar - t) ht1
              have hadd : dstar - 1 - (k - t) + t - (dstar - t) % t =
                  (dstar - 1 - k + t - (dstar - t) % t) + t := by omega
              rw [hadd, Nat.add_mod_right]
            have hidx : (⟨(dstar - 1 - (k - t) + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
                ⟨(dstar - 1 - k + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ :=
              Fin.ext (by dsimp; exact hmod)
            rw [hidx] at hih
            exact hstep.trans hih
      have hU_mod : ∀ (x : Nat) (hx : x < dstar),
          X ⟨x, by omega⟩ = h ⟨(x + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ := by
        intro x hx
        have hr := hU_rev (dstar - 1 - x) (by omega)
        have hsub : dstar - 1 - (dstar - 1 - x) = x := by omega
        have hidx1 : (⟨dstar - 1 - (dstar - 1 - x), by omega⟩ : Fin m) = ⟨x, by omega⟩ :=
          Fin.ext (by dsimp; exact hsub)
        have hidx2 : (⟨(dstar - 1 - (dstar - 1 - x) + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
            ⟨(x + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ := by
          apply Fin.ext; dsimp; rw [hsub]
        rw [hidx1, hidx2] at hr
        exact hr
      have hX_shift : ∀ (y : Nat) (hy : y < t),
          X ⟨dstar + 1 - p + y, by dsimp [p] at *; omega⟩ =
            h ⟨(y + 1 + t - p % t) % t, Nat.mod_lt _ ht1⟩ := by
        intro y hy
        have hx_lt : dstar + 1 - p + y < dstar := by dsimp [p] at *; omega
        have hm := hU_mod (dstar + 1 - p + y) hx_lt
        have hmod : (dstar + 1 - p + y + t - (dstar - t) % t) % t = (y + 1 + t - p % t) % t := by
          have hdvd_d : t ∣ ((dstar - t) - (dstar - t) % t) := Nat.dvd_sub_mod (dstar - t)
          have hdvd_p : t ∣ (p - p % t) := Nat.dvd_sub_mod p
          rcases hdvd_d with ⟨kd, hkd⟩
          rcases hdvd_p with ⟨kp, hkp⟩
          have hmul_kd : t * kd = kd * t := Nat.mul_comm t kd
          have hmul_kp : t * kp = kp * t := Nat.mul_comm t kp
          have hle_d := Nat.mod_le (dstar - t) t
          have hle_p := Nat.mod_le p t
          have hlt_p := Nat.mod_lt p ht1
          have hlt_d := Nat.mod_lt (dstar - t) ht1
          have hadd1 : dstar + 1 - p + y + t - (dstar - t) % t + kp * t =
              (y + 1 + t - p % t) + (kd + 1) * t := by
            rw [Nat.add_mul, Nat.one_mul]; dsimp [p] at *; omega
          rw [← Nat.add_mul_mod_self_right _ kp t, hadd1, Nat.add_mul_mod_self_right]
        have hidx : (⟨(dstar + 1 - p + y + t - (dstar - t) % t) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
            ⟨(y + 1 + t - p % t) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx] at hm
        exact hm
      let step := (t - p % t) % t
      have hrot : ∀ z : Nat, (hz : z < t) → z ≠ 0 →
          h ⟨z, hz⟩ = h ⟨(z + step) % t, Nat.mod_lt _ ht1⟩ := by
        intro z hz hne
        let j := z - 1
        have h1_eq := hpair.hUV j (by dsimp [j]; omega)
        have hX_lhs : h ⟨z, hz⟩ = X ⟨dstar + 1 - t + j, by dsimp [j]; omega⟩ := by
          dsimp [h, j]; congr 1; exact Fin.ext (by dsimp; omega)
        have h2_eq := (hUVp j (by dsimp [p, j] at *; omega)).symm
        have h3_eq := hX_shift j (by dsimp [j]; omega)
        have hmod : (j + 1 + t - p % t) % t = (z + step) % t := by
          dsimp [step, j]
          have hlt_p := Nat.mod_lt p ht1
          rw [add_mod_mod_r]
          congr 1; omega
        have hidx : (⟨(j + 1 + t - p % t) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
            ⟨(z + step) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx] at h3_eq
        exact hX_lhs.trans (h1_eq.trans (h2_eq.trans h3_eq))
      have hpr := pure_rotation_hits_break ht1 h step 0 ht1 hrot
      have hX_t1 := hUVp (t - 1) (by dsimp [p] at *; omega)
      have hX_sh := hX_shift (t - 1) (by omega)
      have hmod0 : ((0 + step) % t) = ((t - 1 + 1 + t - p % t) % t) := by
        dsimp [step]
        have hlt_p := Nat.mod_lt p ht1
        rw [Nat.zero_add, Nat.mod_mod]
        have hadd : t - 1 + 1 + t - p % t = (t - p % t) + t := by omega
        rw [hadd, Nat.add_mod_right]
      have hidx0 : (⟨(0 + step) % t, Nat.mod_lt _ ht1⟩ : Fin t) =
          ⟨(t - 1 + 1 + t - p % t) % t, Nat.mod_lt _ ht1⟩ := Fin.ext (by dsimp; exact hmod0)
      have hc4_eq : Y ⟨t - 1, by omega⟩ = h ⟨0, ht1⟩ := by
        rw [← hX_t1, hX_sh, ← hidx0, hpr]
      have hc3_eq : h ⟨0, ht1⟩ = .col c₃ := hpair.hca
      exact Or.inr (sym_col_inj_sc (hc3_eq.symm.trans (hc4_eq.symm.trans hpair.hcb)))

/-! ### Part 3: Core 1a (`1 ≤ pV ≤ d*`), `blk0` vs Close Pair, and Core 1c (Case 3) -/

private theorem cross_neg_window_at_most_two {mX mY q dstar lo hi : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hYle : mY ≤ mX)
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    {ca cb cc : Fin q}
    (ha : ∃ r, lo ≤ r ∧ r ≤ hi ∧ BlocksCross X Y ca (-(r : Int)))
    (hb : ∃ r, lo ≤ r ∧ r ≤ hi ∧ BlocksCross X Y cb (-(r : Int)))
    (hc : ∃ r, lo ≤ r ∧ r ≤ hi ∧ BlocksCross X Y cc (-(r : Int)))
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
      · have hra_ne_rb : ra ≠ rb := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
        have hra_ne_rc : ra ≠ rc := fun h => hac (blocksCross_same_eq_col hba (h ▸ hbc))
        have hrb_ne_rc : rb ≠ rc := fun h => hbc_eq (blocksCross_same_eq_col hbb (h ▸ hbc))
        suffices h3 : ∀ {xa xb xc : Fin q} {s1 s2 s3 : Nat},
            lo ≤ s1 → s1 < s2 → s2 < s3 → s3 ≤ hi →
            xa ≠ xb → xa ≠ xc → xb ≠ xc →
            BlocksCross X Y xa (-(s1 : Int)) →
            BlocksCross X Y xb (-(s2 : Int)) →
            BlocksCross X Y xc (-(s3 : Int)) → False by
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

private theorem uvz_short_pV_bucket0_eq {m q dstar pV : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hpV_pos : 1 ≤ pV) (hpV_le : pV ≤ dstar)
    (hV : FullMatch1 (uvzV Y dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by omega)) r → pV ≤ r)
    {c cP : Fin q} (hXP : X ⟨dstar - pV, by omega⟩ = .col cP)
    (hw : (∃ s, Blocks1 X c s) ∨ (∃ r, dstar + r < m - dstar - 1 ∧ BlocksCross X Y c (-(r : Int)))) :
    c = cP := by
  let L := m - dstar - 1
  have hL_def : L = m - dstar - 1 := rfl
  rcases hw with ⟨s, hbX⟩ | ⟨r, hr_lt, hbC⟩
  · rcases uvz_basic_blocks1_info hm hstar huvz hbX with ⟨hs_le, hVs, hds, hXc⟩
    have hs_ge : pV ≤ s := by
      by_cases hs_lt : s < L
      · exact hmin_V s hbX.1 hs_lt hVs
      · dsimp [L] at *; omega
    by_cases hs_eq : s = pV
    · subst s
      have hrel := (hbX.2.2.1 (dstar - pV) (by omega)).2.2
      have hidx : (⟨dstar - pV + pV, by omega⟩ : Fin m) = ⟨dstar, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
      rw [hXP, hidx, hdst] at hrel
      rcases hrel with heq | ⟨hc, _⟩ | ⟨hc, _⟩
      · exact absurd heq sym_col_ne_star_sc
      · exact absurd hc sym_col_ne_star_sc
      · exact (sym_col_inj_sc hc).symm
    · have hs_gt : pV < s := by omega
      have hVp := hV (s - 1 - pV) (by omega)
      rw [uvzV_eq_X huvz (by omega), uvzV_eq_X huvz (by omega)] at hVp
      have hidx1 : (⟨dstar + 1 + (s - 1 - pV), by omega⟩ : Fin m) =
          ⟨dstar - pV + s, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (s - 1 - pV + pV), by omega⟩ : Fin m) =
          ⟨dstar + s, hds⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2, hXc] at hVp
      have hrel := (hbX.2.2.1 (dstar - pV) (by omega)).2.2
      rw [hXP, hVp] at hrel
      rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
      · exact (sym_col_inj_sc heq).symm
      · exact absurd hst sym_col_ne_star_sc
      · exact absurd hst sym_col_ne_star_sc
  · rcases uvz_basic_cross_nonpos_info (by omega) hstar huvz (by omega) hbC with ⟨hdr, hYc, _⟩
    have hVp := hV (dstar + r - pV) (by omega)
    dsimp [uvzV] at hVp
    have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hYc] at hVp
    have hrel := (hbC.1 (dstar - pV) (by omega) (dstar + r - pV) (by omega) (by omega)).2.2
    rw [hXP, hVp] at hrel
    rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact (sym_col_inj_sc heq).symm
    · exact absurd hst sym_col_ne_star_sc
    · exact absurd hst sym_col_ne_star_sc

/-- Core 1a (`1 ≤ pV ≤ d*`): any minimal period `1 ≤ pV ≤ d*` of `V` bounds the number
    of blocked colours to at most `3` (even at `m = 2*d* + 2` and without `Reach2`). -/
private theorem uvz_short_pV_at_most_three {m q dstar pV : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hpV_pos : 1 ≤ pV) (hpV_le : pV ≤ dstar)
    (hV : FullMatch1 (uvzV Y dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by omega)) r → pV ≤ r)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  let L := m - dstar - 1
  have hnotst : X ⟨dstar - pV, by omega⟩ ≠ .star := by
    intro hst
    have hv := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨dstar - pV, by omega⟩)).mp hst))
    dsimp at hv; omega
  have hminX : ∀ u : VSlot m m, pairAt X Y u = .star → dstar ≤ vslotDist2 m m u := by
    intro u hu
    rw [(hstar u).mp hu]; dsimp [vslotDist2, slotDist]; omega
  let P₁ (c : Fin q) : Prop := ∃ delta : Int, 1 ≤ delta ∧ delta ≤ (dstar : Int) ∧ BlocksCross X Y c delta
  let P₂ (c : Fin q) : Prop := ∃ r : Nat, L - dstar ≤ r ∧ r ≤ L ∧ BlocksCross X Y c (-(r : Int))
  have h1_le1 : ∀ a b, P₁ a → P₁ b → a = b := by
    rintro ca cb ⟨da, ha1, ha2, hba⟩ ⟨db, hb1', hb2', hbb⟩
    exact uvz_basic_xy_pos_at_most_one hm hstar huvz ha1 ha2 hb1' hb2' hba hbb
  have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
    fun _ _ _ ha hb hc => cross_neg_window_at_most_two (Nat.le_refl m) hminX ha hb hc (by dsimp [L]; omega)
  have hkill : ∀ {c_xy ca cb : Fin q}, c_xy ≠ ca → c_xy ≠ cb → ca ≠ cb →
      P₁ c_xy → P₂ ca → P₂ cb → False := by
    rintro c_xy ca cb hxa hxb hab ⟨d_xy, h1d, h2d, hbXY⟩ ⟨ra, hra1, hra2, hba⟩ ⟨rb, hrb1, hrb2, hbb⟩
    have hne : ra ≠ rb := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
    rcases Nat.lt_trichotomy ra rb with hlt | heq | hgt
    · have hpair := closeUVZPair_of_cross_XY hm hstar huvz hlt (by dsimp [L] at hrb2; omega)
        (by dsimp [L] at *; omega) hba hbb
      rcases uvz_xy_pos_close_pair_contra hpair hstar huvz h1d h2d hbXY with h | h <;> contradiction
    · exact absurd heq hne
    · have hpair := closeUVZPair_of_cross_XY hm hstar huvz hgt (by dsimp [L] at hra2; omega)
        (by dsimp [L] at *; omega) hbb hba
      rcases uvz_xy_pos_close_pair_contra hpair hstar huvz h1d h2d hbXY with h | h
      · exact hxa h
      · exact hab h.symm
  cases hXP : X ⟨dstar - pV, by omega⟩ with
  | star => exact absurd hXP hnotst
  | qmark =>
    have hno_b0 : ∀ {c : Fin q},
        ¬ ((∃ s, Blocks1 X c s) ∨ (∃ r, dstar + r < L ∧ BlocksCross X Y c (-(r : Int)))) := by
      intro c hw
      rcases hw with ⟨s, hbX⟩ | ⟨r, hr_lt, hbC⟩
      · rcases uvz_basic_blocks1_info hm hstar huvz hbX with ⟨_, hVs, _, _⟩
        have hs_ge : pV ≤ s := by
          by_cases hs_lt : s < L
          · exact hmin_V s hbX.1 hs_lt hVs
          · dsimp [L] at *; omega
        have hnq := (hbX.2.2.1 (dstar - pV) (by omega)).1
        rw [hXP] at hnq; exact hnq rfl
      · have hnq := (hbC.1 (dstar - pV) (by omega) (dstar + r - pV) (by dsimp [L] at hr_lt; omega) (by omega)).1
        rw [hXP] at hnq; exact hnq rfl
    have hclass : ∀ {c : Fin q}, Blocks2 X Y c → P₁ c ∨ P₂ c := by
      intro c hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · exact absurd (Or.inl ⟨s, hbX⟩) hno_b0
      · exact absurd hbY (uvz_basic_no_yy (by omega) hstar)
      · rcases uvz_basic_cross_range (by omega) hstar hbC with ⟨hlo, hhi⟩
        by_cases hpos : 1 ≤ delta
        · exact Or.inl ⟨delta, hpos, hhi, hbC⟩
        · let r := (-delta).toNat
          have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
          have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
          by_cases hrl : dstar + r < L
          · exact absurd (Or.inr ⟨r, hrl, hbC'⟩) hno_b0
          · exact Or.inr ⟨r, by dsimp [L] at *; omega, by dsimp [r, L] at *; omega, hbC'⟩
    rcases pigeonhole_three_1_2 h12 h13 h23 h1_le1 h2_le2 (hclass hb1) (hclass hb2) (hclass hb3) with
      ⟨a, b, c, hab, hac, hbc, ha1, hb2', hc2⟩
    exact hkill hab hac hbc ha1 hb2' hc2
  | col cP =>
    let P₀ (c : Fin q) : Prop := c = cP
    have h0_le1 : ∀ a b, P₀ a → P₀ b → a = b := fun _ _ ha hb => ha.trans hb.symm
    have hclass : ∀ {c : Fin q}, Blocks2 X Y c → P₀ c ∨ P₁ c ∨ P₂ c := by
      intro c hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · exact Or.inl (uvz_short_pV_bucket0_eq hd1 hm hstar huvz hpV_pos hpV_le hV hmin_V hXP (Or.inl ⟨s, hbX⟩))
      · exact absurd hbY (uvz_basic_no_yy (by omega) hstar)
      · rcases uvz_basic_cross_range (by omega) hstar hbC with ⟨hlo, hhi⟩
        by_cases hpos : 1 ≤ delta
        · exact Or.inr (Or.inl ⟨delta, hpos, hhi, hbC⟩)
        · let r := (-delta).toNat
          have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
          have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
          by_cases hrl : dstar + r < L
          · exact Or.inl (uvz_short_pV_bucket0_eq hd1 hm hstar huvz hpV_pos hpV_le hV hmin_V hXP (Or.inr ⟨r, hrl, hbC'⟩))
          · exact Or.inr (Or.inr ⟨r, by dsimp [L] at *; omega, by dsimp [r, L] at *; omega, hbC'⟩)
    rcases pigeonhole_four_1_1_2 h01 h02 h03 h12 h13 h23 h0_le1 h1_le1 h2_le2
        (hclass hb0) (hclass hb1) (hclass hb2) (hclass hb3) with
      ⟨a, b, c, hab, hac, hbc, ha1, hb2', hc2⟩
    exact hkill hab hac hbc ha1 hb2' hc2

private theorem uvz_short_pV_blk0_close_pair_contra {m q dstar pV t : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 2 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hpV_pos : 1 ≤ pV) (hpV_le : pV ≤ dstar)
    (hV : FullMatch1 (uvzV Y dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by omega)) r → pV ≤ r)
    {cP c₁ c₂ : Fin q}
    (hwP : (∃ s, Blocks1 X cP s) ∨ (∃ r, dstar + r < m - dstar - 1 ∧ BlocksCross X Y cP (-(r : Int))))
    (hpair : CloseUVZPair X Y dstar t c₁ c₂) :
    cP = c₁ ∨ cP = c₂ ∨ c₁ = c₂ := by
  let L := m - dstar - 1
  let V := uvzV Y dstar (by omega)
  have ht1 := hpair.hp1
  have htd := hpair.hpd
  have hXP : X ⟨dstar - pV, by omega⟩ = .col cP := by
    have hnotst : X ⟨dstar - pV, by omega⟩ ≠ .star := by
      intro hst
      have hv := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨dstar - pV, by omega⟩)).mp hst))
      dsimp at hv; omega
    cases hX_c : X ⟨dstar - pV, by omega⟩ with
    | star => exact absurd hX_c hnotst
    | qmark =>
      rcases hwP with ⟨s, hbX⟩ | ⟨r, hr_lt, hbC⟩
      · rcases uvz_basic_blocks1_info hm hstar huvz hbX with ⟨_, hVs, _, _⟩
        have hs_ge : pV ≤ s := by
          by_cases hs_lt : s < L
          · exact hmin_V s hbX.1 hs_lt hVs
          · dsimp [L] at *; omega
        have hnq := (hbX.2.2.1 (dstar - pV) (by omega)).1
        rw [hX_c] at hnq; exact absurd rfl hnq
      · have hnq := (hbC.1 (dstar - pV) (by omega) (dstar + r - pV) (by omega) (by omega)).1
        rw [hX_c] at hnq; exact absurd rfl hnq
    | col cx =>
      have heq := uvz_short_pV_bucket0_eq hd1 hm hstar huvz hpV_pos hpV_le hV hmin_V hX_c hwP
      rw [heq]
  by_cases hpt : pV = t
  · subst t
    exact Or.inl (sym_col_inj_sc (hXP.symm.trans hpair.hca))
  · by_cases hlt : pV < t
    · have h2 := hpair.hUV (t - 1 - pV) (by omega)
      have hidx : (⟨dstar + 1 - t + (t - 1 - pV), by omega⟩ : Fin m) = ⟨dstar - pV, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hXP] at h2
      have hV_t := hV (t - 1 - pV) (by omega)
      dsimp [uvzV] at hV_t
      have hidx2 : (⟨t - 1 - pV + pV, by omega⟩ : Fin m) = ⟨t - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx2, hpair.hcb] at hV_t
      exact Or.inr (Or.inl (sym_col_inj_sc (h2.trans hV_t)))
    · have htp : t < pV := by omega
      have hV_mod : ∀ (k : Nat) (hk : k < L),
          Y ⟨k, by omega⟩ = V ⟨k % pV, by have := Nat.mod_lt k hpV_pos; omega⟩ :=
        fun k hk => period_on_fin_eq_mod hpV_pos (by omega) V hV k hk
      have hex_a : ∃ a : Nat, ∃ (_ : a < pV), V ⟨a, by omega⟩ = .col cP ∧
          ∀ k : Nat, (hk : k < pV) →
            X ⟨dstar - pV + k, by omega⟩ = V ⟨(a + k) % pV, by have := Nat.mod_lt (a + k) hpV_pos; omega⟩ := by
        rcases hwP with ⟨s, hbX⟩ | ⟨r, hr_lt, hbC⟩
        · rcases uvz_basic_blocks1_info hm hstar huvz hbX with ⟨hs_le, hVs, hds, hXc⟩
          have hs_ge : pV ≤ s := by
            by_cases hs_lt : s < L
            · exact hmin_V s hbX.1 hs_lt hVs
            · dsimp [L] at *; omega
          let a := (s - 1) % pV
          have ha_lt : a < pV := Nat.mod_lt _ hpV_pos
          have ha_col : V ⟨a, by omega⟩ = .col cP := by
            have h1 := hV_mod (s - 1) (by omega)
            have hV_s1 : V ⟨s - 1, by omega⟩ = .col cP := by
              dsimp [V]
              rw [uvzV_eq_X huvz (by omega)]
              have hidx : (⟨dstar + 1 + (s - 1), by omega⟩ : Fin m) = ⟨dstar + s, hds⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact hXc
            exact h1.symm.trans hV_s1
          refine ⟨a, ha_lt, ha_col, fun k hk => ?_⟩
          by_cases hk0 : k = 0
          · subst k
            have hidx : (⟨(a + 0) % pV, by have := Nat.mod_lt (a + 0) hpV_pos; omega⟩ : Fin L) =
                ⟨a, by omega⟩ := by
              apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt ha_lt
            rw [hidx, ha_col]
            exact hXP
          · have hxs : dstar - pV + k + s < m := by omega
            have hX_ns1 : X ⟨dstar - pV + k, by omega⟩ ≠ .star := by
              intro hst; have hv := congrArg Fin.val (Sum.inl.inj ((hstar (.inl _)).mp hst)); dsimp at hv; omega
            have hX_ns2 : X ⟨dstar - pV + k + s, hxs⟩ ≠ .star := by
              intro hst; have hv := congrArg Fin.val (Sum.inl.inj ((hstar (.inl _)).mp hst)); dsimp at hv; omega
            have h1 := pairRel_eq_of_nonstar hX_ns1 hX_ns2 (hbX.2.2.1 (dstar - pV + k) hxs).2.2
            have hXY := huvz.2 (dstar - pV + k + s) hxs (k + s - pV - 1) (by omega) (by omega)
            have hmV := hV_mod (k + s - pV - 1) (by omega)
            have hmod : (k + s - pV - 1) % pV = (a + k) % pV := by
              dsimp [a]
              rw [mod_add_mod_l]
              have hadd1 : k + s - pV - 1 + pV = (s - 1) + k := by omega
              rw [← Nat.add_mod_right (k + s - pV - 1) pV, hadd1]
            have hidx : (⟨(k + s - pV - 1) % pV, by have := Nat.mod_lt (k + s - pV - 1) hpV_pos; omega⟩ : Fin L) =
                ⟨(a + k) % pV, by have := Nat.mod_lt (a + k) hpV_pos; omega⟩ :=
              Fin.ext (by dsimp; exact hmod)
            rw [hidx] at hmV
            exact h1.trans (hXY.trans hmV)
        · rcases uvz_basic_cross_nonpos_info (by omega) hstar huvz (by omega) hbC with ⟨hdr, hYc, _⟩
          let a := (dstar + r) % pV
          have ha_lt : a < pV := Nat.mod_lt _ hpV_pos
          have ha_col : V ⟨a, by omega⟩ = .col cP := by
            have h1 := hV_mod (dstar + r) hr_lt
            exact h1.symm.trans hYc
          refine ⟨a, ha_lt, ha_col, fun k hk => ?_⟩
          have hX_ns1 : X ⟨dstar - pV + k, by omega⟩ ≠ .star := by
            intro hst; have hv := congrArg Fin.val (Sum.inl.inj ((hstar (.inl _)).mp hst)); dsimp at hv; omega
          have hY_ns : Y ⟨dstar + r - pV + k, by omega⟩ ≠ .star := by
            intro hst; cases (hstar (.inr _)).mp hst
          have h1 := pairRel_eq_of_nonstar hX_ns1 hY_ns
            (hbC.1 (dstar - pV + k) (by omega) (dstar + r - pV + k) (by omega) (by omega)).2.2
          have hmV := hV_mod (dstar + r - pV + k) (by omega)
          have hmod : (dstar + r - pV + k) % pV = (a + k) % pV := by
            dsimp [a]
            rw [mod_add_mod_l]
            have hadd : dstar + r - pV + k + pV = dstar + r + k := by omega
            rw [← Nat.add_mod_right (dstar + r - pV + k) pV, hadd]
          have hidx : (⟨(dstar + r - pV + k) % pV, by have := Nat.mod_lt (dstar + r - pV + k) hpV_pos; omega⟩ : Fin L) =
              ⟨(a + k) % pV, by have := Nat.mod_lt (a + k) hpV_pos; omega⟩ :=
            Fin.ext (by dsimp; exact hmod)
          rw [hidx] at hmV
          exact h1.trans hmV
      rcases hex_a with ⟨a, ha_lt, ha_col, hW_eq⟩
      let v : Fin pV → Sym q := fun i => V ⟨i.val, by omega⟩
      have hW_cond : ∀ k : Nat, (hk : k + t < pV) →
          v ⟨(a + k) % pV, Nat.mod_lt _ hpV_pos⟩ =
          v ⟨(a + k + t) % pV, Nat.mod_lt _ hpV_pos⟩ := by
        intro k hk
        dsimp [v]
        have h1 := (hW_eq k (by omega)).symm
        have h2 := hW_eq (k + t) hk
        have hidx : (⟨(a + (k + t)) % pV, by have := Nat.mod_lt (a + (k + t)) hpV_pos; dsimp [L]; omega⟩ : Fin L) =
            ⟨(a + k + t) % pV, by have := Nat.mod_lt (a + k + t) hpV_pos; dsimp [L]; omega⟩ := by
          apply Fin.ext; dsimp; congr 1; omega
        rw [hidx] at h2
        have hU_step := hpair.hU (dstar - pV + k) (by omega)
        have hidx2 : (⟨dstar - pV + k + t, by omega⟩ : Fin m) =
            ⟨dstar - pV + (k + t), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx2] at hU_step
        exact h1.trans (hU_step.trans h2)
      have hUV_cond : ∀ j : Nat, (hj : j + 1 < t) →
          v ⟨(a + (pV - t + 1 + j)) % pV, Nat.mod_lt _ hpV_pos⟩ = v ⟨j, by omega⟩ := by
        intro j hj
        dsimp [v]
        have h1 := (hW_eq (pV - t + 1 + j) (by omega)).symm
        have h2 := hpair.hUV j hj
        have hidx : (⟨dstar - pV + (pV - t + 1 + j), by omega⟩ : Fin m) =
            ⟨dstar + 1 - t + j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, h2] at h1
        exact h1
      have hcyc := cycle_eq_three_colors ht1 htp a ha_lt v hW_cond hUV_cond
      have h_va : v ⟨a, ha_lt⟩ = .col cP := ha_col
      have h_vc1 : v ⟨(a + (pV - t)) % pV, Nat.mod_lt _ hpV_pos⟩ = .col c₁ := by
        dsimp [v]
        have h1 := (hW_eq (pV - t) (by omega)).symm
        have hidx : (⟨dstar - pV + (pV - t), by omega⟩ : Fin m) = ⟨dstar - t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hpair.hca] at h1
        exact h1
      have h_vc2 : v ⟨t - 1, by omega⟩ = .col c₂ := hpair.hcb
      rw [h_va, h_vc1, h_vc2] at hcyc
      rcases hcyc with h | h | h
      · exact Or.inl (sym_col_inj_sc h)
      · exact Or.inr (Or.inl (sym_col_inj_sc h))
      · exact Or.inr (Or.inr (sym_col_inj_sc h))

/-- Core 1c (Case 3: no period `≤ L - d* - 1` of `V`): bounds blocked colours to `≤ 3`
    using staggered `3`-cross push on `(X, V)`, square `3`-cross push on `(X, Y)`, and
    `uvz_two_close_pairs_contra`. -/
private theorem uvz_case3_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hno_short : ∀ p, 1 ≤ p → p ≤ dstar → ¬ FullMatch1 (uvzV Y dstar (by omega)) p)
    (hno_mid : ∀ p, 1 ≤ p → p ≤ m - 2 * dstar - 2 → ¬ FullMatch1 (uvzV Y dstar (by omega)) p)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  let L := m - dstar - 1
  let V := uvzV Y dstar (by omega)
  let P₁ (c : Fin q) : Prop :=
    ∃ a : Nat, L - 2 * dstar - 1 ≤ a ∧ a ≤ L - dstar - 1 ∧ BlocksCross X V c (-(a : Int))
  let P₂ (c : Fin q) : Prop :=
    ∃ r : Nat, L - dstar ≤ r ∧ r ≤ L ∧ BlocksCross X Y c (-(r : Int))
  have hclass : ∀ {c : Fin q}, Blocks2 X Y c → P₁ c ∨ P₂ c := by
    intro c hb
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · rcases uvz_basic_blocks1_info (by omega) hstar huvz hbX with ⟨hs_le, hVs, _, _⟩
      have hs_ge_d1 : dstar + 1 ≤ s := by
        apply Classical.byContradiction
        intro hlt
        exact hno_short s hbX.1 (by omega) hVs
      have hs_ge_mid : L - dstar ≤ s := by
        apply Classical.byContradiction
        intro hlt
        exact hno_mid s hbX.1 (by dsimp [L] at *; omega) hVs
      exact Or.inl ⟨s - dstar - 1, by dsimp [L] at *; omega, by dsimp [L] at *; omega,
        blocksCross_XV_of_blocks1 (by omega) hstar huvz hs_ge_d1 hs_le hbX⟩
    · exact absurd hbY (uvz_basic_no_yy (by omega) hstar)
    · rcases uvz_basic_cross_range (by omega) hstar hbC with ⟨hlo, hhi⟩
      by_cases hpos : 1 ≤ delta
      · rcases uvz_basic_cross_pos_info (by omega) hstar huvz hpos hhi hbC with
          ⟨hp1, hpd, _, _, hVp, _⟩
        exact absurd hVp (hno_short _ hp1 hpd)
      · let r := (-delta).toNat
        have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
        have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
        by_cases hrl : dstar + r < L
        · rcases uvz_basic_cross_nonpos_info (by omega) hstar huvz (by dsimp [L] at *; omega) hbC' with
            ⟨_, _, hYfm⟩
          have hVfm : FullMatch1 V (dstar + 1 + r) := fun k hk => hYfm k (by dsimp [L] at *; omega)
          have hge_mid : L - dstar ≤ dstar + 1 + r := by
            apply Classical.byContradiction
            intro hlt
            exact hno_mid (dstar + 1 + r) (by omega) (by dsimp [L] at *; omega) hVfm
          exact Or.inl ⟨r, by dsimp [L] at *; omega, by dsimp [L] at *; omega,
            blocksCross_XV_of_cross (by omega) hstar huvz hrl hbC'⟩
        · exact Or.inr ⟨r, by dsimp [L] at *; omega, by dsimp [r, L] at *; omega, hbC'⟩
  have hminXV : ∀ u : VSlot m L, pairAt X V u = .star → dstar ≤ vslotDist2 m L u := by
    intro u hu
    cases u with
    | inl i =>
      have hi : i.val = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl i)).mp hu))
      dsimp [vslotDist2, slotDist]; omega
    | inr y =>
      have : pairAt X Y (.inr ⟨y.val, by dsimp [L] at *; omega⟩) = .star := hu
      cases (hstar (.inr ⟨y.val, by dsimp [L] at *; omega⟩)).mp this
  have h1_le2 : ∀ a b c, P₁ a → P₁ b → P₁ c → a = b ∨ a = c ∨ b = c :=
    fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by dsimp [L]; omega) hminXV ha hb hc (by dsimp [L]; omega)
  have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
    fun _ _ _ ha hb hc => cross_neg_window_at_most_two (Nat.le_refl m)
      (fun u hu => by
        have hd_min : dstar ≤ m - 1 - dstar := by omega
        rw [(hstar u).mp hu]
        dsimp [vslotDist2, slotDist]
        exact Nat.le_min.mpr ⟨Nat.le_refl dstar, hd_min⟩)
      ha hb hc (by dsimp [L]; omega)
  have hmkPair1 : ∀ {ca cb : Fin q}, ca ≠ cb → P₁ ca → P₁ cb →
      ∃ t, CloseUVZPair X Y dstar t ca cb ∨ CloseUVZPair X Y dstar t cb ca := by
    rintro ca cb hab ⟨a₁, ha11, ha12, hba⟩ ⟨a₂, ha21, ha22, hbb⟩
    have hne : a₁ ≠ a₂ := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
    rcases Nat.lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact ⟨a₂ - a₁, Or.inl (closeUVZPair_of_cross_XV (by omega) hstar huvz hlt
        (by dsimp [L] at ha22; omega) (by dsimp [L] at *; omega) hba hbb)⟩
    · exact absurd heq hne
    · exact ⟨a₁ - a₂, Or.inr (closeUVZPair_of_cross_XV (by omega) hstar huvz hgt
        (by dsimp [L] at ha12; omega) (by dsimp [L] at *; omega) hbb hba)⟩
  have hmkPair2 : ∀ {ca cb : Fin q}, ca ≠ cb → P₂ ca → P₂ cb →
      ∃ t, CloseUVZPair X Y dstar t ca cb ∨ CloseUVZPair X Y dstar t cb ca := by
    rintro ca cb hab ⟨r₁, hr11, hr12, hba⟩ ⟨r₂, hr21, hr22, hbb⟩
    have hne : r₁ ≠ r₂ := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
    rcases Nat.lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact ⟨r₂ - r₁, Or.inl (closeUVZPair_of_cross_XY (by omega) hstar huvz hlt
        (by dsimp [L] at hr22; omega) (by dsimp [L] at *; omega) hba hbb)⟩
    · exact absurd heq hne
    · exact ⟨r₁ - r₂, Or.inr (closeUVZPair_of_cross_XY (by omega) hstar huvz hgt
        (by dsimp [L] at hr12; omega) (by dsimp [L] at *; omega) hbb hba)⟩
  rcases pigeonhole_four_2_2 h01 h02 h03 h12 h13 h23 h1_le2 h2_le2
      (hclass hb0) (hclass hb1) (hclass hb2) (hclass hb3) with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd⟩
  rcases hmkPair1 hab ha hb with ⟨p, hp⟩
  rcases hmkPair2 hcd hc hd with ⟨t, ht⟩
  rcases hp with hp | hp <;> rcases ht with ht | ht <;>
    rcases uvz_two_close_pairs_contra hp ht with h | h | h <;> contradiction

/-! ### Part 4: Unified `V`-Contraction (Core 1b) and Master Theorem -/

private theorem uvz_blocks1_pV_descend_of_fullMatch_Y {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV) (_hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (_hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (h2pV : 2 * pV ≤ m) (hY_pV : FullMatch1 Y pV) (hb : Blocks1 X c pV) :
    BlocksCross (contractX_ss X pV) (contractY_ss Y dstar pV) c (-((pV - dstar - 1 : Nat) : Int)) := by
  have hm := hinv.hm
  let m' := m - pV
  let r := pV - dstar - 1
  have hY'_eq : ∀ (y : Nat) (hy : y < m - pV),
      contractY_ss Y dstar pV ⟨y, hy⟩ = Y ⟨y, by omega⟩ := by
    intro y hy
    dsimp [contractY_ss]
    split
    · rfl
    · exact (hY_pV y (by omega)).symm
  rcases uvz_blocks1_fullMatch_V hinv hb with ⟨_, _, hds, hXc⟩
  constructor
  · intro x hx y hy hrel
    by_cases hxd : x ≤ dstar
    · have hx_pV : x + pV < m := by omega
      have hrelX := hb.2.2.1 x hx_pV
      have hY'_y : contractY_ss Y dstar pV ⟨y, hy⟩ = X ⟨x + pV, hx_pV⟩ := by
        rw [hY'_eq y hy]
        have h1 := hinv.huvz.2 (x + pV) hx_pV y (by omega) (by omega)
        exact h1.symm
      dsimp [contractX_ss]
      rw [hY'_y]
      exact hrelX
    · have hx_ge : dstar + 1 ≤ x := by omega
      have h1 := hinv.huvz.2 x (by omega) (x - dstar - 1) (by omega) (by omega)
      have h2 := hY_pV (x - dstar - 1) (by omega)
      have hidx : (⟨x - dstar - 1 + pV, by omega⟩ : Fin m) = ⟨y, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h2
      dsimp [contractX_ss]
      rw [hY'_eq y hy]
      refine ⟨hinv.hnq (.inl ⟨x, by omega⟩), hinv.hnq (.inr ⟨y, by omega⟩),
        Or.inl (h1.trans h2)⟩
  · refine ⟨dstar, by omega, dstar + r, by dsimp [r]; omega, by dsimp [r]; omega, Or.inl ?_⟩
    have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    have hY_pV1 : Y ⟨pV - 1, by omega⟩ = .col c := by
      have h1 := hinv.huvz.2 (dstar + pV) hds (pV - 1) (by omega) (by omega)
      exact h1.symm.trans hXc
    dsimp [contractX_ss]
    rw [hY'_eq (dstar + r) (by dsimp [r]; omega)]
    have hidx : (⟨dstar + r, by dsimp [r]; omega⟩ : Fin m) = ⟨pV - 1, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hidx, hY_pV1]
    exact ⟨hst, rfl⟩

private theorem uvz_yx_pV_descend_of_fullMatch_Y {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_ge : dstar + 1 ≤ pV) (_hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (h2pV : 2 * pV ≤ m) (hY_pV : FullMatch1 Y pV)
    (hb : BlocksCross X Y c (-((pV - dstar - 1 : Nat) : Int))) :
    BlocksCross (contractX_ss X pV) (contractY_ss Y dstar pV) c (-((pV - dstar - 1 : Nat) : Int)) := by
  have hm := hinv.hm
  let r := pV - dstar - 1
  have hr_def : r = pV - dstar - 1 := rfl
  have hY'_eq : ∀ (y : Nat) (hy : y < m - pV),
      contractY_ss Y dstar pV ⟨y, hy⟩ = Y ⟨y, by omega⟩ := by
    intro y hy
    dsimp [contractY_ss]
    split
    · rfl
    · exact (hY_pV y (by omega)).symm
  rcases uvz_blocksCross_nonpos_fullMatch_Y hinv (by omega) hb with ⟨hdr, hYc, _⟩
  constructor
  · intro x hx y hy hrel
    dsimp [contractX_ss]
    rw [hY'_eq y hy]
    exact hb.1 x (by omega) y (by omega) hrel
  · refine ⟨dstar, by omega, dstar + r, by dsimp [r]; omega, by dsimp [r]; omega, Or.inl ?_⟩
    have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    dsimp [contractX_ss]
    rw [hY'_eq (dstar + r) (by dsimp [r]; omega)]
    have hidx : (⟨dstar + r, by dsimp [r]; omega⟩ : Fin m) = ⟨dstar + (pV - dstar - 1), hdr⟩ :=
      rfl
    rw [hidx, hYc]
    exact ⟨hst, rfl⟩

private theorem uvz_contract_build_next {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) r → pV ≤ r)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0' : Blocks2 (contractX_ss X pV) (contractY_ss Y dstar pV) c₀)
    (hb1' : Blocks2 (contractX_ss X pV) (contractY_ss Y dstar pV) c₁)
    (hb2' : Blocks2 (contractX_ss X pV) (contractY_ss Y dstar pV) c₂)
    (hb3' : Blocks2 (contractX_ss X pV) (contractY_ss Y dstar pV) c₃) :
    2 * dstar + 3 ≤ m - pV ∧
    SingleStarInv (contractX_ss X pV) (contractY_ss Y dstar pV) dstar c₀ c₁ c₂ c₃ := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  let m' := m - pV
  let X' := contractX_ss X pV
  let Y' := contractY_ss Y dstar pV
  rcases contract_ss_basic hinv hpV_pos hpV_le with ⟨hm'_2d2, hstar', hnq', huvz'⟩
  have hreach' : ∀ u' : VSlot m' m',
      (pairAt X' Y' u' = .col c₀ ∨ pairAt X' Y' u' = .col c₁ ∨
       pairAt X' Y' u' = .col c₂ ∨ pairAt X' Y' u' = .col c₃) →
      Reach2 X' Y' dstar u' := by
    let lift2 : VSlot m' m' → VSlot m m
      | .inl i' => .inl ⟨i'.val, by dsimp [m'] at *; omega⟩
      | .inr j' => if hj : j'.val < m - dstar - 1 - pV then .inr ⟨j'.val, by omega⟩
                   else .inr ⟨j'.val + pV, by dsimp [m'] at *; omega⟩
    have hlift_dom : ∀ w' : VSlot m' m', inDom2 m dstar pV (lift2 w') := fun w' => by
      cases w' with
      | inl i' => exact Or.inl i'.isLt
      | inr j' =>
        by_cases hj : j'.val < m - dstar - 1 - pV
        · simp only [lift2, hj, ↓reduceDIte]; exact Or.inl hj
        · simp only [lift2, hj, ↓reduceDIte, inDom2]; right; omega
    have hlift_proj : ∀ w' : VSlot m' m', proj2 m dstar pV (by omega) (lift2 w') = w' := fun w' => by
      cases w' with
      | inl i' => dsimp [lift2, proj2]; congr 1; apply Fin.ext; simp [show i'.val < m - pV from i'.isLt]
      | inr j' =>
        dsimp only [lift2]
        by_cases h : j'.val < m - dstar - 1 - pV
        · simp only [h, ↓reduceDIte, ↓reduceIte, proj2]; rfl
        · simp only [h, ↓reduceDIte, proj2]; congr 1; apply Fin.ext
          have h2 : ¬ (j'.val + pV < m - dstar - 1 - pV) := by omega
          simp [h2]
    have hlift_pair : ∀ w' : VSlot m' m', pairAt X Y (lift2 w') = pairAt X' Y' w' := fun w' => by
      rw [← pairAt_proj2 hinv.huvz (by omega) hV (by omega) (hlift_dom w'), hlift_proj w']
    intro u' hu'
    have hu_col : pairAt X Y (lift2 u') = .col c₀ ∨ pairAt X Y (lift2 u') = .col c₁ ∨
        pairAt X Y (lift2 u') = .col c₂ ∨ pairAt X Y (lift2 u') = .col c₃ := by
      simpa only [hlift_pair u'] using hu'
    have hpr := uvz_reach2_proj hinv hpV_pos hpV_ge hpV_le hV hmin_V (hinv.hreach (lift2 u') hu_col) (hlift_dom u')
    rwa [hlift_proj u'] at hpr
  have hm'_ge3 : 2 * dstar + 3 ≤ m' := by
    apply Classical.byContradiction
    intro hnot
    have hm'_le : m' ≤ 2 * dstar + 2 := by omega
    have hmin' : HasMinStarDist2 X' Y' dstar := by
      refine ⟨⟨.inl ⟨dstar, by omega⟩, (hstar' (.inl ⟨dstar, by omega⟩)).mpr rfl, ?_⟩, ?_⟩
      · dsimp [vslotDist2, slotDist]; omega
      · intro u hu
        rw [(hstar' u).mp hu]
        dsimp [vslotDist2, slotDist]; omega
    have hvis' : ∀ u : VSlot m' m', pairAt X' Y' u ≠ .qmark → Reach2 X' Y' dstar u := by
      intro u hnu
      refine Reach2.shell u hnu ?_
      cases u with
      | inl i => dsimp [vslotDist2, slotDist]; omega
      | inr j => dsimp [vslotDist2, slotDist]; omega
    have hsconn' : ∀ u v : VSlot m' m', pairAt X' Y' u = .star → pairAt X' Y' v = .star → StarConn X' Y' u v := by
      intro u v hu hv
      rw [(hstar' u).mp hu, (hstar' v).mp hv]
      exact StarConn.refl _ ((hstar' (.inl ⟨dstar, by omega⟩)).mpr rfl)
    exact two_word_ccenter_at_most_three hmin' hm'_le hm'_le hvis' hsconn'
      h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3'
  exact ⟨hm'_ge3, ⟨hd1, hm'_ge3, hstar', hnq', huvz', hreach',
    uvz_unreach_colorConn_proj hinv hpV_pos hpV_ge hpV_le hV hmin_V⟩⟩

/-- Core 1b Branch C: when `V'` (`L' = L - pV`) acquires a short period `q₀ ≤ d*`,
    every blocked colour falls into `B_bad` (`≤ 2`), `Bucket 0'` (`≤ 1`), or `Bucket 2'` (`≤ 2`),
    yielding a contradiction via `uvz_two_close_pairs_contra` or
    `uvz_short_pV_blk0_close_pair_contra` on `(X', Y')`. -/
private theorem uvz_caseIII_at_most_three {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) r → pV ≤ r)
    (hshortV' : ∃ q₀, 1 ≤ q₀ ∧ q₀ ≤ dstar ∧
      FullMatch1 (uvzV (contractY_ss Y dstar pV) dstar (by have := hinv.hm; omega)) q₀)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  let L := m - dstar - 1
  let m' := m - pV
  let L' := m' - dstar - 1
  have hL_def : L = m - dstar - 1 := rfl
  have hm'_def : m' = m - pV := rfl
  have hL'_def : L' = m' - dstar - 1 := rfl
  let V := uvzV Y dstar (by omega)
  let X' := contractX_ss X pV
  let Y' := contractY_ss Y dstar pV
  let V' := uvzV Y' dstar (by omega)
  rcases contract_ss_basic hinv hpV_pos hpV_le with ⟨hm'_2d2, hstar', hnq', huvz'⟩
  have hex_min' : ∃ r, 0 < r ∧ r < L' ∧ FullMatch1 V' r := by
    rcases hshortV' with ⟨q₀, hq1, hqd, hfq⟩
    exact ⟨q₀, hq1, by dsimp [L', m']; omega, hfq⟩
  rcases fullMatch1_V_min_exists hex_min' with ⟨p', hp'_pos, hp'_lt, hV', hmin_V'⟩
  have hp'_le : p' ≤ dstar := by
    rcases hshortV' with ⟨q₀, hq1, hqd, hfq⟩
    have := hmin_V' q₀ hq1 (by dsimp [L', m']; omega) hfq
    omega
  have hL'_ge : dstar + 1 ≤ L' := by dsimp [L', m']; omega
  have hY'_eq : ∀ (y : Nat) (hy : y < L'),
      Y' ⟨y, by dsimp [L'] at *; omega⟩ = Y ⟨y, by dsimp [L', m'] at *; omega⟩ := by
    intro y hy
    dsimp [Y', contractY_ss]
    simp only [show y < m - dstar - 1 - pV by dsimp [L', m'] at *; omega, ↓reduceDIte]
  have hlft_pair : ∀ {t : Nat} {ca cb : Fin q},
      CloseUVZPair X Y dstar t ca cb → CloseUVZPair X' Y' dstar t ca cb := by
    intro t ca cb hcp
    refine ⟨hcp.hp1, hcp.hpd, hm'_2d2, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact hcp.hU x hx
    · exact hcp.hca
    · intro k hk
      rw [hY'_eq k (by have := hcp.hpd; omega)]
      exact hcp.hUV k hk
    · rw [hY'_eq (t - 1) (by have := hcp.hp1; have := hcp.hpd; omega)]
      exact hcp.hcb
  let P_bad (c : Fin q) : Prop :=
    ∃ a : Nat, pV - dstar - 1 ≤ a ∧ a ≤ pV - 1 ∧ BlocksCross X V c (-(a : Int))
  let P₀ (c : Fin q) : Prop :=
    (∃ s' : Nat, Blocks1 X' c s') ∨
    (∃ r' : Nat, dstar + r' < L' ∧ BlocksCross X' Y' c (-(r' : Int)))
  let P₂ (c : Fin q) : Prop :=
    ∃ r' : Nat, L' - dstar ≤ r' ∧ r' ≤ L' ∧ BlocksCross X' Y' c (-(r' : Int))
  have hclass : ∀ {c : Fin q}, Blocks2 X Y c → P_bad c ∨ P₀ c ∨ P₂ c := by
    intro c hb
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · rcases uvz_blocks1_fullMatch_V hinv hbX with ⟨hs_le, hVs, hds, hXc⟩
      have hs_ge_pV : pV ≤ s := by
        by_cases hs_lt : s < L
        · exact hmin_V s hbX.1 hs_lt hVs
        · dsimp [L] at *; omega
      by_cases hs_hi : s ≤ pV + dstar
      · exact Or.inl ⟨s - dstar - 1, by omega, by omega,
          blocksCross_XV_of_blocks1 (by omega) hinv.hstar hinv.huvz (by omega) hs_le hbX⟩
      · have hs_ge_pd : pV + dstar + 1 ≤ s := by omega
        refine Or.inr (Or.inl (Or.inl ⟨s - pV, by omega, by omega, ?_, ?_⟩))
        · intro j hj
          have hrel := hbX.2.2.1 j (by omega)
          have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
            have h1 := hinv.huvz.2 (j + s) (by omega) (j + s - dstar - 1) (by omega) (by omega)
            have h2 := hinv.huvz.2 (j + (s - pV)) (by omega) (j + (s - pV) - dstar - 1) (by omega) (by omega)
            have hv := hV (j + (s - pV) - dstar - 1) (by omega)
            dsimp [uvzV] at hv
            have hidx1 : (⟨j + (s - pV) - dstar - 1 + pV, by omega⟩ : Fin m) = ⟨j + s - dstar - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx1] at hv
            exact h1.trans (hv.symm.trans h2.symm)
          dsimp [X', contractX_ss]
          rw [← hV_eq]
          exact hrel
        · refine ⟨dstar, by omega, Or.inl ?_⟩
          dsimp [X', contractX_ss]
          have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
          have hV_eq : X ⟨dstar + (s - pV), by omega⟩ = X ⟨dstar + s, hds⟩ := by
            have h1 := hinv.huvz.2 (dstar + s) hds (s - 1) (by omega) (by omega)
            have h2 := hinv.huvz.2 (dstar + (s - pV)) (by omega) (s - 1 - pV) (by omega) (by omega)
            have hv := hV (s - 1 - pV) (by omega)
            dsimp [uvzV] at hv
            have hidx1 : (⟨s - 1 - pV + pV, by omega⟩ : Fin m) = ⟨s - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx1] at hv
            exact h2.trans (hv.trans h1.symm)
          exact ⟨hst, by rw [hV_eq]; exact hXc⟩
    · exact absurd hbY (uvz_no_yy_blocks hinv)
    · rcases uvz_blocksCross_range hinv hbC with ⟨hlo, hhi⟩
      by_cases hpos : 1 ≤ delta
      · rcases uvz_blocksCross_pos_period_Y hinv hpos hhi hbC with ⟨hp1, hpd, _, _, hVfm⟩
        have := hmin_V _ hp1 (by omega) hVfm
        omega
      · let r := (-delta).toNat
        have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
        have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
        rcases uvz_blocksCross_nonpos_fullMatch_Y hinv (by dsimp [r]; omega) hbC' with ⟨hdr, hYc, hYfm⟩
        have hr_ge : pV - dstar - 1 ≤ r := by
          by_cases hlt_L : dstar + 1 + r < L
          · have := hmin_V (dstar + 1 + r) (by omega) hlt_L (fullMatch1_V_of_lt_L (by omega) hlt_L hYfm)
            omega
          · dsimp [L] at *; omega
        by_cases hr_lt_pV : r < pV
        · exact Or.inl ⟨r, hr_ge, by omega, blocksCross_XV_of_cross (by omega) hinv.hstar hinv.huvz (by omega) hbC'⟩
        · have hr_ge_pV : pV ≤ r := by omega
          have hbC'_desc : BlocksCross X' Y' c (-((r - pV : Nat) : Int)) := by
            refine ⟨?_, ?_⟩
            · intro x hx y hy hrel
              have hy_eq : y = x + (r - pV) := by omega
              by_cases hy_lt_L' : y < m - dstar - 1 - pV
              · dsimp [X', Y', contractX_ss, contractY_ss]
                simp only [hy_lt_L', ↓reduceDIte]
                have hV_eq : Y ⟨y, by omega⟩ = Y ⟨y + pV, by omega⟩ :=
                  hV y (Nat.add_lt_of_lt_sub hy_lt_L')
                rw [hV_eq]
                exact hbC'.1 x (by dsimp [m'] at *; omega) (y + pV) (by omega) (by omega)
              · dsimp [X', Y', contractX_ss, contractY_ss]
                simp only [hy_lt_L', ↓reduceDIte]
                exact hbC'.1 x (by dsimp [m'] at *; omega) (y + pV) (by omega) (by omega)
            · refine ⟨dstar, by dsimp [m'] at *; omega, dstar + r - pV, by dsimp [m', r] at *; omega,
                by omega, Or.inl ?_⟩
              have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
              by_cases hy_lt_L' : dstar + r - pV < m - dstar - 1 - pV
              · dsimp [X', Y', contractX_ss, contractY_ss]
                simp only [hy_lt_L', ↓reduceDIte]
                have hV_eq : Y ⟨dstar + r - pV, by omega⟩ = Y ⟨dstar + r, hdr⟩ := by
                  have hv := hV (dstar + r - pV) (Nat.add_lt_of_lt_sub hy_lt_L')
                  dsimp [uvzV] at hv
                  have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at hv
                  exact hv
                exact ⟨hst, by rw [hV_eq, hYc]⟩
              · dsimp [X', Y', contractX_ss, contractY_ss]
                simp only [hy_lt_L', ↓reduceDIte]
                have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
                  Fin.ext (by dsimp; omega)
                exact ⟨hst, by rw [hidx, hYc]⟩
          by_cases hr'_hi : dstar + (r - pV) < L'
          · exact Or.inr (Or.inl (Or.inr ⟨r - pV, hr'_hi, hbC'_desc⟩))
          · exact Or.inr (Or.inr ⟨r - pV, by dsimp [L', m'] at *; omega, by dsimp [r, L', m'] at *; omega, hbC'_desc⟩)
  have hXP' : ∃ cP, X' ⟨dstar - p', by omega⟩ = .col cP ∨
      X' ⟨dstar - p', by omega⟩ = .qmark := by
    have hnotst : X' ⟨dstar - p', by omega⟩ ≠ .star := by
      intro hst
      have hv := congrArg Fin.val (Sum.inl.inj ((hstar' (.inl ⟨dstar - p', by omega⟩)).mp hst))
      dsimp at hv; omega
    cases hX : X' ⟨dstar - p', by omega⟩ with
    | star => exact absurd hX hnotst
    | qmark => exact ⟨c₀, Or.inr rfl⟩
    | col cx => exact ⟨cx, Or.inl rfl⟩
  have h0_le1 : ∀ a b, P₀ a → P₀ b → a = b := by
    intro ca cb ha hb
    rcases hXP' with ⟨cP, hXP_eq | hXP_qm⟩
    · have ha_eq := uvz_short_pV_bucket0_eq hd1 hm'_2d2 hstar' huvz' hp'_pos hp'_le hV' hmin_V' hXP_eq ha
      have hb_eq := uvz_short_pV_bucket0_eq hd1 hm'_2d2 hstar' huvz' hp'_pos hp'_le hV' hmin_V' hXP_eq hb
      exact ha_eq.trans hb_eq.symm
    · exfalso
      rcases ha with ⟨s', hbX'⟩ | ⟨r', hr', hbC'⟩
      · rcases uvz_basic_blocks1_info hm'_2d2 hstar' huvz' hbX' with ⟨hs_le, hVs, _, _⟩
        have hs_ge : p' ≤ s' := by
          by_cases hs_lt : s' < L'
          · exact hmin_V' s' hbX'.1 hs_lt hVs
          · dsimp [L'] at *; omega
        have hnq0 := (hbX'.2.2.1 (dstar - p') (by omega)).1
        rw [hXP_qm] at hnq0; exact hnq0 rfl
      · have hnq0 := (hbC'.1 (dstar - p') (by omega) (dstar + r' - p')
          (by dsimp [L', m'] at *; omega) (by omega)).1
        rw [hXP_qm] at hnq0; exact hnq0 rfl
  have hminXV : ∀ u : VSlot m L, pairAt X V u = .star → dstar ≤ vslotDist2 m L u := by
    intro u hu
    cases u with
    | inl i =>
      have hi : i.val = dstar := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl i)).mp hu))
      dsimp [vslotDist2, slotDist]; omega
    | inr y =>
      have : pairAt X Y (.inr ⟨y.val, by dsimp [L] at *; omega⟩) = .star := hu
      cases (hinv.hstar (.inr ⟨y.val, by dsimp [L] at *; omega⟩)).mp this
  have hbad_le2 : ∀ a b c, P_bad a → P_bad b → P_bad c → a = b ∨ a = c ∨ b = c :=
    fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by dsimp [L]; omega) hminXV ha hb hc (by omega)
  have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
    fun _ _ _ ha hb hc => cross_neg_window_at_most_two (Nat.le_refl m')
      (fun u hu => by
        have hd_min : dstar ≤ m' - 1 - dstar := by dsimp [m']; omega
        rw [(hstar' u).mp hu]
        dsimp [vslotDist2, slotDist]
        exact Nat.le_min.mpr ⟨Nat.le_refl dstar, hd_min⟩)
      ha hb hc (by dsimp [L', m']; omega)
  have hmkPair_bad : ∀ {ca cb : Fin q}, ca ≠ cb → P_bad ca → P_bad cb →
      ∃ t, CloseUVZPair X' Y' dstar t ca cb ∨ CloseUVZPair X' Y' dstar t cb ca := by
    rintro ca cb hab ⟨a₁, ha11, ha12, hba⟩ ⟨a₂, ha21, ha22, hbb⟩
    have hne : a₁ ≠ a₂ := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
    rcases Nat.lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact ⟨a₂ - a₁, Or.inl (hlft_pair (closeUVZPair_of_cross_XV (by omega) hinv.hstar hinv.huvz hlt
        (by dsimp [L] at *; omega) (by omega) hba hbb))⟩
    · exact absurd heq hne
    · exact ⟨a₁ - a₂, Or.inr (hlft_pair (closeUVZPair_of_cross_XV (by omega) hinv.hstar hinv.huvz hgt
        (by dsimp [L] at *; omega) (by omega) hbb hba))⟩
  have hmkPair_2 : ∀ {ca cb : Fin q}, ca ≠ cb → P₂ ca → P₂ cb →
      ∃ t, CloseUVZPair X' Y' dstar t ca cb ∨ CloseUVZPair X' Y' dstar t cb ca := by
    rintro ca cb hab ⟨r₁, hr11, hr12, hba⟩ ⟨r₂, hr21, hr22, hbb⟩
    have hne : r₁ ≠ r₂ := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
    rcases Nat.lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact ⟨r₂ - r₁, Or.inl (closeUVZPair_of_cross_XY hm'_2d2 hstar' huvz' hlt
        (by dsimp [L', m'] at *; omega) (by dsimp [L', m'] at *; omega) hba hbb)⟩
    · exact absurd heq hne
    · exact ⟨r₁ - r₂, Or.inr (closeUVZPair_of_cross_XY hm'_2d2 hstar' huvz' hgt
        (by dsimp [L', m'] at *; omega) (by dsimp [L', m'] at *; omega) hbb hba)⟩
  have hclass' : ∀ {c : Fin q}, Blocks2 X Y c → P₀ c ∨ P_bad c ∨ P₂ c := by
    intro c hb
    rcases hclass hb with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  rcases pigeonhole_four_1_2_2 h01 h02 h03 h12 h13 h23 h0_le1 hbad_le2 h2_le2
      (hclass' hb0) (hclass' hb1) (hclass' hb2) (hclass' hb3) with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd⟩ |
    ⟨a, b, c, hab, hac, hbc, ha, hbc_pair⟩
  · rcases hmkPair_bad hab ha hb with ⟨p, hp⟩
    rcases hmkPair_2 hcd hc hd with ⟨t, ht⟩
    rcases hp with hp | hp <;> rcases ht with ht | ht <;>
      rcases uvz_two_close_pairs_contra hp ht with h | h | h <;> contradiction
  · have hpair_ex : ∃ t, CloseUVZPair X' Y' dstar t b c ∨ CloseUVZPair X' Y' dstar t c b := by
      rcases hbc_pair with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact hmkPair_bad hbc hb hc
      · exact hmkPair_2 hbc hb hc
    rcases hpair_ex with ⟨t, hpair | hpair⟩
    · rcases uvz_short_pV_blk0_close_pair_contra hd1 hm'_2d2 hstar' huvz' hp'_pos hp'_le hV' hmin_V'
        ha hpair with h | h | h <;> contradiction
    · rcases uvz_short_pV_blk0_close_pair_contra hd1 hm'_2d2 hstar' huvz' hp'_pos hp'_le hV' hmin_V'
        ha hpair with h | h | h
      · exact hac h
      · exact hab h
      · exact hbc h.symm

private theorem uvz_proj_V'_of_fullMatch_V {m q dstar pV p : Nat} {Y : PWord m q}
    (hm : 2 * dstar + 3 ≤ m)
    (hpV_pos : 0 < pV) (_hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by omega)) r → pV ≤ r)
    (hp_gt : pV < p) (hp_lt : p < m - dstar - 1)
    (hfm : FullMatch1 (uvzV Y dstar (by omega)) p) :
    FullMatch1 (uvzV (contractY_ss Y dstar pV) dstar (by omega)) (p - pV) := by
  have hsub := fullMatch1_V_proj_short (p := p) hpV_pos (by omega) hV hmin_V hp_gt hp_lt hfm
  intro k hk
  have h1 := hsub k (by omega)
  dsimp [uvzV, contractY_ss] at h1 ⊢
  simp only [show k < m - dstar - 1 - pV by omega,
    show k + (p - pV) < m - dstar - 1 - pV by omega, ↓reduceDIte]
  exact h1

/-- Master strong induction on `m` eliminating all `SingleStarInv` configurations with
    `4` blocked colours. -/
theorem single_star_inv_at_most_three :
    ∀ (m : Nat) {q dstar : Nat} (X Y : PWord m q)
      {c₀ c₁ c₂ c₃ : Fin q},
      SingleStarInv X Y dstar c₀ c₁ c₂ c₃ →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ →
      c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      Blocks2 X Y c₀ → Blocks2 X Y c₁ →
      Blocks2 X Y c₂ → Blocks2 X Y c₃ → False := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q dstar X Y c₀ c₁ c₂ c₃ hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    have hm := hinv.hm
    have hd1 := hinv.hd1
    let L := m - dstar - 1
    let V := uvzV Y dstar (by omega)
    by_cases hpY : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ FullMatch1 Y p
    · rcases hpY with ⟨p, hp1, hpd, hfmY⟩
      exact uvz_short_pY_at_most_three hinv hp1 hpd hfmY h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · by_cases hex_short : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ FullMatch1 V p
      · rcases fullMatch1_V_min_exists (by
            rcases hex_short with ⟨p, hp1, hpd, hfm⟩
            exact ⟨p, hp1, by dsimp [L] at *; omega, hfm⟩) with
          ⟨pV, hpV_pos, hpV_lt, hV, hmin_V⟩
        have hpV_le : pV ≤ dstar := by
          rcases hex_short with ⟨p, hp1, hpd, hfm⟩
          have := hmin_V p hp1 (by dsimp [L] at *; omega) hfm
          omega
        exact uvz_short_pV_at_most_three hd1 (by omega) hinv.hstar hinv.huvz hpV_pos hpV_le
          hV hmin_V h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
      · by_cases hex_mid : ∃ p, 1 ≤ p ∧ p ≤ L - dstar - 1 ∧ FullMatch1 V p
        · rcases fullMatch1_V_min_exists (by
              rcases hex_mid with ⟨p, hp1, hp_le, hfm⟩
              exact ⟨p, hp1, by dsimp [L] at *; omega, hfm⟩) with
            ⟨pV, hpV_pos, hpV_lt, hV, hmin_V⟩
          have hpV_le : pV ≤ L - dstar - 1 := by
            rcases hex_mid with ⟨p, hp1, hp_le, hfm⟩
            have := hmin_V p hp1 (by dsimp [L] at *; omega) hfm
            omega
          have hpV_ge : dstar + 1 ≤ pV := by
            apply Classical.byContradiction
            intro hlt
            exact hex_short ⟨pV, hpV_pos, by omega, hV⟩
          by_cases hbranchA : L + 1 ≤ 2 * pV ∧ (∀ q0, pV ≤ q0 → q0 ≤ m - pV → ¬ FullMatch1 Y q0)
          · have hb0' := uvz_gap_blocks2_descend hinv hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 (Or.inl rfl) hb0
            have hb1' := uvz_gap_blocks2_descend hinv hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 (Or.inr (Or.inl rfl)) hb1
            have hb2' := uvz_gap_blocks2_descend hinv hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 (Or.inr (Or.inr (Or.inl rfl))) hb2
            have hb3' := uvz_gap_blocks2_descend hinv hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 (Or.inr (Or.inr (Or.inr rfl))) hb3
            rcases uvz_contract_build_next hinv hpV_pos hpV_ge (by dsimp [L] at *; omega)
                hV hmin_V h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3' with ⟨_, hinv'⟩
            exact ih (m - pV) (by omega) (contractX_ss X pV) (contractY_ss Y dstar pV)
              hinv' h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3'
          · let Y' := contractY_ss Y dstar pV
            let X' := contractX_ss X pV
            let L' := m - pV - dstar - 1
            let V' := uvzV Y' dstar (by omega)
            by_cases hbranchC : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ FullMatch1 V' q0
            · exact uvz_caseIII_at_most_three hinv hpV_pos hpV_ge (by dsimp [L] at *; omega)
                hV hmin_V hbranchC h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
            · -- Branch B: `V'` has no short period `≤ d*`, and either `2*pV ≤ L` or `2*pV ≤ m ∧ FullMatch1 Y pV`!
              have hhalf : 2 * pV ≤ L ∨ (L + 1 ≤ 2 * pV ∧ 2 * pV ≤ m ∧ FullMatch1 Y pV) := by
                by_cases h2p : L + 1 ≤ 2 * pV
                · right
                  by_cases h2pm : 2 * pV ≤ m
                  · refine ⟨h2p, h2pm, ?_⟩
                    apply Classical.byContradiction
                    intro hnoYpV
                    have hex_q0 : ∃ q0, pV ≤ q0 ∧ q0 ≤ m - pV ∧ FullMatch1 Y q0 :=
                      Classical.byContradiction fun hno => hbranchA ⟨h2p, fun q0 h1 h2 hf => hno ⟨q0, h1, h2, hf⟩⟩
                    rcases hex_q0 with ⟨q0, hq0_ge, hq0_le, hfm_q0⟩
                    have hq0_gt : pV < q0 := by
                      apply Classical.byContradiction
                      intro hle
                      have heq : q0 = pV := by omega
                      subst q0; exact hnoYpV hfm_q0
                    have hq0_sub : q0 - pV ≤ dstar := by dsimp [L] at *; omega
                    have hV'_q0 : FullMatch1 V' (q0 - pV) :=
                      uvz_proj_V'_of_fullMatch_V hm hpV_pos (by dsimp [L] at *; omega) hV hmin_V
                        hq0_gt (by dsimp [L] at *; omega)
                        (fullMatch1_V_of_lt_L (by omega) (by dsimp [L] at *; omega) hfm_q0)
                    exact hbranchC ⟨q0 - pV, by omega, hq0_sub, hV'_q0⟩
                  · exact False.elim (hbranchA ⟨h2p, fun q0 h1 h2 _ => by omega⟩)
                · left; omega
              have hdesc_B : ∀ {c : Fin q}, Blocks2 X Y c → Blocks2 X' Y' c := by
                intro c hb
                rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
                · rcases uvz_blocks1_fullMatch_V hinv hbX with ⟨hs_le, hVs, hds, hXc⟩
                  have hs_ge_pV : pV ≤ s := by
                    by_cases hs_lt : s < L
                    · exact hmin_V s hbX.1 hs_lt hVs
                    · dsimp [L] at *; omega
                  by_cases hs_lt_pd : s ≤ pV + dstar
                  · by_cases hs_eq : s = pV
                    · subst s
                      rcases hhalf with hsmall | ⟨h2p, h2pm, hY_pV⟩
                      · left
                        refine ⟨pV, hpV_pos, by dsimp [L] at *; omega, ?_, ?_⟩
                        · intro j hj; exact hbX.2.2.1 j (by omega)
                        · refine ⟨dstar, by dsimp [L] at *; omega, Or.inl ?_⟩
                          exact ⟨(hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl, hXc⟩
                      · right; right
                        exact ⟨_, uvz_blocks1_pV_descend_of_fullMatch_Y hinv hpV_pos hpV_ge
                          (by dsimp [L] at *; omega) hV h2pm hY_pV hbX⟩
                    · exfalso
                      have hV'_sub : FullMatch1 V' (s - pV) :=
                        uvz_proj_V'_of_fullMatch_V hm hpV_pos (by dsimp [L] at *; omega) hV hmin_V
                          (by omega) (by dsimp [L] at *; omega) hVs
                      exact hbranchC ⟨s - pV, by omega, by omega, hV'_sub⟩
                  · have hs_ge_pd : pV + dstar + 1 ≤ s := by omega
                    left
                    refine ⟨s - pV, by omega, by omega, ?_, ?_⟩
                    · intro j hj
                      have hrel := hbX.2.2.1 j (by omega)
                      have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
                        have h1 := hinv.huvz.2 (j + s) (by omega) (j + s - dstar - 1) (by omega) (by omega)
                        have h2 := hinv.huvz.2 (j + (s - pV)) (by omega) (j + (s - pV) - dstar - 1) (by omega) (by omega)
                        have hv := hV (j + (s - pV) - dstar - 1) (by omega)
                        have hidx1 : (⟨j + (s - pV) - dstar - 1 + pV, by omega⟩ : Fin L) = ⟨j + s - dstar - 1, by omega⟩ :=
                          Fin.ext (by dsimp; omega)
                        rw [hidx1] at hv
                        have hv' : Y ⟨j + (s - pV) - dstar - 1, by omega⟩ = Y ⟨j + s - dstar - 1, by omega⟩ := hv
                        exact h1.trans (hv'.symm.trans h2.symm)
                      dsimp [X', contractX_ss]
                      rw [← hV_eq]
                      exact hrel
                    · refine ⟨dstar, by omega, Or.inl ?_⟩
                      dsimp [X', contractX_ss]
                      have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
                      have hV_eq : X ⟨dstar + (s - pV), by omega⟩ = X ⟨dstar + s, hds⟩ := by
                        have h1 := hinv.huvz.2 (dstar + s) hds (s - 1) (by omega) (by omega)
                        have h2 := hinv.huvz.2 (dstar + (s - pV)) (by omega) (s - 1 - pV) (by omega) (by omega)
                        have hv := hV (s - 1 - pV) (by omega)
                        have hidx1 : (⟨s - 1 - pV + pV, by omega⟩ : Fin L) = ⟨s - 1, by omega⟩ :=
                          Fin.ext (by dsimp; omega)
                        rw [hidx1] at hv
                        have hv' : Y ⟨s - 1 - pV, by omega⟩ = Y ⟨s - 1, by omega⟩ := hv
                        exact h2.trans (hv'.trans h1.symm)
                      exact ⟨hst, by rw [hV_eq]; exact hXc⟩
                · exact absurd hbY (uvz_no_yy_blocks hinv)
                · rcases uvz_blocksCross_range hinv hbC with ⟨hlo, hhi⟩
                  by_cases hpos : 1 ≤ delta
                  · rcases uvz_blocksCross_pos_period_Y hinv hpos hhi hbC with ⟨hp1, hpd, _, _, hVfm⟩
                    have := hmin_V _ hp1 (by omega) hVfm
                    omega
                  · let r := (-delta).toNat
                    have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
                    have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
                    rcases uvz_blocksCross_nonpos_fullMatch_Y hinv (by dsimp [r]; omega) hbC' with
                      ⟨hdr, hYc, hYfm⟩
                    have hr_ge : pV - dstar - 1 ≤ r := by
                      by_cases hlt_L : dstar + 1 + r < L
                      · have := hmin_V (dstar + 1 + r) (by omega) hlt_L (fullMatch1_V_of_lt_L (by omega) hlt_L hYfm)
                        omega
                      · dsimp [L] at *; omega
                    by_cases hr_ge_pV : pV ≤ r
                    · right; right
                      refine ⟨-((r - pV : Nat) : Int), ?_, ?_⟩
                      · intro x hx y hy hrel
                        have hy_eq : y = x + (r - pV) := by omega
                        by_cases hy_lt_L' : y < m - dstar - 1 - pV
                        · dsimp [X', Y', contractX_ss, contractY_ss]
                          simp only [hy_lt_L', ↓reduceDIte]
                          have hV_eq : Y ⟨y, by omega⟩ = Y ⟨y + pV, by omega⟩ :=
                            hV y (Nat.add_lt_of_lt_sub hy_lt_L')
                          rw [hV_eq]
                          exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
                        · dsimp [X', Y', contractX_ss, contractY_ss]
                          simp only [hy_lt_L', ↓reduceDIte]
                          exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
                      · refine ⟨dstar, by omega, dstar + r - pV, by omega, by omega, Or.inl ?_⟩
                        have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
                        by_cases hy_lt_L' : dstar + r - pV < m - dstar - 1 - pV
                        · dsimp [X', Y', contractX_ss, contractY_ss]
                          simp only [hy_lt_L', ↓reduceDIte]
                          have hV_eq : Y ⟨dstar + r - pV, by omega⟩ = Y ⟨dstar + r, hdr⟩ := by
                            have hv := hV (dstar + r - pV) (Nat.add_lt_of_lt_sub hy_lt_L')
                            have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin L) = ⟨dstar + r, by omega⟩ :=
                              Fin.ext (by dsimp; omega)
                            rw [hidx] at hv
                            exact hv
                          exact ⟨hst, by rw [hV_eq, hYc]⟩
                        · dsimp [X', Y', contractX_ss, contractY_ss]
                          simp only [hy_lt_L', ↓reduceDIte]
                          have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
                            Fin.ext (by dsimp; omega)
                          exact ⟨hst, by rw [hidx, hYc]⟩
                    · by_cases hr_eq_pV : r = pV - dstar - 1
                      · rcases hhalf with hsmall | ⟨h2p, h2pm, hY_pV⟩
                        · have hY'_eq : ∀ (y : Nat) (hy : y < m - pV), Y' ⟨y, hy⟩ = Y ⟨y, by omega⟩ := by
                            intro y hy
                            dsimp [Y', contractY_ss]
                            split
                            · rfl
                            · have h1 := hYfm y (by omega)
                              have hidx : (⟨y + (dstar + 1 + r), by omega⟩ : Fin m) = ⟨y + pV, by omega⟩ :=
                                Fin.ext (by dsimp; omega)
                              rw [hidx] at h1
                              exact h1.symm
                          right; right
                          refine ⟨-(r : Int), ?_, ?_⟩
                          · intro x hx y hy hrel
                            dsimp [X', contractX_ss]
                            rw [hY'_eq y hy]
                            exact hbC'.1 x (by omega) y (by omega) hrel
                          · refine ⟨dstar, by omega, dstar + r, by omega, by omega, Or.inl ?_⟩
                            have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
                            dsimp [X', contractX_ss]
                            rw [hY'_eq (dstar + r) (by omega), hYc]
                            exact ⟨hst, rfl⟩
                        · right; right
                          have hbC'' : BlocksCross X Y c (-((pV - dstar - 1 : Nat) : Int)) := by
                            rw [← hr_eq_pV]; exact hbC'
                          exact ⟨_, uvz_yx_pV_descend_of_fullMatch_Y hinv hpV_ge
                            (by dsimp [L] at *; omega) h2pm hY_pV hbC''⟩
                      · exfalso
                        let q0 := dstar + 1 + r - pV
                        have hq0_pos : 1 ≤ q0 := by dsimp [q0]; omega
                        have hq0_le : q0 ≤ dstar := by dsimp [q0]; omega
                        have hV'_q0 : FullMatch1 V' q0 :=
                          uvz_proj_V'_of_fullMatch_V (p := dstar + 1 + r) hm hpV_pos (by dsimp [L] at *; omega) hV hmin_V
                            (by omega) (by omega)
                            (fullMatch1_V_of_lt_L (by omega) (by omega) hYfm)
                        exact hbranchC ⟨q0, hq0_pos, hq0_le, hV'_q0⟩
              have hb0' := hdesc_B hb0
              have hb1' := hdesc_B hb1
              have hb2' := hdesc_B hb2
              have hb3' := hdesc_B hb3
              rcases uvz_contract_build_next hinv hpV_pos hpV_ge (by dsimp [L] at *; omega)
                  hV hmin_V h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3' with ⟨_, hinv'⟩
              exact ih (m - pV) (by omega) X' Y' hinv' h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3'
        · exact uvz_case3_at_most_three hd1 hm hinv.hstar hinv.huvz
            (fun p hp1 hpd hfm => hex_short ⟨p, hp1, hpd, hfm⟩)
            (fun p hp1 hpm hfm => hex_mid ⟨p, hp1, by dsimp [L]; omega, hfm⟩)
            h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3

/-- **Master `2H_single` Closure Theorem**:
    No `SquareRegime2BoundAt m dstar` counterexample (`1 ≤ d*`, `2*d* + 3 ≤ m`, `?`-free)
    can have a unique `.star` slot (`|S| = 1`). -/
theorem single_star_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (huniq : ∃ u₀ : VSlot m m, ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = u₀)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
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
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  rcases single_star_normalize hd1 hm hmin huniq hnq h01 h02 h03 h12 h13 h23
      hreach hcolconn hb0 hb1 hb2 hb3 with
    ⟨X₀, Y₀, hinv₀, hb0', hb1', hb2', hb3'⟩
  exact single_star_inv_at_most_three m X₀ Y₀ hinv₀ h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3'

end WordOverlapProofs.Pair
