/-
  Shared pigeonhole, modular-cycle, rotation, and window-exclusion helpers for
  the one-sided Square Regime 2 proofs (`1 ≤ d*`, `2*d* + 3 ≤ m`).

  Also provides `contractX_ss` and `fullMatch1_V_min_exists`, reused by
  `OneSidedClose.lean` and `OneSidedMain.lean`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.NoCrossF

namespace WordOverlapProofs.Pair

/-! ### Part 1: Pigeonhole, Modular Cycle & Rotation Helpers -/

theorem pigeonhole_four_2_2 {α : Type} {P₁ P₂ : α → Prop} {c₀ c₁ c₂ c₃ : α}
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

theorem pigeonhole_three_1_2 {α : Type} {P₁ P₂ : α → Prop} {x y z : α}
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

theorem pigeonhole_four_1_1_2 {α : Type} {P₀ P₁ P₂ : α → Prop} {c₀ c₁ c₂ c₃ : α}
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

theorem pigeonhole_three_two {α : Type} {P₀ P₁ P₂ : α → Prop} {a x y z : α}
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

theorem pigeonhole_four_1_2_2 {α : Type} {P₀ P₁ P₂ : α → Prop} {c₀ c₁ c₂ c₃ : α}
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
theorem pure_rotation_hits_break {n : Nat} {α : Type} (hn : 0 < n)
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

theorem period_on_pos_eq_mod {s a : Nat} {α : Type} (ha : a + 2 ≤ s)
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
theorem H_cycle_three_colors :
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


/-! ### Part 2: Shared Contraction & Pair-Relation Helpers -/

/-- Contracted first word `X' = X[:m - pV]`. -/
def contractX_ss {m q : Nat} (X : PWord m q) (pV : Nat) : PWord (m - pV) q :=
  fun i => X ⟨i.val, by omega⟩

theorem fullMatch1_V_min_exists {L q : Nat} {V : PWord L q}
    (h : ∃ p, 0 < p ∧ p < L ∧ FullMatch1 V p) :
    ∃ p₀, 0 < p₀ ∧ p₀ < L ∧ FullMatch1 V p₀ ∧ ∀ p, 0 < p → p < L → FullMatch1 V p → p₀ ≤ p := by
  rcases exists_min_nat h with ⟨p₀, ⟨hp0, hpm, hfm⟩, hmin⟩
  exact ⟨p₀, hp0, hpm, hfm, fun p hp0' hpm' hfm' => hmin p ⟨hp0', hpm', hfm'⟩⟩

theorem pairRel_eq_of_nonstar {q : Nat} {c : Fin q} {x y : Sym q}
    (hx : x ≠ .star) (hy : y ≠ .star)
    (h : x = y ∨ (x = .star ∧ y = .col c) ∨ (x = .col c ∧ y = .star)) :
    x = y := by
  rcases h with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd hst hx
  · exact absurd hst hy


theorem cross_neg_window_at_most_two {mX mY q dstar lo hi : Nat}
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


end WordOverlapProofs.Pair
