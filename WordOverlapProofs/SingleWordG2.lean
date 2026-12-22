/-
  Single-word G_2(v) Rosetta Stone:
  Proves `single_word_g2_m2_strong` (`deg_{<= minDist(C)}(C) <= 1`) and its
  corollary `single_word_g2_one_degenerate` (every single-word 2-edge graph
  `G_2(v)` is 1-degenerate, i.e., a forest).

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.SingleWord

namespace WordOverlapProofs.SingleWord

/-! ### Equivalence Relation, Representatives, and `G_2(v)` -/

theorem acEquiv_trans {m : Nat} {v : BoolVec m} {a b c : Fin m}
    (h1 : ACEquiv v a b) (h2 : ACEquiv v b c) : ACEquiv v a c := by
  induction h1 with
  | refl _ => exact h2
  | stepFwd hs _ ih => exact .stepFwd hs (ih h2)
  | stepBwd hs _ ih => exact .stepBwd hs (ih h2)

theorem acEquiv_symm {m : Nat} {v : BoolVec m} {a b : Fin m}
    (h : ACEquiv v a b) : ACEquiv v b a := by
  induction h with
  | refl _ => exact .refl _
  | stepFwd hs _ ih => exact acEquiv_trans ih (.stepBwd hs (.refl _))
  | stepBwd hs _ ih => exact acEquiv_trans ih (.stepFwd hs (.refl _))

def acSetoid {m : Nat} (v : BoolVec m) : Setoid (Fin m) where
  r := ACEquiv v
  iseqv := { refl := ACEquiv.refl, symm := acEquiv_symm, trans := acEquiv_trans }

/-- Component quotient `V(H(v))` for a single-word autocorrelation vector `v`. -/
abbrev Comp1 {m : Nat} (v : BoolVec m) := Quotient (acSetoid v)

def compOf1 {m : Nat} (v : BoolVec m) (i : Fin m) : Comp1 v :=
  Quotient.mk (acSetoid v) i

theorem compOf1_eq_iff {m : Nat} {v : BoolVec m} {i j : Fin m} :
    compOf1 v i = compOf1 v j ↔ ACEquiv v i j :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private theorem exists_comp1_rep {m : Nat} {v : BoolVec m} (C : Comp1 v) :
    ∃ a : Fin m, compOf1 v a = C :=
  Quotient.ind (motive := fun c => ∃ a : Fin m, compOf1 v a = c) (fun a => ⟨a, rfl⟩) C

/-- Choice of canonical slot representative `Fin m` for any component `C : Comp1 v`. -/
noncomputable def compRep {m : Nat} {v : BoolVec m} (C : Comp1 v) : Fin m :=
  Classical.choose (exists_comp1_rep C)

theorem compRep_spec {m : Nat} {v : BoolVec m} (C : Comp1 v) :
    compOf1 v (compRep C) = C :=
  Classical.choose_spec (exists_comp1_rep C)

/-- Canonical representative word `Fin m → Fin m` realizing the 1-bit equality components of `v`. -/
noncomputable def quotWord {m : Nat} (v : BoolVec m) : Word m m :=
  fun i => compRep (compOf1 v i)

theorem quotWord_eq_iff {m : Nat} {v : BoolVec m} {i j : Fin m} :
    quotWord v i = quotWord v j ↔ compOf1 v i = compOf1 v j :=
  ⟨fun h => by
    rw [← compRep_spec (compOf1 v i), ← compRep_spec (compOf1 v j)]
    exact congrArg (compOf1 v) h,
   fun h => congrArg compRep h⟩

/-- Boundary distance of position `i : Fin m`. -/
def slotDist (m : Nat) (i : Fin m) : Nat :=
  min i.val (m - 1 - i.val)

/-- Total preorder comparing minimum boundary distance: `minDist N ≤ minDist C`. -/
def minDistLeComp1 {m : Nat} (v : BoolVec m) (N C : Comp1 v) : Prop :=
  ∀ i : Fin m, compOf1 v i = C → ∃ j : Fin m, compOf1 v j = N ∧ slotDist m j ≤ slotDist m i

theorem minDistLeComp1_refl {m : Nat} {v : BoolVec m} (C : Comp1 v) :
    minDistLeComp1 v C C :=
  fun i hi => ⟨i, hi, Nat.le_refl _⟩

theorem minDistLeComp1_trans {m : Nat} {v : BoolVec m} {A B C : Comp1 v}
    (h1 : minDistLeComp1 v A B) (h2 : minDistLeComp1 v B C) : minDistLeComp1 v A C := by
  intro i hi
  rcases h2 i hi with ⟨j, hj, hji⟩
  rcases h1 j hj with ⟨k, hk, hkj⟩
  exact ⟨k, hk, Nat.le_trans hkj hji⟩

theorem minDistLeComp1_total {m : Nat} {v : BoolVec m} (A B : Comp1 v) :
    minDistLeComp1 v A B ∨ minDistLeComp1 v B A := by
  by_cases h : minDistLeComp1 v A B
  · exact Or.inl h
  · right
    intro j hj
    apply Classical.byContradiction
    intro hno
    apply h
    intro i hi
    cases Nat.lt_or_ge (slotDist m j) (slotDist m i) with
    | inl hlt => exact ⟨j, hj, Nat.le_of_lt hlt⟩
    | inr hge => exact False.elim (hno ⟨i, hi, hge⟩)

/-- Undirected `2`-edge `{C₁, C₂}` in `G_2(v)`: a `0`-shift `v s = false` whose
    disagreeing pairs involve only `{C₁, C₂}`. -/
def G2Edge1 {m : Nat} (v : BoolVec m) (C₁ C₂ : Comp1 v) : Prop :=
  C₁ ≠ C₂ ∧
  ∃ s : Fin m,
    v s = false ∧
    (∃ (j : Nat) (hj : s.val + j < m), compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩) ∧
    ∀ (j : Nat) (hj : s.val + j < m),
      let cu := compOf1 v ⟨s.val + j, hj⟩
      let cv := compOf1 v ⟨j, by omega⟩
      cu = cv ∨ (cu = C₁ ∧ cv = C₂) ∨ (cu = C₂ ∧ cv = C₁)

/-! ### Modular Period and Shift Helpers -/

private abbrev ShiftOnlyPair {m : Nat} (v : BoolVec m) (s : Fin m) (C₁ C₂ : Comp1 v) : Prop :=
  ∀ (j : Nat) (hj : s.val + j < m),
    compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ ∨
    (compOf1 v ⟨s.val + j, hj⟩ = C₁ ∧ compOf1 v ⟨j, by omega⟩ = C₂) ∨
    (compOf1 v ⟨s.val + j, hj⟩ = C₂ ∧ compOf1 v ⟨j, by omega⟩ = C₁)

private theorem compOf1_add_p {m q p : Nat} {w : Word m q}
    (hp0 : 0 < p) (hpm : p < m) (hwp : HasPeriod w p)
    (i j : Fin m) (hmod : i.val % p = j.val % p) :
    ACEquiv (autocorrOf w) i j := by
  have hstep : ∀ (a b : Nat) (_hb : b < m) (_hle : a ≤ b), a % p = b % p →
      ACEquiv (autocorrOf w) ⟨b, by omega⟩ ⟨a, by omega⟩ := by
    intro a b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb hle hmod'
      by_cases hlt : a + p ≤ b
      · have h1 := ACShiftStep.mk ⟨p, hpm⟩ (b - p) (by dsimp; omega) (hasPeriod_iff_overlapMatch.mp hwp)
        rw [show (⟨(⟨p, hpm⟩ : Fin m).val + (b - p), by dsimp; omega⟩ : Fin m) = ⟨b, hb⟩ from Fin.ext (by dsimp; omega)] at h1
        have hm : a % p = (b - p) % p := by
          rw [hmod', ← Nat.add_mod_right (b - p) p, Nat.sub_add_cancel (by omega)]
        exact .stepFwd h1 (ih (b - p) (by omega) (by omega) (by omega) hm)
      · have hba : b = a := by
          have hd : b - a = p * (b / p - a / p) := by
            rw [Nat.mul_sub_left_distrib]
            have := Nat.div_add_mod a p; have := Nat.div_add_mod b p; omega
          cases hk : b / p - a / p with
          | zero => rw [hk, Nat.mul_zero] at hd; omega
          | succ k => rw [hk, Nat.mul_succ] at hd; omega
        subst hba; exact .refl _
  by_cases hle : i.val ≤ j.val
  · exact acEquiv_symm (hstep i.val j.val j.isLt hle hmod)
  · exact hstep j.val i.val i.isLt (by omega) hmod.symm

private theorem quotWord_mod_eq {m q p : Nat} {w : Word m q}
    (hp0 : 0 < p) (hpm : p < m) (hwp : HasPeriod w p)
    (i j : Fin m) (hmod : i.val % p = j.val % p) :
    quotWord (autocorrOf w) i = quotWord (autocorrOf w) j :=
  quotWord_eq_iff.mpr (compOf1_eq_iff.mpr (compOf1_add_p hp0 hpm hwp i j hmod))

private theorem g2Edge1_exists_witness_pair {m : Nat} {v : BoolVec m} {C₁ C₂ : Comp1 v}
    {s : Fin m} {j : Nat} (hj : s.val + j < m)
    (hcu : compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩)
    (hall : ShiftOnlyPair v s C₁ C₂) :
    (compOf1 v ⟨s.val + j, hj⟩ = C₁ ∧ compOf1 v ⟨j, by omega⟩ = C₂) ∨
    (compOf1 v ⟨s.val + j, hj⟩ = C₂ ∧ compOf1 v ⟨j, by omega⟩ = C₁) := by
  rcases hall j hj with heq | h12 | h21
  · exact absurd heq hcu
  · exact Or.inl h12
  · exact Or.inr h21

private theorem g2Edge1_two_pairs_ne {m : Nat} {v : BoolVec m} {C₁ C₂ : Comp1 v}
    {s : Fin m} {j₁ j₂ : Nat}
    (hj₁ : s.val + j₁ < m) (hj₂ : s.val + j₂ < m)
    (h1 : compOf1 v ⟨s.val + j₁, hj₁⟩ ≠ compOf1 v ⟨j₁, by omega⟩)
    (h2 : compOf1 v ⟨s.val + j₂, hj₂⟩ ≠ compOf1 v ⟨j₂, by omega⟩)
    (hA : compOf1 v ⟨s.val + j₂, hj₂⟩ ≠ compOf1 v ⟨s.val + j₁, hj₁⟩)
    (hB : compOf1 v ⟨s.val + j₂, hj₂⟩ ≠ compOf1 v ⟨j₁, by omega⟩)
    (hall : ShiftOnlyPair v s C₁ C₂) : False := by
  rcases g2Edge1_exists_witness_pair hj₁ h1 hall with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  rcases g2Edge1_exists_witness_pair hj₂ h2 hall with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact hA (hc.trans ha.symm)
  · exact hB (hc.trans hb.symm)
  · exact hB (hc.trans hb.symm)
  · exact hA (hc.trans ha.symm)

/-! ### Case 0: Unbordered Word (`findPeriodFrom w 1 (m - 1) = none`) -/

private theorem acEquiv_eq_of_no_period {m q : Nat} {w : Word m q}
    (hnone : findPeriodFrom w 1 (m - 1) = none) {a b : Fin m}
    (h : ACEquiv (autocorrOf w) a b) : a = b := by
  have hfalse := findPeriodFrom_none w 1 (m - 1) hnone
  have hstep : ∀ {x y : Fin m}, ACShiftStep (autocorrOf w) x y → x = y := by
    rintro x y ⟨s, j, hj, hbit⟩
    by_cases hs0 : s.val = 0
    · exact Fin.ext (by dsimp; omega)
    · change overlapMatch w w s = true at hbit
      rw [hfalse s (by omega) (by omega)] at hbit; exact Bool.noConfusion hbit
  induction h with
  | refl _ => rfl
  | stepFwd hs _ ih => exact (hstep hs).trans ih
  | stepBwd hs _ ih => exact (hstep hs).symm.trans ih

private theorem single_word_g2_unbordered {m q : Nat} {w : Word m q}
    (hm2 : 2 ≤ m) (hnone : findPeriodFrom w 1 (m - 1) = none)
    {C N₁ N₂ : Comp1 (autocorrOf w)}
    (h1 : G2Edge1 (autocorrOf w) C N₁) (h2 : G2Edge1 (autocorrOf w) C N₂) :
    N₁ = N₂ := by
  have cne : ∀ (a b : Fin m), a.val ≠ b.val → compOf1 (autocorrOf w) a ≠ compOf1 (autocorrOf w) b :=
    fun _ _ hne h => hne (Fin.val_eq_of_eq (acEquiv_eq_of_no_period hnone (compOf1_eq_iff.mp h)))
  have shift_is_end : ∀ {C₁ C₂ : Comp1 (autocorrOf w)} (s : Fin m),
      (∃ (j : Nat) (hj : s.val + j < m), compOf1 (autocorrOf w) ⟨s.val + j, hj⟩ ≠ compOf1 (autocorrOf w) ⟨j, by omega⟩) →
      ShiftOnlyPair (autocorrOf w) s C₁ C₂ → s.val = m - 1 := by
    intro C₁ C₂ s hex hall
    by_cases hs0 : s.val = 0
    · exfalso; rcases hex with ⟨j, hj, hne⟩; exact hne (by congr 1; exact Fin.ext (by dsimp; omega))
    · by_cases hsm : s.val < m - 1
      · exact False.elim (g2Edge1_two_pairs_ne (j₁ := 0) (j₂ := 1) (by omega) (by omega)
          (cne _ _ (by dsimp; omega)) (cne _ _ (by dsimp; omega))
          (cne _ _ (by dsimp; omega)) (cne _ _ (by dsimp; omega)) hall)
      · omega
  rcases h1 with ⟨hne1, s1, _, hex1, hall1⟩
  rcases h2 with ⟨_, s2, _, hex2, hall2⟩
  have hs1 : s1.val = m - 1 := shift_is_end s1 hex1 hall1
  have hs2 : s2.val = m - 1 := shift_is_end s2 hex2 hall2
  have hsame : (⟨s1.val + 0, by omega⟩ : Fin m) = ⟨s2.val + 0, by omega⟩ := Fin.ext (by dsimp; omega)
  have p1 := g2Edge1_exists_witness_pair (j := 0) (by omega) (cne _ _ (by dsimp; omega)) hall1
  have p2 := g2Edge1_exists_witness_pair (j := 0) (by omega) (cne _ _ (by dsimp; omega)) hall2
  rw [hsame] at p1
  rcases p1 with ⟨hc1, hn1⟩ | ⟨hn1, hc1⟩ <;> rcases p2 with ⟨hc2, hn2⟩ | ⟨hn2, hc2⟩
  · exact hn1.symm.trans hn2
  · exact absurd (hc2.symm.trans hn1) hne1
  · exact absurd (hc2.symm.trans hn1) hne1
  · exact hn1.symm.trans hn2

/-! ### Bordered Word (`findPeriodFrom w 1 (m - 1) = some p`) -/

private theorem single_word_g2_bordered {m q p : Nat} (w : Word m q)
    (hp1 : 1 ≤ p) (hpm : p < m) (hwp : HasPeriod w p)
    (hmin : ∀ s : Fin m, 1 ≤ s.val → s.val < p → overlapMatch w w s = false)
    (ih : ∀ (m' : Nat), m' < m → ∀ (q' : Nat) (w' : Word m' q') (C N₁ N₂ : Comp1 (autocorrOf w')),
      G2Edge1 (autocorrOf w') C N₁ → G2Edge1 (autocorrOf w') C N₂ →
      minDistLeComp1 (autocorrOf w') N₁ C → minDistLeComp1 (autocorrOf w') N₂ C → N₁ = N₂)
    (C N₁ N₂ : Comp1 (autocorrOf w))
    (h1 : G2Edge1 (autocorrOf w) C N₁) (h2 : G2Edge1 (autocorrOf w) C N₂)
    (hmd1 : minDistLeComp1 (autocorrOf w) N₁ C) (hmd2 : minDistLeComp1 (autocorrOf w) N₂ C) :
    N₁ = N₂ := by
  let L := m - p
  have hL_pos : 0 < L := by omega
  have hL_lt : L < m := by omega
  let w' : Word L q := fun i => w ⟨i.val, by omega⟩
  let v := autocorrOf w
  let v' := autocorrOf w'
  have hv0_true : v ⟨0, by omega⟩ = true := overlapMatch_zero w ⟨0, by omega⟩ rfl
  have hv_shift : ∀ s' : Fin L, v ⟨p + s'.val, by omega⟩ = v' s' :=
    overlapMatch_shift_of_hasPeriod hwp (fun _ _ => rfl)
  have is_pos_bit_ge_p : ∀ {s : Fin m}, 0 < s.val → v s = true → p ≤ s.val := fun {s} hs0 hbit =>
    Classical.byContradiction fun hlt => by
      have hf := hmin s hs0 (by omega)
      change overlapMatch w w s = true at hbit; rw [hf] at hbit; exact Bool.noConfusion hbit
  -- Unified border projection: `isBorder` holds everywhere when `2 * p ≤ m` (`p ≤ L`).
  let emb : Fin L → Fin m := fun i => ⟨i.val, by omega⟩
  let isBorder (a : Fin m) : Prop := a.val < L ∨ p ≤ a.val
  let projB : Fin m → Fin L := fun i =>
    if hi : i.val < L then ⟨i.val, hi⟩
    else if _ : p ≤ i.val then ⟨i.val - p, by omega⟩
    else ⟨0, hL_pos⟩
  have h_gap_isolated : ∀ {i a b : Fin m}, L ≤ i.val → i.val < p → ACEquiv v a b → (a = i ↔ b = i) := by
    intro i a b hiL hip h
    have hstep : ∀ {x y : Fin m}, ACShiftStep v x y → (x = i ↔ y = i) := by
      rintro x y ⟨s, j, hj, hbit⟩
      by_cases hs0 : s.val = 0
      · rw [show (⟨s.val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega)]
      · have hsp : p ≤ s.val := is_pos_bit_ge_p (by omega) hbit
        constructor <;> (intro heq; have := Fin.val_eq_of_eq heq; dsimp at this; omega)
    induction h with
    | refl _ => rfl
    | stepFwd hs _ ih_g => exact (hstep hs).trans ih_g
    | stepBwd hs _ ih_g => exact (hstep hs).symm.trans ih_g
  have h_gap_single : ∀ {i a : Fin m}, L ≤ i.val → i.val < p → compOf1 v a = compOf1 v i → a = i :=
    fun hiL hip h => (h_gap_isolated hiL hip (compOf1_eq_iff.mp h)).mpr rfl
  have h_proj_add_p : ∀ (k : Nat) (hk : k < L) (hpk : p + k < m),
      ACEquiv v' (projB ⟨p + k, hpk⟩) ⟨k, hk⟩ := by
    intro k hk hpk
    by_cases hL : p + k < L
    · simp only [projB, hL, ↓reduceDIte]
      exact compOf1_add_p (w := w') hp1 (by omega) (fun j hj => hwp j (by omega)) ⟨p + k, hL⟩ ⟨k, hk⟩
        (by dsimp; rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod])
    · have hp_ok : p ≤ p + k := by omega
      simp only [projB, hL, hp_ok, ↓reduceDIte]
      rw [show (⟨p + k - p, by omega⟩ : Fin L) = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]
      exact .refl _
  have h_proj_ac : ∀ (a b : Fin m), ACEquiv v a b →
      (isBorder a ↔ isBorder b) ∧ (isBorder a → ACEquiv v' (projB a) (projB b)) := by
    have hstep : ∀ {x y : Fin m}, ACShiftStep v x y →
        (isBorder x ↔ isBorder y) ∧ (isBorder x → ACEquiv v' (projB x) (projB y)) := by
      rintro x y ⟨s, j, hj, hbit⟩
      by_cases hs0 : s.val = 0
      · rw [show (⟨s.val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact ⟨Iff.rfl, fun _ => .refl _⟩
      · have hsp : p ≤ s.val := is_pos_bit_ge_p (by omega) hbit
        have hbx : isBorder ⟨s.val + j, hj⟩ := Or.inr (by dsimp; omega)
        have hby : isBorder ⟨j, by omega⟩ := Or.inl (by dsimp; omega)
        refine ⟨⟨fun _ => hby, fun _ => hbx⟩, fun _ => ?_⟩
        let s' : Fin L := ⟨s.val - p, by omega⟩
        have hs'true : v' s' = true := by
          rw [← hv_shift s', show (⟨p + s'.val, by omega⟩ : Fin m) = s from Fin.ext (by dsimp [s']; omega)]
          exact hbit
        have hpx : ACEquiv v' (projB ⟨s.val + j, hj⟩) ⟨s'.val + j, by dsimp [s']; omega⟩ := by
          have hp_eq : p + (s'.val + j) = s.val + j := by dsimp [s']; omega
          have h := h_proj_add_p (s'.val + j) (by dsimp [s']; omega) (by omega)
          rwa [show (⟨p + (s'.val + j), by omega⟩ : Fin m) = ⟨s.val + j, hj⟩ from Fin.ext hp_eq] at h
        have hpy : projB ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
          have hjL : j < L := by omega
          simp only [projB, hjL, ↓reduceDIte]
        rw [hpy]
        exact acEquiv_trans hpx (.stepFwd (ACShiftStep.mk s' j (by dsimp [s']; omega) hs'true) (.refl _))
    intro a b h
    induction h with
    | refl _ => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | stepFwd hs _ ih_b =>
      exact ⟨(hstep hs).1.trans ih_b.1, fun ha => acEquiv_trans ((hstep hs).2 ha) (ih_b.2 ((hstep hs).1.mp ha))⟩
    | stepBwd hs _ ih_b =>
      exact ⟨(hstep hs).1.symm.trans ih_b.1,
        fun hb => acEquiv_trans (acEquiv_symm ((hstep hs).2 ((hstep hs).1.mpr hb))) (ih_b.2 ((hstep hs).1.mpr hb))⟩
  have hemb_ac : ∀ (a b : Fin L), ACEquiv v' a b → ACEquiv v (emb a) (emb b) := by
    have hstep : ∀ {x y : Fin L}, ACShiftStep v' x y → ACEquiv v (emb x) (emb y) := by
      rintro x y ⟨s', j, hj, hbit⟩
      let sm : Fin m := ⟨p + s'.val, by omega⟩
      have h1 : ACShiftStep v ⟨sm.val + j, by dsimp [sm]; omega⟩ ⟨j, by omega⟩ :=
        ACShiftStep.mk sm j (by dsimp [sm]; omega) (by rw [show v sm = v' s' from hv_shift s', hbit])
      have hx : ACEquiv v (emb ⟨s'.val + j, hj⟩) ⟨p + s'.val + j, by omega⟩ :=
        compOf1_add_p hp1 hpm hwp _ _ (by
          dsimp [emb]; rw [Nat.add_assoc, Nat.add_mod_left])
      exact acEquiv_trans hx (.stepFwd h1 (by rw [show (⟨j, by omega⟩ : Fin m) = emb ⟨j, by omega⟩ from rfl]; exact .refl _))
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | stepFwd hs _ ih_e => exact acEquiv_trans (hstep hs) ih_e
    | stepBwd hs _ ih_e => exact acEquiv_trans (acEquiv_symm (hstep hs)) ih_e
  let mapB : Comp1 v → Comp1 v' :=
    Quotient.lift (fun i => compOf1 v' (projB i)) fun a b hab => by
      by_cases ha : isBorder a
      · exact compOf1_eq_iff.mpr ((h_proj_ac a b hab).2 ha)
      · rw [(h_gap_isolated (by dsimp [isBorder] at ha; omega) (by dsimp [isBorder] at ha; omega) hab).mp rfl]
  have hmapB_emb : ∀ i : Fin L, mapB (compOf1 v (emb i)) = compOf1 v' i := fun i => by
    change compOf1 v' (projB (emb i)) = compOf1 v' i
    simp [projB, emb, i.isLt]
  have h_emb_projB : ∀ i : Fin m, isBorder i → compOf1 v (emb (projB i)) = compOf1 v i := by
    intro i hi
    by_cases hiL : i.val < L
    · rw [show emb (projB i) = i from Fin.ext (by simp [projB, emb, hiL])]
    · have hp_ok : p ≤ i.val := by rcases hi with h1 | h2 <;> omega
      refine compOf1_eq_iff.mpr (compOf1_add_p hp1 hpm hwp _ _ ?_)
      simp only [projB, emb, hiL, hp_ok, ↓reduceDIte]
      have hmod : (p + (i.val - p)) % p = (i.val - p) % p := by
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      rw [Nat.add_sub_cancel' hp_ok] at hmod
      exact hmod.symm
  have hmapB_inj : ∀ {A B : Comp1 v} {iA iB : Fin m},
      isBorder iA → isBorder iB → compOf1 v iA = A → compOf1 v iB = B →
      mapB A = mapB B → A = B := by
    intro A B iA iB hiA hiB hcA hcB hmeq
    subst hcA hcB
    rw [← h_emb_projB iA hiA, ← h_emb_projB iB hiB]
    exact compOf1_eq_iff.mpr (hemb_ac _ _ (compOf1_eq_iff.mp hmeq))
  have hmd_mapB : ∀ {A B : Comp1 v} {iA iB : Fin m},
      isBorder iA → isBorder iB → compOf1 v iA = A → compOf1 v iB = B →
      minDistLeComp1 v A B → minDistLeComp1 v' (mapB A) (mapB B) := by
    intro A B iA iB hiA hiB hcA hcB hmd i' hi'
    have hi'_comp : compOf1 v (emb i') = B :=
      hmapB_inj (Or.inl i'.isLt) hiB rfl hcB (by rw [hmapB_emb, hi'])
    have finish_bdr : ∀ j : Fin m, compOf1 v j = A → slotDist m j ≤ slotDist L i' →
        ∃ j' : Fin L, compOf1 v' j' = mapB A ∧ slotDist L j' ≤ slotDist L i' := by
      intro j hj hle
      have hj_bdr : isBorder j := by
        by_cases hjL : j.val < L
        · exact Or.inl hjL
        · by_cases hjp : p ≤ j.val
          · exact Or.inr hjp
          · exfalso
            have := (h_gap_isolated (by omega) (by omega) (compOf1_eq_iff.mp (hj.trans hcA.symm))).mp rfl
            rcases hiA with h1 | h2 <;> omega
      refine ⟨projB j, by change mapB (compOf1 v j) = mapB A; rw [hj], ?_⟩
      by_cases hjL : j.val < L
      · simp only [slotDist, projB, hjL, ↓reduceDIte] at hle ⊢; omega
      · have hjp : p ≤ j.val := by rcases hj_bdr with h1 | h2 <;> omega
        simp only [slotDist, projB, hjL, hjp, ↓reduceDIte] at hle ⊢; omega
    by_cases hleft : i'.val ≤ L - 1 - i'.val
    · rcases hmd (emb i') hi'_comp with ⟨j, hj, hle⟩
      exact finish_bdr j hj (by simp only [slotDist, emb] at hle ⊢; omega)
    · let i_r : Fin m := ⟨i'.val + p, by omega⟩
      have hi_r_comp : compOf1 v i_r = B := by
        rw [← hi'_comp]
        exact compOf1_eq_iff.mpr (compOf1_add_p hp1 hpm hwp _ _ (by
          dsimp [i_r, emb]; rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]))
      rcases hmd i_r hi_r_comp with ⟨j, hj, hle⟩
      exact finish_bdr j hj (by simp only [slotDist, i_r] at hle ⊢; omega)
  have h_shift_ge_p_to_v' : ∀ {A B : Comp1 v} {iA iB : Fin m},
      isBorder iA → isBorder iB → compOf1 v iA = A → compOf1 v iB = B →
      ∀ (s : Fin m), v s = false →
      (∃ (j : Nat) (hj : s.val + j < m), compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩) →
      ShiftOnlyPair v s A B → p ≤ s.val →
      G2Edge1 v' (mapB A) (mapB B) := by
    intro A B iA iB hiA hiB hcA hcB s hzero hex hall hsp
    have hne : A ≠ B := fun hAB => by
      rcases hex with ⟨j, hj, hjne⟩
      rcases g2Edge1_exists_witness_pair hj hjne hall with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hjne (ha.trans (hAB.trans hb.symm))
      · exact hjne (ha.trans (hAB.symm.trans hb.symm))
    let s' : Fin L := ⟨s.val - p, by omega⟩
    have hs'zero : v' s' = false := by
      rw [← hv_shift s', show (⟨p + s'.val, by omega⟩ : Fin m) = s from Fin.ext (by dsimp [s']; omega)]
      exact hzero
    have h_map_sj : ∀ (k : Nat) (hk : s'.val + k < L),
        mapB (compOf1 v ⟨s.val + k, by dsimp [s'] at hk; omega⟩) = compOf1 v' ⟨s'.val + k, hk⟩ := by
      intro k hk
      have hp_eq : p + (s'.val + k) = s.val + k := by dsimp [s']; omega
      have h := compOf1_eq_iff.mpr (h_proj_add_p (s'.val + k) hk (by omega))
      change compOf1 v' (projB ⟨s.val + k, by dsimp [s'] at hk; omega⟩) = compOf1 v' ⟨s'.val + k, hk⟩
      rwa [show (⟨p + (s'.val + k), by omega⟩ : Fin m) = ⟨s.val + k, by dsimp [s'] at hk; omega⟩ from Fin.ext hp_eq] at h
    refine ⟨fun hm => hne (hmapB_inj hiA hiB hcA hcB hm), s', hs'zero, ?_, ?_⟩
    · rcases hex with ⟨j, hj, hjne⟩
      refine ⟨j, by dsimp [s']; omega, ?_⟩
      rw [← h_map_sj j (by dsimp [s']; omega), ← hmapB_emb ⟨j, by omega⟩]
      exact fun heq => hjne (hmapB_inj (Or.inr (by dsimp; omega)) (Or.inl (by dsimp; omega)) rfl rfl heq)
    · intro j hj
      rw [← h_map_sj j hj, ← hmapB_emb ⟨j, by dsimp [s'] at hj; omega⟩]
      rcases hall j (by dsimp [s'] at hj; omega) with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl (congrArg mapB heq)
      · exact Or.inr (Or.inl ⟨congrArg mapB ha, congrArg mapB hb⟩)
      · exact Or.inr (Or.inr ⟨congrArg mapB ha, congrArg mapB hb⟩)
  -- Dispatch into `2 * p ≤ m`, `g ≥ 2`, and `g = 1`.
  by_cases h2p : 2 * p ≤ m
  · have hp_le_L : p ≤ L := by omega
    have hall_bdr : ∀ i : Fin m, isBorder i := fun i => by dsimp [isBorder]; omega
    have hg2_map : ∀ {X Y : Comp1 v}, G2Edge1 v X Y → G2Edge1 v' (mapB X) (mapB Y) := by
      intro X Y ⟨hneXY, s, hzero, hex, hall⟩
      by_cases hsp : p ≤ s.val
      · exact h_shift_ge_p_to_v' (hall_bdr (compRep X)) (hall_bdr (compRep Y))
          (compRep_spec X) (compRep_spec Y) s hzero hex hall hsp
      · have hs_pos : 0 < s.val := Classical.byContradiction fun hs0 => by
          rcases hex with ⟨j, hj, hjne⟩
          exact hjne (by congr 1; exact Fin.ext (by dsimp; omega))
        let merged : Word m m := fun i => if quotWord v i = compRep X then compRep Y else quotWord v i
        have hmp : HasPeriod merged p := fun j hj => by
          dsimp [merged]
          rw [quotWord_mod_eq hp1 hpm hwp ⟨p + j, hj⟩ ⟨j, by omega⟩
            (by dsimp; rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod])]
        have hms : HasPeriod merged s.val := fun j hj => by
          dsimp [merged]
          rcases hall j hj with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [quotWord_eq_iff.mpr heq]
          · have h1 : quotWord v ⟨s.val + j, hj⟩ = compRep X := congrArg compRep ha
            have h2 : quotWord v ⟨j, by omega⟩ = compRep Y := congrArg compRep hb
            rw [h1, h2]; by_cases hYX : compRep Y = compRep X <;> simp [hYX]
          · have h1 : quotWord v ⟨s.val + j, hj⟩ = compRep Y := congrArg compRep ha
            have h2 : quotWord v ⟨j, by omega⟩ = compRep X := congrArg compRep hb
            rw [h1, h2]; by_cases hYX : compRep Y = compRep X <;> simp [hYX]
        let d := Nat.gcd p s.val
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s.val hp1
        have hd_le_s : d ≤ s.val := Nat.le_of_dvd hs_pos (Nat.gcd_dvd_right p s.val)
        have hmd_per : HasPeriod merged d := fine_wilf hmp hms hp1 hs_pos (by omega)
        let d' : Fin L := ⟨d, by omega⟩
        have hd_zero : v' d' = false := by
          cases hvd : v' d' with
          | false => rfl
          | true =>
            have hwd : HasPeriod w d := hasPeriod_of_prefix_dvd hp1 hpm hwp
              (Nat.gcd_dvd_left p s.val) hp_le_L (hasPeriod_iff_overlapMatch.mpr hvd)
            have hf := hmin ⟨d, by omega⟩ hd_pos (by dsimp; omega)
            rw [hasPeriod_iff_overlapMatch.mp hwd] at hf; exact Bool.noConfusion hf
        have hex_d : ∃ (j : Nat) (hj : d'.val + j < L), compOf1 v' ⟨d'.val + j, hj⟩ ≠ compOf1 v' ⟨j, by omega⟩ := by
          rcases exists_mismatch_of_false_bit (rfl : autocorrOf w' = v') d' hd_zero with ⟨j, hj, hne_w⟩
          exact ⟨j, hj, fun hc => hne_w (eq_of_acEquiv (rfl : autocorrOf w' = v') (compOf1_eq_iff.mp hc))⟩
        have to_comp : ∀ (u : Fin m) (Z : Comp1 v), quotWord v u = compRep Z → compOf1 v u = Z :=
          fun u Z hu => by rw [← compRep_spec Z, ← hu]; exact (compRep_spec (compOf1 v u)).symm
        have h_or : ∀ a b : Fin m, merged a = merged b →
            compOf1 v a = compOf1 v b ∨ (compOf1 v a = X ∧ compOf1 v b = Y) ∨ (compOf1 v a = Y ∧ compOf1 v b = X) := by
          intro a b hab; dsimp [merged] at hab
          by_cases ha : quotWord v a = compRep X <;> by_cases hb : quotWord v b = compRep X <;>
            simp only [ha, hb, ↓reduceIte] at hab
          · exact Or.inl (quotWord_eq_iff.mp (ha.trans hb.symm))
          · exact Or.inr (Or.inl ⟨to_comp a X ha, to_comp b Y hab.symm⟩)
          · exact Or.inr (Or.inr ⟨to_comp a Y hab, to_comp b X hb⟩)
          · exact Or.inl (quotWord_eq_iff.mp hab)
        have hne_map : mapB X ≠ mapB Y :=
          fun h => hneXY (hmapB_inj (hall_bdr (compRep X)) (hall_bdr (compRep Y)) (compRep_spec X) (compRep_spec Y) h)
        refine ⟨hne_map, d', hd_zero, hex_d, fun j hj => ?_⟩
        rw [← hmapB_emb ⟨d'.val + j, hj⟩, ← hmapB_emb ⟨j, by omega⟩]
        rcases h_or _ _ (hmd_per j (by dsimp [d'] at hj; omega)) with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (congrArg mapB heq)
        · exact Or.inr (Or.inl ⟨congrArg mapB ha, congrArg mapB hb⟩)
        · exact Or.inr (Or.inr ⟨congrArg mapB ha, congrArg mapB hb⟩)
    exact hmapB_inj (hall_bdr (compRep N₁)) (hall_bdr (compRep N₂)) (compRep_spec N₁) (compRep_spec N₂)
      (ih L hL_lt q w' (mapB C) (mapB N₁) (mapB N₂) (hg2_map h1) (hg2_map h2)
        (hmd_mapB (hall_bdr (compRep N₁)) (hall_bdr (compRep C)) (compRep_spec N₁) (compRep_spec C) hmd1)
        (hmd_mapB (hall_bdr (compRep N₂)) (hall_bdr (compRep C)) (compRep_spec N₂) (compRep_spec C) hmd2))
  · -- `2 * p > m`, so `g = 2 * p - m ≥ 1`.
    let g := 2 * p - m
    have gap_ne : ∀ (a b : Fin m), L ≤ a.val → a.val < p → b.val ≠ a.val →
        compOf1 v a ≠ compOf1 v b := fun a b ha1 ha2 hne h =>
      hne (Fin.val_eq_of_eq (h_gap_single ha1 ha2 h.symm))
    by_cases hg2 : 2 ≤ g
    · have no_small_g2 : ∀ {X Y : Comp1 v} (s : Fin m), v s = false → ShiftOnlyPair v s X Y → p ≤ s.val := by
        intro X Y s hzero hall
        apply Classical.byContradiction; intro hlt
        by_cases hs0 : s.val = 0
        · rw [show s = ⟨0, by omega⟩ from Fin.ext hs0, hv0_true] at hzero; exact Bool.noConfusion hzero
        · by_cases hsL : s.val ≤ L
          · exact g2Edge1_two_pairs_ne (j₁ := L - s.val) (j₂ := L + 1 - s.val) (by omega) (by omega)
              (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
              (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
              (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).symm
              (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)) hall
          · by_cases hsp1 : s.val < p - 1
            · exact g2Edge1_two_pairs_ne (j₁ := 0) (j₂ := 1) (by omega) (by omega)
                (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
                (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
                (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).symm
                (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)) hall
            · have p1 := g2Edge1_exists_witness_pair (j := 0) (by omega)
                (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)) hall
              have p2 := g2Edge1_exists_witness_pair (j := L) (by omega)
                (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).symm hall
              rcases p1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases p2 with ⟨_, h2b⟩ | ⟨_, h2b⟩
              · exact gap_ne ⟨L, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (h2b.trans h1b.symm)
              · exact gap_ne ⟨L, by omega⟩ ⟨s.val + 0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (h2b.trans h1a.symm)
              · exact gap_ne ⟨L, by omega⟩ ⟨s.val + 0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (h2b.trans h1a.symm)
              · exact gap_ne ⟨L, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (h2b.trans h1b.symm)
      have bdr_of_edge : ∀ {X Y : Comp1 v}, G2Edge1 v X Y →
          (∃ iX : Fin m, isBorder iX ∧ compOf1 v iX = X) ∧
          (∃ iY : Fin m, isBorder iY ∧ compOf1 v iY = Y) := by
        intro X Y ⟨_, s, hzero, ⟨j, hj, hjne⟩, hall⟩
        have hsp : p ≤ s.val := no_small_g2 s hzero hall
        rcases g2Edge1_exists_witness_pair hj hjne hall with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨⟨_, Or.inr (by dsimp; omega), ha⟩, ⟨_, Or.inl (by dsimp; omega), hb⟩⟩
        · exact ⟨⟨_, Or.inl (by dsimp; omega), hb⟩, ⟨_, Or.inr (by dsimp; omega), ha⟩⟩
      rcases bdr_of_edge h1 with ⟨⟨iC, hiC, hcC⟩, ⟨iN₁, hiN₁, hcN₁⟩⟩
      rcases bdr_of_edge h2 with ⟨_, ⟨iN₂, hiN₂, hcN₂⟩⟩
      rcases h1 with ⟨_, s1, hz1, hex1, hall1⟩
      rcases h2 with ⟨_, s2, hz2, hex2, hall2⟩
      exact hmapB_inj hiN₁ hiN₂ hcN₁ hcN₂
        (ih L hL_lt q w' (mapB C) (mapB N₁) (mapB N₂)
          (h_shift_ge_p_to_v' hiC hiN₁ hcC hcN₁ s1 hz1 hex1 hall1 (no_small_g2 s1 hz1 hall1))
          (h_shift_ge_p_to_v' hiC hiN₂ hcC hcN₂ s2 hz2 hex2 hall2 (no_small_g2 s2 hz2 hall2))
          (hmd_mapB hiN₁ hiC hcN₁ hcC hmd1) (hmd_mapB hiN₂ hiC hcN₂ hcC hmd2))
    · -- Subcase `g = 1`.
      have hg1 : g = 1 := by omega
      let iMid : Fin m := ⟨L, by omega⟩
      let cMid : Comp1 v := compOf1 v iMid
      have hmid_eq : ∀ {a : Fin m}, compOf1 v a = cMid → a.val = L := fun ha =>
        Fin.val_eq_of_eq (h_gap_single (i := iMid) (Nat.le_refl L) (by dsimp [iMid]; omega) ha)
      have has_bdr_or_mid : ∀ A : Comp1 v, A = cMid ∨ ∃ iA : Fin m, isBorder iA ∧ compOf1 v iA = A := fun A =>
        if hmid : (compRep A).val = L then
          Or.inl (by rw [← compRep_spec A]; congr 1; exact Fin.ext hmid)
        else Or.inr ⟨compRep A, by dsimp [isBorder]; omega, compRep_spec A⟩
      rcases has_bdr_or_mid C with hC_mid | ⟨iC, hiC, hcC⟩
      · subst hC_mid
        have extract_mid : ∀ {N : Comp1 v}, G2Edge1 v cMid N →
            ∃ s : Fin m, 1 ≤ s.val ∧ s.val ≤ L ∧ ShiftOnlyPair v s cMid N := by
          intro N ⟨_, s, hzero, ⟨j, hj, hjne⟩, hall⟩
          have hs0 : s.val ≠ 0 := fun hs0' => by
            rw [show s = ⟨0, by omega⟩ from Fin.ext hs0', hv0_true] at hzero; exact Bool.noConfusion hzero
          have hs_le_L : s.val ≤ L := Classical.byContradiction fun hgt => by
            rcases g2Edge1_exists_witness_pair hj hjne hall with ⟨ha, _⟩ | ⟨_, hb⟩
            · have := hmid_eq ha; dsimp at this; omega
            · have := hmid_eq hb; dsimp at this; omega
          exact ⟨s, by omega, hs_le_L, hall⟩
        let B : Word L m := fun i => quotWord v (emb i)
        have replace_mid_period : ∀ (N : Comp1 v) (s : Fin m), 1 ≤ s.val → s.val ≤ L →
            ShiftOnlyPair v s cMid N →
            ∃ d : Nat, ∃ hd : 0 < d, d ∣ p ∧ d ≤ s.val ∧ HasPeriod B d ∧
              B ⟨L - d, Nat.sub_lt hL_pos hd⟩ = compRep N := by
          intro N s hs1 hsL hall_s
          let wN : Word m m := fun i => if i.val = L then compRep N else quotWord v i
          have hwNp : HasPeriod wN p := fun j hj => by
            simp only [wN, show p + j ≠ L by omega, show j ≠ L by omega, ↓reduceIte]
            exact quotWord_mod_eq hp1 hpm hwp ⟨p + j, hj⟩ ⟨j, by omega⟩
              (by dsimp; rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod])
          have hwNs : HasPeriod wN s.val := fun j hj => by
            by_cases h1L : s.val + j = L
            · have hne : compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩ :=
                fun h => (by dsimp; omega : j ≠ L) (hmid_eq (h.symm.trans (by congr 1; exact Fin.ext h1L)))
              rcases g2Edge1_exists_witness_pair hj hne hall_s with ⟨_, hb⟩ | ⟨_, hb⟩
              · have hq : quotWord v ⟨j, by omega⟩ = compRep N := congrArg compRep hb
                simp only [wN, h1L, show j ≠ L by omega, ↓reduceIte]; exact hq.symm
              · have := hmid_eq hb; dsimp at this; omega
            · by_cases h2L : j = L
              · have hne : compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩ :=
                  fun h => h1L (hmid_eq (h.trans (by congr 1; exact Fin.ext h2L)))
                rcases g2Edge1_exists_witness_pair hj hne hall_s with ⟨ha, _⟩ | ⟨ha, _⟩
                · have := hmid_eq ha; dsimp at this; omega
                · have hq : quotWord v ⟨s.val + j, hj⟩ = compRep N := congrArg compRep ha
                  have hne_sL : s.val + L ≠ L := by omega
                  subst h2L
                  simp only [wN, hne_sL, ↓reduceIte]; exact hq
              · have heq_c : compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ := by
                  rcases hall_s j hj with heq | ⟨ha, _⟩ | ⟨_, hb⟩
                  · exact heq
                  · have := hmid_eq ha; dsimp at this; omega
                  · have := hmid_eq hb; dsimp at this; omega
                simp only [wN, h1L, h2L, ↓reduceIte, quotWord_eq_iff.mpr heq_c]
          let d := Nat.gcd p s.val
          have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s.val hp1
          have hd_le_s : d ≤ s.val := Nat.le_of_dvd hs1 (Nat.gcd_dvd_right p s.val)
          have hwNd : HasPeriod wN d := fine_wilf hwNp hwNs hp1 hs1 (by omega)
          have hBd : HasPeriod B d := fun j hj => by
            have hstep := hwNd j (by omega)
            simpa only [wN, show d + j ≠ L by omega, show j ≠ L by omega, ↓reduceIte] using hstep
          have hval : B ⟨L - d, Nat.sub_lt hL_pos hd_pos⟩ = compRep N := by
            have hstep := hwNd (L - d) (by omega)
            rw [show (⟨d + (L - d), by omega⟩ : Fin m) = ⟨L, by omega⟩ from Fin.ext (by dsimp; omega)] at hstep
            simpa only [wN, B, emb, show L - d ≠ L by omega, ↓reduceIte] using hstep.symm
          exact ⟨d, hd_pos, Nat.gcd_dvd_left p s.val, hd_le_s, hBd, hval⟩
        rcases extract_mid h1 with ⟨s₁, hs₁1, hs₁L, hall₁⟩
        rcases extract_mid h2 with ⟨s₂, hs₂1, hs₂L, hall₂⟩
        rcases replace_mid_period N₁ s₁ hs₁1 hs₁L hall₁ with ⟨d₁, hd₁_pos, hd₁_dvd, hd₁_le, hBd₁, hval₁⟩
        rcases replace_mid_period N₂ s₂ hs₂1 hs₂L hall₂ with ⟨d₂, hd₂_pos, hd₂_dvd, hd₂_le, hBd₂, hval₂⟩
        have heq := eq_at_sub_of_two_div_periods B hp1 (show L + 1 = p by omega) hd₁_pos hd₂_pos
          (by omega) (by omega) hd₁_dvd hd₂_dvd (by omega) (by omega) hBd₁ hBd₂
        rw [← compRep_spec N₁, ← compRep_spec N₂, hval₁.symm.trans (heq.trans hval₂)]
      · have hnot_mid : ∀ {N : Comp1 v}, minDistLeComp1 v N C → N ≠ cMid := fun {N} hmd hN => by
          rw [hN, ← hcC] at hmd
          rcases hmd (emb (projB iC)) (h_emb_projB iC hiC) with ⟨j, hj, hle⟩
          have hjL : j.val = L := hmid_eq hj
          have : L ≤ slotDist m j := by simp only [slotDist]; omega
          have : slotDist m (emb (projB iC)) < L := by
            simp only [slotDist, emb]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (projB iC).isLt
          omega
        have hC_ne_mid : C ≠ cMid := fun h => by
          have := hmid_eq (hcC.trans h)
          rcases hiC with h1 | h2 <;> omega
        have no_small_bdr : ∀ {A B : Comp1 v}, A ≠ cMid → B ≠ cMid →
            ∀ s : Fin m, v s = false → ShiftOnlyPair v s A B → p ≤ s.val := by
          intro A B hAm hBm s hzero hall
          apply Classical.byContradiction; intro hlt
          have hs0 : s.val ≠ 0 := fun hs0' => by
            rw [show s = ⟨0, by omega⟩ from Fin.ext hs0', hv0_true] at hzero; exact Bool.noConfusion hzero
          have hidx : compOf1 v ⟨s.val + (L - s.val), by omega⟩ = cMid := by
            congr 1; exact Fin.ext (by dsimp [iMid]; omega)
          rcases g2Edge1_exists_witness_pair (j := L - s.val) (by omega)
            (gap_ne _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)) hall with ⟨ha, _⟩ | ⟨hb, _⟩
          · exact hAm (ha.symm.trans hidx)
          · exact hBm (hb.symm.trans hidx)
        rcases has_bdr_or_mid N₁ with hN1m | ⟨iN₁, hiN₁, hcN₁⟩
        · exact absurd hN1m (hnot_mid hmd1)
        rcases has_bdr_or_mid N₂ with hN2m | ⟨iN₂, hiN₂, hcN₂⟩
        · exact absurd hN2m (hnot_mid hmd2)
        rcases h1 with ⟨_, s1, hz1, hex1, hall1⟩
        rcases h2 with ⟨_, s2, hz2, hex2, hall2⟩
        exact hmapB_inj hiN₁ hiN₂ hcN₁ hcN₂
          (ih L hL_lt q w' (mapB C) (mapB N₁) (mapB N₂)
            (h_shift_ge_p_to_v' hiC hiN₁ hcC hcN₁ s1 hz1 hex1 hall1 (no_small_bdr hC_ne_mid (hnot_mid hmd1) s1 hz1 hall1))
            (h_shift_ge_p_to_v' hiC hiN₂ hcC hcN₂ s2 hz2 hex2 hall2 (no_small_bdr hC_ne_mid (hnot_mid hmd2) s2 hz2 hall2))
            (hmd_mapB hiN₁ hiC hcN₁ hcC hmd1) (hmd_mapB hiN₂ hiC hcN₂ hcC hmd2))

/-! ### Main Theorem (`single_word_g2_m2_strong`) and `1`-Degeneracy Corollary -/

/-- **1-word `M2_strong` (Rosetta Stone)**: in any single-word `2`-edge graph `G_2(autocorrOf w)`,
    any component `C` has at most one `G_2`-neighbour `N` with `minDist N ≤ minDist C`. -/
theorem single_word_g2_m2_strong :
    ∀ (m q : Nat) (w : Word m q) (C N₁ N₂ : Comp1 (autocorrOf w)),
      G2Edge1 (autocorrOf w) C N₁ →
      G2Edge1 (autocorrOf w) C N₂ →
      minDistLeComp1 (autocorrOf w) N₁ C →
      minDistLeComp1 (autocorrOf w) N₂ C →
      N₁ = N₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q w C N₁ N₂ h1 h2 hmd1 hmd2
    by_cases hm2 : m < 2
    · exfalso; apply h1.1
      rw [← compRep_spec C, ← compRep_spec N₁]
      exact congrArg (compOf1 (autocorrOf w)) (Fin.ext (by omega))
    · cases hfp : findPeriodFrom w 1 (m - 1) with
      | none => exact single_word_g2_unbordered (by omega) hfp h1 h2
      | some p =>
        rcases findPeriodFrom_some w 1 (m - 1) p hfp with ⟨hp1, hpm, hwp, hmin⟩
        exact single_word_g2_bordered w hp1 hpm hwp hmin ih C N₁ N₂ h1 h2 hmd1 hmd2

/-- Every non-empty list `S : List (Comp1 v)` has an element maximizing `minDist`
    (i.e. `∀ N ∈ S, minDistLeComp1 v N C`). -/
private theorem exists_minDist_max_comp1 {m : Nat} {v : BoolVec m} :
    ∀ S : List (Comp1 v), S ≠ [] → ∃ C ∈ S, ∀ N ∈ S, minDistLeComp1 v N C
  | [], hne => absurd rfl hne
  | [c], _ => ⟨c, List.mem_cons_self, fun N hN => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rw [hN]; exact minDistLeComp1_refl c⟩
  | c :: d :: rest, _ => by
    rcases exists_minDist_max_comp1 (d :: rest) (by simp) with ⟨C', hC', hmax⟩
    rcases minDistLeComp1_total C' c with hc | hC'max
    · exact ⟨c, List.mem_cons_self, fun N hN => by
        rcases List.mem_cons.mp hN with hNc | hNr
        · rw [hNc]; exact minDistLeComp1_refl c
        · exact minDistLeComp1_trans (hmax N hNr) hc⟩
    · exact ⟨C', List.mem_cons_of_mem c hC', fun N hN => by
        rcases List.mem_cons.mp hN with hNc | hNr
        · rw [hNc]; exact hC'max
        · exact hmax N hNr⟩

/-- **Corollary (`1`-degeneracy of single-word `G_2(v)`)**: every non-empty subgraph `S`
    of `G_2(autocorrOf w)` contains a vertex `C ∈ S` with at most one neighbour in `S`
    (so `G_2(v)` is always a forest). -/
theorem single_word_g2_one_degenerate {m q : Nat} {w : Word m q}
    (S : List (Comp1 (autocorrOf w))) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ : Comp1 (autocorrOf w), ∀ N ∈ S, G2Edge1 (autocorrOf w) C N → N = N₁ := by
  rcases exists_minDist_max_comp1 S hne with ⟨C, hC, hmax⟩
  by_cases hex : ∃ N₁ ∈ S, G2Edge1 (autocorrOf w) C N₁
  · rcases hex with ⟨N₁, hN₁, hE₁⟩
    exact ⟨C, hC, N₁, fun N hN hE =>
      single_word_g2_m2_strong m q w C N N₁ hE hE₁ (hmax N hN) (hmax N₁ hN₁)⟩
  · exact ⟨C, hC, C, fun N hN hE => absurd ⟨N, hN, hE⟩ hex⟩

end WordOverlapProofs.SingleWord
