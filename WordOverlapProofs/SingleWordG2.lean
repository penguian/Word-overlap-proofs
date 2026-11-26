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
  iseqv := {
    refl := ACEquiv.refl
    symm := acEquiv_symm
    trans := acEquiv_trans
  }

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
    quotWord v i = quotWord v j ↔ compOf1 v i = compOf1 v j := by
  constructor
  · intro h
    rw [← compRep_spec (compOf1 v i), ← compRep_spec (compOf1 v j)]
    exact congrArg (compOf1 v) h
  · intro h
    exact congrArg compRep h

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

/-! ### Modular Period Helpers for Quotient Words -/

private theorem acEquiv_of_hasPeriod_mod {m q : Nat} {w : Word m q} {p : Nat}
    (hp0 : 0 < p) (hpm : p < m) (hwp : HasPeriod w p) :
    ∀ (i j : Fin m), i.val % p = j.val % p → ACEquiv (autocorrOf w) i j := by
  have hstep : ∀ (a b : Fin m), a.val ≤ b.val → a.val % p = b.val % p → ACEquiv (autocorrOf w) b a := by
    intro a b hle hmod'
    have hdvd : p ∣ b.val - a.val := by
      have ha : p * (a.val / p) + a.val % p = a.val := Nat.div_add_mod a.val p
      have hb : p * (b.val / p) + b.val % p = b.val := Nat.div_add_mod b.val p
      refine ⟨b.val / p - a.val / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases hdvd with ⟨k, hk⟩
    clear hmod'
    induction k generalizing a b with
    | zero =>
      have : b = a := Fin.ext (by omega)
      rw [this]; exact .refl _
    | succ k' ihk =>
      have hk_mul : b.val - a.val = p * k' + p := by rw [hk, Nat.mul_succ]
      have hlt_ab : a.val + p ≤ b.val := by omega
      let b' : Fin m := ⟨b.val - p, by omega⟩
      have hb'_val : b'.val = b.val - p := rfl
      have h1_lt : p + (b.val - p) < m := by omega
      have htrue : autocorrOf w ⟨p, hpm⟩ = true := hasPeriod_iff_overlapMatch.mp hwp
      have h1 := ACShiftStep.mk ⟨p, hpm⟩ b'.val (by rw [hb'_val]; exact h1_lt) htrue
      have hx : (⟨(⟨p, hpm⟩ : Fin m).val + b'.val, by rw [hb'_val]; exact h1_lt⟩ : Fin m) = b :=
        Fin.ext (by dsimp [b']; omega)
      have hy : (⟨b'.val, by omega⟩ : Fin m) = b' := Fin.ext rfl
      rw [hx, hy] at h1
      have hsub : b'.val - a.val = p * k' := by rw [hb'_val]; omega
      exact .stepFwd h1 (ihk a b' (by rw [hb'_val]; omega) hsub)
  intro i j hmod
  by_cases hle : i.val ≤ j.val
  · exact acEquiv_symm (hstep i j hle hmod)
  · exact hstep j i (by omega) hmod.symm

private theorem quotWord_mod_eq {m q : Nat} {w : Word m q} {p : Nat}
    (hp0 : 0 < p) (hpm : p < m) (hwp : HasPeriod w p)
    (i j : Fin m) (hmod : i.val % p = j.val % p) :
    quotWord (autocorrOf w) i = quotWord (autocorrOf w) j :=
  quotWord_eq_iff.mpr (compOf1_eq_iff.mpr (acEquiv_of_hasPeriod_mod hp0 hpm hwp i j hmod))

private theorem autocorr_shift_p {m q : Nat} {w : Word m q} {p : Nat}
    (hpm : p < m) (hwp : HasPeriod w p) (s : Fin (m - p)) :
    autocorrOf w ⟨p + s.val, by omega⟩ =
      autocorrOf (fun i : Fin (m - p) => w ⟨i.val, by omega⟩) s := by
  let w' : Word (m - p) q := fun i => w ⟨i.val, by omega⟩
  cases hvs : autocorrOf w' s with
  | true =>
    have h1p := overlapMatch_eq_true_iff.mp hvs
    apply overlapMatch_eq_true_iff.mpr
    intro j hj
    have hper_p := hwp (s.val + j) (by dsimp at hj; omega)
    have h1j := h1p j (by dsimp at hj; omega)
    have hi1 : (⟨p + (s.val + j), by dsimp at hj; omega⟩ : Fin m) =
        ⟨(⟨p + s.val, by omega⟩ : Fin m).val + j, hj⟩ := Fin.ext (by dsimp; omega)
    rw [← hi1, hper_p]
    exact h1j
  | false =>
    rcases overlapMatch_eq_false_iff.mp hvs with ⟨j, hj, hne⟩
    apply overlapMatch_eq_false_iff.mpr
    refine ⟨j, by dsimp; omega, ?_⟩
    have hper_p := hwp (s.val + j) (by omega)
    have hi1 : (⟨p + (s.val + j), by omega⟩ : Fin m) =
        ⟨(⟨p + s.val, by omega⟩ : Fin m).val + j, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
    rw [← hi1, hper_p]
    exact hne

private theorem g2Edge1_exists_witness_pair {m : Nat} {v : BoolVec m} {C₁ C₂ : Comp1 v}
    {s : Fin m} {j : Nat} (hj : s.val + j < m)
    (hcu : compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩)
    (hall : ∀ (k : Nat) (hk : s.val + k < m),
      compOf1 v ⟨s.val + k, hk⟩ = compOf1 v ⟨k, by omega⟩ ∨
      (compOf1 v ⟨s.val + k, hk⟩ = C₁ ∧ compOf1 v ⟨k, by omega⟩ = C₂) ∨
      (compOf1 v ⟨s.val + k, hk⟩ = C₂ ∧ compOf1 v ⟨k, by omega⟩ = C₁)) :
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
    (hall : ∀ (k : Nat) (hk : s.val + k < m),
      compOf1 v ⟨s.val + k, hk⟩ = compOf1 v ⟨k, by omega⟩ ∨
      (compOf1 v ⟨s.val + k, hk⟩ = C₁ ∧ compOf1 v ⟨k, by omega⟩ = C₂) ∨
      (compOf1 v ⟨s.val + k, hk⟩ = C₂ ∧ compOf1 v ⟨k, by omega⟩ = C₁)) :
    False := by
  have p1 := g2Edge1_exists_witness_pair hj₁ h1 hall
  have p2 := g2Edge1_exists_witness_pair hj₂ h2 hall
  rcases p1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases p2 with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact hA (hc.trans ha.symm)
  · exact hB (hc.trans hb.symm)
  · exact hB (hc.trans hb.symm)
  · exact hA (hc.trans ha.symm)

/-! ### Case 0: Unbordered Word (`findPeriodFrom w 1 (m - 1) = none`) -/

private theorem acEquiv_eq_of_no_period {m q : Nat} {w : Word m q}
    (hnone : findPeriodFrom w 1 (m - 1) = none) {a b : Fin m}
    (h : ACEquiv (autocorrOf w) a b) : a = b := by
  have hfalse := findPeriodFrom_none w 1 (m - 1) hnone
  have hstep_false : ∀ {x y : Fin m}, ACShiftStep (autocorrOf w) x y → x = y := by
    rintro x y ⟨s, j, hj, hbit⟩
    by_cases hs0 : s.val = 0
    · apply Fin.ext; dsimp; omega
    · have hf : autocorrOf w s = false := hfalse s (by omega) (by omega)
      rw [hf] at hbit
      exact Bool.noConfusion hbit
  induction h with
  | refl _ => rfl
  | stepFwd hs _ ih => exact (hstep_false hs).trans ih
  | stepBwd hs _ ih => exact (hstep_false hs).symm.trans ih

private theorem single_word_g2_unbordered {m q : Nat} {w : Word m q}
    (hm2 : 2 ≤ m) (hnone : findPeriodFrom w 1 (m - 1) = none)
    {C N₁ N₂ : Comp1 (autocorrOf w)}
    (h1 : G2Edge1 (autocorrOf w) C N₁) (h2 : G2Edge1 (autocorrOf w) C N₂) :
    N₁ = N₂ := by
  have heq_of_comp : ∀ {a b : Fin m}, compOf1 (autocorrOf w) a = compOf1 (autocorrOf w) b → a = b :=
    fun h => acEquiv_eq_of_no_period hnone (compOf1_eq_iff.mp h)
  have shift_is_end : ∀ {C₁ C₂ : Comp1 (autocorrOf w)} (s : Fin m),
      (∃ (j : Nat) (hj : s.val + j < m), compOf1 (autocorrOf w) ⟨s.val + j, hj⟩ ≠ compOf1 (autocorrOf w) ⟨j, by omega⟩) →
      (∀ (j : Nat) (hj : s.val + j < m),
        compOf1 (autocorrOf w) ⟨s.val + j, hj⟩ = compOf1 (autocorrOf w) ⟨j, by omega⟩ ∨
        (compOf1 (autocorrOf w) ⟨s.val + j, hj⟩ = C₁ ∧ compOf1 (autocorrOf w) ⟨j, by omega⟩ = C₂) ∨
        (compOf1 (autocorrOf w) ⟨s.val + j, hj⟩ = C₂ ∧ compOf1 (autocorrOf w) ⟨j, by omega⟩ = C₁)) →
      s.val = m - 1 := by
    intro C₁ C₂ s hex hall
    by_cases hs0 : s.val = 0
    · exfalso; rcases hex with ⟨j, hj, hne⟩; apply hne
      congr 1; apply Fin.ext; dsimp; omega
    · by_cases hsm : s.val < m - 1
      · exfalso
        have h_ne0 : compOf1 (autocorrOf w) ⟨s.val + 0, by omega⟩ ≠ compOf1 (autocorrOf w) ⟨0, by omega⟩ :=
          fun h => by have := Fin.val_eq_of_eq (heq_of_comp h); dsimp at this; omega
        have h_ne1 : compOf1 (autocorrOf w) ⟨s.val + 1, by omega⟩ ≠ compOf1 (autocorrOf w) ⟨1, by omega⟩ :=
          fun h => by have := Fin.val_eq_of_eq (heq_of_comp h); dsimp at this; omega
        have hA : compOf1 (autocorrOf w) ⟨s.val + 1, by omega⟩ ≠ compOf1 (autocorrOf w) ⟨s.val + 0, by omega⟩ :=
          fun h => by have := Fin.val_eq_of_eq (heq_of_comp h); dsimp at this; omega
        have hB : compOf1 (autocorrOf w) ⟨s.val + 1, by omega⟩ ≠ compOf1 (autocorrOf w) ⟨0, by omega⟩ :=
          fun h => by have := Fin.val_eq_of_eq (heq_of_comp h); dsimp at this; omega
        exact g2Edge1_two_pairs_ne (by omega) (by omega) h_ne0 h_ne1 hA hB hall
      · omega
  rcases h1 with ⟨hne1, s1, _, hex1, hall1⟩
  rcases h2 with ⟨hne2, s2, _, hex2, hall2⟩
  have hs1 : s1.val = m - 1 := shift_is_end s1 hex1 hall1
  have hs2 : s2.val = m - 1 := shift_is_end s2 hex2 hall2
  have hp1 := hall1 0 (by omega)
  have hp2 := hall2 0 (by omega)
  have hne_end1 : compOf1 (autocorrOf w) ⟨s1.val + 0, by omega⟩ ≠ compOf1 (autocorrOf w) ⟨0, by omega⟩ :=
    fun h => by have := Fin.val_eq_of_eq (heq_of_comp h); dsimp at this; omega
  have hne_end2 : compOf1 (autocorrOf w) ⟨s2.val + 0, by omega⟩ ≠ compOf1 (autocorrOf w) ⟨0, by omega⟩ :=
    fun h => by have := Fin.val_eq_of_eq (heq_of_comp h); dsimp at this; omega
  have hsame_s : (⟨s1.val + 0, by omega⟩ : Fin m) = ⟨s2.val + 0, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rcases hp1 with heq | ⟨hc1, hn1⟩ | ⟨hn1, hc1⟩
  · exact absurd heq hne_end1
  · rcases hp2 with heq2 | ⟨hc2, hn2⟩ | ⟨hn2, hc2⟩
    · exact absurd heq2 hne_end2
    · exact hn1.symm.trans hn2
    · -- `hc1 : comp (s1+0) = C`, `hn1 : comp 0 = N1`, `hc2 : comp 0 = C` -> `C = N1`
      exact absurd (hc2.symm.trans hn1) hne1
  · rcases hp2 with heq2 | ⟨hc2, hn2⟩ | ⟨hn2, hc2⟩
    · exact absurd heq2 hne_end2
    · -- `hn1 : comp (s1+0) = N1`, `hc1 : comp 0 = C`, `hc2 : comp (s2+0) = C`, `hn2 : comp 0 = N2` -> `C = N1`
      rw [hsame_s] at hn1
      exact absurd (hc2.symm.trans hn1) hne1
    · rw [hsame_s] at hn1
      exact hn1.symm.trans hn2

/-! ### Case 1a: `2 * p ≤ m` (`L = m - p ≥ p`) -/

private theorem single_word_g2_case1a {m q p : Nat} (w : Word m q)
    (hp1 : 1 ≤ p) (hpm : p < m) (hwp : HasPeriod w p)
    (hmin : ∀ s : Fin m, 1 ≤ s.val → s.val < p → overlapMatch w w s = false)
    (h2p : 2 * p ≤ m)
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
  have hp_le_L : p ≤ L := by omega
  let w' : Word L q := fun i => w ⟨i.val, by omega⟩
  let v := autocorrOf w
  let v' := autocorrOf w'
  have hv_shift : ∀ s : Fin L, v ⟨p + s.val, by omega⟩ = v' s :=
    autocorr_shift_p hpm hwp
  let emb : Fin L → Fin m := fun i => ⟨i.val, by omega⟩
  let proj : Fin m → Fin L := fun i =>
    if hi : i.val < L then ⟨i.val, hi⟩
    else ⟨i.val % p, Nat.lt_of_lt_of_le (Nat.mod_lt _ hp1) hp_le_L⟩
  have hproj_emb : ∀ i : Fin L, proj (emb i) = i := by
    intro i; simp [proj, emb, i.isLt]
  have hproj_mod : ∀ i : Fin m, (proj i).val % p = i.val % p := by
    intro i
    by_cases hi : i.val < L
    · simp [proj, hi]
    · simp [proj, hi]
  have hemb_ac : ∀ (a b : Fin L), ACEquiv v' a b → ACEquiv v (emb a) (emb b) := by
    have hstep : ∀ {x y : Fin L}, ACShiftStep v' x y → ACEquiv v (emb x) (emb y) := by
      rintro x y ⟨s', j, hj, hbit⟩
      have hs'_eq : v ⟨p + s'.val, by omega⟩ = true := by rw [hv_shift s', hbit]
      let s_m : Fin m := ⟨p + s'.val, by omega⟩
      have h_m : s_m.val + j < m := by dsimp [s_m]; omega
      have hs1 := ACShiftStep.mk s_m j h_m hs'_eq
      have h_mod : (⟨s_m.val + j, h_m⟩ : Fin m).val % p = (emb ⟨s'.val + j, hj⟩).val % p := by
        simp only [s_m, emb]
        rw [Nat.add_assoc, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      have hq1 : ACEquiv v (emb ⟨s'.val + j, hj⟩) ⟨s_m.val + j, h_m⟩ :=
        acEquiv_of_hasPeriod_mod hp1 hpm hwp _ _ h_mod.symm
      have hq2 : (⟨j, by omega⟩ : Fin m) = emb ⟨j, by omega⟩ := Fin.ext rfl
      exact acEquiv_trans hq1 (.stepFwd hs1 (by rw [hq2]; exact .refl _))
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | stepFwd hs _ ih_e => exact acEquiv_trans (hstep hs) ih_e
    | stepBwd hs _ ih_e => exact acEquiv_trans (acEquiv_symm (hstep hs)) ih_e
  have hproj_ac : ∀ (a b : Fin m), ACEquiv v a b → ACEquiv v' (proj a) (proj b) := by
    have hw'p : HasPeriod w' p := fun j hj => hwp j (by omega)
    have hstep : ∀ {a b : Fin m}, ACShiftStep v a b → ACEquiv v' (proj a) (proj b) := by
      rintro a b ⟨s, j, hj, hbit⟩
      by_cases hsp : p ≤ s.val
      · let s' : Fin L := ⟨s.val - p, by omega⟩
        have hvs' : v' s' = true := by
          rw [← hv_shift s']
          have : (⟨p + s'.val, by omega⟩ : Fin m) = s := Fin.ext (by dsimp [s']; omega)
          rwa [this]
        have hs'_pos : s'.val + j < L := by dsimp [s']; omega
        have hstep' := ACShiftStep.mk s' j hs'_pos hvs'
        by_cases hpL : p < L
        · have hpa : (proj ⟨s.val + j, hj⟩).val % p = (⟨s'.val + j, hs'_pos⟩ : Fin L).val % p := by
            rw [hproj_mod]
            have h1 : s.val = p + s'.val := by dsimp [s']; omega
            show (s.val + j) % p = (s'.val + j) % p
            rw [h1, Nat.add_assoc, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
          have hpb : (proj ⟨j, by omega⟩).val % p = (⟨j, by omega⟩ : Fin L).val % p := by
            rw [hproj_mod]
          exact acEquiv_trans (acEquiv_of_hasPeriod_mod hp1 hpL hw'p _ _ hpa)
            (.stepFwd hstep' (acEquiv_of_hasPeriod_mod hp1 hpL hw'p _ _ hpb.symm))
        · -- `p = L`, so `m = 2 * p`, `s.val ≥ p`, hence `j < L = p` and `s.val + j ≥ L`, so `proj (s+j) = (s+j)%p = s'+j`
          have hp_eq_L : p = L := by omega
          have h1 : proj ⟨s.val + j, hj⟩ = ⟨s'.val + j, hs'_pos⟩ := by
            have hnotL : ¬ s.val + j < L := by omega
            apply Fin.ext
            simp only [proj, hnotL, ↓reduceDIte]
            dsimp [s']
            have : s.val + j = p + (s.val - p + j) := by omega
            rw [this, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt (by omega)
          have h2 : proj ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
            have hjL : j < L := by omega
            simp only [proj, hjL, ↓reduceDIte]
          rw [h1, h2]
          exact .stepFwd hstep' (.refl _)
      · by_cases hs0 : s.val = 0
        · have heq_idx : (⟨s.val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx]; exact .refl _
        · exfalso
          have hf : v s = false := hmin s (by omega) (by omega)
          rw [hf] at hbit; exact Bool.noConfusion hbit
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | stepFwd hs _ ih_p => exact acEquiv_trans (hstep hs) ih_p
    | stepBwd hs _ ih_p => exact acEquiv_trans (acEquiv_symm (hstep hs)) ih_p
  let mapComp : Comp1 v → Comp1 v' :=
    Quotient.lift (fun i => compOf1 v' (proj i)) fun a b hab =>
      compOf1_eq_iff.mpr (hproj_ac a b hab)
  have hmap_emb : ∀ i : Fin L, mapComp (compOf1 v (emb i)) = compOf1 v' i := by
    intro i; exact congrArg (compOf1 v') (hproj_emb i)
  have hmap_inj : ∀ A B : Comp1 v, mapComp A = mapComp B → A = B := by
    intro A B heq
    rw [← compRep_spec A, ← compRep_spec B]
    have hpa : ACEquiv v' (proj (compRep A)) (proj (compRep B)) := by
      apply compOf1_eq_iff.mp
      change mapComp (compOf1 v (compRep A)) = mapComp (compOf1 v (compRep B))
      rwa [compRep_spec, compRep_spec]
    have he1 := hemb_ac _ _ hpa
    have hm1 : (compRep A).val % p = (emb (proj (compRep A))).val % p := (hproj_mod _).symm
    have hm2 : (emb (proj (compRep B))).val % p = (compRep B).val % p := hproj_mod _
    exact compOf1_eq_iff.mpr (acEquiv_trans (acEquiv_of_hasPeriod_mod hp1 hpm hwp _ _ hm1)
      (acEquiv_trans he1 (acEquiv_of_hasPeriod_mod hp1 hpm hwp _ _ hm2)))
  have hmd_map : ∀ {A B : Comp1 v}, minDistLeComp1 v A B → minDistLeComp1 v' (mapComp A) (mapComp B) := by
    intro A B hmd i' hi'
    have hmodB : compOf1 v (emb i') = B := hmap_inj _ _ (by rw [hmap_emb, hi'])
    have finish_j : ∀ j : Fin m, compOf1 v j = A → slotDist m j ≤ slotDist L i' →
        ∃ j' : Fin L, compOf1 v' j' = mapComp A ∧ slotDist L j' ≤ slotDist L i' := by
      intro j hj hle
      by_cases hjL : j.val < L
      · refine ⟨⟨j.val, hjL⟩, ?_, ?_⟩
        · have h_emb_j : emb ⟨j.val, hjL⟩ = j := Fin.ext rfl
          have h_lhs : mapComp (compOf1 v (emb ⟨j.val, hjL⟩)) = compOf1 v' ⟨j.val, hjL⟩ := hmap_emb ⟨j.val, hjL⟩
          rw [← h_lhs, h_emb_j, hj]
        · have hs_j : slotDist L ⟨j.val, hjL⟩ ≤ min j.val (m - 1 - j.val) := by
            simp only [slotDist]
            by_cases h1 : j.val ≤ L - 1 - j.val <;> omega
          simpa [slotDist] using Nat.le_trans hs_j hle
      · let j' : Fin L := ⟨j.val - p, by omega⟩
        have hj'_comp : compOf1 v (emb j') = A := by
          rw [← hj]
          apply compOf1_eq_iff.mpr
          apply acEquiv_of_hasPeriod_mod hp1 hpm hwp
          have hp_le_j : p ≤ j.val := by omega
          have hj_eq : j.val = (emb j').val + p := by dsimp [emb, j']; omega
          have hmod_r : j.val % p = (emb j').val % p := by
            rw [hj_eq, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
          exact hmod_r.symm
        refine ⟨j', ?_, ?_⟩
        · have h_lhs : mapComp (compOf1 v (emb j')) = compOf1 v' j' := hmap_emb j'
          rw [← h_lhs, hj'_comp]
        · have hsd_r : slotDist L j' ≤ m - 1 - j.val := by
            have := Nat.min_le_right j'.val (L - 1 - j'.val)
            dsimp [slotDist, j', L] at this ⊢; omega
          have hsd_j : slotDist m j = m - 1 - j.val := by
            simp only [slotDist]; omega
          omega
    by_cases hleft : i'.val ≤ L - 1 - i'.val
    · rcases hmd (emb i') hmodB with ⟨j, hj, hle⟩
      have hsd_emb : slotDist m (emb i') = slotDist L i' := by
        simp only [slotDist, emb]; dsimp [L]; omega
      rw [hsd_emb] at hle
      exact finish_j j hj hle
    · let i_m : Fin m := ⟨i'.val + p, by omega⟩
      have hi_comp : compOf1 v i_m = B := by
        rw [← hmodB]
        apply compOf1_eq_iff.mpr
        apply acEquiv_of_hasPeriod_mod hp1 hpm hwp
        show i_m.val % p = (emb i').val % p
        have him_v : i_m.val = i'.val + p := rfl
        have hemb_v : (emb i').val = i'.val := rfl
        rw [him_v, hemb_v, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      rcases hmd i_m hi_comp with ⟨j, hj, hle⟩
      have hsd_im : slotDist m i_m = slotDist L i' := by
        simp only [slotDist, i_m, L]; omega
      rw [hsd_im] at hle
      exact finish_j j hj hle
  have hg2_map : ∀ {X Y : Comp1 v}, G2Edge1 v X Y → G2Edge1 v' (mapComp X) (mapComp Y) := by
    intro X Y ⟨hneXY, s, hzero, hex, hall⟩
    have hne_map : mapComp X ≠ mapComp Y := fun h => hneXY (hmap_inj X Y h)
    by_cases hsp : p ≤ s.val
    · let s' : Fin L := ⟨s.val - p, by omega⟩
      have hs'_zero : v' s' = false := by
        rw [← hv_shift s']
        have : (⟨p + s'.val, by omega⟩ : Fin m) = s := Fin.ext (by dsimp [s']; omega)
        rwa [this]
      have hm_mod : ∀ (k : Nat) (hk : s'.val + k < L),
          mapComp (compOf1 v ⟨s.val + k, by dsimp [s'] at hk; omega⟩) = compOf1 v' ⟨s'.val + k, hk⟩ := by
        intro k hk
        have hsame : compOf1 v ⟨s.val + k, by dsimp [s'] at hk; omega⟩ = compOf1 v (emb ⟨s'.val + k, hk⟩) := by
          apply compOf1_eq_iff.mpr
          apply acEquiv_of_hasPeriod_mod hp1 hpm hwp
          have hs_val : s.val = p + s'.val := by dsimp [s']; omega
          show (s.val + k) % p = (s'.val + k) % p
          rw [hs_val, Nat.add_assoc, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        rw [hsame, hmap_emb]
      have hm_k : ∀ (k : Nat) (hk : k < L), mapComp (compOf1 v ⟨k, by omega⟩) = compOf1 v' ⟨k, hk⟩ :=
        fun k hk => hmap_emb ⟨k, hk⟩
      refine ⟨hne_map, s', hs'_zero, ?_, ?_⟩
      · rcases hex with ⟨j, hj, hjne⟩
        have hjL : j < L := by omega
        refine ⟨j, by dsimp [s']; omega, ?_⟩
        rw [← hm_mod j (by dsimp [s']; omega), ← hm_k j hjL]
        exact fun heq => hjne (hmap_inj _ _ heq)
      · intro j hj
        have hjL : j < L := by dsimp [s'] at hj; omega
        rw [← hm_mod j hj, ← hm_k j hjL]
        rcases hall j (by dsimp [s'] at hj; omega) with heq | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl (congrArg mapComp heq)
        · exact Or.inr (Or.inl ⟨congrArg mapComp h1a, congrArg mapComp h1b⟩)
        · exact Or.inr (Or.inr ⟨congrArg mapComp h2a, congrArg mapComp h2b⟩)
    · have hs_pos : 0 < s.val := by
        apply Classical.byContradiction
        intro hs0
        rcases hex with ⟨j, hj, hjne⟩
        apply hjne
        congr 1; exact Fin.ext (by dsimp; omega)
      let merged : Word m m := fun i => if quotWord v i = compRep X then compRep Y else quotWord v i
      have hmp : HasPeriod merged p := by
        intro j hj
        have hq := quotWord_mod_eq hp1 hpm hwp ⟨p + j, hj⟩ ⟨j, by omega⟩
          (by change (p + j) % p = j % p; rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod])
        change (if quotWord v ⟨p + j, hj⟩ = compRep X then compRep Y else quotWord v ⟨p + j, hj⟩) =
               (if quotWord v ⟨j, by omega⟩ = compRep X then compRep Y else quotWord v ⟨j, by omega⟩)
        rw [hq]
      have hms : HasPeriod merged s.val := by
        intro j hj
        rcases hall j hj with heq | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
        · have hq : quotWord v ⟨s.val + j, hj⟩ = quotWord v ⟨j, by omega⟩ := quotWord_eq_iff.mpr heq
          change (if quotWord v ⟨s.val + j, hj⟩ = compRep X then compRep Y else quotWord v ⟨s.val + j, hj⟩) =
                 (if quotWord v ⟨j, by omega⟩ = compRep X then compRep Y else quotWord v ⟨j, by omega⟩)
          rw [hq]
        · have hq1 : quotWord v ⟨s.val + j, hj⟩ = compRep X := congrArg compRep h1a
          have hq2 : quotWord v ⟨j, by omega⟩ = compRep Y := congrArg compRep h1b
          change (if quotWord v ⟨s.val + j, hj⟩ = compRep X then compRep Y else quotWord v ⟨s.val + j, hj⟩) =
                 (if quotWord v ⟨j, by omega⟩ = compRep X then compRep Y else quotWord v ⟨j, by omega⟩)
          rw [hq1, hq2]
          by_cases hYX : compRep Y = compRep X <;> simp [hYX]
        · have hq1 : quotWord v ⟨s.val + j, hj⟩ = compRep Y := congrArg compRep h2a
          have hq2 : quotWord v ⟨j, by omega⟩ = compRep X := congrArg compRep h2b
          change (if quotWord v ⟨s.val + j, hj⟩ = compRep X then compRep Y else quotWord v ⟨s.val + j, hj⟩) =
                 (if quotWord v ⟨j, by omega⟩ = compRep X then compRep Y else quotWord v ⟨j, by omega⟩)
          rw [hq1, hq2]
          by_cases hYX : compRep Y = compRep X <;> simp [hYX]
      let d := Nat.gcd p s.val
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s.val hp1
      have hd_le_s : d ≤ s.val := Nat.le_of_dvd hs_pos (Nat.gcd_dvd_right p s.val)
      have hmd_per : HasPeriod merged d := fine_wilf hmp hms hp1 hs_pos (by omega)
      have hd_lt_p : d < p := by omega
      have hd_lt_L : d < L := Nat.lt_of_lt_of_le hd_lt_p hp_le_L
      let d' : Fin L := ⟨d, hd_lt_L⟩
      have hd_zero : v' d' = false := by
        cases hvd : v' d' with
        | false => rfl
        | true =>
          exfalso
          have hw'd : HasPeriod w' d := hasPeriod_iff_overlapMatch.mpr hvd
          have hwd : HasPeriod w d := by
            have hdvd : d ∣ p := Nat.gcd_dvd_left p s.val
            have hper_p : ∀ (i : Nat) (hi : i < m), w ⟨i, hi⟩ = w ⟨i % p, Nat.lt_trans (Nat.mod_lt i hp1) hpm⟩ :=
              fun i hi => hasPeriod_eq_of_mod_eq hwp ⟨i, hi⟩ ⟨i % p, Nat.lt_trans (Nat.mod_lt i hp1) hpm⟩ (Nat.mod_mod i p).symm
            intro j hj
            rw [hper_p (d + j) hj, hper_p j (by omega)]
            have hdj_p : (d + j) % p < L := Nat.lt_of_lt_of_le (Nat.mod_lt _ hp1) hp_le_L
            have hj_p : j % p < L := Nat.lt_of_lt_of_le (Nat.mod_lt _ hp1) hp_le_L
            have hm1 : w ⟨(d + j) % p, Nat.lt_trans hdj_p hL_lt⟩ = w' ⟨(d + j) % p, hdj_p⟩ := rfl
            have hm2 : w ⟨j % p, Nat.lt_trans hj_p hL_lt⟩ = w' ⟨j % p, hj_p⟩ := rfl
            rw [hm1, hm2]
            apply hasPeriod_eq_of_mod_eq hw'd
            dsimp
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
          have hf := hmin ⟨d, Nat.lt_trans hd_lt_p hpm⟩ hd_pos hd_lt_p
          rw [hasPeriod_iff_overlapMatch.mp hwd] at hf
          exact Bool.noConfusion hf
      have hex_d : ∃ (j : Nat) (hj : d'.val + j < L), compOf1 v' ⟨d'.val + j, hj⟩ ≠ compOf1 v' ⟨j, by omega⟩ := by
        rcases exists_mismatch_of_false_bit (rfl : autocorrOf w' = v') d' hd_zero with ⟨j, hj, hne_w⟩
        refine ⟨j, hj, fun hceq => hne_w (eq_of_acEquiv (rfl : autocorrOf w' = v') (compOf1_eq_iff.mp hceq))⟩
      have hall_d : ∀ (j : Nat) (hj : d'.val + j < L),
          compOf1 v' ⟨d'.val + j, hj⟩ = compOf1 v' ⟨j, by omega⟩ ∨
          (compOf1 v' ⟨d'.val + j, hj⟩ = mapComp X ∧ compOf1 v' ⟨j, by omega⟩ = mapComp Y) ∨
          (compOf1 v' ⟨d'.val + j, hj⟩ = mapComp Y ∧ compOf1 v' ⟨j, by omega⟩ = mapComp X) := by
        intro j hj
        have hmeq : merged ⟨d + j, by dsimp [d'] at hj; omega⟩ = merged ⟨j, by omega⟩ :=
          hmd_per j (by dsimp [d'] at hj; omega)
        have h_or : ∀ a b : Fin m, merged a = merged b →
            compOf1 v a = compOf1 v b ∨ (compOf1 v a = X ∧ compOf1 v b = Y) ∨ (compOf1 v a = Y ∧ compOf1 v b = X) := by
          intro a b hab
          simp only [merged] at hab
          have to_comp : ∀ (u : Fin m) (Z : Comp1 v), quotWord v u = compRep Z → compOf1 v u = Z := fun u Z hu => by
            rw [← compRep_spec Z, ← hu]; exact (compRep_spec (compOf1 v u)).symm
          by_cases ha : quotWord v a = compRep X <;> by_cases hb : quotWord v b = compRep X
          · simp only [ha, hb, ↓reduceIte] at hab
            left; exact quotWord_eq_iff.mp (ha.trans hb.symm)
          · simp only [ha, hb, ↓reduceIte] at hab
            right; left; exact ⟨to_comp a X ha, to_comp b Y hab.symm⟩
          · simp only [ha, hb, ↓reduceIte] at hab
            right; right; exact ⟨to_comp a Y hab, to_comp b X hb⟩
          · simp only [ha, hb, ↓reduceIte] at hab
            left; exact quotWord_eq_iff.mp hab
        rcases h_or _ _ hmeq with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; rw [← hmap_emb ⟨d'.val + j, hj⟩, ← hmap_emb ⟨j, by omega⟩]; exact congrArg mapComp heq
        · right; left; rw [← hmap_emb ⟨d'.val + j, hj⟩, ← hmap_emb ⟨j, by omega⟩]; exact ⟨congrArg mapComp ha, congrArg mapComp hb⟩
        · right; right; rw [← hmap_emb ⟨d'.val + j, hj⟩, ← hmap_emb ⟨j, by omega⟩]; exact ⟨congrArg mapComp ha, congrArg mapComp hb⟩
      exact ⟨hne_map, d', hd_zero, hex_d, hall_d⟩
  exact hmap_inj N₁ N₂ (ih L hL_lt q w' (mapComp C) (mapComp N₁) (mapComp N₂)
    (hg2_map h1) (hg2_map h2) (hmd_map hmd1) (hmd_map hmd2))

/-! ### Case 1b: `2 * p > m` (`L = m - p < p`, `g = 2 * p - m ≥ 1`) -/

private theorem single_word_g2_case1b {m q p : Nat} (w : Word m q)
    (hp1 : 1 ≤ p) (hpm : p < m) (hwp : HasPeriod w p)
    (hmin : ∀ s : Fin m, 1 ≤ s.val → s.val < p → overlapMatch w w s = false)
    (h2p : ¬ 2 * p ≤ m)
    (ih : ∀ (m' : Nat), m' < m → ∀ (q' : Nat) (w' : Word m' q') (C N₁ N₂ : Comp1 (autocorrOf w')),
      G2Edge1 (autocorrOf w') C N₁ → G2Edge1 (autocorrOf w') C N₂ →
      minDistLeComp1 (autocorrOf w') N₁ C → minDistLeComp1 (autocorrOf w') N₂ C → N₁ = N₂)
    (C N₁ N₂ : Comp1 (autocorrOf w))
    (h1 : G2Edge1 (autocorrOf w) C N₁) (h2 : G2Edge1 (autocorrOf w) C N₂)
    (hmd1 : minDistLeComp1 (autocorrOf w) N₁ C) (hmd2 : minDistLeComp1 (autocorrOf w) N₂ C) :
    N₁ = N₂ := by
  let L := m - p
  let g := 2 * p - m
  have hL_pos : 0 < L := by omega
  have hL_lt : L < m := by omega
  have hg_pos : 0 < g := by omega
  have hL_lt_p : L < p := by omega
  let w' : Word L q := fun i => w ⟨i.val, by omega⟩
  let v := autocorrOf w
  let v' := autocorrOf w'
  have hv0_true : v ⟨0, by omega⟩ = true := by
    apply overlapMatch_eq_true_iff.mpr
    intro j hj; congr 1; exact Fin.ext (by dsimp; omega)
  have is_pos_bit_ge_p : ∀ {s : Fin m}, 0 < s.val → v s = true → p ≤ s.val := by
    intro s hs0 hbit
    apply Classical.byContradiction
    intro hlt
    have hf := hmin s hs0 (by omega)
    change overlapMatch w w s = true at hbit
    rw [hf] at hbit; exact Bool.noConfusion hbit
  have h_gap_isolated : ∀ {i a b : Fin m}, L ≤ i.val → i.val < p → ACEquiv v a b → (a = i ↔ b = i) := by
    intro i a b hiL hip h
    have hstep_gap : ∀ {x y : Fin m}, ACShiftStep v x y → (x = i ↔ y = i) := by
      rintro x y ⟨s, j, hj, hbit⟩
      by_cases hs0 : s.val = 0
      · have hxy : (⟨s.val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hxy]
      · have hsp : p ≤ s.val := is_pos_bit_ge_p (by omega) hbit
        have hx_ge : p ≤ (⟨s.val + j, hj⟩ : Fin m).val := by dsimp; omega
        have hy_lt : (⟨j, by omega⟩ : Fin m).val < L := by dsimp; omega
        constructor
        · intro hxi; exfalso; rw [hxi] at hx_ge; omega
        · intro hyi; exfalso; rw [hyi] at hy_lt; omega
    induction h with
    | refl _ => rfl
    | stepFwd hs _ ih_g => exact (hstep_gap hs).trans ih_g
    | stepBwd hs _ ih_g => exact (hstep_gap hs).symm.trans ih_g
  have h_gap_single : ∀ {i a : Fin m}, L ≤ i.val → i.val < p → compOf1 v a = compOf1 v i → a = i :=
    fun hiL hip h => (h_gap_isolated hiL hip (compOf1_eq_iff.mp h)).mpr rfl
  have hv_shift : ∀ s' : Fin L, v ⟨p + s'.val, by omega⟩ = v' s' :=
    autocorr_shift_p hpm hwp
  let emb : Fin L → Fin m := fun i => ⟨i.val, by omega⟩
  let projB : Fin m → Fin L := fun i =>
    if hi : i.val < L then ⟨i.val, hi⟩
    else if _ : p ≤ i.val then ⟨i.val - p, by omega⟩
    else ⟨0, hL_pos⟩
  let isBorder (a : Fin m) : Prop := a.val < L ∨ p ≤ a.val
  have h_proj_ac : ∀ (a b : Fin m), ACEquiv v a b →
      (isBorder a ↔ isBorder b) ∧ (isBorder a → ACEquiv v' (projB a) (projB b)) := by
    have hstep_b : ∀ {x y : Fin m}, ACShiftStep v x y →
        (isBorder x ↔ isBorder y) ∧ (isBorder x → ACEquiv v' (projB x) (projB y)) := by
      rintro x y ⟨s, j, hj, hbit⟩
      by_cases hs0 : s.val = 0
      · have hxy : (⟨s.val + j, hj⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hxy]; exact ⟨Iff.rfl, fun _ => .refl _⟩
      · have hsp : p ≤ s.val := is_pos_bit_ge_p (by omega) hbit
        have hbx : isBorder ⟨s.val + j, hj⟩ := Or.inr (by dsimp; omega)
        have hby : isBorder ⟨j, by omega⟩ := Or.inl (by dsimp; omega)
        refine ⟨⟨fun _ => hby, fun _ => hbx⟩, fun _ => ?_⟩
        let s' : Fin L := ⟨s.val - p, by omega⟩
        have hs'true : v' s' = true := by
          rw [← hv_shift s']
          have : (⟨p + s'.val, by omega⟩ : Fin m) = s := Fin.ext (by dsimp [s']; omega)
          rwa [this]
        have hpx : projB ⟨s.val + j, hj⟩ = ⟨s'.val + j, by dsimp [s']; omega⟩ := by
          have hnotL : ¬ s.val + j < L := by omega
          have hp_ok : p ≤ s.val + j := by omega
          simp only [projB, hnotL, hp_ok, ↓reduceDIte]
          apply Fin.ext; dsimp [s']; omega
        have hpy : projB ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
          have hL_ok : j < L := by omega
          simp only [projB, hL_ok, ↓reduceDIte]
        rw [hpx, hpy]
        exact .stepFwd (ACShiftStep.mk s' j (by dsimp [s']; omega) hs'true) (.refl _)
    intro a b h
    induction h with
    | refl _ => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | stepFwd hs _ ih_b =>
      rcases hstep_b hs with ⟨hiff1, hac1⟩
      rcases ih_b with ⟨hiff2, hac2⟩
      exact ⟨hiff1.trans hiff2, fun ha => acEquiv_trans (hac1 ha) (hac2 (hiff1.mp ha))⟩
    | stepBwd hs _ ih_b =>
      rcases hstep_b hs with ⟨hiff1, hac1⟩
      rcases ih_b with ⟨hiff2, hac2⟩
      exact ⟨hiff1.symm.trans hiff2, fun hb => acEquiv_trans (acEquiv_symm (hac1 (hiff1.mpr hb))) (hac2 (hiff1.mpr hb))⟩
  have hemb_ac : ∀ (a b : Fin L), ACEquiv v' a b → ACEquiv v (emb a) (emb b) := by
    have hstep : ∀ {x y : Fin L}, ACShiftStep v' x y → ACEquiv v (emb x) (emb y) := by
      rintro x y ⟨s', j, hj, hbit⟩
      have hs_true : v ⟨p + s'.val, by omega⟩ = true := by rw [hv_shift s', hbit]
      have h1 := ACShiftStep.mk ⟨p + s'.val, by omega⟩ j (by dsimp; omega) hs_true
      have hx_eq : ACEquiv v (emb ⟨s'.val + j, hj⟩) ⟨(⟨p + s'.val, by omega⟩ : Fin m).val + j, by dsimp; omega⟩ := by
        apply acEquiv_of_hasPeriod_mod hp1 hpm hwp
        show (emb ⟨s'.val + j, hj⟩).val % p = (⟨(⟨p + s'.val, by omega⟩ : Fin m).val + j, by dsimp; omega⟩ : Fin m).val % p
        dsimp [emb]
        have hmod_r : (p + (s'.val + j)) % p = (s'.val + j) % p := by
          rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        rw [Nat.add_assoc, hmod_r]
      have h_emb_y : (⟨j, by omega⟩ : Fin m) = emb ⟨j, by omega⟩ := Fin.ext rfl
      exact acEquiv_trans hx_eq (.stepFwd h1 (by rw [h_emb_y]; exact .refl _))
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | stepFwd hs _ ih_e => exact acEquiv_trans (hstep hs) ih_e
    | stepBwd hs _ ih_e => exact acEquiv_trans (acEquiv_symm (hstep hs)) ih_e
  let mapB : Comp1 v → Comp1 v' :=
    Quotient.lift (fun i => compOf1 v' (projB i)) fun a b hab => by
      rcases h_proj_ac a b hab with ⟨hiff, hac⟩
      by_cases ha : isBorder a
      · exact compOf1_eq_iff.mpr (hac ha)
      · have hga : b = a := (h_gap_isolated (by dsimp [isBorder] at ha; omega)
          (by dsimp [isBorder] at ha; omega) hab).mp rfl
        rw [hga]
  have hmapB_emb : ∀ i : Fin L, mapB (compOf1 v (emb i)) = compOf1 v' i := by
    intro i
    change compOf1 v' (projB (emb i)) = compOf1 v' i
    have : projB (emb i) = i := by simp [projB, emb, i.isLt]
    rw [this]
  have h_emb_projB : ∀ i : Fin m, isBorder i → compOf1 v (emb (projB i)) = compOf1 v i := by
    intro i hi
    by_cases hiL : i.val < L
    · have : emb (projB i) = i := Fin.ext (by simp [projB, emb, hiL])
      rw [this]
    · have hp_ok : p ≤ i.val := by rcases hi with h1 | h2 <;> omega
      apply compOf1_eq_iff.mpr
      apply acEquiv_of_hasPeriod_mod hp1 hpm hwp
      simp only [projB, emb, hiL, hp_ok, ↓reduceDIte]
      have hdiv : i.val = p + (i.val - p) := by omega
      have hmod_eq : (p + (i.val - p)) % p = (i.val - p) % p := by
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      rw [← hdiv] at hmod_eq
      exact hmod_eq.symm
  have hmapB_inj : ∀ {A B : Comp1 v} {iA iB : Fin m},
      isBorder iA → isBorder iB → compOf1 v iA = A → compOf1 v iB = B →
      mapB A = mapB B → A = B := by
    intro A B iA iB hiA hiB hcA hcB hmeq
    subst hcA hcB
    have hpa : ACEquiv v' (projB iA) (projB iB) := compOf1_eq_iff.mp hmeq
    have hev := hemb_ac _ _ hpa
    rw [← h_emb_projB iA hiA, ← h_emb_projB iB hiB]
    exact compOf1_eq_iff.mpr hev
  have hgap_not_le_border : ∀ {ig ib : Fin m}, L ≤ ig.val → ig.val < p → isBorder ib →
      ¬ minDistLeComp1 v (compOf1 v ig) (compOf1 v ib) := by
    intro ig ib higL higp hib hmd
    rcases hmd (emb (projB ib)) (h_emb_projB ib hib) with ⟨j, hj, hle⟩
    have hj_eq : j = ig := h_gap_single higL higp hj
    rw [hj_eq] at hle
    have hsd_g : L ≤ slotDist m ig := by simp only [slotDist]; omega
    have hsd_b : slotDist m (emb (projB ib)) < L := by
      have := Nat.min_le_left (emb (projB ib)).val (m - 1 - (emb (projB ib)).val)
      dsimp [slotDist, emb] at *; omega
    omega
  have h_shift_ge_p_to_v' : ∀ {A B : Comp1 v} {iA iB : Fin m},
      isBorder iA → isBorder iB → compOf1 v iA = A → compOf1 v iB = B →
      G2Edge1 v A B →
      (∀ s : Fin m, v s = false →
        (∀ j (hj : s.val + j < m),
          compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ ∨
          (compOf1 v ⟨s.val + j, hj⟩ = A ∧ compOf1 v ⟨j, by omega⟩ = B) ∨
          (compOf1 v ⟨s.val + j, hj⟩ = B ∧ compOf1 v ⟨j, by omega⟩ = A)) →
        p ≤ s.val) →
      G2Edge1 v' (mapB A) (mapB B) := by
    intro A B iA iB hiA hiB hcA hcB ⟨hne, s, hzero, hex, hall⟩ hs_ge_p
    have hsp : p ≤ s.val := hs_ge_p s hzero hall
    let s' : Fin L := ⟨s.val - p, by omega⟩
    have hs'zero : v' s' = false := by
      rw [← hv_shift s']
      have : (⟨p + s'.val, by omega⟩ : Fin m) = s := Fin.ext (by dsimp [s']; omega)
      rwa [this]
    have hne_map : mapB A ≠ mapB B := fun hm => hne (hmapB_inj hiA hiB hcA hcB hm)
    have h_map_sj : ∀ (k : Nat) (hk : s'.val + k < L),
        mapB (compOf1 v ⟨s.val + k, by dsimp [s'] at hk; omega⟩) = compOf1 v' ⟨s'.val + k, hk⟩ := by
      intro k hk
      have hp_ok : p ≤ s.val + k := by omega
      have hnotL : ¬ s.val + k < L := by omega
      change compOf1 v' (projB ⟨s.val + k, by dsimp [s'] at hk; omega⟩) = compOf1 v' ⟨s'.val + k, hk⟩
      congr 1; simp only [projB, hnotL, hp_ok, ↓reduceDIte]; apply Fin.ext; dsimp [s']; omega
    have h_map_j : ∀ (k : Nat) (hk : k < L),
        mapB (compOf1 v ⟨k, by omega⟩) = compOf1 v' ⟨k, hk⟩ :=
      fun k hk => hmapB_emb ⟨k, hk⟩
    refine ⟨hne_map, s', hs'zero, ?_, ?_⟩
    · rcases hex with ⟨j, hj, hjne⟩
      have hjL : j < L := by omega
      refine ⟨j, by dsimp [s']; omega, ?_⟩
      rw [← h_map_sj j (by dsimp [s']; omega), ← h_map_j j hjL]
      exact fun heq => hjne (hmapB_inj (Or.inr (by dsimp; omega)) (Or.inl (by dsimp; omega)) rfl rfl heq)
    · intro j hj
      have hjL : j < L := by dsimp [s'] at hj; omega
      rw [← h_map_sj j hj, ← h_map_j j hjL]
      rcases hall j (by dsimp [s'] at hj; omega) with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl (congrArg mapB heq)
      · exact Or.inr (Or.inl ⟨congrArg mapB ha, congrArg mapB hb⟩)
      · exact Or.inr (Or.inr ⟨congrArg mapB ha, congrArg mapB hb⟩)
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
            have heq := (h_gap_isolated (by omega) (by omega) (compOf1_eq_iff.mp (hj.trans hcA.symm))).mp rfl
            rcases hiA with h1 | h2 <;> omega
      refine ⟨projB j, by change mapB (compOf1 v j) = mapB A; rw [hj], ?_⟩
      by_cases hjL : j.val < L
      · have hsd_p : slotDist L (projB j) ≤ j.val := by
          simp only [slotDist, projB, hjL, ↓reduceDIte]; exact Nat.min_le_left _ _
        have hsd_j : slotDist m j = j.val := by simp only [slotDist]; omega
        omega
      · have hjp : p ≤ j.val := by rcases hj_bdr with h1 | h2 <;> omega
        have hsd_p : slotDist L (projB j) ≤ m - 1 - j.val := by
          have := Nat.min_le_right (projB j).val (L - 1 - (projB j).val)
          simp only [slotDist, projB, hjL, hjp, ↓reduceDIte] at this ⊢
          dsimp [L] at this ⊢; omega
        have hsd_j : slotDist m j = m - 1 - j.val := by simp only [slotDist]; omega
        omega
    by_cases hleft : i'.val ≤ L - 1 - i'.val
    · rcases hmd (emb i') hi'_comp with ⟨j, hj, hle⟩
      have hsd_emb : slotDist m (emb i') = slotDist L i' := by simp only [slotDist, emb]; omega
      rw [hsd_emb] at hle
      exact finish_bdr j hj hle
    · let i_r : Fin m := ⟨i'.val + p, by omega⟩
      have hi_r_comp : compOf1 v i_r = B := by
        rw [← hi'_comp]
        apply compOf1_eq_iff.mpr
        apply acEquiv_of_hasPeriod_mod hp1 hpm hwp
        dsimp [i_r, emb]
        rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      rcases hmd i_r hi_r_comp with ⟨j, hj, hle⟩
      have hsd_ir : slotDist m i_r = slotDist L i' := by simp only [slotDist, i_r, L]; omega
      rw [hsd_ir] at hle
      exact finish_bdr j hj hle
  by_cases hg2 : 2 ≤ g
  · have no_small_g2 : ∀ {X Y : Comp1 v} (s : Fin m), v s = false →
        (∀ (j : Nat) (hj : s.val + j < m),
          compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ ∨
          (compOf1 v ⟨s.val + j, hj⟩ = X ∧ compOf1 v ⟨j, by omega⟩ = Y) ∨
          (compOf1 v ⟨s.val + j, hj⟩ = Y ∧ compOf1 v ⟨j, by omega⟩ = X)) →
        p ≤ s.val := by
      intro X Y s hzero hall
      apply Classical.byContradiction
      intro hlt
      by_cases hs0 : s.val = 0
      · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs_eq, hv0_true] at hzero; exact Bool.noConfusion hzero
      · by_cases hsL : s.val ≤ L
        · have h1 : compOf1 v ⟨s.val + (L - s.val), by omega⟩ ≠ compOf1 v ⟨L - s.val, by omega⟩ := fun h => by
            have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h.symm)
            dsimp at this; omega
          have h2 : compOf1 v ⟨s.val + (L + 1 - s.val), by omega⟩ ≠ compOf1 v ⟨L + 1 - s.val, by omega⟩ := fun h => by
            have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h.symm)
            dsimp at this; omega
          have hA : compOf1 v ⟨s.val + (L + 1 - s.val), by omega⟩ ≠ compOf1 v ⟨s.val + (L - s.val), by omega⟩ := fun h => by
            have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h)
            dsimp at this; omega
          have hB : compOf1 v ⟨s.val + (L + 1 - s.val), by omega⟩ ≠ compOf1 v ⟨L - s.val, by omega⟩ := fun h => by
            have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h.symm)
            dsimp at this; omega
          exact g2Edge1_two_pairs_ne (j₁ := L - s.val) (j₂ := L + 1 - s.val) (by omega) (by omega) h1 h2 hA hB hall
        · by_cases hsp1 : s.val < p - 1
          · have h1 : compOf1 v ⟨s.val + 0, by omega⟩ ≠ compOf1 v ⟨0, by omega⟩ := fun h => by
              have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h.symm)
              dsimp at this; omega
            have h2 : compOf1 v ⟨s.val + 1, by omega⟩ ≠ compOf1 v ⟨1, by omega⟩ := fun h => by
              have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h.symm)
              dsimp at this; omega
            have hA : compOf1 v ⟨s.val + 1, by omega⟩ ≠ compOf1 v ⟨s.val + 0, by omega⟩ := fun h => by
              have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h)
              dsimp at this; omega
            have hB : compOf1 v ⟨s.val + 1, by omega⟩ ≠ compOf1 v ⟨0, by omega⟩ := fun h => by
              have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h.symm)
              dsimp at this; omega
            exact g2Edge1_two_pairs_ne (j₁ := 0) (j₂ := 1) (by omega) (by omega) h1 h2 hA hB hall
          · have h1 : compOf1 v ⟨s.val + 0, by omega⟩ ≠ compOf1 v ⟨0, by omega⟩ := fun h => by
              have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h.symm)
              dsimp at this; omega
            have h2 : compOf1 v ⟨s.val + L, by omega⟩ ≠ compOf1 v ⟨L, by omega⟩ := fun h => by
              have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) h)
              dsimp at this; omega
            have p1 := g2Edge1_exists_witness_pair (j := 0) (by omega) h1 hall
            have p2 := g2Edge1_exists_witness_pair (j := L) (by omega) h2 hall
            have h_L_in : compOf1 v ⟨L, by omega⟩ = compOf1 v ⟨s.val + 0, by omega⟩ ∨
                compOf1 v ⟨L, by omega⟩ = compOf1 v ⟨0, by omega⟩ := by
              rcases p1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases p2 with ⟨_, h2b⟩ | ⟨_, h2b⟩
              · right; exact h2b.trans h1b.symm
              · left; exact h2b.trans h1a.symm
              · left; exact h2b.trans h1a.symm
              · right; exact h2b.trans h1b.symm
            rcases h_L_in with hL1 | hL2
            · have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) hL1.symm)
              dsimp at this; omega
            · have := Fin.val_eq_of_eq (h_gap_single (by dsimp; omega) (by dsimp; omega) hL2.symm)
              dsimp at this; omega
    have bdr_of_edge : ∀ {X Y : Comp1 v}, G2Edge1 v X Y →
        (∃ iX : Fin m, isBorder iX ∧ compOf1 v iX = X) ∧
        (∃ iY : Fin m, isBorder iY ∧ compOf1 v iY = Y) := by
      intro X Y ⟨_, s, hzero, ⟨j, hj, hjne⟩, hall⟩
      have hsp : p ≤ s.val := no_small_g2 s hzero hall
      have hbx : isBorder ⟨s.val + j, hj⟩ := Or.inr (by dsimp; omega)
      have hby : isBorder ⟨j, by omega⟩ := Or.inl (by dsimp; omega)
      rcases g2Edge1_exists_witness_pair hj hjne hall with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨⟨_, hbx, ha⟩, ⟨_, hby, hb⟩⟩
      · exact ⟨⟨_, hby, hb⟩, ⟨_, hbx, ha⟩⟩
    rcases bdr_of_edge h1 with ⟨⟨iC, hiC, hcC⟩, ⟨iN₁, hiN₁, hcN₁⟩⟩
    rcases bdr_of_edge h2 with ⟨_, ⟨iN₂, hiN₂, hcN₂⟩⟩
    exact hmapB_inj hiN₁ hiN₂ hcN₁ hcN₂
      (ih L hL_lt q w' (mapB C) (mapB N₁) (mapB N₂)
        (h_shift_ge_p_to_v' hiC hiN₁ hcC hcN₁ h1 (fun s hzero hall => no_small_g2 s hzero hall))
        (h_shift_ge_p_to_v' hiC hiN₂ hcC hcN₂ h2 (fun s hzero hall => no_small_g2 s hzero hall))
        (hmd_mapB hiN₁ hiC hcN₁ hcC hmd1)
        (hmd_mapB hiN₂ hiC hcN₂ hcC hmd2))
  · -- Subcase `g = 1`
    have hg1 : g = 1 := by omega
    let iMid : Fin m := ⟨L, by omega⟩
    let cMid : Comp1 v := compOf1 v iMid
    have has_bdr_or_mid : ∀ A : Comp1 v, A = cMid ∨ ∃ iA : Fin m, isBorder iA ∧ compOf1 v iA = A := by
      intro A
      by_cases hmid : (compRep A).val = L
      · left; rw [← compRep_spec A]; congr 1; exact Fin.ext hmid
      · right; refine ⟨compRep A, ?_, compRep_spec A⟩; dsimp [isBorder]; omega
    rcases has_bdr_or_mid C with hC_mid | ⟨iC, hiC, hcC⟩
    · subst hC_mid
      have extract_mid_edge : ∀ {N : Comp1 v}, G2Edge1 v cMid N →
          (∃ iN : Fin m, isBorder iN ∧ compOf1 v iN = N) ∧
          ∃ s : Fin m, 1 ≤ s.val ∧ s.val ≤ L ∧ v s = false ∧
            ∀ (j : Nat) (hj : s.val + j < m),
              compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ ∨
              (compOf1 v ⟨s.val + j, hj⟩ = cMid ∧ compOf1 v ⟨j, by omega⟩ = N) ∨
              (compOf1 v ⟨s.val + j, hj⟩ = N ∧ compOf1 v ⟨j, by omega⟩ = cMid) := by
        intro N ⟨hne, s, hzero, ⟨j, hj, hjne⟩, hall⟩
        have hbdr : ∃ iN : Fin m, isBorder iN ∧ compOf1 v iN = N := by
          rcases has_bdr_or_mid N with hNm | ⟨iN, hiN, hcN⟩
          · exact absurd hNm.symm hne
          · exact ⟨iN, hiN, hcN⟩
        have hs0 : s.val ≠ 0 := by
          intro hs0'
          have : s = ⟨0, by omega⟩ := Fin.ext hs0'
          rw [this, hv0_true] at hzero; exact Bool.noConfusion hzero
        have hs_le_L : s.val ≤ L := by
          apply Classical.byContradiction
          intro hgt
          have hsp : p ≤ s.val := by omega
          have hm1 : (⟨s.val + j, hj⟩ : Fin m) ≠ iMid := fun heq => by
            have := Fin.val_eq_of_eq heq; dsimp [iMid] at this; omega
          have hm2 : (⟨j, by omega⟩ : Fin m) ≠ iMid := fun heq => by
            have := Fin.val_eq_of_eq heq; dsimp [iMid] at this; omega
          rcases g2Edge1_exists_witness_pair hj hjne hall with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact hm1 (h_gap_single (Nat.le_refl L) hL_lt_p ha)
          · exact hm2 (h_gap_single (Nat.le_refl L) hL_lt_p hb)
        exact ⟨hbdr, s, by omega, hs_le_L, hzero, hall⟩
      rcases extract_mid_edge h1 with ⟨_, s₁, hs₁1, hs₁L, _, hall₁⟩
      rcases extract_mid_edge h2 with ⟨_, s₂, hs₂1, hs₂L, _, hall₂⟩
      let B : Word L m := fun i => quotWord v (emb i)
      have replace_mid_period : ∀ (N : Comp1 v) (s : Fin m),
          1 ≤ s.val → s.val ≤ L →
          (∀ (j : Nat) (hj : s.val + j < m),
            compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ ∨
            (compOf1 v ⟨s.val + j, hj⟩ = cMid ∧ compOf1 v ⟨j, by omega⟩ = N) ∨
            (compOf1 v ⟨s.val + j, hj⟩ = N ∧ compOf1 v ⟨j, by omega⟩ = cMid)) →
          ∃ d : Nat, ∃ hd : 0 < d, d ∣ p ∧ d ≤ s.val ∧ HasPeriod B d ∧ B ⟨L - d, Nat.sub_lt hL_pos hd⟩ = compRep N := by
        intro N s hs1 hsL hall_s
        let wN : Word m m := fun i => if i.val = L then compRep N else quotWord v i
        have hwNp : HasPeriod wN p := by
          intro j hj
          have hpj_ne : p + j ≠ L := by omega
          have hj_ne : j ≠ L := by omega
          simp only [wN, hpj_ne, hj_ne, ↓reduceIte]
          exact quotWord_mod_eq hp1 hpm hwp ⟨p + j, hj⟩ ⟨j, by omega⟩
            (by dsimp; rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod])
        have hwNs : HasPeriod wN s.val := by
          intro j hj
          by_cases h1L : s.val + j = L
          · have hj_ne : j ≠ L := by omega
            have hidx : (⟨s.val + j, hj⟩ : Fin m) = iMid := Fin.ext (by dsimp [iMid]; omega)
            have hne_c : compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩ := fun h => by
              have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p (h.symm.trans (congrArg (compOf1 v) hidx)))
              dsimp [iMid] at this; omega
            rcases g2Edge1_exists_witness_pair hj hne_c hall_s with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hq : quotWord v ⟨j, by omega⟩ = compRep N :=
                congrArg compRep hb
              simp only [wN, h1L, hj_ne, ↓reduceIte, hq]
            · exfalso
              have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p hb)
              dsimp [iMid] at this; omega
          · by_cases h2L : j = L
            · have hidx : (⟨j, by omega⟩ : Fin m) = iMid := Fin.ext (by dsimp [iMid]; omega)
              have hne_c : compOf1 v ⟨s.val + j, hj⟩ ≠ compOf1 v ⟨j, by omega⟩ := fun h => by
                have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p (h.trans (congrArg (compOf1 v) hidx)))
                dsimp [iMid] at this; omega
              rcases g2Edge1_exists_witness_pair hj hne_c hall_s with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exfalso
                have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p ha)
                dsimp [iMid] at this; omega
              · have hq : quotWord v ⟨s.val + j, hj⟩ = compRep N :=
                  congrArg compRep ha
                simp only [wN]
                rw [hq]
                simp [h2L]
            · have heq_c : compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ := by
                rcases hall_s j hj with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact heq
                · exfalso; have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p ha); dsimp [iMid] at this; omega
                · exfalso; have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p hb); dsimp [iMid] at this; omega
              have hq : quotWord v ⟨s.val + j, hj⟩ = quotWord v ⟨j, by omega⟩ := quotWord_eq_iff.mpr heq_c
              simp only [wN, h1L, h2L, ↓reduceIte, hq]
        let d := Nat.gcd p s.val
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s.val hp1
        have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p s.val
        have hd_le_s : d ≤ s.val := Nat.le_of_dvd hs1 (Nat.gcd_dvd_right p s.val)
        have hwNd : HasPeriod wN d := fine_wilf hwNp hwNs hp1 hs1 (by omega)
        have hBd : HasPeriod B d := by
          intro j hj
          have hstep := hwNd j (by omega)
          have hne1 : d + j ≠ L := by omega
          have hne2 : j ≠ L := by omega
          simp only [wN, hne1, hne2, ↓reduceIte] at hstep
          exact hstep
        have hval : B ⟨L - d, Nat.sub_lt hL_pos hd_pos⟩ = compRep N := by
          have hstep := hwNd (L - d) (by omega)
          have hidx1 : (⟨d + (L - d), by omega⟩ : Fin m) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
          have hne2 : L - d ≠ L := by omega
          have h_mid : wN ⟨L, by omega⟩ = compRep N := by simp [wN]
          have h_pre : wN ⟨L - d, by omega⟩ = B ⟨L - d, by omega⟩ := by simp [wN, B, emb, hne2]
          rw [hidx1, h_mid, h_pre] at hstep
          exact hstep.symm
        exact ⟨d, hd_pos, hd_dvd_p, hd_le_s, hBd, hval⟩
      rcases replace_mid_period N₁ s₁ hs₁1 hs₁L hall₁ with ⟨d₁, hd₁_pos, hd₁_dvd, hd₁_le, hBd₁, hval₁⟩
      rcases replace_mid_period N₂ s₂ hs₂1 hs₂L hall₂ with ⟨d₂, hd₂_pos, hd₂_dvd, hd₂_le, hBd₂, hval₂⟩
      have h_out_eq : compRep N₁ = compRep N₂ := by
        by_cases hdvd12 : d₁ ∣ d₂
        · rcases hdvd12 with ⟨k, hk⟩
          have hk1 : 1 ≤ k := by cases k with | zero => rw [Nat.mul_zero] at hk; omega | succ _ => omega
          have hkd : (k - 1) * d₁ + d₁ = d₂ := by
            calc (k - 1) * d₁ + d₁ = (k - 1 + 1) * d₁ := by rw [Nat.add_mul, Nat.one_mul]
            _ = k * d₁ := by congr 1; omega
            _ = d₁ * k := Nat.mul_comm k d₁
            _ = d₂ := hk.symm
          have heq := hasPeriod_mul hBd₁ (k - 1) (L - d₂) (by omega)
          have hidx : (⟨(k - 1) * d₁ + (L - d₂), by omega⟩ : Fin L) = ⟨L - d₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, hval₁, hval₂] at heq
          exact heq
        · by_cases hdvd21 : d₂ ∣ d₁
          · rcases hdvd21 with ⟨k, hk⟩
            have hk1 : 1 ≤ k := by cases k with | zero => rw [Nat.mul_zero] at hk; omega | succ _ => omega
            have hkd : (k - 1) * d₂ + d₂ = d₁ := by
              calc (k - 1) * d₂ + d₂ = (k - 1 + 1) * d₂ := by rw [Nat.add_mul, Nat.one_mul]
              _ = k * d₂ := by congr 1; omega
              _ = d₂ * k := Nat.mul_comm k d₂
              _ = d₁ := hk.symm
            have heq := hasPeriod_mul hBd₂ (k - 1) (L - d₁) (by omega)
            have hidx : (⟨(k - 1) * d₂ + (L - d₁), by omega⟩ : Fin L) = ⟨L - d₂, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hval₂, hval₁] at heq
            exact heq.symm
          · let d := Nat.gcd d₁ d₂
            let a := d₁ / d
            let b := d₂ / d
            have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
            have had : a * d = d₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ d₂)
            have hbd : b * d = d₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right d₁ d₂)
            have ha2 : 2 ≤ a := by
              rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | ha2'
              · have : a = 0 := Nat.lt_one_iff.mp ha0; rw [this, Nat.zero_mul] at had; omega
              · rw [ha1, Nat.one_mul] at had; exact absurd ⟨b, by rw [← had, ← hbd, Nat.mul_comm]⟩ hdvd12
              · exact ha2'
            have hb2 : 2 ≤ b := by
              rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2'
              · have : b = 0 := Nat.lt_one_iff.mp hb0; rw [this, Nat.zero_mul] at hbd; omega
              · rw [hb1, Nat.one_mul] at hbd; exact absurd ⟨a, by rw [← hbd, ← had, Nat.mul_comm]⟩ hdvd21
              · exact hb2'
            have hab_ne : a ≠ b := fun heq => hdvd12 ⟨1, by rw [← had, ← hbd, heq]; omega⟩
            have hmul_dvd := mul_div_gcd_dvd_of_dvd_of_dvd hd₁_pos hd₂_pos hd₁_dvd hd₂_dvd
            have hmul_le : a * b * d ≤ p := Nat.le_of_dvd hp1 hmul_dvd
            have hprod_ge := prod_sub_one_ge_min ha2 hb2 hab_ne
            have hmin_d : min d₁ d₂ = min a b * d := by
              by_cases hle : a ≤ b
              · have : d₁ ≤ d₂ := by rw [← had, ← hbd]; exact Nat.mul_le_mul_right d hle
                rw [Nat.min_eq_left this, Nat.min_eq_left hle, had]
              · have hle' : b ≤ a := by omega
                have : d₂ ≤ d₁ := by rw [← had, ← hbd]; exact Nat.mul_le_mul_right d hle'
                rw [Nat.min_eq_right this, Nat.min_eq_right hle', hbd]
            have hg1_lt_d₁ : 1 < d₁ := by
              apply Classical.byContradiction; intro hle; have : d₁ = 1 := by omega
              subst this; exact hdvd12 (Nat.one_dvd d₂)
            have hg1_lt_d₂ : 1 < d₂ := by
              apply Classical.byContradiction; intro hle; have : d₂ = 1 := by omega
              subst this; exact hdvd21 (Nat.one_dvd d₁)
            have h1_lt_min : 1 < min d₁ d₂ := by omega
            have hgap_lt : 1 < (a - 1) * (b - 1) * d := by
              have h2 : min a b * d ≤ (a - 1) * (b - 1) * d := Nat.mul_le_mul_right d hprod_ge
              omega
            have hid_arith : d₁ + d₂ - d + (a - 1) * (b - 1) * d = a * b * d := by
              have h1_ab : (a - 1) * (b - 1) + a + b - 1 = a * b := by
                have ha1 : 1 ≤ a := by omega
                have hb1 : 1 ≤ b := by omega
                calc (a - 1) * (b - 1) + a + b - 1
                    = (a - 1) * b - (a - 1) * 1 + a + b - 1 := by rw [Nat.mul_sub_left_distrib]
                  _ = a * b - 1 * b - (a - 1) + a + b - 1 := by rw [Nat.mul_sub_right_distrib, Nat.mul_one]
                  _ = a * b := by
                      have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
                      have : 2 * a ≤ a * b := by rw [Nat.mul_comm 2 a]; exact Nat.mul_le_mul_left a hb2
                      omega
              have h2_d : d₁ + d₂ - d = (a + b - 1) * d := by
                rw [← had, ← hbd, ← Nat.add_mul]
                calc (a + b) * d - d = (a + b) * d - 1 * d := by rw [Nat.one_mul]
                _ = (a + b - 1) * d := by rw [← Nat.mul_sub_right_distrib]
              rw [h2_d, ← Nat.add_mul, ← h1_ab]
              have : (a + b - 1) + (a - 1) * (b - 1) = (a - 1) * (b - 1) + a + b - 1 := by omega
              rw [this]
            have hfw_len : d₁ + d₂ - d ≤ L := by omega
            have hBd : HasPeriod B d := fine_wilf hBd₁ hBd₂ hd₁_pos hd₂_pos hfw_len
            have hd_le_d₁ : d ≤ d₁ := Nat.le_of_dvd hd₁_pos (Nat.gcd_dvd_left d₁ d₂)
            have hd_le_d₂ : d ≤ d₂ := Nat.le_of_dvd hd₂_pos (Nat.gcd_dvd_right d₁ d₂)
            have had_sub : (a - 1) * d + d = d₁ := by
              calc (a - 1) * d + d = (a - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
              _ = a * d := by congr 1; omega
              _ = d₁ := had
            have hbd_sub : (b - 1) * d + d = d₂ := by
              calc (b - 1) * d + d = (b - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
              _ = b * d := by congr 1; omega
              _ = d₂ := hbd
            have heq₁ : B ⟨L - d, by omega⟩ = B ⟨L - d₁, by omega⟩ := by
              have hstep := hasPeriod_mul hBd (a - 1) (L - d₁) (by omega)
              have hidx : (⟨(a - 1) * d + (L - d₁), by omega⟩ : Fin L) = ⟨L - d, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hidx] at hstep
            have heq₂ : B ⟨L - d, by omega⟩ = B ⟨L - d₂, by omega⟩ := by
              have hstep := hasPeriod_mul hBd (b - 1) (L - d₂) (by omega)
              have hidx : (⟨(b - 1) * d + (L - d₂), by omega⟩ : Fin L) = ⟨L - d, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hidx] at hstep
            exact hval₁.symm.trans (heq₁.symm.trans (heq₂.trans hval₂))
      rw [← compRep_spec N₁, ← compRep_spec N₂, h_out_eq]
    · -- Subcase `g = 1, C` is border
      have hnot_mid₁ : N₁ ≠ cMid := fun h => by
        rw [h, ← hcC] at hmd1
        exact hgap_not_le_border (Nat.le_refl L) hL_lt_p hiC hmd1
      have hnot_mid₂ : N₂ ≠ cMid := fun h => by
        rw [h, ← hcC] at hmd2
        exact hgap_not_le_border (Nat.le_refl L) hL_lt_p hiC hmd2
      have hC_ne_mid : C ≠ cMid := fun h => by
        have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p (hcC.trans h))
        dsimp [iMid] at this; rcases hiC with hi1 | hi2 <;> omega
      have no_small_bdr : ∀ {A B : Comp1 v}, A ≠ cMid → B ≠ cMid →
          ∀ (s : Fin m), v s = false →
            (∀ (j : Nat) (hj : s.val + j < m),
              compOf1 v ⟨s.val + j, hj⟩ = compOf1 v ⟨j, by omega⟩ ∨
              (compOf1 v ⟨s.val + j, hj⟩ = A ∧ compOf1 v ⟨j, by omega⟩ = B) ∨
              (compOf1 v ⟨s.val + j, hj⟩ = B ∧ compOf1 v ⟨j, by omega⟩ = A)) →
            p ≤ s.val := by
        intro A B hAm hBm s hzero hall
        apply Classical.byContradiction
        intro hlt
        have hs0 : s.val ≠ 0 := by
          intro hs0'; have : s = ⟨0, by omega⟩ := Fin.ext hs0'
          rw [this, hv0_true] at hzero; exact Bool.noConfusion hzero
        have hidx : compOf1 v ⟨s.val + (L - s.val), by omega⟩ = cMid := by
          congr 1; exact Fin.ext (by dsimp [iMid]; omega)
        have hne_m : compOf1 v ⟨s.val + (L - s.val), by omega⟩ ≠ compOf1 v ⟨L - s.val, by omega⟩ := fun h => by
          have := Fin.val_eq_of_eq (h_gap_single (Nat.le_refl L) hL_lt_p (h.symm.trans hidx))
          dsimp [iMid] at this; omega
        rcases g2Edge1_exists_witness_pair (j := L - s.val) (by omega) hne_m hall with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact hAm (ha.symm.trans hidx)
        · exact hBm (hb.symm.trans hidx)
      rcases has_bdr_or_mid N₁ with hN1m | ⟨iN₁, hiN₁, hcN₁⟩
      · exact absurd hN1m hnot_mid₁
      rcases has_bdr_or_mid N₂ with hN2m | ⟨iN₂, hiN₂, hcN₂⟩
      · exact absurd hN2m hnot_mid₂
      exact hmapB_inj hiN₁ hiN₂ hcN₁ hcN₂
        (ih L hL_lt q w' (mapB C) (mapB N₁) (mapB N₂)
          (h_shift_ge_p_to_v' hiC hiN₁ hcC hcN₁ h1 (no_small_bdr hC_ne_mid hnot_mid₁))
          (h_shift_ge_p_to_v' hiC hiN₂ hcC hcN₂ h2 (no_small_bdr hC_ne_mid hnot_mid₂))
          (hmd_mapB hiN₁ hiC hcN₁ hcC hmd1)
          (hmd_mapB hiN₂ hiC hcN₂ hcC hmd2))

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
    · exfalso
      apply h1.1
      rw [← compRep_spec C, ← compRep_spec N₁]
      exact congrArg (compOf1 (autocorrOf w)) (Fin.ext (by omega))
    · cases hfp : findPeriodFrom w 1 (m - 1) with
      | none => exact single_word_g2_unbordered (by omega) hfp h1 h2
      | some p =>
        rcases findPeriodFrom_some w 1 (m - 1) p hfp with ⟨hp1, hpm, hwp, hmin⟩
        by_cases h2p : 2 * p ≤ m
        · exact single_word_g2_case1a w hp1 hpm hwp hmin h2p ih C N₁ N₂ h1 h2 hmd1 hmd2
        · exact single_word_g2_case1b w hp1 hpm hwp hmin h2p ih C N₁ N₂ h1 h2 hmd1 hmd2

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
    · refine ⟨c, List.mem_cons_self, fun N hN => ?_⟩
      rcases List.mem_cons.mp hN with hNc | hNr
      · rw [hNc]; exact minDistLeComp1_refl c
      · exact minDistLeComp1_trans (hmax N hNr) hc
    · refine ⟨C', List.mem_cons_of_mem c hC', fun N hN => ?_⟩
      rcases List.mem_cons.mp hN with hNc | hNr
      · rw [hNc]; exact hC'max
      · exact hmax N hNr

/-- **Corollary (`1`-degeneracy of single-word `G_2(v)`)**: every non-empty subgraph `S`
    of `G_2(autocorrOf w)` contains a vertex `C ∈ S` with at most one neighbour in `S`
    (so `G_2(v)` is always a forest). -/
theorem single_word_g2_one_degenerate {m q : Nat} {w : Word m q}
    (S : List (Comp1 (autocorrOf w))) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ : Comp1 (autocorrOf w), ∀ N ∈ S, G2Edge1 (autocorrOf w) C N → N = N₁ := by
  rcases exists_minDist_max_comp1 S hne with ⟨C, hC, hmax⟩
  by_cases hex : ∃ N₁ ∈ S, G2Edge1 (autocorrOf w) C N₁
  · rcases hex with ⟨N₁, hN₁, hE₁⟩
    refine ⟨C, hC, N₁, fun N hN hE => ?_⟩
    exact single_word_g2_m2_strong m q w C N N₁ hE hE₁ (hmax N hN) (hmax N₁ hN₁)
  · refine ⟨C, hC, C, fun N hN hE => ?_⟩
    exact absurd ⟨N, hN, hE⟩ hex

end WordOverlapProofs.SingleWord
