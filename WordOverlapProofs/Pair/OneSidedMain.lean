/-
  Final closure of the `?`-free one-sided multi-star (`S ⊆ X ∨ S ⊆ Y`) case of
  Square Regime 2 (`1 ≤ d*`, `2*d* + 3 ≤ m`, `HasMinStarDist2 X Y d*`).

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.OneSidedReduce
import WordOverlapProofs.Pair.OneSidedClose
import WordOverlapProofs.Pair.SingleStarClose
import WordOverlapProofs.Pair.NoCrossF

namespace WordOverlapProofs.Pair

/-! ### Part 0: Small Utilities -/

private theorem sym_col_inj_om {q : Nat} {a b : Fin q}
    (h : (Sym.col a : Sym q) = .col b) : a = b :=
  Sym.col.inj h

private theorem if_pos_om {P : Prop} [Decidable P] {α : Sort u} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem if_neg_om {P : Prop} [Decidable P] {α : Sort u} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem fullMatch1_Y_min_exists_om {mY L q : Nat} {Y : PWord mY q}
    (h : ∃ p, 0 < p ∧ p ≤ mY - L ∧ FullMatch1 Y p) :
    ∃ p₀, 0 < p₀ ∧ p₀ ≤ mY - L ∧ FullMatch1 Y p₀ ∧
      ∀ p, 0 < p → p < mY → FullMatch1 Y p → p₀ ≤ p := by
  rcases exists_min_nat h with ⟨p₀, ⟨hp0, hp_le, hfm⟩, hmin⟩
  refine ⟨p₀, hp0, hp_le, hfm, ?_⟩
  intro p hp0' _ hfm'
  apply Classical.byContradiction; intro hlt
  have : p ≤ mY - L := by omega
  have := hmin p ⟨hp0', this, hfm'⟩
  omega

private theorem fullMatch1_prefix {L_lo L_hi p q : Nat} {V_lo : PWord L_lo q} {V_hi : PWord L_hi q}
    (hle : L_lo ≤ L_hi)
    (heq : ∀ (k : Nat) (hk : k < L_lo), V_lo ⟨k, hk⟩ = V_hi ⟨k, by omega⟩)
    (hfm : FullMatch1 V_hi p) : FullMatch1 V_lo p := fun k hk => by
  rw [heq k (by omega), heq (k + p) (by omega)]
  exact hfm k (by omega)

private theorem exists_max_nat {P : Nat → Prop} (B : Nat)
    (hbd : ∀ n, P n → n ≤ B) (hne : ∃ n, P n) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  suffices h : ∀ k : Nat, (∃ n, P n ∧ B - n ≤ k) → ∃ m, P m ∧ ∀ n, P n → n ≤ m by
    rcases hne with ⟨n₀, hn₀⟩
    exact h (B - n₀) ⟨n₀, hn₀, Nat.le_refl _⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨n₀, hn₀, hle⟩
    have hn0_le := hbd n₀ hn₀
    exact ⟨n₀, hn₀, fun n hn => by have := hbd n hn; omega⟩
  | succ k ih =>
    rintro ⟨n₀, hn₀, hle⟩
    by_cases hlt : B - n₀ ≤ k
    · exact ih ⟨n₀, hn₀, hlt⟩
    · have hB : n₀ = B - (k + 1) := by have := hbd n₀ hn₀; omega
      by_cases hmore : ∃ n, P n ∧ B - n ≤ k
      · exact ih hmore
      · refine ⟨n₀, hn₀, fun n hn => ?_⟩
        apply Classical.byContradiction
        intro hgt
        exact hmore ⟨n, hn, by have := hbd n hn; omega⟩

private theorem fullMatchEdge_symm_om {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {a b : VSlot mX mY} (he : FullMatchEdge X Y a b) : FullMatchEdge X Y b a := by
  cases he with
  | inl h =>
    rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩
    exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, hpair.symm.imp And.symm And.symm⟩
  | inr h =>
    rcases h with h | h
    · rcases h with ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩
      exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, hpair.symm.imp And.symm And.symm⟩)
    · rcases h with ⟨i, j, delta, hfc, hrel, hpair⟩
      exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, hpair.symm.imp And.symm And.symm⟩)

private theorem fullMatch1_rectV_prefX_mono {mX q dstar L_lo L_hi p : Nat} {X : PWord mX q}
    (hL_lo : dstar + 1 + L_lo ≤ mX) (hL_hi : dstar + 1 + L_hi ≤ mX) (hle : L_lo ≤ L_hi)
    (hfm : FullMatch1 (rectV (prefX X dstar L_hi hL_hi) dstar (by omega)) p) :
    FullMatch1 (rectV (prefX X dstar L_lo hL_lo) dstar (by omega)) p := fun k hk =>
  hfm k (by omega)

private theorem two_other_of_four {q : Nat} {c₀ c₁ c₂ c₃ x y : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hx : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (hy : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) (hxy : x ≠ y) :
    ∃ u v : Fin q, u ≠ v ∧ x ≠ u ∧ y ≠ u ∧ x ≠ v ∧ y ≠ v ∧
      (u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃) ∧
      (v = c₀ ∨ v = c₁ ∨ v = c₂ ∨ v = c₃) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨c₂, c₃, h23, h02, h12, h03, h13, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨c₁, c₃, h13, h01, h12.symm, h03, h23, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨c₁, c₂, h12, h01, h13.symm, h02, h23.symm, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨c₂, c₃, h23, h12, h02, h13, h03, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
  · exact absurd rfl hxy
  · exact ⟨c₀, c₃, h03, h01.symm, h02.symm, h13, h23, Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨c₀, c₂, h02, h01.symm, h03.symm, h12, h23.symm, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨c₁, c₃, h13, h12.symm, h01, h23, h03, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨c₀, c₃, h03, h02.symm, h01.symm, h23, h13, Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  · exact absurd rfl hxy
  · exact ⟨c₀, c₁, h01, h02.symm, h03.symm, h12.symm, h13.symm, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨c₁, c₂, h12, h13.symm, h01, h23.symm, h02, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨c₀, c₂, h02, h03.symm, h01.symm, h23.symm, h12, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨c₀, c₁, h01, h03.symm, h02.symm, h13.symm, h12.symm, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact absurd rfl hxy

/-! ### Part A: Two-Prefix Contraction Framework for State 3 -/

inductive ReachTwo {mX q : Nat} (X : PWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) : Nat → Prop where
  | shell (k : Nat) (hk : k < L₁)
      (hsh : k ≤ dstar ∨ L₁ - dstar - 1 ≤ k ∨ (L₂ - dstar - 1 ≤ k ∧ k < L₂)) :
      ReachTwo X dstar L₁ L₂ hL₁ hL₂ k
  | step1_fwd (k p : Nat) (hk : k < L₁) (hkp : k + p < L₁)
      (hp0 : 0 < p) (hfm : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p)
      (hreach : ReachTwo X dstar L₁ L₂ hL₁ hL₂ k) :
      ReachTwo X dstar L₁ L₂ hL₁ hL₂ (k + p)
  | step1_bwd (k p : Nat) (hk : k + p < L₁)
      (hp0 : 0 < p) (hfm : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p)
      (hreach : ReachTwo X dstar L₁ L₂ hL₁ hL₂ (k + p)) :
      ReachTwo X dstar L₁ L₂ hL₁ hL₂ k
  | step2_fwd (k p : Nat) (hk : k < L₂) (hkp : k + p < L₂)
      (hp0 : 0 < p) (hfm : FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p)
      (hreach : ReachTwo X dstar L₁ L₂ hL₁ hL₂ k) :
      ReachTwo X dstar L₁ L₂ hL₁ hL₂ (k + p)
  | step2_bwd (k p : Nat) (hk : k + p < L₂)
      (hp0 : 0 < p) (hfm : FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p)
      (hreach : ReachTwo X dstar L₁ L₂ hL₁ hL₂ (k + p)) :
      ReachTwo X dstar L₁ L₂ hL₁ hL₂ k

structure TwoPrefixInv {mX q : Nat} (X : PWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hL2_ge : dstar + 1 ≤ L₂
  hstar : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar
  hnq : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ ≠ .qmark
  hreach : ∀ k (hk : k < L₁),
    (X ⟨dstar + 1 + k, by omega⟩ = .col c₀ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₁ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₂ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₃) →
    ReachTwo X dstar L₁ L₂ hL₁ hL₂ k

structure TwoPrefixInv2 {mX q : Nat} (X : PWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hL2_ge : dstar + 1 ≤ L₂
  hstar : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar
  hnq : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ ≠ .qmark
  hreach2 : ∀ k (hk : k < L₂),
    (X ⟨dstar + 1 + k, by omega⟩ = .col c₀ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₁ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₂ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₃) →
    ReachTwo X dstar L₁ L₂ hL₁ hL₂ k

private theorem TwoPrefixInv.toInv2 {mX q dstar L₁ L₂ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (h : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃) :
    TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃ :=
  ⟨h.hd1, h.hL2_ge, h.hstar, h.hnq, fun k hk hc => h.hreach k (by omega) hc⟩

def BlkTwo {mX q : Nat} (X : PWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁)
    (_hd1 : 1 ≤ dstar) (_hL2_ge : dstar + 1 ≤ L₂) (c : Fin q) : Prop :=
  (∃ s, Blocks1 (prefX X dstar L₁ hL₁) c s) ∨
  (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 (prefX X dstar L₂ (by omega)) c s) ∨
  (∃ q₁, PseudoXYPos X L₂ dstar c q₁)

private theorem state3_gap_isolated {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ FullMatch1 Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : FullMatch1 Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → FullMatch1 Y p → pY ≤ p)
    {j : Nat} (hj : j < mY) (hj_ge : mX - dstar - 1 ≤ j) (hj_lt : j < pY) :
    ¬ (vslotDist2 mX mY (.inr ⟨j, hj⟩) ≤ dstar) ∧
    (∀ v : VSlot mX mY, ¬ FullMatchEdge X Y (.inr ⟨j, hj⟩) v) ∧
    ¬ Reach2 X Y dstar (.inr ⟨j, hj⟩) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hpY_gt : mY - (mX - dstar - 1) < pY :=
    Classical.byContradiction fun hle => hno_contract pY hpY_pos (by omega) hfmY
  have hsh : ¬ (vslotDist2 mX mY (.inr ⟨j, hj⟩) ≤ dstar) := by
    intro hdis
    dsimp [vslotDist2, slotDist] at hdis
    omega
  have hdeg : ∀ v : VSlot mX mY, ¬ FullMatchEdge X Y (.inr ⟨j, hj⟩) v := by
    intro v he
    rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj12, hpair⟩ |
        ⟨ix, jy, delta, hfc, hrel, hpair⟩
    · cases h1
    · cases h1
    · have hp_ge : pY ≤ p := by
        by_cases hp_le : p ≤ mY - dstar - 2
        · exact hminY p hp0 hp_le hfm
        · omega
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hj1 : j = j₁.val := congrArg Fin.val (Sum.inr.inj h1)
        have := j₂.isLt
        omega
      · have hj2 : j = j₂.val := congrArg Fin.val (Sum.inr.inj h1)
        omega
    · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · have hjy : jy.val = j := (congrArg Fin.val (Sum.inr.inj h1)).symm
        have hnoY : ∀ w : Fin mY, Y w ≠ .star := fun w hw => by
          have := (hinv.hstar (.inr w)).mp hw; cases this
        have hcr : delta ≤ -((mY - dstar : Nat) : Int) ∨ (dstar : Int) + 1 ≤ delta := by
          apply Classical.byContradiction
          intro hno
          let y : Nat := ((dstar : Int) - delta).toNat
          have hy : y < mY := by dsimp [y]; omega
          have heq := hfc.2 dstar (by omega) y hy (by dsimp [y]; omega)
          have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
          rw [hst] at heq
          exact hnoY ⟨y, hy⟩ heq.symm
        rcases hcr with hlo | hhi
        · have := ix.isLt; omega
        · have := ix.isLt; omega
  have hnr : ¬ Reach2 X Y dstar (.inr ⟨j, hj⟩) := by
    intro hr
    cases hr with
    | shell _ _ hdis => exact hsh hdis
    | step a _ _ he _ => exact hdeg a (fullMatchEdge_symm_om he)
  exact ⟨hsh, hdeg, hnr⟩

private theorem state3_gap_not_blocked_cols {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ FullMatch1 Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : FullMatch1 Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → FullMatch1 Y p → pY ≤ p)
    {j₁ : Nat} (hj1 : j₁ < mY) (hj1_ge : mX - dstar - 1 ≤ j₁) (hj1_lt : j₁ < pY) :
    ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨j₁, hj1⟩ ≠ .col c := by
  have iso := state3_gap_isolated hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hj1 hj1_ge hj1_lt
  intro c hc heq
  apply iso.2.2
  exact hinv.hreach (.inr ⟨j₁, hj1⟩) (by
    change Y ⟨j₁, hj1⟩ = .col c₀ ∨ Y ⟨j₁, hj1⟩ = .col c₁ ∨
           Y ⟨j₁, hj1⟩ = .col c₂ ∨ Y ⟨j₁, hj1⟩ = .col c₃
    rw [heq]
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl)))

private theorem state3_fullMatchCross_pos_fmV {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hd_ge : (dstar : Int) + 2 ≤ delta)
    (hfc : FullMatchCross X Y delta) :
    FullMatch1 (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := by
  intro k hk
  dsimp [rectV]
  have h1 := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
  have h2 := hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat)) (by omega) k (by omega) (by omega)
  exact h1.trans h2.symm

private theorem state3_blocks2_descend {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ FullMatch1 Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : FullMatch1 Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → FullMatch1 Y p → pY ≤ p)
    (hL2_lt : mY - pY < mX - dstar - 1) (hL2_ge : dstar + 2 ≤ mY - pY)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks2 X Y c) :
    BlkTwo X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) hinv.hd1 (by omega) c := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hmY := hinv.hmY
  let L₁ := mX - dstar - 1
  let L₂ := mY - pY
  have hL1_def : L₁ = mX - dstar - 1 := rfl
  have hL2_def : L₂ = mY - pY := rfl
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
  · rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, _, _, _⟩
    left
    refine ⟨s, hbX.1, by omega, fun j hj => hbX.2.2.1 j (by omega), ?_⟩
    rcases hbX.2.2.2 with ⟨i, hi, hpair⟩
    exact ⟨i, by omega, hpair⟩
  · exact absurd hbY (rect_no_yy (by omega) hinv.hstar)
  · rcases rect_cross_range (by omega) (by omega) hinv.hstar hbC with ⟨hlo, hhi⟩
    by_cases hpos : 1 ≤ delta
    · have hp := pseudoXYPos_of_cross_pos (by omega) hmY hinv.hstar hinv.huvz hpos hhi hbC
      right; right
      exact ⟨_, hp.hq1_1, hp.hq1_d, hL2_ge, by omega, hp.hVc, fun k hk => hp.hVfm k (by omega), hp.hUV⟩
    · let r := (-delta).toNat
      have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
      have hr_le : r ≤ mY - 1 - dstar := by dsimp [r]; omega
      have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
      by_cases hrl : dstar + 1 + r ≤ L₁
      · left
        have hbX := blocks1_X_of_cross_nonpos_lt_L (by omega) hmY hinv.hstar hinv.huvz hrl hbC'
        rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨_, _, _, _⟩
        refine ⟨dstar + 1 + r, by omega, by omega, fun j hj => hbX.2.2.1 j (by omega), ?_⟩
        rcases hbX.2.2.2 with ⟨i, hi, hpair⟩
        exact ⟨i, by omega, hpair⟩
      · by_cases hr_pY : r < pY
        · by_cases hr_lo : pY - dstar ≤ r
          · right; right
            exact ⟨_, pseudoXYPos_of_cross_mid hmX hmXY hinv.hstar hinv.huvz hpY_le hfmY
              hL2_ge hL2_lt hr_lo hr_pY hr_le hbC'⟩
          · exfalso
            rcases rect_cross_nonpos_info (by omega) hmY hinv.hstar hinv.huvz hr_le hbC' with
              ⟨hdr, hYc, _⟩
            have hlt_pY : dstar + r < pY := by omega
            have hge_L1 : mX - dstar - 1 ≤ dstar + r := by omega
            exact state3_gap_not_blocked_cols hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY
              hdr hge_L1 hlt_pY c hc_mem hYc
        · have hr_ge_pY : pY ≤ r := by omega
          rcases rect_cross_nonpos_info (by omega) hmY hinv.hstar hinv.huvz hr_le hbC' with
            ⟨hdr, hYc, _⟩
          have hs2_ge : dstar + 1 ≤ dstar + 1 + (r - pY) := by omega
          have hs2_le : dstar + 1 + (r - pY) ≤ L₂ := by omega
          have hstar_X2 : ∀ i : Fin (dstar + 1 + L₂),
              prefX X dstar L₂ (by omega) i = .star ↔ i.val = dstar :=
            prefX_star (by omega) hstar_X
          have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .star := fun y hy hst => by
            cases (hinv.hstar (.inr ⟨y, hy⟩)).mp hst
          have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star :=
            fun x hx hxm hst => hx ((hstar_X ⟨x, hxm⟩).mp hst)
          have hXcol : X ⟨dstar + (dstar + 1 + (r - pY)), by omega⟩ = .col c := by
            have h1 := hinv.huvz.2 (dstar + 1 + (dstar + r - pY)) (by omega)
              (dstar + r - pY) (by omega) (by omega)
            have h2 := hfmY (dstar + r - pY) (by omega)
            have hidx1 : (⟨dstar + r - pY + pY, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
              Fin.ext (by dsimp; omega)
            have hidx2 : (⟨dstar + 1 + (dstar + r - pY), by omega⟩ : Fin mX) =
                ⟨dstar + (dstar + 1 + (r - pY)), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx1, hYc] at h2
            rw [← hidx2]
            exact h1.trans h2
          right; left
          refine ⟨dstar + 1 + (r - pY), hs2_ge, hs2_le, by omega, by omega, ?_, ?_⟩
          · intro j hj
            dsimp [prefX]
            by_cases hjd : j = dstar
            · subst j
              have hdst : X ⟨dstar, by omega⟩ = .star := (hstar_X ⟨dstar, by omega⟩).mpr rfl
              rw [hdst]
              refine ⟨(fun h => by cases h), hinv.hnq (.inl ⟨dstar + (dstar + 1 + (r - pY)), by omega⟩),
                Or.inr (Or.inl ⟨rfl, hXcol⟩)⟩
            · have hj_rel := hbC'.1 j (by omega) (j + r) (by omega) (by omega)
              have hXeqY : X ⟨j, by omega⟩ = Y ⟨j + r, by omega⟩ :=
                pairRel_eq_of_nonstar (hX_ns j hjd _) (hY_ns _ _) hj_rel.2.2
              have hYeq1 := (hfmY (j + r - pY) (by omega)).symm
              have hidx1 : (⟨j + r - pY + pY, by omega⟩ : Fin mY) =
                  ⟨j + r, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1] at hYeq1
              have hXeq2 := (hinv.huvz.2 (dstar + 1 + (j + r - pY)) (by omega)
                (j + r - pY) (by omega) (by omega)).symm
              have hidx2 : (⟨dstar + 1 + (j + r - pY), by omega⟩ : Fin mX) =
                  ⟨j + (dstar + 1 + (r - pY)), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx2] at hXeq2
              rw [hXeqY.trans (hYeq1.trans hXeq2)]
              exact ⟨hinv.hnq (.inl ⟨j + (dstar + 1 + (r - pY)), by omega⟩),
                hinv.hnq (.inl ⟨j + (dstar + 1 + (r - pY)), by omega⟩), Or.inl rfl⟩
          · refine ⟨dstar, by omega, Or.inl ?_⟩
            have hdst : prefX X dstar L₂ (by omega) ⟨dstar, by omega⟩ = .star :=
              (hstar_X2 ⟨dstar, by omega⟩).mpr rfl
            exact ⟨hdst, hXcol⟩

private theorem state3_reach_proj {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ FullMatch1 Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : FullMatch1 Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → FullMatch1 Y p → pY ≤ p)
    (hL2_lt : mY - pY < mX - dstar - 1)
    {u : VSlot mX mY} (hr : Reach2 X Y dstar u) :
    (match u with
     | .inl i => dstar + 1 ≤ i.val →
         ReachTwo X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) (i.val - dstar - 1)
     | .inr j =>
         (j.val < mX - dstar - 1 →
           ReachTwo X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) j.val) ∧
         (pY ≤ j.val →
           ReachTwo X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) (j.val - pY))) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hmY := hinv.hmY
  let L₁ := mX - dstar - 1
  let L₂ := mY - pY
  have hL1_def : L₁ = mX - dstar - 1 := rfl
  have hL2_def : L₂ = mY - pY := rfl
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hpY_gt : mY - L₁ < pY :=
    Classical.byContradiction fun hle => hno_contract pY hpY_pos (by omega) hfmY
  have hY_to_V1 : ∀ {p : Nat}, FullMatch1 Y p →
      FullMatch1 (rectV (prefX X dstar L₁ (by omega)) dstar (by omega)) p := fun {p} hfm k hk => by
    dsimp [rectV, prefX]
    have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have h2 := hinv.huvz.2 (dstar + 1 + (k + p)) (by omega) (k + p) (by omega) (by omega)
    exact h1.trans ((hfm k (by omega)).trans h2.symm)
  have hY_to_V2 : ∀ {p : Nat}, FullMatch1 Y p →
      FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p := fun {p} hfm k hk => by
    dsimp [rectV, prefX]
    have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have h2 := hinv.huvz.2 (dstar + 1 + (k + p)) (by omega) (k + p) (by omega) (by omega)
    exact h1.trans ((hfm k (by omega)).trans h2.symm)
  have hY_sub_V2 : ∀ {p : Nat}, pY < p → FullMatch1 Y p →
      FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) (p - pY) := fun {p} hp_gt hfm k hk => by
    dsimp [rectV, prefX]
    have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have h2 := hfm k (by omega)
    have h3 := (hfmY (k + (p - pY)) (by omega)).symm
    have hidx : (⟨k + (p - pY) + pY, by omega⟩ : Fin mY) = ⟨k + p, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h4 := (hinv.huvz.2 (dstar + 1 + (k + (p - pY))) (by omega)
      (k + (p - pY)) (by omega) (by omega)).symm
    rw [hidx] at h3
    exact h1.trans (h2.trans (h3.trans h4))
  have hstep_pY : ∀ {j : Nat}, pY ≤ j → j < L₁ →
      (ReachTwo X dstar L₁ L₂ (by omega) (by omega) j ↔
       ReachTwo X dstar L₁ L₂ (by omega) (by omega) (j - pY)) := fun {j} hpj hjL1 => by
    have hV1p : FullMatch1 (rectV (prefX X dstar L₁ (by omega)) dstar (by omega)) pY := hY_to_V1 hfmY
    constructor
    · intro hrj
      have heq : j - pY + pY = j := by omega
      exact ReachTwo.step1_bwd (j - pY) pY (by omega) hpY_pos hV1p (heq.symm ▸ hrj)
    · intro hrsub
      have hr' := ReachTwo.step1_fwd (j - pY) pY (by omega) (by omega) hpY_pos hV1p hrsub
      have heq : j - pY + pY = j := by omega
      rwa [heq] at hr'
  induction hr with
  | shell a _ hdis =>
    cases a with
    | inl i =>
      intro hi_ge
      dsimp [vslotDist2, slotDist] at hdis
      exact ReachTwo.shell (i.val - dstar - 1) (by omega) (by omega)
    | inr j =>
      dsimp [vslotDist2, slotDist] at hdis
      constructor
      · intro hjL1
        exact ReachTwo.shell j.val hjL1 (by omega)
      · intro hpj
        exact ReachTwo.shell (j.val - pY) (by omega) (by omega)
  | step a b _ he _ ih =>
    rcases he with ⟨ia, ib, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨ja, jb, p, hp0, hfmY', hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨ix, jy, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hp_ge := single_star_no_xx_short_oc (by omega) hstar_X hp0 (by omega) hfmX
      intro _; exact ReachTwo.shell (ib.val - dstar - 1) (by omega) (by omega)
    · have hp_ge := single_star_no_xx_short_oc (by omega) hstar_X hp0 (by omega) hfmX
      intro _; exact ReachTwo.shell (ia.val - dstar - 1) (by omega) (by omega)
    · have hp_ge : pY ≤ p := by
        by_cases hp_le : p ≤ mY - dstar - 2
        · exact hminY p hp0 hp_le hfmY'
        · omega
      constructor
      · intro hjb_L1
        have hja_L1 : ja.val < L₁ := by omega
        exact hj.symm ▸ ReachTwo.step1_fwd ja.val p hja_L1 (by omega) hp0 (hY_to_V1 hfmY') (ih.1 hja_L1)
      · intro hjb_pY
        by_cases hja_pY : pY ≤ ja.val
        · have heq : ja.val - pY + p = jb.val - pY := by omega
          rw [← heq]
          exact ReachTwo.step2_fwd (ja.val - pY) p (by omega) (by omega) hp0 (hY_to_V2 hfmY') (ih.2 hja_pY)
        · by_cases hja_L1 : ja.val < L₁
          · by_cases hp_eq : p = pY
            · have heq : jb.val - pY = ja.val := by omega
              rw [heq]; exact ih.1 hja_L1
            · have hp_gt : pY < p := by omega
              have heq : ja.val + (p - pY) = jb.val - pY := by omega
              rw [← heq]
              exact ReachTwo.step2_fwd ja.val (p - pY) (by omega) (by omega) (by omega)
                (hY_sub_V2 hp_gt hfmY') (ih.1 hja_L1)
          · exfalso
            exact (state3_gap_isolated hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY
              ja.isLt (by omega) (by omega)).2.1 (.inr jb)
              (Or.inr (Or.inl ⟨ja, jb, p, hp0, hfmY', hj, Or.inl ⟨rfl, rfl⟩⟩))
    · have hp_ge : pY ≤ p := by
        by_cases hp_le : p ≤ mY - dstar - 2
        · exact hminY p hp0 hp_le hfmY'
        · omega
      constructor
      · intro hja_L1
        by_cases hjb_L1 : jb.val < L₁
        · exact ReachTwo.step1_bwd ja.val p (by omega) hp0 (hY_to_V1 hfmY') (hj.symm ▸ ih.1 hjb_L1)
        · by_cases hjb_pY : pY ≤ jb.val
          · by_cases hp_eq : p = pY
            · have heq : ja.val = jb.val - pY := by omega
              rw [heq]; exact ih.2 hjb_pY
            · have hp_gt : pY < p := by omega
              have heq : ja.val + (p - pY) = jb.val - pY := by omega
              exact ReachTwo.step2_bwd ja.val (p - pY) (by omega) (by omega) (hY_sub_V2 hp_gt hfmY')
                (heq ▸ ih.2 hjb_pY)
          · exfalso
            exact (state3_gap_isolated hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY
              jb.isLt (by omega) (by omega)).2.1 (.inr ja)
              (Or.inr (Or.inl ⟨ja, jb, p, hp0, hfmY', hj, Or.inr ⟨rfl, rfl⟩⟩))
      · intro hja_pY
        have hjb_pY : pY ≤ jb.val := by omega
        have heq : ja.val - pY + p = jb.val - pY := by omega
        exact ReachTwo.step2_bwd (ja.val - pY) p (by omega) (by omega) (hY_to_V2 hfmY') (heq ▸ ih.2 hjb_pY)
    · have hnoY : ∀ w : Fin mY, Y w ≠ .star := fun w hw => by
        have := (hinv.hstar (.inr w)).mp hw; cases this
      have hcr : delta ≤ -((mY - dstar : Nat) : Int) ∨ (dstar : Int) + 1 ≤ delta := by
        apply Classical.byContradiction; intro hno
        let y : Nat := ((dstar : Int) - delta).toNat
        have hy : y < mY := by dsimp [y]; omega
        have heq := hfc.2 dstar (by omega) y hy (by dsimp [y]; omega)
        have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        rw [hst] at heq; exact hnoY ⟨y, hy⟩ heq.symm
      rcases hcr with hlo | hhi
      · constructor
        · intro hjL1; exact absurd ix.isLt (by omega)
        · intro hpj; exact ReachTwo.shell (jy.val - pY) (by omega) (by omega)
      · have hix_ge : dstar + 1 ≤ ix.val := by omega
        have ihx := ih hix_ge
        by_cases hd_eq : delta = (dstar : Int) + 1
        · constructor
          · intro hjL1
            have heq : ix.val - dstar - 1 = jy.val := by omega
            rwa [← heq]
          · intro hpj
            have hjL1 : jy.val < L₁ := by omega
            have heq : ix.val - dstar - 1 = jy.val := by omega
            exact (hstep_pY hpj hjL1).mp (heq ▸ ihx)
        · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
          let q0 := (delta - ((dstar : Int) + 1)).toNat
          have hVq := state3_fullMatchCross_pos_fmV hmX hmY hinv.huvz hd_ge hfc
          have hV1q : FullMatch1 (rectV (prefX X dstar L₁ (by omega)) dstar (by omega)) q0 :=
            fun k hk => hVq k (by omega)
          have heq_idx : jy.val + q0 = ix.val - dstar - 1 := by dsimp [q0]; omega
          have hjL1 : jy.val < L₁ := by omega
          have hr_jy := ReachTwo.step1_bwd jy.val q0 (by omega) (by dsimp [q0]; omega) hV1q (heq_idx ▸ ihx)
          constructor
          · intro _; exact hr_jy
          · intro hpj; exact (hstep_pY hpj hjL1).mp hr_jy
    · have hnoY : ∀ w : Fin mY, Y w ≠ .star := fun w hw => by
        have := (hinv.hstar (.inr w)).mp hw; cases this
      have hcr : delta ≤ -((mY - dstar : Nat) : Int) ∨ (dstar : Int) + 1 ≤ delta := by
        apply Classical.byContradiction; intro hno
        let y : Nat := ((dstar : Int) - delta).toNat
        have hy : y < mY := by dsimp [y]; omega
        have heq := hfc.2 dstar (by omega) y hy (by dsimp [y]; omega)
        have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        rw [hst] at heq; exact hnoY ⟨y, hy⟩ heq.symm
      rcases hcr with hlo | hhi
      · intro _; exact absurd ix.isLt (by omega)
      · intro hix_ge
        have hjL1 : jy.val < L₁ := by omega
        have ihr := ih.1 hjL1
        by_cases hd_eq : delta = (dstar : Int) + 1
        · have heq : ix.val - dstar - 1 = jy.val := by omega
          rwa [heq]
        · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
          let q0 := (delta - ((dstar : Int) + 1)).toNat
          have hVq := state3_fullMatchCross_pos_fmV hmX hmY hinv.huvz hd_ge hfc
          have hV1q : FullMatch1 (rectV (prefX X dstar L₁ (by omega)) dstar (by omega)) q0 :=
            fun k hk => hVq k (by omega)
          have heq_idx : jy.val + q0 = ix.val - dstar - 1 := by dsimp [q0]; omega
          rw [← heq_idx]
          exact ReachTwo.step1_fwd jy.val q0 hjL1 (by omega) (by dsimp [q0]; omega) hV1q ihr

private theorem two_prefix_of_rect_state3 {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ FullMatch1 Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : FullMatch1 Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → FullMatch1 Y p → pY ≤ p)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    ∃ (L₁ L₂ : Nat) (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁)
      (hL2_ge : dstar + 1 ≤ L₂),
      TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃ ∧
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hL2_ge c₀ ∧
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hL2_ge c₁ ∧
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hL2_ge c₂ ∧
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hL2_ge c₃ := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hpY_gt : mY - (mX - dstar - 1) < pY :=
    Classical.byContradiction fun hle => hno_contract pY hpY_pos (by omega) hfmY
  have hL2_lt : mY - pY < mX - dstar - 1 := by omega
  have hL2_ge : dstar + 2 ≤ mY - pY := by omega
  refine ⟨mX - dstar - 1, mY - pY, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hd1, by omega, ?_, ?_, ?_⟩
    · intro i
      have h := hinv.hstar (.inl ⟨i.val, by omega⟩)
      simp only [pairAt, Sum.inl.injEq] at h
      exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
    · intro i; exact hinv.hnq (.inl ⟨i.val, by omega⟩)
    · intro k hk hc
      have hr := hinv.hreach (.inl ⟨dstar + 1 + k, by omega⟩) hc
      have hpr := state3_reach_proj hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hL2_lt hr (by dsimp; omega)
      have heq : dstar + 1 + k - dstar - 1 = k := by omega
      rwa [heq] at hpr
  · exact state3_blocks2_descend hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hL2_lt hL2_ge
      (Or.inl rfl) hb0
  · exact state3_blocks2_descend hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hL2_lt hL2_ge
      (Or.inr (Or.inl rfl)) hb1
  · exact state3_blocks2_descend hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hL2_lt hL2_ge
      (Or.inr (Or.inr (Or.inl rfl))) hb2
  · exact state3_blocks2_descend hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hL2_lt hL2_ge
      (Or.inr (Or.inr (Or.inr rfl))) hb3

/-! #### Contraction Lemmas for `TwoPrefixInv` -/

private theorem prefX_blocks1_descend {mX q dstar L p s : Nat} {X : PWord mX q}
    {c : Fin q}
    (hL : dstar + 1 + L ≤ mX)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar)
    (hp_pos : 0 < p) (hLp : dstar + 1 ≤ L - p)
    (hV : FullMatch1 (rectV (prefX X dstar L hL) dstar (by omega)) p)
    (hs_ge : p + dstar + 1 ≤ s) (hs_le : s ≤ L)
    (hb : Blocks1 (prefX X dstar L hL) c s) :
    Blocks1 (prefX X dstar (L - p) (by omega)) c (s - p) := by
  have hstar_1 : ∀ i : Fin (dstar + 1 + L), prefX X dstar L hL i = .star ↔ i.val = dstar := hstar
  rcases rect_blocks1_info (by omega) hstar_1 hb with ⟨_, _, _, hXc⟩
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j hj
    have hrel := hb.2.2.1 j (by omega)
    have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - p), by omega⟩ := by
      have hv := hV (j + (s - p) - dstar - 1) (by omega)
      dsimp [rectV, prefX] at hv
      have hidx1 : (⟨dstar + 1 + (j + (s - p) - dstar - 1), by omega⟩ : Fin mX) =
          ⟨j + (s - p), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (j + (s - p) - dstar - 1 + p), by omega⟩ : Fin mX) =
          ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2] at hv
      exact hv.symm
    dsimp [prefX] at hrel ⊢
    rw [← hV_eq]
    exact hrel
  · refine ⟨dstar, by omega, Or.inl ?_⟩
    have hdst : prefX X dstar (L - p) (by omega) ⟨dstar, by omega⟩ = .star :=
      (hstar ⟨dstar, by omega⟩).mpr rfl
    have hv := hV (s - 1 - p) (by omega)
    dsimp [rectV, prefX] at hv
    have hidx1 : (⟨dstar + 1 + (s - 1 - p), by omega⟩ : Fin mX) =
        ⟨dstar + (s - p), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + 1 + (s - 1 - p + p), by omega⟩ : Fin mX) =
        ⟨dstar + s, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hv
    have hXc' : X ⟨dstar + s, by omega⟩ = .col c := hXc
    exact ⟨hdst, hv.trans hXc'⟩

private theorem prefX_blocks1_restrict {mX q dstar L L' s : Nat} {X : PWord mX q}
    {c : Fin q}
    (hL : dstar + 1 + L ≤ mX)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar)
    (hL'_ge : dstar + 1 ≤ L') (hLL' : L' ≤ L) (hs : s ≤ L')
    (hb : Blocks1 (prefX X dstar L hL) c s) :
    Blocks1 (prefX X dstar L' (by omega)) c s := by
  have hstar_1 : ∀ i : Fin (dstar + 1 + L), prefX X dstar L hL i = .star ↔ i.val = dstar := hstar
  rcases rect_blocks1_info (by omega) hstar_1 hb with ⟨_, _, _, hXc⟩
  refine ⟨hb.1, by omega, fun j hj => hb.2.2.1 j (by omega), ⟨dstar, by omega, Or.inl ?_⟩⟩
  exact ⟨(hstar ⟨dstar, by omega⟩).mpr rfl, hXc⟩

private theorem fullMatch1_V_contract_sub {mX q dstar L p q0 : Nat} {X : PWord mX q}
    (hL : dstar + 1 + L ≤ mX) (hp_le : p ≤ L)
    (hVp : FullMatch1 (rectV (prefX X dstar L hL) dstar (by omega)) p)
    (hp_lt : p < q0) (_hq0_lt : q0 < L)
    (hVq : FullMatch1 (rectV (prefX X dstar L hL) dstar (by omega)) q0) :
    FullMatch1 (rectV (prefX X dstar (L - p) (by omega)) dstar (by omega)) (q0 - p) := by
  intro k hk
  dsimp [rectV, prefX]
  have h1 := hVq k (by omega)
  have h2 := hVp (k + (q0 - p)) (by omega)
  dsimp [rectV, prefX] at h1 h2
  have hidx1 : (⟨dstar + 1 + (k + (q0 - p) + p), by omega⟩ : Fin mX) =
      ⟨dstar + 1 + (k + q0), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx1] at h2
  rw [h1, ← h2]

private theorem fullMatch1_V_contract_add {mX q dstar L₁ L₂ p₂ q0 : Nat} {X : PWord mX q}
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) (hp2 : p₂ ≤ L₂)
    (hq0_min : L₁ - (L₂ - p₂) < q0)
    (hV₂ : FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂)
    (hV₁ : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q0) :
    FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) (q0 + p₂) := by
  intro k hk
  dsimp [rectV, prefX]
  have h1 := hV₂ k (by omega)
  have h2 := hV₁ (k + p₂) (by omega)
  dsimp [rectV, prefX] at h1 h2
  have hidx1 : (⟨dstar + 1 + (k + p₂ + q0), by omega⟩ : Fin mX) =
      ⟨dstar + 1 + (k + (q0 + p₂)), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, h2, hidx1]

private theorem two_prefix_reach_descend1_le {mX q dstar L₁ L₂ p₁ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hV₁ : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin₁ : ∀ r, 0 < r → r < L₁ → FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hL2_le' : L₂ ≤ L₁ - p₁)
    {k : Nat} (hr : ReachTwo X dstar L₁ L₂ hL₁ hL₂ k) :
    (if k < L₁ - p₁ then k else k - p₁) < L₁ - p₁ ∧
    ReachTwo X dstar (L₁ - p₁) L₂ (by omega) hL2_le' (if k < L₁ - p₁ then k else k - p₁) := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₁' := L₁ - p₁
  have hL1'_def : L₁' = L₁ - p₁ := rfl
  let V₁ := rectV (prefX X dstar L₁ hL₁) dstar (by omega)
  let V₁' := rectV (prefX X dstar L₁' (by omega)) dstar (by omega)
  have hπ_lt : ∀ {x}, x < L₁ - p₁ → (if x < L₁ - p₁ then x else x - p₁) = x := fun hx =>
    if_pos_om hx
  have hπ_ge : ∀ {x}, L₁ - p₁ ≤ x → (if x < L₁ - p₁ then x else x - p₁) = x - p₁ := fun hx =>
    if_neg_om (by omega)
  have hno_gap : ∀ x, L₁' ≤ x → x < p₁ → ¬ ReachTwo X dstar L₁ L₂ hL₁ hL₂ x := by
    intro x hge hlt hrx
    cases hrx with
    | shell _ _ hsh => omega
    | step1_fwd u q₀ _ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step1_bwd _ q₀ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step2_fwd u _ _ huq _ _ _ => omega
    | step2_bwd _ _ huq _ _ _ => omega
  have hV₁_res : ∀ {q0}, q0 < L₁ → FullMatch1 V₁ q0 → FullMatch1 V₁' q0 := fun {q0} _ hfq =>
    fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq
  induction hr with
  | shell a ha hsh =>
    by_cases ha' : a < L₁ - p₁
    · rw [hπ_lt ha']
      refine ⟨ha', ReachTwo.shell a ha' ?_⟩
      rcases hsh with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exfalso; omega
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · have ha_ge : L₁ - p₁ ≤ a := by omega
      have ha_p1 : p₁ ≤ a := by
        apply Classical.byContradiction; intro hlt
        exact hno_gap a ha_ge (by omega) (ReachTwo.shell a ha hsh)
      rw [hπ_ge ha_ge]
      refine ⟨by omega, ReachTwo.shell (a - p₁) (by omega) ?_⟩
      rcases hsh with h | h | ⟨h1, h2⟩
      · exfalso; omega
      · exact Or.inr (Or.inl (by omega))
      · exfalso; omega
  | step1_fwd a q₀ ha haq hq0 hfq hprev ih =>
    have hq0_ge := hmin₁ q₀ hq0 (by omega) hfq
    by_cases ha' : a < L₁ - p₁ <;> by_cases hb' : a + q₀ < L₁ - p₁
    · rw [hπ_lt ha'] at ih; rw [hπ_lt hb']
      exact ⟨hb', ReachTwo.step1_fwd a q₀ ha' hb' hq0 (hV₁_res (by omega) hfq) ih.2⟩
    · have hbp : p₁ ≤ a + q₀ := by
        apply Classical.byContradiction; intro hlt
        exact hno_gap (a + q₀) (by omega) (by omega) (ReachTwo.step1_fwd a q₀ ha haq hq0 hfq hprev)
      rw [hπ_lt ha'] at ih; rw [hπ_ge (by omega : L₁ - p₁ ≤ a + q₀)]
      refine ⟨by omega, ?_⟩
      by_cases hqp : q₀ = p₁
      · subst q₀; have heq : a + p₁ - p₁ = a := by omega
        rw [heq]; exact ih.2
      · have hgt : p₁ < q₀ := by omega
        have heq : a + (q₀ - p₁) = a + q₀ - p₁ := by omega
        rw [← heq]
        exact ReachTwo.step1_fwd a (q₀ - p₁) ha' (by omega) (by omega)
          (fullMatch1_V_contract_sub hL₁ (by omega) hV₁ hgt (by omega) hfq) ih.2
    · exfalso; omega
    · have ha_p1 : p₁ ≤ a := by
        apply Classical.byContradiction; intro hlt
        exact hno_gap a (by omega) (by omega) hprev
      rw [hπ_ge (by omega : L₁ - p₁ ≤ a)] at ih; rw [hπ_ge (by omega : L₁ - p₁ ≤ a + q₀)]
      have heq : a - p₁ + q₀ = a + q₀ - p₁ := by omega
      refine ⟨by omega, ?_⟩
      rw [← heq]
      exact ReachTwo.step1_fwd (a - p₁) q₀ (by omega) (by omega)
        hq0 (hV₁_res (by omega) hfq) ih.2
  | step1_bwd a q₀ haq hq0 hfq hprev ih =>
    have hq0_ge := hmin₁ q₀ hq0 (by omega) hfq
    by_cases ha' : a < L₁ - p₁ <;> by_cases hb' : a + q₀ < L₁ - p₁
    · rw [hπ_lt hb'] at ih; rw [hπ_lt ha']
      exact ⟨ha', ReachTwo.step1_bwd a q₀ hb' hq0 (hV₁_res (by omega) hfq) ih.2⟩
    · have hbp : p₁ ≤ a + q₀ := by
        apply Classical.byContradiction; intro hlt
        exact hno_gap (a + q₀) (by omega) (by omega) hprev
      rw [hπ_ge (by omega : L₁ - p₁ ≤ a + q₀)] at ih; rw [hπ_lt ha']
      refine ⟨ha', ?_⟩
      by_cases hqp : q₀ = p₁
      · subst q₀; have heq : a + p₁ - p₁ = a := by omega
        rw [← heq]; exact ih.2
      · have hgt : p₁ < q₀ := by omega
        have heq : a + (q₀ - p₁) = a + q₀ - p₁ := by omega
        exact ReachTwo.step1_bwd a (q₀ - p₁) (by omega) (by omega)
          (fullMatch1_V_contract_sub hL₁ (by omega) hV₁ hgt (by omega) hfq) (heq ▸ ih.2)
    · exfalso; omega
    · have ha_p1 : p₁ ≤ a := by
        apply Classical.byContradiction; intro hlt
        exact hno_gap a (by omega) (by omega) (ReachTwo.step1_bwd a q₀ haq hq0 hfq hprev)
      rw [hπ_ge (by omega : L₁ - p₁ ≤ a + q₀)] at ih; rw [hπ_ge (by omega : L₁ - p₁ ≤ a)]
      have heq : a - p₁ + q₀ = a + q₀ - p₁ := by omega
      exact ⟨by omega,
        ReachTwo.step1_bwd (a - p₁) q₀ (by omega) hq0 (hV₁_res (by omega) hfq) (heq ▸ ih.2)⟩
  | step2_fwd a q₀ ha haq hq0 hfq _ ih =>
    have ha' : a < L₁ - p₁ := by omega
    have hb' : a + q₀ < L₁ - p₁ := by omega
    rw [hπ_lt ha'] at ih; rw [hπ_lt hb']
    exact ⟨hb', ReachTwo.step2_fwd a q₀ ha haq hq0 hfq ih.2⟩
  | step2_bwd a q₀ haq hq0 hfq _ ih =>
    have ha' : a < L₁ - p₁ := by omega
    have hb' : a + q₀ < L₁ - p₁ := by omega
    rw [hπ_lt hb'] at ih; rw [hπ_lt ha']
    exact ⟨ha', ReachTwo.step2_bwd a q₀ haq hq0 hfq ih.2⟩

private theorem two_prefix_contract1_le {mX q dstar L₁ L₂ p₁ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hV₁ : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin₁ : ∀ r, 0 < r → r < L₁ → FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hno_short1' : ∀ q0, 1 ≤ q0 → q0 ≤ dstar →
      ¬ FullMatch1 (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) q0)
    (hL2_le' : L₂ ≤ L₁ - p₁)
    (hb0 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₀)
    (hb1 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₁)
    (hb2 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₂)
    (hb3 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₃) :
    TwoPrefixInv X dstar (L₁ - p₁) L₂ (by omega) hL2_le' c₀ c₁ c₂ c₃ ∧
    BlkTwo X dstar (L₁ - p₁) L₂ (by omega) hL2_le' hinv.hd1 hinv.hL2_ge c₀ ∧
    BlkTwo X dstar (L₁ - p₁) L₂ (by omega) hL2_le' hinv.hd1 hinv.hL2_ge c₁ ∧
    BlkTwo X dstar (L₁ - p₁) L₂ (by omega) hL2_le' hinv.hd1 hinv.hL2_ge c₂ ∧
    BlkTwo X dstar (L₁ - p₁) L₂ (by omega) hL2_le' hinv.hd1 hinv.hL2_ge c₃ := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₁' := L₁ - p₁
  have hL1'_def : L₁' = L₁ - p₁ := rfl
  have hstar1' : ∀ i : Fin (dstar + 1 + L₁'), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar := fun i =>
    hinv.hstar ⟨i.val, by omega⟩
  have hno_gap_reach : ∀ x, L₁' ≤ x → x < p₁ → ¬ ReachTwo X dstar L₁ L₂ hL₁ hL₂ x := by
    intro x hge hlt hrx
    cases hrx with
    | shell _ _ hsh => omega
    | step1_fwd u q₀ _ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step1_bwd _ q₀ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step2_fwd u _ _ huq _ _ _ => omega
    | step2_bwd _ _ huq _ _ _ => omega
  have hinv' : TwoPrefixInv X dstar L₁' L₂ (by omega) hL2_le' c₀ c₁ c₂ c₃ := by
    refine ⟨hd1, hL2_ge, hstar1', fun i => hinv.hnq ⟨i.val, by omega⟩, ?_⟩
    · intro k hk hc
      have hr := hinv.hreach k (by omega) hc
      have hpr := two_prefix_reach_descend1_le hinv hp1_ge hp1_le hV₁ hmin₁ hL2_le' hr
      have hk' : (if k < L₁ - p₁ then k else k - p₁) = k := if_pos_om hk
      exact hk' ▸ hpr.2
  have hdesc : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c →
      BlkTwo X dstar L₁' L₂ (by omega) hL2_le' hd1 hL2_ge c := by
    intro c hcmem hc
    rcases hc with ⟨s, hb1s⟩ | ⟨s, hs1, hs2, hb2s⟩ | ⟨q₁, hpos⟩
    · have hstar_1 : ∀ i : Fin (dstar + 1 + L₁), prefX X dstar L₁ hL₁ i = .star ↔ i.val = dstar := hinv.hstar
      rcases rect_blocks1_info (by omega) hstar_1 hb1s with ⟨hs_le, hVs, hds, hXc⟩
      have hs_ge_p1 : p₁ ≤ s := by
        by_cases hlt : s < L₁
        · exact hmin₁ s hb1s.1 hlt hVs
        · omega
      by_cases hsmall : s ≤ p₁ + dstar
      · by_cases hseq : s = p₁
        · subst s
          have hp1_le_L1' : p₁ ≤ L₁' := by
            apply Classical.byContradiction; intro hgt
            have hcol : X ⟨dstar + 1 + (p₁ - 1), by omega⟩ = .col c := by
              dsimp [prefX] at hXc
              rw [← hXc]
              exact congrArg X (Fin.ext (by dsimp; omega))
            have hreach_gap := hinv.hreach (p₁ - 1) (by omega) (by
              rw [hcol]
              rcases hcmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl)))
            exact hno_gap_reach (p₁ - 1) (by omega) (by omega) hreach_gap
          left
          exact ⟨p₁, prefX_blocks1_restrict hL₁ hinv.hstar (by omega) (by omega) hp1_le_L1' hb1s⟩
        · exfalso
          let V₁' := rectV (prefX X dstar L₁' (by omega)) dstar (by omega)
          have hsub : FullMatch1 V₁' (s - p₁) := fun k hk => by
            dsimp [V₁', rectV, prefX]
            have h1 := hVs k (by omega)
            have h2 := (hV₁ (k + (s - p₁)) (by omega)).symm
            dsimp [rectV, prefX] at h1 h2
            have hidx1 : (⟨dstar + 1 + (k + (s - p₁) + p₁), by omega⟩ : Fin mX) =
                ⟨dstar + 1 + (k + s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx1] at h2; rw [h1, ← h2]
          exact hno_short1' (s - p₁) (by omega) (by omega) hsub
      · left
        exact ⟨s - p₁, prefX_blocks1_descend hL₁ hinv.hstar (by omega) (by omega) hV₁ (by omega) (by omega) hb1s⟩
    · right; left; exact ⟨s, hs1, hs2, hb2s⟩
    · right; right; exact ⟨q₁, hpos⟩
  exact ⟨hinv', hdesc (Or.inl rfl) hb0, hdesc (Or.inr (Or.inl rfl)) hb1,
    hdesc (Or.inr (Or.inr (Or.inl rfl))) hb2, hdesc (Or.inr (Or.inr (Or.inr rfl))) hb3⟩

private theorem two_prefix_reach_descend1_gt {mX q dstar L₁ L₂ p₁ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hV₁ : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin₁ : ∀ r, 0 < r → r < L₁ → FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hL1'_lt : L₁ - p₁ < L₂)
    {k : Nat} (hr : ReachTwo X dstar L₁ L₂ hL₁ hL₂ k) :
    (if k < L₂ then k else k - p₁) < L₂ ∧
    ReachTwo X dstar L₂ (L₁ - p₁) (by omega) (by omega) (if k < L₂ then k else k - p₁) := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₁' := L₁ - p₁
  have hL1'_def : L₁' = L₁ - p₁ := rfl
  let V₁ := rectV (prefX X dstar L₁ hL₁) dstar (by omega)
  let V₂ := rectV (prefX X dstar L₂ (by omega)) dstar (by omega)
  let V₁' := rectV (prefX X dstar L₁' (by omega)) dstar (by omega)
  have hπ_lt : ∀ {x}, x < L₂ → (if x < L₂ then x else x - p₁) = x := fun hx =>
    if_pos_om hx
  have hπ_ge : ∀ {x}, L₂ ≤ x → (if x < L₂ then x else x - p₁) = x - p₁ := fun hx =>
    if_neg_om (by omega)
  have hno_gap : ∀ x, L₂ ≤ x → x < p₁ → ¬ ReachTwo X dstar L₁ L₂ hL₁ hL₂ x := by
    intro x hge hlt hrx
    cases hrx with
    | shell _ _ hsh => omega
    | step1_fwd u q₀ _ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step1_bwd _ q₀ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step2_fwd u _ _ huq _ _ _ => omega
    | step2_bwd _ _ huq _ _ _ => omega
  have hV₁_to_V2 : ∀ {q0}, FullMatch1 V₁ q0 → FullMatch1 V₂ q0 := fun {q0} hfq =>
    fullMatch1_rectV_prefX_mono (by omega) hL₁ hL₂ hfq
  have hV₁_to_V1' : ∀ {q0}, FullMatch1 V₁ q0 → FullMatch1 V₁' q0 := fun {q0} hfq =>
    fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq
  induction hr with
  | shell a ha hsh =>
    by_cases ha' : a < L₂
    · rw [hπ_lt ha']
      refine ⟨ha', ReachTwo.shell a ha' ?_⟩
      rcases hsh with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl h1)
    · have ha_ge : L₂ ≤ a := by omega
      have ha_p1 : p₁ ≤ a := Classical.byContradiction fun hlt =>
        hno_gap a ha_ge (by omega) (ReachTwo.shell a ha hsh)
      rw [hπ_ge ha_ge]
      refine ⟨by omega, ReachTwo.shell (a - p₁) (by omega) ?_⟩
      rcases hsh with h | h | ⟨h1, h2⟩
      · exfalso; omega
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exfalso; omega
  | step1_fwd a q₀ ha haq hq0 hfq hprev ih =>
    have hq0_ge := hmin₁ q₀ hq0 (by omega) hfq
    by_cases ha' : a < L₂ <;> by_cases hb' : a + q₀ < L₂
    · rw [hπ_lt ha'] at ih; rw [hπ_lt hb']
      exact ⟨hb', ReachTwo.step1_fwd a q₀ ha' hb' hq0 (hV₁_to_V2 hfq) ih.2⟩
    · have hbp : p₁ ≤ a + q₀ := Classical.byContradiction fun hlt =>
        hno_gap (a + q₀) (by omega) (by omega) (ReachTwo.step1_fwd a q₀ ha haq hq0 hfq hprev)
      rw [hπ_lt ha'] at ih; rw [hπ_ge (by omega : L₂ ≤ a + q₀)]
      refine ⟨by omega, ?_⟩
      by_cases hqp : q₀ = p₁
      · subst q₀; have heq : a + p₁ - p₁ = a := by omega
        rw [heq]; exact ih.2
      · have hgt : p₁ < q₀ := by omega
        have heq : a + (q₀ - p₁) = a + q₀ - p₁ := by omega
        rw [← heq]
        exact ReachTwo.step2_fwd a (q₀ - p₁) (by omega) (by omega)
          (by omega) (fullMatch1_V_contract_sub hL₁ (by omega) hV₁ hgt (by omega) hfq) ih.2
    · exfalso; omega
    · have ha_p1 : p₁ ≤ a := Classical.byContradiction fun hlt =>
        hno_gap a (by omega) (by omega) hprev
      rw [hπ_ge (by omega : L₂ ≤ a)] at ih; rw [hπ_ge (by omega : L₂ ≤ a + q₀)]
      have heq : a - p₁ + q₀ = a + q₀ - p₁ := by omega
      refine ⟨by omega, ?_⟩
      rw [← heq]
      exact ReachTwo.step2_fwd (a - p₁) q₀ (by omega) (by omega)
        hq0 (hV₁_to_V1' hfq) ih.2
  | step1_bwd a q₀ haq hq0 hfq hprev ih =>
    have hq0_ge := hmin₁ q₀ hq0 (by omega) hfq
    by_cases ha' : a < L₂ <;> by_cases hb' : a + q₀ < L₂
    · rw [hπ_lt hb'] at ih; rw [hπ_lt ha']
      exact ⟨ha', ReachTwo.step1_bwd a q₀ hb' hq0 (hV₁_to_V2 hfq) ih.2⟩
    · have hbp : p₁ ≤ a + q₀ := Classical.byContradiction fun hlt =>
        hno_gap (a + q₀) (by omega) (by omega) hprev
      rw [hπ_ge (by omega : L₂ ≤ a + q₀)] at ih; rw [hπ_lt ha']
      refine ⟨ha', ?_⟩
      by_cases hqp : q₀ = p₁
      · subst q₀; have heq : a + p₁ - p₁ = a := by omega
        rw [← heq]; exact ih.2
      · have hgt : p₁ < q₀ := by omega
        have heq : a + (q₀ - p₁) = a + q₀ - p₁ := by omega
        exact ReachTwo.step2_bwd a (q₀ - p₁) (by omega) (by omega)
          (fullMatch1_V_contract_sub hL₁ (by omega) hV₁ hgt (by omega) hfq) (heq ▸ ih.2)
    · exfalso; omega
    · have ha_p1 : p₁ ≤ a := Classical.byContradiction fun hlt =>
        hno_gap a (by omega) (by omega) (ReachTwo.step1_bwd a q₀ haq hq0 hfq hprev)
      rw [hπ_ge (by omega : L₂ ≤ a + q₀)] at ih; rw [hπ_ge (by omega : L₂ ≤ a)]
      have heq : a - p₁ + q₀ = a + q₀ - p₁ := by omega
      exact ⟨by omega,
        ReachTwo.step2_bwd (a - p₁) q₀ (by omega) hq0 (hV₁_to_V1' hfq) (heq ▸ ih.2)⟩
  | step2_fwd a q₀ ha haq hq0 hfq _ ih =>
    rw [hπ_lt ha] at ih; rw [hπ_lt haq]
    exact ⟨haq, ReachTwo.step1_fwd a q₀ ha haq hq0 hfq ih.2⟩
  | step2_bwd a q₀ haq hq0 hfq _ ih =>
    rw [hπ_lt haq] at ih; rw [hπ_lt (by omega : a < L₂)]
    exact ⟨by omega, ReachTwo.step1_bwd a q₀ haq hq0 hfq ih.2⟩

private theorem two_prefix_contract1_gt {mX q dstar L₁ L₂ p₁ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hV₁ : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin₁ : ∀ r, 0 < r → r < L₁ → FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hno_short1' : ∀ q0, 1 ≤ q0 → q0 ≤ dstar →
      ¬ FullMatch1 (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) q0)
    (hL1'_lt : L₁ - p₁ < L₂)
    (hb0 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₀)
    (hb1 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₁)
    (hb2 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₂)
    (hb3 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₃) :
    TwoPrefixInv X dstar L₂ (L₁ - p₁) (by omega) (by omega) c₀ c₁ c₂ c₃ ∧
    BlkTwo X dstar L₂ (L₁ - p₁) (by omega) (by omega) hinv.hd1 (by omega) c₀ ∧
    BlkTwo X dstar L₂ (L₁ - p₁) (by omega) (by omega) hinv.hd1 (by omega) c₁ ∧
    BlkTwo X dstar L₂ (L₁ - p₁) (by omega) (by omega) hinv.hd1 (by omega) c₂ ∧
    BlkTwo X dstar L₂ (L₁ - p₁) (by omega) (by omega) hinv.hd1 (by omega) c₃ := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₁' := L₁ - p₁
  have hL1'_def : L₁' = L₁ - p₁ := rfl
  have hL1'_ge : dstar + 1 ≤ L₁' := by omega
  have hno_gap_reach : ∀ x, L₂ ≤ x → x < p₁ → ¬ ReachTwo X dstar L₁ L₂ hL₁ hL₂ x := by
    intro x hge hlt hrx
    cases hrx with
    | shell _ _ hsh => omega
    | step1_fwd u q₀ _ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step1_bwd _ q₀ huq hq0 hfq _ => have := hmin₁ q₀ hq0 (by omega) hfq; omega
    | step2_fwd _ _ _ huq _ _ _ => omega
    | step2_bwd _ _ huq _ _ _ => omega
  have hinv' : TwoPrefixInv X dstar L₂ L₁' (by omega) (by omega) c₀ c₁ c₂ c₃ := by
    refine ⟨hd1, hL1'_ge, fun i => hinv.hstar ⟨i.val, by omega⟩, fun i => hinv.hnq ⟨i.val, by omega⟩, ?_⟩
    · intro k hk hc
      have hr := hinv.hreach k (by omega) hc
      have hpr := two_prefix_reach_descend1_gt hinv hp1_ge hp1_le hV₁ hmin₁ hL1'_lt hr
      have hk' : (if k < L₂ then k else k - p₁) = k := if_pos_om hk
      exact hk' ▸ hpr.2
  have hdesc : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c →
      BlkTwo X dstar L₂ L₁' (by omega) (by omega) hd1 hL1'_ge c := by
    intro c hcmem hc
    rcases hc with ⟨s, hb1s⟩ | ⟨s, hs1, hs2, hb2s⟩ | ⟨q₁, hpos⟩
    · have hstar_1 : ∀ i : Fin (dstar + 1 + L₁), prefX X dstar L₁ hL₁ i = .star ↔ i.val = dstar := hinv.hstar
      rcases rect_blocks1_info (by omega) hstar_1 hb1s with ⟨hs_le, hVs, hds, hXc⟩
      have hs_ge_p1 : p₁ ≤ s := by
        by_cases hlt : s < L₁
        · exact hmin₁ s hb1s.1 hlt hVs
        · omega
      by_cases hsmall : s ≤ p₁ + dstar
      · by_cases hseq : s = p₁
        · subst s
          have hp1_le_L2 : p₁ ≤ L₂ := by
            apply Classical.byContradiction; intro hgt
            have hcol : X ⟨dstar + 1 + (p₁ - 1), by omega⟩ = .col c := by
              dsimp [prefX] at hXc
              rw [← hXc]
              exact congrArg X (Fin.ext (by dsimp; omega))
            have hreach_gap := hinv.hreach (p₁ - 1) (by omega) (by
              rw [hcol]
              rcases hcmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl)))
            exact hno_gap_reach (p₁ - 1) (by omega) (by omega) hreach_gap
          left
          exact ⟨p₁, prefX_blocks1_restrict hL₁ hinv.hstar hL2_ge hL₂ hp1_le_L2 hb1s⟩
        · exfalso
          let V₁' := rectV (prefX X dstar L₁' (by omega)) dstar (by omega)
          have hsub : FullMatch1 V₁' (s - p₁) := fun k hk => by
            dsimp [V₁', rectV, prefX]
            have h1 := hVs k (by omega)
            have h2 := (hV₁ (k + (s - p₁)) (by omega)).symm
            dsimp [rectV, prefX] at h1 h2
            have hidx1 : (⟨dstar + 1 + (k + (s - p₁) + p₁), by omega⟩ : Fin mX) =
                ⟨dstar + 1 + (k + s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx1] at h2; rw [h1, ← h2]
          exact hno_short1' (s - p₁) (by omega) (by omega) hsub
      · right; left
        exact ⟨s - p₁, by omega, by omega,
          prefX_blocks1_descend hL₁ hinv.hstar (by omega) hL1'_ge hV₁ (by omega) (by omega) hb1s⟩
    · left; exact ⟨s, hb2s⟩
    · exfalso
      have hfm1' : FullMatch1 (rectV (prefX X dstar L₁' (by omega)) dstar (by omega)) q₁ := fun k hk => by
        dsimp [rectV, prefX]
        have h := hpos.hVfm k (by omega)
        have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact h
      exact hno_short1' q₁ hpos.hq1_1 hpos.hq1_d hfm1'
  exact ⟨hinv', hdesc (Or.inl rfl) hb0, hdesc (Or.inr (Or.inl rfl)) hb1,
    hdesc (Or.inr (Or.inr (Or.inl rfl))) hb2, hdesc (Or.inr (Or.inr (Or.inr rfl))) hb3⟩

private theorem two_prefix_contract1 {mX q dstar L₁ L₂ p₁ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hV₁ : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin₁ : ∀ r, 0 < r → r < L₁ → FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hno_short1' : ∀ q0, 1 ≤ q0 → q0 ≤ dstar →
      ¬ FullMatch1 (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) q0)
    (hb0 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₀)
    (hb1 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₁)
    (hb2 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₂)
    (hb3 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₃) :
    ∃ (L₁n L₂n : Nat) (hL₁n : dstar + 1 + L₁n ≤ mX) (hL₂n : L₂n ≤ L₁n)
      (hL2n_ge : dstar + 1 ≤ L₂n),
      L₁n + L₂n < L₁ + L₂ ∧
      TwoPrefixInv X dstar L₁n L₂n hL₁n hL₂n c₀ c₁ c₂ c₃ ∧
      BlkTwo X dstar L₁n L₂n hL₁n hL₂n hinv.hd1 hL2n_ge c₀ ∧
      BlkTwo X dstar L₁n L₂n hL₁n hL₂n hinv.hd1 hL2n_ge c₁ ∧
      BlkTwo X dstar L₁n L₂n hL₁n hL₂n hinv.hd1 hL2n_ge c₂ ∧
      BlkTwo X dstar L₁n L₂n hL₁n hL₂n hinv.hd1 hL2n_ge c₃ := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  by_cases hle : L₂ ≤ L₁ - p₁
  · rcases two_prefix_contract1_le hinv hp1_ge hp1_le hV₁ hmin₁ hno_short1' hle hb0 hb1 hb2 hb3 with
      ⟨hinv', h0, h1, h2, h3⟩
    exact ⟨L₁ - p₁, L₂, by omega, hle, hL2_ge, by omega, hinv', h0, h1, h2, h3⟩
  · have hlt : L₁ - p₁ < L₂ := by omega
    rcases two_prefix_contract1_gt hinv hp1_ge hp1_le hV₁ hmin₁ hno_short1' hlt hb0 hb1 hb2 hb3 with
      ⟨hinv', h0, h1, h2, h3⟩
    exact ⟨L₂, L₁ - p₁, by omega, by omega, by omega, by omega, hinv', h0, h1, h2, h3⟩

/-! #### Contraction 2: Contract `L₂ → L₂' = L₂ - p₂` (when `L₂ < L₁`) -/

private theorem two_prefix_reach_descend2 {mX q dstar L₁ L₂ p₂ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hL2_lt : L₂ < L₁)
    (hp2_ge : dstar + 1 ≤ p₂) (hp2_le : p₂ ≤ L₂ - dstar - 1)
    (hV₂ : FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂)
    (hmin₂ : ∀ r, 0 < r → r < L₂ → FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) r → p₂ ≤ r)
    (hstep1_min : ∀ q0, 0 < q0 → q0 < L₁ →
      FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q0 → L₁ - (L₂ - p₂) < q0)
    {k : Nat} (hr : ReachTwo X dstar L₁ L₂ hL₁ hL₂ k) :
    (if k < L₂ - p₂ then k else if k < L₂ then k - p₂ else k) < L₁ ∧
    ReachTwo X dstar L₁ (L₂ - p₂) hL₁ (by omega)
      (if k < L₂ - p₂ then k else if k < L₂ then k - p₂ else k) := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₂' := L₂ - p₂
  have hL2'_def : L₂' = L₂ - p₂ := rfl
  let V₁ := rectV (prefX X dstar L₁ hL₁) dstar (by omega)
  let V₂ := rectV (prefX X dstar L₂ (by omega)) dstar (by omega)
  let V₂' := rectV (prefX X dstar L₂' (by omega)) dstar (by omega)
  have hπ_lo : ∀ {x}, x < L₂ - p₂ → (if x < L₂ - p₂ then x else if x < L₂ then x - p₂ else x) = x := fun hx =>
    if_pos_om hx
  have hπ_mid : ∀ {x}, L₂ - p₂ ≤ x → x < L₂ →
      (if x < L₂ - p₂ then x else if x < L₂ then x - p₂ else x) = x - p₂ := fun {x} h1 h2 => by
    rw [if_neg_om (by omega : ¬ x < L₂ - p₂), if_pos_om h2]
  have hπ_hi : ∀ {x}, L₂ ≤ x →
      (if x < L₂ - p₂ then x else if x < L₂ then x - p₂ else x) = x := fun {x} hx => by
    rw [if_neg_om (by omega : ¬ x < L₂ - p₂), if_neg_om (by omega : ¬ x < L₂)]
  have hno_gap : ∀ x, L₂' ≤ x → x < p₂ → ¬ ReachTwo X dstar L₁ L₂ hL₁ hL₂ x := by
    intro x hge hlt hrx
    cases hrx with
    | shell _ _ hsh => omega
    | step1_fwd u q₀ _ huq hq0 hfq _ => have := hstep1_min q₀ hq0 (by omega) hfq; omega
    | step1_bwd _ q₀ huq hq0 hfq _ => have := hstep1_min q₀ hq0 (by omega) hfq; omega
    | step2_fwd u q₀ _ huq hq0 hfq _ => have := hmin₂ q₀ hq0 (by omega) hfq; omega
    | step2_bwd _ q₀ huq hq0 hfq _ => have := hmin₂ q₀ hq0 (by omega) hfq; omega
  have hV₂_res : ∀ {q0}, FullMatch1 V₂ q0 → FullMatch1 V₂' q0 := fun {q0} hfq =>
    fullMatch1_rectV_prefX_mono (by omega) (by omega) (by omega) hfq
  have hV₁_to_V2' : ∀ {q0}, FullMatch1 V₁ q0 → FullMatch1 V₂' q0 := fun {q0} hfq =>
    fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq
  have hV₁_sub_V2' : ∀ {q0}, L₁ - L₂' < q0 → q0 < L₁ → FullMatch1 V₁ q0 → FullMatch1 V₂' (q0 - p₂) := by
    intro q0 hqmin hqlt hfq r hr
    dsimp [V₂', rectV, prefX]
    have h1 := hfq r (by omega)
    have h2 := (hV₂ (r + (q0 - p₂)) (by omega)).symm
    dsimp [V₁, V₂, rectV, prefX] at h1 h2
    have hidx1 : (⟨dstar + 1 + (r + (q0 - p₂) + p₂), by omega⟩ : Fin mX) =
        ⟨dstar + 1 + (r + q0), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h2
    rw [h1, ← h2]
  induction hr with
  | shell a ha hsh =>
    by_cases ha1 : a < L₂ - p₂
    · rw [hπ_lo ha1]
      refine ⟨ha, ReachTwo.shell a ha ?_⟩
      rcases hsh with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; omega
    · by_cases ha2 : a < L₂
      · have hap : p₂ ≤ a := Classical.byContradiction fun hlt =>
          hno_gap a (by omega) (by omega) (ReachTwo.shell a ha hsh)
        rw [hπ_mid (by omega) ha2]
        refine ⟨by omega, ReachTwo.shell (a - p₂) (by omega) ?_⟩
        rcases hsh with h | h | ⟨h1, h2⟩
        · exfalso; omega
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · rw [hπ_hi (by omega)]
        refine ⟨ha, ReachTwo.shell a ha ?_⟩
        rcases hsh with h | h | ⟨h1, h2⟩
        · exfalso; omega
        · exact Or.inr (Or.inl h)
        · exfalso; omega
  | step1_fwd a q₀ ha haq hq0 hfq hprev ih =>
    have hq_min := hstep1_min q₀ hq0 (by omega) hfq
    by_cases ha1 : a < L₂ - p₂
    · rw [hπ_lo ha1] at ih
      by_cases hb1 : a + q₀ < L₂ - p₂
      · rw [hπ_lo hb1]
        exact ⟨haq, ReachTwo.step1_fwd a q₀ ha haq hq0 hfq ih.2⟩
      · by_cases hb2 : a + q₀ < L₂
        · have hbp : p₂ ≤ a + q₀ := Classical.byContradiction fun hlt =>
            hno_gap (a + q₀) (by omega) (by omega) (ReachTwo.step1_fwd a q₀ ha haq hq0 hfq hprev)
          rw [hπ_mid (by omega) hb2]
          have heq : a + (q₀ - p₂) = a + q₀ - p₂ := by omega
          refine ⟨by omega, ?_⟩
          rw [← heq]
          exact ReachTwo.step2_fwd a (q₀ - p₂) ha1 (by omega) (by omega)
            (hV₁_sub_V2' hq_min (by omega) hfq) ih.2
        · rw [hπ_hi (by omega)]
          exact ⟨haq, ReachTwo.step1_fwd a q₀ ha haq hq0 hfq ih.2⟩
    · by_cases ha2 : a < L₂
      · have hap : p₂ ≤ a := Classical.byContradiction fun hlt =>
          hno_gap a (by omega) (by omega) hprev
        rw [hπ_mid (by omega) ha2] at ih
        by_cases hb2 : a + q₀ < L₂
        · rw [hπ_mid (by omega) hb2]
          have heq : a - p₂ + q₀ = a + q₀ - p₂ := by omega
          refine ⟨by omega, ?_⟩
          rw [← heq]
          exact ReachTwo.step2_fwd (a - p₂) q₀ (by omega) (by omega)
            hq0 (hV₁_to_V2' hfq) ih.2
        · rw [hπ_hi (by omega)]
          have heq : a - p₂ + (q₀ + p₂) = a + q₀ := by omega
          refine ⟨haq, ?_⟩
          rw [← heq]
          exact ReachTwo.step1_fwd (a - p₂) (q₀ + p₂) (by omega) (by rw [heq]; exact haq)
            (by omega) (fullMatch1_V_contract_add hL₁ hL₂ (by omega) hq_min hV₂ hfq) ih.2
      · have hb_ge : L₂ ≤ a + q₀ := by omega
        rw [hπ_hi (by omega)] at ih; rw [hπ_hi hb_ge]
        exact ⟨haq, ReachTwo.step1_fwd a q₀ ha haq hq0 hfq ih.2⟩
  | step1_bwd a q₀ haq hq0 hfq hprev ih =>
    have hq_min := hstep1_min q₀ hq0 (by omega) hfq
    by_cases hb1 : a + q₀ < L₂ - p₂
    · have ha1 : a < L₂ - p₂ := by omega
      rw [hπ_lo hb1] at ih; rw [hπ_lo ha1]
      exact ⟨by omega, ReachTwo.step1_bwd a q₀ haq hq0 hfq ih.2⟩
    · by_cases hb2 : a + q₀ < L₂
      · have hbp : p₂ ≤ a + q₀ := Classical.byContradiction fun hlt =>
          hno_gap (a + q₀) (by omega) (by omega) hprev
        rw [hπ_mid (by omega) hb2] at ih
        by_cases ha1 : a < L₂ - p₂
        · rw [hπ_lo ha1]
          have heq : a + (q₀ - p₂) = a + q₀ - p₂ := by omega
          exact ⟨by omega, ReachTwo.step2_bwd a (q₀ - p₂) (by omega) (by omega)
            (hV₁_sub_V2' hq_min (by omega) hfq) (heq ▸ ih.2)⟩
        · have ha2 : a < L₂ := by omega
          have hap : p₂ ≤ a := Classical.byContradiction fun hlt =>
            hno_gap a (by omega) (by omega) (ReachTwo.step1_bwd a q₀ haq hq0 hfq hprev)
          rw [hπ_mid (by omega) ha2]
          have heq : a - p₂ + q₀ = a + q₀ - p₂ := by omega
          exact ⟨by omega,
            ReachTwo.step2_bwd (a - p₂) q₀ (by omega) hq0 (hV₁_to_V2' hfq) (heq ▸ ih.2)⟩
      · rw [hπ_hi (by omega)] at ih
        by_cases ha1 : a < L₂ - p₂
        · rw [hπ_lo ha1]
          exact ⟨by omega, ReachTwo.step1_bwd a q₀ haq hq0 hfq ih.2⟩
        · by_cases ha2 : a < L₂
          · have hap : p₂ ≤ a := Classical.byContradiction fun hlt =>
              hno_gap a (by omega) (by omega) (ReachTwo.step1_bwd a q₀ haq hq0 hfq hprev)
            rw [hπ_mid (by omega) ha2]
            have heq : a - p₂ + (q₀ + p₂) = a + q₀ := by omega
            exact ⟨by omega,
              ReachTwo.step1_bwd (a - p₂) (q₀ + p₂) (by rw [heq]; exact haq) (by omega)
                (fullMatch1_V_contract_add hL₁ hL₂ (by omega) hq_min hV₂ hfq) (heq ▸ ih.2)⟩
          · rw [hπ_hi (by omega)]
            exact ⟨by omega, ReachTwo.step1_bwd a q₀ haq hq0 hfq ih.2⟩
  | step2_fwd a q₀ ha haq hq0 hfq hprev ih =>
    have hq0_ge := hmin₂ q₀ hq0 (by omega) hfq
    by_cases ha1 : a < L₂ - p₂ <;> by_cases hb1 : a + q₀ < L₂ - p₂
    · rw [hπ_lo ha1] at ih; rw [hπ_lo hb1]
      exact ⟨by omega, ReachTwo.step2_fwd a q₀ ha1 hb1 hq0 (hV₂_res hfq) ih.2⟩
    · have hbp : p₂ ≤ a + q₀ := Classical.byContradiction fun hlt =>
        hno_gap (a + q₀) (by omega) (by omega) (ReachTwo.step2_fwd a q₀ ha haq hq0 hfq hprev)
      rw [hπ_lo ha1] at ih; rw [hπ_mid (by omega) haq]
      refine ⟨by omega, ?_⟩
      by_cases hqp : q₀ = p₂
      · subst q₀; have heq : a + p₂ - p₂ = a := by omega
        rw [heq]; exact ih.2
      · have hgt : p₂ < q₀ := by omega
        have heq : a + (q₀ - p₂) = a + q₀ - p₂ := by omega
        rw [← heq]
        exact ReachTwo.step2_fwd a (q₀ - p₂) ha1 (by omega) (by omega)
          (fullMatch1_V_contract_sub (by omega) (by omega) hV₂ hgt (by omega) hfq) ih.2
    · exfalso; omega
    · have hap : p₂ ≤ a := Classical.byContradiction fun hlt =>
        hno_gap a (by omega) (by omega) hprev
      rw [hπ_mid (by omega) ha] at ih; rw [hπ_mid (by omega) haq]
      have heq : a - p₂ + q₀ = a + q₀ - p₂ := by omega
      refine ⟨by omega, ?_⟩
      rw [← heq]
      exact ReachTwo.step2_fwd (a - p₂) q₀ (by omega) (by omega)
        hq0 (hV₂_res hfq) ih.2
  | step2_bwd a q₀ haq hq0 hfq hprev ih =>
    have hq0_ge := hmin₂ q₀ hq0 (by omega) hfq
    by_cases ha1 : a < L₂ - p₂ <;> by_cases hb1 : a + q₀ < L₂ - p₂
    · rw [hπ_lo hb1] at ih; rw [hπ_lo ha1]
      exact ⟨by omega, ReachTwo.step2_bwd a q₀ hb1 hq0 (hV₂_res hfq) ih.2⟩
    · have hbp : p₂ ≤ a + q₀ := Classical.byContradiction fun hlt =>
        hno_gap (a + q₀) (by omega) (by omega) hprev
      rw [hπ_mid (by omega) haq] at ih; rw [hπ_lo ha1]
      refine ⟨by omega, ?_⟩
      by_cases hqp : q₀ = p₂
      · subst q₀; have heq : a + p₂ - p₂ = a := by omega
        rw [← heq]; exact ih.2
      · have hgt : p₂ < q₀ := by omega
        have heq : a + (q₀ - p₂) = a + q₀ - p₂ := by omega
        exact ReachTwo.step2_bwd a (q₀ - p₂) (by omega) (by omega)
          (fullMatch1_V_contract_sub (by omega) (by omega) hV₂ hgt (by omega) hfq) (heq ▸ ih.2)
    · exfalso; omega
    · have hap : p₂ ≤ a := Classical.byContradiction fun hlt =>
        hno_gap a (by omega) (by omega) (ReachTwo.step2_bwd a q₀ haq hq0 hfq hprev)
      rw [hπ_mid (by omega) haq] at ih; rw [hπ_mid (by omega) (by omega : a < L₂)]
      have heq : a - p₂ + q₀ = a + q₀ - p₂ := by omega
      exact ⟨by omega,
        ReachTwo.step2_bwd (a - p₂) q₀ (by omega) hq0 (hV₂_res hfq) (heq ▸ ih.2)⟩

private theorem two_prefix_contract2 {mX q dstar L₁ L₂ p₂ : Nat} {X : PWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hL2_lt : L₂ < L₁)
    (hp2_ge : dstar + 1 ≤ p₂) (hp2_le : p₂ ≤ L₂ - dstar - 1)
    (hV₂ : FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂)
    (hmin₂ : ∀ r, 0 < r → r < L₂ → FullMatch1 (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) r → p₂ ≤ r)
    (hno_short2' : ∀ q0, 1 ≤ q0 → q0 ≤ dstar →
      ¬ FullMatch1 (rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)) q0)
    (hstep1_min : ∀ q0, 0 < q0 → q0 < L₁ →
      FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q0 → L₁ - (L₂ - p₂) < q0)
    (hb0 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₀)
    (hb1 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₁)
    (hb2 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₂)
    (hb3 : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₃) :
    ∃ (L₂n : Nat) (hL₂n : L₂n ≤ L₁) (hL2n_ge : dstar + 1 ≤ L₂n),
      L₁ + L₂n < L₁ + L₂ ∧
      TwoPrefixInv2 X dstar L₁ L₂n hL₁ hL₂n c₀ c₁ c₂ c₃ ∧
      BlkTwo X dstar L₁ L₂n hL₁ hL₂n hinv.hd1 hL2n_ge c₀ ∧
      BlkTwo X dstar L₁ L₂n hL₁ hL₂n hinv.hd1 hL2n_ge c₁ ∧
      BlkTwo X dstar L₁ L₂n hL₁ hL₂n hinv.hd1 hL2n_ge c₂ ∧
      BlkTwo X dstar L₁ L₂n hL₁ hL₂n hinv.hd1 hL2n_ge c₃ := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₂' := L₂ - p₂
  have hL2'_ge : dstar + 1 ≤ L₂' := by dsimp [L₂']; omega
  have hno_gap_reach : ∀ x, L₂' ≤ x → x < p₂ → ¬ ReachTwo X dstar L₁ L₂ hL₁ hL₂ x := by
    intro x hge hlt hrx
    cases hrx with
    | shell _ _ hsh => dsimp [L₂'] at *; omega
    | step1_fwd u q₀ _ huq hq0 hfq _ => have := hstep1_min q₀ hq0 (by omega) hfq; dsimp [L₂'] at *; omega
    | step1_bwd _ q₀ huq hq0 hfq _ => have := hstep1_min q₀ hq0 (by omega) hfq; dsimp [L₂'] at *; omega
    | step2_fwd u q₀ _ huq hq0 hfq _ => have := hmin₂ q₀ hq0 (by omega) hfq; dsimp [L₂'] at *; omega
    | step2_bwd _ q₀ huq hq0 hfq _ => have := hmin₂ q₀ hq0 (by omega) hfq; omega
  have hinv' : TwoPrefixInv2 X dstar L₁ L₂' hL₁ (by omega) c₀ c₁ c₂ c₃ := by
    refine ⟨hd1, hL2'_ge, hinv.hstar, hinv.hnq, ?_⟩
    · intro k hk hc
      have hpr := two_prefix_reach_descend2 hinv hL2_lt hp2_ge hp2_le hV₂ hmin₂ hstep1_min
        (hinv.hreach2 k (by dsimp [L₂'] at *; omega) hc)
      have hk' : (if k < L₂ - p₂ then k else if k < L₂ then k - p₂ else k) = k :=
        if_pos_om (by dsimp [L₂'] at *; omega)
      exact hk' ▸ hpr.2
  have hdesc : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c →
      BlkTwo X dstar L₁ L₂' hL₁ (by omega) hd1 hL2'_ge c := by
    intro c hcmem hc
    rcases hc with ⟨s, hb1s⟩ | ⟨s, hs1, hs2, hb2s⟩ | ⟨q₁, hpos⟩
    · left; exact ⟨s, hb1s⟩
    · have hstar_2 : ∀ i : Fin (dstar + 1 + L₂), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar := fun i =>
        hinv.hstar ⟨i.val, by omega⟩
      rcases rect_blocks1_info (by omega) hstar_2 hb2s with ⟨hs_le, hVs, _, hXc⟩
      have hs_ge_p2 : p₂ ≤ s := by
        by_cases hlt : s < L₂
        · exact hmin₂ s hb2s.1 hlt hVs
        · omega
      by_cases hsmall : s ≤ p₂ + dstar
      · by_cases hseq : s = p₂
        · subst s
          have hp2_le_L2' : p₂ ≤ L₂' := by
            apply Classical.byContradiction; intro hgt
            have hcol : X ⟨dstar + 1 + (p₂ - 1), by omega⟩ = .col c := by
              dsimp [prefX] at hXc
              rw [← hXc]; exact congrArg X (Fin.ext (by dsimp; omega))
            have hreach_gap := hinv.hreach2 (p₂ - 1) (by omega) (by
              rw [hcol]
              rcases hcmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl)))
            exact hno_gap_reach (p₂ - 1) (by omega) (by omega) hreach_gap
          right; left
          exact ⟨p₂, hs1, hp2_le_L2', prefX_blocks1_restrict (by omega) hstar_2 hL2'_ge (by dsimp [L₂']; omega) hp2_le_L2' hb2s⟩
        · exfalso
          let V₂' := rectV (prefX X dstar L₂' (by omega)) dstar (by omega)
          have hsub : FullMatch1 V₂' (s - p₂) := fun k hk => by
            dsimp [V₂', rectV, prefX]
            have h1 := hVs k (by dsimp [L₂'] at *; omega)
            have h2 := (hV₂ (k + (s - p₂)) (by dsimp [L₂'] at *; omega)).symm
            dsimp [rectV, prefX] at h1 h2
            have hidx1 : (⟨dstar + 1 + (k + (s - p₂) + p₂), by omega⟩ : Fin mX) =
                ⟨dstar + 1 + (k + s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx1] at h2; rw [h1, ← h2]
          exact hno_short2' (s - p₂) (by omega) (by omega) hsub
      · right; left
        exact ⟨s - p₂, by omega, by dsimp [L₂']; omega,
          prefX_blocks1_descend (by omega) hstar_2 (by omega) hL2'_ge hV₂ (by omega) (by omega) hb2s⟩
    · exfalso
      have hfm2' : FullMatch1 (rectV (prefX X dstar L₂' (by omega)) dstar (by omega)) q₁ := fun k hk => by
        dsimp [rectV, prefX]
        have h := hpos.hVfm k (by dsimp [L₂'] at *; omega)
        have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact h
      exact hno_short2' q₁ hpos.hq1_1 hpos.hq1_d hfm2'
  exact ⟨L₂', by omega, hL2'_ge, by dsimp [L₂']; omega, hinv',
    hdesc (Or.inl rfl) hb0, hdesc (Or.inr (Or.inl rfl)) hb1,
    hdesc (Or.inr (Or.inr (Or.inl rfl))) hb2, hdesc (Or.inr (Or.inr (Or.inr rfl))) hb3⟩

/-! #### Colour-Counting Helpers and Main Induction (`two_prefix_at_most_three`) -/

private theorem closeXPair_to_pref {mX q dstar L t : Nat} {X : PWord mX q}
    {ca cb : Fin q} (hL : dstar + 1 + L ≤ mX) (hd1 : dstar + 1 ≤ L)
    (hp : CloseXPair X dstar t ca cb) :
    CloseXPair (prefX X dstar L hL) dstar t ca cb :=
  ⟨hp.hp1, hp.hpd, by omega, fun x hx => hp.hU x hx, hp.hca, fun k hk => hp.hUV k hk, hp.hcb⟩

private theorem pseudoXYPos_to_pref {mX q dstar L₂ L : Nat} {X : PWord mX q}
    {c : Fin q} {q₁ : Nat}
    (hL : dstar + 1 + L ≤ mX) (hLL : L₂ ≤ L)
    (hp : PseudoXYPos X L₂ dstar c q₁) :
    PseudoXYPos (prefX X dstar L hL) L₂ dstar c q₁ :=
  ⟨hp.hq1_1, hp.hq1_d, hp.hL2, by omega, hp.hVc, hp.hVfm, hp.hUV⟩

private theorem two_prefix_window_blocks1_le2 {mX q dstar L s_lo s_hi : Nat} {X : PWord mX q}
    (hL : dstar + 1 + L ≤ mX) (hm : 2 * dstar + 2 ≤ dstar + 1 + L)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar)
    (hlo_ge : dstar + 1 ≤ s_lo) (hhi_le : s_hi ≤ L) (hdiff : s_hi - s_lo ≤ dstar)
    {ca cb cc : Fin q}
    (ha : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ Blocks1 (prefX X dstar L hL) ca s)
    (hb : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ Blocks1 (prefX X dstar L hL) cb s)
    (hc : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ Blocks1 (prefX X dstar L hL) cc s) :
    ca = cb ∨ ca = cc ∨ cb = cc := by
  let X₁ := prefX X dstar L hL
  let V₁ := rectV X₁ dstar (by omega)
  have hmin : ∀ u : VSlot (dstar + 1 + L) (dstar + 1 + L - dstar - 1),
      pairAt X₁ V₁ u = .star → dstar ≤ vslotDist2 (dstar + 1 + L) (dstar + 1 + L - dstar - 1) u := by
    intro u hu
    cases u with
    | inl i => dsimp [vslotDist2, slotDist]; rw [(hstar i).mp hu]; omega
    | inr y =>
      have hst := (hstar ⟨dstar + 1 + y.val, by omega⟩).mp hu
      dsimp at hst; omega
  rcases ha with ⟨sa, hsa1, hsa2, hba⟩
  rcases hb with ⟨sb, hsb1, hsb2, hbb⟩
  rcases hc with ⟨sc, hsc1, hsc2, hbc⟩
  exact @cross_neg_window_at_most_two (dstar + 1 + L) (dstar + 1 + L - dstar - 1) q dstar
    (s_lo - dstar - 1) (s_hi - dstar - 1) X₁ V₁ (by omega) hmin ca cb cc
    ⟨sa - dstar - 1, by omega, by omega,
      blocksCross_XV_of_blocks1_oc hm hstar (by omega) (by omega) hba⟩
    ⟨sb - dstar - 1, by omega, by omega,
      blocksCross_XV_of_blocks1_oc hm hstar (by omega) (by omega) hbb⟩
    ⟨sc - dstar - 1, by omega, by omega,
      blocksCross_XV_of_blocks1_oc hm hstar (by omega) (by omega) hbc⟩
    (by omega)

private theorem two_prefix_window_closeXPair {mX q dstar L s_lo s_hi : Nat} {X : PWord mX q}
    (hL : dstar + 1 + L ≤ mX) (hm : 2 * dstar + 2 ≤ dstar + 1 + L)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar)
    (hlo_ge : dstar + 1 ≤ s_lo) (hhi_le : s_hi ≤ L) (hdiff : s_hi - s_lo ≤ dstar)
    {ca cb : Fin q} (hab : ca ≠ cb)
    (ha : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ Blocks1 (prefX X dstar L hL) ca s)
    (hb : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ Blocks1 (prefX X dstar L hL) cb s) :
    ∃ t, CloseXPair X dstar t ca cb ∨ CloseXPair X dstar t cb ca := by
  rcases ha with ⟨sa, hsa1, hsa2, hba⟩
  rcases hb with ⟨sb, hsb1, hsb2, hbb⟩
  have hnes : sa ≠ sb := fun h => hab (blocks1_same_shift_eq_col hba (h ▸ hbb))
  rcases Nat.lt_trichotomy sa sb with hlt | heq | hgt
  · exact ⟨sb - sa, Or.inl (closeXPair_pref hL hm
      (closeXPair_of_blocks1 hm hstar (by omega) hlt (by omega) (by omega) hba hbb))⟩
  · exact absurd heq hnes
  · exact ⟨sa - sb, Or.inr (closeXPair_pref hL hm
      (closeXPair_of_blocks1 hm hstar (by omega) hgt (by omega) (by omega) hbb hba))⟩

private theorem four_colors_1_1_1_contra {q : Nat} {P₁ P₂ P₃ : Fin q → Prop}
    (h1 : ∀ a b, P₁ a → P₁ b → a = b)
    (h2 : ∀ a b, P₂ a → P₂ b → a = b)
    (h3 : ∀ a b, P₃ a → P₃ b → a = b)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hc0 : P₁ c₀ ∨ P₂ c₀ ∨ P₃ c₀) (hc1 : P₁ c₁ ∨ P₂ c₁ ∨ P₃ c₁)
    (hc2 : P₁ c₂ ∨ P₂ c₂ ∨ P₃ c₂) (hc3 : P₁ c₃ ∨ P₂ c₃ ∨ P₃ c₃) : False := by
  rcases hc0 with a0 | a0 | a0 <;> rcases hc1 with a1 | a1 | a1 <;>
    rcases hc2 with a2 | a2 | a2 <;> rcases hc3 with a3 | a3 | a3
  all_goals first
    | exact h01 (h1 _ _ a0 a1) | exact h02 (h1 _ _ a0 a2) | exact h03 (h1 _ _ a0 a3)
    | exact h12 (h1 _ _ a1 a2) | exact h13 (h1 _ _ a1 a3) | exact h23 (h1 _ _ a2 a3)
    | exact h01 (h2 _ _ a0 a1) | exact h02 (h2 _ _ a0 a2) | exact h03 (h2 _ _ a0 a3)
    | exact h12 (h2 _ _ a1 a2) | exact h13 (h2 _ _ a1 a3) | exact h23 (h2 _ _ a2 a3)
    | exact h01 (h3 _ _ a0 a1) | exact h02 (h3 _ _ a0 a2) | exact h03 (h3 _ _ a0 a3)
    | exact h12 (h3 _ _ a1 a2) | exact h13 (h3 _ _ a1 a3) | exact h23 (h3 _ _ a2 a3)

private theorem four_colors_abr_contra {mX q dstar : Nat} {X : PWord mX q}
    {A B R : Fin q → Prop}
    (hA2 : ∀ a₁ a₂ a₃, A a₁ → A a₂ → A a₃ → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hB2 : ∀ b₁ b₂ b₃, B b₁ → B b₂ → B b₃ → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (hAp : ∀ a₁ a₂, a₁ ≠ a₂ → A a₁ → A a₂ → ∃ t, CloseXPair X dstar t a₁ a₂ ∨ CloseXPair X dstar t a₂ a₁)
    (hBp : ∀ b₁ b₂, b₁ ≠ b₂ → B b₁ → B b₂ → ∃ t, CloseXPair X dstar t b₁ b₂ ∨ CloseXPair X dstar t b₂ b₁)
    (hR1 : ∀ r₁ r₂, R r₁ → R r₂ → r₁ = r₂)
    (hRA : ∀ r x y t, R r → x ≠ y → (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hc0 : A c₀ ∨ B c₀ ∨ R c₀) (hc1 : A c₁ ∨ B c₁ ∨ R c₁)
    (hc2 : A c₂ ∨ B c₂ ∨ R c₂) (hc3 : A c₃ ∨ B c₃ ∨ R c₃) : False := by
  have hno2_A : ∀ {x y : Fin q}, x ≠ y → A x → A y → ∀ z, x ≠ z → y ≠ z → A z ∨ B z ∨ R z → B z := by
    intro x y hxy hx hy z hxz hyz hz
    rcases hz with hAz | hBz | hRz
    · rcases hA2 x y z hx hy hAz with h | h | h
      · exact absurd h hxy
      · exact absurd h hxz
      · exact absurd h hyz
    · exact hBz
    · exfalso
      rcases hAp x y hxy hx hy with ⟨t, hp⟩
      rcases hRA z x y t hRz hxy hp with h | h
      · exact hxz h.symm
      · exact hyz h.symm
  have hA1 : ∀ x y, A x → A y → (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) →
      (y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) → x = y := by
    intro x y hx hy hxm hym
    apply Classical.byContradiction; intro hxy
    rcases two_other_of_four h01 h02 h03 h12 h13 h23 hxm hym hxy with
      ⟨u, v, huv, hxu, hyu, hxv, hyv, hum, hvm⟩
    have hmem : ∀ z, (z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) → A z ∨ B z ∨ R z := by
      intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hBu := hno2_A hxy hx hy u hxu hyu (hmem u hum)
    have hBv := hno2_A hxy hx hy v hxv hyv (hmem v hvm)
    rcases hAp x y hxy hx hy with ⟨tx, hp | hp⟩ <;> rcases hBp u v huv hBu hBv with ⟨tu, hq | hq⟩ <;>
      rcases two_closeXPair_contra hp hq with h | h | h
    · exact hxu h
    · exact hyu h
    · exact hxv h
    · exact hxv h
    · exact hyv h
    · exact hxu h
    · exact hyu h
    · exact hxu h
    · exact hyv h
    · exact hyv h
    · exact hxv h
    · exact hyu h
  have hB1 : ∀ x y, B x → B y → (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) →
      (y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) → x = y := by
    intro x y hx hy hxm hym
    apply Classical.byContradiction; intro hxy
    rcases two_other_of_four h01 h02 h03 h12 h13 h23 hxm hym hxy with
      ⟨u, v, huv, hxu, hyu, hxv, hyv, hum, hvm⟩
    have hmem : ∀ z, (z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) → A z ∨ B z ∨ R z := by
      intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hno2_B : ∀ z, x ≠ z → y ≠ z → A z ∨ B z ∨ R z → A z := by
      intro z hxz hyz hz
      rcases hz with hAz | hBz | hRz
      · exact hAz
      · rcases hB2 x y z hx hy hBz with h | h | h
        · exact absurd h hxy
        · exact absurd h hxz
        · exact absurd h hyz
      · exfalso
        rcases hBp x y hxy hx hy with ⟨t, hp⟩
        rcases hRA z x y t hRz hxy hp with h | h
        · exact hxz h.symm
        · exact hyz h.symm
    have hAu := hno2_B u hxu hyu (hmem u hum)
    have hAv := hno2_B v hxv hyv (hmem v hvm)
    rcases hBp x y hxy hx hy with ⟨tx, hp | hp⟩ <;> rcases hAp u v huv hAu hAv with ⟨tu, hq | hq⟩ <;>
      rcases two_closeXPair_contra hp hq with h | h | h
    · exact hxu h
    · exact hyu h
    · exact hxv h
    · exact hxv h
    · exact hyv h
    · exact hxu h
    · exact hyu h
    · exact hxu h
    · exact hyv h
    · exact hyv h
    · exact hxv h
    · exact hyu h
  let A' (c : Fin q) := A c ∧ (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
  let B' (c : Fin q) := B c ∧ (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
  exact four_colors_1_1_1_contra (P₁ := A') (P₂ := B') (P₃ := R)
    (fun a b ha hb => hA1 a b ha.1 hb.1 ha.2 hb.2)
    (fun a b ha hb => hB1 a b ha.1 hb.1 ha.2 hb.2)
    hR1 h01 h02 h03 h12 h13 h23
    (by rcases hc0 with h | h | h
        · exact Or.inl ⟨h, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨h, Or.inl rfl⟩)
        · exact Or.inr (Or.inr h))
    (by rcases hc1 with h | h | h
        · exact Or.inl ⟨h, Or.inr (Or.inl rfl)⟩
        · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inl rfl)⟩)
        · exact Or.inr (Or.inr h))
    (by rcases hc2 with h | h | h
        · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inl rfl))⟩)
        · exact Or.inr (Or.inr h))
    (by rcases hc3 with h | h | h
        · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr rfl))⟩)
        · exact Or.inr (Or.inr h))

private theorem two_prefix_nomid_case {mX q dstar L₁ : Nat} {X : PWord mX q}
    (hL₁ : dstar + 1 + L₁ ≤ mX)
    (hno_short₁ : ∀ p, 1 ≤ p → p ≤ dstar →
      ¬ FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p)
    (hnomid₁ : ∀ p, 1 ≤ p → p ≤ L₁ - dstar - 1 →
      ¬ FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    ∀ (L₂ : Nat) (hL₂ : L₂ ≤ L₁)
      (hinv : TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃),
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₀ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₁ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₂ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₃ →
      False := by
  intro L₂
  induction L₂ using Nat.strongRecOn with
  | ind L₂ ih =>
    intro hL₂ hinv hb0 hb1 hb2 hb3
    have hd1 := hinv.hd1
    have hL2_ge := hinv.hL2_ge
    let X₁ := prefX X dstar L₁ hL₁
    let X₂ := prefX X dstar L₂ (by omega)
    let V₁ := rectV X₁ dstar (by omega)
    let V₂ := rectV X₂ dstar (by omega)
    have hstar₁ : ∀ i : Fin (dstar + 1 + L₁), X₁ i = .star ↔ i.val = dstar := hinv.hstar
    have hstar₂ : ∀ i : Fin (dstar + 1 + L₂), X₂ i = .star ↔ i.val = dstar := fun i =>
      hinv.hstar ⟨i.val, by omega⟩
    have hstar₂_X : ∀ i : Fin (dstar + 1 + L₂), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar := fun i =>
      hinv.hstar ⟨i.val, by omega⟩
    have hm1 : 2 * dstar + 2 ≤ dstar + 1 + L₁ := by omega
    have hm2 : 2 * dstar + 2 ≤ dstar + 1 + L₂ := by omega
    let P₁_win (c : Fin q) := ∃ s, max (dstar + 1) (L₁ - dstar) ≤ s ∧ s ≤ L₁ ∧ Blocks1 X₁ c s
    let P₂ (c : Fin q) := ∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ c s
    let P_pos (c : Fin q) := ∃ q₁, PseudoXYPos X L₂ dstar c q₁
    have hP1_win : ∀ {c}, (∃ s, Blocks1 X₁ c s) → P₁_win c := by
      intro c ⟨s, hbs⟩
      rcases rect_blocks1_info hm1 hstar₁ hbs with ⟨_, hVs, _, _⟩
      have hs_ge_d : dstar + 1 ≤ s := Classical.byContradiction fun hlt =>
        hno_short₁ s hbs.1 (by omega) hVs
      have hs_ge : max (dstar + 1) (L₁ - dstar) ≤ s :=
        Nat.max_le.mpr ⟨hs_ge_d, Classical.byContradiction fun hlt => hnomid₁ s hbs.1 (by omega) hVs⟩
      exact ⟨s, hs_ge, by omega, hbs⟩
    have hP1_le2 : ∀ a b c, P₁_win a → P₁_win b → P₁_win c → a = b ∨ a = c ∨ b = c :=
      fun a b c ha hb hc => two_prefix_window_blocks1_le2 hL₁ hm1 hinv.hstar (Nat.le_max_left _ _) (Nat.le_refl L₁) (by omega) ha hb hc
    have hP1_pair : ∀ a b, a ≠ b → P₁_win a → P₁_win b →
        ∃ t, CloseXPair X dstar t a b ∨ CloseXPair X dstar t b a :=
      fun a b hab ha hb => two_prefix_window_closeXPair hL₁ hm1 hinv.hstar (Nat.le_max_left _ _) (Nat.le_refl L₁) (by omega) hab ha hb
    have hPpos_le1 : ∀ a b, P_pos a → P_pos b → a = b := by
      rintro a b ⟨qa, ha⟩ ⟨qb, hb⟩; exact pseudoXYPos_at_most_one ha hb
    have hPpos_pair : ∀ r x y t, P_pos r → x ≠ y →
        (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
      rintro r x y t ⟨q₁, hr⟩ hxy (hp | hp)
      · rcases pseudoXYPos_closeXPair_contra hr hp with h | h
        · exact Or.inr h
        · exact absurd h hxy
      · rcases pseudoXYPos_closeXPair_contra hr hp with h | h
        · exact Or.inl h
        · exact absurd h.symm hxy
    by_cases hshort₂ : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ FullMatch1 V₂ p
    · rcases fullMatch1_V_min_exists (by rcases hshort₂ with ⟨p, h1, hd, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
        ⟨p₂₀, hp20_1, hp20_lt, hVp20, hmin20⟩
      have hp20_d : p₂₀ ≤ dstar := by
        rcases hshort₂ with ⟨p, h1, hd, hf⟩
        exact Nat.le_trans (hmin20 p h1 (by omega) hf) hd
      have hP2_le1 : ∀ a b, P₂ a → P₂ b → a = b := by
        rintro a b ⟨sa, _, _, ha⟩ ⟨sb, _, _, hb⟩
        have hia := single_star_short_pV_blocks1_eq hm2 hstar₂ hp20_1 hp20_d hVp20 hmin20 ha
        have hib := single_star_short_pV_blocks1_eq hm2 hstar₂ hp20_1 hp20_d hVp20 hmin20 hb
        exact sym_col_inj_om (hia.2.2.1.symm.trans hib.2.2.1)
      have hP2_pair : ∀ r x y t, P₂ r → x ≠ y →
          (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
        rintro r x y t ⟨s, _, _, hr⟩ hxy (hp | hp)
        · rcases short_pV_blk0_closeXPair_contra hm2 hstar₂ hp20_1 hp20_d hVp20 hmin20 hr
            (closeXPair_to_pref (by omega) hL2_ge hp) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hxy
        · rcases short_pV_blk0_closeXPair_contra hm2 hstar₂ hp20_1 hp20_d hVp20 hmin20 hr
            (closeXPair_to_pref (by omega) hL2_ge hp) with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact absurd h.symm hxy
      have hP1_1 : ∀ x y, P₁_win x → P₁_win y →
          (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) → (y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) → x = y := by
        intro x y hx hy hxm hym
        apply Classical.byContradiction; intro hxy
        rcases two_other_of_four h01 h02 h03 h12 h13 h23 hxm hym hxy with
          ⟨u, v, huv, hxu, hyu, hxv, hyv, hum, hvm⟩
        rcases hP1_pair x y hxy hx hy with ⟨tx, hcl⟩
        have hnot : ∀ z, (z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) → x ≠ z → y ≠ z → P₂ z ∨ P_pos z := by
          intro z hz hxz hyz
          have hbz : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge z := by
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          rcases hbz with hp1z | hp2z | hpz
          · rcases hP1_le2 x y z hx hy (hP1_win hp1z) with h | h | h
            · exact absurd h hxy
            · exact absurd h hxz
            · exact absurd h hyz
          · exact Or.inl hp2z
          · exact Or.inr hpz
        rcases hnot u hum hxu hyu with hu | hu
        · exact (hP2_pair u x y tx hu hxy hcl).elim (fun h => hxu h.symm) (fun h => hyu h.symm)
        · exact (hPpos_pair u x y tx hu hxy hcl).elim (fun h => hxu h.symm) (fun h => hyu h.symm)
      let P₁' (c : Fin q) := P₁_win c ∧ (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
      exact four_colors_1_1_1_contra (P₁ := P₁') (P₂ := P₂) (P₃ := P_pos)
        (fun a b ha hb => hP1_1 a b ha.1 hb.1 ha.2 hb.2)
        hP2_le1 hPpos_le1 h01 h02 h03 h12 h13 h23
        (by rcases hb0 with h | h | h
            · exact Or.inl ⟨hP1_win h, Or.inl rfl⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by rcases hb1 with h | h | h
            · exact Or.inl ⟨hP1_win h, Or.inr (Or.inl rfl)⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by rcases hb2 with h | h | h
            · exact Or.inl ⟨hP1_win h, Or.inr (Or.inr (Or.inl rfl))⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by rcases hb3 with h | h | h
            · exact Or.inl ⟨hP1_win h, Or.inr (Or.inr (Or.inr rfl))⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
    · have hPpos_empty : ∀ c, ¬ P_pos c := fun c ⟨q₁, hp⟩ => by
        have hfm2 : FullMatch1 V₂ q₁ := fun k hk => by
          dsimp [V₂, rectV, X₂, prefX]
          have h := hp.hVfm k (by omega)
          have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]; exact h
        exact hshort₂ ⟨q₁, hp.hq1_1, hp.hq1_d, hfm2⟩
      by_cases hmid₂ : ∃ p, 1 ≤ p ∧ p ≤ L₂ - dstar - 1 ∧ FullMatch1 V₂ p
      · rcases fullMatch1_V_min_exists (by rcases hmid₂ with ⟨p, h1, hle, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
          ⟨p₂, hp2_pos, hp2_lt, hVp2, hmin2⟩
        have hp2_le : p₂ ≤ L₂ - dstar - 1 := by
          rcases hmid₂ with ⟨p, h1, hle, hf⟩
          exact Nat.le_trans (hmin2 p h1 (by omega) hf) hle
        have hp2_ge : dstar + 1 ≤ p₂ := Classical.byContradiction fun hlt =>
          hshort₂ ⟨p₂, hp2_pos, by omega, hVp2⟩
        let V₂' := rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)
        by_cases hshort2' : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ FullMatch1 V₂' q0
        · rcases fullMatch1_V_min_exists (by rcases hshort2' with ⟨q0, h1, hd, hf⟩; exact ⟨q0, h1, by omega, hf⟩) with
            ⟨p₂', hp2'_1, hp2'_lt, hVp2', hmin2'⟩
          have hp2'_d : p₂' ≤ dstar := by
            rcases hshort2' with ⟨q0, h1, hd, hf⟩
            exact Nat.le_trans (hmin2' q0 h1 (by omega) hf) hd
          let P₂_win (c : Fin q) := ∃ s, p₂ ≤ s ∧ s ≤ p₂ + dstar ∧ Blocks1 X₂ c s
          let P₂_hi (c : Fin q) := ∃ s, p₂ + dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ c s
          have hP2_split : ∀ {c}, P₂ c → P₂_win c ∨ P₂_hi c := by
            intro c ⟨s, _, hs2, hbs⟩
            rcases rect_blocks1_info hm2 hstar₂ hbs with ⟨_, hVs, _, _⟩
            have hs_ge_p2 : p₂ ≤ s := by
              by_cases hlt : s < L₂
              · exact hmin2 s hbs.1 (by omega) hVs
              · omega
            by_cases hwin : s ≤ p₂ + dstar
            · exact Or.inl ⟨s, hs_ge_p2, hwin, hbs⟩
            · exact Or.inr ⟨s, by omega, hs2, hbs⟩
          have hP2win_le2 : ∀ a b c, P₂_win a → P₂_win b → P₂_win c → a = b ∨ a = c ∨ b = c :=
            fun a b c ha hb hc => two_prefix_window_blocks1_le2 (by omega) hm2 hstar₂_X hp2_ge (by omega) (by omega) ha hb hc
          have hP2win_pair : ∀ a b, a ≠ b → P₂_win a → P₂_win b →
              ∃ t, CloseXPair X dstar t a b ∨ CloseXPair X dstar t b a :=
            fun a b hab ha hb => two_prefix_window_closeXPair (by omega) hm2 hstar₂_X hp2_ge (by omega) (by omega) hab ha hb
          have hst' : ∀ i : Fin (dstar + 1 + (L₂ - p₂)), prefX X dstar (L₂ - p₂) (by omega) i = .star ↔ i.val = dstar :=
            fun i => hinv.hstar ⟨i.val, by omega⟩
          have hm2' : 2 * dstar + 2 ≤ dstar + 1 + (L₂ - p₂) := by omega
          have hP2hi_le1 : ∀ a b, P₂_hi a → P₂_hi b → a = b := by
            rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
            have ha' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hsa1 hsa2 ha
            have hb' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hsb1 hsb2 hb
            have hia := single_star_short_pV_blocks1_eq hm2' hst' hp2'_1 hp2'_d hVp2' hmin2' ha'
            have hib := single_star_short_pV_blocks1_eq hm2' hst' hp2'_1 hp2'_d hVp2' hmin2' hb'
            exact sym_col_inj_om (hia.2.2.1.symm.trans hib.2.2.1)
          have hP2hi_pair : ∀ r x y t, P₂_hi r → x ≠ y →
              (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
            rintro r x y t ⟨s, hs1, hs2, hr⟩ hxy (hp | hp)
            · have hr' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hs1 hs2 hr
              rcases short_pV_blk0_closeXPair_contra hm2' hst' hp2'_1 hp2'_d hVp2' hmin2' hr'
                (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h hxy
            · have hr' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hs1 hs2 hr
              rcases short_pV_blk0_closeXPair_contra hm2' hst' hp2'_1 hp2'_d hVp2' hmin2' hr'
                (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
              · exact Or.inr h
              · exact Or.inl h
              · exact absurd h.symm hxy
          exact four_colors_abr_contra hP1_le2 hP2win_le2 hP1_pair hP2win_pair hP2hi_le1 hP2hi_pair
            h01 h02 h03 h12 h13 h23
            (by rcases hb0 with h | h | h
                · exact Or.inl (hP1_win h)
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr hh)
                · exact absurd h (hPpos_empty _))
            (by rcases hb1 with h | h | h
                · exact Or.inl (hP1_win h)
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr hh)
                · exact absurd h (hPpos_empty _))
            (by rcases hb2 with h | h | h
                · exact Or.inl (hP1_win h)
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr hh)
                · exact absurd h (hPpos_empty _))
            (by rcases hb3 with h | h | h
                · exact Or.inl (hP1_win h)
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr hh)
                · exact absurd h (hPpos_empty _))
        · have hL2_lt : L₂ < L₁ := by
            apply Classical.byContradiction; intro hge
            have heq : L₂ = L₁ := by omega
            subst L₂
            rcases hmid₂ with ⟨p, h1, hle, hf⟩
            exact hnomid₁ p h1 (by omega) hf
          have hstep1_min : ∀ q0, 0 < q0 → q0 < L₁ → FullMatch1 V₁ q0 → L₁ - (L₂ - p₂) < q0 := by
            intro q0 hq0 hqlt hfq
            have hq_big : L₁ - dstar ≤ q0 := Classical.byContradiction fun hlt =>
              hnomid₁ q0 hq0 (by omega) hfq
            have : dstar + 1 ≤ L₂ - p₂ := by omega
            omega
          rcases two_prefix_contract2 hinv hL2_lt hp2_ge hp2_le hVp2 (fun r hr1 hr2 => hmin2 r hr1 (by omega))
              (fun q0 h1 hd hf => hshort2' ⟨q0, h1, hd, hf⟩) hstep1_min hb0 hb1 hb2 hb3 with
            ⟨L₂n, hL₂n, _, hlt_sum, hinvn, h0, h1, h2, h3⟩
          exact ih L₂n (by omega) hL₂n hinvn h0 h1 h2 h3
      · let P₂_win (c : Fin q) := ∃ s, max (dstar + 1) (L₂ - dstar) ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ c s
        have hP2_win : ∀ {c}, P₂ c → P₂_win c := by
          intro c ⟨s, hs1, hs2, hbs⟩
          rcases rect_blocks1_info hm2 hstar₂ hbs with ⟨_, hVs, _, _⟩
          have hs_ge : max (dstar + 1) (L₂ - dstar) ≤ s :=
            Nat.max_le.mpr ⟨hs1, Classical.byContradiction fun hlt => hmid₂ ⟨s, hbs.1, by omega, hVs⟩⟩
          exact ⟨s, hs_ge, hs2, hbs⟩
        have hP2_le2 : ∀ a b c, P₂_win a → P₂_win b → P₂_win c → a = b ∨ a = c ∨ b = c :=
          fun a b c ha hb hc => two_prefix_window_blocks1_le2 (by omega) hm2 hstar₂_X (Nat.le_max_left _ _) (Nat.le_refl L₂) (by omega) ha hb hc
        have hP2_pair : ∀ a b, a ≠ b → P₂_win a → P₂_win b →
            ∃ t, CloseXPair X dstar t a b ∨ CloseXPair X dstar t b a :=
          fun a b hab ha hb => two_prefix_window_closeXPair (by omega) hm2 hstar₂_X (Nat.le_max_left _ _) (Nat.le_refl L₂) (by omega) hab ha hb
        exact four_colors_abr_contra (R := fun _ => False) hP1_le2 hP2_le2 hP1_pair hP2_pair
          (fun _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
          h01 h02 h03 h12 h13 h23
          (by rcases hb0 with h | h | h
              · exact Or.inl (hP1_win h)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))
          (by rcases hb1 with h | h | h
              · exact Or.inl (hP1_win h)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))
          (by rcases hb2 with h | h | h
              · exact Or.inl (hP1_win h)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))
          (by rcases hb3 with h | h | h
              · exact Or.inl (hP1_win h)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))

private theorem two_prefix_mid_short_case {mX q dstar L₁ p₁ p₁' : Nat} {X : PWord mX q}
    (hL₁ : dstar + 1 + L₁ ≤ mX)
    (hp1_pos : 0 < p₁) (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hVp1 : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin1 : ∀ r, 0 < r → r < L₁ → FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hp1'_1 : 1 ≤ p₁') (hp1'_d : p₁' ≤ dstar)
    (hVp1' : FullMatch1 (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) p₁')
    (hmin1' : ∀ r, 0 < r → r < L₁ - p₁ → FullMatch1 (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) r → p₁' ≤ r)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    ∀ (L₂ : Nat) (hL₂ : L₂ ≤ L₁)
      (hinv : TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃),
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₀ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₁ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₂ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₃ →
      False := by
  intro L₂
  induction L₂ using Nat.strongRecOn with
  | ind L₂ ih =>
    intro hL₂ hinv hb0 hb1 hb2 hb3
    have hd1 := hinv.hd1
    have hL2_ge := hinv.hL2_ge
    let L₁' := L₁ - p₁
    let X₁ := prefX X dstar L₁ hL₁
    let X₂ := prefX X dstar L₂ (by omega)
    let X₁' := prefX X dstar L₁' (by omega)
    let V₁ := rectV X₁ dstar (by omega)
    let V₂ := rectV X₂ dstar (by omega)
    let V₁' := rectV X₁' dstar (by omega)
    have hstar₁ : ∀ i : Fin (dstar + 1 + L₁), X₁ i = .star ↔ i.val = dstar := hinv.hstar
    have hstar₂ : ∀ i : Fin (dstar + 1 + L₂), X₂ i = .star ↔ i.val = dstar := fun i =>
      hinv.hstar ⟨i.val, by omega⟩
    have hstar₂_X : ∀ i : Fin (dstar + 1 + L₂), X ⟨i.val, by omega⟩ = .star ↔ i.val = dstar := fun i =>
      hinv.hstar ⟨i.val, by omega⟩
    have hstar₁' : ∀ i : Fin (dstar + 1 + (L₁ - p₁)), prefX X dstar (L₁ - p₁) (by omega) i = .star ↔ i.val = dstar := fun i =>
      hinv.hstar ⟨i.val, by omega⟩
    have hm1 : 2 * dstar + 2 ≤ dstar + 1 + L₁ := by omega
    have hm2 : 2 * dstar + 2 ≤ dstar + 1 + L₂ := by omega
    have hm1' : 2 * dstar + 2 ≤ dstar + 1 + (L₁ - p₁) := by omega
    let P₁ (c : Fin q) := ∃ s, Blocks1 X₁ c s
    let P₂ (c : Fin q) := ∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ c s
    let P_pos (c : Fin q) := ∃ q₁, PseudoXYPos X L₂ dstar c q₁
    let P₁_win (c : Fin q) := ∃ s, p₁ ≤ s ∧ s ≤ p₁ + dstar ∧ Blocks1 X₁ c s
    let P₁_hi (c : Fin q) := ∃ s, p₁ + dstar + 1 ≤ s ∧ s ≤ L₁ ∧ Blocks1 X₁ c s
    have hP1_split : ∀ {c}, P₁ c → P₁_win c ∨ P₁_hi c := by
      intro c ⟨s, hbs⟩
      rcases rect_blocks1_info hm1 hstar₁ hbs with ⟨_, hVs, _, _⟩
      have hs_ge_p1 : p₁ ≤ s := by
        by_cases hlt : s < L₁
        · exact hmin1 s hbs.1 hlt hVs
        · omega
      by_cases hwin : s ≤ p₁ + dstar
      · exact Or.inl ⟨s, hs_ge_p1, hwin, hbs⟩
      · exact Or.inr ⟨s, by omega, by omega, hbs⟩
    have hP1win_le2 : ∀ a b c, P₁_win a → P₁_win b → P₁_win c → a = b ∨ a = c ∨ b = c :=
      fun a b c ha hb hc => two_prefix_window_blocks1_le2 hL₁ hm1 hinv.hstar hp1_ge (by omega) (by omega) ha hb hc
    have hP1win_pair : ∀ a b, a ≠ b → P₁_win a → P₁_win b →
        ∃ t, CloseXPair X dstar t a b ∨ CloseXPair X dstar t b a :=
      fun a b hab ha hb => two_prefix_window_closeXPair hL₁ hm1 hinv.hstar hp1_ge (by omega) (by omega) hab ha hb
    have hP1hi_le1 : ∀ a b, P₁_hi a → P₁_hi b → a = b := by
      rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
      have ha' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hsa1 hsa2 ha
      have hb' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hsb1 hsb2 hb
      have hia := single_star_short_pV_blocks1_eq hm1' hstar₁' hp1'_1 hp1'_d hVp1'
        (fun r hr1 hr2 => hmin1' r hr1 (by omega)) ha'
      have hib := single_star_short_pV_blocks1_eq hm1' hstar₁' hp1'_1 hp1'_d hVp1'
        (fun r hr1 hr2 => hmin1' r hr1 (by omega)) hb'
      exact sym_col_inj_om (hia.2.2.1.symm.trans hib.2.2.1)
    have hP1hi_pair : ∀ r x y t, P₁_hi r → x ≠ y →
        (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
      rintro r x y t ⟨s, hs1, hs2, hr⟩ hxy (hp | hp)
      · have hr' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hs1 hs2 hr
        rcases short_pV_blk0_closeXPair_contra hm1' hstar₁' hp1'_1 hp1'_d hVp1'
          (fun r hr1 hr2 => hmin1' r hr1 (by omega)) hr'
          (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hxy
      · have hr' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hs1 hs2 hr
        rcases short_pV_blk0_closeXPair_contra hm1' hstar₁' hp1'_1 hp1'_d hVp1'
          (fun r hr1 hr2 => hmin1' r hr1 (by omega)) hr'
          (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h.symm hxy
    have hPpos_le1 : ∀ a b, P_pos a → P_pos b → a = b := by
      rintro a b ⟨qa, ha⟩ ⟨qb, hb⟩; exact pseudoXYPos_at_most_one ha hb
    have hPpos_pair : ∀ r x y t, P_pos r → x ≠ y →
        (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
      rintro r x y t ⟨q₁, hr⟩ hxy (hp | hp)
      · rcases pseudoXYPos_closeXPair_contra hr hp with h | h
        · exact Or.inr h
        · exact absurd h hxy
      · rcases pseudoXYPos_closeXPair_contra hr hp with h | h
        · exact Or.inl h
        · exact absurd h.symm hxy
    by_cases hshort₂ : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ FullMatch1 V₂ p
    · rcases fullMatch1_V_min_exists (by rcases hshort₂ with ⟨p, h1, hd, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
        ⟨p₂₀, hp20_1, hp20_lt, hVp20, hmin20⟩
      have hp20_d : p₂₀ ≤ dstar := by
        rcases hshort₂ with ⟨p, h1, hd, hf⟩
        exact Nat.le_trans (hmin20 p h1 (by omega) hf) hd
      have hP2_le1 : ∀ a b, P₂ a → P₂ b → a = b := by
        rintro a b ⟨sa, _, _, ha⟩ ⟨sb, _, _, hb⟩
        have hia := single_star_short_pV_blocks1_eq hm2 hstar₂ hp20_1 hp20_d hVp20 hmin20 ha
        have hib := single_star_short_pV_blocks1_eq hm2 hstar₂ hp20_1 hp20_d hVp20 hmin20 hb
        exact sym_col_inj_om (hia.2.2.1.symm.trans hib.2.2.1)
      have hP1hi_P2 : ∀ a b, P₁_hi a → P₂ b → a = b := by
        rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
        have ha' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hsa1 hsa2 ha
        by_cases hle : L₁ - p₁ ≤ L₂
        · have hib := single_star_short_pV_blocks1_eq hm2 hstar₂ hp20_1 hp20_d hVp20 hmin20 hb
          exact short_two_prefix_blocks1_eq (X := X₁) hstar₁ (by omega) hle (by omega)
            hp20_1 hp20_d hVp20 (by omega) ha' hib.2.2.1
        · have hia := single_star_short_pV_blocks1_eq hm1' hstar₁' hp1'_1 hp1'_d hVp1'
            (fun r hr1 hr2 => hmin1' r hr1 (by omega)) ha'
          exact (short_two_prefix_blocks1_eq (X := X₁) hstar₁ hL2_ge (by omega) (by omega)
            hp1'_1 hp1'_d hVp1' hsb1 hb hia.2.2.1).symm
      let R (c : Fin q) := P₁_hi c ∨ P₂ c
      have hR1 : ∀ a b, R a → R b → a = b := by
        intro a b ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hP1hi_le1 _ _ ha hb
        · exact hP1hi_P2 _ _ ha hb
        · exact (hP1hi_P2 _ _ hb ha).symm
        · exact hP2_le1 _ _ ha hb
      have hP1win_1 : ∀ x y, P₁_win x → P₁_win y →
          (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) → (y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) → x = y := by
        intro x y hx hy hxm hym
        apply Classical.byContradiction; intro hxy
        rcases two_other_of_four h01 h02 h03 h12 h13 h23 hxm hym hxy with
          ⟨u, v, huv, hxu, hyu, hxv, hyv, hum, hvm⟩
        rcases hP1win_pair x y hxy hx hy with ⟨tx, hcl⟩
        have hnot : ∀ z, (z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) → x ≠ z → y ≠ z → R z ∨ P_pos z := by
          intro z hz hxz hyz
          have hbz : BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge z := by
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          rcases hbz with hp1z | hp2z | hpz
          · rcases hP1_split hp1z with hwin | hhi
            · rcases hP1win_le2 x y z hx hy hwin with h | h | h
              · exact absurd h hxy
              · exact absurd h hxz
              · exact absurd h hyz
            · exact Or.inl (Or.inl hhi)
          · exact Or.inl (Or.inr hp2z)
          · exact Or.inr hpz
        rcases hnot u hum hxu hyu with hu | hu <;> rcases hnot v hvm hxv hyv with hv | hv
        · exact huv (hR1 _ _ hu hv)
        · exact (hPpos_pair v x y tx hv hxy hcl).elim (fun h => hxv h.symm) (fun h => hyv h.symm)
        · exact (hPpos_pair u x y tx hu hxy hcl).elim (fun h => hxu h.symm) (fun h => hyu h.symm)
        · exact huv (hPpos_le1 _ _ hu hv)
      let P₁' (c : Fin q) := P₁_win c ∧ (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
      exact four_colors_1_1_1_contra (P₁ := P₁') (P₂ := R) (P₃ := P_pos)
        (fun a b ha hb => hP1win_1 a b ha.1 hb.1 ha.2 hb.2)
        hR1 hPpos_le1 h01 h02 h03 h12 h13 h23
        (by rcases hb0 with hp1 | hp2 | hpp
            · rcases hP1_split hp1 with hw | hh
              · exact Or.inl ⟨hw, Or.inl rfl⟩
              · exact Or.inr (Or.inl (Or.inl hh))
            · exact Or.inr (Or.inl (Or.inr hp2))
            · exact Or.inr (Or.inr hpp))
        (by rcases hb1 with hp1 | hp2 | hpp
            · rcases hP1_split hp1 with hw | hh
              · exact Or.inl ⟨hw, Or.inr (Or.inl rfl)⟩
              · exact Or.inr (Or.inl (Or.inl hh))
            · exact Or.inr (Or.inl (Or.inr hp2))
            · exact Or.inr (Or.inr hpp))
        (by rcases hb2 with hp1 | hp2 | hpp
            · rcases hP1_split hp1 with hw | hh
              · exact Or.inl ⟨hw, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact Or.inr (Or.inl (Or.inl hh))
            · exact Or.inr (Or.inl (Or.inr hp2))
            · exact Or.inr (Or.inr hpp))
        (by rcases hb3 with hp1 | hp2 | hpp
            · rcases hP1_split hp1 with hw | hh
              · exact Or.inl ⟨hw, Or.inr (Or.inr (Or.inr rfl))⟩
              · exact Or.inr (Or.inl (Or.inl hh))
            · exact Or.inr (Or.inl (Or.inr hp2))
            · exact Or.inr (Or.inr hpp))
    · have hL1'_lt_L2 : L₁ - p₁ < L₂ := by
        apply Classical.byContradiction; intro hge
        exact hshort₂ ⟨p₁', hp1'_1, hp1'_d, fullMatch1_prefix (by omega) (fun _ _ => by dsimp [V₂, V₁', rectV, prefX]; rfl) hVp1'⟩
      have hPpos_empty_or : ∀ a b, P₁_hi a → P_pos b → a = b := by
        rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨q₁, hb⟩
        exact pseudoXYPos_eq_of_blocks1_window hm1 hstar₁ (pseudoXYPos_to_pref hL₁ hL₂ hb) (by omega)
          ha (Or.inr hVp1) (by have := hb.hq1_d; omega) (by omega)
      by_cases hmid₂ : ∃ p, 1 ≤ p ∧ p ≤ L₂ - dstar - 1 ∧ FullMatch1 V₂ p
      · rcases fullMatch1_V_min_exists (by rcases hmid₂ with ⟨p, h1, hle, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
          ⟨p₂, hp2_pos, hp2_lt, hVp2, hmin2⟩
        have hp2_le : p₂ ≤ L₂ - dstar - 1 := by
          rcases hmid₂ with ⟨p, h1, hle, hf⟩
          exact Nat.le_trans (hmin2 p h1 (by omega) hf) hle
        have hp2_ge : dstar + 1 ≤ p₂ := Classical.byContradiction fun hlt =>
          hshort₂ ⟨p₂, hp2_pos, by omega, hVp2⟩
        let V₂' := rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)
        by_cases hshort2' : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ FullMatch1 V₂' q0
        · rcases fullMatch1_V_min_exists (by rcases hshort2' with ⟨q0, h1, hd, hf⟩; exact ⟨q0, h1, by omega, hf⟩) with
            ⟨p₂', hp2'_1, hp2'_lt, hVp2', hmin2'⟩
          have hp2'_d : p₂' ≤ dstar := by
            rcases hshort2' with ⟨q0, h1, hd, hf⟩
            exact Nat.le_trans (hmin2' q0 h1 (by omega) hf) hd
          let P₂_win (c : Fin q) := ∃ s, p₂ ≤ s ∧ s ≤ p₂ + dstar ∧ Blocks1 X₂ c s
          let P₂_hi (c : Fin q) := ∃ s, p₂ + dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ c s
          have hP2_split : ∀ {c}, P₂ c → P₂_win c ∨ P₂_hi c := by
            intro c ⟨s, _, hs2, hbs⟩
            rcases rect_blocks1_info hm2 hstar₂ hbs with ⟨_, hVs, _, _⟩
            have hs_ge_p2 : p₂ ≤ s := by
              by_cases hlt : s < L₂
              · exact hmin2 s hbs.1 (by omega) hVs
              · omega
            by_cases hwin : s ≤ p₂ + dstar
            · exact Or.inl ⟨s, hs_ge_p2, hwin, hbs⟩
            · exact Or.inr ⟨s, by omega, hs2, hbs⟩
          have hP2win_le2 : ∀ a b c, P₂_win a → P₂_win b → P₂_win c → a = b ∨ a = c ∨ b = c :=
            fun a b c ha hb hc => two_prefix_window_blocks1_le2 (by omega) hm2 hstar₂_X hp2_ge (by omega) (by omega) ha hb hc
          have hP2win_pair : ∀ a b, a ≠ b → P₂_win a → P₂_win b →
              ∃ t, CloseXPair X dstar t a b ∨ CloseXPair X dstar t b a :=
            fun a b hab ha hb => two_prefix_window_closeXPair (by omega) hm2 hstar₂_X hp2_ge (by omega) (by omega) hab ha hb
          let X₂' := prefX X dstar (L₂ - p₂) (by omega)
          have hstar₂' : ∀ i : Fin (dstar + 1 + (L₂ - p₂)), X₂' i = .star ↔ i.val = dstar := fun i =>
            hinv.hstar ⟨i.val, by omega⟩
          have hm2' : 2 * dstar + 2 ≤ dstar + 1 + (L₂ - p₂) := by omega
          have hP2hi_le1 : ∀ a b, P₂_hi a → P₂_hi b → a = b := by
            rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
            have ha' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hsa1 hsa2 ha
            have hb' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hsb1 hsb2 hb
            have hia := single_star_short_pV_blocks1_eq hm2' hstar₂' hp2'_1 hp2'_d hVp2' hmin2' ha'
            have hib := single_star_short_pV_blocks1_eq hm2' hstar₂' hp2'_1 hp2'_d hVp2' hmin2' hb'
            exact sym_col_inj_om (hia.2.2.1.symm.trans hib.2.2.1)
          have hP2hi_pair : ∀ r x y t, P₂_hi r → x ≠ y →
              (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
            rintro r x y t ⟨s, hs1, hs2, hr⟩ hxy (hp | hp)
            · have hr' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hs1 hs2 hr
              rcases short_pV_blk0_closeXPair_contra hm2' hstar₂' hp2'_1 hp2'_d hVp2' hmin2' hr'
                (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h hxy
            · have hr' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hs1 hs2 hr
              rcases short_pV_blk0_closeXPair_contra hm2' hstar₂' hp2'_1 hp2'_d hVp2' hmin2' hr'
                (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
              · exact Or.inr h
              · exact Or.inl h
              · exact absurd h.symm hxy
          have hP1hi_P2hi : ∀ a b, P₁_hi a → P₂_hi b → a = b := by
            rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
            have ha' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hsa1 hsa2 ha
            have hb' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hsb1 hsb2 hb
            by_cases hle : L₁ - p₁ ≤ L₂ - p₂
            · have hib := single_star_short_pV_blocks1_eq hm2' hstar₂' hp2'_1 hp2'_d hVp2' hmin2' hb'
              exact short_two_prefix_blocks1_eq (X := X₁) hstar₁ (by omega) hle
                (by omega) hp2'_1 hp2'_d hVp2' (by omega) ha' hib.2.2.1
            · have hia := single_star_short_pV_blocks1_eq hm1' hstar₁' hp1'_1 hp1'_d hVp1'
                (fun r hr1 hr2 => hmin1' r hr1 (by omega)) ha'
              exact (short_two_prefix_blocks1_eq (X := X₁) hstar₁ (by omega) (by omega)
                (by omega) hp1'_1 hp1'_d hVp1' (by omega) hb' hia.2.2.1).symm
          have hP2hi_Ppos : ∀ a b, P₂_hi a → P_pos b → a = b := by
            rintro a b ⟨s, hs1, hs2, ha⟩ ⟨q₁, hb⟩
            exact pseudoXYPos_eq_of_blocks1_window hm2 hstar₂ (pseudoXYPos_to_pref (by omega) (Nat.le_refl L₂) hb)
              (by omega) ha (Or.inr hVp2) (by have := hb.hq1_d; omega) (by omega)
          let R (c : Fin q) := P₁_hi c ∨ P₂_hi c ∨ P_pos c
          have hR1 : ∀ a b, R a → R b → a = b := by
            intro a b ha hb
            rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
            · exact hP1hi_le1 _ _ ha hb
            · exact hP1hi_P2hi _ _ ha hb
            · exact hPpos_empty_or _ _ ha hb
            · exact (hP1hi_P2hi _ _ hb ha).symm
            · exact hP2hi_le1 _ _ ha hb
            · exact hP2hi_Ppos _ _ ha hb
            · exact (hPpos_empty_or _ _ hb ha).symm
            · exact (hP2hi_Ppos _ _ hb ha).symm
            · exact hPpos_le1 _ _ ha hb
          have hR_pair : ∀ r x y t, R r → x ≠ y →
              (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
            intro r x y t hr hxy hcl
            rcases hr with hr | hr | hr
            · exact hP1hi_pair r x y t hr hxy hcl
            · exact hP2hi_pair r x y t hr hxy hcl
            · exact hPpos_pair r x y t hr hxy hcl
          exact four_colors_abr_contra hP1win_le2 hP2win_le2 hP1win_pair hP2win_pair hR1 hR_pair
            h01 h02 h03 h12 h13 h23
            (by rcases hb0 with h | h | h
                · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr (Or.inl hh))
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
            (by rcases hb1 with h | h | h
                · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr (Or.inl hh))
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
            (by rcases hb2 with h | h | h
                · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr (Or.inl hh))
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
            (by rcases hb3 with h | h | h
                · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr (Or.inl hh))
                · rcases hP2_split h with hw | hh; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        · have hL2_lt : L₂ < L₁ := by
            apply Classical.byContradiction; intro hge
            have heq : L₂ = L₁ := by omega
            subst L₂
            exact hshort2' ⟨p₁', hp1'_1, hp1'_d, by
              have hidx : p₁ = p₂ := Nat.le_antisymm
                (hmin1 p₂ hp2_pos (by omega) hVp2) (hmin2 p₁ hp1_pos (by omega) hVp1)
              subst p₂; exact hVp1'⟩
          have hL1'_lt_L2' : L₁ - p₁ < L₂ - p₂ := by
            apply Classical.byContradiction; intro hge
            exact hshort2' ⟨p₁', hp1'_1, hp1'_d,
              fullMatch1_prefix (V_hi := rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega))
                (by omega) (fun _ _ => rfl) hVp1'⟩
          have hstep1_min : ∀ q0, 0 < q0 → q0 < L₁ → FullMatch1 V₁ q0 → L₁ - (L₂ - p₂) < q0 := by
            intro q0 hq0 hqlt hfq
            have hq_p1 := hmin1 q0 hq0 (by omega) hfq
            omega
          rcases two_prefix_contract2 hinv hL2_lt hp2_ge hp2_le hVp2 (fun r hr1 hr2 => hmin2 r hr1 (by omega))
              (fun q0 h1 hd hf => hshort2' ⟨q0, h1, hd, hf⟩) hstep1_min hb0 hb1 hb2 hb3 with
            ⟨L₂n, hL₂n, _, hlt_sum, hinvn, h0, h1, h2, h3⟩
          exact ih L₂n (by omega) hL₂n hinvn h0 h1 h2 h3
      · have hPpos_empty : ∀ c, ¬ P_pos c := fun c ⟨q₁, hp⟩ => by
          have hfm2 : FullMatch1 V₂ q₁ := fun k hk => by
            dsimp [V₂, rectV, X₂, prefX]
            have h := hp.hVfm k (by omega)
            have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact h
          exact hshort₂ ⟨q₁, hp.hq1_1, hp.hq1_d, hfm2⟩
        let P₂_win (c : Fin q) := ∃ s, max (dstar + 1) (L₂ - dstar) ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ c s
        have hP2_win : ∀ {c}, P₂ c → P₂_win c := by
          intro c ⟨s, hs1, hs2, hbs⟩
          rcases rect_blocks1_info hm2 hstar₂ hbs with ⟨_, hVs, _, _⟩
          have hs_ge : max (dstar + 1) (L₂ - dstar) ≤ s :=
            Nat.max_le.mpr ⟨hs1, Classical.byContradiction fun hlt => hmid₂ ⟨s, hbs.1, by omega, hVs⟩⟩
          exact ⟨s, hs_ge, hs2, hbs⟩
        have hP2_le2 : ∀ a b c, P₂_win a → P₂_win b → P₂_win c → a = b ∨ a = c ∨ b = c :=
          fun a b c ha hb hc => two_prefix_window_blocks1_le2 (by omega) hm2 hstar₂_X (Nat.le_max_left _ _) (Nat.le_refl L₂) (by omega) ha hb hc
        have hP2_pair : ∀ a b, a ≠ b → P₂_win a → P₂_win b →
            ∃ t, CloseXPair X dstar t a b ∨ CloseXPair X dstar t b a :=
          fun a b hab ha hb => two_prefix_window_closeXPair (by omega) hm2 hstar₂_X (Nat.le_max_left _ _) (Nat.le_refl L₂) (by omega) hab ha hb
        exact four_colors_abr_contra hP1win_le2 hP2_le2 hP1win_pair hP2_pair hP1hi_le1 hP1hi_pair
          h01 h02 h03 h12 h13 h23
          (by rcases hb0 with h | h | h
              · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr hh)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))
          (by rcases hb1 with h | h | h
              · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr hh)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))
          (by rcases hb2 with h | h | h
              · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr hh)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))
          (by rcases hb3 with h | h | h
              · rcases hP1_split h with hw | hh; exact Or.inl hw; exact Or.inr (Or.inr hh)
              · exact Or.inr (Or.inl (hP2_win h))
              · exact absurd h (hPpos_empty _))

private theorem two_prefix_at_most_three :
    ∀ (n : Nat) {mX q dstar L₁ L₂ : Nat} (X : PWord mX q)
      (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁),
      L₁ + L₂ = n →
      ∀ {c₀ c₁ c₂ c₃ : Fin q}
      (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃),
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ →
      c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₀ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₁ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₂ →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hinv.hd1 hinv.hL2_ge c₃ → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro mX q dstar L₁ L₂ X hL₁ hL₂ hn c₀ c₁ c₂ c₃ hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    have hd1 := hinv.hd1
    have hL2_ge := hinv.hL2_ge
    let X₁ := prefX X dstar L₁ hL₁
    let X₂ := prefX X dstar L₂ (by omega)
    let V₁ := rectV X₁ dstar (by omega)
    let V₂ := rectV X₂ dstar (by omega)
    have hstar₁ : ∀ i : Fin (dstar + 1 + L₁), X₁ i = .star ↔ i.val = dstar := hinv.hstar
    have hm1 : 2 * dstar + 2 ≤ dstar + 1 + L₁ := by omega
    by_cases hshort₁ : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ FullMatch1 V₁ p
    · rcases fullMatch1_V_min_exists (by rcases hshort₁ with ⟨p, h1, hd, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
        ⟨p₀, hp0_1, hp0_lt, hVp0, hmin0⟩
      have hp0_d : p₀ ≤ dstar := by
        rcases hshort₁ with ⟨p, h1, hd, hf⟩
        exact Nat.le_trans (hmin0 p h1 (by omega) hf) hd
      have hP1_le1 : ∀ a b, (∃ s, Blocks1 X₁ a s) → (∃ s, Blocks1 X₁ b s) → a = b := by
        rintro a b ⟨sa, ha⟩ ⟨sb, hb⟩
        have hia := single_star_short_pV_blocks1_eq hm1 hstar₁ hp0_1 hp0_d hVp0 hmin0 ha
        have hib := single_star_short_pV_blocks1_eq hm1 hstar₁ hp0_1 hp0_d hVp0 hmin0 hb
        exact sym_col_inj_om (hia.2.2.1.symm.trans hib.2.2.1)
      have hP2_to_P1 : ∀ a b, (∃ s, Blocks1 X₁ a s) →
          (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ b s) → a = b := by
        rintro a b ⟨sa, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
        have hia := single_star_short_pV_blocks1_eq hm1 hstar₁ hp0_1 hp0_d hVp0 hmin0 ha
        exact (short_two_prefix_blocks1_eq (X := X₁) hstar₁ hL2_ge hL₂ (by omega)
          hp0_1 hp0_d hVp0 hsb1 hb hia.2.2.1).symm
      have hP2_le1 : ∀ a b, (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ a s) →
          (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ b s) → a = b := by
        rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
        have hns : (X₁ ⟨dstar - p₀, by omega⟩ : Sym q) ≠ .star := fun h => by
          have := (hstar₁ ⟨dstar - p₀, by omega⟩).mp h; dsimp at this; omega
        have hnq : (X₁ ⟨dstar - p₀, by omega⟩ : Sym q) ≠ .qmark := hinv.hnq ⟨dstar - p₀, by omega⟩
        cases hxc : X₁ ⟨dstar - p₀, by omega⟩ with
        | star => exact absurd hxc hns
        | qmark => exact absurd hxc hnq
        | col cX =>
          exact (short_two_prefix_blocks1_eq (X := X₁) hstar₁ hL2_ge hL₂ (by omega)
            hp0_1 hp0_d hVp0 hsa1 ha hxc).trans
            (short_two_prefix_blocks1_eq (X := X₁) hstar₁ hL2_ge hL₂ (by omega)
              hp0_1 hp0_d hVp0 hsb1 hb hxc).symm
      let P₁₂ (c : Fin q) := (∃ s, Blocks1 X₁ c s) ∨ (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ Blocks1 X₂ c s)
      let P_pos (c : Fin q) := ∃ q₁, PseudoXYPos X L₂ dstar c q₁
      let P_emp (_ : Fin q) := False
      exact four_colors_1_1_1_contra (P₁ := P₁₂) (P₂ := P_pos) (P₃ := P_emp)
        (fun a b ha hb => by
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact hP1_le1 _ _ ha hb
          · exact hP2_to_P1 _ _ ha hb
          · exact (hP2_to_P1 _ _ hb ha).symm
          · exact hP2_le1 _ _ ha hb)
        (fun a b ⟨qa, ha⟩ ⟨qb, hb⟩ => pseudoXYPos_at_most_one ha hb)
        (fun _ _ ha => False.elim ha)
        h01 h02 h03 h12 h13 h23
        (by rcases hb0 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h))
        (by rcases hb1 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h))
        (by rcases hb2 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h))
        (by rcases hb3 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h))
    · by_cases hmid₁ : ∃ p, 1 ≤ p ∧ p ≤ L₁ - dstar - 1 ∧ FullMatch1 V₁ p
      · rcases fullMatch1_V_min_exists (by rcases hmid₁ with ⟨p, h1, hle, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
          ⟨p₁, hp1_pos, hp1_lt, hVp1, hmin1⟩
        have hp1_le : p₁ ≤ L₁ - dstar - 1 := by
          rcases hmid₁ with ⟨p, h1, hle, hf⟩
          exact Nat.le_trans (hmin1 p h1 (by omega) hf) hle
        have hp1_ge : dstar + 1 ≤ p₁ := Classical.byContradiction fun hlt =>
          hshort₁ ⟨p₁, hp1_pos, by omega, hVp1⟩
        let L₁' := L₁ - p₁
        let V₁' := rectV (prefX X dstar L₁' (by omega)) dstar (by omega)
        by_cases hshort1' : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ FullMatch1 V₁' q0
        · rcases fullMatch1_V_min_exists (by rcases hshort1' with ⟨q0, h1, hd, hf⟩; exact ⟨q0, h1, by omega, hf⟩) with
            ⟨p₁', hp1'_1, hp1'_lt, hVp1', hmin1'⟩
          have hp1'_d : p₁' ≤ dstar := by
            rcases hshort1' with ⟨q0, h1, hd, hf⟩
            exact Nat.le_trans (hmin1' q0 h1 (by omega) hf) hd
          exact two_prefix_mid_short_case hL₁ hp1_pos hp1_ge hp1_le hVp1
            (fun r hr1 hr2 => hmin1 r hr1 (by omega))
            hp1'_1 hp1'_d hVp1' (fun r hr1 hr2 => hmin1' r hr1 (by omega))
            h01 h02 h03 h12 h13 h23 L₂ hL₂ hinv.toInv2 hb0 hb1 hb2 hb3
        · rcases two_prefix_contract1 hinv hp1_ge hp1_le hVp1
              (fun r hr1 hr2 => hmin1 r hr1 (by omega)) (fun q0 h1 hd hf => hshort1' ⟨q0, h1, hd, hf⟩)
              hb0 hb1 hb2 hb3 with ⟨L₁n, L₂n, hL₁n, hL₂n, _, hlt_sum, hinvn, h0, h1, h2, h3⟩
          exact ih (L₁n + L₂n) (by omega) X hL₁n hL₂n rfl hinvn h01 h02 h03 h12 h13 h23 h0 h1 h2 h3
      · have hnomid₁ : ∀ p, 1 ≤ p → p ≤ L₁ - dstar - 1 → ¬ FullMatch1 V₁ p := fun p h1 hle hf =>
          hmid₁ ⟨p, h1, hle, hf⟩
        exact two_prefix_nomid_case hL₁ (fun p h1 hd hf => hshort₁ ⟨p, h1, hd, hf⟩)
          hnomid₁ h01 h02 h03 h12 h13 h23 L₂ hL₂ hinv.toInv2 hb0 hb1 hb2 hb3

theorem rect_longY_sub2_at_most_three {mX mY q dstar pY : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ FullMatch1 Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : FullMatch1 Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → FullMatch1 Y p → pY ≤ p)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  rcases two_prefix_of_rect_state3 hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hb0 hb1 hb2 hb3 with
    ⟨L₁, L₂, hL₁, hL₂, _, htp, h0, h1, h2, h3⟩
  exact two_prefix_at_most_three (L₁ + L₂) X hL₁ hL₂ rfl htp h01 h02 h03 h12 h13 h23 h0 h1 h2 h3


/-! ### Part B: Swap / Reverse Normalization and Master `one_sided_at_most_three` -/

private def swapSlotOm {m : Nat} : VSlot m m → VSlot m m
  | .inl i => .inr i
  | .inr j => .inl j

private theorem swapSlotOm_invol {m : Nat} (w : VSlot m m) : swapSlotOm (swapSlotOm w) = w := by
  cases w <;> rfl

private theorem pairAt_swap_om {m q : Nat} (X Y : PWord m q) (w : VSlot m m) :
    pairAt Y X (swapSlotOm w) = pairAt X Y w := by
  cases w <;> rfl

private theorem fullMatchEdge_swap_om {m q : Nat} {X Y : PWord m q}
    {a b : VSlot m m} (he : FullMatchEdge X Y a b) :
    FullMatchEdge Y X (swapSlotOm a) (swapSlotOm b) := by
  rcases he with ⟨ia, ib, p, hp0, hfm, hi, hpair⟩ |
      ⟨ja, jb, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inr (Or.inl ⟨ia, ib, p, hp0, hfm, hi, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine Or.inl ⟨ja, jb, p, hp0, hfm, hj, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨j, i, -delta, ?_, by omega, ?_⟩)
    · exact ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
        fun y hy x hx hrel' => (hfc.2 x hx y hy (by omega)).symm⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩

private theorem hasMinStarDist2_swap_om {m q dstar : Nat} {X Y : PWord m q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 Y X dstar := by
  constructor
  · rcases hmin.1 with ⟨v, hvst, hvd⟩
    cases v with
    | inl i => exact ⟨.inr i, hvst, hvd⟩
    | inr j => exact ⟨.inl j, hvst, hvd⟩
  · intro v hv
    cases v with
    | inl j => exact hmin.2 (.inr j) hv
    | inr i => exact hmin.2 (.inl i) hv

private theorem starConn_swap_om {m q : Nat} {X Y : PWord m q} {u v : VSlot m m}
    (hs : StarConn X Y u v) : StarConn Y X (swapSlotOm u) (swapSlotOm v) := by
  induction hs with
  | refl ha => exact StarConn.refl _ (by rw [pairAt_swap_om]; exact ha)
  | step _ he hst ih =>
    exact StarConn.step ih (fullMatchEdge_swap_om he) (by rw [pairAt_swap_om]; exact hst)

private theorem reach2_swap_om {m q dstar : Nat} {X Y : PWord m q} {u : VSlot m m}
    (hr : Reach2 X Y dstar u) : Reach2 Y X dstar (swapSlotOm u) := by
  induction hr with
  | shell a hnq hle =>
    refine Reach2.shell _ (by rw [pairAt_swap_om]; exact hnq) ?_
    cases a <;> exact hle
  | step a b _ he hnq ih =>
    exact Reach2.step _ _ ih (fullMatchEdge_swap_om he) (by rw [pairAt_swap_om]; exact hnq)

private theorem colorConn_swap_om {m q : Nat} {X Y : PWord m q} {c : Fin q} {u v : VSlot m m}
    (hc : ColorConn X Y c u v) :
    ColorConn Y X c (swapSlotOm u) (swapSlotOm v) := by
  induction hc with
  | refl ha => exact ColorConn.refl _ (by rw [pairAt_swap_om]; exact ha)
  | step _ he hw ih =>
    exact ColorConn.step ih (fullMatchEdge_swap_om he) (by rw [pairAt_swap_om]; exact hw)

private def revSlotOm (m : Nat) : VSlot m m → VSlot m m
  | .inl i => .inl ⟨m - 1 - i.val, by omega⟩
  | .inr j => .inr ⟨m - 1 - j.val, by omega⟩

private theorem revSlotOm_invol {m : Nat} (w : VSlot m m) : revSlotOm m (revSlotOm m w) = w := by
  cases w with
  | inl i => dsimp [revSlotOm]; congr 1; apply Fin.ext; dsimp; omega
  | inr j => dsimp [revSlotOm]; congr 1; apply Fin.ext; dsimp; omega

private theorem pairAt_reverse_om {m q : Nat} (X Y : PWord m q) (w : VSlot m m) :
    pairAt X.reverse Y.reverse (revSlotOm m w) = pairAt X Y w := by
  cases w with
  | inl i => dsimp [revSlotOm, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
  | inr j => dsimp [revSlotOm, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem fullMatchEdge_reverse_om {m q : Nat} {X Y : PWord m q} {a b : VSlot m m}
    (he : FullMatchEdge X Y a b) :
    FullMatchEdge X.reverse Y.reverse (revSlotOm m a) (revSlotOm m b) := by
  rcases he with ⟨ia, ib, p, hp0, hfm, hi, hpair⟩ |
      ⟨ja, jb, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inl ⟨⟨m - 1 - ib.val, by omega⟩, ⟨m - 1 - ia.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
      by dsimp; omega, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨⟨m - 1 - jb.val, by omega⟩, ⟨m - 1 - ja.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
      by dsimp; omega, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨⟨m - 1 - i.val, by omega⟩, ⟨m - 1 - j.val, by omega⟩, -delta, ?_, by dsimp; omega, ?_⟩)
    · constructor
      · intro _ h0; exact hfc.1 rfl (by omega)
      · intro x hx y hy hrel'
        dsimp [PWord.reverse]
        exact hfc.2 (m - 1 - x) (by omega) (m - 1 - y) (by omega) (by omega)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

private theorem hasMinStarDist2_reverse_om {m q dstar : Nat} {X Y : PWord m q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 X.reverse Y.reverse dstar := by
  have hdist : ∀ w : VSlot m m, vslotDist2 m m (revSlotOm m w) = vslotDist2 m m w := fun w => by
    cases w with
    | inl i => exact slotDist_reverse i
    | inr j => exact slotDist_reverse j
  constructor
  · rcases hmin.1 with ⟨v, hvst, hvd⟩
    exact ⟨revSlotOm m v, by rw [pairAt_reverse_om]; exact hvst, by rw [hdist]; exact hvd⟩
  · intro u hu
    have hu' : pairAt X Y (revSlotOm m u) = .star := by
      rw [← pairAt_reverse_om X Y (revSlotOm m u), revSlotOm_invol]; exact hu
    have hd := hmin.2 (revSlotOm m u) hu'
    rwa [← hdist (revSlotOm m u), revSlotOm_invol] at hd

private theorem starConn_reverse_om {m q : Nat} {X Y : PWord m q} {u v : VSlot m m}
    (hs : StarConn X Y u v) : StarConn X.reverse Y.reverse (revSlotOm m u) (revSlotOm m v) := by
  induction hs with
  | refl ha => exact StarConn.refl _ (by rw [pairAt_reverse_om]; exact ha)
  | step _ he hst ih =>
    exact StarConn.step ih (fullMatchEdge_reverse_om he) (by rw [pairAt_reverse_om]; exact hst)

private theorem reach2_reverse_om {m q dstar : Nat} {X Y : PWord m q} {u : VSlot m m}
    (hr : Reach2 X Y dstar u) : Reach2 X.reverse Y.reverse dstar (revSlotOm m u) := by
  have hdist : ∀ w : VSlot m m, vslotDist2 m m (revSlotOm m w) = vslotDist2 m m w := fun w => by
    cases w with
    | inl i => exact slotDist_reverse i
    | inr j => exact slotDist_reverse j
  induction hr with
  | shell a hnq hle =>
    exact Reach2.shell _ (by rw [pairAt_reverse_om]; exact hnq) (by rw [hdist]; exact hle)
  | step a b _ he hnq ih =>
    exact Reach2.step _ _ ih (fullMatchEdge_reverse_om he) (by rw [pairAt_reverse_om]; exact hnq)

private theorem colorConn_reverse_om {m q : Nat} {X Y : PWord m q} {c : Fin q} {u v : VSlot m m}
    (hc : ColorConn X Y c u v) :
    ColorConn X.reverse Y.reverse c (revSlotOm m u) (revSlotOm m v) := by
  induction hc with
  | refl ha => exact ColorConn.refl _ (by rw [pairAt_reverse_om]; exact ha)
  | step _ he hw ih =>
    exact ColorConn.step ih (fullMatchEdge_reverse_om he) (by rw [pairAt_reverse_om]; exact hw)

private theorem one_sided_norm_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hnoY : ∀ j : Fin m, Y j ≠ .star)
    (hXd : X ⟨dstar, by omega⟩ = .star)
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
  have hlt_d : ∀ i : Fin m, i.val < dstar → X i ≠ .star := fun i hi hst => by
    have hd := hmin.2 (.inl i) hst
    dsimp [vslotDist2, slotDist] at hd
    omega
  rcases exists_wide_cross_F_of_regime2 hd1 hm hmin hnq hsconn h01 h02 h03 h12 h13 h23
      hreach hcolconn hb0 hb1 hb2 hb3 with ⟨delta, hfc, hw⟩
  have hd_pos : 0 < delta := by
    apply Classical.byContradiction; intro hle
    dsimp [crossWidth] at hw
    let j : Nat := ((dstar : Int) - delta).toNat
    have hj : j < m := by dsimp [j]; omega
    have heq := hfc.2 dstar (by omega) j hj (by dsimp [j]; omega)
    rw [hXd] at heq
    exact hnoY ⟨j, hj⟩ heq.symm
  have hd_hi : delta ≤ (m : Int) - (dstar : Int) - 2 := by
    dsimp [crossWidth] at hw; omega
  have hstars_lt : ∀ i : Fin m, X i = .star → i.val < delta.toNat := fun i hst => by
    apply Classical.byContradiction; intro hge
    let j : Nat := i.val - delta.toNat
    have hj : j < m := by dsimp [j]; omega
    have heq := hfc.2 i.val i.isLt j hj (by dsimp [j]; omega)
    rw [hst] at heq
    exact hnoY ⟨j, hj⟩ heq.symm
  let P (k : Nat) : Prop := ∃ hk : k < m, X ⟨k, hk⟩ = .star
  have hbd : ∀ k, P k → k ≤ m - dstar - 3 := fun k ⟨hk, hst⟩ => by
    have hlt := hstars_lt ⟨k, hk⟩ hst
    dsimp [crossWidth] at hw hlt
    omega
  rcases exists_max_nat (m - dstar - 3) hbd ⟨dstar, by omega, hXd⟩ with
    ⟨i_max, ⟨him_lt, hXmax⟩, hmax⟩
  have hd_le_im : dstar ≤ i_max := hmax dstar ⟨by omega, hXd⟩
  have him_hi : i_max ≤ m - dstar - 3 := hbd i_max ⟨him_lt, hXmax⟩
  have hgt : ∀ i : Fin m, i_max < i.val → X i ≠ .star := fun i hi hst => by
    have := hmax i.val ⟨i.isLt, hst⟩; omega
  by_cases him_eq : i_max = dstar
  · subst i_max
    have huniq : ∃ u₀ : VSlot m m, ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = u₀ := by
      refine ⟨.inl ⟨dstar, by omega⟩, fun u => ⟨fun hu => ?_, fun hu => by subst hu; exact hXd⟩⟩
      cases u with
      | inr j => exact absurd hu (hnoY j)
      | inl i =>
        have h1 : ¬ i.val < dstar := fun h => hlt_d i h hu
        have h2 : ¬ dstar < i.val := fun h => hgt i h hu
        congr 1; exact Fin.ext (by dsimp; omega)
    exact single_star_at_most_three hd1 hm hmin huniq hnq h01 h02 h03 h12 h13 h23
      hreach hcolconn hb0 hb1 hb2 hb3
  · have hlt_im : dstar < i_max := by omega
    have huvz := one_sided_forces_uvz_at_imax hd1 hm hlt_im him_hi hnoY hXd hlt_d hXmax hgt
      hnq hsconn h01 h02 h03 h12 h13 h23 hreach
      (fun c hc0 hc1 hc2 hc3 u hu v hv => hcolconn c hc0 hc1 hc2 hc3 u v hu hv)
      hb0 hb1 hb2 hb3
    have hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
        ∀ u : VSlot m m, pairAt X Y u = .col c → ¬ Reach2 X Y dstar u →
          ∀ v : VSlot m m, pairAt X Y v = .col c → ColorConn X Y c u v :=
      fun c hc0 hc1 hc2 hc3 u hu _ v hv => hcolconn c hc0 hc1 hc2 hc3 u v hu hv
    rcases one_sided_X_contract_to_single_star m X Y (Nat.le_refl m) hd1 hm hd_le_im him_hi
        hnoY hXd hlt_d hXmax hgt hnq huvz hsconn h01 h02 h03 h12 h13 h23 hreach hunreach
        hb0 hb1 hb2 hb3 with ⟨mX', X', hinv', hb0', hb1', hb2', hb3'⟩
    rcases rect_Y_contract_to_min m X' Y hinv' hb0' hb1' hb2' hb3' with
      ⟨mY', Y', hinv'', hno_contract, hb0'', hb1'', hb2'', hb3''⟩
    by_cases hmYX : mY' < mX'
    · exact rect_shortY_at_most_three h01 h02 h03 h12 h13 h23 hinv'' hmYX hb0'' hb1'' hb2'' hb3''
    · by_cases hmEq : mY' = mX'
      · subst hmEq
        exact rect_state0_at_most_three h01 h02 h03 h12 h13 h23 hinv'' hb0'' hb1'' hb2'' hb3''
      · have hmXY : mX' < mY' := by omega
        by_cases hex : ∃ p : Nat, 0 < p ∧ p ≤ mY' - dstar - 2 ∧ FullMatch1 Y' p
        · rcases fullMatch1_Y_min_exists_om (L := dstar + 2)
              (by rcases hex with ⟨p, hp0, hple, hfm⟩; exact ⟨p, hp0, by omega, hfm⟩) with
            ⟨pY, hpY_pos, hpY_le, hfmY, hminY⟩
          exact rect_longY_sub2_at_most_three h01 h02 h03 h12 h13 h23 hinv'' hmXY
            hno_contract hpY_pos (by omega) hfmY (fun p hp0 hple hfm => hminY p hp0 (by omega) hfm)
            hb0'' hb1'' hb2'' hb3''
        · exact rect_state1_at_most_three h01 h02 h03 h12 h13 h23 hinv'' hmXY
            (fun p hp0 hple hfm => hex ⟨p, hp0, hple, hfm⟩) hb0'' hb1'' hb2'' hb3''

private theorem one_sided_noY_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hnoY : ∀ j : Fin m, Y j ≠ .star)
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
  rcases hmin.1 with ⟨v₀, hvst, hvd⟩
  cases v₀ with
  | inr j₀ => exact absurd hvst (hnoY j₀)
  | inl i₀ =>
    have hdis : min i₀.val (m - 1 - i₀.val) = dstar := hvd
    by_cases hid : i₀.val = dstar
    · have hXd : X ⟨dstar, by omega⟩ = .star := by
        have hidx : (⟨dstar, by omega⟩ : Fin m) = i₀ := Fin.ext hid.symm
        rw [hidx]; exact hvst
      exact one_sided_norm_at_most_three hd1 hm hmin hnq hsconn hnoY hXd
        h01 h02 h03 h12 h13 h23 hreach hcolconn hb0 hb1 hb2 hb3
    · have hiend : i₀.val = m - 1 - dstar := by omega
      have hXd_rev : X.reverse ⟨dstar, by omega⟩ = .star := by
        dsimp [PWord.reverse]
        have hidx : (⟨m - 1 - dstar, by omega⟩ : Fin m) = i₀ := Fin.ext hiend.symm
        rw [hidx]; exact hvst
      have hnq_rev : ∀ u : VSlot m m, pairAt X.reverse Y.reverse u ≠ .qmark := fun u hq => by
        rw [← revSlotOm_invol u, pairAt_reverse_om] at hq
        exact hnq (revSlotOm m u) hq
      have hsconn_rev : ∀ u v : VSlot m m,
          pairAt X.reverse Y.reverse u = .star → pairAt X.reverse Y.reverse v = .star →
          StarConn X.reverse Y.reverse u v := fun u v hu hv => by
        have hu' : pairAt X Y (revSlotOm m u) = .star := by
          rw [← pairAt_reverse_om X Y (revSlotOm m u), revSlotOm_invol]; exact hu
        have hv' : pairAt X Y (revSlotOm m v) = .star := by
          rw [← pairAt_reverse_om X Y (revSlotOm m v), revSlotOm_invol]; exact hv
        have hr := starConn_reverse_om (hsconn (revSlotOm m u) (revSlotOm m v) hu' hv')
        rwa [revSlotOm_invol, revSlotOm_invol] at hr
      have hnoY_rev : ∀ j : Fin m, Y.reverse j ≠ .star := fun j => hnoY _
      have hreach_rev : ∀ u : VSlot m m,
          (pairAt X.reverse Y.reverse u = .col c₀ ∨ pairAt X.reverse Y.reverse u = .col c₁ ∨
           pairAt X.reverse Y.reverse u = .col c₂ ∨ pairAt X.reverse Y.reverse u = .col c₃) →
          Reach2 X.reverse Y.reverse dstar u := fun u hc => by
        have hc' : pairAt X Y (revSlotOm m u) = .col c₀ ∨ pairAt X Y (revSlotOm m u) = .col c₁ ∨
            pairAt X Y (revSlotOm m u) = .col c₂ ∨ pairAt X Y (revSlotOm m u) = .col c₃ := by
          rwa [← pairAt_reverse_om X Y (revSlotOm m u), revSlotOm_invol]
        have hr := reach2_reverse_om (hreach (revSlotOm m u) hc')
        rwa [revSlotOm_invol] at hr
      have hcolconn_rev : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
          ∀ u v : VSlot m m, pairAt X.reverse Y.reverse u = .col c →
            pairAt X.reverse Y.reverse v = .col c → ColorConn X.reverse Y.reverse c u v :=
        fun c hc0 hc1 hc2 hc3 u v hu hv => by
          have hu' : pairAt X Y (revSlotOm m u) = .col c := by
            rw [← pairAt_reverse_om X Y (revSlotOm m u), revSlotOm_invol]; exact hu
          have hv' : pairAt X Y (revSlotOm m v) = .col c := by
            rw [← pairAt_reverse_om X Y (revSlotOm m v), revSlotOm_invol]; exact hv
          have hr := colorConn_reverse_om (hcolconn c hc0 hc1 hc2 hc3 (revSlotOm m u) (revSlotOm m v) hu' hv')
          rwa [revSlotOm_invol, revSlotOm_invol] at hr
      exact one_sided_norm_at_most_three hd1 hm (hasMinStarDist2_reverse_om hmin) hnq_rev hsconn_rev
        hnoY_rev hXd_rev h01 h02 h03 h12 h13 h23 hreach_rev hcolconn_rev
        (blocks2_reverse hb0) (blocks2_reverse hb1) (blocks2_reverse hb2) (blocks2_reverse hb3)

/-- **Master One-Sided Multi-Star Square Regime 2 Theorem**:
    no `?`-free `SquareRegime2BoundAt m dstar` instance (`1 ≤ d*`, `2*d* + 3 ≤ m`)
    satisfying `S ⊆ X ∨ S ⊆ Y` can admit 4 distinct blocked colours. -/
theorem one_sided_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (honesided : (∀ j : Fin m, Y j ≠ .star) ∨ (∀ i : Fin m, X i ≠ .star))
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
  rcases honesided with hnoY | hnoX
  · exact one_sided_noY_at_most_three hd1 hm hmin hnq hsconn hnoY
      h01 h02 h03 h12 h13 h23 hreach hcolconn hb0 hb1 hb2 hb3
  · have hnq_sw : ∀ u : VSlot m m, pairAt Y X u ≠ .qmark := fun u hq => by
      rw [← swapSlotOm_invol u, pairAt_swap_om] at hq
      exact hnq (swapSlotOm u) hq
    have hsconn_sw : ∀ u v : VSlot m m,
        pairAt Y X u = .star → pairAt Y X v = .star → StarConn Y X u v := fun u v hu hv => by
      have hu' : pairAt X Y (swapSlotOm u) = .star := by
        rw [← pairAt_swap_om X Y (swapSlotOm u), swapSlotOm_invol]; exact hu
      have hv' : pairAt X Y (swapSlotOm v) = .star := by
        rw [← pairAt_swap_om X Y (swapSlotOm v), swapSlotOm_invol]; exact hv
      have hs := starConn_swap_om (hsconn (swapSlotOm u) (swapSlotOm v) hu' hv')
      rwa [swapSlotOm_invol, swapSlotOm_invol] at hs
    have hreach_sw : ∀ u : VSlot m m,
        (pairAt Y X u = .col c₀ ∨ pairAt Y X u = .col c₁ ∨
         pairAt Y X u = .col c₂ ∨ pairAt Y X u = .col c₃) →
        Reach2 Y X dstar u := fun u hc => by
      have hc' : pairAt X Y (swapSlotOm u) = .col c₀ ∨ pairAt X Y (swapSlotOm u) = .col c₁ ∨
          pairAt X Y (swapSlotOm u) = .col c₂ ∨ pairAt X Y (swapSlotOm u) = .col c₃ := by
        rwa [← pairAt_swap_om X Y (swapSlotOm u), swapSlotOm_invol]
      have hr := reach2_swap_om (hreach (swapSlotOm u) hc')
      rwa [swapSlotOm_invol] at hr
    have hcolconn_sw : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
        ∀ u v : VSlot m m, pairAt Y X u = .col c → pairAt Y X v = .col c →
          ColorConn Y X c u v := fun c hc0 hc1 hc2 hc3 u v hu hv => by
      have hu' : pairAt X Y (swapSlotOm u) = .col c := by
        rw [← pairAt_swap_om X Y (swapSlotOm u), swapSlotOm_invol]; exact hu
      have hv' : pairAt X Y (swapSlotOm v) = .col c := by
        rw [← pairAt_swap_om X Y (swapSlotOm v), swapSlotOm_invol]; exact hv
      have hc := colorConn_swap_om (hcolconn c hc0 hc1 hc2 hc3 (swapSlotOm u) (swapSlotOm v) hu' hv')
      rwa [swapSlotOm_invol, swapSlotOm_invol] at hc
    exact one_sided_noY_at_most_three hd1 hm (hasMinStarDist2_swap_om hmin) hnq_sw hsconn_sw
      hnoX h01 h02 h03 h12 h13 h23 hreach_sw hcolconn_sw
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)

end WordOverlapProofs.Pair
