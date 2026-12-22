/-
  Final closure of the `?`-free one-sided multi-target (`S ⊆ X ∨ S ⊆ Y`) case of
  the equal-length blocked-colour bound (`1 ≤ d*`, `2*d* + 3 ≤ m`, `HasMinTargetDist X Y d*`).

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.OneSidedClose

namespace WordOverlapProofs.Pair

/-! ### Part 0: Small Utilities -/

private theorem exists_max_nat {P : Nat → Prop} (B : Nat)
    (hbd : ∀ n, P n → n ≤ B) (hne : ∃ n, P n) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  have haux : ∀ k, k ≤ B → (∃ n, P n ∧ B - k ≤ n) → ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
    intro k; induction k with
    | zero => rintro _ ⟨n, hn, hge⟩; exact ⟨n, hn, fun m hm => by have := hbd m hm; have := hbd n hn; omega⟩
    | succ k ih =>
      rintro hk h
      by_cases h' : ∃ n, P n ∧ B - k ≤ n
      · exact ih (by omega) h'
      · rcases h with ⟨n, hn, hge⟩
        exact ⟨n, hn, fun m hm => Classical.byContradiction fun hgt =>
          h' ⟨m, hm, by have := hbd m hm; have := hbd n hn; omega⟩⟩
  rcases hne with ⟨n₀, hn₀⟩
  exact haux B (Nat.le_refl _) ⟨n₀, hn₀, by omega⟩

private theorem fullMatch1_rectV_prefX_mono {mX q dstar L_lo L_hi p : Nat} {X : MaskedWord mX q}
    (hL_lo : dstar + 1 + L_lo ≤ mX) (hL_hi : dstar + 1 + L_hi ≤ mX) (hle : L_lo ≤ L_hi)
    (hfm : SelfOverlap (rectV (prefX X dstar L_hi hL_hi) dstar (by omega)) p) :
    SelfOverlap (rectV (prefX X dstar L_lo hL_lo) dstar (by omega)) p := fun k hk =>
  hfm k (by omega)


/-! ### Part A: Two-Prefix Contraction Framework for State 3 -/

inductive TwoPrefixReach {mX q : Nat} (X : MaskedWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) : Nat → Prop where
  | shell (k : Nat) (hk : k < L₁)
      (hsh : k ≤ dstar ∨ L₁ - dstar - 1 ≤ k ∨ (L₂ - dstar - 1 ≤ k ∧ k < L₂)) :
      TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ k
  | step (a b p L : Nat) (hL : L = L₁ ∨ L = L₂) (hLm : dstar + 1 + L ≤ mX) (hp0 : 0 < p)
      (hfm : SelfOverlap (rectV (prefX X dstar L hLm) dstar (by omega)) p)
      (ha : a < L) (hb : b < L) (hdist : a + p = b ∨ b + p = a)
      (hreach : TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ a) :
      TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ b

structure TwoPrefixInv {mX q : Nat} (X : MaskedWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hL2_ge : dstar + 1 ≤ L₂
  hstar : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar
  hnq : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ ≠ .hole
  hreach : ∀ k (hk : k < L₁),
    (X ⟨dstar + 1 + k, by omega⟩ = .col c₀ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₁ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₂ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₃) →
    TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ k

structure TwoPrefixInv2 {mX q : Nat} (X : MaskedWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hL2_ge : dstar + 1 ≤ L₂
  hstar : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar
  hnq : ∀ i : Fin (dstar + 1 + L₁), X ⟨i.val, by omega⟩ ≠ .hole
  hreach2 : ∀ k (hk : k < L₂),
    (X ⟨dstar + 1 + k, by omega⟩ = .col c₀ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₁ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₂ ∨
     X ⟨dstar + 1 + k, by omega⟩ = .col c₃) →
    TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ k

private theorem TwoPrefixInv.toInv2 {mX q dstar L₁ L₂ : Nat} {X : MaskedWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (h : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃) :
    TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃ :=
  ⟨h.hd1, h.hL2_ge, h.hstar, h.hnq, fun k hk hc => h.hreach k (by omega) hc⟩

def BlkTwo {mX q : Nat} (X : MaskedWord mX q) (dstar L₁ L₂ : Nat)
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁)
    (_hd1 : 1 ≤ dstar) (_hL2_ge : dstar + 1 ≤ L₂) (c : Fin q) : Prop :=
  (∃ s, SelfBlocks (prefX X dstar L₁ hL₁) c s) ∨
  (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks (prefX X dstar L₂ (by omega)) c s) ∨
  (∃ q₁, PseudoXYPos X L₂ dstar c q₁)

private theorem state3_gap_isolated {mX mY q dstar pY : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : OneSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ SelfOverlap Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : SelfOverlap Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → SelfOverlap Y p → pY ≤ p)
    {j : Nat} (hj : j < mY) (hj_ge : mX - dstar - 1 ≤ j) (hj_lt : j < pY) :
    ¬ (pairPosDist mX mY (.inr ⟨j, hj⟩) ≤ dstar) ∧
    (∀ v : PairPos mX mY, ¬ OverlapEdge X Y (.inr ⟨j, hj⟩) v) ∧
    ¬ ShellReach2 X Y dstar (.inr ⟨j, hj⟩) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hpY_gt : mY - (mX - dstar - 1) < pY :=
    Classical.byContradiction fun hle => hno_contract pY hpY_pos (by omega) hfmY
  have hsh : ¬ (pairPosDist mX mY (.inr ⟨j, hj⟩) ≤ dstar) := by
    intro hdis
    dsimp [pairPosDist, posDist] at hdis
    omega
  have hdeg : ∀ v : PairPos mX mY, ¬ OverlapEdge X Y (.inr ⟨j, hj⟩) v := by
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
        have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by
          have := (hinv.hstar (.inr w)).mp hw; cases this
        have hcr : delta ≤ -((mY - dstar : Nat) : Int) ∨ (dstar : Int) + 1 ≤ delta := by
          apply Classical.byContradiction
          intro hno
          let y : Nat := ((dstar : Int) - delta).toNat
          have hy : y < mY := by dsimp [y]; omega
          have heq := hfc.2 dstar (by omega) y hy (by dsimp [y]; omega)
          have hst : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
          rw [hst] at heq
          exact hnoY ⟨y, hy⟩ heq.symm
        rcases hcr with hlo | hhi
        · have := ix.isLt; omega
        · have := ix.isLt; omega
  have hnr : ¬ ShellReach2 X Y dstar (.inr ⟨j, hj⟩) := by
    intro hr
    cases hr with
    | shell _ _ hdis => exact hsh hdis
    | step a _ _ he _ => exact hdeg a (OverlapEdge.symm he)
  exact ⟨hsh, hdeg, hnr⟩

private theorem state3_gap_not_blocked_cols {mX mY q dstar pY : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : OneSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ SelfOverlap Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : SelfOverlap Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → SelfOverlap Y p → pY ≤ p)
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
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {delta : Int}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hd_ge : (dstar : Int) + 2 ≤ delta)
    (hfc : CrossOverlap X Y delta) :
    SelfOverlap (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := by
  intro k hk
  dsimp [rectV]
  have h1 := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
  have h2 := hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat)) (by omega) k (by omega) (by omega)
  exact h1.trans h2.symm

private theorem state3_blocks2_descend {mX mY q dstar pY : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : OneSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ SelfOverlap Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : SelfOverlap Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → SelfOverlap Y p → pY ≤ p)
    (hL2_lt : mY - pY < mX - dstar - 1) (hL2_ge : dstar + 2 ≤ mY - pY)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks X Y c) :
    BlkTwo X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) hinv.hd1 (by omega) c := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hmY := hinv.hmY
  let L₁ := mX - dstar - 1
  let L₂ := mY - pY
  have hL1_def : L₁ = mX - dstar - 1 := rfl
  have hL2_def : L₂ = mY - pY := rfl
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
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
      have hbC' : CrossBlocks X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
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
              prefX X dstar L₂ (by omega) i = .target ↔ i.val = dstar :=
            prefX_star (by omega) hstar_X
          have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .target := fun y hy hst => by
            cases (hinv.hstar (.inr ⟨y, hy⟩)).mp hst
          have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target :=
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
              have hdst : X ⟨dstar, by omega⟩ = .target := (hstar_X ⟨dstar, by omega⟩).mpr rfl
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
            have hdst : prefX X dstar L₂ (by omega) ⟨dstar, by omega⟩ = .target :=
              (hstar_X2 ⟨dstar, by omega⟩).mpr rfl
            exact ⟨hdst, hXcol⟩

private theorem state3_reach_proj {mX mY q dstar pY : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : OneSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ SelfOverlap Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : SelfOverlap Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → SelfOverlap Y p → pY ≤ p)
    (hL2_lt : mY - pY < mX - dstar - 1)
    {u : PairPos mX mY} (hr : ShellReach2 X Y dstar u) :
    (match u with
     | .inl i => dstar + 1 ≤ i.val →
         TwoPrefixReach X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) (i.val - dstar - 1)
     | .inr j =>
         (j.val < mX - dstar - 1 →
           TwoPrefixReach X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) j.val) ∧
         (pY ≤ j.val →
           TwoPrefixReach X dstar (mX - dstar - 1) (mY - pY) (by have := hinv.hmX; omega) (by omega) (j.val - pY))) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hmY := hinv.hmY
  let L₁ := mX - dstar - 1
  let L₂ := mY - pY
  have hL1_def : L₁ = mX - dstar - 1 := rfl
  have hL2_def : L₂ = mY - pY := rfl
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hpY_gt : mY - L₁ < pY :=
    Classical.byContradiction fun hle => hno_contract pY hpY_pos (by omega) hfmY
  have hY_to_V : ∀ {L p : Nat} (hLm : dstar + 1 + L ≤ mX), L ≤ mY → SelfOverlap Y p →
      SelfOverlap (rectV (prefX X dstar L hLm) dstar (by omega)) p := fun {L p} hLm hLY hfm k hk => by
    dsimp [rectV, prefX]
    have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have h2 := hinv.huvz.2 (dstar + 1 + (k + p)) (by omega) (k + p) (by omega) (by omega)
    exact h1.trans ((hfm k (by omega)).trans h2.symm)
  have hY_sub_V2 : ∀ {p : Nat}, pY < p → SelfOverlap Y p →
      SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) (p - pY) := fun {p} hp_gt hfm k hk => by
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
      (TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) j ↔
       TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) (j - pY)) := fun {j} hpj hjL1 => by
    have hV1p := hY_to_V (L := L₁) (by omega) (by omega) hfmY
    exact ⟨fun hrj => TwoPrefixReach.step j (j - pY) pY L₁ (Or.inl rfl) (by omega) hpY_pos hV1p hjL1 (by omega) (Or.inr (by omega)) hrj,
      fun hrsub => TwoPrefixReach.step (j - pY) j pY L₁ (Or.inl rfl) (by omega) hpY_pos hV1p (by omega) hjL1 (Or.inl (by omega)) hrsub⟩
  have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by cases (hinv.hstar (.inr w)).mp hw
  have hXd : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
  have hYY_edge : ∀ {ja jb : Fin mY} {p : Nat}, 0 < p → SelfOverlap Y p → ja.val + p = jb.val →
      (ja.val < L₁ → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) ja.val) →
      (pY ≤ ja.val → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) (ja.val - pY)) →
      (jb.val < L₁ → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) jb.val) ∧
      (pY ≤ jb.val → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) (jb.val - pY)) := by
    intro ja jb p hp0 hfmY' hj iha1 iha2
    have hp_ge : pY ≤ p := by by_cases hp_le : p ≤ mY - dstar - 2; exact hminY p hp0 hp_le hfmY'; omega
    constructor
    · intro hjb_L1
      exact TwoPrefixReach.step ja.val jb.val p L₁ (Or.inl rfl) (by omega) hp0 (hY_to_V _ (by omega) hfmY')
        (by omega) hjb_L1 (Or.inl hj) (iha1 (by omega))
    · intro hjb_pY
      by_cases hja_pY : pY ≤ ja.val
      · exact TwoPrefixReach.step (ja.val - pY) (jb.val - pY) p L₂ (Or.inr rfl) (by omega) hp0
          (hY_to_V _ (by omega) hfmY') (by omega) (by omega) (Or.inl (by omega)) (iha2 hja_pY)
      · by_cases hja_L1 : ja.val < L₁
        · by_cases hp_eq : p = pY
          · exact (by omega : jb.val - pY = ja.val) ▸ iha1 hja_L1
          · exact TwoPrefixReach.step ja.val (jb.val - pY) (p - pY) L₂ (Or.inr rfl) (by omega) (by omega)
              (hY_sub_V2 (by omega) hfmY') (by omega) (by omega) (Or.inl (by omega)) (iha1 hja_L1)
        · exact False.elim ((state3_gap_isolated hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY
            ja.isLt (by omega) (by omega)).2.1 (.inr jb)
            (Or.inr (Or.inl ⟨ja, jb, p, hp0, hfmY', hj.symm, Or.inl ⟨rfl, rfl⟩⟩)))
  have hYY_edge_bwd : ∀ {ja jb : Fin mY} {p : Nat}, 0 < p → SelfOverlap Y p → ja.val + p = jb.val →
      (jb.val < L₁ → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) jb.val) →
      (pY ≤ jb.val → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) (jb.val - pY)) →
      (ja.val < L₁ → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) ja.val) ∧
      (pY ≤ ja.val → TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) (ja.val - pY)) := by
    intro ja jb p hp0 hfmY' hj ihb1 ihb2
    have hp_ge : pY ≤ p := by by_cases hp_le : p ≤ mY - dstar - 2; exact hminY p hp0 hp_le hfmY'; omega
    constructor
    · intro hja_L1
      by_cases hjb_L1 : jb.val < L₁
      · exact TwoPrefixReach.step jb.val ja.val p L₁ (Or.inl rfl) (by omega) hp0
          (hY_to_V _ (by omega) hfmY') hjb_L1 hja_L1 (Or.inr hj) (ihb1 hjb_L1)
      · by_cases hjb_pY : pY ≤ jb.val
        · by_cases hp_eq : p = pY
          · exact (by omega : ja.val = jb.val - pY) ▸ ihb2 hjb_pY
          · exact TwoPrefixReach.step (jb.val - pY) ja.val (p - pY) L₂ (Or.inr rfl) (by omega) (by omega)
              (hY_sub_V2 (by omega) hfmY') (by omega) (by omega) (Or.inr (by omega)) (ihb2 hjb_pY)
        · exact False.elim ((state3_gap_isolated hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY
            jb.isLt (by omega) (by omega)).2.1 (.inr ja)
            (Or.inr (Or.inl ⟨ja, jb, p, hp0, hfmY', hj.symm, Or.inr ⟨rfl, rfl⟩⟩)))
    · intro hja_pY
      exact TwoPrefixReach.step (jb.val - pY) (ja.val - pY) p L₂ (Or.inr rfl) (by omega) hp0
        (hY_to_V _ (by omega) hfmY') (by omega) (by omega) (Or.inr (by omega)) (ihb2 (by omega))
  induction hr with
  | shell a _ hdis =>
    cases a with
    | inl i =>
      intro hi_ge; dsimp [pairPosDist, posDist] at hdis
      exact TwoPrefixReach.shell (i.val - dstar - 1) (by omega) (by omega)
    | inr j =>
      dsimp [pairPosDist, posDist] at hdis
      exact ⟨fun hjL1 => TwoPrefixReach.shell j.val hjL1 (by omega),
        fun hpj => TwoPrefixReach.shell (j.val - pY) (by omega) (by omega)⟩
  | step a b _ he _ ih =>
    rcases he with ⟨ia, ib, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨ja, jb, p, hp0, hfmY', hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨ix, jy, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have := single_star_no_xx_short_oc (by omega) hstar_X hp0 (by omega) hfmX
      intro _; exact TwoPrefixReach.shell (ib.val - dstar - 1) (by omega) (by omega)
    · have := single_star_no_xx_short_oc (by omega) hstar_X hp0 (by omega) hfmX
      intro _; exact TwoPrefixReach.shell (ia.val - dstar - 1) (by omega) (by omega)
    · exact hYY_edge hp0 hfmY' hj.symm ih.1 ih.2
    · exact hYY_edge_bwd hp0 hfmY' hj.symm ih.1 ih.2
    · rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc with hlo | hhi
      · exact ⟨fun _ => absurd ix.isLt (by omega), fun hpj => TwoPrefixReach.shell (jy.val - pY) (by omega) (by omega)⟩
      · have ihx := ih (by omega)
        have hr_jy : TwoPrefixReach X dstar L₁ L₂ (by omega) (by omega) jy.val := by
          by_cases hd_eq : delta = (dstar : Int) + 1
          · exact (by omega : ix.val - dstar - 1 = jy.val) ▸ ihx
          · let q0 := (delta - ((dstar : Int) + 1)).toNat
            have hVq := state3_fullMatchCross_pos_fmV hmX hmY hinv.huvz (by omega) hfc
            exact TwoPrefixReach.step (ix.val - dstar - 1) jy.val q0 L₁ (Or.inl rfl) (by omega)
              (by dsimp [q0]; omega) (fun k hk => hVq k (by omega)) (by omega) (by omega)
              (Or.inr (by dsimp [q0]; omega)) ihx
        exact ⟨fun _ => hr_jy, fun hpj => (hstep_pY hpj (by omega)).mp hr_jy⟩
    · rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc with hlo | hhi
      · intro _; exact absurd ix.isLt (by omega)
      · intro hix_ge
        have ihr := ih.1 (by omega)
        by_cases hd_eq : delta = (dstar : Int) + 1
        · exact (by omega : ix.val - dstar - 1 = jy.val).symm ▸ ihr
        · let q0 := (delta - ((dstar : Int) + 1)).toNat
          have hVq := state3_fullMatchCross_pos_fmV hmX hmY hinv.huvz (by omega) hfc
          exact TwoPrefixReach.step jy.val (ix.val - dstar - 1) q0 L₁ (Or.inl rfl) (by omega)
            (by dsimp [q0]; omega) (fun k hk => hVq k (by omega)) (by omega) (by omega)
            (Or.inl (by dsimp [q0]; omega)) ihr

private theorem two_prefix_of_rect_state3 {mX mY q dstar pY : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : OneSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ SelfOverlap Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : SelfOverlap Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → SelfOverlap Y p → pY ≤ p)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) :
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

private theorem prefX_blocks1_descend {mX q dstar L p s : Nat} {X : MaskedWord mX q}
    {c : Fin q}
    (hL : dstar + 1 + L ≤ mX)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar)
    (hp_pos : 0 < p) (hLp : dstar + 1 ≤ L - p)
    (hV : SelfOverlap (rectV (prefX X dstar L hL) dstar (by omega)) p)
    (hs_ge : p + dstar + 1 ≤ s) (hs_le : s ≤ L)
    (hb : SelfBlocks (prefX X dstar L hL) c s) :
    SelfBlocks (prefX X dstar (L - p) (by omega)) c (s - p) := by
  have hstar_1 : ∀ i : Fin (dstar + 1 + L), prefX X dstar L hL i = .target ↔ i.val = dstar := hstar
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
    have hdst : prefX X dstar (L - p) (by omega) ⟨dstar, by omega⟩ = .target :=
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

private theorem prefX_blocks1_restrict {mX q dstar L L' s : Nat} {X : MaskedWord mX q}
    {c : Fin q}
    (hL : dstar + 1 + L ≤ mX)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar)
    (hL'_ge : dstar + 1 ≤ L') (hLL' : L' ≤ L) (hs : s ≤ L')
    (hb : SelfBlocks (prefX X dstar L hL) c s) :
    SelfBlocks (prefX X dstar L' (by omega)) c s := by
  have hstar_1 : ∀ i : Fin (dstar + 1 + L), prefX X dstar L hL i = .target ↔ i.val = dstar := hstar
  rcases rect_blocks1_info (by omega) hstar_1 hb with ⟨_, _, _, hXc⟩
  refine ⟨hb.1, by omega, fun j hj => hb.2.2.1 j (by omega), ⟨dstar, by omega, Or.inl ?_⟩⟩
  exact ⟨(hstar ⟨dstar, by omega⟩).mpr rfl, hXc⟩

private theorem fullMatch1_V_contract_add {mX q dstar L₁ L₂ p₂ q0 : Nat} {X : MaskedWord mX q}
    (hL₁ : dstar + 1 + L₁ ≤ mX) (hL₂ : L₂ ≤ L₁) (hp2 : p₂ ≤ L₂)
    (hq0_min : L₁ - (L₂ - p₂) < q0)
    (hV₂ : SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂)
    (hV₁ : SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q0) :
    SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) (q0 + p₂) := by
  intro k hk
  dsimp [rectV, prefX]
  have h1 := hV₂ k (by omega)
  have h2 := hV₁ (k + p₂) (by omega)
  dsimp [rectV, prefX] at h1 h2
  have hidx1 : (⟨dstar + 1 + (k + p₂ + q0), by omega⟩ : Fin mX) =
      ⟨dstar + 1 + (k + (q0 + p₂)), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, h2, hidx1]

private theorem two_prefix_no_gap_reach {mX q dstar L₁ L₂ : Nat} {X : MaskedWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {x lo hi : Nat}
    (_hd1 : 1 ≤ dstar) (hL2_ge : dstar + 1 ≤ L₂) (hd_le_lo : dstar + 1 ≤ lo) (hhi_le1 : hi ≤ L₁ - dstar - 1)
    (hstep1 : ∀ q₀, 0 < q₀ → q₀ < L₁ →
      SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q₀ → hi ≤ q₀ ∧ L₁ - lo ≤ q₀)
    (hstep2 : hi ≤ L₂ - dstar - 1 → ∀ q₀, 0 < q₀ → q₀ < L₂ →
      SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) q₀ → hi ≤ q₀ ∧ L₂ - lo ≤ q₀)
    (hlo : lo ≤ x) (hhi : x < hi) (hno2 : L₂ ≤ lo ∨ hi ≤ L₂ - dstar - 1) :
    ¬ TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ x := by
  intro hrx
  cases hrx with
  | shell _ _ hsh => rcases hno2 with h | h <;> omega
  | step u _ q₀ L hL hLm hq0 hfq hu hx hdist _ =>
    rcases hL with rfl | rfl
    · have := hstep1 q₀ hq0 (by omega) hfq; rcases hdist with h | h <;> omega
    · rcases hno2 with h | h
      · omega
      · have := hstep2 h q₀ hq0 (by omega) hfq; rcases hdist with h1 | h1 <;> omega

private theorem two_prefix_reach_descend1 {mX q dstar L₁ L₂ p₁ : Nat} {X : MaskedWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hV₁ : SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin₁ : ∀ r, 0 < r → r < L₁ → SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    {k : Nat} (hr : TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ k) :
    let M := max (L₁ - p₁) L₂
    let N := min (L₁ - p₁) L₂
    (if k < M then k else k - p₁) < M ∧
    TwoPrefixReach X dstar M N (by omega) (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)) (if k < M then k else k - p₁) := by
  intro M N
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₁' := L₁ - p₁
  let V₁ := rectV (prefX X dstar L₁ hL₁) dstar (by omega)
  have hπ_lt : ∀ {x}, x < M → (if x < M then x else x - p₁) = x := fun hx => ite_eq_left hx
  have hπ_ge : ∀ {x}, M ≤ x → (if x < M then x else x - p₁) = x - p₁ := fun hx => ite_eq_right (by omega)
  have hno_gap : ∀ x, M ≤ x → x < p₁ → ¬ TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ x := by
    intro x hge hlt hrx
    exact two_prefix_no_gap_reach (lo := M) (hi := p₁) hd1 hL2_ge (by omega) (by omega)
      (fun q0 hq0 hql hfq => have := hmin₁ q0 hq0 hql hfq; ⟨this, by omega⟩)
      (fun h _ _ _ _ => absurd (by omega : False) id) hge hlt (Or.inl (Nat.le_max_right _ _)) hrx
  have hL1'_MN : L₁' = M ∨ L₁' = N := by dsimp [M, N, L₁']; omega
  have hL2_MN : L₂ = M ∨ L₂ = N := by dsimp [M, N]; omega
  induction hr with
  | shell a ha hsh =>
    by_cases ha' : a < M
    · rw [hπ_lt ha']
      exact ⟨ha', TwoPrefixReach.shell a ha' (by dsimp [M, N] at *; omega)⟩
    · have ha_p1 : p₁ ≤ a := Classical.byContradiction fun hlt =>
        hno_gap a (by omega) (by omega) (TwoPrefixReach.shell a ha hsh)
      rw [hπ_ge (by omega : M ≤ a)]
      exact ⟨by dsimp [M] at *; omega, TwoPrefixReach.shell (a - p₁) (by dsimp [M] at *; omega) (by dsimp [M, N] at *; omega)⟩
  | step a b q₀ L hL hLm hq0 hfq ha hb hdist hprev ih =>
    have hstep_dir : ∀ {u v : Nat} (hu : u < L) (hv : v < L) (huv : u + q₀ = v)
        (hr_u : TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ u) (hr_v : TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ v)
        (ihu : TwoPrefixReach X dstar M N (by omega) (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)) (if u < M then u else u - p₁)),
        (if v < M then v else v - p₁) < M ∧
        TwoPrefixReach X dstar M N (by omega) (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)) (if v < M then v else v - p₁) := by
      intro u v hu hv huv hr_u hr_v ihu
      rcases hL with rfl | rfl
      · have hq0_ge := hmin₁ q₀ hq0 (by omega) hfq
        by_cases hu' : u < M <;> by_cases hv' : v < M
        · rw [hπ_lt hu'] at ihu; rw [hπ_lt hv']
          exact ⟨hv', TwoPrefixReach.step u v q₀ M (Or.inl rfl) (by omega) hq0
            (fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq) hu' hv'
            (by rcases hdist with h | h; exact Or.inl huv; exact Or.inl huv) ihu⟩
        · have hvp : p₁ ≤ v := Classical.byContradiction fun hlt =>
            hno_gap v (by omega) (by omega) hr_v
          rw [hπ_lt hu'] at ihu; rw [hπ_ge (by omega : M ≤ v)]
          refine ⟨by dsimp [M] at *; omega, ?_⟩
          by_cases hqp : q₀ = p₁
          · exact (by omega : v - p₁ = u) ▸ ihu
          · exact TwoPrefixReach.step u (v - p₁) (q₀ - p₁) L₁' hL1'_MN (by omega) (by omega)
              (fullMatch1_rectV_contract_sub hL₁ (by omega) hV₁ (by omega) (by omega) hfq)
              (by omega) (by omega) (Or.inl (by omega)) ihu
        · omega
        · have hup : p₁ ≤ u := Classical.byContradiction fun hlt =>
            hno_gap u (by omega) (by omega) hr_u
          rw [hπ_ge (by omega : M ≤ u)] at ihu; rw [hπ_ge (by omega : M ≤ v)]
          exact ⟨by dsimp [M] at *; omega, TwoPrefixReach.step (u - p₁) (v - p₁) q₀ L₁' hL1'_MN (by omega) hq0
            (fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq)
            (by omega) (by omega) (Or.inl (by omega)) ihu⟩
      · have huM : u < M := by omega
        have hvM : v < M := by omega
        rw [hπ_lt huM] at ihu; rw [hπ_lt hvM]
        exact ⟨hvM, TwoPrefixReach.step u v q₀ L hL2_MN (by omega) hq0 hfq hu hv (Or.inl huv) ihu⟩
    rcases hdist with hfwd | hbwd
    · exact hstep_dir ha hb hfwd hprev (TwoPrefixReach.step a b q₀ L hL hLm hq0 hfq ha hb (Or.inl hfwd) hprev) ih.2
    · have ha_back := TwoPrefixReach.step a b q₀ L hL hLm hq0 hfq ha hb (Or.inr hbwd) hprev
      rcases hL with rfl | rfl
      · have hq0_ge := hmin₁ q₀ hq0 (by omega) hfq
        by_cases ha' : a < M <;> by_cases hb' : b < M
        · rw [hπ_lt ha'] at ih; rw [hπ_lt hb']
          exact ⟨hb', TwoPrefixReach.step a b q₀ M (Or.inl rfl) (by omega) hq0
            (fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq) ha' hb' (Or.inr hbwd) ih.2⟩
        · omega
        · have hap : p₁ ≤ a := Classical.byContradiction fun hlt =>
            hno_gap a (by omega) (by omega) hprev
          rw [hπ_ge (by omega : M ≤ a)] at ih; rw [hπ_lt hb']
          refine ⟨hb', ?_⟩
          by_cases hqp : q₀ = p₁
          · exact (by omega : b = a - p₁) ▸ ih.2
          · exact TwoPrefixReach.step (a - p₁) b (q₀ - p₁) L₁' hL1'_MN (by omega) (by omega)
              (fullMatch1_rectV_contract_sub hL₁ (by omega) hV₁ (by omega) (by omega) hfq)
              (by omega) (by omega) (Or.inr (by omega)) ih.2
        · have hbp : p₁ ≤ b := Classical.byContradiction fun hlt =>
            hno_gap b (by omega) (by omega) ha_back
          rw [hπ_ge (by omega : M ≤ a)] at ih; rw [hπ_ge (by omega : M ≤ b)]
          exact ⟨by dsimp [M] at *; omega, TwoPrefixReach.step (a - p₁) (b - p₁) q₀ L₁' hL1'_MN (by omega) hq0
            (fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq)
            (by omega) (by omega) (Or.inr (by omega)) ih.2⟩
      · have haM : a < M := by omega
        have hbM : b < M := by omega
        rw [hπ_lt haM] at ih; rw [hπ_lt hbM]
        exact ⟨hbM, TwoPrefixReach.step a b q₀ L hL2_MN (by omega) hq0 hfq ha hb (Or.inr hbwd) ih.2⟩

private theorem prefX_blocks1_contract_step {mX q dstar L L_out p s : Nat} {X : MaskedWord mX q} {c : Fin q}
    (hL : dstar + 1 + L ≤ mX) (hd1 : 1 ≤ dstar) (hL_ge : dstar + 1 ≤ L)
    (hL_out_ge : dstar + 1 ≤ L_out) (hL_out_le : L_out ≤ L)
    (hstar : ∀ i : Fin (dstar + 1 + L), prefX X dstar L hL i = .target ↔ i.val = dstar)
    (hp_ge : dstar + 1 ≤ p) (hp_le : p ≤ L - dstar - 1)
    (hV : SelfOverlap (rectV (prefX X dstar L hL) dstar (by omega)) p)
    (hmin : ∀ r, 0 < r → r < L → SelfOverlap (rectV (prefX X dstar L hL) dstar (by omega)) r → p ≤ r)
    (hno_short : ∀ q0, 1 ≤ q0 → q0 ≤ dstar →
      ¬ SelfOverlap (rectV (prefX X dstar (L - p) (by omega)) dstar (by omega)) q0)
    (hgap_ok : X ⟨dstar + 1 + (p - 1), by omega⟩ = .col c → p ≤ L_out)
    (hbs : SelfBlocks (prefX X dstar L hL) c s) :
    (p ≤ L_out ∧ SelfBlocks (prefX X dstar L_out (by omega)) c p) ∨
    (p + dstar + 1 ≤ s ∧ s ≤ L ∧ SelfBlocks (prefX X dstar (L - p) (by omega)) c (s - p)) := by
  rcases rect_blocks1_info (by omega) hstar hbs with ⟨hs_le, hVs, _, hXc⟩
  have hs_ge_p : p ≤ s := by by_cases hlt : s < L; exact hmin s hbs.1 hlt hVs; omega
  by_cases hsmall : s ≤ p + dstar
  · by_cases hseq : s = p
    · subst s
      have hcol : X ⟨dstar + 1 + (p - 1), by omega⟩ = .col c := by
        dsimp [prefX] at hXc; rw [← hXc]; exact congrArg X (Fin.ext (by dsimp; omega))
      have hp_out := hgap_ok hcol
      exact Or.inl ⟨hp_out, prefX_blocks1_restrict hL hstar hL_out_ge hL_out_le hp_out hbs⟩
    · exact False.elim (hno_short (s - p) (by omega) (by omega)
        (fullMatch1_rectV_contract_sub hL (by omega) hV (by omega) (by omega) hVs))
  · exact Or.inr ⟨by omega, by omega,
      prefX_blocks1_descend hL hstar (by omega) (by omega) hV (by omega) (by omega) hbs⟩

private theorem two_prefix_contract1 {mX q dstar L₁ L₂ p₁ : Nat} {X : MaskedWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hV₁ : SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin₁ : ∀ r, 0 < r → r < L₁ → SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hno_short1' : ∀ q0, 1 ≤ q0 → q0 ≤ dstar →
      ¬ SelfOverlap (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) q0)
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
  let M := max (L₁ - p₁) L₂
  let N := min (L₁ - p₁) L₂
  have hNM : N ≤ M := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  have hcastB : ∀ {a b : Nat} (heq : a = b) (ha : dstar + 1 + a ≤ mX) (hb : dstar + 1 + b ≤ mX) {c : Fin q} {s : Nat},
      SelfBlocks (prefX X dstar a ha) c s → SelfBlocks (prefX X dstar b hb) c s := by
    intro a b heq ha hb c s h; subst heq; exact h
  have hcastP : ∀ {a b : Nat}, a = b → ∀ {c : Fin q} {q₁ : Nat},
      PseudoXYPos X a dstar c q₁ → PseudoXYPos X b dstar c q₁ := by
    intro a b heq c q₁ h; subst heq; exact h
  have hinv' : TwoPrefixInv X dstar M N (by omega) hNM c₀ c₁ c₂ c₃ := by
    refine ⟨hd1, by dsimp [N]; omega, fun i => hinv.hstar ⟨i.val, by omega⟩, fun i => hinv.hnq ⟨i.val, by omega⟩, ?_⟩
    intro k hk hc
    have hpr := two_prefix_reach_descend1 hinv hp1_ge hp1_le hV₁ hmin₁ (hinv.hreach k (by omega) hc)
    have hk' : (if k < M then k else k - p₁) = k := ite_eq_left hk
    exact hk' ▸ hpr.2
  have hdesc : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c →
      BlkTwo X dstar M N (by omega) hNM hd1 (by dsimp [N]; omega) c := by
    intro c hcmem hc
    rcases hc with ⟨s, hb1s⟩ | ⟨s, hs1, hs2, hb2s⟩ | ⟨q₁, hpos⟩
    · rcases prefX_blocks1_contract_step (L_out := M) hL₁ hd1 (by omega) (by dsimp [M]; omega) (by dsimp [M]; omega) hinv.hstar
        hp1_ge hp1_le hV₁ hmin₁ hno_short1'
        (fun hcol => Classical.byContradiction fun hgt =>
          two_prefix_no_gap_reach (lo := M) (hi := p₁) hd1 hL2_ge (by omega) (by omega)
            (fun q0 hq0 hql hfq => have := hmin₁ q0 hq0 hql hfq; ⟨this, by omega⟩)
            (fun h _ _ _ _ => absurd (by omega : False) id) (by omega) (by omega) (Or.inl (Nat.le_max_right _ _))
            (hinv.hreach (p₁ - 1) (by omega) (by
              rw [hcol]; rcases hcmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl)))))
        hb1s with ⟨_, hb'⟩ | ⟨_, _, hb'⟩
      · exact Or.inl ⟨p₁, hb'⟩
      · by_cases hle : L₂ ≤ L₁ - p₁
        · exact Or.inl ⟨s - p₁, hcastB (Nat.max_eq_left hle).symm _ _ hb'⟩
        · exact Or.inr (Or.inl ⟨s - p₁, by omega, by dsimp [N]; omega, hcastB (Nat.min_eq_left (by omega)).symm _ _ hb'⟩)
    · by_cases hle : L₂ ≤ L₁ - p₁
      · exact Or.inr (Or.inl ⟨s, hs1, by dsimp [N]; omega, hcastB (Nat.min_eq_right hle).symm _ _ hb2s⟩)
      · exact Or.inl ⟨s, hcastB (Nat.max_eq_right (by omega)).symm _ _ hb2s⟩
    · by_cases hle : L₂ ≤ L₁ - p₁
      · exact Or.inr (Or.inr ⟨q₁, hcastP (Nat.min_eq_right hle).symm hpos⟩)
      · exfalso
        have hfm1' : SelfOverlap (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) q₁ := fun k hk => by
          dsimp [rectV, prefX]
          have h := hpos.hVfm k (by omega)
          have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]; exact h
        exact hno_short1' q₁ hpos.hq1_1 hpos.hq1_d hfm1'
  exact ⟨M, N, by omega, hNM, by dsimp [N]; omega, by dsimp [M, N]; omega, hinv',
    hdesc (Or.inl rfl) hb0, hdesc (Or.inr (Or.inl rfl)) hb1,
    hdesc (Or.inr (Or.inr (Or.inl rfl))) hb2, hdesc (Or.inr (Or.inr (Or.inr rfl))) hb3⟩

/-! #### Contraction 2: Contract `L₂ → L₂' = L₂ - p₂` (when `L₂ < L₁`) -/

private theorem two_prefix_reach_descend2 {mX q dstar L₁ L₂ p₂ : Nat} {X : MaskedWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hL2_lt : L₂ < L₁)
    (hp2_ge : dstar + 1 ≤ p₂) (hp2_le : p₂ ≤ L₂ - dstar - 1)
    (hV₂ : SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂)
    (hmin₂ : ∀ r, 0 < r → r < L₂ → SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) r → p₂ ≤ r)
    (hstep1_min : ∀ q0, 0 < q0 → q0 < L₁ →
      SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q0 → L₁ - (L₂ - p₂) < q0)
    {k : Nat} (hr : TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ k) :
    (if k < L₂ - p₂ then k else if k < L₂ then k - p₂ else k) < L₁ ∧
    TwoPrefixReach X dstar L₁ (L₂ - p₂) hL₁ (by omega)
      (if k < L₂ - p₂ then k else if k < L₂ then k - p₂ else k) := by
  have hd1 := hinv.hd1
  have hL2_ge := hinv.hL2_ge
  let L₂' := L₂ - p₂
  let π : Nat → Nat := fun x => if x < L₂' then x else if x < L₂ then x - p₂ else x
  let V₁ := rectV (prefX X dstar L₁ hL₁) dstar (by omega)
  let V₂ := rectV (prefX X dstar L₂ (by omega)) dstar (by omega)
  let V₂' := rectV (prefX X dstar L₂' (by omega)) dstar (by omega)
  have hπ_lo : ∀ {x}, x < L₂' → π x = x := fun hx => ite_eq_left hx
  have hπ_mid : ∀ {x}, L₂' ≤ x → x < L₂ → π x = x - p₂ := fun {x} h1 h2 => by
    dsimp [π]; rw [ite_eq_right (by omega : ¬ x < L₂'), ite_eq_left h2]
  have hπ_hi : ∀ {x}, L₂ ≤ x → π x = x := fun {x} hx => by
    dsimp [π]; rw [ite_eq_right (by omega : ¬ x < L₂'), ite_eq_right (by omega : ¬ x < L₂)]
  have hno_gap : ∀ x, L₂' ≤ x → x < p₂ → ¬ TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ x := fun x hge hlt =>
    two_prefix_no_gap_reach (lo := L₂') (hi := p₂) hd1 hL2_ge (by omega) (by omega)
      (fun q0 hq0 hql hfq => have := hstep1_min q0 hq0 hql hfq; ⟨by omega, by omega⟩)
      (fun _ q0 hq0 hql hfq => have := hmin₂ q0 hq0 hql hfq; ⟨this, by omega⟩)
      hge hlt (Or.inr (by omega))
  have hV₂_res : ∀ {q0}, SelfOverlap V₂ q0 → SelfOverlap V₂' q0 := fun hfq =>
    fullMatch1_rectV_prefX_mono (by omega) (by omega) (by omega) hfq
  have hV₁_to_V2' : ∀ {q0}, SelfOverlap V₁ q0 → SelfOverlap V₂' q0 := fun hfq =>
    fullMatch1_rectV_prefX_mono (by omega) hL₁ (by omega) hfq
  have hV₁_sub_V2' : ∀ {q0}, L₁ - L₂' < q0 → q0 < L₁ → SelfOverlap V₁ q0 → SelfOverlap V₂' (q0 - p₂) := by
    intro q0 hqmin hqlt hfq r hr
    dsimp [V₂', rectV, prefX]
    have h1 := hfq r (by omega)
    have h2 := (hV₂ (r + (q0 - p₂)) (by omega)).symm
    dsimp [V₁, V₂, rectV, prefX] at h1 h2
    have hidx1 : (⟨dstar + 1 + (r + (q0 - p₂) + p₂), by omega⟩ : Fin mX) =
        ⟨dstar + 1 + (r + q0), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h2; rw [h1, ← h2]
  have hedge : ∀ {u v q₀ L : Nat} (hL : L = L₁ ∨ L = L₂) (hLm : dstar + 1 + L ≤ mX), 0 < q₀ →
      SelfOverlap (rectV (prefX X dstar L hLm) dstar (by omega)) q₀ →
      u < L → v < L → u + q₀ = v →
      TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ u → TwoPrefixReach X dstar L₁ L₂ hL₁ hL₂ v →
      ∃ q' L', ∃ (hL' : L' = L₁ ∨ L' = L₂') (hL'm : dstar + 1 + L' ≤ mX),
        (π u = π v) ∨ (0 < q' ∧ SelfOverlap (rectV (prefX X dstar L' hL'm) dstar (by omega)) q' ∧
          π u < L' ∧ π v < L' ∧ π u + q' = π v) := by
    intro u v q₀ L hL hLm hq0 hfq hu hv huv hru hrv
    rcases hL with rfl | rfl
    · have hq_min := hstep1_min q₀ hq0 (by omega) hfq
      by_cases hu1 : u < L₂'
      · rw [hπ_lo hu1]
        by_cases hv1 : v < L₂'
        · rw [hπ_lo hv1]; exact ⟨q₀, L, Or.inl rfl, hL₁, Or.inr ⟨hq0, hfq, hu, hv, huv⟩⟩
        · by_cases hv2 : v < L₂
          · have hvp : p₂ ≤ v := Classical.byContradiction fun h => hno_gap v (by omega) (by omega) hrv
            rw [hπ_mid (by omega) hv2]
            exact ⟨q₀ - p₂, L₂', Or.inr rfl, by omega, Or.inr ⟨by omega, hV₁_sub_V2' hq_min (by omega) hfq, hu1, by omega, by omega⟩⟩
          · rw [hπ_hi (by omega)]; exact ⟨q₀, L, Or.inl rfl, hL₁, Or.inr ⟨hq0, hfq, hu, hv, huv⟩⟩
      · by_cases hu2 : u < L₂
        · have hup : p₂ ≤ u := Classical.byContradiction fun h => hno_gap u (by omega) (by omega) hru
          rw [hπ_mid (by omega) hu2]
          by_cases hv2 : v < L₂
          · rw [hπ_mid (by omega) hv2]
            exact ⟨q₀, L₂', Or.inr rfl, by omega, Or.inr ⟨hq0, hV₁_to_V2' hfq, by omega, by omega, by omega⟩⟩
          · rw [hπ_hi (by omega)]
            exact ⟨q₀ + p₂, L, Or.inl rfl, hL₁, Or.inr ⟨by omega,
              fullMatch1_V_contract_add hL₁ hL₂ (by omega) hq_min hV₂ hfq, by omega, hv, by omega⟩⟩
        · rw [hπ_hi (by omega), hπ_hi (by omega)]
          exact ⟨q₀, L, Or.inl rfl, hL₁, Or.inr ⟨hq0, hfq, hu, hv, huv⟩⟩
    · have hq0_ge := hmin₂ q₀ hq0 (by omega) hfq
      by_cases hu1 : u < L₂' <;> by_cases hv1 : v < L₂'
      · rw [hπ_lo hu1, hπ_lo hv1]; exact ⟨q₀, L₂', Or.inr rfl, by omega, Or.inr ⟨hq0, hV₂_res hfq, hu1, hv1, huv⟩⟩
      · have hvp : p₂ ≤ v := Classical.byContradiction fun h => hno_gap v (by omega) (by omega) hrv
        rw [hπ_lo hu1, hπ_mid (by omega) hv]
        by_cases hqp : q₀ = p₂
        · exact ⟨1, L₁, Or.inl rfl, hL₁, Or.inl (by omega)⟩
        · exact ⟨q₀ - p₂, L₂', Or.inr rfl, by omega, Or.inr ⟨by omega,
            fullMatch1_rectV_contract_sub (by omega) (by omega) hV₂ (by omega) (by omega) hfq, hu1, by omega, by omega⟩⟩
      · omega
      · have hup : p₂ ≤ u := Classical.byContradiction fun h => hno_gap u (by omega) (by omega) hru
        rw [hπ_mid (by omega) hu, hπ_mid (by omega) hv]
        exact ⟨q₀, L₂', Or.inr rfl, by omega, Or.inr ⟨hq0, hV₂_res hfq, by omega, by omega, by omega⟩⟩
  have hpi_lt : ∀ x, x < L₁ → π x < L₁ := fun x hx => by
    dsimp [π]; split <;> (try split) <;> omega
  show π k < L₁ ∧ TwoPrefixReach X dstar L₁ L₂' hL₁ (by omega) (π k)
  induction hr with
  | shell a ha hsh =>
    refine ⟨hpi_lt a ha, ?_⟩
    by_cases ha1 : a < L₂'
    · rw [hπ_lo ha1]; exact TwoPrefixReach.shell a ha (by omega)
    · by_cases ha2 : a < L₂
      · have hap : p₂ ≤ a := Classical.byContradiction fun h =>
          hno_gap a (by omega) (by omega) (TwoPrefixReach.shell a ha hsh)
        rw [hπ_mid (by omega) ha2]; exact TwoPrefixReach.shell (a - p₂) (by omega) (by omega)
      · rw [hπ_hi (by omega)]; exact TwoPrefixReach.shell a ha (by omega)
  | step a b q₀ L hL hLm hq0 hfq ha hb hdist hprev ih =>
    have hrb := TwoPrefixReach.step a b q₀ L hL hLm hq0 hfq ha hb hdist hprev
    rcases hdist with hfwd | hbwd
    · rcases hedge hL hLm hq0 hfq ha hb hfwd hprev hrb with
        ⟨q', L', hL', hL'm, heq | ⟨hq', hfm', h1', h2', hadd⟩⟩
      · exact ⟨hpi_lt b (by rcases hL with rfl | rfl <;> omega), heq ▸ ih.2⟩
      · exact ⟨hpi_lt b (by rcases hL with rfl | rfl <;> omega),
          TwoPrefixReach.step (π a) (π b) q' L' hL' hL'm hq' hfm' h1' h2' (Or.inl hadd) ih.2⟩
    · rcases hedge hL hLm hq0 hfq hb ha hbwd hrb hprev with
        ⟨q', L', hL', hL'm, heq | ⟨hq', hfm', h1', h2', hadd⟩⟩
      · exact ⟨hpi_lt b (by rcases hL with rfl | rfl <;> omega), heq.symm ▸ ih.2⟩
      · exact ⟨hpi_lt b (by rcases hL with rfl | rfl <;> omega),
          TwoPrefixReach.step (π a) (π b) q' L' hL' hL'm hq' hfm' h2' h1' (Or.inr hadd) ih.2⟩

private theorem two_prefix_contract2 {mX q dstar L₁ L₂ p₂ : Nat} {X : MaskedWord mX q}
    {hL₁ : dstar + 1 + L₁ ≤ mX} {hL₂ : L₂ ≤ L₁} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : TwoPrefixInv2 X dstar L₁ L₂ hL₁ hL₂ c₀ c₁ c₂ c₃)
    (hL2_lt : L₂ < L₁)
    (hp2_ge : dstar + 1 ≤ p₂) (hp2_le : p₂ ≤ L₂ - dstar - 1)
    (hV₂ : SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂)
    (hmin₂ : ∀ r, 0 < r → r < L₂ → SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) r → p₂ ≤ r)
    (hno_short2' : ∀ q0, 1 ≤ q0 → q0 ≤ dstar →
      ¬ SelfOverlap (rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)) q0)
    (hstep1_min : ∀ q0, 0 < q0 → q0 < L₁ →
      SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q0 → L₁ - (L₂ - p₂) < q0)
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
  have hinv' : TwoPrefixInv2 X dstar L₁ L₂' hL₁ (by omega) c₀ c₁ c₂ c₃ := by
    refine ⟨hd1, hL2'_ge, hinv.hstar, hinv.hnq, ?_⟩
    · intro k hk hc
      have hpr := two_prefix_reach_descend2 hinv hL2_lt hp2_ge hp2_le hV₂ hmin₂ hstep1_min
        (hinv.hreach2 k (by omega) hc)
      have hk' : (if k < L₂ - p₂ then k else if k < L₂ then k - p₂ else k) = k :=
        ite_eq_left (by omega)
      exact hk' ▸ hpr.2
  have hdesc : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c →
      BlkTwo X dstar L₁ L₂' hL₁ (by omega) hd1 hL2'_ge c := by
    intro c hcmem hc
    rcases hc with ⟨s, hb1s⟩ | ⟨s, hs1, hs2, hb2s⟩ | ⟨q₁, hpos⟩
    · exact Or.inl ⟨s, hb1s⟩
    · have hstar_2 : ∀ i : Fin (dstar + 1 + L₂), prefX X dstar L₂ (by omega) i = .target ↔ i.val = dstar := fun i =>
        hinv.hstar ⟨i.val, by omega⟩
      rcases prefX_blocks1_contract_step (L_out := L₂') (by omega) hd1 hL2_ge hL2'_ge (by omega) hstar_2
        hp2_ge hp2_le hV₂ hmin₂ hno_short2'
        (fun hcol => Classical.byContradiction fun hgt =>
          two_prefix_no_gap_reach (lo := L₂') (hi := p₂) hd1 hL2_ge (by omega) (by omega)
            (fun q0 hq0 hql hfq => have := hstep1_min q0 hq0 hql hfq; ⟨by omega, by omega⟩)
            (fun _ q0 hq0 hql hfq => have := hmin₂ q0 hq0 hql hfq; ⟨this, by omega⟩)
            (by omega) (by omega) (Or.inr (by omega))
            (hinv.hreach2 (p₂ - 1) (by omega) (by
              rw [hcol]; rcases hcmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl)))))
        hb2s with ⟨hp2_out, hb'⟩ | ⟨_, _, hb'⟩
      · exact Or.inr (Or.inl ⟨p₂, by omega, hp2_out, hb'⟩)
      · exact Or.inr (Or.inl ⟨s - p₂, by omega, by dsimp [L₂']; omega, hb'⟩)
    · exfalso
      have hfm2' : SelfOverlap (rectV (prefX X dstar L₂' (by omega)) dstar (by omega)) q₁ := fun k hk => by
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

private theorem closeXPair_to_pref {mX q dstar L t : Nat} {X : MaskedWord mX q}
    {ca cb : Fin q} (hL : dstar + 1 + L ≤ mX) (hd1 : dstar + 1 ≤ L)
    (hp : CloseXPair X dstar t ca cb) :
    CloseXPair (prefX X dstar L hL) dstar t ca cb :=
  ⟨hp.hp1, hp.hpd, by omega, fun x hx => hp.hU x hx, hp.hca, fun k hk => hp.hUV k hk, hp.hcb⟩

private theorem pseudoXYPos_to_pref {mX q dstar L₂ L : Nat} {X : MaskedWord mX q}
    {c : Fin q} {q₁ : Nat}
    (hL : dstar + 1 + L ≤ mX) (hLL : L₂ ≤ L)
    (hp : PseudoXYPos X L₂ dstar c q₁) :
    PseudoXYPos (prefX X dstar L hL) L₂ dstar c q₁ :=
  ⟨hp.hq1_1, hp.hq1_d, hp.hL2, by omega, hp.hVc, hp.hVfm, hp.hUV⟩

private theorem two_prefix_window_blocks1_le2 {mX q dstar L s_lo s_hi : Nat} {X : MaskedWord mX q}
    (hL : dstar + 1 + L ≤ mX) (hm : 2 * dstar + 2 ≤ dstar + 1 + L)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar)
    (hlo_ge : dstar + 1 ≤ s_lo) (hhi_le : s_hi ≤ L) (hdiff : s_hi - s_lo ≤ dstar)
    {ca cb cc : Fin q}
    (ha : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ SelfBlocks (prefX X dstar L hL) ca s)
    (hb : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ SelfBlocks (prefX X dstar L hL) cb s)
    (hc : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ SelfBlocks (prefX X dstar L hL) cc s) :
    ca = cb ∨ ca = cc ∨ cb = cc := by
  let X₁ := prefX X dstar L hL
  let V₁ := rectV X₁ dstar (by omega)
  have hmin : ∀ u : PairPos (dstar + 1 + L) (dstar + 1 + L - dstar - 1),
      pairAt X₁ V₁ u = .target → dstar ≤ pairPosDist (dstar + 1 + L) (dstar + 1 + L - dstar - 1) u := by
    intro u hu
    cases u with
    | inl i => dsimp [pairPosDist, posDist]; rw [(hstar i).mp hu]; omega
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

private theorem two_prefix_window_closeXPair {mX q dstar L s_lo s_hi : Nat} {X : MaskedWord mX q}
    (hL : dstar + 1 + L ≤ mX) (hm : 2 * dstar + 2 ≤ dstar + 1 + L)
    (hstar : ∀ i : Fin (dstar + 1 + L), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar)
    (hlo_ge : dstar + 1 ≤ s_lo) (hhi_le : s_hi ≤ L) (hdiff : s_hi - s_lo ≤ dstar)
    {ca cb : Fin q} (hab : ca ≠ cb)
    (ha : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ SelfBlocks (prefX X dstar L hL) ca s)
    (hb : ∃ s, s_lo ≤ s ∧ s ≤ s_hi ∧ SelfBlocks (prefX X dstar L hL) cb s) :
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

private theorem short_blocks1_eq_of_two_prefixes {mX q dstar L_a L_b p_a p_b sa sb : Nat}
    {X : MaskedWord mX q} (hLa : dstar + 1 + L_a ≤ mX) (hLb : dstar + 1 + L_b ≤ mX)
    (hstar : ∀ i : Fin (dstar + 1 + max L_a L_b), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar)
    (hLa_ge : dstar + 1 ≤ L_a) (hLb_ge : dstar + 1 ≤ L_b)
    (hp_a1 : 1 ≤ p_a) (hp_ad : p_a ≤ dstar)
    (hVa : SelfOverlap (rectV (prefX X dstar L_a hLa) dstar (by omega)) p_a)
    (hmin_a : ∀ r, 0 < r → r < L_a → SelfOverlap (rectV (prefX X dstar L_a hLa) dstar (by omega)) r → p_a ≤ r)
    (hp_b1 : 1 ≤ p_b) (hp_bd : p_b ≤ dstar)
    (hVb : SelfOverlap (rectV (prefX X dstar L_b hLb) dstar (by omega)) p_b)
    (hmin_b : ∀ r, 0 < r → r < L_b → SelfOverlap (rectV (prefX X dstar L_b hLb) dstar (by omega)) r → p_b ≤ r)
    {a b : Fin q} (hsa1 : dstar + 1 ≤ sa) (hsb1 : dstar + 1 ≤ sb)
    (ha : SelfBlocks (prefX X dstar L_a hLa) a sa)
    (hb : SelfBlocks (prefX X dstar L_b hLb) b sb) : a = b := by
  have hst_m : ∀ i : Fin (dstar + 1 + max L_a L_b),
      prefX X dstar (max L_a L_b) (by omega) i = .target ↔ i.val = dstar := hstar
  by_cases hle : L_a ≤ L_b
  · have hstb : ∀ i : Fin (dstar + 1 + L_b), prefX X dstar L_b hLb i = .target ↔ i.val = dstar :=
      fun i => hstar ⟨i.val, by omega⟩
    have hib := single_star_short_pV_blocks1_eq (by omega) hstb
      hp_b1 hp_bd hVb (fun r hr1 hr2 => hmin_b r hr1 (by omega)) hb
    exact short_two_prefix_blocks1_eq (X := prefX X dstar (max L_a L_b) (by omega)) hst_m
      hLa_ge (by omega) (by omega) hp_b1 hp_bd hVb hsa1 ha hib.2.2.1
  · have hsta : ∀ i : Fin (dstar + 1 + L_a), prefX X dstar L_a hLa i = .target ↔ i.val = dstar :=
      fun i => hstar ⟨i.val, by omega⟩
    have hia := single_star_short_pV_blocks1_eq (by omega) hsta
      hp_a1 hp_ad hVa (fun r hr1 hr2 => hmin_a r hr1 (by omega)) ha
    exact (short_two_prefix_blocks1_eq (X := prefX X dstar (max L_a L_b) (by omega)) hst_m
      hLb_ge (by omega) (by omega) hp_a1 hp_ad hVa hsb1 hb hia.2.2.1).symm

private theorem four_colors_abr_contra {mX q dstar : Nat} {X : MaskedWord mX q}
    {A B R : Fin q → Prop}
    (hA2 : ∀ a₁ a₂ a₃, A a₁ → A a₂ → A a₃ → a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)
    (hB2 : ∀ b₁ b₂ b₃, B b₁ → B b₂ → B b₃ → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (hAp : ∀ a₁ a₂, a₁ ≠ a₂ → A a₁ → A a₂ → ∃ t, CloseXPair X dstar t a₁ a₂ ∨ CloseXPair X dstar t a₂ a₁)
    (hBp : ∀ b₁ b₂, b₁ ≠ b₂ → B b₁ → B b₂ → ∃ t, CloseXPair X dstar t b₁ b₂ ∨ CloseXPair X dstar t b₂ b₁)
    (hRA : ∀ r x y t, R r → x ≠ y → (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hR1 : ∀ r₁ r₂, R r₁ → R r₂ → r₁ = r₂)
    (hc0 : A c₀ ∨ B c₀ ∨ R c₀) (hc1 : A c₁ ∨ B c₁ ∨ R c₁)
    (hc2 : A c₂ ∨ B c₂ ∨ R c₂) (hc3 : A c₃ ∨ B c₃ ∨ R c₃) : False := by
  have swap_ord : ∀ {a}, A a ∨ B a ∨ R a → R a ∨ A a ∨ B a := fun h =>
    h.elim (Or.inr ∘ Or.inl) (fun h => h.elim (Or.inr ∘ Or.inr) Or.inl)
  rcases pigeonhole_four_1_2_2 h01 h02 h03 h12 h13 h23 hR1 hA2 hB2
      (swap_ord hc0) (swap_ord hc1) (swap_ord hc2) (swap_ord hc3) with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd⟩ |
    ⟨r, x, y, hrx, hry, hxy, hr, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · rcases hAp a b hab ha hb with ⟨tx, hp | hp⟩ <;> rcases hBp c d hcd hc hd with ⟨tu, hq | hq⟩ <;>
      rcases two_closeXPair_contra hp hq with h | h | h <;> contradiction
  · rcases hAp x y hxy hx hy with ⟨t, hp⟩
    rcases hRA r x y t hr hxy hp with h | h <;> contradiction
  · rcases hBp x y hxy hx hy with ⟨t, hp⟩
    rcases hRA r x y t hr hxy hp with h | h <;> contradiction

private theorem two_prefix_L2_induct {mX q dstar L₁ : Nat} {X : MaskedWord mX q}
    (hL₁ : dstar + 1 + L₁ ≤ mX)
    (P₁_win P₁_hi : Fin q → Prop)
    (hP1_split : ∀ {c}, (∃ s, SelfBlocks (prefX X dstar L₁ hL₁) c s) → P₁_win c ∨ P₁_hi c)
    (hP1win_le2 : ∀ a b c, P₁_win a → P₁_win b → P₁_win c → a = b ∨ a = c ∨ b = c)
    (hP1win_pair : ∀ a b, a ≠ b → P₁_win a → P₁_win b →
      ∃ t, CloseXPair X dstar t a b ∨ CloseXPair X dstar t b a)
    (hP1hi_le1 : ∀ a b, P₁_hi a → P₁_hi b → a = b)
    (hP1hi_pair : ∀ r x y t, P₁_hi r → x ≠ y →
      (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y)
    (hP1hi_P2short : ∀ {L₂ : Nat} (hL₂ : L₂ ≤ L₁) (hd1 : 1 ≤ dstar) (hL2_ge : dstar + 1 ≤ L₂)
      (hstar : ∀ i : Fin (dstar + 1 + L₁), prefX X dstar L₁ hL₁ i = .target ↔ i.val = dstar)
      {p₂₀ : Nat}, 1 ≤ p₂₀ → p₂₀ ≤ dstar →
      SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂₀ →
      (∀ r, 0 < r → r < L₂ → SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) r → p₂₀ ≤ r) →
      ∀ a b, P₁_hi a → (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks (prefX X dstar L₂ (by omega)) b s) → a = b)
    (hP1hi_P2hi : ∀ {L₂ : Nat} (hL₂ : L₂ ≤ L₁) (_hd1 : 1 ≤ dstar) (_hL2_ge : dstar + 1 ≤ L₂)
      (_hstar : ∀ i : Fin (dstar + 1 + L₁), prefX X dstar L₁ hL₁ i = .target ↔ i.val = dstar)
      {p₂ p₂' : Nat}, 0 < p₂ → dstar + 1 ≤ p₂ → p₂ ≤ L₂ - dstar - 1 →
      SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂ →
      (∀ r, 0 < r → r < L₂ → SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) r → p₂ ≤ r) →
      1 ≤ p₂' → p₂' ≤ dstar →
      SelfOverlap (rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)) p₂' →
      (∀ r, 0 < r → r < L₂ - p₂ → SelfOverlap (rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)) r → p₂' ≤ r) →
      ∀ a b, P₁_hi a → (∃ s, p₂ + dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks (prefX X dstar L₂ (by omega)) b s) → a = b)
    (hP1hi_Ppos : ∀ {L₂ : Nat} (hL₂ : L₂ ≤ L₁) (hd1 : 1 ≤ dstar) (hL2_ge : dstar + 1 ≤ L₂),
      (¬ ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p) →
      ∀ a b, P₁_hi a → (∃ q₁, PseudoXYPos X L₂ dstar b q₁) → a = b)
    (hstep1_min_cb : ∀ {L₂ : Nat} (hL₂ : L₂ ≤ L₁) (hd1 : 1 ≤ dstar) (hL2_ge : dstar + 1 ≤ L₂)
      {p₂ : Nat}, 0 < p₂ → dstar + 1 ≤ p₂ → p₂ ≤ L₂ - dstar - 1 →
      SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) p₂ →
      (∀ r, 0 < r → r < L₂ → SelfOverlap (rectV (prefX X dstar L₂ (by omega)) dstar (by omega)) r → p₂ ≤ r) →
      (¬ ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ SelfOverlap (rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)) q0) →
      L₂ < L₁ ∧ (∀ q0, 0 < q0 → q0 < L₁ →
        SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) q0 → L₁ - (L₂ - p₂) < q0))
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
    let X₂ := prefX X dstar L₂ (by omega)
    let V₂ := rectV X₂ dstar (by omega)
    have hstar₂ : ∀ i : Fin (dstar + 1 + L₂), X₂ i = .target ↔ i.val = dstar := fun i =>
      hinv.hstar ⟨i.val, by omega⟩
    have hstar₂_X : ∀ i : Fin (dstar + 1 + L₂), X ⟨i.val, by omega⟩ = .target ↔ i.val = dstar := fun i =>
      hinv.hstar ⟨i.val, by omega⟩
    have hm2 : 2 * dstar + 2 ≤ dstar + 1 + L₂ := by omega
    let P₂ (c : Fin q) := ∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks X₂ c s
    let P_pos (c : Fin q) := ∃ q₁, PseudoXYPos X L₂ dstar c q₁
    have hPpos_le1 : ∀ a b, P_pos a → P_pos b → a = b := by
      rintro a b ⟨qa, ha⟩ ⟨qb, hb⟩; exact pseudoXYPos_at_most_one ha hb
    have hPpos_pair : ∀ r x y t, P_pos r → x ≠ y →
        (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
      rintro r x y t ⟨q₁, hr⟩ hxy (hp | hp)
      · exact (pseudoXYPos_closeXPair_contra hr hp).elim Or.inr (fun h => absurd h hxy)
      · exact (pseudoXYPos_closeXPair_contra hr hp).elim Or.inl (fun h => absurd h.symm hxy)
    by_cases hshort₂ : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ SelfOverlap V₂ p
    · rcases fullMatch1_V_min_exists (by rcases hshort₂ with ⟨p, h1, hd, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
        ⟨p₂₀, hp20_1, hp20_lt, hVp20, hmin20⟩
      have hp20_d : p₂₀ ≤ dstar := by
        rcases hshort₂ with ⟨p, h1, hd, hf⟩
        exact Nat.le_trans (hmin20 p h1 (by omega) hf) hd
      have hP2_le1 : ∀ a b, P₂ a → P₂ b → a = b := by
        rintro a b ⟨sa, _, _, ha⟩ ⟨sb, _, _, hb⟩
        exact MaskedSym.col.inj
          ((single_star_short_pV_blocks1_eq hm2 hstar₂ hp20_1 hp20_d hVp20 (fun r hr1 hr2 => hmin20 r hr1 (by omega)) ha).2.2.1.symm.trans
           (single_star_short_pV_blocks1_eq hm2 hstar₂ hp20_1 hp20_d hVp20 (fun r hr1 hr2 => hmin20 r hr1 (by omega)) hb).2.2.1)
      let R (c : Fin q) := P₁_hi c ∨ P₂ c
      have hR1 : ∀ a b, R a → R b → a = b := by
        intro a b ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hP1hi_le1 _ _ ha hb
        · exact hP1hi_P2short hL₂ hd1 hL2_ge hinv.hstar hp20_1 hp20_d hVp20 (fun r hr1 hr2 => hmin20 r hr1 (by omega)) _ _ ha hb
        · exact (hP1hi_P2short hL₂ hd1 hL2_ge hinv.hstar hp20_1 hp20_d hVp20 (fun r hr1 hr2 => hmin20 r hr1 (by omega)) _ _ hb ha).symm
        · exact hP2_le1 _ _ ha hb
      have hcls : ∀ {c}, BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c → P_pos c ∨ R c ∨ P₁_win c := fun hb => by
        rcases hb with h | h | h
        · exact (hP1_split h).elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl ∘ Or.inl)
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inl h
      rcases pigeonhole_four_1_1_2 h01 h02 h03 h12 h13 h23 hPpos_le1 hR1 hP1win_le2
          (hcls hb0) (hcls hb1) (hcls hb2) (hcls hb3) with
        ⟨r, x, y, hrx, hry, hxy, hr, hx, hy⟩
      rcases hP1win_pair x y hxy hx hy with ⟨tx, hcl⟩
      have hR_pair : ∀ r x y t, R r → x ≠ y → (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
        intro r₀ x₀ y₀ t₀ hr₀ hxy₀ hcl₀
        rcases hr₀ with hhi | ⟨s, _, _, hs⟩
        · exact hP1hi_pair r₀ x₀ y₀ t₀ hhi hxy₀ hcl₀
        · rcases hcl₀ with hp | hp
          · rcases short_pV_blk0_closeXPair_contra hm2 hstar₂ hp20_1 hp20_d hVp20
              (fun q' h1 h2 => hmin20 q' h1 (by omega)) hs (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h hxy₀
          · rcases short_pV_blk0_closeXPair_contra hm2 hstar₂ hp20_1 hp20_d hVp20
              (fun q' h1 h2 => hmin20 q' h1 (by omega)) hs (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
            · exact Or.inr h
            · exact Or.inl h
            · exact absurd h.symm hxy₀
      exact (hR_pair r x y tx hr hxy hcl).elim (fun h => hrx h) (fun h => hry h)
    · by_cases hmid₂ : ∃ p, 1 ≤ p ∧ p ≤ L₂ - dstar - 1 ∧ SelfOverlap V₂ p
      · rcases fullMatch1_V_min_exists (by rcases hmid₂ with ⟨p, h1, hle, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
          ⟨p₂, hp2_pos, hp2_lt, hVp2, hmin2⟩
        have hp2_le : p₂ ≤ L₂ - dstar - 1 := by
          rcases hmid₂ with ⟨p, h1, hle, hf⟩
          exact Nat.le_trans (hmin2 p h1 (by omega) hf) hle
        have hp2_ge : dstar + 1 ≤ p₂ := Classical.byContradiction fun hlt =>
          hshort₂ ⟨p₂, hp2_pos, by omega, hVp2⟩
        let V₂' := rectV (prefX X dstar (L₂ - p₂) (by omega)) dstar (by omega)
        by_cases hshort2' : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ SelfOverlap V₂' q0
        · rcases fullMatch1_V_min_exists (by rcases hshort2' with ⟨q0, h1, hd, hf⟩; exact ⟨q0, h1, by omega, hf⟩) with
            ⟨p₂', hp2'_1, hp2'_lt, hVp2', hmin2'⟩
          have hp2'_d : p₂' ≤ dstar := by
            rcases hshort2' with ⟨q0, h1, hd, hf⟩
            exact Nat.le_trans (hmin2' q0 h1 (by omega) hf) hd
          let P₂_win (c : Fin q) := ∃ s, p₂ ≤ s ∧ s ≤ p₂ + dstar ∧ SelfBlocks X₂ c s
          let P₂_hi (c : Fin q) := ∃ s, p₂ + dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks X₂ c s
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
          have hst' : ∀ i : Fin (dstar + 1 + (L₂ - p₂)), prefX X dstar (L₂ - p₂) (by omega) i = .target ↔ i.val = dstar :=
            fun i => hinv.hstar ⟨i.val, by omega⟩
          have hm2' : 2 * dstar + 2 ≤ dstar + 1 + (L₂ - p₂) := by omega
          have hP2hi_le1 : ∀ a b, P₂_hi a → P₂_hi b → a = b := by
            rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
            have ha' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hsa1 hsa2 ha
            have hb' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hsb1 hsb2 hb
            exact MaskedSym.col.inj
              ((single_star_short_pV_blocks1_eq hm2' hst' hp2'_1 hp2'_d hVp2' (fun r hr1 hr2 => hmin2' r hr1 (by omega)) ha').2.2.1.symm.trans
               (single_star_short_pV_blocks1_eq hm2' hst' hp2'_1 hp2'_d hVp2' (fun r hr1 hr2 => hmin2' r hr1 (by omega)) hb').2.2.1)
          have hP2hi_pair : ∀ r x y t, P₂_hi r → x ≠ y →
              (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := by
            rintro r x y t ⟨s, hs1, hs2, hr⟩ hxy (hp | hp)
            · have hr' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hs1 hs2 hr
              rcases short_pV_blk0_closeXPair_contra hm2' hst' hp2'_1 hp2'_d hVp2' (fun r hr1 hr2 => hmin2' r hr1 (by omega)) hr'
                (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h hxy
            · have hr' := prefX_blocks1_descend (by omega) hstar₂ hp2_pos (by omega) hVp2 hs1 hs2 hr
              rcases short_pV_blk0_closeXPair_contra hm2' hst' hp2'_1 hp2'_d hVp2' (fun r hr1 hr2 => hmin2' r hr1 (by omega)) hr'
                (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
              · exact Or.inr h
              · exact Or.inl h
              · exact absurd h.symm hxy
          have hP2hi_Ppos : ∀ a b, P₂_hi a → P_pos b → a = b := by
            rintro a b ⟨s, hs1, hs2, ha⟩ ⟨q₁, hb⟩
            exact pseudoXYPos_eq_of_blocks1_window hm2 hstar₂ (pseudoXYPos_to_pref (by omega) (Nat.le_refl L₂) hb)
              (by omega) ha (Or.inr hVp2) (by have := hb.hq1_d; omega) (by omega)
          let R (c : Fin q) := P₁_hi c ∨ P₂_hi c ∨ P_pos c
          have hR1 : ∀ a b, R a → R b → a = b := by
            intro a b ha hb
            rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
            · exact hP1hi_le1 _ _ ha hb
            · exact hP1hi_P2hi hL₂ hd1 hL2_ge hinv.hstar hp2_pos hp2_ge hp2_le hVp2 (fun r hr1 hr2 => hmin2 r hr1 (by omega)) hp2'_1 hp2'_d hVp2' (fun r hr1 hr2 => hmin2' r hr1 (by omega)) _ _ ha hb
            · exact hP1hi_Ppos hL₂ hd1 hL2_ge hshort₂ _ _ ha hb
            · exact (hP1hi_P2hi hL₂ hd1 hL2_ge hinv.hstar hp2_pos hp2_ge hp2_le hVp2 (fun r hr1 hr2 => hmin2 r hr1 (by omega)) hp2'_1 hp2'_d hVp2' (fun r hr1 hr2 => hmin2' r hr1 (by omega)) _ _ hb ha).symm
            · exact hP2hi_le1 _ _ ha hb
            · exact hP2hi_Ppos _ _ ha hb
            · exact (hP1hi_Ppos hL₂ hd1 hL2_ge hshort₂ _ _ hb ha).symm
            · exact (hP2hi_Ppos _ _ hb ha).symm
            · exact hPpos_le1 _ _ ha hb
          have hR_pair : ∀ r x y t, R r → x ≠ y →
              (CloseXPair X dstar t x y ∨ CloseXPair X dstar t y x) → r = x ∨ r = y := fun r x y t hr hxy hcl =>
            hr.elim (fun h => hP1hi_pair r x y t h hxy hcl)
              (fun h => h.elim (fun h' => hP2hi_pair r x y t h' hxy hcl) (fun h' => hPpos_pair r x y t h' hxy hcl))
          have hcls : ∀ {c}, BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c → P₁_win c ∨ P₂_win c ∨ R c := fun hb => by
            rcases hb with h | h | h
            · exact (hP1_split h).elim Or.inl (fun hh => Or.inr (Or.inr (Or.inl hh)))
            · exact (hP2_split h).elim (Or.inr ∘ Or.inl) (fun hh => Or.inr (Or.inr (Or.inr (Or.inl hh))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          exact four_colors_abr_contra hP1win_le2 hP2win_le2 hP1win_pair hP2win_pair hR_pair
            h01 h02 h03 h12 h13 h23 hR1 (hcls hb0) (hcls hb1) (hcls hb2) (hcls hb3)
        · rcases hstep1_min_cb hL₂ hd1 hL2_ge hp2_pos hp2_ge hp2_le hVp2 (fun r hr1 hr2 => hmin2 r hr1 (by omega)) hshort2' with ⟨hL2_lt, hstep1_min⟩
          rcases two_prefix_contract2 hinv hL2_lt hp2_ge hp2_le hVp2 (fun r hr1 hr2 => hmin2 r hr1 (by omega))
              (fun q0 h1 hd hf => hshort2' ⟨q0, h1, hd, hf⟩) hstep1_min hb0 hb1 hb2 hb3 with
            ⟨L₂n, hL₂n, _, hlt_sum, hinvn, h0, h1, h2, h3⟩
          exact ih L₂n (by omega) hL₂n hinvn h0 h1 h2 h3
      · have hPpos_empty : ∀ c, ¬ P_pos c := fun c ⟨q₁, hp⟩ => by
          have hfm2 : SelfOverlap V₂ q₁ := fun k hk => by
            dsimp [V₂, rectV, X₂, prefX]
            have h := hp.hVfm k (by omega)
            have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact h
          exact hshort₂ ⟨q₁, hp.hq1_1, hp.hq1_d, hfm2⟩
        let P₂_win (c : Fin q) := ∃ s, max (dstar + 1) (L₂ - dstar) ≤ s ∧ s ≤ L₂ ∧ SelfBlocks X₂ c s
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
        have hcls : ∀ {c}, BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c → P₁_win c ∨ P₂_win c ∨ P₁_hi c := fun hb => by
          rcases hb with h | h | h
          · exact (hP1_split h).elim Or.inl (Or.inr ∘ Or.inr)
          · exact Or.inr (Or.inl (hP2_win h))
          · exact absurd h (hPpos_empty _)
        exact four_colors_abr_contra hP1win_le2 hP2_le2 hP1win_pair hP2_pair hP1hi_pair
          h01 h02 h03 h12 h13 h23 hP1hi_le1 (hcls hb0) (hcls hb1) (hcls hb2) (hcls hb3)

private theorem two_prefix_nomid_case {mX q dstar L₁ : Nat} {X : MaskedWord mX q}
    (hL₁ : dstar + 1 + L₁ ≤ mX)
    (hno_short₁ : ∀ p, 1 ≤ p → p ≤ dstar →
      ¬ SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p)
    (hnomid₁ : ∀ p, 1 ≤ p → p ≤ L₁ - dstar - 1 →
      ¬ SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p)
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
  intro L₂ hL₂ hinv hb0 hb1 hb2 hb3
  have hd1 := hinv.hd1
  have hm1 : 2 * dstar + 2 ≤ dstar + 1 + L₁ := by have := hinv.hL2_ge; omega
  exact two_prefix_L2_induct hL₁
    (fun c => ∃ s, max (dstar + 1) (L₁ - dstar) ≤ s ∧ s ≤ L₁ ∧ SelfBlocks (prefX X dstar L₁ hL₁) c s)
    (fun _ => False)
    (fun ⟨s, hbs⟩ => by
      rcases rect_blocks1_info hm1 hinv.hstar hbs with ⟨_, hVs, _, _⟩
      exact Or.inl ⟨s, Nat.max_le.mpr
        ⟨Classical.byContradiction fun hlt => hno_short₁ s hbs.1 (by omega) hVs,
         Classical.byContradiction fun hlt => hnomid₁ s hbs.1 (by omega) hVs⟩, by omega, hbs⟩)
    (fun a b c ha hb hc => two_prefix_window_blocks1_le2 hL₁ hm1 hinv.hstar (Nat.le_max_left _ _) (Nat.le_refl L₁) (by omega) ha hb hc)
    (fun a b hab ha hb => two_prefix_window_closeXPair hL₁ hm1 hinv.hstar (Nat.le_max_left _ _) (Nat.le_refl L₁) (by omega) hab ha hb)
    (fun _ _ h => False.elim h) (fun _ _ _ _ h _ _ => False.elim h)
    (fun _ _ _ _ _ _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun {L₂'} hL₂' hd1' hL2'_ge {p₂} _ hp2_ge hp2_le hVp2 _ _ => by
      have hlt : L₂' < L₁ := Classical.byContradiction fun hge => by
        have heq : L₂' = L₁ := by omega
        subst L₂'
        exact hnomid₁ p₂ (by omega) (by omega) hVp2
      exact ⟨hlt, fun q0 hq0 _ hfq => by
        have hq_big : L₁ - dstar ≤ q0 := Classical.byContradiction fun hlt0 =>
          hnomid₁ q0 hq0 (by omega) hfq
        omega⟩)
    h01 h02 h03 h12 h13 h23 L₂ hL₂ hinv hb0 hb1 hb2 hb3

private theorem two_prefix_mid_short_case {mX q dstar L₁ p₁ p₁' : Nat} {X : MaskedWord mX q}
    (hL₁ : dstar + 1 + L₁ ≤ mX)
    (hp1_pos : 0 < p₁) (hp1_ge : dstar + 1 ≤ p₁) (hp1_le : p₁ ≤ L₁ - dstar - 1)
    (hVp1 : SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hmin1 : ∀ r, 0 < r → r < L₁ → SelfOverlap (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) r → p₁ ≤ r)
    (hp1'_1 : 1 ≤ p₁') (hp1'_d : p₁' ≤ dstar)
    (hVp1' : SelfOverlap (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) p₁')
    (hmin1' : ∀ r, 0 < r → r < L₁ - p₁ → SelfOverlap (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) r → p₁' ≤ r)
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
  intro L₂ hL₂ hinv hb0 hb1 hb2 hb3
  have hd1 := hinv.hd1
  have hm1 : 2 * dstar + 2 ≤ dstar + 1 + L₁ := by have := hinv.hL2_ge; omega
  have hm1' : 2 * dstar + 2 ≤ dstar + 1 + (L₁ - p₁) := by omega
  have hstar₁' : ∀ i : Fin (dstar + 1 + (L₁ - p₁)), prefX X dstar (L₁ - p₁) (by omega) i = .target ↔ i.val = dstar :=
    fun i => hinv.hstar ⟨i.val, by omega⟩
  exact two_prefix_L2_induct hL₁
    (fun c => ∃ s, p₁ ≤ s ∧ s ≤ p₁ + dstar ∧ SelfBlocks (prefX X dstar L₁ hL₁) c s)
    (fun c => ∃ s, p₁ + dstar + 1 ≤ s ∧ s ≤ L₁ ∧ SelfBlocks (prefX X dstar L₁ hL₁) c s)
    (fun ⟨s, hbs⟩ => by
      rcases rect_blocks1_info hm1 hinv.hstar hbs with ⟨_, hVs, _, _⟩
      have hs_ge_p1 : p₁ ≤ s := by
        by_cases hlt : s < L₁
        · exact hmin1 s hbs.1 hlt hVs
        · omega
      by_cases hwin : s ≤ p₁ + dstar
      · exact Or.inl ⟨s, hs_ge_p1, hwin, hbs⟩
      · exact Or.inr ⟨s, by omega, by omega, hbs⟩)
    (fun a b c ha hb hc => two_prefix_window_blocks1_le2 hL₁ hm1 hinv.hstar hp1_ge (by omega) (by omega) ha hb hc)
    (fun a b hab ha hb => two_prefix_window_closeXPair hL₁ hm1 hinv.hstar hp1_ge (by omega) (by omega) hab ha hb)
    (by
      have hm1'_min : ∀ r, 0 < r → r < dstar + 1 + (L₁ - p₁) - dstar - 1 →
        SelfOverlap (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) r → p₁' ≤ r :=
        fun r hr1 hr2 => hmin1' r hr1 (by omega)
      rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
      have ha' := prefX_blocks1_descend hL₁ hinv.hstar hp1_pos (by omega) hVp1 hsa1 hsa2 ha
      have hb' := prefX_blocks1_descend hL₁ hinv.hstar hp1_pos (by omega) hVp1 hsb1 hsb2 hb
      exact MaskedSym.col.inj
        ((single_star_short_pV_blocks1_eq hm1' hstar₁' hp1'_1 hp1'_d hVp1' hm1'_min ha').2.2.1.symm.trans
         (single_star_short_pV_blocks1_eq hm1' hstar₁' hp1'_1 hp1'_d hVp1' hm1'_min hb').2.2.1))
    (by
      have hm1'_min : ∀ r, 0 < r → r < dstar + 1 + (L₁ - p₁) - dstar - 1 →
        SelfOverlap (rectV (prefX X dstar (L₁ - p₁) (by omega)) dstar (by omega)) r → p₁' ≤ r :=
        fun r hr1 hr2 => hmin1' r hr1 (by omega)
      rintro r x y t ⟨s, hs1, hs2, hr⟩ hxy (hp | hp)
      · have hr' := prefX_blocks1_descend hL₁ hinv.hstar hp1_pos (by omega) hVp1 hs1 hs2 hr
        rcases short_pV_blk0_closeXPair_contra hm1' hstar₁' hp1'_1 hp1'_d hVp1' hm1'_min hr'
          (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hxy
      · have hr' := prefX_blocks1_descend hL₁ hinv.hstar hp1_pos (by omega) hVp1 hs1 hs2 hr
        rcases short_pV_blk0_closeXPair_contra hm1' hstar₁' hp1'_1 hp1'_d hVp1' hm1'_min hr'
          (closeXPair_to_pref (by omega) (by omega) hp) with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h.symm hxy)
    (by
      intro L₂' hL₂' hd1' hL2'_ge hstar₁ p₂₀ hp20_1 hp20_d hVp20 hmin20 a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
      have ha' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hsa1 hsa2 ha
      exact short_blocks1_eq_of_two_prefixes (by omega) (by omega) (fun i => hstar₁ ⟨i.val, by omega⟩)
        (by omega) hL2'_ge hp1'_1 hp1'_d hVp1' (fun r hr1 hr2 => hmin1' r hr1 (by omega))
        hp20_1 hp20_d hVp20 (fun r hr1 hr2 => hmin20 r hr1 (by omega)) (by omega) hsb1 ha' hb)
    (by
      intro L₂' hL₂' hd1' hL2'_ge hstar₁ p₂ p₂' hp2_pos _ _ hVp2 _ hp2'_1 hp2'_d hVp2' hmin2' a b
        ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
      have ha' := prefX_blocks1_descend hL₁ hstar₁ hp1_pos (by omega) hVp1 hsa1 hsa2 ha
      have hstar₂' : ∀ i : Fin (dstar + 1 + L₂'), prefX X dstar L₂' (by omega) i = .target ↔ i.val = dstar :=
        fun i => hstar₁ ⟨i.val, by omega⟩
      have hb' := prefX_blocks1_descend (L := L₂') (by omega) hstar₂' hp2_pos (by omega) hVp2 (by omega) (by omega) hb
      exact short_blocks1_eq_of_two_prefixes (by omega) (by omega) (fun i => hstar₁ ⟨i.val, by omega⟩)
        (by omega) (by omega) hp1'_1 hp1'_d hVp1' (fun r hr1 hr2 => hmin1' r hr1 (by omega))
        hp2'_1 hp2'_d hVp2' (fun r hr1 hr2 => hmin2' r hr1 (by omega)) (by omega) (by omega) ha' hb')
    (by
      intro L₂' hL₂' hd1' hL2'_ge hshort₂' a b ⟨sa, hsa1, hsa2, ha⟩ ⟨q₁, hb⟩
      have hL1'_lt : L₁ - p₁ < L₂' := Classical.byContradiction fun hge =>
        hshort₂' ⟨p₁', hp1'_1, hp1'_d, fun k hk => hVp1' k (by omega)⟩
      exact pseudoXYPos_eq_of_blocks1_window hm1 hinv.hstar (pseudoXYPos_to_pref hL₁ hL₂' hb) (by omega)
        ha (Or.inr hVp1) (by have := hb.hq1_d; omega) (by omega))
    (by
      intro L₂' hL₂' hd1' hL2'_ge p₂ hp2_pos _ _ hVp2 hmin2 hshort2'
      have hL2_lt : L₂' < L₁ := Classical.byContradiction fun hge => by
        have heq : L₂' = L₁ := by omega
        subst L₂'
        exact hshort2' ⟨p₁', hp1'_1, hp1'_d, by
          have hidx : p₁ = p₂ := Nat.le_antisymm
            (hmin1 p₂ hp2_pos (by omega) hVp2) (hmin2 p₁ hp1_pos (by omega) hVp1)
          subst p₂; exact hVp1'⟩
      have hL1'_lt_L2' : L₁ - p₁ < L₂' - p₂ := Classical.byContradiction fun hge =>
        hshort2' ⟨p₁', hp1'_1, hp1'_d, fun k hk => hVp1' k (by omega)⟩
      exact ⟨hL2_lt, fun q0 hq0 _ hfq => by have := hmin1 q0 hq0 (by omega) hfq; omega⟩)
    h01 h02 h03 h12 h13 h23 L₂ hL₂ hinv hb0 hb1 hb2 hb3

private theorem two_prefix_at_most_three :
    ∀ (n : Nat) {mX q dstar L₁ L₂ : Nat} (X : MaskedWord mX q)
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
    have hstar₁ : ∀ i : Fin (dstar + 1 + L₁), X₁ i = .target ↔ i.val = dstar := hinv.hstar
    have hm1 : 2 * dstar + 2 ≤ dstar + 1 + L₁ := by omega
    by_cases hshort₁ : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ SelfOverlap V₁ p
    · rcases fullMatch1_V_min_exists (by rcases hshort₁ with ⟨p, h1, hd, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
        ⟨p₀, hp0_1, hp0_lt, hVp0, hmin0⟩
      have hp0_d : p₀ ≤ dstar := by
        rcases hshort₁ with ⟨p, h1, hd, hf⟩
        exact Nat.le_trans (hmin0 p h1 (by omega) hf) hd
      have hP1_le1 : ∀ a b, (∃ s, SelfBlocks X₁ a s) → (∃ s, SelfBlocks X₁ b s) → a = b := by
        rintro a b ⟨sa, ha⟩ ⟨sb, hb⟩
        have hia := single_star_short_pV_blocks1_eq hm1 hstar₁ hp0_1 hp0_d hVp0 hmin0 ha
        have hib := single_star_short_pV_blocks1_eq hm1 hstar₁ hp0_1 hp0_d hVp0 hmin0 hb
        exact MaskedSym.col_inj (hia.2.2.1.symm.trans hib.2.2.1)
      have hP2_to_P1 : ∀ a b, (∃ s, SelfBlocks X₁ a s) →
          (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks X₂ b s) → a = b := by
        rintro a b ⟨sa, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
        have hia := single_star_short_pV_blocks1_eq hm1 hstar₁ hp0_1 hp0_d hVp0 hmin0 ha
        exact (short_two_prefix_blocks1_eq (X := X₁) hstar₁ hL2_ge hL₂ (by omega)
          hp0_1 hp0_d hVp0 hsb1 hb hia.2.2.1).symm
      have hP2_le1 : ∀ a b, (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks X₂ a s) →
          (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks X₂ b s) → a = b := by
        rintro a b ⟨sa, hsa1, hsa2, ha⟩ ⟨sb, hsb1, hsb2, hb⟩
        have hns : (X₁ ⟨dstar - p₀, by omega⟩ : MaskedSym q) ≠ .target := fun h => by
          have := (hstar₁ ⟨dstar - p₀, by omega⟩).mp h; dsimp at this; omega
        have hnq : (X₁ ⟨dstar - p₀, by omega⟩ : MaskedSym q) ≠ .hole := hinv.hnq ⟨dstar - p₀, by omega⟩
        cases hxc : X₁ ⟨dstar - p₀, by omega⟩ with
        | target => exact absurd hxc hns
        | hole => exact absurd hxc hnq
        | col cX =>
          exact (short_two_prefix_blocks1_eq (X := X₁) hstar₁ hL2_ge hL₂ (by omega)
            hp0_1 hp0_d hVp0 hsa1 ha hxc).trans
            (short_two_prefix_blocks1_eq (X := X₁) hstar₁ hL2_ge hL₂ (by omega)
              hp0_1 hp0_d hVp0 hsb1 hb hxc).symm
      let P₁₂ (c : Fin q) := (∃ s, SelfBlocks X₁ c s) ∨ (∃ s, dstar + 1 ≤ s ∧ s ≤ L₂ ∧ SelfBlocks X₂ c s)
      let P_pos (c : Fin q) := ∃ q₁, PseudoXYPos X L₂ dstar c q₁
      have hcls : ∀ {c}, BlkTwo X dstar L₁ L₂ hL₁ hL₂ hd1 hL2_ge c → P₁₂ c ∨ P_pos c ∨ False :=
        fun hb => hb.elim (Or.inl ∘ Or.inl) (fun h => h.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inl))
      rcases pigeonhole_four_1_1_2 h01 h02 h03 h12 h13 h23
          (fun a b ha hb => by
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact hP1_le1 _ _ ha hb
            · exact hP2_to_P1 _ _ ha hb
            · exact (hP2_to_P1 _ _ hb ha).symm
            · exact hP2_le1 _ _ ha hb)
          (fun a b ⟨qa, ha⟩ ⟨qb, hb⟩ => pseudoXYPos_at_most_one ha hb)
          (fun _ _ _ h => False.elim h)
          (hcls hb0) (hcls hb1) (hcls hb2) (hcls hb3) with ⟨_, _, _, _, _, _, _, h, _⟩
      exact h
    · by_cases hmid₁ : ∃ p, 1 ≤ p ∧ p ≤ L₁ - dstar - 1 ∧ SelfOverlap V₁ p
      · rcases fullMatch1_V_min_exists (by rcases hmid₁ with ⟨p, h1, hle, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
          ⟨p₁, hp1_pos, hp1_lt, hVp1, hmin1⟩
        have hp1_le : p₁ ≤ L₁ - dstar - 1 := by
          rcases hmid₁ with ⟨p, h1, hle, hf⟩
          exact Nat.le_trans (hmin1 p h1 (by omega) hf) hle
        have hp1_ge : dstar + 1 ≤ p₁ := Classical.byContradiction fun hlt =>
          hshort₁ ⟨p₁, hp1_pos, by omega, hVp1⟩
        let L₁' := L₁ - p₁
        let V₁' := rectV (prefX X dstar L₁' (by omega)) dstar (by omega)
        by_cases hshort1' : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ SelfOverlap V₁' q0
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
      · have hnomid₁ : ∀ p, 1 ≤ p → p ≤ L₁ - dstar - 1 → ¬ SelfOverlap V₁ p := fun p h1 hle hf =>
          hmid₁ ⟨p, h1, hle, hf⟩
        exact two_prefix_nomid_case hL₁ (fun p h1 hd hf => hshort₁ ⟨p, h1, hd, hf⟩)
          hnomid₁ h01 h02 h03 h12 h13 h23 L₂ hL₂ hinv.toInv2 hb0 hb1 hb2 hb3

theorem rect_longY_sub2_at_most_three {mX mY q dstar pY : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hinv : OneSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_contract : ∀ p : Nat, 0 < p → p ≤ mY - (mX - dstar - 1) → ¬ SelfOverlap Y p)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - dstar - 2) (hfmY : SelfOverlap Y pY)
    (hminY : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → SelfOverlap Y p → pY ≤ p)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  rcases two_prefix_of_rect_state3 hinv hmXY hno_contract hpY_pos hpY_le hfmY hminY hb0 hb1 hb2 hb3 with
    ⟨L₁, L₂, hL₁, hL₂, _, htp, h0, h1, h2, h3⟩
  exact two_prefix_at_most_three (L₁ + L₂) X hL₁ hL₂ rfl htp h01 h02 h03 h12 h13 h23 h0 h1 h2 h3


/-! ### Part B: Swap / Reverse Normalization and Master `one_sided_at_most_three` -/

private theorem one_sided_norm_at_most_three {m q dstar : Nat} {X Y : MaskedWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinTargetDist X Y dstar)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hnoY : ∀ j : Fin m, Y j ≠ .target)
    (hXd : X ⟨dstar, by omega⟩ = .target)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : PairPos m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have hlt_d : ∀ i : Fin m, i.val < dstar → X i ≠ .target := fun i hi hst => by
    have hd := hmin.2 (.inl i) hst
    dsimp [pairPosDist, posDist] at hd
    omega
  rcases exists_wide_cross_of_bound hd1 hm hmin hnq hsconn h01 h02 h03 h12 h13 h23
      hreach hcolconn hb0 hb1 hb2 hb3 with ⟨delta, hfc, hw⟩
  have hd_pos : 0 < delta := by
    apply Classical.byContradiction; intro hle
    dsimp [overlapWidth] at hw
    let j : Nat := ((dstar : Int) - delta).toNat
    have hj : j < m := by dsimp [j]; omega
    have heq := hfc.2 dstar (by omega) j hj (by dsimp [j]; omega)
    rw [hXd] at heq
    exact hnoY ⟨j, hj⟩ heq.symm
  have hd_hi : delta ≤ (m : Int) - (dstar : Int) - 2 := by
    dsimp [overlapWidth] at hw; omega
  have hstars_lt : ∀ i : Fin m, X i = .target → i.val < delta.toNat := fun i hst => by
    apply Classical.byContradiction; intro hge
    let j : Nat := i.val - delta.toNat
    have hj : j < m := by dsimp [j]; omega
    have heq := hfc.2 i.val i.isLt j hj (by dsimp [j]; omega)
    rw [hst] at heq
    exact hnoY ⟨j, hj⟩ heq.symm
  let P (k : Nat) : Prop := ∃ hk : k < m, X ⟨k, hk⟩ = .target
  have hbd : ∀ k, P k → k ≤ m - dstar - 3 := fun k ⟨hk, hst⟩ => by
    have hlt := hstars_lt ⟨k, hk⟩ hst
    dsimp [overlapWidth] at hw hlt
    omega
  rcases exists_max_nat (m - dstar - 3) hbd ⟨dstar, by omega, hXd⟩ with
    ⟨i_max, ⟨him_lt, hXmax⟩, hmax⟩
  have hd_le_im : dstar ≤ i_max := hmax dstar ⟨by omega, hXd⟩
  have him_hi : i_max ≤ m - dstar - 3 := hbd i_max ⟨him_lt, hXmax⟩
  have hgt : ∀ i : Fin m, i_max < i.val → X i ≠ .target := fun i hi hst => by
    have := hmax i.val ⟨i.isLt, hst⟩; omega
  have huvz := one_sided_forces_uvz_at_imax hd1 hm hd_le_im him_hi hnoY hXd hlt_d hXmax hgt
    hnq hsconn h01 h02 h03 h12 h13 h23 hreach
    (fun c hc0 hc1 hc2 hc3 u hu v hv => hcolconn c hc0 hc1 hc2 hc3 u v hu hv)
    hb0 hb1 hb2 hb3
  have hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u : PairPos m m, pairAt X Y u = .col c → ¬ ShellReach2 X Y dstar u →
        ∀ v : PairPos m m, pairAt X Y v = .col c → ColorConn X Y c u v :=
    fun c hc0 hc1 hc2 hc3 u hu _ v hv => hcolconn c hc0 hc1 hc2 hc3 u v hu hv
  rcases one_sided_X_contract_to_single_star m X Y (Nat.le_refl m) hd1 hm hd_le_im him_hi
      hnoY hXd hlt_d hXmax hgt hnq huvz hsconn h01 h02 h03 h12 h13 h23 hreach hunreach
      hb0 hb1 hb2 hb3 with ⟨mX', X', hinv', hb0', hb1', hb2', hb3'⟩
  rcases rect_Y_contract_to_min m X' Y hinv' hb0' hb1' hb2' hb3' with
    ⟨mY', Y', hinv'', hno_contract, hb0'', hb1'', hb2'', hb3''⟩
  by_cases hmYX : mY' ≤ mX'
  · exact rect_shortY_at_most_three h01 h02 h03 h12 h13 h23 hinv'' hmYX hb0'' hb1'' hb2'' hb3''
  · have hmXY : mX' < mY' := by omega
    by_cases hex : ∃ p : Nat, 0 < p ∧ p ≤ mY' - dstar - 2 ∧ SelfOverlap Y' p
    · rcases fullMatch1_V_min_exists
          (by rcases hex with ⟨p, hp0, hple, hfm⟩; exact ⟨p, hp0, by omega, hfm⟩) with
        ⟨pY, hpY_pos, hpY_lt, hfmY, hminY⟩
      have hpY_le : pY ≤ mY' - dstar - 2 := by
        rcases hex with ⟨p, hp0, hple, hfm⟩; exact Nat.le_trans (hminY p hp0 (by omega) hfm) hple
      exact rect_longY_sub2_at_most_three h01 h02 h03 h12 h13 h23 hinv'' hmXY
        hno_contract hpY_pos hpY_le hfmY (fun p hp0 hple hfm => hminY p hp0 (by omega) hfm)
        hb0'' hb1'' hb2'' hb3''
    · rcases rect_state1_reduce_to_square hinv'' hmXY
          (fun p hp0 hple hfm => hex ⟨p, hp0, hple, hfm⟩) hb0'' hb1'' hb2'' hb3'' with
        ⟨Y_sq, hinv_sq, hb0_sq, hb1_sq, hb2_sq, hb3_sq⟩
      exact rect_shortY_at_most_three h01 h02 h03 h12 h13 h23 hinv_sq (Nat.le_refl _)
        hb0_sq hb1_sq hb2_sq hb3_sq

private theorem one_sided_noY_at_most_three {m q dstar : Nat} {X Y : MaskedWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinTargetDist X Y dstar)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hnoY : ∀ j : Fin m, Y j ≠ .target)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : PairPos m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  rcases hmin.1 with ⟨v₀, hvst, hvd⟩
  cases v₀ with
  | inr j₀ => exact absurd hvst (hnoY j₀)
  | inl i₀ =>
    have hdis : min i₀.val (m - 1 - i₀.val) = dstar := hvd
    by_cases hid : i₀.val = dstar
    · have hXd : X ⟨dstar, by omega⟩ = .target := by
        have hidx : (⟨dstar, by omega⟩ : Fin m) = i₀ := Fin.ext hid.symm
        rw [hidx]; exact hvst
      exact one_sided_norm_at_most_three hd1 hm hmin hnq hsconn hnoY hXd
        h01 h02 h03 h12 h13 h23 hreach hcolconn hb0 hb1 hb2 hb3
    · have hiend : i₀.val = m - 1 - dstar := by omega
      have hXd_rev : X.reverse ⟨dstar, by omega⟩ = .target := by
        dsimp [MaskedWord.reverse]
        have hidx : (⟨m - 1 - dstar, by omega⟩ : Fin m) = i₀ := Fin.ext hiend.symm
        rw [hidx]; exact hvst
      have hpair_r : ∀ u : PairPos m m, pairAt X.reverse Y.reverse u = pairAt X Y u.rev := fun u => by
        have h := pairAt_rev X Y u.rev; rwa [u.rev_invol] at h
      have hnq_rev : ∀ u : PairPos m m, pairAt X.reverse Y.reverse u ≠ .hole := fun u hq => by
        rw [hpair_r] at hq; exact hnq u.rev hq
      have hsconn_rev : ∀ u v : PairPos m m,
          pairAt X.reverse Y.reverse u = .target → pairAt X.reverse Y.reverse v = .target →
          TargetConn X.reverse Y.reverse u v := fun u v hu hv => by
        rw [hpair_r] at hu hv
        simpa using (hsconn u.rev v.rev hu hv).rev
      have hnoY_rev : ∀ j : Fin m, Y.reverse j ≠ .target := fun _ => hnoY _
      have hreach_rev : ∀ u : PairPos m m,
          (pairAt X.reverse Y.reverse u = .col c₀ ∨ pairAt X.reverse Y.reverse u = .col c₁ ∨
           pairAt X.reverse Y.reverse u = .col c₂ ∨ pairAt X.reverse Y.reverse u = .col c₃) →
          ShellReach2 X.reverse Y.reverse dstar u := fun u hc => by
        rw [hpair_r] at hc
        simpa using (hreach u.rev hc).rev
      have hcolconn_rev : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
          ∀ u v : PairPos m m, pairAt X.reverse Y.reverse u = .col c →
            pairAt X.reverse Y.reverse v = .col c → ColorConn X.reverse Y.reverse c u v :=
        fun c hc0 hc1 hc2 hc3 u v hu hv => by
          rw [hpair_r] at hu hv
          simpa using (hcolconn c hc0 hc1 hc2 hc3 u.rev v.rev hu hv).rev
      exact one_sided_norm_at_most_three hd1 hm hmin.rev hnq_rev hsconn_rev
        hnoY_rev hXd_rev h01 h02 h03 h12 h13 h23 hreach_rev hcolconn_rev
        (blocks2_reverse hb0) (blocks2_reverse hb1) (blocks2_reverse hb2) (blocks2_reverse hb3)

/-- **Master One-Sided Multi-Target Equal-Length Blocked-Colour Theorem**:
    no `?`-free `EqLenBlockedBoundAt m dstar` instance (`1 ≤ d*`, `2*d* + 3 ≤ m`)
    satisfying `S ⊆ X ∨ S ⊆ Y` can admit 4 distinct blocked colours. -/
theorem one_sided_at_most_three {m q dstar : Nat} {X Y : MaskedWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinTargetDist X Y dstar)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (honesided : (∀ j : Fin m, Y j ≠ .target) ∨ (∀ i : Fin m, X i ≠ .target))
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : PairPos m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : PairPos m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  rcases honesided with hnoY | hnoX
  · exact one_sided_noY_at_most_three hd1 hm hmin hnq hsconn hnoY
      h01 h02 h03 h12 h13 h23 hreach hcolconn hb0 hb1 hb2 hb3
  · have hpair_s : ∀ u : PairPos m m, pairAt Y X u = pairAt X Y u.swap := fun u => by
      have h := pairAt_swap X Y u.swap; rwa [u.swap_invol] at h
    have hnq_sw : ∀ u : PairPos m m, pairAt Y X u ≠ .hole := fun u hq => by
      rw [hpair_s] at hq; exact hnq u.swap hq
    have hsconn_sw : ∀ u v : PairPos m m,
        pairAt Y X u = .target → pairAt Y X v = .target → TargetConn Y X u v := fun u v hu hv => by
      rw [hpair_s] at hu hv
      simpa using (hsconn u.swap v.swap hu hv).swap
    have hreach_sw : ∀ u : PairPos m m,
        (pairAt Y X u = .col c₀ ∨ pairAt Y X u = .col c₁ ∨
         pairAt Y X u = .col c₂ ∨ pairAt Y X u = .col c₃) →
        ShellReach2 Y X dstar u := fun u hc => by
      rw [hpair_s] at hc
      simpa using (hreach u.swap hc).swap
    have hcolconn_sw : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
        ∀ u v : PairPos m m, pairAt Y X u = .col c → pairAt Y X v = .col c →
          ColorConn Y X c u v := fun c hc0 hc1 hc2 hc3 u v hu hv => by
      rw [hpair_s] at hu hv
      simpa using (hcolconn c hc0 hc1 hc2 hc3 u.swap v.swap hu hv).swap
    exact one_sided_noY_at_most_three hd1 hm hmin.swap hnq_sw hsconn_sw
      hnoX h01 h02 h03 h12 h13 h23 hreach_sw hcolconn_sw
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)

end WordOverlapProofs.Pair
