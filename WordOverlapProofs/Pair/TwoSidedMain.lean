/-
  Purpose:
    Master arbitrary-length two-sided blocked-colour reduction and bridges to
    `3`-degeneracy of the forced conflict graph `G_2(M)` and pair-correlation
    `4`-saturation.

  Main exports:
    `two_sided_false`, `eq_len_blocked_bound`, `g2_three_degenerate_proved`,
    `pair_saturation_q4_proved`.

  Key idea:
    Induct on `mX + mY`: multi-target pairs (`|S| ≥ 3`) either terminate in the
    short boundary-shell bound or contract under `multi_target_trigger`, while
    `1+1` pairs close directly via `two_sided_11_false`. Combine with
    `eq_words_false` and `one_sided_at_most_three` to discharge the bridges in
    `ShellBridge`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.MultiTarget
import WordOverlapProofs.Pair.MultiTargetSelfPeriod
import WordOverlapProofs.Pair.FactorExcision
import WordOverlapProofs.Pair.MultiTargetDoubleShift
import WordOverlapProofs.Pair.TwoSidedPair11
import WordOverlapProofs.Pair.OneSidedMain
import WordOverlapProofs.Pair.ShellBridge

namespace WordOverlapProofs.Pair

section TwoSidedMainHelpers

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {D : Distinct4 q}

private theorem anyRectTrigger_step
    (hinv : TwoSidedInv X Y dstar D) (hmy : mY ≤ mX)
    (htrig : AnyMultiTargetTrigger X Y dstar) :
    False ∨ ∃ (mX' mY' : Nat) (X' : MaskedWord mX' q) (Y' : MaskedWord mY' q),
      mX' + mY' < mX + mY ∧ TwoSidedInv X' Y' dstar D := by
  have swap_r1 : ∀ {U : MaskedWord mY q} {V : MaskedWord mX q},
      TwoSidedInv U V dstar D → SelfPeriodPrefixTrigger U V dstar →
      False ∨ ∃ (mX' mY' : Nat) (X' : MaskedWord mX' q) (Y' : MaskedWord mY' q),
        mX' + mY' < mX + mY ∧ TwoSidedInv X' Y' dstar D := by
    intro U V hU ht
    rcases self_period_prefix_contract hU ht with hf | ⟨mY', mX', Y', X', hlt, hinv'⟩
    · exact Or.inl hf
    · exact Or.inr ⟨mY', mX', Y', X', by omega, hinv'⟩
  rcases htrig with h1 | h2 | h5 | h3 | h4s | h1yx
  · exact self_period_prefix_contract hinv h1
  · exact embedded_cross_contract hinv h2
  · exact straddling_cross_contract hinv h5
  · rcases double_shift_case_split hinv hmy h3 with hc1 | hr1yx | hc1_rev
    · exact double_shift_case1_contract hinv hmy hc1
    · exact swap_r1 (twoSidedInv_swap hinv) hr1yx
    · exact double_shift_case1_contract (twoSidedInv_reverse hinv) hmy hc1_rev
  · exact simultaneous_period_contract hinv hmy h4s
  · exact swap_r1 (twoSidedInv_swap hinv) h1yx

private theorem two_sided_shortShell_false
    (hinv : TwoSidedInv X Y dstar D)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2) : False := by
  have hvis : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole → ShellReach2 X Y dstar u := by
    intro u hnq
    refine ShellReach2.shell u hnq ?_
    cases u with
    | inl i => dsimp [pairPosDist, posDist]; omega
    | inr j => dsimp [pairPosDist, posDist]; omega
  exact two_word_shortShell_at_most_three hinv.hmin hmX_le hmY_le hvis hinv.hsconn hinv.hblk

end TwoSidedMainHelpers

private theorem two_sided_false_aux :
    ∀ (n : Nat) {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {D : Distinct4 q},
      mX + mY ≤ n → TwoSidedInv X Y dstar D → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro mX mY q dstar X Y D hn hinv
    have step_norm :
        ∀ {a b : Nat} {A : MaskedWord a q} {B : MaskedWord b q},
          a + b ≤ n → b ≤ a → TwoSidedInv A B dstar D → False := by
      intro a b A B hab hba hinvA
      by_cases h3 : MultiTarget A B
      · by_cases ha_le : a ≤ 2 * dstar + 2
        · exact two_sided_shortShell_false hinvA ha_le (by omega)
        · have ha_ge : 2 * dstar + 3 ≤ a := by omega
          have htrig := multi_target_trigger hba hinvA.hd1 ha_ge hinvA.hmY hinvA.hmin
            hinvA.hsconn hinvA.hstarX hinvA.hstarY h3
          have hstep :=
            match htrig with
            | .inl ht => anyRectTrigger_step hinvA hba ht
            | .inr ht_rev => anyRectTrigger_step (twoSidedInv_reverse hinvA) hba ht_rev
          rcases hstep with hf | ⟨a', b', A', B', hlt, hinv'⟩
          · exact hf
          · exact ih (a' + b') (by omega) (Nat.le_refl _) hinv'
      · have h11 := not_multiTarget_to_11Pair hinvA.hstarX hinvA.hstarY h3
        exact two_sided_11_false hinvA h11.1 h11.2
    by_cases hmy : mY ≤ mX
    · exact step_norm hn hmy hinv
    · exact step_norm (by omega) (by omega) (twoSidedInv_swap hinv)

/-- Unconditional Phase 1/2 closure: no arbitrary-length two-sided configuration satisfies `TwoSidedInv`. -/
theorem two_sided_false
    {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {D : Distinct4 q}
    (hinv : TwoSidedInv X Y dstar D) : False :=
  two_sided_false_aux (mX + mY) (Nat.le_refl _) hinv

/-- Unconditional global equal-length blocked-colour bound. -/
theorem eq_len_blocked_bound : EqLenBlockedBound := by
  intro m dstar q X Y hd1 hm hmin hnq hsconn D hreach hcolconn hb
  by_cases hstars : (∃ i : Fin m, X i = .target) ∧ (∃ j : Fin m, Y j = .target)
  · by_cases heq : X = Y
    · subst heq
      exact eq_words_false hd1 (by omega) hmin hnq hsconn hreach hb
    · exact two_sided_false
        { hd1 := hd1
          hmX := by omega
          hmY := by omega
          hne_sq := fun _ => heq
          hmin := hmin
          hnq := hnq
          hstarX := hstars.1
          hstarY := hstars.2
          hsconn := hsconn
          hreach := hreach
          hblk := hb }
  · have honesided : (∀ j : Fin m, Y j ≠ .target) ∨ (∀ i : Fin m, X i ≠ .target) := by
      by_cases hx : ∃ i : Fin m, X i = .target
      · exact Or.inl fun j hj => hstars ⟨hx, ⟨j, hj⟩⟩
      · exact Or.inr fun i hi => hx ⟨i, hi⟩
    exact one_sided_at_most_three hd1 hm hmin hnq hsconn honesided hreach hcolconn hb

/-- Unconditional `3`-degeneracy of `G_2(M)`. -/
theorem g2_three_degenerate_proved
    {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ :=
  pair_g2_three_degenerate_of_bound hreal
    (fun dstar => eq_len_blocked_bound m dstar) S hne

/-- Unconditional pair-correlation `4`-saturation. -/
theorem pair_saturation_q4_proved
    {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) : Realizable m 4 M :=
  pair_saturation_q4_of_bound hreal
    (fun dstar => eq_len_blocked_bound m dstar)

end WordOverlapProofs.Pair
