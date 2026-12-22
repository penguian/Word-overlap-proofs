/-
  Master two-sided rectangular Regime 2 reduction and Phase 3 bridge:
  parameterized on `R1Contract` and `R3Contract`, and unconditionally instantiated
  (`rect_two_sided_false`, `square_regime2_bound`, `g2_three_degenerate_proved`,
  `pair_saturation_q4_proved`).

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`,
  zero `maxHeartbeats` overrides.
-/
import WordOverlapProofs.Pair.TwoSidedMulti
import WordOverlapProofs.Pair.TwoSidedMultiR1
import WordOverlapProofs.Pair.TwoSidedMultiR2
import WordOverlapProofs.Pair.TwoSidedMultiR3
import WordOverlapProofs.Pair.TwoSidedMultiR5
import WordOverlapProofs.Pair.TwoSidedPair11Rect
import WordOverlapProofs.Pair.OneSidedMain
import WordOverlapProofs.Pair.VisibilityBridge

namespace WordOverlapProofs.Pair

/-- Contraction contract for trigger `R1_CX`. -/
def R1Contract : Prop :=
  ∀ {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q},
    RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃ → TriggerR1_CX X Y dstar →
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃

/-- Contraction contract for trigger `R3_C2`. -/
def R3Contract : Prop :=
  ∀ {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q},
    RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃ → mY ≤ mX → TriggerR3_C2 X Y →
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃

private theorem anyRectTrigger_step
    (hR1 : R1Contract) (hR3 : R3Contract)
    {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (htrig : AnyRectTrigger X Y dstar) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with h1 | h2 | h5 | h3 | h4s | h1yx
  · exact hR1 hinv h1
  · exact rect_r2_emb_splice_contract hinv h2
  · exact rect_r5_straddle_pref_contract hinv h5
  · exact hR3 hinv hmy h3
  · exact rect_r4_sim_splice_contract hinv hmy h4s
  · rcases hR1 (rectTwoSidedInv_swap hinv) h1yx with
        hfalse | ⟨mY', mX', Y', X', hlt, hinv'⟩
    · exact Or.inl hfalse
    · exact Or.inr ⟨mY', mX', Y', X', by omega, hinv'⟩

private theorem rect_two_sided_ccenter_false
    {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2) : False := by
  have hvis : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark → Reach2 X Y dstar u := by
    intro u hnq
    refine Reach2.shell u hnq ?_
    cases u with
    | inl i => dsimp [vslotDist2, slotDist]; omega
    | inr j => dsimp [vslotDist2, slotDist]; omega
  exact two_word_ccenter_at_most_three hinv.hmin hmX_le hmY_le hvis hinv.hsconn
    hinv.h01 hinv.h02 hinv.h03 hinv.h12 hinv.h13 hinv.h23
    hinv.hb0 hinv.hb1 hinv.hb2 hinv.hb3

private theorem rect_two_sided_false_aux
    (hR1 : R1Contract) (hR3 : R3Contract) :
    ∀ (n : Nat) {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q},
      mX + mY ≤ n → RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃ → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro mX mY q dstar X Y c₀ c₁ c₂ c₃ hn hinv
    have step_norm :
        ∀ {a b : Nat} {A : PWord a q} {B : PWord b q},
          a + b ≤ n → b ≤ a → RectTwoSidedInv A B dstar c₀ c₁ c₂ c₃ → False := by
      intro a b A B hab hba hinvA
      by_cases h3 : ThreeStars A B
      · by_cases ha_le : a ≤ 2 * dstar + 2
        · exact rect_two_sided_ccenter_false hinvA ha_le (by omega)
        · have ha_ge : 2 * dstar + 3 ≤ a := by omega
          have htrig := rect_multi_star_trigger hba hinvA.hd1 ha_ge hinvA.hmY hinvA.hmin
            hinvA.hsconn hinvA.hstarX hinvA.hstarY h3
          have hstep : False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
              mX' + mY' < a + b ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
            rcases htrig with ht | ht_rev
            · exact anyRectTrigger_step hR1 hR3 hinvA hba ht
            · exact anyRectTrigger_step hR1 hR3 (rectTwoSidedInv_reverse hinvA) hba ht_rev
          rcases hstep with hf | ⟨a', b', A', B', hlt, hinv'⟩
          · exact hf
          · exact ih (a' + b') (by omega) (Nat.le_refl _) hinv'
      · have h11 := not_threeStars_to_11Pair hinvA.hstarX hinvA.hstarY h3
        exact rect_two_sided_11_false hinvA h11.1 h11.2
    by_cases hmy : mY ≤ mX
    · exact step_norm hn hmy hinv
    · exact step_norm (by omega) (by omega) (rectTwoSidedInv_swap hinv)

/-- Phase 1/2 closure: no rectangular two-sided configuration satisfies `RectTwoSidedInv`,
    parameterized on `R1Contract` and `R3Contract`. -/
theorem rect_two_sided_false_of_r1_r3
    (hR1 : R1Contract) (hR3 : R3Contract)
    {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) : False :=
  rect_two_sided_false_aux hR1 hR3 (mX + mY) (Nat.le_refl _) hinv

/-- Global pure-word square Regime 2 bound parameterized on `R1Contract` and `R3Contract`. -/
theorem square_regime2_bound_of_r1_r3
    (hR1 : R1Contract) (hR3 : R3Contract) : SquareRegime2Bound := by
  intro m dstar q X Y hd1 hm hmin hnq hsconn c₀ c₁ c₂ c₃ h01 h02 h03 h12 h13 h23
    hreach hcolconn hb0 hb1 hb2 hb3
  by_cases hstars : (∃ i : Fin m, X i = .star) ∧ (∃ j : Fin m, Y j = .star)
  · by_cases heq : X = Y
    · subst heq
      exact rect_eq_words_false hd1 (by omega) hmin hnq hsconn
        h01 h02 h03 h12 h13 h23 hreach hb0 hb1 hb2 hb3
    · exact rect_two_sided_false_of_r1_r3 hR1 hR3
        { hd1 := hd1
          hmX := by omega
          hmY := by omega
          hne_sq := fun _ => heq
          hmin := hmin
          hnq := hnq
          hstarX := hstars.1
          hstarY := hstars.2
          hsconn := hsconn
          h01 := h01
          h02 := h02
          h03 := h03
          h12 := h12
          h13 := h13
          h23 := h23
          hreach := hreach
          hb0 := hb0
          hb1 := hb1
          hb2 := hb2
          hb3 := hb3 }
  · have honesided : (∀ j : Fin m, Y j ≠ .star) ∨ (∀ i : Fin m, X i ≠ .star) := by
      by_cases hx : ∃ i : Fin m, X i = .star
      · exact Or.inl fun j hj => hstars ⟨hx, ⟨j, hj⟩⟩
      · exact Or.inr fun i hi => hx ⟨i, hi⟩
    exact one_sided_at_most_three hd1 hm hmin hnq hsconn honesided
      h01 h02 h03 h12 h13 h23 hreach hcolconn hb0 hb1 hb2 hb3

/-- Conditional `3`-degeneracy of `G_2(M)` parameterized on `R1Contract` and `R3Contract`. -/
theorem g2_three_degenerate_of_r1_r3
    (hR1 : R1Contract) (hR3 : R3Contract)
    {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ :=
  pair_g2_three_degenerate_of_regime2 hreal
    (fun dstar => square_regime2_bound_of_r1_r3 hR1 hR3 m dstar) S hne

/-- Conditional pair-correlation `4`-saturation parameterized on `R1Contract` and `R3Contract`. -/
theorem pair_saturation_q4_of_r1_r3
    (hR1 : R1Contract) (hR3 : R3Contract)
    {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) : Realizable m 4 M :=
  pair_saturation_q4_of_regime2 hreal
    (fun dstar => square_regime2_bound_of_r1_r3 hR1 hR3 m dstar)

private theorem r1Contract_proved : R1Contract :=
  fun hinv htrig => rect_r1_cx_contract hinv htrig

private theorem r3Contract_proved : R3Contract := fun hinv hmy htrig => by
  rcases r3_case_split hinv hmy htrig with hc1 | hr1yx | hc1_rev
  · exact rect_r3_case1_contract hinv hmy hc1
  · rcases rect_r1_cx_contract (rectTwoSidedInv_swap hinv) hr1yx with
        hfalse | ⟨mY', mX', Y', X', hlt, hinv'⟩
    · exact Or.inl hfalse
    · exact Or.inr ⟨mY', mX', Y', X', by omega, hinv'⟩
  · exact rect_r3_case1_contract (rectTwoSidedInv_reverse hinv) hmy hc1_rev

/-- Unconditional Phase 1/2 closure: no rectangular two-sided configuration satisfies `RectTwoSidedInv`. -/
theorem rect_two_sided_false
    {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) : False :=
  rect_two_sided_false_of_r1_r3 r1Contract_proved r3Contract_proved hinv

/-- Unconditional global pure-word square Regime 2 bound. -/
theorem square_regime2_bound : SquareRegime2Bound :=
  square_regime2_bound_of_r1_r3 r1Contract_proved r3Contract_proved

/-- Unconditional `3`-degeneracy of `G_2(M)`. -/
theorem g2_three_degenerate_proved
    {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ :=
  g2_three_degenerate_of_r1_r3 r1Contract_proved r3Contract_proved hreal S hne

/-- Unconditional pair-correlation `4`-saturation. -/
theorem pair_saturation_q4_proved
    {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) : Realizable m 4 M :=
  pair_saturation_q4_of_r1_r3 r1Contract_proved r3Contract_proved hreal

end WordOverlapProofs.Pair
