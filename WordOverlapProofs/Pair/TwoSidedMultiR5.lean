import WordOverlapProofs.Pair.SegmentTransfer

/-!
# Two-Sided Rectangular Multi-Star Reduction: R5_StraddlePref

Straddling prefix contraction `R5_StraddlePref` (`d₀ ≤ mX - mY < d₁`,
`q0 = d₁.toNat - d₀.toNat`), delegating directly to `dropSegX_contract`.
-/

namespace WordOverlapProofs.Pair

/-- Prefix contraction for `R5_StraddlePref`: keep `[0, mX - q0)` where `q0 = d₁.toNat - d₀.toNat`. -/
abbrev r5X' {mX q : Nat} (q0 : Nat) (X : PWord mX q) : PWord (mX - q0) q :=
  r4Y' q0 X

/-- **`R5_StraddlePref` (`T5`)**: straddling prefix contraction of `X` keeping `[0, mX - (d₁ - d₀))` while leaving `Y` unchanged. -/
theorem rect_r5_straddle_pref_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (htrig : TriggerR5_StraddlePref X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨d₀, d₁, hd0_0, hd01, hd1_M, hd0star, hd1star, hno_bet, hfm_gt⟩
  have hrem := cross_right_rem_ge hinv.hmin hd0_0 (by omega) hd1_M hd1star
  exact dropSegX_contract hinv hd0_0 (by omega) hd01 hd0star hd1star hno_bet
    (fun p hp0 hfm => have hgt := hfm_gt p hp0 hfm; ⟨hgt, by omega⟩) hrem.2.1

end WordOverlapProofs.Pair
