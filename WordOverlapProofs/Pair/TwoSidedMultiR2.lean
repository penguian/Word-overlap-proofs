/-
  Two-sided rectangular multi-star contraction `R2_EmbSplice`:
    `0 ≤ d₁ < d₂ ≤ mX - mY`, `StarCrossShift X Y d₁`, `StarCrossShift X Y d₂`,
    no `StarCrossShift` strictly between `d₁` and `d₂`, and all `FullMatch1 X p` satisfy
    `d₂ < p ∧ mX - p < d₁ + mY`.
    Contraction: `X' = r2X' d1N (d2N - d1N) _ X` (splice `[d1N .. d2N - 1]`), `Y' = Y`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.SegmentTransfer

namespace WordOverlapProofs.Pair

abbrev r2X' {mX q : Nat} (d1N q0 : Nat) (h : d1N + q0 ≤ mX) (X : PWord mX q) : PWord (mX - q0) q :=
  dropSeg d1N q0 h X

/-- **`R2_EmbSplice` (`T2`)**: interior splice of `X` between two embedded star-cross shifts `d₁ < d₂` while leaving `Y` unchanged. -/
theorem rect_r2_emb_splice_contract {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (htrig : TriggerR2_EmbSplice X Y) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  rcases htrig with ⟨d₁, d₂, hd1_0, hd12, hd2_M, hd1star, hd2star, hno_bet, hp_bnd⟩
  exact dropSegX_contract hinv hd1_0 hd12 (by omega) hd1star hd2star hno_bet hp_bnd
    (by have := hinv.hmY; omega)

end WordOverlapProofs.Pair
