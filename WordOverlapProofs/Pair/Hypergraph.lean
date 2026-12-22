/-
  Purpose: Top-level public theorems for the mismatch constraint system `H(M)`,
  its forced conflict graph `G_2(M)`, and alphabet saturation (OEIS A152139 / A152959).
  Main exports: `g2_three_degenerate`, `pair_saturation_q4`.
  Key idea: Re-export the unconditional proofs from `TwoSidedMain` using only the
  trusted definitions in `Defs` and `HypergraphDefs`.
  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.HypergraphDefs
import WordOverlapProofs.Pair.TwoSidedMain

namespace WordOverlapProofs.Pair

/-! ### Main Theorems -/

/-- Main structural theorem: the forced conflict graph `G_2(M)` of any realizable
    correlation matrix is always 3-degenerate.
    Derived from `eq_len_blocked_bound` via `g2_three_degenerate_proved`. -/
theorem g2_three_degenerate {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  exact g2_three_degenerate_proved hreal S hne

/-- Leopardi's pair-correlation alphabet saturation theorem (OEIS A152139 / A152959):
    every realizable 2x2 correlation matrix over any alphabet size `q` is
    realizable over an alphabet of size 4. -/
theorem pair_saturation_q4 {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) : Realizable m 4 M := by
  exact pair_saturation_q4_proved hreal

end WordOverlapProofs.Pair
