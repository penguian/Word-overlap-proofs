/-
  The 1-bit equality component hypergraph H(M), its 2-edge subgraph G_2(M),
  and the open targets for OEIS A152139 / A152959.
  Zero external dependencies (Lean 4 core only).
-/
import WordOverlapProofs.Pair.HypergraphDefs
import WordOverlapProofs.Pair.MinDist
import WordOverlapProofs.Pair.TwoSidedMain

namespace WordOverlapProofs.Pair

/-! ### Open Proof Targets -/

/-- Open structural conjecture: is the 2-edge subgraph `G_2(M)` always 3-degenerate?
    By `g2_three_degenerate_of_m2_strong`, this reduces to proving subset-free
    `M2_strong` (`∀ C, |{N ∈ N_{G_2}(C) : minDist N ≤ minDist C}| ≤ 3`). -/
theorem g2_three_degenerate {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  exact g2_three_degenerate_proved hreal S hne

/-- Leopardi's pair-correlation saturation conjecture (OEIS A152139 / A152959):
    every realizable 2x2 correlation matrix over any alphabet size `q` is
    realizable over an alphabet of size 4. -/
theorem pair_saturation_q4 {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) : Realizable m 4 M := by
  exact pair_saturation_q4_proved hreal

end WordOverlapProofs.Pair
