# Fine–Wilf Comparison: WordOverlapProofs vs. Mathlib4

> Historical pre-completion research note (Phase 1–3). For the current unified terminology and simplified Lean 4 architecture (`31` files, `21,452` lines), see [TERMINOLOGY.md](./TERMINOLOGY.md) and [CODEBASE_WALKTHROUGH.md](./CODEBASE_WALKTHROUGH.md).

Mathlib4 includes Fine and Wilf's Periodicity Lemma in `Mathlib/Data/List/PeriodicityLemma.lean` (authored by Štěpán Holub in 2025). This note compares that Mathlib4 formalization against the standalone proof in `WordOverlapProofs/FineWilf.lean`.

## Shared Proof Structure

Both formalizations implement the same Euclidean suffix-drop proof:

* In Mathlib4 (`List.HasPeriod.gcd`), when `q < p`, Holub drops the length-`q` prefix (`drop q w`), proves `drop q w` has periods `p - q` and `q`, recurses to obtain period `d = gcd (p - q) q = gcd p q` on `drop q w`, and lifts `d` back to `w = take q (drop q w) ++ drop q w` via `HasPeriod.take_append` using `d ∣ q` and `q ≤ (drop q w).length`.
* In `WordOverlapProofs/FineWilf.lean` (`fine_wilf`), when `p < q`, `fine_wilf_step` forms the shifted suffix `w' : Word (m - p) α := fun i => w ⟨i.val + p, _⟩` (the `Fin`-indexed analogue of `drop p w`), proves `w'` has periods `p` and `q - p`, recurses to obtain `HasPeriod w' d`, and lifts `d` back to `w` using `d ∣ p` and `2 * p ≤ m` across the three index regimes (`p ≤ j`, `j < p ≤ d + j`, and `d + j < p`).

## Differences in Design and Dependencies

| Aspect | Mathlib4 (`Mathlib/Data/List/PeriodicityLemma.lean`) | `WordOverlapProofs/FineWilf.lean` |
| :--- | :--- | :--- |
| Word type and alphabet | `List α` over arbitrary `α : Type _` | `Word m q := Fin m → Fin q` (fixed length `m`) |
| Definition of `HasPeriod` | Self-overlap `w <+: take p w ++ w`, equivalent to `w[i]? = w[i + p]?` and `w[i]? = w[i % p]?` | Direct index equality `∀ j (hj : p + j < m), w ⟨p + j, hj⟩ = w ⟨j, _⟩` |
| Zero-period hypotheses | None (`p = 0` and `q = 0` handled inside `HasPeriod.gcd`) | Requires `0 < p` and `0 < q` |
| Recursion and symmetry swap | Well-founded recursion `termination_by (q, p)` with `decreasing_by all_goals grind` | Explicit `Nat.strongRecOn` on `p + q` with helper `fine_wilf_step` |
| Dependencies and tactics | Imports `Mathlib.Order.Lattice.Nat` and `Mathlib.Algebra.Order.Group.Nat`; uses `lia`, `aesop`, `grind` (~210 lines) | Zero external dependencies (Lean 4 core + `omega`, ~176 lines) |

## Practical Takeaway

* Staying dependency-free: Keeping `WordOverlapProofs/FineWilf.lean` keeps `lake build` under a second with no Mathlib cache download, and the `Fin m → Fin q` formulation plugs directly into `overlapMatch`, `WordOverlapProofs/SingleWord.lean`, and `WordOverlapProofs/Pair/`. Two straightforward local polish steps inspired by Holub's file would be generalizing `FineWilf.lean` from `Fin q` to an arbitrary `α : Type u` and dropping the `0 < p`, `0 < q` hypotheses.
* Migrating to Mathlib4 later: If future work on `g2_three_degenerate` or `pair_saturation_q4` brings in Mathlib4 (for example, to use `SimpleGraph`, `Finset`, or `Fintype`), you can remove `FineWilf.lean` and bridge `Word m q` to `List.ofFn w` to invoke `List.HasPeriod.gcd` directly.
