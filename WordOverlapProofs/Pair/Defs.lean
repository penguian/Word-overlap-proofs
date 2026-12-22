/-
  Purpose: Define `2 × 2` pair correlation matrices, alphabet realizability, and
  the Klein four-group of swap-and-reversal symmetries `{I, T, V, TV}`
  (OEIS A152139 / A152959).
  Main exports: `Entry`, `CorrMatrix`, `corrMatrixOf`, `Realizable`,
  `SameCorrClass`, `realizable_mono`, `realizable_of_sameCorrClass`, `xy_zero_eq_false`.
  Key idea: Pair swap `V` and simultaneous word reversal `T` preserve realizability
  over every alphabet size `q`.
  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Basic

namespace WordOverlapProofs.Pair

/-- The four entries of a 2x2 correlation matrix. -/
inductive Entry where
  | XX | XY | YX | YY
  deriving DecidableEq, Repr

/-- A 2x2 binary correlation matrix of length `m`. -/
@[ext]
structure CorrMatrix (m : Nat) where
  xx : BoolVec m
  xy : BoolVec m
  yx : BoolVec m
  yy : BoolVec m

/-- Pointwise decidable equality on `CorrMatrix m`. -/
instance instDecidableEqCorrMatrix {m : Nat} : DecidableEq (CorrMatrix m) := fun M₁ M₂ =>
  if hxx : M₁.xx = M₂.xx then
    if hxy : M₁.xy = M₂.xy then
      if hyx : M₁.yx = M₂.yx then
        if hyy : M₁.yy = M₂.yy then
          isTrue (CorrMatrix.ext hxx hxy hyx hyy)
        else isFalse fun h => hyy (congrArg CorrMatrix.yy h)
      else isFalse fun h => hyx (congrArg CorrMatrix.yx h)
    else isFalse fun h => hxy (congrArg CorrMatrix.xy h)
  else isFalse fun h => hxx (congrArg CorrMatrix.xx h)

/-- Project entry `E` from a `2 × 2` correlation matrix `M`. -/
def CorrMatrix.get {m : Nat} (M : CorrMatrix m) : Entry → BoolVec m
  | .XX => M.xx
  | .XY => M.xy
  | .YX => M.yx
  | .YY => M.yy

/-- The 2x2 correlation matrix `M(X, Y)` induced by a pair of words `(X, Y)`. -/
def corrMatrixOf {m q : Nat} (X Y : Word m q) : CorrMatrix m where
  xx s := overlapMatch X X s
  xy s := overlapMatch X Y s
  yx s := overlapMatch Y X s
  yy s := overlapMatch Y Y s

/-- A correlation matrix `M` is realizable over an alphabet of size `q` if
    there exist distinct words `X ≠ Y` of length `m` over `Fin q` with
    `corrMatrixOf X Y = M`. -/
def Realizable (m q : Nat) (M : CorrMatrix m) : Prop :=
  ∃ (X Y : Word m q), X ≠ Y ∧ corrMatrixOf X Y = M

/-! ### Klein Four-Group of Swap-and-Reversal Symmetries `{I, T, V, TV}` -/

/-- Matrix transposition `M^T`, induced by simultaneous word reversal `(X^R, Y^R)`. -/
def CorrMatrix.transpose {m : Nat} (M : CorrMatrix m) : CorrMatrix m where
  xx := M.xx
  xy := M.yx
  yx := M.xy
  yy := M.yy

/-- Word-swap symmetry `M^V`, induced by exchanging `(X, Y)` with `(Y, X)`. -/
def CorrMatrix.swapWords {m : Nat} (M : CorrMatrix m) : CorrMatrix m where
  xx := M.yy
  xy := M.yx
  yx := M.xy
  yy := M.xx

/-- Composite symmetry `M^{TV}` combining transposition and word swap. -/
def CorrMatrix.transposeSwap {m : Nat} (M : CorrMatrix m) : CorrMatrix m :=
  M.transpose.swapWords

/-- Equivalence relation identifying matrices in the same correlation class `{M, M^T, M^V, M^{TV}}`. -/
def SameCorrClass {m : Nat} (M₁ M₂ : CorrMatrix m) : Prop :=
  M₂ = M₁ ∨ M₂ = M₁.transpose ∨ M₂ = M₁.swapWords ∨ M₂ = M₁.transposeSwap

/-! ### Monotonicity and Symmetry Invariance of Realizability -/

/-- Embedding both words into a larger alphabet preserves their correlation matrix. -/
theorem corrMatrixOf_castLE {m q₁ q₂ : Nat} (hq : q₁ ≤ q₂) (X Y : Word m q₁) :
    corrMatrixOf (X.castLE hq) (Y.castLE hq) = corrMatrixOf X Y := by
  ext s <;> exact overlapMatch_castLE hq _ _ s

/-- Realizability is monotone in the alphabet size `q`. -/
theorem realizable_mono {m q₁ q₂ : Nat} {M : CorrMatrix m}
    (hq : q₁ ≤ q₂) (h : Realizable m q₁ M) : Realizable m q₂ M := by
  rcases h with ⟨X, Y, hne, hM⟩
  refine ⟨X.castLE hq, Y.castLE hq, fun heq => hne (Word.castLE_injective hq heq), ?_⟩
  rw [corrMatrixOf_castLE, hM]

/-- Swapping `X` and `Y` acts on `corrMatrixOf` as `swapWords`. -/
theorem corrMatrixOf_swap {m q : Nat} (X Y : Word m q) :
    corrMatrixOf Y X = (corrMatrixOf X Y).swapWords := by
  rfl

/-- Reversing both `X` and `Y` acts on `corrMatrixOf` as matrix transposition `M^T`. -/
theorem corrMatrixOf_reverse {m q : Nat} (X Y : Word m q) :
    corrMatrixOf X.reverse Y.reverse = (corrMatrixOf X Y).transpose := by
  ext s <;> exact overlapMatch_reverse _ _ s

/-- Realizability over any alphabet size `q` is invariant across the entire
    correlation class `[M] = {M, M^T, M^V, M^{TV}}`. -/
theorem realizable_of_sameCorrClass {m q : Nat} {M₁ M₂ : CorrMatrix m}
    (h : Realizable m q M₁) (hsame : SameCorrClass M₁ M₂) : Realizable m q M₂ := by
  rcases h with ⟨X, Y, hne, hM⟩
  rcases hsame with rfl | rfl | rfl | rfl
  · exact ⟨X, Y, hne, hM⟩
  · refine ⟨X.reverse, Y.reverse, fun heq => hne (Word.reverse_injective heq), ?_⟩
    rw [corrMatrixOf_reverse, hM]
  · exact ⟨Y, X, hne.symm, by rw [corrMatrixOf_swap, hM]⟩
  · refine ⟨Y.reverse, X.reverse, fun heq => hne.symm (Word.reverse_injective heq), ?_⟩
    rw [corrMatrixOf_reverse, corrMatrixOf_swap, hM]
    rfl

/-- Since a realizable matrix admits distinct words `X ≠ Y`, shift `0` of `XY`
    must be `false`. -/
theorem xy_zero_eq_false {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) (hm : 0 < m) :
    M.xy ⟨0, hm⟩ = false := by
  rcases hreal with ⟨X, Y, hne, hM⟩
  cases hxy : M.xy ⟨0, hm⟩ with
  | false => rfl
  | true =>
    exfalso
    apply hne
    funext i
    have hget : overlapMatch X Y ⟨0, hm⟩ = true := by
      have hc : (corrMatrixOf X Y).xy ⟨0, hm⟩ = M.xy ⟨0, hm⟩ := by rw [hM]
      simpa [corrMatrixOf, hxy] using hc
    have heq := overlapMatch_eq_true_iff.mp hget i.val (by dsimp; omega)
    have hi : (⟨(⟨0, hm⟩ : Fin m).val + i.val, by dsimp; omega⟩ : Fin m) = i :=
      Fin.ext (by dsimp; omega)
    have hj : (⟨i.val, i.isLt⟩ : Fin m) = i := Fin.ext rfl
    rw [hi, hj] at heq
    exact heq

end WordOverlapProofs.Pair
