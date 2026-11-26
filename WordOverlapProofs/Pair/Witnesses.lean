/-
  Kernel-checked (`by decide`) extremal witnesses in `B(m, 4) \ B(m, 3)`
  for `m = 4`, `m = 6` (both classes), and `m = 7` (both classes).
-/
import WordOverlapProofs.Pair.Defs

namespace WordOverlapProofs.Pair.Witnesses

/-- Unique `m = 4` witness in `B(4, 4) \ B(4, 3)`: `X = abcb`, `Y = bcbd`. -/
def X_m4 : Word 4 4 := Word.ofList 4 4 [0, 1, 2, 1]
def Y_m4 : Word 4 4 := Word.ofList 4 4 [1, 2, 1, 3]

def M_m4_expected : CorrMatrix 4 where
  xx := BoolVec.ofList 4 [true, false, false, false]
  xy := BoolVec.ofList 4 [false, true, false, true]
  yx := BoolVec.ofList 4 [false, false, false, false]
  yy := BoolVec.ofList 4 [true, false, false, false]

theorem check_m4_witness : corrMatrixOf X_m4 Y_m4 = M_m4_expected := by
  decide

/-- `m = 6` Class 1 witness in `B(6, 4) \ B(6, 3)`: `X = abcbcb`, `Y = bcbcbd`. -/
def X_m6_1 : Word 6 4 := Word.ofList 6 4 [0, 1, 2, 1, 2, 1]
def Y_m6_1 : Word 6 4 := Word.ofList 6 4 [1, 2, 1, 2, 1, 3]

def M_m6_1_expected : CorrMatrix 6 where
  xx := BoolVec.ofList 6 [true, false, false, false, false, false]
  xy := BoolVec.ofList 6 [false, true, false, true, false, true]
  yx := BoolVec.ofList 6 [false, false, false, false, false, false]
  yy := BoolVec.ofList 6 [true, false, false, false, false, false]

theorem check_m6_1_witness : corrMatrixOf X_m6_1 Y_m6_1 = M_m6_1_expected := by
  decide

/-- `m = 6` Class 2 witness in `B(6, 4) \ B(6, 3)`: `X = abbcbb`, `Y = bbcbbd`. -/
def X_m6_2 : Word 6 4 := Word.ofList 6 4 [0, 1, 1, 2, 1, 1]
def Y_m6_2 : Word 6 4 := Word.ofList 6 4 [1, 1, 2, 1, 1, 3]

def M_m6_2_expected : CorrMatrix 6 where
  xx := BoolVec.ofList 6 [true, false, false, false, false, false]
  xy := BoolVec.ofList 6 [false, true, false, false, true, true]
  yx := BoolVec.ofList 6 [false, false, false, false, false, false]
  yy := BoolVec.ofList 6 [true, false, false, false, false, false]

theorem check_m6_2_witness : corrMatrixOf X_m6_2 Y_m6_2 = M_m6_2_expected := by
  decide

/-- `m = 7` Class 1 witness in `B(7, 4) \ B(7, 3)`: `X = abaabac`, `Y = dabaaba`. -/
def X_m7_1 : Word 7 4 := Word.ofList 7 4 [0, 1, 0, 0, 1, 0, 2]
def Y_m7_1 : Word 7 4 := Word.ofList 7 4 [3, 0, 1, 0, 0, 1, 0]

def M_m7_1_expected : CorrMatrix 7 where
  xx := BoolVec.ofList 7 [true, false, false, false, false, false, false]
  xy := BoolVec.ofList 7 [false, false, false, false, false, false, false]
  yx := BoolVec.ofList 7 [false, true, false, false, true, false, true]
  yy := BoolVec.ofList 7 [true, false, false, false, false, false, false]

theorem check_m7_1_witness : corrMatrixOf X_m7_1 Y_m7_1 = M_m7_1_expected := by
  decide

/-- `m = 7` Class 2 witness in `B(7, 4) \ B(7, 3)`: `X = aabaaca`, `Y = adaabaa`.
    Both off-diagonal entries `XY` and `YX` are nonzero. -/
def X_m7_2 : Word 7 4 := Word.ofList 7 4 [0, 0, 1, 0, 0, 2, 0]
def Y_m7_2 : Word 7 4 := Word.ofList 7 4 [0, 3, 0, 0, 1, 0, 0]

def M_m7_2_expected : CorrMatrix 7 where
  xx := BoolVec.ofList 7 [true, false, false, false, false, false, true]
  xy := BoolVec.ofList 7 [false, false, false, false, false, false, true]
  yx := BoolVec.ofList 7 [false, false, true, false, false, true, true]
  yy := BoolVec.ofList 7 [true, false, false, false, false, false, true]

theorem check_m7_2_witness : corrMatrixOf X_m7_2 Y_m7_2 = M_m7_2_expected := by
  decide

/-! ### Counterexample to Naive Global Symbol Merging (`m = 9`) -/

/-- Replace every occurrence of `v` with `u` across a word `w`. -/
def mergeSymbols {m q : Nat} (u v : Fin q) (w : Word m q) : Word m q :=
  fun i => if w i = v then u else w i

/-- At `m = 9` over `5` symbols, every pair `{u, v}` is blocked from a naive
    global symbol merge, yet `[M]` is realizable even over a binary alphabet (`q = 2`). -/
def X_m9_k5 : Word 9 5 := Word.ofList 9 5 [0, 3, 0, 1, 2, 4, 3, 0, 1]
def Y_m9_k5 : Word 9 5 := Word.ofList 9 5 [2, 4, 3, 0, 4, 3, 4, 2, 3]

theorem check_m9_k5_blocks_all_merges :
    ∀ u v : Fin 5, u ≠ v →
      corrMatrixOf (mergeSymbols u v X_m9_k5) (mergeSymbols u v Y_m9_k5) ≠
        corrMatrixOf X_m9_k5 Y_m9_k5 := by
  decide

def X_m9_k5_q2 : Word 9 2 := Word.ofList 9 2 [0, 0, 0, 1, 0, 1, 1, 1, 1]
def Y_m9_k5_q2 : Word 9 2 := Word.ofList 9 2 [0, 0, 0, 0, 1, 1, 1, 0, 1]

theorem check_m9_k5_q2_distinct : X_m9_k5_q2 ≠ Y_m9_k5_q2 := by
  decide

theorem check_m9_k5_q2_eq :
    corrMatrixOf X_m9_k5_q2 Y_m9_k5_q2 = corrMatrixOf X_m9_k5 Y_m9_k5 := by
  decide

theorem check_m9_k5_realizable_q2 :
    Realizable 9 2 (corrMatrixOf X_m9_k5 Y_m9_k5) :=
  ⟨X_m9_k5_q2, Y_m9_k5_q2, check_m9_k5_q2_distinct, check_m9_k5_q2_eq⟩

end WordOverlapProofs.Pair.Witnesses
