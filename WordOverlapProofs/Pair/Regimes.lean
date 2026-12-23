/-
  Purpose:
    Alphabet saturation for mutually unbordered word pairs (`XY = YX = 0^m`).

  Main exports:
    - `pair_saturation_unbordered`

  Key idea:
    Apply `SingleWord.autocorr_q2_saturation` independently to `X` on `{0, 1}`
    and `Y` on `{2, 3}` so all cross-overlaps remain `false`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.SingleWord
import WordOverlapProofs.Pair.Defs

namespace WordOverlapProofs.Pair

private theorem pos_of_word_ne {m q : Nat} {X Y : Word m q} (hne : X ≠ Y) : 0 < m := by
  cases m with
  | zero => exact False.elim (hne (funext fun i => Fin.elim0 i))
  | succ _ => exact Nat.zero_lt_succ _

private theorem overlapMatch_shift2 {m : Nat} (Y : Word m 2) (s : Fin m) :
    overlapMatch (fun i : Fin m => (⟨(Y i).val + 2, by omega⟩ : Fin 4))
                 (fun i : Fin m => (⟨(Y i).val + 2, by omega⟩ : Fin 4)) s =
    overlapMatch Y Y s := by
  cases h : overlapMatch Y Y s with
  | true =>
    apply overlapMatch_eq_true_iff.mpr
    intro j hj
    have heq := overlapMatch_eq_true_iff.mp h j hj
    exact Fin.ext (by
      have hv := congrArg Fin.val heq
      dsimp at hv ⊢
      omega)
  | false =>
    rcases overlapMatch_eq_false_iff.mp h with ⟨j, hj, hne⟩
    apply overlapMatch_eq_false_iff.mpr
    refine ⟨j, hj, ?_⟩
    intro heq
    apply hne
    exact Fin.ext (by
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega)

/-- Route A, Regime A1 (mutually unbordered): when both cross-correlations `XY`
    and `YX` are identically `false`, reducing `X` onto `{0, 1}` and `Y` onto `{2, 3}`
    via `SingleWord.autocorr_q2_saturation` realizes `M` over `Fin 4`. -/
theorem pair_saturation_unbordered {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (hxy : ∀ s : Fin m, M.xy s = false)
    (hyx : ∀ s : Fin m, M.yx s = false) :
    Realizable m 4 M := by
  rcases hreal with ⟨X, Y, hne, hM⟩
  have hm : 0 < m := pos_of_word_ne hne
  rcases SingleWord.autocorr_q2_saturation ⟨X, rfl⟩ with ⟨BX, hBX⟩
  rcases SingleWord.autocorr_q2_saturation ⟨Y, rfl⟩ with ⟨BY, hBY⟩
  let X' : Word m 4 := BX.castLE (by decide)
  let Y' : Word m 4 := fun i => ⟨(BY i).val + 2, by omega⟩
  refine ⟨X', Y', ?_, ?_⟩
  · intro heq
    have hval := congrArg Fin.val (congrFun heq ⟨0, hm⟩)
    dsimp [X', Y', Word.castLE] at hval
    have hbx : (BX ⟨0, hm⟩).val < 2 := (BX ⟨0, hm⟩).isLt
    omega
  · rw [← hM]
    ext s
    · change overlapMatch X' X' s = (corrMatrixOf X Y).xx s
      have hcast : overlapMatch X' X' s = overlapMatch BX BX s :=
        overlapMatch_castLE (by decide) BX BX s
      rw [hcast]
      exact congrFun hBX s
    · change overlapMatch X' Y' s = (corrMatrixOf X Y).xy s
      have hs0 : (corrMatrixOf X Y).xy s = false := by rw [hM]; exact hxy s
      rw [hs0]
      apply overlapMatch_eq_false_iff.mpr
      refine ⟨0, by omega, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [X', Y', Word.castLE] at hval
      have hbx : (BX ⟨s.val + 0, by omega⟩).val < 2 := (BX ⟨s.val + 0, by omega⟩).isLt
      omega
    · change overlapMatch Y' X' s = (corrMatrixOf X Y).yx s
      have hs0 : (corrMatrixOf X Y).yx s = false := by rw [hM]; exact hyx s
      rw [hs0]
      apply overlapMatch_eq_false_iff.mpr
      refine ⟨0, by omega, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [X', Y', Word.castLE] at hval
      have hbx : (BX ⟨0, by omega⟩).val < 2 := (BX ⟨0, hm⟩).isLt
      omega
    · change overlapMatch Y' Y' s = (corrMatrixOf X Y).yy s
      have hshift := overlapMatch_shift2 BY s
      rw [hshift]
      exact congrFun hBY s

end WordOverlapProofs.Pair
