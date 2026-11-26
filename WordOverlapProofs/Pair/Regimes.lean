/-
  Provable Route A sub-regimes for pair-correlation alphabet saturation:
  - Regime A1 (`pair_saturation_unbordered`): XY = YX = 0^m
  - Generalized Regime A2 (`pair_saturation_unborderedDiag_oneSided`):
    one cross-correlation entry vanishes, diagonal shifts > 0 vanish, and
    the other cross-correlation entry may have 1-bits at any shift s >= 1.

  Zero external dependencies (Lean 4 core only), zero `sorry`.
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

private def findFirstTrue {m : Nat} (v : BoolVec m) (k fuel : Nat) : Option (Fin m) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if hk : k < m then
      if v ⟨k, hk⟩ then some ⟨k, hk⟩
      else findFirstTrue v (k + 1) fuel'
    else none

private theorem findFirstTrue_none {m : Nat} (v : BoolVec m) (k fuel : Nat)
    (h : findFirstTrue v k fuel = none) :
    ∀ s : Fin m, k ≤ s.val → s.val < k + fuel → v s = false := by
  induction fuel generalizing k with
  | zero =>
    intro s hks hs
    omega
  | succ fuel' ih =>
    intro s hks hs
    unfold findFirstTrue at h
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte] at h
      cases hv : v ⟨k, hk⟩ with
      | true => simp [hv] at h
      | false =>
        simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hsk : s.val = k
        · exact (congrArg v (Fin.ext hsk)).trans hv
        · exact ih (k + 1) h s (by omega) (by omega)
    · omega

private theorem findFirstTrue_some {m : Nat} (v : BoolVec m) (k fuel : Nat) (s₀ : Fin m)
    (h : findFirstTrue v k fuel = some s₀) :
    k ≤ s₀.val ∧ v s₀ = true ∧ ∀ s : Fin m, k ≤ s.val → s.val < s₀.val → v s = false := by
  induction fuel generalizing k with
  | zero => simp [findFirstTrue] at h
  | succ fuel' ih =>
    unfold findFirstTrue at h
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte] at h
      cases hv : v ⟨k, hk⟩ with
      | true =>
        simp only [hv, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl _, hv, fun s h1 h2 => by dsimp at h2; omega⟩
      | false =>
        simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih (k + 1) h with ⟨hks₀, htrue, hmin⟩
        refine ⟨by omega, htrue, ?_⟩
        intro s hks hs_lt
        by_cases hsk : s.val = k
        · exact (congrArg v (Fin.ext hsk)).trans hv
        · exact hmin s (by omega) hs_lt
    · simp [hk] at h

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
      have hbx : (BX ⟨0, by omega⟩).val < 2 := (BX ⟨0, by omega⟩).isLt
      omega
    · change overlapMatch Y' Y' s = (corrMatrixOf X Y).yy s
      have hshift := overlapMatch_shift2 BY s
      rw [hshift]
      exact congrFun hBY s

/-- Route A, generalized Regime A2: if `YX = 0^m`, all positive shifts of `XX` and
    `YY` are `false`, and `s₀ > 0` is the first shift with `XY[s₀] = true`, replacing
    the shared factor `W` of length `m - s₀` by a binary word over `{0, 1}` with the
    same autocorrelation and padding with `2^{s₀}` and `3^{s₀}` realizes `M` over `Fin 4`. -/
theorem pair_saturation_oneSided_unborderedDiag_at {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (hxx : ∀ s : Fin m, 0 < s.val → M.xx s = false)
    (hyy : ∀ s : Fin m, 0 < s.val → M.yy s = false)
    (hyx : ∀ s : Fin m, M.yx s = false)
    (s₀ : Fin m) (hs₀_pos : 0 < s₀.val)
    (hs₀_true : M.xy s₀ = true)
    (hs₀_min : ∀ s : Fin m, s.val < s₀.val → M.xy s = false) :
    Realizable m 4 M := by
  rcases hreal with ⟨X, Y, _hne, hM⟩
  let L := m - s₀.val
  have hL_pos : 0 < L := by omega
  let W : Word L q := fun i => Y ⟨i.val, by omega⟩
  have hXY_W : ∀ (j : Nat) (hj : s₀.val + j < m),
      X ⟨s₀.val + j, hj⟩ = W ⟨j, by omega⟩ := by
    intro j hj
    have hmatch : overlapMatch X Y s₀ = true := by
      have hc : (corrMatrixOf X Y).xy s₀ = M.xy s₀ := by rw [hM]
      simpa [corrMatrixOf, hs₀_true] using hc
    exact overlapMatch_eq_true_iff.mp hmatch j hj
  rcases SingleWord.autocorr_q2_saturation ⟨W, rfl⟩ with ⟨W', hW'⟩
  let X' : Word m 4 := fun i =>
    if h : i.val < s₀.val then ⟨2, by decide⟩
    else ⟨(W' ⟨i.val - s₀.val, by omega⟩).val,
      Nat.lt_trans (W' ⟨i.val - s₀.val, by omega⟩).isLt (by decide)⟩
  let Y' : Word m 4 := fun i =>
    if h : i.val < L then
      ⟨(W' ⟨i.val, h⟩).val, Nat.lt_trans (W' ⟨i.val, h⟩).isLt (by decide)⟩
    else ⟨3, by decide⟩
  have hX'_lt : ∀ i : Fin m, i.val < s₀.val → (X' i).val = 2 := by
    intro i hi
    simp [X', hi]
  have hX'_ge : ∀ i : Fin m, s₀.val ≤ i.val → (X' i).val < 2 := by
    intro i hi
    have hnot : ¬ i.val < s₀.val := by omega
    simp only [X', hnot, ↓reduceDIte]
    exact (W' ⟨i.val - s₀.val, by omega⟩).isLt
  have hY'_lt : ∀ i : Fin m, i.val < L → (Y' i).val < 2 := by
    intro i hi
    simp only [Y', hi, ↓reduceDIte]
    exact (W' ⟨i.val, hi⟩).isLt
  have hY'_ge : ∀ i : Fin m, L ≤ i.val → (Y' i).val = 3 := by
    intro i hi
    have hnot : ¬ i.val < L := by omega
    simp [Y', hnot]
    rfl
  refine ⟨X', Y', ?_, ?_⟩
  · intro heq
    have hm0 : 0 < m := by omega
    have hval := congrArg Fin.val (congrFun heq ⟨0, hm0⟩)
    have h1 := hX'_lt ⟨0, hm0⟩ hs₀_pos
    have h2 := hY'_lt ⟨0, hm0⟩ hL_pos
    omega
  · ext k
    · change overlapMatch X' X' k = M.xx k
      by_cases hk0 : k.val = 0
      · have hX'0 : overlapMatch X' X' k = true := overlapMatch_eq_true_iff.mpr fun j hj => by
          congr 1; exact Fin.ext (by dsimp; omega)
        have hM0 : M.xx k = true := by
          have hc : (corrMatrixOf X Y).xx k = M.xx k := by rw [hM]
          rw [← hc]
          exact overlapMatch_eq_true_iff.mpr fun j hj => by
            congr 1; exact Fin.ext (by dsimp; omega)
        rw [hX'0, hM0]
      · rw [hxx k (by omega)]
        apply overlapMatch_eq_false_iff.mpr
        by_cases hks : k.val < s₀.val
        · refine ⟨s₀.val - k.val, by omega, ?_⟩
          intro heq
          have hval := congrArg Fin.val heq
          have h1 := hX'_ge ⟨k.val + (s₀.val - k.val), by omega⟩ (by dsimp; omega)
          have h2 := hX'_lt ⟨s₀.val - k.val, by omega⟩ (by dsimp; omega)
          omega
        · refine ⟨0, by omega, ?_⟩
          intro heq
          have hval := congrArg Fin.val heq
          have h1 := hX'_ge ⟨k.val + 0, by omega⟩ (by dsimp; omega)
          have h2 := hX'_lt ⟨0, by omega⟩ hs₀_pos
          omega
    · change overlapMatch X' Y' k = M.xy k
      by_cases hk : k.val < s₀.val
      · rw [hs₀_min k hk]
        apply overlapMatch_eq_false_iff.mpr
        refine ⟨0, by omega, ?_⟩
        intro heq
        have hval := congrArg Fin.val heq
        have h1 := hX'_lt ⟨k.val + 0, by omega⟩ (by dsimp; omega)
        have h2 := hY'_lt ⟨0, by omega⟩ hL_pos
        omega
      · let k' : Fin L := ⟨k.val - s₀.val, by omega⟩
        have hxy'_eq : overlapMatch X' Y' k = overlapMatch W' W' k' := by
          cases hw'k : overlapMatch W' W' k' with
          | true =>
            apply overlapMatch_eq_true_iff.mpr
            intro j hj
            have h1 := overlapMatch_eq_true_iff.mp hw'k j (by dsimp [k']; omega)
            have hnot1 : ¬ k.val + j < s₀.val := by omega
            have hjL : j < L := by omega
            have hidx1 : (⟨k.val + j - s₀.val, by omega⟩ : Fin L) = ⟨k'.val + j, by dsimp [k']; omega⟩ :=
              Fin.ext (by dsimp [k']; omega)
            have hidx2 : (⟨j, by omega⟩ : Fin L) = ⟨j, hjL⟩ := Fin.ext rfl
            apply Fin.ext
            simp only [X', Y', hnot1, hjL, ↓reduceDIte]
            rw [hidx1, hidx2]
            exact congrArg Fin.val h1
          | false =>
            rcases overlapMatch_eq_false_iff.mp hw'k with ⟨j, hj, hne⟩
            have hj' : k.val + j - s₀.val < L := by dsimp [k'] at hj; omega
            apply overlapMatch_eq_false_iff.mpr
            refine ⟨j, by dsimp [k'] at hj; omega, ?_⟩
            have hnot1 : ¬ k.val + j < s₀.val := by omega
            have hjL : j < L := by omega
            have hidx1 : (⟨k.val + j - s₀.val, hj'⟩ : Fin L) = ⟨k'.val + j, hj⟩ :=
              Fin.ext (by dsimp [k']; omega)
            have hidx2 : (⟨j, by omega⟩ : Fin L) = ⟨j, hjL⟩ := Fin.ext rfl
            intro heq
            apply hne
            apply Fin.ext
            have hval := congrArg Fin.val heq
            simp only [X', Y', hnot1, hjL, ↓reduceDIte] at hval
            rw [← hidx1, ← hidx2]
            exact hval
        have hxy_eq : overlapMatch X Y k = overlapMatch W W k' := by
          cases hwk : overlapMatch W W k' with
          | true =>
            apply overlapMatch_eq_true_iff.mpr
            intro j hj
            have h1 := overlapMatch_eq_true_iff.mp hwk j (by dsimp [k']; omega)
            have hXw := hXY_W (k'.val + j) (by dsimp [k']; omega)
            have hidxX : (⟨s₀.val + (k'.val + j), by dsimp [k']; omega⟩ : Fin m) = ⟨k.val + j, hj⟩ :=
              Fin.ext (by dsimp [k']; omega)
            have hidxW : (⟨k'.val + j, by dsimp [k']; omega⟩ : Fin L) = ⟨k'.val + j, by dsimp [k']; omega⟩ := rfl
            rw [hidxX] at hXw
            have hYw : Y ⟨j, by omega⟩ = W ⟨j, by omega⟩ := rfl
            rw [hXw, hYw]
            exact h1
          | false =>
            rcases overlapMatch_eq_false_iff.mp hwk with ⟨j, hj, hne⟩
            have hj' : s₀.val + (k'.val + j) < m := by dsimp [k'] at hj ⊢; omega
            have hj_m : k.val + j < m := by dsimp [k'] at hj; omega
            apply overlapMatch_eq_false_iff.mpr
            refine ⟨j, hj_m, ?_⟩
            have hXw := hXY_W (k'.val + j) hj'
            have hidxX : (⟨s₀.val + (k'.val + j), hj'⟩ : Fin m) =
                ⟨k.val + j, by dsimp [k'] at hj; omega⟩ :=
              Fin.ext (by dsimp [k']; omega)
            rw [hidxX] at hXw
            have hYw : Y ⟨j, by omega⟩ = W ⟨j, by omega⟩ := rfl
            rw [hXw, hYw]
            exact hne
        have hMk : M.xy k = overlapMatch X Y k := by
          have hc : (corrMatrixOf X Y).xy k = M.xy k := by rw [hM]
          exact hc.symm
        have hW'k' : overlapMatch W' W' k' = overlapMatch W W k' := congrFun hW' k'
        rw [hxy'_eq, hMk, hxy_eq, hW'k']
    · change overlapMatch Y' X' k = M.yx k
      rw [hyx k]
      apply overlapMatch_eq_false_iff.mpr
      refine ⟨0, by omega, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      have h2 := hX'_lt ⟨0, by omega⟩ hs₀_pos
      by_cases hkL : k.val + 0 < L
      · have h1 := hY'_lt ⟨k.val + 0, by omega⟩ hkL
        omega
      · have h1 := hY'_ge ⟨k.val + 0, by omega⟩ (by dsimp; omega)
        omega
    · change overlapMatch Y' Y' k = M.yy k
      by_cases hk0 : k.val = 0
      · have hY'0 : overlapMatch Y' Y' k = true := overlapMatch_eq_true_iff.mpr fun j hj => by
          congr 1; exact Fin.ext (by dsimp; omega)
        have hM0 : M.yy k = true := by
          have hc : (corrMatrixOf X Y).yy k = M.yy k := by rw [hM]
          rw [← hc]
          exact overlapMatch_eq_true_iff.mpr fun j hj => by
            congr 1; exact Fin.ext (by dsimp; omega)
        rw [hY'0, hM0]
      · rw [hyy k (by omega)]
        apply overlapMatch_eq_false_iff.mpr
        by_cases hks : k.val < s₀.val
        · refine ⟨L - 1, by omega, ?_⟩
          intro heq
          have hval := congrArg Fin.val heq
          have h1 := hY'_ge ⟨k.val + (L - 1), by omega⟩ (by dsimp; omega)
          have h2 := hY'_lt ⟨L - 1, by omega⟩ (by dsimp; omega)
          omega
        · refine ⟨m - 1 - k.val, by omega, ?_⟩
          intro heq
          have hval := congrArg Fin.val heq
          have h1 := hY'_ge ⟨k.val + (m - 1 - k.val), by omega⟩ (by dsimp; omega)
          have h2 := hY'_lt ⟨m - 1 - k.val, by omega⟩ (by dsimp; omega)
          omega

/-- Combined Regime A1 + generalized Regime A2 when `YX = 0^m` and diagonal shifts
    `> 0` are `false`. -/
theorem pair_saturation_unborderedDiag_yxZero {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (hxx : ∀ s : Fin m, 0 < s.val → M.xx s = false)
    (hyy : ∀ s : Fin m, 0 < s.val → M.yy s = false)
    (hyx : ∀ s : Fin m, M.yx s = false) :
    Realizable m 4 M := by
  cases hft : findFirstTrue M.xy 0 m with
  | none =>
    have hxy : ∀ s : Fin m, M.xy s = false := fun s =>
      findFirstTrue_none M.xy 0 m hft s (Nat.zero_le _) (by omega)
    exact pair_saturation_unbordered hreal hxy hyx
  | some s₀ =>
    rcases findFirstTrue_some M.xy 0 m s₀ hft with ⟨_, hs₀_true, hs₀_min⟩
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) s₀.isLt
    have hs₀_pos : 0 < s₀.val := by
      cases hsval : s₀.val with
      | zero =>
        exfalso
        have hs0 : s₀ = ⟨0, hm⟩ := Fin.ext hsval
        rw [hs0, xy_zero_eq_false hreal hm] at hs₀_true
        exact Bool.noConfusion hs₀_true
      | succ _ => exact Nat.zero_lt_succ _
    exact pair_saturation_oneSided_unborderedDiag_at hreal hxx hyy hyx s₀ hs₀_pos hs₀_true
      (fun s hs => hs₀_min s (Nat.zero_le _) hs)

/-- Symmetry-closed generalized Regime A2: if all positive shifts of `XX` and `YY`
    are `false` and at least one cross-correlation entry (`XY` or `YX`) is identically
    `false`, then `M` is realizable over `Fin 4`. -/
theorem pair_saturation_unborderedDiag_oneSided {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (hxx : ∀ s : Fin m, 0 < s.val → M.xx s = false)
    (hyy : ∀ s : Fin m, 0 < s.val → M.yy s = false)
    (hone : (∀ s : Fin m, M.xy s = false) ∨ (∀ s : Fin m, M.yx s = false)) :
    Realizable m 4 M := by
  rcases hone with hxy | hyx
  · have hrealT : Realizable m q M.transpose :=
      realizable_of_sameCorrClass hreal (Or.inr (Or.inl rfl))
    have h4T : Realizable m 4 M.transpose :=
      pair_saturation_unborderedDiag_yxZero hrealT hxx hyy hxy
    have hTT : M = M.transpose.transpose := by
      cases M
      rfl
    rw [hTT]
    exact realizable_of_sameCorrClass h4T (Or.inr (Or.inl rfl))
  · exact pair_saturation_unborderedDiag_yxZero hreal hxx hyy hyx

end WordOverlapProofs.Pair
