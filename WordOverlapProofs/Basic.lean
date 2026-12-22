/-
  Purpose: Core word, boolean correlation vector, and overlap-indicator definitions
  shared across single-word and pair-correlation formalizations.
  Main exports: `Word`, `BoolVec`, `Word.castLE`, `Word.reverse`, `overlapMatch`,
  and associated equivalence and symmetry lemmas.
  Key idea: Model finite words as `Fin m → Fin q`, prove pointwise decidable
  equality, and characterize suffix–prefix overlap agreement and reversal.
  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/

namespace WordOverlapProofs

/-- A word of length `m` over an alphabet of size `q`. -/
abbrev Word (m q : Nat) := Fin m → Fin q

/-- A length-`m` boolean vector (correlation bit-vector). -/
abbrev BoolVec (m : Nat) := Fin m → Bool

/-- Pointwise decidable equality on `BoolVec m` (`Fin m → Bool`). -/
instance instDecidableEqBoolVec {m : Nat} : DecidableEq (BoolVec m) := fun u v =>
  if h : (List.finRange m).all (fun s => u s == v s) = true then
    isTrue (by
      funext s
      exact beq_iff_eq.mp (List.all_eq_true.mp h s (List.mem_finRange s)))
  else
    isFalse (by
      intro heq
      subst heq
      apply h
      exact List.all_eq_true.mpr fun s _ => beq_self_eq_true (u s))

/-- Pointwise decidable equality on `Word m q` (`Fin m → Fin q`). -/
instance instDecidableEqWord {m q : Nat} : DecidableEq (Word m q) := fun u v =>
  if h : (List.finRange m).all (fun i => u i == v i) = true then
    isTrue (by
      funext i
      exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse (by
      intro heq
      subst heq
      apply h
      exact List.all_eq_true.mpr fun i _ => beq_self_eq_true (u i))

/-- Construct a `BoolVec m` from a `List Bool` (defaulting to `false` past the list end). -/
def BoolVec.ofList (m : Nat) (bs : List Bool) : BoolVec m :=
  fun i => bs.getD i.val false

/-- Construct a `Word m q` from a `List (Fin q)` (defaulting to `0` past the list end). -/
def Word.ofList (m q : Nat) (xs : List (Fin q)) (hq : 0 < q := by decide) : Word m q :=
  fun i => xs.getD i.val ⟨0, hq⟩

/-- Embed a word over `Fin q₁` into `Fin q₂` when `q₁ ≤ q₂`. -/
def Word.castLE {m q₁ q₂ : Nat} (h : q₁ ≤ q₂) (w : Word m q₁) : Word m q₂ :=
  fun i => ⟨(w i).val, Nat.lt_of_lt_of_le (w i).isLt h⟩

/-- Reverse a word of length `m`. -/
def Word.reverse {m q : Nat} (w : Word m q) : Word m q :=
  fun i => w ⟨m - 1 - i.val, by omega⟩

/-- Word reversal is an involution. -/
theorem Word.reverse_reverse {m q : Nat} (w : Word m q) :
    w.reverse.reverse = w := by
  funext i
  simp only [Word.reverse]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- Word reversal is injective. -/
theorem Word.reverse_injective {m q : Nat} {u v : Word m q}
    (h : u.reverse = v.reverse) : u = v := by
  have := congrArg Word.reverse h
  simpa [Word.reverse_reverse] using this

/-- Embedding words into a larger alphabet via `Word.castLE` is injective. -/
theorem Word.castLE_injective {m q₁ q₂ : Nat} (hq : q₁ ≤ q₂) {u v : Word m q₁}
    (h : u.castLE hq = v.castLE hq) : u = v := by
  funext i
  have hi := congrArg Fin.val (congrFun h i)
  exact Fin.ext hi

/-- Overlap agreement predicate for two length-`m` words `(u, v)` at shift `s`:
    `true` iff `u[s + j] = v[j]` for all `0 ≤ j < m - s`. -/
def overlapMatch {m q : Nat} (u v : Word m q) (s : Fin m) : Bool :=
  (List.range (m - s.val)).all fun j =>
    if h : s.val + j < m then
      decide (u ⟨s.val + j, h⟩ = v ⟨j, by omega⟩)
    else
      true

/-- `overlapMatch u v s` is `true` iff `u[s + j] = v[j]` for every overlapping offset `j`. -/
theorem overlapMatch_eq_true_iff {m q : Nat} {u v : Word m q} {s : Fin m} :
    overlapMatch u v s = true ↔
      ∀ (j : Nat) (hj : s.val + j < m), u ⟨s.val + j, hj⟩ = v ⟨j, by omega⟩ := by
  unfold overlapMatch
  rw [List.all_eq_true]
  constructor
  · intro hall j hj
    have hmem : j ∈ List.range (m - s.val) := List.mem_range.mpr (by omega)
    have h := hall j hmem
    simp only [hj, ↓reduceDIte, decide_eq_true_eq] at h
    exact h
  · intro hall j hmem
    have hj : s.val + j < m := by
      have := List.mem_range.mp hmem
      omega
    simp only [hj, ↓reduceDIte, decide_eq_true_eq]
    exact hall j hj

/-- `overlapMatch u v s` is `false` iff some overlapping offset `j` satisfies `u[s + j] ≠ v[j]`. -/
theorem overlapMatch_eq_false_iff {m q : Nat} {u v : Word m q} {s : Fin m} :
    overlapMatch u v s = false ↔
      ∃ (j : Nat) (hj : s.val + j < m), u ⟨s.val + j, hj⟩ ≠ v ⟨j, by omega⟩ := by
  constructor
  · intro hfalse
    apply Classical.byContradiction
    intro hno
    have htrue : overlapMatch u v s = true :=
      overlapMatch_eq_true_iff.mpr fun j hj =>
        Classical.byContradiction fun hne => hno ⟨j, hj, hne⟩
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · rintro ⟨j, hj, hne⟩
    cases h : overlapMatch u v s with
    | false => rfl
    | true => exact absurd (overlapMatch_eq_true_iff.mp h j hj) hne

/-- Embedding both words into a larger alphabet preserves the overlap indicator. -/
theorem overlapMatch_castLE {m q₁ q₂ : Nat} (hq : q₁ ≤ q₂)
    (u v : Word m q₁) (s : Fin m) :
    overlapMatch (u.castLE hq) (v.castLE hq) s = overlapMatch u v s := by
  cases h : overlapMatch u v s with
  | true =>
    apply overlapMatch_eq_true_iff.mpr
    intro j hj
    have heq := overlapMatch_eq_true_iff.mp h j hj
    exact Fin.ext (by dsimp [Word.castLE]; exact congrArg Fin.val heq)
  | false =>
    rcases overlapMatch_eq_false_iff.mp h with ⟨j, hj, hne⟩
    apply overlapMatch_eq_false_iff.mpr
    refine ⟨j, hj, ?_⟩
    intro heq
    exact hne (Fin.ext (by simpa [Word.castLE] using congrArg Fin.val heq))

/-- Reversing both words swaps the direction of overlap:
    `overlapMatch u.reverse v.reverse s = overlapMatch v u s`. -/
theorem overlapMatch_reverse {m q : Nat} (u v : Word m q) (s : Fin m) :
    overlapMatch u.reverse v.reverse s = overlapMatch v u s := by
  cases h : overlapMatch v u s with
  | true =>
    apply overlapMatch_eq_true_iff.mpr
    intro j hj
    have h1 := overlapMatch_eq_true_iff.mp h (m - 1 - s.val - j) (by omega)
    simp only [Word.reverse]
    have hi1 : (⟨m - 1 - (s.val + j), by omega⟩ : Fin m) = ⟨m - 1 - s.val - j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hi2 : (⟨m - 1 - j, by omega⟩ : Fin m) = ⟨s.val + (m - 1 - s.val - j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi1, hi2]
    exact h1.symm
  | false =>
    rcases overlapMatch_eq_false_iff.mp h with ⟨j, hj, hne⟩
    apply overlapMatch_eq_false_iff.mpr
    refine ⟨m - 1 - s.val - j, by omega, ?_⟩
    simp only [Word.reverse]
    have hi1 : (⟨m - 1 - (s.val + (m - 1 - s.val - j)), by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hi2 : (⟨m - 1 - (m - 1 - s.val - j), by omega⟩ : Fin m) = ⟨s.val + j, hj⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi1, hi2]
    exact fun heq => hne heq.symm

end WordOverlapProofs
