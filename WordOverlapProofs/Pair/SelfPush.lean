/-
  Purpose:
    Same-word blocking-shift lower bounds and short-shift exclusion for a
    single masked word.

  Main exports:
    - `selfBlocks_le_sub_dstar`, `xx_push_lemma`, `selfBlocks_same_shift_eq_col`

  Key idea:
    Two self-blocking shifts `s₁ < s₂` for distinct colours push target symbols
    leftward by `s₁` at every step, contradicting `posDist ≥ d*` if `s₁ ≤ d*`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.MaskedWordDefs

namespace WordOverlapProofs.Pair

/-! ### Universal Same-Word `XX`-Push Lemma -/

/-- Any blocking self-shift `XX(s)` satisfies `s ≤ m - 1 - d*`, since its window
    must reach at least one `.target` position (which lies at `posDist ≥ d*`). -/
theorem selfBlocks_le_sub_dstar {m q dstar s : Nat} {X : MaskedWord m q} {c : Fin q}
    (hb : SelfBlocks X c s) (hmin : ∀ u : Fin m, X u = .target → dstar ≤ posDist m u) :
    s ≤ m - 1 - dstar := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨hstar, _⟩ | ⟨_, hstar⟩⟩
  · have hd := hmin ⟨j, by omega⟩ hstar; dsimp [posDist] at hd; omega
  · have hd := hmin ⟨j + s, hj⟩ hstar; dsimp [posDist] at hd; omega

private theorem xx_push_case_left {m q dstar s₁ s₂ : Nat} {X : MaskedWord m q} {c₁ c₂ : Fin q}
    (hb₁ : SelfBlocks X c₁ s₁) (hb₂ : SelfBlocks X c₂ s₂)
    (hne : c₁ ≠ c₂) (hlt : s₁ < s₂) (hs₁_le : s₁ ≤ dstar)
    (hmin : ∀ w : Fin m, X w = .target → dstar ≤ posDist m w) :
    ∀ (u : Nat) (hu : u + s₂ < m),
      X ⟨u, by omega⟩ = .target → X ⟨u + s₂, hu⟩ = .col c₂ → False := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu hstar hc₂
    have hs₁_pos : 0 < s₁ := hb₁.1
    have hd_u := hmin ⟨u, by omega⟩ hstar
    have hsu : s₁ ≤ u := by dsimp [posDist] at hd_u; omega
    let u' := u + s₂ - s₁
    have hu' : u' + s₁ < m := by omega
    have hu'_lt : u' < m := by omega
    have hrel₁ := selfBlocks_pair_rel hb₁ hu'
    have hidx_us₂ : (⟨u' + s₁, hu'⟩ : Fin m) = ⟨u + s₂, hu⟩ := Fin.ext (by dsimp [u']; omega)
    rw [hidx_us₂, hc₂] at hrel₁
    have hu'_col : X ⟨u', hu'_lt⟩ = .col c₂ := by
      rcases hrel₁ with heq | ⟨_, hcol⟩ | ⟨_, hst⟩
      · exact heq
      · exact absurd (MaskedSym.col_inj hcol) hne.symm
      · exact absurd hst MaskedSym.col_ne_target
    have hprev₁ := selfBlocks_pair_rel hb₁ (j := u - s₁) (by omega)
    have hidx_u : (⟨(u - s₁) + s₁, by omega⟩ : Fin m) = ⟨u, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx_u, hstar] at hprev₁
    have hprev₂ := selfBlocks_pair_rel hb₂ (j := u - s₁) (by omega)
    have hidx_u' : (⟨(u - s₁) + s₂, by omega⟩ : Fin m) = ⟨u', hu'_lt⟩ :=
      Fin.ext (by dsimp [u']; omega)
    rw [hidx_u', hu'_col] at hprev₂
    have hprev_star : X ⟨u - s₁, by omega⟩ = .target := by
      rcases hprev₁ with heq₁ | ⟨hst₁, _⟩ | ⟨hcol₁, _⟩
      · exact heq₁
      · exact hst₁
      · rcases hprev₂ with heq₂ | ⟨hst₂, _⟩ | ⟨_, hst₂⟩
        · exact absurd (MaskedSym.col_inj (hcol₁.symm.trans heq₂)) hne
        · exact hst₂
        · exact absurd hst₂ MaskedSym.col_ne_target
    exact ih (u - s₁) (by omega) (by omega) hprev_star (by simpa [hidx_u'] using hu'_col)

/-- **Universal `s₁`-Push Lemma**:
    If `1 ≤ s₁ < s₂` block distinct colours `c₁ ≠ c₂` in `X` (without assuming `F` or shell reachability),
    then `s₁ ≥ d* + 1`. -/
theorem xx_push_lemma {m q dstar s₁ s₂ : Nat} {X : MaskedWord m q} {c₁ c₂ : Fin q}
    (hb₁ : SelfBlocks X c₁ s₁) (hb₂ : SelfBlocks X c₂ s₂)
    (hne : c₁ ≠ c₂) (hlt : s₁ < s₂)
    (hmin : ∀ u : Fin m, X u = .target → dstar ≤ posDist m u) :
    dstar + 1 ≤ s₁ :=
  Classical.byContradiction fun hnot => by
    have hs₁_le : s₁ ≤ dstar := by omega
    rcases hb₂.2.2.2 with ⟨j, hj, ⟨hstar, hcol⟩ | ⟨hcol, hstar⟩⟩
    · exact xx_push_case_left hb₁ hb₂ hne hlt hs₁_le hmin j hj hstar hcol
    · have hmin_rev : ∀ w : Fin m, X.reverse w = .target → dstar ≤ posDist m w := fun w hw => by
        have := hmin ⟨m - 1 - w.val, by omega⟩ hw
        rwa [posDist_reverse] at this
      exact xx_push_case_left (selfBlocks_reverse hb₁) (selfBlocks_reverse hb₂) hne hlt hs₁_le
        hmin_rev (m - 1 - s₂ - j) (by omega)
        (by
          change X ⟨m - 1 - (m - 1 - s₂ - j), _⟩ = .target
          rw [show (⟨m - 1 - (m - 1 - s₂ - j), by omega⟩ : Fin m) = ⟨j + s₂, hj⟩ from
            Fin.ext (by dsimp; omega)]
          exact hstar)
        (by
          change X ⟨m - 1 - (m - 1 - s₂ - j + s₂), _⟩ = .col c₂
          rw [show (⟨m - 1 - (m - 1 - s₂ - j + s₂), by omega⟩ : Fin m) = ⟨j, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact hcol)

/-- A single self-blocking shift `s` in `X` can block at most one colour. -/
theorem selfBlocks_same_shift_eq_col {m q s : Nat} {X : MaskedWord m q} {c₁ c₂ : Fin q}
    (hb₁ : SelfBlocks X c₁ s) (hb₂ : SelfBlocks X c₂ s) : c₁ = c₂ := by
  rcases hb₁.2.2.2 with ⟨j, hj, ⟨hstar, hcol⟩ | ⟨hcol, hstar⟩⟩
  · have h2 := selfBlocks_pair_rel hb₂ hj
    rw [hstar, hcol] at h2
    rcases h2 with h | ⟨_, hc⟩ | ⟨_, hc⟩
    · exact absurd h MaskedSym.target_ne_col
    · exact MaskedSym.col_inj hc
    · exact absurd hc MaskedSym.col_ne_target
  · have h2 := selfBlocks_pair_rel hb₂ hj
    rw [hcol, hstar] at h2
    rcases h2 with h | ⟨hc, _⟩ | ⟨hc, _⟩
    · exact absurd h MaskedSym.col_ne_target
    · exact absurd hc MaskedSym.col_ne_target
    · exact MaskedSym.col_inj hc

end WordOverlapProofs.Pair
