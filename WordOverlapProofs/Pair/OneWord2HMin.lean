/-
  Universal Same-Word `XX`-Push Lemma (`xx_push_lemma`) and short-shift exclusion
  helpers (`blocks1_le_sub_dstar`, `blocks1_same_shift_eq_col`) for one-word `2H_min`.
  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.VisibilityDefs

namespace WordOverlapProofs.Pair

private theorem sym_col_inj {q : Nat} {c₁ c₂ : Fin q} (h : (Sym.col c₁ : Sym q) = .col c₂) :
    c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col {q : Nat} {c : Fin q} (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star {q : Nat} {c : Fin q} (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

/-! ### Universal Same-Word `XX`-Push Lemma -/

/-- Any blocking self-shift `XX(s)` satisfies `s ≤ m - 1 - d*`, since its window
    must reach at least one `.star` slot (which lies at `slotDist ≥ d*`). -/
theorem blocks1_le_sub_dstar {m q dstar s : Nat} {X : PWord m q} {c : Fin q}
    (hb : Blocks1 X c s) (hmin : ∀ u : Fin m, X u = .star → dstar ≤ slotDist m u) :
    s ≤ m - 1 - dstar := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨hstar, _⟩ | ⟨_, hstar⟩⟩
  · have hd : dstar ≤ slotDist m ⟨j, by omega⟩ := hmin ⟨j, by omega⟩ hstar
    dsimp [slotDist] at hd
    omega
  · have hd : dstar ≤ slotDist m ⟨j + s, hj⟩ := hmin ⟨j + s, hj⟩ hstar
    dsimp [slotDist] at hd
    omega

private theorem xx_push_case_left {m q dstar s₁ s₂ : Nat} {X : PWord m q} {c₁ c₂ : Fin q}
    (hb₁ : Blocks1 X c₁ s₁) (hb₂ : Blocks1 X c₂ s₂)
    (hne : c₁ ≠ c₂) (hlt : s₁ < s₂) (hs₁_le : s₁ ≤ dstar)
    (hmin : ∀ w : Fin m, X w = .star → dstar ≤ slotDist m w) :
    ∀ (u : Nat) (hu : u + s₂ < m),
      X ⟨u, by omega⟩ = .star → X ⟨u + s₂, hu⟩ = .col c₂ → False := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu hstar hc₂
    have hs₁_pos : 0 < s₁ := hb₁.1
    have hd_u : dstar ≤ slotDist m ⟨u, by omega⟩ := hmin ⟨u, by omega⟩ hstar
    have hsu : s₁ ≤ u := by
      dsimp [slotDist] at hd_u
      omega
    let u' := u + s₂ - s₁
    have hu' : u' + s₁ < m := by omega
    have hu'_lt : u' < m := by omega
    have hrel₁ := blocks1_pair_rel hb₁ hu'
    have hidx_us₂ : (⟨u' + s₁, hu'⟩ : Fin m) = ⟨u + s₂, hu⟩ := Fin.ext (by dsimp [u']; omega)
    rw [hidx_us₂, hc₂] at hrel₁
    have hu'_col : X ⟨u', hu'_lt⟩ = .col c₂ := by
      rcases hrel₁ with heq | ⟨_, hcol⟩ | ⟨_, hst⟩
      · exact heq
      · exact absurd (sym_col_inj hcol) hne.symm
      · exact absurd hst sym_col_ne_star
    have hprev₁ := blocks1_pair_rel hb₁ (j := u - s₁) (by omega)
    have hidx_u : (⟨(u - s₁) + s₁, by omega⟩ : Fin m) = ⟨u, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx_u, hstar] at hprev₁
    have hprev₂ := blocks1_pair_rel hb₂ (j := u - s₁) (by omega)
    have hidx_u' : (⟨(u - s₁) + s₂, by omega⟩ : Fin m) = ⟨u', hu'_lt⟩ :=
      Fin.ext (by dsimp [u']; omega)
    rw [hidx_u', hu'_col] at hprev₂
    have hprev_star : X ⟨u - s₁, by omega⟩ = .star := by
      rcases hprev₁ with heq₁ | ⟨hst₁, _⟩ | ⟨hcol₁, _⟩
      · exact heq₁
      · exact hst₁
      · rcases hprev₂ with heq₂ | ⟨hst₂, _⟩ | ⟨_, hst₂⟩
        · exact absurd (sym_col_inj (hcol₁.symm.trans heq₂)) hne
        · exact hst₂
        · exact absurd hst₂ sym_col_ne_star
    exact ih (u - s₁) (by omega) (by omega) hprev_star (by simpa [hidx_u'] using hu'_col)

private theorem xx_push_case_right {m q dstar s₁ s₂ : Nat} {X : PWord m q} {c₁ c₂ : Fin q}
    (hb₁ : Blocks1 X c₁ s₁) (hb₂ : Blocks1 X c₂ s₂)
    (hne : c₁ ≠ c₂) (hlt : s₁ < s₂) (hs₁_le : s₁ ≤ dstar)
    (hmin : ∀ w : Fin m, X w = .star → dstar ≤ slotDist m w) :
    ∀ (k v : Nat), k = m - 1 - v → ∀ (hv_ge : s₂ ≤ v) (hv : v < m),
      X ⟨v, hv⟩ = .star → X ⟨v - s₂, by omega⟩ = .col c₂ → False := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hk hv_ge hv hstar hc₂
    have hs₁_pos : 0 < s₁ := hb₁.1
    have hd_v : dstar ≤ slotDist m ⟨v, hv⟩ := hmin ⟨v, hv⟩ hstar
    have hvs₁ : v + s₁ < m := by
      dsimp [slotDist] at hd_v
      omega
    let v' := v - s₂ + s₁
    have hv' : v' < m := by omega
    have hrel₁ := blocks1_pair_rel hb₁ (j := v - s₂) (by omega)
    have hidx_v' : (⟨(v - s₂) + s₁, by omega⟩ : Fin m) = ⟨v', hv'⟩ :=
      Fin.ext (by dsimp [v'])
    rw [hc₂, hidx_v'] at hrel₁
    have hv'_col : X ⟨v', hv'⟩ = .col c₂ := by
      rcases hrel₁ with heq | ⟨hst, _⟩ | ⟨hcol, _⟩
      · exact heq.symm
      · exact absurd hst sym_col_ne_star
      · exact absurd (sym_col_inj hcol) hne.symm
    have hnext₁ := blocks1_pair_rel hb₁ (j := v) hvs₁
    rw [hstar] at hnext₁
    have hnext₂ := blocks1_pair_rel hb₂ (j := v') (by omega)
    have hidx_vs₁ : (⟨v' + s₂, by omega⟩ : Fin m) = ⟨v + s₁, hvs₁⟩ :=
      Fin.ext (by dsimp [v']; omega)
    rw [hv'_col, hidx_vs₁] at hnext₂
    have hnext_star : X ⟨v + s₁, hvs₁⟩ = .star := by
      rcases hnext₁ with heq₁ | ⟨_, hcol₁⟩ | ⟨_, hst₁⟩
      · exact heq₁.symm
      · rcases hnext₂ with heq₂ | ⟨hst₂, _⟩ | ⟨_, hst₂⟩
        · exact absurd (sym_col_inj (hcol₁.symm.trans heq₂.symm)) hne
        · exact absurd hst₂ sym_col_ne_star
        · exact hst₂
      · exact hst₁
    have hidx_next : (⟨(v + s₁) - s₂, by omega⟩ : Fin m) = ⟨v', hv'⟩ :=
      Fin.ext (by dsimp [v']; omega)
    exact ih (m - 1 - (v + s₁)) (by omega) (v + s₁) rfl (by omega) hvs₁ hnext_star
      (by rw [hidx_next]; exact hv'_col)

/-- **Universal `s₁`-Push Lemma**:
    If `1 ≤ s₁ < s₂` block distinct colours `c₁ ≠ c₂` in `X` (without assuming `F` or visibility),
    then `s₁ ≥ d* + 1`. -/
theorem xx_push_lemma {m q dstar s₁ s₂ : Nat} {X : PWord m q} {c₁ c₂ : Fin q}
    (hb₁ : Blocks1 X c₁ s₁) (hb₂ : Blocks1 X c₂ s₂)
    (hne : c₁ ≠ c₂) (hlt : s₁ < s₂)
    (hmin : ∀ u : Fin m, X u = .star → dstar ≤ slotDist m u) :
    dstar + 1 ≤ s₁ := by
  exact Classical.byContradiction fun hnot => by
    have hs₁_le : s₁ ≤ dstar := by omega
    rcases hb₂.2.2.2 with ⟨j, hj, ⟨hstar, hcol⟩ | ⟨hcol, hstar⟩⟩
    · exact xx_push_case_left hb₁ hb₂ hne hlt hs₁_le hmin j hj hstar hcol
    · exact xx_push_case_right hb₁ hb₂ hne hlt hs₁_le hmin (m - 1 - (j + s₂)) (j + s₂) rfl
        (by omega) hj hstar (by
          have hidx : (⟨(j + s₂) - s₂, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hcol)

theorem blocks1_same_shift_eq_col {m q s : Nat} {X : PWord m q} {c₁ c₂ : Fin q}
    (hb₁ : Blocks1 X c₁ s) (hb₂ : Blocks1 X c₂ s) : c₁ = c₂ := by
  rcases hb₁.2.2.2 with ⟨j, hj, ⟨hstar, hcol⟩ | ⟨hcol, hstar⟩⟩
  · have h2 := blocks1_pair_rel hb₂ hj
    rw [hstar, hcol] at h2
    rcases h2 with h | ⟨_, hc⟩ | ⟨_, hc⟩
    · exact absurd h sym_star_ne_col
    · exact sym_col_inj hc
    · exact absurd hc sym_col_ne_star
  · have h2 := blocks1_pair_rel hb₂ hj
    rw [hcol, hstar] at h2
    rcases h2 with h | ⟨hc, _⟩ | ⟨hc, _⟩
    · exact absurd h sym_col_ne_star
    · exact absurd hc sym_col_ne_star
    · exact sym_col_inj hc

end WordOverlapProofs.Pair
