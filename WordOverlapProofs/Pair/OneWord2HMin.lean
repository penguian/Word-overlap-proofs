/-
  Universal Same-Word `XX`-Push Lemma and complete proof of One-Word `2H_min` (`XX ≤ 1`)
  by border contraction and Fine–Wilf's theorem.
  Zero external dependencies (Lean 4 core only).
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

/-! ### Border Contraction Helpers -/

private theorem reach1_not_qmark {m q dstar : Nat} {X : PWord m q} {u : Fin m}
    (hr : Reach1 X dstar u) : X u ≠ .qmark := by
  cases hr with
  | shell _ h _ => exact h
  | stepRight _ _ _ _ _ _ h => exact h
  | stepLeft _ _ _ _ _ _ h => exact h

private theorem reach1_gt_dstar_edge {m q dstar : Nat} {X : PWord m q}
    {v : Fin m} (hgt : dstar < slotDist m v) (hr : Reach1 X dstar v) :
    (∃ p, 0 < p ∧ p ≤ v.val ∧ FullMatch1 X p) ∨
      (∃ p, 0 < p ∧ v.val + p < m ∧ FullMatch1 X p) := by
  cases hr with
  | shell _ _ hle =>
    dsimp [slotDist] at hgt hle
    omega
  | stepRight u p hp0 hfm hbound _ _ =>
    exact Or.inl ⟨p, hp0, by dsimp; omega, hfm⟩
  | stepLeft u p hp0 hfm hbound _ _ =>
    exact Or.inr ⟨p, hp0, by dsimp; omega, hfm⟩

private theorem reach1_step_walk_right {m q dstar p₀ : Nat} {B : PWord m q}
    (hp₀_pos : 0 < p₀) (hBfm : FullMatch1 B p₀) :
    ∀ (k x : Nat) (hx : x + k * p₀ < m),
      Reach1 B dstar ⟨x, by omega⟩ → Reach1 B dstar ⟨x + k * p₀, hx⟩ := by
  intro k
  induction k with
  | zero =>
    intro x hx hrx
    simpa using hrx
  | succ k ih =>
    intro x hx hrx
    have hk_add : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
    have hx_add : x + k * p₀ + p₀ < m := by rw [Nat.add_assoc, ← hk_add]; exact hx
    have hprev : Reach1 B dstar ⟨x + k * p₀, by omega⟩ := ih x (by omega) hrx
    have hb_prev : B ⟨x + k * p₀, by omega⟩ ≠ .qmark := reach1_not_qmark hprev
    have hb_next : B ⟨x + k * p₀ + p₀, hx_add⟩ ≠ .qmark := by
      have heq := hBfm (x + k * p₀) hx_add
      rw [← heq]
      exact hb_prev
    have hstep := Reach1.stepRight ⟨x + k * p₀, by omega⟩ p₀ hp₀_pos hBfm hx_add hprev hb_next
    have hidx : (⟨x + (k + 1) * p₀, hx⟩ : Fin m) = ⟨x + k * p₀ + p₀, hx_add⟩ :=
      Fin.ext (by dsimp; rw [hk_add]; omega)
    rw [hidx]
    exact hstep

private theorem reach1_step_walk_left {m q dstar p₀ : Nat} {B : PWord m q}
    (hp₀_pos : 0 < p₀) (hBfm : FullMatch1 B p₀) :
    ∀ (k x : Nat) (hx : x < m) (hkl : k * p₀ ≤ x),
      Reach1 B dstar ⟨x, hx⟩ → Reach1 B dstar ⟨x - k * p₀, by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro x hx _ hrx
    simpa using hrx
  | succ k ih =>
    intro x hx hkl hrx
    have hk_add : (k + 1) * p₀ = k * p₀ + p₀ := Nat.succ_mul k p₀
    have hkl_sub : p₀ ≤ x - k * p₀ := by rw [hk_add] at hkl; omega
    have hprev : Reach1 B dstar ⟨x - k * p₀, by omega⟩ := ih x hx (by omega) hrx
    have hb_prev : B ⟨x - k * p₀, by omega⟩ ≠ .qmark := reach1_not_qmark hprev
    have hb_next : B ⟨x - k * p₀ - p₀, by omega⟩ ≠ .qmark := by
      have heq := hBfm (x - k * p₀ - p₀) (by omega)
      have hidx : (⟨x - k * p₀ - p₀ + p₀, by omega⟩ : Fin m) = ⟨x - k * p₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at heq
      rw [heq]
      exact hb_prev
    have hstep := Reach1.stepLeft ⟨x - k * p₀, by omega⟩ p₀ hp₀_pos hBfm hkl_sub hprev hb_next
    have hidx : (⟨x - (k + 1) * p₀, by omega⟩ : Fin m) = ⟨x - k * p₀ - p₀, by omega⟩ :=
      Fin.ext (by dsimp; rw [hk_add]; omega)
    rw [hidx]
    exact hstep

private theorem reach1_transfer {m p₀ m' q dstar : Nat} {X : PWord m q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : FullMatch1 X p₀)
    (hmin_p : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    (hm' : m' = m - p₀) (hmd : dstar + 2 ≤ m') (hpd : dstar + 1 ≤ p₀)
    (hgap : ∀ (v : Fin m), m' ≤ v.val → v.val < p₀ → X v = .qmark) :
    let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
    ∀ (u : Fin m), Reach1 X dstar u →
      ∀ (hu_ok : u.val < m' ∨ p₀ ≤ u.val),
        Reach1 B dstar ⟨if u.val < m' then u.val else u.val - p₀, by
          split <;> omega⟩ := by
  intro B u hr
  have hm_add : m' + p₀ = m := by omega
  induction hr with
  | shell u hnq hle =>
    intro hu_ok
    have hidx_eq : B ⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ = X u := by
      split
      · rfl
      · rename_i hge
        have hpv : p₀ ≤ u.val := by omega
        have heq := hp₀ (u.val - p₀) (by omega)
        have ha : (⟨(u.val - p₀) + p₀, by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
        rw [ha] at heq
        exact heq
    apply Reach1.shell
    · rw [hidx_eq]
      exact hnq
    · split <;> (dsimp [slotDist] at hle ⊢; omega)
  | stepRight u p hp0 hfm hbound hru hnq ih =>
    intro hsum_ok
    have hu_nq : X u ≠ .qmark := by
      have heq := hfm u.val hbound
      rw [heq]
      exact hnq
    have hu_ok : u.val < m' ∨ p₀ ≤ u.val := by
      by_cases h1 : u.val < m'
      · exact Or.inl h1
      · by_cases h2 : u.val < p₀
        · exact absurd (hgap u (by omega) h2) hu_nq
        · exact Or.inr (by omega)
    have hr_u := ih hu_ok
    have hp_ge : p₀ ≤ p := hmin_p p hp0 (by omega) hfm
    by_cases hp_eq : p = p₀
    · by_cases hsum_lt : u.val + p < m'
      · have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hup₀ : u.val + p₀ < m' := by rw [← hp_eq]; exact hsum_lt
        have hu_lt : u.val < m' := by omega
        have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val, hu_lt⟩ := Fin.ext (by simp [hu_lt])
        rw [hpi_u] at hr_u
        have hpi_sum : (⟨if u.val + p < m' then u.val + p else u.val + p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val + p₀, hup₀⟩ := Fin.ext (by simp [hsum_lt]; rw [hp_eq])
        rw [hpi_sum]
        have hidx_nq : B ⟨u.val + p₀, hup₀⟩ = X ⟨u.val + p, hbound⟩ := by
          dsimp [B]
          exact congrArg X (Fin.ext (by dsimp; rw [hp_eq]))
        exact Reach1.stepRight ⟨u.val, hu_lt⟩ p₀ hp₀_pos hBfm hup₀ hr_u (by rw [hidx_nq]; exact hnq)
      · have hu_lt : u.val < m' := by
          rcases hu_ok with h | h
          · exact h
          · omega
        have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val, hu_lt⟩ := Fin.ext (by simp [hu_lt])
        have hpi_sum : (⟨if u.val + p < m' then u.val + p else u.val + p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val, hu_lt⟩ := Fin.ext (by simp [hsum_lt]; omega)
        rw [hpi_u] at hr_u
        rw [hpi_sum]
        exact hr_u
    · have hp_gt : p₀ < p := by omega
      by_cases hp_le_m' : p ≤ m'
      · have hfw : FullMatch1 X (Nat.gcd p₀ p) :=
          fullMatch1_fine_wilf hp₀ hfm hp₀_pos hp0 (by
            have : Nat.gcd p₀ p ≤ p₀ := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega)
        have hgcd_eq : Nat.gcd p₀ p = p₀ := by
          have h1 : 0 < Nat.gcd p₀ p := Nat.gcd_pos_of_pos_left p hp₀_pos
          have h2 : Nat.gcd p₀ p < m := by
            have := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega
          have h3 := hmin_p (Nat.gcd p₀ p) h1 h2 hfw
          have h4 := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
          omega
        have hdvd : p₀ ∣ p := by
          rw [← hgcd_eq]
          exact Nat.gcd_dvd_right p₀ p
        rcases hdvd with ⟨k, hpk⟩
        have hk2 : 2 ≤ k := by
          cases k with
          | zero => simp at hpk; omega
          | succ k' =>
            cases k' with
            | zero => simp at hpk; exact absurd hpk.symm (Ne.symm hp_eq)
            | succ _ => omega
        have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
        have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hu_lt : u.val < m' := by omega
        have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val, hu_lt⟩ := Fin.ext (by simp [hu_lt])
        rw [hpi_u] at hr_u
        by_cases hsum_lt : u.val + p < m'
        · have hw := reach1_step_walk_right hp₀_pos hBfm k u.val (by omega) hr_u
          have hpi_sum : (⟨if u.val + p < m' then u.val + p else u.val + p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨u.val + k * p₀, by omega⟩ := Fin.ext (by simp [hsum_lt, hpk'])
          rw [hpi_sum]
          exact hw
        · have hk1 : (k - 1) * p₀ + p₀ = p := by
            rw [← hpk']
            cases k with
            | zero => omega
            | succ k' => simp [Nat.succ_mul]
          have hw := reach1_step_walk_right hp₀_pos hBfm (k - 1) u.val (by omega) hr_u
          have hpi_sum : (⟨if u.val + p < m' then u.val + p else u.val + p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨u.val + (k - 1) * p₀, by omega⟩ := Fin.ext (by simp [hsum_lt]; omega)
          rw [hpi_sum]
          exact hw
      · have hm'_lt_p : m' < p := by omega
        have hu_lt : u.val < m' := by omega
        have hp_sub_pos : 0 < p - p₀ := by omega
        have hBfm_sub : FullMatch1 B (p - p₀) := by
          intro j hj
          have hj_m : j + p < m := by omega
          have heq1 := hfm j hj_m
          have heq2 := hp₀ (j + (p - p₀)) (by omega)
          have hidx : (⟨j + (p - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + p, hj_m⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at heq2
          exact heq1.trans heq2.symm
        have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val, hu_lt⟩ := Fin.ext (by simp [hu_lt])
        rw [hpi_u] at hr_u
        have hpi_sum : (⟨if u.val + p < m' then u.val + p else u.val + p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val + (p - p₀), by omega⟩ :=
          Fin.ext (by simp [show ¬(u.val + p < m') by omega]; omega)
        rw [hpi_sum]
        have hnq_B : B ⟨u.val + (p - p₀), by omega⟩ ≠ .qmark := by
          have heq := hBfm_sub u.val (by omega)
          have hb_u : B ⟨u.val, hu_lt⟩ ≠ .qmark := reach1_not_qmark hr_u
          rw [← heq]
          exact hb_u
        have hsub_lt : u.val + (p - p₀) < m' := by
          have := hbound
          omega
        exact Reach1.stepRight ⟨u.val, hu_lt⟩ (p - p₀) hp_sub_pos hBfm_sub hsub_lt hr_u hnq_B
  | stepLeft u p hp0 hfm hbound hru hnq ih =>
    intro hdiff_ok
    have hu_nq : X u ≠ .qmark := by
      have heq := hfm (u.val - p) (by omega)
      have hidx : (⟨(u.val - p) + p, by omega⟩ : Fin m) = u := Fin.ext (by dsimp; omega)
      rw [hidx] at heq
      rw [← heq]
      exact hnq
    have hu_ok : u.val < m' ∨ p₀ ≤ u.val := by
      by_cases h1 : u.val < m'
      · exact Or.inl h1
      · by_cases h2 : u.val < p₀
        · exact absurd (hgap u (by omega) h2) hu_nq
        · exact Or.inr (by omega)
    have hr_u := ih hu_ok
    have hp_ge : p₀ ≤ p := hmin_p p hp0 (by omega) hfm
    by_cases hp_eq : p = p₀
    · by_cases hu_lt : u.val < m'
      · have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hup₀ : p₀ ≤ u.val := by rw [← hp_eq]; exact hbound
        have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val, hu_lt⟩ := Fin.ext (by simp [hu_lt])
        rw [hpi_u] at hr_u
        have hdiff_lt : u.val - p < m' := by omega
        have hpi_d : (⟨if u.val - p < m' then u.val - p else u.val - p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val - p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt]; rw [hp_eq])
        rw [hpi_d]
        have hidx_nq : B ⟨u.val - p₀, by omega⟩ = X ⟨u.val - p, by omega⟩ := by
          dsimp [B]
          exact congrArg X (Fin.ext (by dsimp; rw [hp_eq]))
        exact Reach1.stepLeft ⟨u.val, hu_lt⟩ p₀ hp₀_pos hBfm hup₀ hr_u (by rw [hidx_nq]; exact hnq)
      · have hu_ge_p : p₀ ≤ u.val := by
          rcases hu_ok with h | h
          · exact absurd h hu_lt
          · exact h
        have hdiff_lt : u.val - p < m' := by omega
        have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val - p₀, by omega⟩ := Fin.ext (by simp [hu_lt])
        have hpi_d : (⟨if u.val - p < m' then u.val - p else u.val - p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val - p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt]; omega)
        rw [hpi_u] at hr_u
        rw [hpi_d]
        exact hr_u
    · have hp_gt : p₀ < p := by omega
      by_cases hp_le_m' : p ≤ m'
      · have hfw : FullMatch1 X (Nat.gcd p₀ p) :=
          fullMatch1_fine_wilf hp₀ hfm hp₀_pos hp0 (by
            have : Nat.gcd p₀ p ≤ p₀ := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega)
        have hgcd_eq : Nat.gcd p₀ p = p₀ := by
          have h1 : 0 < Nat.gcd p₀ p := Nat.gcd_pos_of_pos_left p hp₀_pos
          have h2 : Nat.gcd p₀ p < m := by
            have := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
            omega
          have h3 := hmin_p (Nat.gcd p₀ p) h1 h2 hfw
          have h4 := Nat.le_of_dvd hp₀_pos (Nat.gcd_dvd_left p₀ p)
          omega
        have hdvd : p₀ ∣ p := by
          rw [← hgcd_eq]
          exact Nat.gcd_dvd_right p₀ p
        rcases hdvd with ⟨k, hpk⟩
        have hk2 : 2 ≤ k := by
          cases k with
          | zero => simp at hpk; omega
          | succ k' =>
            cases k' with
            | zero => simp at hpk; exact absurd hpk.symm (Ne.symm hp_eq)
            | succ _ => omega
        have hpk' : k * p₀ = p := by rw [Nat.mul_comm]; exact hpk.symm
        have hBfm : FullMatch1 B p₀ := fun j hj => hp₀ j (by omega)
        have hdiff_lt : u.val - p < m' := by omega
        by_cases hu_lt : u.val < m'
        · have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
              ⟨u.val, hu_lt⟩ := Fin.ext (by simp [hu_lt])
          rw [hpi_u] at hr_u
          have hw := reach1_step_walk_left hp₀_pos hBfm k u.val hu_lt (by omega) hr_u
          have hpi_d : (⟨if u.val - p < m' then u.val - p else u.val - p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨u.val - k * p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt, hpk'])
          rw [hpi_d]
          exact hw
        · have hu_ge_p : p₀ ≤ u.val := by
            rcases hu_ok with h | h
            · exact absurd h hu_lt
            · exact h
          have hk1 : (k - 1) * p₀ + p₀ = p := by
            rw [← hpk']
            cases k with
            | zero => omega
            | succ k' => simp [Nat.succ_mul]
          have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
              ⟨u.val - p₀, by omega⟩ := Fin.ext (by simp [hu_lt])
          rw [hpi_u] at hr_u
          have hw := reach1_step_walk_left hp₀_pos hBfm (k - 1) (u.val - p₀) (by omega) (by omega) hr_u
          have hpi_d : (⟨if u.val - p < m' then u.val - p else u.val - p - p₀, by split <;> omega⟩ : Fin m') =
              ⟨(u.val - p₀) - (k - 1) * p₀, by omega⟩ := Fin.ext (by simp [hdiff_lt]; omega)
          rw [hpi_d]
          exact hw
      · have hm'_lt_p : m' < p := by omega
        have hdiff_lt : u.val - p < m' := by omega
        have hu_ge_p : p₀ ≤ u.val := by omega
        have hu_not_lt : ¬(u.val < m') := by omega
        have hp_sub_pos : 0 < p - p₀ := by omega
        have hBfm_sub : FullMatch1 B (p - p₀) := by
          intro j hj
          have hj_m : j + p < m := by omega
          have heq1 := hfm j hj_m
          have heq2 := hp₀ (j + (p - p₀)) (by omega)
          have hidx : (⟨j + (p - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + p, hj_m⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at heq2
          exact heq1.trans heq2.symm
        have hpi_u : (⟨if u.val < m' then u.val else u.val - p₀, by split <;> omega⟩ : Fin m') =
            ⟨u.val - p₀, by omega⟩ := Fin.ext (by simp [hu_not_lt])
        rw [hpi_u] at hr_u
        have hpi_d : (⟨if u.val - p < m' then u.val - p else u.val - p - p₀, by split <;> omega⟩ : Fin m') =
            ⟨(u.val - p₀) - (p - p₀), by omega⟩ := Fin.ext (by simp [hdiff_lt]; omega)
        rw [hpi_d]
        have hidx_nq : B ⟨(u.val - p₀) - (p - p₀), by omega⟩ = X ⟨u.val - p, by omega⟩ := by
          dsimp [B]
          exact congrArg X (Fin.ext (by dsimp; omega))
        have hsub_le : p - p₀ ≤ u.val - p₀ := by
          have := hbound
          omega
        exact Reach1.stepLeft ⟨u.val - p₀, by omega⟩ (p - p₀) hp_sub_pos hBfm_sub hsub_le hr_u
          (by rw [hidx_nq]; exact hnq)

private theorem blocks1_descend {m p₀ m' q : Nat} {X : PWord m q} {c : Fin q} {s : Nat}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : FullMatch1 X p₀)
    (hm' : m' = m - p₀)
    (hgap : ∀ (v : Fin m), m' ≤ v.val → v.val < p₀ → X v = .qmark)
    (hb : Blocks1 X c s) :
    ∃ s', Blocks1 (fun i : Fin m' => X ⟨i.val, by omega⟩) c s' := by
  let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
  have hsm : s < m := hb.2.1
  have hne_p₀ : s ≠ p₀ := by
    intro heq
    subst heq
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · have := hp₀ j hj
      rw [hst, hcol] at this
      exact sym_star_ne_col this
    · have := hp₀ j hj
      rw [hcol, hst] at this
      exact sym_col_ne_star this
  by_cases hs_gt : p₀ < s
  · refine ⟨s - p₀, by omega, by omega, ?_, ?_⟩
    · intro j hj
      have hj_m : j + s < m := by omega
      have hrel := hb.2.2.1 j hj_m
      have heqB : B ⟨j + (s - p₀), hj⟩ = X ⟨j + s, hj_m⟩ := by
        dsimp [B]
        have h1 := hp₀ (j + (s - p₀)) (by omega)
        have hidx : (⟨j + (s - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + s, hj_m⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1
      simpa [B, heqB] using hrel
    · rcases hb.2.2.2 with ⟨j, hj, hw⟩
      refine ⟨j, by omega, ?_⟩
      have heqB : B ⟨j + (s - p₀), by omega⟩ = X ⟨j + s, hj⟩ := by
        dsimp [B]
        have h1 := hp₀ (j + (s - p₀)) (by omega)
        have hidx : (⟨j + (s - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + s, hj⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1
      simpa [B, heqB] using hw
  · have hs_lt : s < p₀ := by omega
    have hm'_ge_p₀ : p₀ ≤ m' := by
      exact Classical.byContradiction fun hlt => by
        have hm'_lt_p : m' < p₀ := by omega
        have hm's : m' + s < m := by omega
        exact blocks1_not_qmark_left hb hm's (hgap ⟨m', by omega⟩ (Nat.le_refl _) hm'_lt_p)
    rcases hb.2.2.2 with ⟨u, hu, huw⟩
    let r := u % p₀
    have hr_lt : r < p₀ := Nat.mod_lt u hp₀_pos
    have hr_m' : r < m' := by omega
    have hX_u_r : X ⟨u, by omega⟩ = X ⟨r, by omega⟩ := by
      have hmod : u % p₀ = r % p₀ := by simp [r, Nat.mod_eq_of_lt hr_lt]
      have htot := hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod X p₀).mp hp₀)
        ⟨u, by omega⟩ ⟨r, by omega⟩ hmod
      exact Sym.toFin_injective htot
    have hX_us_rs : X ⟨u + s, hu⟩ = X ⟨r + s, by omega⟩ := by
      have hmod : (u + s) % p₀ = (r + s) % p₀ := by
        dsimp [r]
        exact (Nat.mod_add_mod u p₀ s).symm
      have htot := hasPeriod_eq_of_mod_eq ((fullMatch1_iff_hasPeriod X p₀).mp hp₀)
        ⟨u + s, hu⟩ ⟨r + s, by omega⟩ hmod
      exact Sym.toFin_injective htot
    by_cases hrs_lt : r + s < m'
    · refine ⟨s, hb.1, by omega, ?_, ?_⟩
      · intro j hj
        exact hb.2.2.1 j (by omega)
      · refine ⟨r, hrs_lt, ?_⟩
        dsimp [B]
        rw [← hX_u_r, ← hX_us_rs]
        exact huw
    · refine ⟨p₀ - s, by omega, by omega, ?_, ?_⟩
      · intro j hj
        have hjp : j + p₀ < m := by omega
        have hrel := hb.2.2.1 (j + (p₀ - s)) (by omega)
        have hXj : X ⟨j, by omega⟩ = X ⟨j + p₀, hjp⟩ := hp₀ j (by omega)
        have hidx1 : (⟨j + (p₀ - s) + s, by omega⟩ : Fin m) = ⟨j + p₀, hjp⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hrel
        dsimp [B]
        rw [hXj]
        rcases hrel with ⟨hnq1, hnq2, hcase⟩
        refine ⟨hnq2, hnq1, ?_⟩
        rcases hcase with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inr ⟨hcol, hst⟩)
        · exact Or.inr (Or.inl ⟨hst, hcol⟩)
      · refine ⟨r + s - p₀, by omega, ?_⟩
        have hidx1 : (⟨(r + s - p₀) + (p₀ - s), by omega⟩ : Fin m') = ⟨r, hr_m'⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1]
        have hBr' : B ⟨r + s - p₀, by omega⟩ = X ⟨r + s, by omega⟩ := by
          dsimp [B]
          have heq := hp₀ (r + s - p₀) (by omega)
          have hidx2 : (⟨(r + s - p₀) + p₀, by omega⟩ : Fin m) = ⟨r + s, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx2] at heq
          exact heq
        have hBr : B ⟨r, hr_m'⟩ = X ⟨r, by omega⟩ := rfl
        change B ⟨r + s - p₀, by omega⟩ = .star ∧ B ⟨r, hr_m'⟩ = .col c ∨
          B ⟨r + s - p₀, by omega⟩ = .col c ∧ B ⟨r, hr_m'⟩ = .star
        rw [hBr', hBr, ← hX_us_rs, ← hX_u_r]
        rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩

/-! ### Complete One-Word `2H_min` Theorem -/

/-- **One-Word `2H_min` Theorem (`XX ≤ 1`)**:
    In a partial word `X` with `HasMinStarDist1 X dstar` and visibility reachability
    from every non-`?` slot to `Shell(X) = {u : slotDist m u ≤ d*}` (with no `*`-connectivity
    assumed), at most one colour can admit a blocking self-shift. -/
theorem one_word_2hmin_at_most_one :
    ∀ (m : Nat) {q : Nat} (X : PWord m q) (dstar : Nat)
      {c₁ c₂ : Fin q} {s₁ s₂ : Nat},
      HasMinStarDist1 X dstar →
      (∀ u : Fin m, X u ≠ .qmark → Reach1 X dstar u) →
      Blocks1 X c₁ s₁ → Blocks1 X c₂ s₂ → c₁ = c₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q X dstar c₁ c₂ s₁ s₂ hmin hvis hb₁ hb₂
    have hlt_absurd : ∀ {cₐ c_b : Fin q} {sₐ s_b : Nat},
        sₐ < s_b → cₐ ≠ c_b → Blocks1 X cₐ sₐ → Blocks1 X c_b s_b → False := by
      intro cₐ c_b sₐ s_b hlt hne hbₐ hb_b
      have hsₐ_ge : dstar + 1 ≤ sₐ := xx_push_lemma hbₐ hb_b hne hlt hmin.2
      have hs_b_le : s_b ≤ m - 1 - dstar := blocks1_le_sub_dstar hb_b hmin.2
      have hm_ge : 2 * dstar + 3 ≤ m := by omega
      have hwₐ_ge : dstar + 2 ≤ m - sₐ := by omega
      have hd1_lt : dstar + 1 < m := by omega
      have hnq_d1 : X ⟨dstar + 1, hd1_lt⟩ ≠ .qmark :=
        blocks1_not_qmark_left hbₐ (j := dstar + 1) (by omega)
      have hr_d1 : Reach1 X dstar ⟨dstar + 1, hd1_lt⟩ := hvis ⟨dstar + 1, hd1_lt⟩ hnq_d1
      have hgt_d1 : dstar < slotDist m ⟨dstar + 1, hd1_lt⟩ := by
        dsimp [slotDist]
        omega
      have hex_p : ∃ p, 0 < p ∧ p < m ∧ FullMatch1 X p := by
        rcases reach1_gt_dstar_edge hgt_d1 hr_d1 with ⟨p, hp0, hple, hfm⟩ | ⟨p, hp0, hplt, hfm⟩
        · exact ⟨p, hp0, by dsimp at hple; omega, hfm⟩
        · exact ⟨p, hp0, by dsimp at hplt; omega, hfm⟩
      rcases exists_min_nat hex_p with ⟨p₀, ⟨hp₀_pos, hp₀_lt, hp₀_fm⟩, hmin_p⟩
      have hp₀_ge : dstar + 1 ≤ p₀ := by
        exact Classical.byContradiction fun hnot => by
          have hp₀_le : p₀ ≤ dstar := by omega
          rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
          have hcases : u₀.val = dstar ∨ m - 1 - u₀.val = dstar := by
            dsimp [slotDist] at hu₀_dist
            omega
          rcases hcases with hu_l | hu_r
          · have hshift : X ⟨u₀.val - p₀, by omega⟩ = .star := by
              have h := hp₀_fm (u₀.val - p₀) (by omega)
              have ha : (⟨(u₀.val - p₀) + p₀, by omega⟩ : Fin m) = u₀ :=
                Fin.ext (by dsimp; omega)
              rw [ha] at h
              exact h.trans hu₀_st
            have hd := hmin.2 ⟨u₀.val - p₀, by omega⟩ hshift
            dsimp [slotDist] at hd
            omega
          · have hshift : X ⟨u₀.val + p₀, by omega⟩ = .star := by
              have h := hp₀_fm u₀.val (by omega)
              exact h.symm.trans hu₀_st
            have hd := hmin.2 ⟨u₀.val + p₀, by omega⟩ hshift
            dsimp [slotDist] at hd
            omega
      have hp₀_le : p₀ ≤ m - dstar - 2 := by
        by_cases hpeq : p₀ = dstar + 1
        · omega
        · rcases reach1_gt_dstar_edge hgt_d1 hr_d1 with ⟨p, hp0, hple, hfm⟩ | ⟨p, hp0, hplt, hfm⟩
          · have hple' : p ≤ dstar + 1 := hple
            have hpge' : p₀ ≤ p := hmin_p p ⟨hp0, by omega, hfm⟩
            omega
          · have hplt' : (dstar + 1) + p < m := hplt
            have hpge' : p₀ ≤ p := hmin_p p ⟨hp0, by omega, hfm⟩
            omega
      let m' := m - p₀
      let B : PWord m' q := fun i => X ⟨i.val, by omega⟩
      have hm'_ge : dstar + 2 ≤ m' := by dsimp [m']; omega
      have hm'_lt : m' < m := by dsimp [m']; omega
      have hgap : ∀ (v : Fin m), m' ≤ v.val → v.val < p₀ → X v = .qmark := by
        intro v hvm hvp
        exact Classical.byContradiction fun hnq => by
          have hgt_v : dstar < slotDist m v := by
            dsimp [slotDist, m'] at hvm ⊢
            omega
          rcases reach1_gt_dstar_edge hgt_v (hvis v hnq) with ⟨p, hp0, hple, hfm⟩ | ⟨p, hp0, hplt, hfm⟩
          · have := hmin_p p ⟨hp0, by omega, hfm⟩
            omega
          · have := hmin_p p ⟨hp0, by omega, hfm⟩
            dsimp [m'] at hvm
            omega
      have hm'_ge_2d : 2 * dstar + 1 ≤ m' := by
        rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
        have hcases : u₀.val = dstar ∨ m - 1 - u₀.val = dstar := by
          dsimp [slotDist] at hu₀_dist
          omega
        rcases hcases with hu_l | hu_r
        · have hd_suf : X ⟨dstar + p₀, by omega⟩ = .star := by
            have h := hp₀_fm dstar (by omega)
            have ha : (⟨dstar, by omega⟩ : Fin m) = u₀ := Fin.ext (by dsimp; exact hu_l.symm)
            rw [ha] at h
            exact h.symm.trans hu₀_st
          have hd := hmin.2 ⟨dstar + p₀, by omega⟩ hd_suf
          dsimp [slotDist] at hd
          dsimp [m']
          omega
        · have hd_pre : X ⟨u₀.val - p₀, by omega⟩ = .star := by
            have h := hp₀_fm (u₀.val - p₀) (by omega)
            have ha : (⟨(u₀.val - p₀) + p₀, by omega⟩ : Fin m) = u₀ := Fin.ext (by dsimp; omega)
            rw [ha] at h
            exact h.trans hu₀_st
          have hd := hmin.2 ⟨u₀.val - p₀, by omega⟩ hd_pre
          dsimp [slotDist] at hd
          dsimp [m']
          omega
      have hmin_B : HasMinStarDist1 B dstar := by
        constructor
        · rcases hmin.1 with ⟨u₀, hu₀_st, hu₀_dist⟩
          have hcases : u₀.val = dstar ∨ m - 1 - u₀.val = dstar := by
            dsimp [slotDist] at hu₀_dist
            omega
          rcases hcases with hu_l | hu_r
          · refine ⟨⟨dstar, by omega⟩, ?_, ?_⟩
            · dsimp [B]
              have ha : (⟨dstar, by omega⟩ : Fin m) = u₀ := Fin.ext (by dsimp; exact hu_l.symm)
              rw [ha]
              exact hu₀_st
            · dsimp [slotDist]; omega
          · refine ⟨⟨u₀.val - p₀, by dsimp [m']; omega⟩, ?_, ?_⟩
            · dsimp [B]
              have heq := hp₀_fm (u₀.val - p₀) (by omega)
              have ha : (⟨(u₀.val - p₀) + p₀, by omega⟩ : Fin m) = u₀ :=
                Fin.ext (by dsimp; omega)
              rw [ha] at heq
              exact heq.trans hu₀_st
            · dsimp [slotDist, m']; omega
        · intro i hi_st
          have hd₁ : dstar ≤ slotDist m ⟨i.val, by omega⟩ := hmin.2 ⟨i.val, by omega⟩ hi_st
          have hi_suf : X ⟨i.val + p₀, by dsimp [m'] at i; omega⟩ = .star := by
            have h := hp₀_fm i.val (by dsimp [m'] at i; omega)
            exact h.symm.trans hi_st
          have hd₂ : dstar ≤ slotDist m ⟨i.val + p₀, by dsimp [m'] at i; omega⟩ :=
            hmin.2 ⟨i.val + p₀, by dsimp [m'] at i; omega⟩ hi_suf
          dsimp [slotDist] at hd₁ hd₂ ⊢
          omega
      have hvis_B : ∀ i : Fin m', B i ≠ .qmark → Reach1 B dstar i := by
        intro i hi_nq
        have hu_nq : X ⟨i.val, by omega⟩ ≠ .qmark := hi_nq
        have htr := reach1_transfer hp₀_pos hp₀_lt hp₀_fm
          (fun p h1 h2 h3 => hmin_p p ⟨h1, h2, h3⟩) rfl hm'_ge hp₀_ge hgap
          ⟨i.val, by omega⟩ (hvis ⟨i.val, by omega⟩ hu_nq) (Or.inl i.isLt)
        have hidx : (⟨if i.val < m' then i.val else i.val - p₀, by split <;> omega⟩ : Fin m') = i :=
          Fin.ext (by simp [i.isLt])
        rw [hidx] at htr
        exact htr
      rcases blocks1_descend hp₀_pos hp₀_lt hp₀_fm rfl hgap hbₐ with ⟨sₐ', hbₐ'⟩
      rcases blocks1_descend hp₀_pos hp₀_lt hp₀_fm rfl hgap hb_b with ⟨s_b', hb_b'⟩
      exact hne (ih m' hm'_lt B dstar hmin_B hvis_B hbₐ' hb_b')
    exact Classical.byContradiction fun hne => by
      by_cases hlt : s₁ < s₂
      · exact hlt_absurd hlt hne hb₁ hb₂
      · by_cases heq : s₁ = s₂
        · subst heq
          exact hne (blocks1_same_shift_eq_col hb₁ hb₂)
        · exact hlt_absurd (by omega) (Ne.symm hne) hb₂ hb₁

end WordOverlapProofs.Pair
