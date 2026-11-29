/-
  Rectangular Multi-Star Reduction for All One-Sided (`S ⊆ X ∨ S ⊆ Y`, `?`-free)
  Configurations in Square Regime 2 (`1 ≤ d*`, `2*d* + 3 ≤ m`):

    1. Single-word `StarConn1`, Pure Star-Set Lemma (`starConn1_no_xx_star_succ`),
       and `one_sided_forces_uvz_at_imax` (`FullMatchCross X Y (i_max + 1)`).
    2. `RectSingleStarInv` and `X`-only border contraction
       (`one_sided_X_contract_to_single_star`) reducing any one-sided multi-star
       instance to `RectSingleStarInv`.
    3. `Y`-only border contraction (`rect_Y_contract_to_min`) reducing `Y` to minimal
       length `mY ≥ L = mX - d* - 1` with no `Y`-period `1 ≤ pY ≤ mY - L`.
    4. Closure of State 0 (`mY = mX`, `rect_state0_at_most_three`) and
       State 1 (`mY > mX`, `∀ p ≤ mY - d* - 2, ¬ FullMatch1 Y p`, `rect_state1_at_most_three`)
       via `single_star_inv_at_most_three`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.SingleStarClose

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_os {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h; rfl

private theorem sym_star_ne_col_os {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_os {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

private theorem fullMatchEdge_symm_os {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : FullMatchEdge X Y u v) : FullMatchEdge X Y v u := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
      ⟨i, j, delta, hfc, hrel, hpair⟩
  · refine Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, ?_⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-! ### Part 1: Single-Word `StarConn1`, Pure Star-Set Lemma, and `UVZ`-at-`i_max` Forcing -/

/-- When `Y` is star-free, two-word `StarConn X Y (.inl i) (.inl j)` restricts to `StarConn1 X i j`. -/
theorem starConn1_of_noY {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hnoY : ∀ j : Fin mY, Y j ≠ .star) {i j : Fin mX}
    (hs : StarConn X Y (.inl i) (.inl j)) : StarConn1 X i j := by
  have hgen : ∀ {u v : VSlot mX mY}, StarConn X Y u v →
      ∀ (a b : Fin mX), u = .inl a → v = .inl b → StarConn1 X a b := by
    intro u v hsv
    induction hsv with
    | refl hu =>
      intro a b hua hub
      subst hua; cases hub
      exact SymPath1.refl hu
    | @step v w _ he hw ih =>
      intro a b hua hub
      subst hub
      cases v with
      | inr y =>
        exfalso
        rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
            ⟨_, _, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
            ⟨ix, jy, delta, hfc, hrel, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · cases h1
        · cases h1
        · cases h2
        · cases h2
        · cases h1
        · have hbi : b = ix := Sum.inl.inj h2
          have := hfc.2 ix.val ix.isLt jy.val jy.isLt hrel
          rw [← hbi] at this
          exact absurd (this.symm.trans hw) (hnoY jy)
      | inl c =>
        have hac := ih a c hua rfl
        rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
            ⟨_, _, _, _, _, _, hyy⟩ |
            ⟨_, _, _, _, _, hxy⟩
        · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hci : c = i₁ := Sum.inl.inj h1
            have hbi : b = i₂ := Sum.inl.inj h2
            rw [hci] at hac
            have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext hi.symm
            have hr := SymPath1.stepRight p hp0 hfm (u := i₁) (by omega) hac
              (by rw [hidx, ← hbi]; exact hw)
            rwa [hidx, ← hbi] at hr
          · have hci : c = i₂ := Sum.inl.inj h1
            have hbi : b = i₁ := Sum.inl.inj h2
            rw [hci] at hac
            have hidx : (⟨i₂.val - p, by omega⟩ : Fin mX) = i₁ := Fin.ext (by dsimp; omega)
            have hl := SymPath1.stepLeft p hp0 hfm (u := i₂) (by omega) hac
              (by rw [hidx, ← hbi]; exact hw)
            rwa [hidx, ← hbi] at hl
        · rcases hyy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
          · cases h2
          · cases h1
  exact hgen hs i j rfl rfl

theorem starConn1_has_edge_of_two {m q : Nat} {X : PWord m q}
    {i j : Fin m} (hne : i ≠ j) (hs : StarConn1 X i j) :
    ∃ (p : Nat) (k : Fin m), 0 < p ∧ FullMatch1 X p ∧ X k = .star ∧
      (k.val = i.val + p ∨ i.val = k.val + p) := by
  suffices h : ∀ {a b : Fin m}, StarConn1 X a b → a ≠ b →
      ∃ (p : Nat) (k : Fin m), 0 < p ∧ FullMatch1 X p ∧ X k = .star ∧
        (k.val = a.val + p ∨ a.val = k.val + p) from h hs hne
  intro a b hab hne'
  induction hab with
  | refl _ => exact absurd rfl hne'
  | @stepRight u p hp0 hfm hb _ hw ih =>
    by_cases hau : a = u
    · subst hau; exact ⟨p, ⟨a.val + p, hb⟩, hp0, hfm, hw, Or.inl rfl⟩
    · exact ih hau
  | @stepLeft u p hp0 hfm hb _ hw ih =>
    by_cases hau : a = u
    · subst hau; exact ⟨p, ⟨a.val - p, by omega⟩, hp0, hfm, hw, Or.inr (by dsimp; omega)⟩
    · exact ih hau

private theorem fullMatch1_X_min_exists {m q : Nat} {X : PWord m q}
    (h : ∃ p, 0 < p ∧ p < m ∧ FullMatch1 X p) :
    ∃ p₀, 0 < p₀ ∧ p₀ < m ∧ FullMatch1 X p₀ ∧ ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p := by
  rcases exists_min_nat h with ⟨p₀, ⟨hp0, hpm, hfm⟩, hmin⟩
  exact ⟨p₀, hp0, hpm, hfm, fun p hp0' hpm' hfm' => hmin p ⟨hp0', hpm', hfm'⟩⟩

private theorem fullMatch1_X_proj_sub {m q p₀ p : Nat} {X : PWord m q}
    (hfm0 : FullMatch1 X p₀) (hp_gt : p₀ < p) (hfm : FullMatch1 X p) :
    FullMatch1 (fun u : Fin (m - p₀) => X ⟨u.val, by omega⟩) (p - p₀) := by
  intro j hj
  by_cases hj_m : j + p < m
  · have h1 := hfm j hj_m
    have h2 := hfm0 (j + (p - p₀)) (by omega)
    have hidx : (⟨j + (p - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + p, hj_m⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    exact h1.trans h2.symm
  · have h1 := hfm0 (j - p₀) (by omega)
    have hidx1 : (⟨j - p₀ + p₀, by omega⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hfm (j - p₀) (by omega)
    have hidx2 : (⟨j - p₀ + p, by omega⟩ : Fin m) = ⟨j + (p - p₀), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h2
    exact h1.symm.trans h2

/-- Helper establishing `StarConn1` for the contracted prefix `X' = X[0 .. m - p₀ - 1]`. -/
private theorem starConn1_contractX {m q p₀ : Nat} {X : PWord m q}
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < m)
    (hfm0 : FullMatch1 X p₀)
    (hmin : ∀ p, 0 < p → p < m → FullMatch1 X p → p₀ ≤ p)
    (hno_gap : ∀ (s : Nat) (hs : s < m), m - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .star)
    (hsconn : ∀ i j : Fin m, X i = .star → X j = .star → StarConn1 X i j) :
    ∀ u v : Fin (m - p₀), X ⟨u.val, by omega⟩ = .star → X ⟨v.val, by omega⟩ = .star →
      StarConn1 (fun w : Fin (m - p₀) => X ⟨w.val, by omega⟩) u v := by
  let m' := m - p₀
  let X' : PWord m' q := fun w => X ⟨w.val, by omega⟩
  let π : Fin m → Fin m' := fun x =>
    if hx : x.val < m' then ⟨x.val, hx⟩ else ⟨x.val - p₀, by dsimp [m']; omega⟩
  have hπ_lt : ∀ x : Fin m, x.val < m' → (π x).val = x.val := fun x hx => by
    dsimp [π]; simp [hx]
  have hπ_ge : ∀ x : Fin m, m' ≤ x.val → (π x).val = x.val - p₀ := fun x hx => by
    have hnot : ¬ x.val < m' := by omega
    dsimp [π]; simp [hnot]
  have hπ_st : ∀ x : Fin m, X x = .star → X' (π x) = .star ∧
      ((x.val < m' ∧ (π x).val = x.val) ∨ (p₀ ≤ x.val ∧ m' ≤ x.val ∧ (π x).val = x.val - p₀)) := by
    intro x hx
    by_cases hxlt : x.val < m'
    · have hval := hπ_lt x hxlt
      have hidx : (⟨(π x).val, by dsimp [m'] at *; omega⟩ : Fin m) = x := Fin.ext hval
      exact ⟨by dsimp [X']; rw [hidx]; exact hx, Or.inl ⟨hxlt, hval⟩⟩
    · have hxge : m' ≤ x.val := by omega
      have hxp : p₀ ≤ x.val := by
        apply Classical.byContradiction; intro hltp
        exact hno_gap x.val x.isLt (by dsimp [m'] at *; omega) (by omega) hx
      have hval := hπ_ge x hxge
      have heq := hfm0 (x.val - p₀) (by omega)
      have hidx1 : (⟨x.val - p₀ + p₀, by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
      rw [hidx1, hx] at heq
      have hidx2 : (⟨(π x).val, by dsimp [m'] at *; omega⟩ : Fin m) = ⟨x.val - p₀, by omega⟩ :=
        Fin.ext hval
      exact ⟨by dsimp [X']; rw [hidx2]; exact heq, Or.inr ⟨hxp, hxge, hval⟩⟩
  have hfm'_0 : FullMatch1 X' p₀ := fun j hj => hfm0 j (by dsimp [m'] at *; omega)
  have hstep_dir : ∀ {a b : Fin m'} {p : Nat}, 0 < p → FullMatch1 X' p →
      (b.val = a.val + p ∨ a.val = b.val + p) → X' b = .star →
      ∀ {u₀ : Fin m'}, StarConn1 X' u₀ a → StarConn1 X' u₀ b := by
    intro a b p hp hfp hdir hb u₀ hua
    rcases hdir with h1 | h2
    · have ha_lt : a.val + p < m' := by omega
      have hidx : (⟨a.val + p, ha_lt⟩ : Fin m') = b := Fin.ext h1.symm
      have hr := SymPath1.stepRight p hp hfp ha_lt hua (by rw [hidx]; exact hb)
      rwa [hidx] at hr
    · have ha_ge : p ≤ a.val := by omega
      have hidx : (⟨a.val - p, by omega⟩ : Fin m') = b := Fin.ext (by dsimp; omega)
      have hl := SymPath1.stepLeft p hp hfp ha_ge hua (by rw [hidx]; exact hb)
      rwa [hidx] at hl
  have hlift : ∀ {a b : Fin m}, StarConn1 X a b → StarConn1 X' (π a) (π b) := by
    intro a b hs
    induction hs with
    | refl ha => exact SymPath1.refl (hπ_st a ha).1
    | @stepRight u p hp0 hfp hb hprev hw ih =>
      have hp_ge := hmin p hp0 (by omega) hfp
      have hus : X u = .star := symPath1_dst_eq hprev
      rcases hπ_st u hus with ⟨_, hu_pos⟩
      rcases hπ_st ⟨u.val + p, hb⟩ hw with ⟨hw_st', hw_pos⟩
      dsimp at hw_pos
      by_cases hp_eq : p = p₀
      · subst p
        rcases hu_pos with ⟨hu1, hu2⟩ | ⟨hu1, hu2, hu3⟩ <;>
          rcases hw_pos with ⟨hw1, hw2⟩ | ⟨hw1, hw2, hw3⟩
        · exact hstep_dir hp0_pos hfm'_0 (Or.inl (by rw [hu2, hw2])) hw_st' ih
        · have heq : π u = π ⟨u.val + p₀, hb⟩ := Fin.ext (by rw [hu2, hw3]; omega)
          rw [← heq]; exact ih
        · dsimp [m'] at *; omega
        · exact hstep_dir hp0_pos hfm'_0 (Or.inl (by rw [hu3, hw3]; omega)) hw_st' ih
      · have hp_gt : p₀ < p := by omega
        have hfm'_sub : FullMatch1 X' (p - p₀) := fullMatch1_X_proj_sub hfm0 hp_gt hfp
        have hfm'_same : FullMatch1 X' p := fun j hj => hfp j (by dsimp [m'] at *; omega)
        rcases hu_pos with ⟨hu1, hu2⟩ | ⟨hu1, hu2, hu3⟩ <;>
          rcases hw_pos with ⟨hw1, hw2⟩ | ⟨hw1, hw2, hw3⟩
        · exact hstep_dir hp0 hfm'_same (Or.inl (by rw [hu2, hw2])) hw_st' ih
        · exact hstep_dir (by omega) hfm'_sub (Or.inl (by rw [hu2, hw3]; omega)) hw_st' ih
        · dsimp [m'] at *; omega
        · exact hstep_dir hp0 hfm'_same (Or.inl (by rw [hu3, hw3]; omega)) hw_st' ih
    | @stepLeft u p hp0 hfp hb hprev hw ih =>
      have hp_ge := hmin p hp0 (by omega) hfp
      have hus : X u = .star := symPath1_dst_eq hprev
      rcases hπ_st u hus with ⟨_, hu_pos⟩
      rcases hπ_st ⟨u.val - p, by omega⟩ hw with ⟨hw_st', hw_pos⟩
      dsimp at hw_pos
      by_cases hp_eq : p = p₀
      · subst p
        rcases hu_pos with ⟨hu1, hu2⟩ | ⟨hu1, hu2, hu3⟩ <;>
          rcases hw_pos with ⟨hw1, hw2⟩ | ⟨hw1, hw2, hw3⟩
        · exact hstep_dir hp0_pos hfm'_0 (Or.inr (by rw [hu2, hw2]; omega)) hw_st' ih
        · dsimp [m'] at *; omega
        · have heq : π u = π ⟨u.val - p₀, by omega⟩ := Fin.ext (by rw [hu3, hw2])
          rw [← heq]; exact ih
        · exact hstep_dir hp0_pos hfm'_0 (Or.inr (by rw [hu3, hw3]; omega)) hw_st' ih
      · have hp_gt : p₀ < p := by omega
        have hfm'_sub : FullMatch1 X' (p - p₀) := fullMatch1_X_proj_sub hfm0 hp_gt hfp
        have hfm'_same : FullMatch1 X' p := fun j hj => hfp j (by dsimp [m'] at *; omega)
        rcases hu_pos with ⟨hu1, hu2⟩ | ⟨hu1, hu2, hu3⟩ <;>
          rcases hw_pos with ⟨hw1, hw2⟩ | ⟨hw1, hw2, hw3⟩
        · exact hstep_dir hp0 hfm'_same (Or.inr (by rw [hu2, hw2]; omega)) hw_st' ih
        · dsimp [m'] at *; omega
        · exact hstep_dir (by omega) hfm'_sub (Or.inr (by rw [hu3, hw2]; omega)) hw_st' ih
        · exact hstep_dir hp0 hfm'_same (Or.inr (by rw [hu3, hw3]; omega)) hw_st' ih
  intro u v hu hv
  have hu_lt : u.val < m' := u.isLt
  have hv_lt : v.val < m' := v.isLt
  have hres := hlift (hsconn ⟨u.val, by dsimp [m'] at *; omega⟩ ⟨v.val, by dsimp [m'] at *; omega⟩ hu hv)
  have hπu : π ⟨u.val, by dsimp [m'] at *; omega⟩ = u := Fin.ext (hπ_lt _ hu_lt)
  have hπv : π ⟨v.val, by dsimp [m'] at *; omega⟩ = v := Fin.ext (hπ_lt _ hv_lt)
  rwa [hπu, hπv] at hres

/-- **Pure Star-Set Lemma**: in any `1`-word `StarConn1` configuration with `i_min = d*` and
    `d* < i_max ≤ m - d* - 3`, no star index `i` can satisfy `FullMatch1 X (i + 1)`. -/
theorem starConn1_no_xx_star_succ :
    ∀ (m : Nat) {q dstar i_max : Nat} (X : PWord m q),
      (hd1 : 1 ≤ dstar) → (hm : 2 * dstar + 3 ≤ m) →
      (hlt_im : dstar < i_max) → (him_hi : i_max ≤ m - dstar - 3) →
      X ⟨dstar, by omega⟩ = .star →
      (∀ i : Fin m, i.val < dstar → X i ≠ .star) →
      X ⟨i_max, by omega⟩ = .star →
      (∀ i : Fin m, i_max < i.val → X i ≠ .star) →
      (∀ i j : Fin m, X i = .star → X j = .star → StarConn1 X i j) →
      ∀ (i : Nat) (hi : i < m), X ⟨i, hi⟩ = .star → ¬ FullMatch1 X (i + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q dstar i_max X hd1 hm hlt_im him_hi hXd hlt hXmax hgt hsconn i hi hXi hfm
    have hne : (⟨dstar, by omega⟩ : Fin m) ≠ ⟨i_max, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    rcases starConn1_has_edge_of_two hne (hsconn ⟨dstar, by omega⟩ ⟨i_max, by omega⟩ hXd hXmax) with
      ⟨p₁, k₁, hp1_pos, hfm₁, hk1_st, hdir₁⟩
    have hp1_lt : p₁ < m := by rcases hdir₁ with h1 | h2 <;> dsimp at * <;> omega
    rcases fullMatch1_X_min_exists ⟨p₁, hp1_pos, hp1_lt, hfm₁⟩ with ⟨p₀, hp0_pos, hp0_lt, hfm₀, hmin⟩
    have hp₀_ge : dstar + 1 ≤ p₀ := by
      apply Classical.byContradiction; intro hlt0
      have heq := hfm₀ (dstar - p₀) (by omega)
      have hidx : (⟨dstar - p₀ + p₀, by omega⟩ : Fin m) = ⟨dstar, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXd] at heq
      exact hlt ⟨dstar - p₀, by omega⟩ (by dsimp; omega) heq
    have hp₀_le_im : p₀ ≤ i_max - dstar := by
      rcases hdir₁ with h1 | h2
      · dsimp at h1
        have hk_le : k₁.val ≤ i_max := by
          apply Classical.byContradiction; intro hgt0
          exact hgt k₁ (by omega) hk1_st
        have := hmin p₁ hp1_pos hp1_lt hfm₁
        omega
      · dsimp at h2
        exact absurd hk1_st (hlt k₁ (by omega))
    let m' := m - p₀
    have hm'_ge : 2 * dstar + 3 ≤ m' := by dsimp [m']; omega
    have him'_hi : i_max - p₀ ≤ m' - dstar - 3 := by dsimp [m']; omega
    have hno_gap : ∀ (s : Nat) (hs : s < m), m' ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .star := by
      intro s hs hge hlt0 hst
      have hsne : (⟨s, hs⟩ : Fin m) ≠ ⟨i_max, by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      rcases starConn1_has_edge_of_two hsne (hsconn ⟨s, hs⟩ ⟨i_max, by omega⟩ hst hXmax) with
        ⟨ps, ks, hps_pos, hfms, hks_st, hdirs⟩
      have hps_lt : ps < m := by rcases hdirs with h1 | h2 <;> dsimp at * <;> omega
      have hps_ge := hmin ps hps_pos hps_lt hfms
      rcases hdirs with h1 | h2
      · dsimp at h1; omega
      · dsimp at h2; omega
    let X' : PWord m' q := fun u => X ⟨u.val, by dsimp [m']; omega⟩
    have hX'd : X' ⟨dstar, by omega⟩ = .star := hXd
    have hX'lt : ∀ u : Fin m', u.val < dstar → X' u ≠ .star := fun u hu => hlt ⟨u.val, by omega⟩ hu
    have him'_eq : X' ⟨i_max - p₀, by dsimp [m']; omega⟩ = .star := by
      dsimp [X']
      have heq := hfm₀ (i_max - p₀) (by omega)
      have hidx : (⟨i_max - p₀ + p₀, by omega⟩ : Fin m) = ⟨i_max, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXmax] at heq; exact heq
    have hX'gt : ∀ u : Fin m', i_max - p₀ < u.val → X' u ≠ .star := by
      intro u hu hst
      have hup : u.val + p₀ < m := by dsimp [m'] at *; omega
      have heq := hfm₀ u.val hup
      dsimp [X'] at hst; rw [hst] at heq
      exact hgt ⟨u.val + p₀, hup⟩ (by dsimp; omega) heq.symm
    have hconn' := starConn1_contractX hp0_pos hp0_lt hfm₀ hmin hno_gap hsconn
    have hi_le_im : i ≤ i_max := by
      apply Classical.byContradiction; intro hgt0
      exact hgt ⟨i, hi⟩ (by dsimp; omega) hXi
    have hi1_ge : p₀ ≤ i + 1 := hmin (i + 1) (by omega) (by omega) hfm
    by_cases hi1_eq : i + 1 = p₀
    · have hi_lt_m' : i < m' := by
        apply Classical.byContradiction; intro hge0
        exact hno_gap i hi (by omega) (by omega) hXi
      have him'_cases : dstar = i_max - p₀ ∨ dstar < i_max - p₀ := by omega
      rcases him'_cases with him'_eq_d | him'_gt_d
      · have hi_ge : dstar ≤ i := by
          apply Classical.byContradiction; intro hlt0
          exact hlt ⟨i, hi⟩ (by dsimp; omega) hXi
        have hi_le_d : i ≤ dstar := by
          apply Classical.byContradiction; intro hgt0
          exact hX'gt ⟨i, hi_lt_m'⟩ (by dsimp; omega) hXi
        have him_le : i_max + p₀ < m := by omega
        have heq := hfm₀ i_max him_le
        rw [hXmax] at heq
        exact hgt ⟨i_max + p₀, him_le⟩ (by dsimp; omega) heq.symm
      · exact ih m' (by dsimp [m']; omega) X' hd1 hm'_ge him'_gt_d him'_hi
          hX'd hX'lt him'_eq hX'gt hconn' i hi_lt_m' hXi (by
            have hfm'_0 : FullMatch1 X' p₀ := fun j hj => hfm₀ j (by dsimp [m'] at *; omega)
            rwa [hi1_eq])
    · have hi1_gt : p₀ < i + 1 := by omega
      let i' := i - p₀
      have hi'_lt : i' < m' := by dsimp [i', m']; omega
      have hX'i' : X' ⟨i', hi'_lt⟩ = .star := by
        dsimp [X', i']
        have heq := hfm₀ (i - p₀) (by omega)
        have hidx : (⟨i - p₀ + p₀, by omega⟩ : Fin m) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hXi] at heq; exact heq
      have hfm'_i' : FullMatch1 X' (i' + 1) := by
        have heq : i' + 1 = (i + 1) - p₀ := by dsimp [i']; omega
        rw [heq]
        exact fullMatch1_X_proj_sub hfm₀ hi1_gt hfm
      have him'_cases : dstar = i_max - p₀ ∨ dstar < i_max - p₀ := by omega
      rcases him'_cases with him'_eq_d | him'_gt_d
      · have hi'_ge_d : dstar ≤ i' := by
          apply Classical.byContradiction; intro hlt0
          exact hX'lt ⟨i', hi'_lt⟩ (by dsimp; omega) hX'i'
        have hi'_le_d : i' ≤ dstar := by
          apply Classical.byContradiction; intro hgt0
          exact hX'gt ⟨i', hi'_lt⟩ (by dsimp; omega) hX'i'
        have h2d1 : dstar + (i' + 1) < m' := by dsimp [i', m']; omega
        have heq := hfm'_i' dstar h2d1
        rw [hX'd] at heq
        exact hX'gt ⟨dstar + (i' + 1), h2d1⟩ (by dsimp; omega) heq.symm
      · exact ih m' (by dsimp [m']; omega) X' hd1 hm'_ge him'_gt_d him'_hi
          hX'd hX'lt him'_eq hX'gt hconn' i' hi'_lt hX'i' hfm'_i'

/-- **One-Sided Multi-Star `UVZ`-at-`i_max` Forcing**:
    under `S ⊆ X`, `i_min = d*`, `d* < i_max ≤ m - d* - 3`, `StarConn`, `Reach2`, and
    unreached `ColorConn`, four blocked colours force `FullMatchCross X Y (i_max + 1)`. -/
theorem one_sided_forces_uvz_at_imax {m q dstar i_max : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hlt_im : dstar < i_max) (him_hi : i_max ≤ m - dstar - 3)
    (hnoY : ∀ j : Fin m, Y j ≠ .star)
    (hXd : X ⟨dstar, by omega⟩ = .star)
    (hlt : ∀ i : Fin m, i.val < dstar → X i ≠ .star)
    (hXmax : X ⟨i_max, by omega⟩ = .star)
    (hgt : ∀ i : Fin m, i_max < i.val → X i ≠ .star)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u : VSlot m m, pairAt X Y u = .col c → ∀ v : VSlot m m, pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    FullMatchCross X Y ((i_max : Int) + 1) := by
  apply Classical.byContradiction
  intro hnofc
  have hsconn1 : ∀ a b : Fin m, X a = .star → X b = .star → StarConn1 X a b :=
    fun a b ha hb => starConn1_of_noY hnoY (hsconn (.inl a) (.inl b) ha hb)
  have hno_succ : ∀ (i : Nat) (hi : i < m), X ⟨i, hi⟩ = .star → ¬ FullMatch1 X (i + 1) :=
    starConn1_no_xx_star_succ m X hd1 hm hlt_im him_hi hXd hlt hXmax hgt hsconn1
  let A (u : VSlot m m) : Prop :=
    ∃ (i : Nat) (hi : i < m), u = .inl ⟨i, hi⟩ ∧ 0 < i ∧ X ⟨i - 1, by omega⟩ = .star
  have hA_disj_shell : ∀ u, A u → ¬ (vslotDist2 m m u ≤ dstar) := by
    rintro u ⟨i, hi, rfl, hi0, hst⟩ hle
    have hge_d : dstar ≤ i - 1 := by
      apply Classical.byContradiction; intro hlt0
      exact hlt ⟨i - 1, by omega⟩ (by dsimp; omega) hst
    have hle_im : i - 1 ≤ i_max := by
      apply Classical.byContradiction; intro hgt0
      exact hgt ⟨i - 1, by omega⟩ (by dsimp; omega) hst
    dsimp [vslotDist2, slotDist] at hle
    omega
  have hA_closed : ∀ {u v : VSlot m m}, A u → FullMatchEdge X Y u v → A v := by
    intro u v ⟨i, hi, hu_eq, hi0, hst⟩ he
    subst hu_eq
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi12, hpair⟩ |
        ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨ix, jy, delta, hfc, _, hpair⟩
    · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have hi_eq : i = i₁.val := congrArg Fin.val (Sum.inl.inj h1)
        refine ⟨i₂.val, i₂.isLt, rfl, by omega, ?_⟩
        have heq := hfm (i - 1) (by omega)
        have hidx : (⟨i - 1 + p, by omega⟩ : Fin m) = ⟨i₂.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at heq
        exact heq.symm.trans hst
      · have hi_eq : i = i₂.val := congrArg Fin.val (Sum.inl.inj h1)
        have hp_lt_i : p < i := by
          apply Classical.byContradiction; intro hge
          have heq_pi : p = i := by omega
          have hfm' : FullMatch1 X ((i - 1) + 1) := by
            have : (i - 1) + 1 = p := by omega
            rw [this]; exact hfm
          exact hno_succ (i - 1) (by omega) hst hfm'
        refine ⟨i₁.val, i₁.isLt, rfl, by omega, ?_⟩
        have heq := hfm (i₁.val - 1) (by omega)
        have hidx : (⟨i₁.val - 1 + p, by omega⟩ : Fin m) = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hst] at heq
        exact heq
    · cases h1
    · cases h1
    · rcases hpair with ⟨h1, rfl⟩ | ⟨h1, _⟩
      · exfalso
        have hix : ix.val = i := (congrArg Fin.val (Sum.inl.inj h1)).symm
        have hlt_cross : (m : Int) ≤ (i_max : Int) - delta ∨ (i_max : Int) - delta < 0 := by
          apply Classical.byContradiction; intro hnot
          let y0 := ((i_max : Int) - delta).toNat
          have hy0 : y0 < m := by dsimp [y0]; omega
          have heq := hfc.2 i_max (by omega) y0 hy0 (by dsimp [y0]; omega)
          rw [hXmax] at heq
          exact hnoY ⟨y0, hy0⟩ heq.symm
        have hlt_cross_d : (m : Int) ≤ (dstar : Int) - delta ∨ (dstar : Int) - delta < 0 := by
          apply Classical.byContradiction; intro hnot
          let y0 := ((dstar : Int) - delta).toNat
          have hy0 : y0 < m := by dsimp [y0]; omega
          have heq := hfc.2 dstar (by omega) y0 hy0 (by dsimp [y0]; omega)
          rw [hXd] at heq
          exact hnoY ⟨y0, hy0⟩ heq.symm
        have hge_d : dstar ≤ i - 1 := by
          apply Classical.byContradiction; intro hlt0
          exact hlt ⟨i - 1, by omega⟩ (by dsimp; omega) hst
        have hle_im : i - 1 ≤ i_max := by
          apply Classical.byContradiction; intro hgt0
          exact hgt ⟨i - 1, by omega⟩ (by dsimp; omega) hst
        have hdelta_ne : delta ≠ (i_max : Int) + 1 := fun h => hnofc (h ▸ hfc)
        have hjy := jy.isLt
        omega
      · cases h1
  have hA_unreach : ∀ u, A u → ¬ Reach2 X Y dstar u := by
    intro u hu hr
    induction hr with
    | shell _ _ hle => exact hA_disj_shell _ hu hle
    | step a _ _ he _ ih => exact ih (hA_closed hu (fullMatchEdge_symm_os he))
  let u_im : VSlot m m := .inl ⟨i_max + 1, by omega⟩
  have hu_im_A : A u_im := ⟨i_max + 1, by omega, rfl, by omega, hXmax⟩
  have hnr : ¬ Reach2 X Y dstar u_im := hA_unreach u_im hu_im_A
  have hnq_u : X ⟨i_max + 1, by omega⟩ ≠ .qmark := hnq u_im
  have hnst_u : X ⟨i_max + 1, by omega⟩ ≠ .star := fun hst =>
    hgt ⟨i_max + 1, by omega⟩ (by dsimp; omega) hst
  cases hc_im : X ⟨i_max + 1, by omega⟩ with
  | star => exact absurd hc_im hnst_u
  | qmark => exact absurd hc_im hnq_u
  | col c =>
    have hc0 : c ≠ c₀ := fun h => hnr (hreach u_im (Or.inl (by change X _ = _; rw [hc_im, h])))
    have hc1 : c ≠ c₁ := fun h => hnr (hreach u_im (Or.inr (Or.inl (by change X _ = _; rw [hc_im, h]))))
    have hc2 : c ≠ c₂ := fun h => hnr (hreach u_im (Or.inr (Or.inr (Or.inl (by change X _ = _; rw [hc_im, h])))))
    have hc3 : c ≠ c₃ := fun h => hnr (hreach u_im (Or.inr (Or.inr (Or.inr (by change X _ = _; rw [hc_im, h])))))
    have hc_in_A : ∀ v : VSlot m m, pairAt X Y v = .col c → A v := by
      intro v hv
      have hcc := hcolconn c hc0 hc1 hc2 hc3 u_im hc_im v hv
      clear hv
      induction hcc with
      | refl _ => exact hu_im_A
      | @step _ a b hedge _ ih => exact hA_closed ih hedge
    have hsucc_col_c : ∀ {k : Fin m}, X k = .star →
        ∃ hk1 : k.val + 1 < m, X ⟨k.val + 1, hk1⟩ = .col c := by
      intro k hk
      have hconn_k := hsconn1 ⟨i_max, by omega⟩ k hXmax hk
      suffices h : ∀ {a b : Fin m}, StarConn1 X a b →
          (∃ ha1 : a.val + 1 < m, X ⟨a.val + 1, ha1⟩ = .col c) →
          (∃ hb1 : b.val + 1 < m, X ⟨b.val + 1, hb1⟩ = .col c) from
        h hconn_k ⟨by dsimp; omega, hc_im⟩
      intro a b hs hinit
      induction hs with
      | refl _ => exact hinit
      | @stepRight u p _ hfm hb _ hw ih =>
        rcases ih with ⟨_, hu_col⟩
        have hb_le : u.val + p ≤ i_max := by
          apply Classical.byContradiction; intro hgt0
          exact hgt ⟨u.val + p, hb⟩ (by dsimp; omega) hw
        have hfm1 := hfm (u.val + 1) (by omega)
        refine ⟨by show u.val + p + 1 < m; omega, ?_⟩
        have hidx : (⟨u.val + 1 + p, by omega⟩ : Fin m) = ⟨u.val + p + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← hidx, ← hfm1]
        exact hu_col
      | @stepLeft u p _ hfm _ _ _ ih =>
        rcases ih with ⟨hu1, hu_col⟩
        have hfm1 := hfm (u.val - p + 1) (by omega)
        refine ⟨by dsimp; omega, ?_⟩
        have hidx : (⟨u.val - p + 1 + p, by omega⟩ : Fin m) = ⟨u.val + 1, hu1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hfm1
        exact hfm1.trans hu_col
    have hclass : ∀ col : Fin q, Blocks2 X Y col →
        col = c ∨ X ⟨m - 1, by omega⟩ = .col col ∨ Y ⟨m - 1, by omega⟩ = .col col := by
      intro col hb
      by_cases hce : col = c
      · exact Or.inl hce
      · refine Or.inr ?_
        rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
        · rcases hbX.2.2.2 with ⟨j, hj, ⟨hst, hcol_j⟩ | ⟨hcol_j, hst⟩⟩
          · rcases hsucc_col_c hst with ⟨hj1, hj_col⟩
            have hj1' : j + 1 < m := by dsimp at hj1; exact hj1
            have hjs_ge : m ≤ j + s + 1 := by
              apply Classical.byContradiction; intro hlt0
              have hrel := (hbX.2.2.1 (j + 1) (by omega)).2.2
              have hidx0 : (⟨j + 1, by omega⟩ : Fin m) = ⟨j + 1, hj1'⟩ := rfl
              rw [hidx0, hj_col] at hrel
              have hXjs1_c : X ⟨j + 1 + s, by omega⟩ = .col c := by
                rcases hrel with heq | ⟨hst', _⟩ | ⟨hc', _⟩
                · exact heq.symm
                · exact absurd hst' sym_col_ne_star_os
                · exact absurd (sym_col_inj_os hc'.symm) hce
              rcases hc_in_A (.inl ⟨j + 1 + s, by omega⟩) hXjs1_c with ⟨i', hi', heq_i, _, hst'⟩
              have hiv : j + 1 + s = i' := congrArg Fin.val (Sum.inl.inj heq_i)
              have hidx_js : (⟨i' - 1, by omega⟩ : Fin m) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
              rw [hidx_js, hcol_j] at hst'
              exact sym_col_ne_star_os hst'
            left
            have hidx_end : (⟨m - 1, by omega⟩ : Fin m) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
            rw [hidx_end]; exact hcol_j
          · exfalso
            rcases hsucc_col_c hst with ⟨hjs1, hjs_col⟩
            have hjs1' : j + s + 1 < m := by dsimp at hjs1; exact hjs1
            have hrel := (hbX.2.2.1 (j + 1) (by omega)).2.2
            have hidx : (⟨j + 1 + s, by omega⟩ : Fin m) = ⟨j + s + 1, hjs1'⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hjs_col] at hrel
            have hXj1_c : X ⟨j + 1, by omega⟩ = .col c := by
              rcases hrel with heq | ⟨_, hc'⟩ | ⟨_, hst'⟩
              · exact heq
              · exact absurd (sym_col_inj_os hc'.symm) hce
              · exact absurd hst' sym_col_ne_star_os
            rcases hc_in_A (.inl ⟨j + 1, by omega⟩) hXj1_c with ⟨i', hi', heq_i, _, hst'⟩
            have hiv : j + 1 = i' := congrArg Fin.val (Sum.inl.inj heq_i)
            have hidx_j : (⟨i' - 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx_j, hcol_j] at hst'
            exact sym_col_ne_star_os hst'
        · rcases blocks1_exists_star hbY with ⟨j, hj⟩
          exact absurd hj (hnoY j)
        · rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hcol_y⟩ | ⟨_, hst⟩⟩
          · rcases hsucc_col_c hst with ⟨hx1, hx_col⟩
            have hx1' : x + 1 < m := by dsimp at hx1; exact hx1
            have hy_ge : m ≤ y + 1 := by
              apply Classical.byContradiction; intro hlt0
              have hpr := (hbC.1 (x + 1) hx1' (y + 1) (by omega) (by omega)).2.2
              rw [hx_col] at hpr
              have hYy1_c : Y ⟨y + 1, by omega⟩ = .col c := by
                rcases hpr with heq | ⟨hst', _⟩ | ⟨hc', _⟩
                · exact heq.symm
                · exact absurd hst' sym_col_ne_star_os
                · exact absurd (sym_col_inj_os hc'.symm) hce
              rcases hc_in_A (.inr ⟨y + 1, by omega⟩) hYy1_c with ⟨_, _, heq, _, _⟩
              cases heq
            right
            have hidx_end : (⟨m - 1, by omega⟩ : Fin m) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
            rw [hidx_end]; exact hcol_y
          · exact absurd hst (hnoY ⟨y, hy⟩)
    rcases pigeonhole_four_1_1_2 h01 h02 h03 h12 h13 h23
        (P₀ := fun a => a = c)
        (P₁ := fun a => X ⟨m - 1, by omega⟩ = .col a)
        (P₂ := fun a => Y ⟨m - 1, by omega⟩ = .col a)
        (fun a b ha hb => ha.trans hb.symm)
        (fun a b ha hb => sym_col_inj_os (ha.symm.trans hb))
        (fun a b d ha hb _ => Or.inl (sym_col_inj_os (ha.symm.trans hb)))
        (hclass c₀ hb0) (hclass c₁ hb1) (hclass c₂ hb2) (hclass c₃ hb3) with
      ⟨_, b, d, _, _, hbd, _, hb_P2, hd_P2⟩
    exact hbd (sym_col_inj_os (hb_P2.symm.trans hd_P2))

/-! ### Part 2: `RectSingleStarInv` and `X`-Only Border Contraction -/

/-- Structural invariant for a rectangular single-star `UVZ` configuration
    (`S = {X[d*]}`, `L = mX - d* - 1 ≤ mY`, `FullMatchCross X Y (d* + 1)`). -/
structure RectSingleStarInv {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 3 ≤ mX
  hmY : mX - dstar - 1 ≤ mY
  hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩
  hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark
  huvz : FullMatchCross X Y ((dstar : Int) + 1)
  hreach : ∀ u : VSlot mX mY,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    Reach2 X Y dstar u
  hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ u : VSlot mX mY, pairAt X Y u = .col c → ¬ Reach2 X Y dstar u →
      ∀ v : VSlot mX mY, pairAt X Y v = .col c → ColorConn X Y c u v

private theorem rect_single_star_cross_range {mX mY q dstar i_max : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hX_le_Y : mX ≤ mY)
    (hd_lt : dstar < mX) (him_lt : i_max < mX)
    (hnoY : ∀ j : Fin mY, Y j ≠ .star)
    (hXd : X ⟨dstar, hd_lt⟩ = .star) (hXmax : X ⟨i_max, him_lt⟩ = .star)
    (hfc : FullMatchCross X Y delta) :
    delta ≤ -((mY - dstar : Nat) : Int) ∨ (i_max : Int) + 1 ≤ delta := by
  apply Classical.byContradiction
  intro hno
  by_cases hle : delta ≤ (dstar : Int)
  · let y : Nat := ((dstar : Int) - delta).toNat
    have hy : y < mY := by dsimp [y]; omega
    have heq := hfc.2 dstar hd_lt y hy (by dsimp [y]; omega)
    rw [hXd] at heq
    exact hnoY ⟨y, hy⟩ heq.symm
  · let y : Nat := ((i_max : Int) - delta).toNat
    have hy : y < mY := by dsimp [y]; omega
    have heq := hfc.2 i_max him_lt y hy (by dsimp [y]; omega)
    rw [hXmax] at heq
    exact hnoY ⟨y, hy⟩ heq.symm

private theorem fullMatchCross_X_proj_sub {mX mY q p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hp₀_lt : p₀ < mX) (hne0 : mX - p₀ = mY → delta ≠ (p₀ : Int))
    (hfm₀ : FullMatch1 X p₀) (hfc : FullMatchCross X Y delta) :
    FullMatchCross (fun u : Fin (mX - p₀) => X ⟨u.val, by omega⟩) Y (delta - (p₀ : Int)) := by
  constructor
  · intro hm_eq h0
    exact hne0 hm_eq (by omega)
  · intro x hx y hy hrel
    have heq1 := hfm₀ x (by omega)
    have heq2 := hfc.2 (x + p₀) (by omega) y hy (by omega)
    exact heq1.trans heq2

private theorem fullMatchCross_X_restrict {mX mY q p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hp₀_lt : p₀ < mX) (hne0 : mX - p₀ = mY → delta ≠ 0)
    (hfc : FullMatchCross X Y delta) :
    FullMatchCross (fun u : Fin (mX - p₀) => X ⟨u.val, by omega⟩) Y delta := by
  constructor
  · exact hne0
  · intro x hx y hy hrel
    exact hfc.2 x (by omega) y hy hrel

private theorem rect_X_gap_isolated {mX mY q dstar i_max p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hX_le_Y : mX ≤ mY)
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ mX - p₀)
    (hlt_im : dstar < i_max) (him_lt : i_max < mX)
    (hnoY : ∀ j : Fin mY, Y j ≠ .star)
    (hXd : X ⟨dstar, by omega⟩ = .star) (hXmax : X ⟨i_max, him_lt⟩ = .star)
    (_hp₀_pos : 0 < p₀) (_hp₀_le_im : p₀ ≤ i_max - dstar)
    (hmin : ∀ p, 0 < p → p < mX → FullMatch1 X p → p₀ ≤ p)
    (hno_gap : ∀ (s : Nat) (hs : s < mX), mX - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .star)
    (u : VSlot mX mY) (hu : ∃ (i : Nat) (hi : i < mX), u = .inl ⟨i, hi⟩ ∧ mX - p₀ ≤ i ∧ i < p₀) :
    ¬ (vslotDist2 mX mY u ≤ dstar) ∧ (∀ v : VSlot mX mY, ¬ FullMatchEdge X Y u v) ∧
      pairAt X Y u ≠ .star := by
  rcases hu with ⟨i, hi, rfl, hge, hlt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    dsimp [vslotDist2, slotDist] at hle
    omega
  · intro v he
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi12, hpair⟩ |
        ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨ix, jy, delta, hfc, hrel, hpair⟩
    · have hp_ge := hmin p hp0 (by omega) hfm
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · have : i = i₁.val := congrArg Fin.val (Sum.inl.inj h1)
        have := i₂.isLt
        omega
      · have : i = i₂.val := congrArg Fin.val (Sum.inl.inj h1)
        omega
    · cases h1
    · cases h1
    · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hix : ix.val = i := (congrArg Fin.val (Sum.inl.inj h1)).symm
        rcases rect_single_star_cross_range hX_le_Y (by omega) him_lt hnoY hXd hXmax hfc with hlo | hhi
        · have := jy.isLt; omega
        · omega
      · cases h1
  · exact hno_gap i hi hge hlt

private theorem one_sided_X_contract_step {mX mY q dstar i_max p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hX_le_Y : mX ≤ mY)
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hlt_im : dstar < i_max) (him_hi : i_max ≤ mX - dstar - 3)
    (hnoY : ∀ j : Fin mY, Y j ≠ .star)
    (hXd : X ⟨dstar, by omega⟩ = .star) (hlt : ∀ i : Fin mX, i.val < dstar → X i ≠ .star)
    (hXmax : X ⟨i_max, by omega⟩ = .star) (hgt : ∀ i : Fin mX, i_max < i.val → X i ≠ .star)
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark)
    (huvz : FullMatchCross X Y ((i_max : Int) + 1))
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hfm₀ : FullMatch1 X p₀)
    (hmin : ∀ p, 0 < p → p < mX → FullMatch1 X p → p₀ ≤ p)
    (hp₀_ge : dstar + 1 ≤ p₀) (hp₀_le_im : p₀ ≤ i_max - dstar)
    (hno_gap : ∀ (s : Nat) (hs : s < mX), mX - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .star)
    {c₀ c₁ c₂ c₃ : Fin q}
    (hreach : ∀ u : VSlot mX mY,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u : VSlot mX mY, pairAt X Y u = .col c → ¬ Reach2 X Y dstar u →
        ∀ v : VSlot mX mY, pairAt X Y v = .col c → ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    let mX' := mX - p₀
    let X' : PWord mX' q := fun u => X ⟨u.val, by omega⟩
    let i_max' := i_max - p₀
    2 * dstar + 3 ≤ mX' ∧ mX' ≤ mY ∧ dstar ≤ i_max' ∧ i_max' ≤ mX' - dstar - 3 ∧
      X' ⟨dstar, by omega⟩ = .star ∧
      (∀ i : Fin mX', i.val < dstar → X' i ≠ .star) ∧
      X' ⟨i_max', by omega⟩ = .star ∧
      (∀ i : Fin mX', i_max' < i.val → X' i ≠ .star) ∧
      (∀ u : VSlot mX' mY, pairAt X' Y u ≠ .qmark) ∧
      FullMatchCross X' Y ((i_max' : Int) + 1) ∧
      (∀ u v : VSlot mX' mY, pairAt X' Y u = .star → pairAt X' Y v = .star → StarConn X' Y u v) ∧
      (∀ u : VSlot mX' mY,
        (pairAt X' Y u = .col c₀ ∨ pairAt X' Y u = .col c₁ ∨
         pairAt X' Y u = .col c₂ ∨ pairAt X' Y u = .col c₃) →
        Reach2 X' Y dstar u) ∧
      (∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
        ∀ u : VSlot mX' mY, pairAt X' Y u = .col c → ¬ Reach2 X' Y dstar u →
          ∀ v : VSlot mX' mY, pairAt X' Y v = .col c → ColorConn X' Y c u v) ∧
      Blocks2 X' Y c₀ ∧ Blocks2 X' Y c₁ ∧ Blocks2 X' Y c₂ ∧ Blocks2 X' Y c₃ := by
  intro mX' X' i_max'
  have hmX' : 2 * dstar + 3 ≤ mX' := by dsimp [mX']; omega
  have hX'_le_Y : mX' ≤ mY := by dsimp [mX']; omega
  have hd_le_im' : dstar ≤ i_max' := by dsimp [i_max']; omega
  have him'_hi : i_max' ≤ mX' - dstar - 3 := by dsimp [mX', i_max']; omega
  have hX'd : X' ⟨dstar, by omega⟩ = .star := hXd
  have hX'lt : ∀ i : Fin mX', i.val < dstar → X' i ≠ .star := fun i hi => hlt ⟨i.val, by omega⟩ hi
  have hX'max : X' ⟨i_max', by omega⟩ = .star := by
    dsimp [X', i_max']
    have heq := hfm₀ (i_max - p₀) (by omega)
    have hidx : (⟨i_max - p₀ + p₀, by omega⟩ : Fin mX) = ⟨i_max, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hXmax] at heq; exact heq
  have hX'gt : ∀ i : Fin mX', i_max' < i.val → X' i ≠ .star := by
    intro i hi hst
    have hip : i.val + p₀ < mX := by dsimp [mX'] at *; omega
    have heq := hfm₀ i.val hip
    dsimp [X'] at hst; rw [hst] at heq
    exact hgt ⟨i.val + p₀, hip⟩ (by dsimp [i_max'] at *; omega) heq.symm
  have hnq' : ∀ u : VSlot mX' mY, pairAt X' Y u ≠ .qmark := by
    intro u
    cases u with
    | inl i => exact hnq (.inl ⟨i.val, by dsimp [mX'] at *; omega⟩)
    | inr j => exact hnq (.inr j)
  have huvz' : FullMatchCross X' Y ((i_max' : Int) + 1) := by
    have heq : ((i_max' : Int) + 1) = ((i_max : Int) + 1) - (p₀ : Int) := by dsimp [i_max']; omega
    rw [heq]
    exact fullMatchCross_X_proj_sub hp₀_lt (fun _ => by omega) hfm₀ huvz
  have hsconn1 : ∀ a b : Fin mX, X a = .star → X b = .star → StarConn1 X a b :=
    fun a b ha hb => starConn1_of_noY hnoY (hsconn (.inl a) (.inl b) ha hb)
  have hsconn1' := starConn1_contractX hp₀_pos hp₀_lt hfm₀ hmin hno_gap hsconn1
  have hsconn' : ∀ u v : VSlot mX' mY, pairAt X' Y u = .star → pairAt X' Y v = .star →
      StarConn X' Y u v := by
    intro u v hu hv
    cases u with
    | inr j => exact absurd hu (hnoY j)
    | inl a =>
      cases v with
      | inr j => exact absurd hv (hnoY j)
      | inl b => exact starConn1_to_starConn Y (hsconn1' a b hu hv)
  let GapX (u : VSlot mX mY) : Prop :=
    ∃ (i : Nat) (hi : i < mX), u = .inl ⟨i, hi⟩ ∧ mX' ≤ i ∧ i < p₀
  let ι : VSlot mX' mY → VSlot mX mY := fun u =>
    match u with
    | .inl i => .inl ⟨i.val, by dsimp [mX'] at *; omega⟩
    | .inr j => .inr j
  let π : VSlot mX mY → VSlot mX' mY := fun u =>
    match u with
    | .inl i => if hi : i.val < mX' then .inl ⟨i.val, hi⟩ else .inl ⟨i.val - p₀, by dsimp [mX']; omega⟩
    | .inr j => .inr j
  have hπ_ι : ∀ u' : VSlot mX' mY, π (ι u') = u' := by
    intro u'
    cases u' with
    | inl i => dsimp [ι, π]; simp [i.isLt]
    | inr j => rfl
  have hπ_X_lt : ∀ (i : Fin mX) (hi : i.val < mX'), π (.inl i) = .inl ⟨i.val, hi⟩ := fun i hi => by
    dsimp [π]; simp [hi]
  have hπ_X_ge : ∀ (i : Fin mX), mX' ≤ i.val →
      π (.inl i) = .inl ⟨i.val - p₀, by dsimp [mX']; omega⟩ := fun i hi => by
    have hnot : ¬ i.val < mX' := by omega
    dsimp [π]; simp [hnot]
  have hgap_unreach : ∀ u, GapX u → ¬ Reach2 X Y dstar u := by
    suffices h : ∀ u : VSlot mX mY, Reach2 X Y dstar u → ¬ GapX u from fun u hu hr => h u hr hu
    intro u hr
    induction hr with
    | shell a _ hle =>
      intro hga
      exact (rect_X_gap_isolated hX_le_Y hd1 hmX' hlt_im (by omega) hnoY hXd hXmax hp₀_pos hp₀_le_im
        hmin hno_gap a hga).1 hle
    | step a b _ he _ _ =>
      intro hgb
      exact (rect_X_gap_isolated hX_le_Y hd1 hmX' hlt_im (by omega) hnoY hXd hXmax hp₀_pos hp₀_le_im
        hmin hno_gap b hgb).2.1 a (fullMatchEdge_symm_os he)
  have hpair_π : ∀ u, ¬ GapX u → pairAt X' Y (π u) = pairAt X Y u := by
    intro u hng
    cases u with
    | inr j => rfl
    | inl i =>
      by_cases hi_lt : i.val < mX'
      · rw [hπ_X_lt i hi_lt]; rfl
      · have hxp : p₀ ≤ i.val := by
          apply Classical.byContradiction; intro hlt0
          exact hng ⟨i.val, i.isLt, rfl, by omega, by omega⟩
        rw [hπ_X_ge i (by omega)]
        dsimp [pairAt, X']
        have heq := hfm₀ (i.val - p₀) (by omega)
        have hidx : (⟨i.val - p₀ + p₀, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at heq
        exact heq
  have hedge_push : ∀ {a b : VSlot mX mY}, ¬ GapX a → ¬ GapX b → FullMatchEdge X Y a b →
      π a = π b ∨ FullMatchEdge X' Y (π a) (π b) := by
    intro a b hna hnb he
    have hstep_X : ∀ {i₁ i₂ : Fin mX} {p : Nat}, 0 < p → FullMatch1 X p →
        i₁.val + p = i₂.val → ¬ GapX (.inl i₁) → ¬ GapX (.inl i₂) →
        π (.inl i₁) = π (.inl i₂) ∨ FullMatchEdge X' Y (π (.inl i₁)) (π (.inl i₂)) := by
      intro i₁ i₂ p hp0 hfp hi12 hn1 hn2
      have hp_ge := hmin p hp0 (by omega) hfp
      by_cases hp_eq : p = p₀
      · subst p
        by_cases h1 : i₁.val < mX'
        · by_cases h2 : i₂.val < mX'
          · right
            rw [hπ_X_lt i₁ h1, hπ_X_lt i₂ h2]
            have hfm' : FullMatch1 X' p₀ := fun j hj => hfm₀ j (by dsimp [mX'] at *; omega)
            exact Or.inl ⟨⟨i₁.val, h1⟩, ⟨i₂.val, h2⟩, p₀, hp0, hfm', hi12.symm, Or.inl ⟨rfl, rfl⟩⟩
          · left
            have h2ge : mX' ≤ i₂.val := by omega
            rw [hπ_X_lt i₁ h1, hπ_X_ge i₂ h2ge]
            congr 1; exact Fin.ext (by dsimp; omega)
        · have hi1_p : p₀ ≤ i₁.val := by
            apply Classical.byContradiction; intro hlt0
            exact hn1 ⟨i₁.val, i₁.isLt, rfl, by omega, by omega⟩
          have := i₂.isLt
          dsimp [mX'] at *; omega
      · have hp_gt : p₀ < p := by omega
        right
        by_cases h1 : i₁.val < mX'
        · by_cases h2 : i₂.val < mX'
          · rw [hπ_X_lt i₁ h1, hπ_X_lt i₂ h2]
            have hfm' : FullMatch1 X' p := fun j hj => hfp j (by dsimp [mX'] at *; omega)
            exact Or.inl ⟨⟨i₁.val, h1⟩, ⟨i₂.val, h2⟩, p, hp0, hfm', hi12.symm, Or.inl ⟨rfl, rfl⟩⟩
          · have hi2_p : p₀ ≤ i₂.val := by
              apply Classical.byContradiction; intro hlt0
              exact hn2 ⟨i₂.val, i₂.isLt, rfl, by omega, by omega⟩
            rw [hπ_X_lt i₁ h1, hπ_X_ge i₂ (by omega)]
            have hfm' : FullMatch1 X' (p - p₀) := fullMatch1_X_proj_sub hfm₀ hp_gt hfp
            exact Or.inl ⟨⟨i₁.val, h1⟩, ⟨i₂.val - p₀, by dsimp [mX']; omega⟩, p - p₀, by omega,
              hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
        · have hi1_p : p₀ ≤ i₁.val := by
            apply Classical.byContradiction; intro hlt0
            exact hn1 ⟨i₁.val, i₁.isLt, rfl, by omega, by omega⟩
          have hi2_p : p₀ ≤ i₂.val := by omega
          have h2ge : mX' ≤ i₂.val := by dsimp [mX'] at *; omega
          rw [hπ_X_ge i₁ (by omega), hπ_X_ge i₂ h2ge]
          have hfm' : FullMatch1 X' p := fun j hj => hfp j (by dsimp [mX'] at *; omega)
          exact Or.inl ⟨⟨i₁.val - p₀, by dsimp [mX']; omega⟩, ⟨i₂.val - p₀, by dsimp [mX']; omega⟩,
            p, hp0, hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨ix, jy, delta, hfc, hrel, hpair⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hstep_X hp0 hfm hi.symm hna hnb
      · rcases hstep_X hp0 hfm hi.symm hnb hna with heq | he'
        · exact Or.inl heq.symm
        · exact Or.inr (fullMatchEdge_symm_os he')
    · right
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inr ⟨rfl, rfl⟩⟩)
    · right
      have hcr := rect_single_star_cross_range hX_le_Y (by omega) (by omega) hnoY hXd hXmax hfc
      have hsub : (∃ (i' : Nat) (hi' : i' < mX'), π (.inl ix) = .inl ⟨i', hi'⟩ ∧
          ((ix.val < mX' ∧ i' = ix.val ∧ FullMatchCross X' Y delta) ∨
           (p₀ ≤ ix.val ∧ mX' ≤ ix.val ∧ i' = ix.val - p₀ ∧
             FullMatchCross X' Y (delta - (p₀ : Int))))) := by
        by_cases h1 : ix.val < mX'
        · have hne0 : mX' = mY → delta ≠ 0 := fun _ => by rcases hcr with hlo | hhi <;> omega
          exact ⟨ix.val, h1, hπ_X_lt ix h1, Or.inl ⟨h1, rfl, fullMatchCross_X_restrict hp₀_lt hne0 hfc⟩⟩
        · have hix_p : p₀ ≤ ix.val := by
            apply Classical.byContradiction; intro hlt0
            rcases hpair with ⟨hpa, _⟩ | ⟨_, hpb⟩
            · exact hna (by rw [hpa]; exact ⟨ix.val, ix.isLt, rfl, by omega, by omega⟩)
            · exact hnb (by rw [hpb]; exact ⟨ix.val, ix.isLt, rfl, by omega, by omega⟩)
          have hne0 : mX' = mY → delta ≠ (p₀ : Int) := fun _ => by rcases hcr with hlo | hhi <;> omega
          exact ⟨ix.val - p₀, by dsimp [mX']; omega, hπ_X_ge ix (by omega),
            Or.inr ⟨hix_p, by omega, rfl, fullMatchCross_X_proj_sub hp₀_lt hne0 hfm₀ hfc⟩⟩
      rcases hsub with ⟨i', hi', hπx, ⟨_, _, hfc'⟩ | ⟨_, _, _, hfc'⟩⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hπx]; exact Or.inr (Or.inr ⟨⟨i', hi'⟩, jy, delta, hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
        · rw [hπx]; exact Or.inr (Or.inr ⟨⟨i', hi'⟩, jy, delta, hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hπx]; exact Or.inr (Or.inr ⟨⟨i', hi'⟩, jy, delta - (p₀ : Int), hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
        · rw [hπx]; exact Or.inr (Or.inr ⟨⟨i', hi'⟩, jy, delta - (p₀ : Int), hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
  have hreach_push : ∀ u, Reach2 X Y dstar u → ¬ GapX u → Reach2 X' Y dstar (π u) := by
    intro u hr
    induction hr with
    | shell a hnq_a hle =>
      intro hna
      cases a with
      | inr j => exact Reach2.shell _ hnq_a hle
      | inl i =>
        by_cases h1 : i.val < mX'
        · rw [hπ_X_lt i h1]
          apply Reach2.shell
          · exact hnq (.inl i)
          · dsimp [vslotDist2, slotDist] at hle ⊢
            have : i.val ≤ dstar := by dsimp [mX'] at *; omega
            omega
        · have hip : p₀ ≤ i.val := by
            apply Classical.byContradiction; intro hlt0
            exact hna ⟨i.val, i.isLt, rfl, by omega, by omega⟩
          have hnq_pi : pairAt X' Y (π (.inl i)) ≠ .qmark := by
            rw [hpair_π (.inl i) hna]; exact hnq_a
          rw [hπ_X_ge i (by omega)] at hnq_pi ⊢
          apply Reach2.shell _ hnq_pi
          dsimp [vslotDist2, slotDist, mX'] at hle ⊢
          omega
    | step a b _ he _ ih =>
      intro hnb
      have hna : ¬ GapX a := by
        intro hga
        exact absurd he ((rect_X_gap_isolated hX_le_Y hd1 hmX' hlt_im (by omega)
          hnoY hXd hXmax hp₀_pos hp₀_le_im hmin hno_gap a hga).2.1 b)
      have hra := ih hna
      rcases hedge_push hna hnb he with heq | he'
      · rwa [← heq]
      · exact Reach2.step _ _ hra he' (hnq' (π b))
  have hreach' : ∀ u : VSlot mX' mY,
      (pairAt X' Y u = .col c₀ ∨ pairAt X' Y u = .col c₁ ∨
       pairAt X' Y u = .col c₂ ∨ pairAt X' Y u = .col c₃) →
      Reach2 X' Y dstar u := by
    intro u hcol
    have hng : ¬ GapX (ι u) := by
      rintro ⟨i, _, heq, hge, _⟩
      cases u with
      | inl x =>
        have hv : i = x.val := congrArg Fin.val (Sum.inl.inj heq.symm)
        have := x.isLt
        omega
      | inr _ => cases heq
    have hcol_orig : pairAt X Y (ι u) = .col c₀ ∨ pairAt X Y (ι u) = .col c₁ ∨
        pairAt X Y (ι u) = .col c₂ ∨ pairAt X Y (ι u) = .col c₃ := by
      cases u with
      | inl _ => exact hcol
      | inr _ => exact hcol
    have hr := hreach_push (ι u) (hreach (ι u) hcol_orig) hng
    rwa [hπ_ι] at hr
  have hunreach' : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u : VSlot mX' mY, pairAt X' Y u = .col c → ¬ Reach2 X' Y dstar u →
        ∀ v : VSlot mX' mY, pairAt X' Y v = .col c → ColorConn X' Y c u v := by
    intro c hc0 hc1 hc2 hc3 u hu hnr v hv
    have hng_u : ¬ GapX (ι u) := by
      rintro ⟨i, _, heq, hge, _⟩
      cases u with
      | inl x =>
        have hv' : i = x.val := congrArg Fin.val (Sum.inl.inj heq.symm)
        have := x.isLt
        dsimp [mX'] at *; omega
      | inr _ => cases heq
    have hnr_orig : ¬ Reach2 X Y dstar (ι u) := fun hr =>
      hnr (by simpa [hπ_ι] using hreach_push (ι u) hr hng_u)
    have hcc := hunreach c hc0 hc1 hc2 hc3 (ι u) (by cases u <;> exact hu) hnr_orig
        (ι v) (by cases v <;> exact hv)
    have hpush_cc : ∀ {a b : VSlot mX mY}, ¬ GapX a → ColorConn X Y c a b →
        ¬ GapX b ∧ ColorConn X' Y c (π a) (π b) := by
      intro a b hna hpath
      induction hpath with
      | refl ha => exact ⟨hna, ColorConn.refl (π a) (by rw [hpair_π _ hna]; exact ha)⟩
      | @step x y _ hedge hy ih =>
        rcases ih with ⟨hnx, hcc_x⟩
        have hny : ¬ GapX y := fun hgy =>
          (rect_X_gap_isolated hX_le_Y hd1 hmX' hlt_im (by omega) hnoY hXd hXmax hp₀_pos hp₀_le_im
            hmin hno_gap y hgy).2.1 x (fullMatchEdge_symm_os hedge)
        have hy' : pairAt X' Y (π y) = .col c := by rw [hpair_π _ hny]; exact hy
        rcases hedge_push hnx hny hedge with heq | he'
        · refine ⟨hny, ?_⟩
          rw [← heq]; exact hcc_x
        · exact ⟨hny, ColorConn.step hcc_x he' hy'⟩
    have hres := (hpush_cc hng_u hcc).2
    rwa [hπ_ι, hπ_ι] at hres
  have hblocks' : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y c → Blocks2 X' Y c := by
    intro c hc_mem hb
    have hcol_reached : ∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u := by
      intro u hu
      rcases hc_mem with rfl | rfl | rfl | rfl
      · exact hreach u (Or.inl hu)
      · exact hreach u (Or.inr (Or.inl hu))
      · exact hreach u (Or.inr (Or.inr (Or.inl hu)))
      · exact hreach u (Or.inr (Or.inr (Or.inr hu)))
    have hno_gap_col : ∀ (s : Nat) (hs : s < mX), mX' ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .col c := by
      intro s hs hge hlt0 hsc
      exact hgap_unreach (.inl ⟨s, hs⟩) ⟨s, hs, rfl, hge, hlt0⟩ (hcol_reached (.inl ⟨s, hs⟩) hsc)
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · rcases hbX.2.2.2 with ⟨j, hj, hj_pair⟩
      have hj_not_gap : j < mX' ∨ p₀ ≤ j := by
        apply Classical.byContradiction; intro hnot
        have hj_lt : j < mX := by omega
        rcases hj_pair with ⟨hst, _⟩ | ⟨hcol_j, _⟩
        · exact hno_gap j hj_lt (by omega) (by omega) hst
        · exact hno_gap_col j hj_lt (by omega) (by omega) hcol_j
      have hjs_not_gap : j + s < mX' ∨ p₀ ≤ j + s := by
        apply Classical.byContradiction; intro hnot
        rcases hj_pair with ⟨_, hcol_js⟩ | ⟨_, hst⟩
        · exact hno_gap_col (j + s) hj (by omega) (by omega) hcol_js
        · exact hno_gap (j + s) hj (by omega) (by omega) hst
      by_cases hjs_lt : j + s < mX'
      · refine Or.inl ⟨s, hbX.1, by omega, fun k hk => hbX.2.2.1 k (by dsimp [mX'] at *; omega),
          ⟨j, hjs_lt, hj_pair⟩⟩
      · rcases hj_not_gap with hj_lo | hj_hi
        · have hjs_ge_p : p₀ ≤ j + s := by omega
          by_cases hs_eq : s = p₀
          · exfalso
            have heq := hfm₀ j (by omega)
            have hidx : (⟨j + p₀, by omega⟩ : Fin mX) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at heq
            rcases hj_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at heq; exact sym_star_ne_col_os heq
            · rw [h1, h2] at heq; exact sym_col_ne_star_os heq
          · by_cases hs_lt : s < p₀
            · let s' := p₀ - s
              refine Or.inl ⟨s', by omega, by dsimp [mX']; omega, ?_, ?_⟩
              · intro k hk
                have hk_m : k + s' + s < mX := by dsimp [s', mX'] at *; omega
                have hrel := hbX.2.2.1 (k + s') hk_m
                have heq0 := hfm₀ k (by dsimp [s', mX'] at *; omega)
                have hidx1 : (⟨k + p₀, by omega⟩ : Fin mX) = ⟨k + s' + s, hk_m⟩ :=
                  Fin.ext (by dsimp [s']; omega)
                rw [hidx1] at heq0
                dsimp [X']
                have hrel1 := hrel.1
                have hrel2 := hrel.2.1
                have hrel3 := hrel.2.2
                rw [← heq0] at hrel2 hrel3
                refine ⟨hrel2, hrel1, ?_⟩
                rcases hrel3 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl h1.symm
                · exact Or.inr (Or.inr ⟨h2, h1⟩)
                · exact Or.inr (Or.inl ⟨h2, h1⟩)
              · refine ⟨j + s - p₀, by omega, ?_⟩
                have heq0 := hfm₀ (j + s - p₀) (by omega)
                have hidx : (⟨j + s - p₀ + p₀, by omega⟩ : Fin mX) = ⟨j + s, hj⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at heq0
                have hidx2 : (⟨j + s - p₀ + s', by omega⟩ : Fin mX) = ⟨j, by omega⟩ :=
                  Fin.ext (by dsimp [s']; omega)
                dsimp [X']; rw [heq0, hidx2]
                rcases hj_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
                · exact Or.inl ⟨h2, h1⟩
            · let s' := s - p₀
              refine Or.inl ⟨s', by omega, by dsimp [mX']; omega, ?_, ?_⟩
              · intro k hk
                have hk_m : k + s < mX := by dsimp [s', mX'] at *; omega
                have hrel := hbX.2.2.1 k hk_m
                have heq0 := hfm₀ (k + s') (by dsimp [s', mX'] at *; omega)
                have hidx1 : (⟨k + s' + p₀, by omega⟩ : Fin mX) = ⟨k + s, hk_m⟩ :=
                  Fin.ext (by dsimp [s']; omega)
                rw [hidx1] at heq0
                dsimp [X']
                have hrel1 := hrel.1
                have hrel2 := hrel.2.1
                have hrel3 := hrel.2.2
                rw [← heq0] at hrel2 hrel3
                exact ⟨hrel1, hrel2, hrel3⟩
              · refine ⟨j, by dsimp [s']; omega, ?_⟩
                have heq0 := hfm₀ (j + s') (by dsimp [s']; omega)
                have hidx : (⟨j + s' + p₀, by omega⟩ : Fin mX) = ⟨j + s, hj⟩ :=
                  Fin.ext (by dsimp [s']; omega)
                rw [hidx] at heq0
                dsimp [X']; rw [heq0]
                exact hj_pair
        · have hj_m' : j - p₀ + s < mX' := by dsimp [mX']; omega
          refine Or.inl ⟨s, hbX.1, by omega, ?_, ⟨j - p₀, hj_m', ?_⟩⟩
          · intro k hk
            have hk_p : k + p₀ + s < mX := by dsimp [mX'] at *; omega
            have hrel := hbX.2.2.1 (k + p₀) hk_p
            have heq1 := hfm₀ k (by dsimp [mX'] at *; omega)
            have heq2 := hfm₀ (k + s) (by dsimp [mX'] at *; omega)
            have hidx2 : (⟨k + s + p₀, by omega⟩ : Fin mX) = ⟨k + p₀ + s, hk_p⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx2] at heq2
            dsimp [X']; rw [heq1, heq2]; exact hrel
          · have heq1 := hfm₀ (j - p₀) (by omega)
            have hidx1 : (⟨j - p₀ + p₀, by omega⟩ : Fin mX) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx1] at heq1
            have heq2 := hfm₀ (j - p₀ + s) (by omega)
            have hidx2 : (⟨j - p₀ + s + p₀, by omega⟩ : Fin mX) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
            rw [hidx2] at heq2
            dsimp [X']; rw [heq1, heq2]
            exact hj_pair
    · rcases blocks1_exists_star hbY with ⟨j, hj⟩
      exact absurd hj (hnoY j)
    · rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hycol⟩ | ⟨_, hyst⟩⟩
      · have hx_not_gap : x < mX' ∨ p₀ ≤ x := by
          apply Classical.byContradiction; intro hnot
          exact hno_gap x hx (by omega) (by omega) hxst
        rcases hx_not_gap with hx_lo | hx_hi
        · refine Or.inr (Or.inr ⟨delta, ?_, x, hx_lo, y, hy, hrel, Or.inl ⟨hxst, hycol⟩⟩)
          intro k hk l hl hkl
          exact hbC.1 k (by dsimp [mX'] at *; omega) l hl hkl
        · refine Or.inr (Or.inr ⟨delta - (p₀ : Int), ?_, x - p₀, by dsimp [mX']; omega, y, hy,
              by omega, Or.inl ⟨?_, hycol⟩⟩)
          · intro k hk l hl hkl
            have hrel' := hbC.1 (k + p₀) (by dsimp [mX'] at *; omega) l hl (by omega)
            have heq0 := hfm₀ k (by dsimp [mX'] at *; omega)
            dsimp [X']; rw [heq0]
            exact hrel'
          · have heq0 := hfm₀ (x - p₀) (by omega)
            have hidx : (⟨x - p₀ + p₀, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hxst] at heq0
            exact heq0
      · exact absurd hyst (hnoY ⟨y, hy⟩)
  exact ⟨hmX', hX'_le_Y, hd_le_im', him'_hi, hX'd, hX'lt, hX'max, hX'gt, hnq', huvz',
    hsconn', hreach', hunreach',
    hblocks' (Or.inl rfl) hb0, hblocks' (Or.inr (Or.inl rfl)) hb1,
    hblocks' (Or.inr (Or.inr (Or.inl rfl))) hb2, hblocks' (Or.inr (Or.inr (Or.inr rfl))) hb3⟩

theorem one_sided_X_contract_to_single_star :
    ∀ (mX : Nat) {mY q dstar i_max : Nat} (X : PWord mX q) (Y : PWord mY q),
      (hX_le_Y : mX ≤ mY) → (hd1 : 1 ≤ dstar) → (hmX : 2 * dstar + 3 ≤ mX) →
      (hd_le_im : dstar ≤ i_max) → (him_hi : i_max ≤ mX - dstar - 3) →
      (∀ j : Fin mY, Y j ≠ .star) →
      X ⟨dstar, by omega⟩ = .star →
      (∀ i : Fin mX, i.val < dstar → X i ≠ .star) →
      X ⟨i_max, by omega⟩ = .star →
      (∀ i : Fin mX, i_max < i.val → X i ≠ .star) →
      (∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark) →
      FullMatchCross X Y ((i_max : Int) + 1) →
      (∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v) →
      ∀ {c₀ c₁ c₂ c₃ : Fin q},
        c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
        (∀ u : VSlot mX mY,
          (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
           pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
          Reach2 X Y dstar u) →
        (∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
          ∀ u : VSlot mX mY, pairAt X Y u = .col c → ¬ Reach2 X Y dstar u →
            ∀ v : VSlot mX mY, pairAt X Y v = .col c → ColorConn X Y c u v) →
        Blocks2 X Y c₀ → Blocks2 X Y c₁ → Blocks2 X Y c₂ → Blocks2 X Y c₃ →
        ∃ (mX' : Nat) (X' : PWord mX' q),
          RectSingleStarInv X' Y dstar c₀ c₁ c₂ c₃ ∧
          Blocks2 X' Y c₀ ∧ Blocks2 X' Y c₁ ∧ Blocks2 X' Y c₂ ∧ Blocks2 X' Y c₃ := by
  intro mX
  induction mX using Nat.strongRecOn with
  | ind mX ih =>
    intro mY q dstar i_max X Y hX_le_Y hd1 hmX hd_le_im him_hi hnoY hXd hlt hXmax hgt
      hnq huvz hsconn c₀ c₁ c₂ c₃ h01 h02 h03 h12 h13 h23 hreach hunreach hb0 hb1 hb2 hb3
    by_cases him_eq : i_max = dstar
    · subst i_max
      have hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩ := by
        intro u
        constructor
        · intro hu
          cases u with
          | inr j => exact absurd hu (hnoY j)
          | inl i =>
            have h1 : ¬ i.val < dstar := fun h => hlt i h hu
            have h2 : ¬ dstar < i.val := fun h => hgt i h hu
            congr 1; exact Fin.ext (by dsimp; omega)
        · intro hu; subst hu; exact hXd
      exact ⟨mX, X, ⟨hd1, hmX, by omega, hstar, hnq, huvz, hreach, hunreach⟩, hb0, hb1, hb2, hb3⟩
    · have hlt_im : dstar < i_max := by omega
      have hsconn1 : ∀ a b : Fin mX, X a = .star → X b = .star → StarConn1 X a b :=
        fun a b ha hb => starConn1_of_noY hnoY (hsconn (.inl a) (.inl b) ha hb)
      have hne : (⟨dstar, by omega⟩ : Fin mX) ≠ ⟨i_max, by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      rcases starConn1_has_edge_of_two hne (hsconn1 ⟨dstar, by omega⟩ ⟨i_max, by omega⟩ hXd hXmax) with
        ⟨p₁, k₁, hp1_pos, hfm₁, hk1_st, hdir₁⟩
      have hp1_lt : p₁ < mX := by rcases hdir₁ with h1 | h2 <;> dsimp at * <;> omega
      rcases fullMatch1_X_min_exists ⟨p₁, hp1_pos, hp1_lt, hfm₁⟩ with ⟨p₀, hp0_pos, hp0_lt, hfm₀, hmin⟩
      have hp₀_ge : dstar + 1 ≤ p₀ := by
        apply Classical.byContradiction; intro hlt0
        have heq := hfm₀ (dstar - p₀) (by omega)
        have hidx : (⟨dstar - p₀ + p₀, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hXd] at heq
        exact hlt ⟨dstar - p₀, by omega⟩ (by dsimp; omega) heq
      have hp₀_le_im : p₀ ≤ i_max - dstar := by
        rcases hdir₁ with h1 | h2
        · dsimp at h1
          have hk_le : k₁.val ≤ i_max := by
            apply Classical.byContradiction; intro hgt0
            exact hgt k₁ (by omega) hk1_st
          have := hmin p₁ hp1_pos hp1_lt hfm₁
          omega
        · dsimp at h2
          exact absurd hk1_st (hlt k₁ (by omega))
      have hno_gap : ∀ (s : Nat) (hs : s < mX), mX - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .star := by
        intro s hs hge hlt0 hst
        have hsne : (⟨s, hs⟩ : Fin mX) ≠ ⟨i_max, by omega⟩ := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        rcases starConn1_has_edge_of_two hsne (hsconn1 ⟨s, hs⟩ ⟨i_max, by omega⟩ hst hXmax) with
          ⟨ps, ks, hps_pos, hfms, hks_st, hdirs⟩
        have hps_lt : ps < mX := by rcases hdirs with h1 | h2 <;> dsimp at * <;> omega
        have hps_ge := hmin ps hps_pos hps_lt hfms
        rcases hdirs with h1 | h2
        · dsimp at h1; omega
        · dsimp at h2; omega
      rcases one_sided_X_contract_step hX_le_Y hd1 hmX hlt_im him_hi hnoY hXd hlt hXmax hgt
          hnq huvz hsconn hp0_pos hp0_lt hfm₀ hmin hp₀_ge hp₀_le_im hno_gap
          hreach hunreach hb0 hb1 hb2 hb3 with
        ⟨hmX', hX'_le_Y, hd_le_im', him'_hi, hX'd, hX'lt, hX'max, hX'gt, hnq', huvz',
         hsconn', hreach', hunreach', hb0', hb1', hb2', hb3'⟩
      exact ih (mX - p₀) (by omega) (fun u => X ⟨u.val, by omega⟩) Y hX'_le_Y hd1 hmX'
        hd_le_im' him'_hi hnoY hX'd hX'lt hX'max hX'gt hnq' huvz' hsconn'
        h01 h02 h03 h12 h13 h23 hreach' hunreach' hb0' hb1' hb2' hb3'

/-! ### Part 3: `Y`-Only Border Contraction (`rect_Y_contract_to_min`) -/

private theorem fullMatch1_Y_min_exists {mY L q : Nat} {Y : PWord mY q}
    (h : ∃ p, 0 < p ∧ p ≤ mY - L ∧ FullMatch1 Y p) :
    ∃ p₀, 0 < p₀ ∧ p₀ ≤ mY - L ∧ FullMatch1 Y p₀ ∧
      ∀ p, 0 < p → p < mY → FullMatch1 Y p → p₀ ≤ p := by
  rcases exists_min_nat h with ⟨p₀, ⟨hp0, hp_le, hfm⟩, hmin⟩
  refine ⟨p₀, hp0, hp_le, hfm, ?_⟩
  intro p hp0' _ hfm'
  apply Classical.byContradiction
  intro hlt
  exact absurd (hmin p ⟨hp0', by omega, hfm'⟩) hlt

private theorem fullMatchCross_Y_proj_sub {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hpY_lt : pY < mY) (hne0 : mX = mY - pY → delta + (pY : Int) ≠ 0)
    (hfmY : FullMatch1 Y pY) (hfc : FullMatchCross X Y delta) :
    FullMatchCross X (fun w : Fin (mY - pY) => Y ⟨w.val, by omega⟩) (delta + (pY : Int)) := by
  constructor
  · exact hne0
  · intro x hx y hy hrel
    have heq1 := hfc.2 x hx (y + pY) (by omega) (by omega)
    have heq2 := hfmY y (by omega)
    exact heq1.trans heq2.symm

private theorem fullMatchCross_Y_restrict {mX mY q pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hpY_lt : pY < mY) (hne0 : mX = mY - pY → delta ≠ 0)
    (hfc : FullMatchCross X Y delta) :
    FullMatchCross X (fun w : Fin (mY - pY) => Y ⟨w.val, by omega⟩) delta := by
  constructor
  · exact hne0
  · intro x hx y hy hrel
    exact hfc.2 x hx y (by omega) hrel

private theorem rect_uvz_cross_range {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hd_X : dstar < mX) (hd_Y : dstar < mY)
    (hnoY : ∀ j : Fin mY, Y j ≠ .star)
    (hXd : X ⟨dstar, hd_X⟩ = .star)
    (hfc : FullMatchCross X Y delta) :
    delta ≤ -((mY - dstar : Nat) : Int) ∨ (dstar : Int) + 1 ≤ delta := by
  apply Classical.byContradiction
  intro hno
  let y : Nat := ((dstar : Int) - delta).toNat
  have hy : y < mY := by dsimp [y]; omega
  have heq := hfc.2 dstar hd_X y hy (by dsimp [y]; omega)
  rw [hXd] at heq
  exact hnoY ⟨y, hy⟩ heq.symm

private theorem rect_Y_gap_isolated {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (_hpY_pos : 0 < pY) (_hpY_le : pY ≤ mY - (mX - dstar - 1))
    (hmin : ∀ p, 0 < p → p < mY → FullMatch1 Y p → pY ≤ p)
    (u : VSlot mX mY) (hu : ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ mY - pY ≤ j ∧ j < pY) :
    ¬ (vslotDist2 mX mY u ≤ dstar) ∧ (∀ v : VSlot mX mY, ¬ FullMatchEdge X Y u v) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hmY := hinv.hmY
  rcases hu with ⟨j, hj, rfl, hge, hlt⟩
  refine ⟨?_, ?_⟩
  · intro hle
    dsimp [vslotDist2, slotDist] at hle
    omega
  · intro v he
    rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj12, hpair⟩ |
        ⟨ix, jy, delta, hfc, hrel, hpair⟩
    · cases h1
    · cases h1
    · have hp_ge := hmin p hp0 (by omega) hfm
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · have : j = j₁.val := congrArg Fin.val (Sum.inr.inj h1)
        have := j₂.isLt
        omega
      · have : j = j₂.val := congrArg Fin.val (Sum.inr.inj h1)
        omega
    · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · have hjy : jy.val = j := (congrArg Fin.val (Sum.inr.inj h1)).symm
        have hXd : X ⟨dstar, by omega⟩ = .star :=
          (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        have hnoY : ∀ w : Fin mY, Y w ≠ .star := fun w hw => by
          have := (hinv.hstar (.inr w)).mp hw; cases this
        have hcr := rect_uvz_cross_range (by omega) (by omega) hnoY hXd hfc
        rcases hcr with hlo | hhi
        · have := ix.isLt; omega
        · have := ix.isLt; omega

private theorem rect_Y_contract_step {mX mY q dstar pY : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - (mX - dstar - 1))
    (hfmY : FullMatch1 Y pY)
    (hmin : ∀ p, 0 < p → p < mY → FullMatch1 Y p → pY ≤ p)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    let mY' := mY - pY
    let Y' : PWord mY' q := fun w => Y ⟨w.val, by omega⟩
    RectSingleStarInv X Y' dstar c₀ c₁ c₂ c₃ ∧
      Blocks2 X Y' c₀ ∧ Blocks2 X Y' c₁ ∧ Blocks2 X Y' c₂ ∧ Blocks2 X Y' c₃ := by
  intro mY' Y'
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hmY := hinv.hmY
  have hpY_lt : pY < mY := by omega
  have hmY'_ge : mX - dstar - 1 ≤ mY' := by dsimp [mY']; omega
  have hXd : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
  have hnoY : ∀ w : Fin mY, Y w ≠ .star := fun w hw => by
    have := (hinv.hstar (.inr w)).mp hw; cases this
  have hnoY' : ∀ w : Fin mY', Y' w ≠ .star := fun w hw => hnoY ⟨w.val, by omega⟩ hw
  have hstar' : ∀ u : VSlot mX mY', pairAt X Y' u = .star ↔ u = .inl ⟨dstar, by omega⟩ := by
    intro u
    cases u with
    | inl i => simpa [pairAt] using hinv.hstar (.inl i)
    | inr w =>
      constructor
      · intro hw; exact absurd hw (hnoY' w)
      · intro heq; cases heq
  have hnq' : ∀ u : VSlot mX mY', pairAt X Y' u ≠ .qmark := by
    intro u
    cases u with
    | inl i => exact hinv.hnq (.inl i)
    | inr w => exact hinv.hnq (.inr ⟨w.val, by omega⟩)
  have huvz' : FullMatchCross X Y' ((dstar : Int) + 1) :=
    fullMatchCross_Y_restrict hpY_lt (fun _ => by omega) hinv.huvz
  let GapY (u : VSlot mX mY) : Prop :=
    ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ mY' ≤ j ∧ j < pY
  let ι : VSlot mX mY' → VSlot mX mY := fun u =>
    match u with
    | .inl i => .inl i
    | .inr j => .inr ⟨j.val, by dsimp [mY'] at *; omega⟩
  let π : VSlot mX mY → VSlot mX mY' := fun u =>
    match u with
    | .inl i => .inl i
    | .inr j => if hj : j.val < mY' then .inr ⟨j.val, hj⟩ else .inr ⟨j.val - pY, by dsimp [mY']; omega⟩
  have hπ_ι : ∀ u' : VSlot mX mY', π (ι u') = u' := by
    intro u'
    cases u' with
    | inl i => rfl
    | inr j => dsimp [ι, π]; simp [j.isLt]
  have hπ_Y_lt : ∀ (j : Fin mY) (hj : j.val < mY'), π (.inr j) = .inr ⟨j.val, hj⟩ := fun j hj => by
    dsimp [π]; simp [hj]
  have hπ_Y_hi : ∀ j : Fin mY, mY' ≤ j.val →
      π (.inr j) = .inr ⟨j.val - pY, by dsimp [mY']; omega⟩ := fun j hj => by
    have hnot : ¬ j.val < mY' := by omega
    dsimp [π]; simp [hnot]
  have hgap_unreach : ∀ u, GapY u → ¬ Reach2 X Y dstar u := by
    suffices h : ∀ u : VSlot mX mY, Reach2 X Y dstar u → ¬ GapY u from fun u hu hr => h u hr hu
    intro u hr
    induction hr with
    | shell a _ hle =>
      intro hga
      exact (rect_Y_gap_isolated hinv hpY_pos hpY_le hmin a hga).1 hle
    | step a b _ he _ _ =>
      intro hgb
      exact (rect_Y_gap_isolated hinv hpY_pos hpY_le hmin b hgb).2 a (fullMatchEdge_symm_os he)
  have hpair_π : ∀ u, ¬ GapY u → pairAt X Y' (π u) = pairAt X Y u := by
    intro u hng
    cases u with
    | inl i => rfl
    | inr j =>
      by_cases hj_lt : j.val < mY'
      · rw [hπ_Y_lt j hj_lt]; rfl
      · have hjp : pY ≤ j.val := by
          apply Classical.byContradiction; intro hlt0
          exact hng ⟨j.val, j.isLt, rfl, by omega, by omega⟩
        rw [hπ_Y_hi j (by omega)]
        dsimp [pairAt, Y']
        have heq := hfmY (j.val - pY) (by omega)
        have hidx : (⟨j.val - pY + pY, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at heq
        exact heq
  have hedge_push : ∀ {a b : VSlot mX mY}, ¬ GapY a → ¬ GapY b → FullMatchEdge X Y a b →
      π a = π b ∨ FullMatchEdge X Y' (π a) (π b) := by
    intro a b hna hnb he
    have hstep_Y : ∀ {j₁ j₂ : Fin mY} {p : Nat}, 0 < p → FullMatch1 Y p →
        j₁.val + p = j₂.val → ¬ GapY (.inr j₁) → ¬ GapY (.inr j₂) →
        π (.inr j₁) = π (.inr j₂) ∨ FullMatchEdge X Y' (π (.inr j₁)) (π (.inr j₂)) := by
      intro j₁ j₂ p hp0 hfp hj12 hn1 hn2
      have hp_ge := hmin p hp0 (by omega) hfp
      by_cases hp_eq : p = pY
      · subst p
        by_cases h1 : j₁.val < mY'
        · by_cases h2 : j₂.val < mY'
          · right
            rw [hπ_Y_lt j₁ h1, hπ_Y_lt j₂ h2]
            have hfm' : FullMatch1 Y' pY := fun j hj => hfmY j (by dsimp [mY'] at *; omega)
            exact Or.inr (Or.inl ⟨⟨j₁.val, h1⟩, ⟨j₂.val, h2⟩, pY, hp0, hfm', hj12.symm, Or.inl ⟨rfl, rfl⟩⟩)
          · left
            rw [hπ_Y_lt j₁ h1, hπ_Y_hi j₂ (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega)
        · have hj1_p : pY ≤ j₁.val := by
            apply Classical.byContradiction; intro hlt0
            exact hn1 ⟨j₁.val, j₁.isLt, rfl, by omega, by omega⟩
          have := j₂.isLt
          dsimp [mY'] at *; omega
      · have hp_gt : pY < p := by omega
        right
        by_cases h1 : j₁.val < mY'
        · by_cases h2 : j₂.val < mY'
          · rw [hπ_Y_lt j₁ h1, hπ_Y_lt j₂ h2]
            have hfm' : FullMatch1 Y' p := fun j hj => hfp j (by dsimp [mY'] at *; omega)
            exact Or.inr (Or.inl ⟨⟨j₁.val, h1⟩, ⟨j₂.val, h2⟩, p, hp0, hfm', hj12.symm, Or.inl ⟨rfl, rfl⟩⟩)
          · have hj2_p : pY ≤ j₂.val := by
              apply Classical.byContradiction; intro hlt0
              exact hn2 ⟨j₂.val, j₂.isLt, rfl, by omega, by omega⟩
            rw [hπ_Y_lt j₁ h1, hπ_Y_hi j₂ (by omega)]
            have hfm' : FullMatch1 Y' (p - pY) := fullMatch1_X_proj_sub hfmY hp_gt hfp
            exact Or.inr (Or.inl ⟨⟨j₁.val, h1⟩, ⟨j₂.val - pY, by dsimp [mY']; omega⟩, p - pY, by omega,
              hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
        · have hj1_p : pY ≤ j₁.val := by
            apply Classical.byContradiction; intro hlt0
            exact hn1 ⟨j₁.val, j₁.isLt, rfl, by omega, by omega⟩
          have := j₂.isLt
          rw [hπ_Y_hi j₁ (by omega), hπ_Y_hi j₂ (by dsimp [mY'] at *; omega)]
          have hfm' : FullMatch1 Y' p := fun j hj => hfp j (by dsimp [mY'] at *; omega)
          exact Or.inr (Or.inl ⟨⟨j₁.val - pY, by dsimp [mY']; omega⟩, ⟨j₂.val - pY, by dsimp [mY']; omega⟩,
            p, hp0, hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨ix, jy, delta, hfc, hrel, hpair⟩
    · right
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hstep_Y hp0 hfm hj.symm hna hnb
      · rcases hstep_Y hp0 hfm hj.symm hnb hna with heq | he'
        · exact Or.inl heq.symm
        · exact Or.inr (fullMatchEdge_symm_os he')
    · right
      have hcr := rect_uvz_cross_range (by omega) (by omega) hnoY hXd hfc
      have hsub : (∃ (j' : Nat) (hj' : j' < mY'), π (.inr jy) = .inr ⟨j', hj'⟩ ∧
          ((jy.val < mY' ∧ j' = jy.val ∧ FullMatchCross X Y' delta) ∨
           (pY ≤ jy.val ∧ mY' ≤ jy.val ∧ j' = jy.val - pY ∧
             FullMatchCross X Y' (delta + (pY : Int))))) := by
        by_cases h1 : jy.val < mY'
        · have hne0 : mX = mY' → delta ≠ 0 := fun _ => by rcases hcr with hlo | hhi <;> omega
          exact ⟨jy.val, h1, hπ_Y_lt jy h1, Or.inl ⟨h1, rfl, fullMatchCross_Y_restrict hpY_lt hne0 hfc⟩⟩
        · have hjy_p : pY ≤ jy.val := by
            apply Classical.byContradiction; intro hlt0
            rcases hpair with ⟨_, hpa⟩ | ⟨hpb, _⟩
            · exact hnb (by rw [hpa]; exact ⟨jy.val, jy.isLt, rfl, by omega, by omega⟩)
            · exact hna (by rw [hpb]; exact ⟨jy.val, jy.isLt, rfl, by omega, by omega⟩)
          have hne0 : mX = mY' → delta + (pY : Int) ≠ 0 := fun _ => by
            rcases hcr with hlo | hhi <;> dsimp [mY'] at * <;> omega
          exact ⟨jy.val - pY, by dsimp [mY']; omega, hπ_Y_hi jy (by omega),
            Or.inr ⟨hjy_p, by omega, rfl, fullMatchCross_Y_proj_sub hpY_lt hne0 hfmY hfc⟩⟩
      rcases hsub with ⟨j', hj', hπy, ⟨_, _, hfc'⟩ | ⟨_, _, _, hfc'⟩⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hπy]; exact Or.inr (Or.inr ⟨ix, ⟨j', hj'⟩, delta, hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
        · rw [hπy]; exact Or.inr (Or.inr ⟨ix, ⟨j', hj'⟩, delta, hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hπy]; exact Or.inr (Or.inr ⟨ix, ⟨j', hj'⟩, delta + (pY : Int), hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
        · rw [hπy]; exact Or.inr (Or.inr ⟨ix, ⟨j', hj'⟩, delta + (pY : Int), hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
  have hreach_push : ∀ u, Reach2 X Y dstar u → ¬ GapY u → Reach2 X Y' dstar (π u) := by
    intro u hr
    induction hr with
    | shell a hnq_a hle =>
      intro hna
      cases a with
      | inl i => exact Reach2.shell _ hnq_a hle
      | inr j =>
        by_cases h1 : j.val < mY'
        · rw [hπ_Y_lt j h1]
          refine Reach2.shell (.inr ⟨j.val, h1⟩) ?_ ?_
          · dsimp [pairAt, Y']; exact hinv.hnq (.inr ⟨j.val, by dsimp [mY'] at *; omega⟩)
          · dsimp [vslotDist2, slotDist, mY'] at hle ⊢
            omega
        · have hjp : pY ≤ j.val := by
            apply Classical.byContradiction; intro hlt0
            exact hna ⟨j.val, j.isLt, rfl, by omega, by omega⟩
          have hnq_pi : pairAt X Y' (π (.inr j)) ≠ .qmark := by
            rw [hpair_π (.inr j) hna]; exact hnq_a
          rw [hπ_Y_hi j (by omega)] at hnq_pi ⊢
          apply Reach2.shell _ hnq_pi
          dsimp [vslotDist2, slotDist, mY'] at hle ⊢
          omega
    | step a b _ he _ ih =>
      intro hnb
      have hna : ¬ GapY a := fun hga =>
        (rect_Y_gap_isolated hinv hpY_pos hpY_le hmin a hga).2 b he
      have hra := ih hna
      rcases hedge_push hna hnb he with heq | he'
      · rwa [← heq]
      · exact Reach2.step _ _ hra he' (hnq' (π b))
  have hreach' : ∀ u : VSlot mX mY',
      (pairAt X Y' u = .col c₀ ∨ pairAt X Y' u = .col c₁ ∨
       pairAt X Y' u = .col c₂ ∨ pairAt X Y' u = .col c₃) →
      Reach2 X Y' dstar u := by
    intro u hcol
    have hng : ¬ GapY (ι u) := by
      rintro ⟨j, _, heq, hge, _⟩
      cases u with
      | inl _ => cases heq
      | inr w =>
        have hv := congrArg Fin.val (Sum.inr.inj heq.symm)
        have := w.isLt
        dsimp [mY'] at *; omega
    have hr := hreach_push (ι u) (hinv.hreach (ι u) (by cases u <;> exact hcol)) hng
    rwa [hπ_ι] at hr
  have hunreach' : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u : VSlot mX mY', pairAt X Y' u = .col c → ¬ Reach2 X Y' dstar u →
        ∀ v : VSlot mX mY', pairAt X Y' v = .col c → ColorConn X Y' c u v := by
    intro c hc0 hc1 hc2 hc3 u hu hnr v hv
    have hng_u : ¬ GapY (ι u) := by
      rintro ⟨j, _, heq, hge, _⟩
      cases u with
      | inl _ => cases heq
      | inr w =>
        have hv' := congrArg Fin.val (Sum.inr.inj heq.symm)
        have := w.isLt
        dsimp [mY'] at *; omega
    have hnr_orig : ¬ Reach2 X Y dstar (ι u) := fun hr =>
      hnr (by simpa [hπ_ι] using hreach_push (ι u) hr hng_u)
    have hcc := hinv.hunreach c hc0 hc1 hc2 hc3 (ι u) (by cases u <;> exact hu) hnr_orig
        (ι v) (by cases v <;> exact hv)
    have hpush_cc : ∀ {a b : VSlot mX mY}, ¬ GapY a → ColorConn X Y c a b →
        ¬ GapY b ∧ ColorConn X Y' c (π a) (π b) := by
      intro a b hna hpath
      induction hpath with
      | refl ha => exact ⟨hna, ColorConn.refl (π a) (by rw [hpair_π _ hna]; exact ha)⟩
      | @step x y _ hedge hy ih =>
        rcases ih with ⟨hnx, hcc_x⟩
        have hny : ¬ GapY y := fun hgy =>
          (rect_Y_gap_isolated hinv hpY_pos hpY_le hmin y hgy).2 x (fullMatchEdge_symm_os hedge)
        have hy' : pairAt X Y' (π y) = .col c := by rw [hpair_π _ hny]; exact hy
        rcases hedge_push hnx hny hedge with heq | he'
        · refine ⟨hny, ?_⟩
          rw [← heq]; exact hcc_x
        · exact ⟨hny, ColorConn.step hcc_x he' hy'⟩
    have hres := (hpush_cc hng_u hcc).2
    rwa [hπ_ι, hπ_ι] at hres
  have hblocks' : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y c → Blocks2 X Y' c := by
    intro c hc_mem hb
    have hcol_reached : ∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u := by
      intro u hu
      rcases hc_mem with rfl | rfl | rfl | rfl
      · exact hinv.hreach u (Or.inl hu)
      · exact hinv.hreach u (Or.inr (Or.inl hu))
      · exact hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))
      · exact hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · exact Or.inl ⟨s, hbX⟩
    · rcases blocks1_exists_star hbY with ⟨j, hj⟩
      exact absurd hj (hnoY j)
    · rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hycol⟩ | ⟨_, hyst⟩⟩
      · have hy_not_gap : y < mY' ∨ pY ≤ y := by
          apply Classical.byContradiction; intro hnot
          exact hgap_unreach (.inr ⟨y, hy⟩) ⟨y, hy, rfl, by omega, by omega⟩
            (hcol_reached (.inr ⟨y, hy⟩) hycol)
        rcases hy_not_gap with hy_lo | hy_hi
        · refine Or.inr (Or.inr ⟨delta, ?_, x, hx, y, hy_lo, hrel, Or.inl ⟨hxst, hycol⟩⟩)
          intro k hk l hl hkl
          exact hbC.1 k hk l (by dsimp [mY'] at *; omega) hkl
        · refine Or.inr (Or.inr ⟨delta + (pY : Int), ?_, x, hx, y - pY, by dsimp [mY']; omega,
              by omega, Or.inl ⟨hxst, ?_⟩⟩)
          · intro k hk l hl hkl
            have hrel' := hbC.1 k hk (l + pY) (by dsimp [mY'] at *; omega) (by omega)
            have heq0 := hfmY l (by dsimp [mY'] at *; omega)
            dsimp [Y']; rw [heq0]
            exact hrel'
          · have heq0 := hfmY (y - pY) (by omega)
            have hidx : (⟨y - pY + pY, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hycol] at heq0
            exact heq0
      · exact absurd hyst (hnoY ⟨y, hy⟩)
  exact ⟨⟨hd1, hmX, hmY'_ge, hstar', hnq', huvz', hreach', hunreach'⟩,
    hblocks' (Or.inl rfl) hb0, hblocks' (Or.inr (Or.inl rfl)) hb1,
    hblocks' (Or.inr (Or.inr (Or.inl rfl))) hb2, hblocks' (Or.inr (Or.inr (Or.inr rfl))) hb3⟩

theorem rect_Y_contract_to_min :
    ∀ (mY : Nat) {mX q dstar : Nat} (X : PWord mX q) (Y : PWord mY q)
      {c₀ c₁ c₂ c₃ : Fin q},
      RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃ →
      Blocks2 X Y c₀ → Blocks2 X Y c₁ → Blocks2 X Y c₂ → Blocks2 X Y c₃ →
      ∃ (mY' : Nat) (Y' : PWord mY' q),
        RectSingleStarInv X Y' dstar c₀ c₁ c₂ c₃ ∧
        (∀ p : Nat, 0 < p → p ≤ mY' - (mX - dstar - 1) → ¬ FullMatch1 Y' p) ∧
        Blocks2 X Y' c₀ ∧ Blocks2 X Y' c₁ ∧ Blocks2 X Y' c₂ ∧ Blocks2 X Y' c₃ := by
  intro mY
  induction mY using Nat.strongRecOn with
  | ind mY ih =>
    intro mX q dstar X Y c₀ c₁ c₂ c₃ hinv hb0 hb1 hb2 hb3
    by_cases hper : ∃ p, 0 < p ∧ p ≤ mY - (mX - dstar - 1) ∧ FullMatch1 Y p
    · rcases fullMatch1_Y_min_exists hper with ⟨pY, hpY_pos, hpY_le, hfmY, hmin⟩
      rcases rect_Y_contract_step hinv hpY_pos hpY_le hfmY hmin hb0 hb1 hb2 hb3 with
        ⟨hinv', hb0', hb1', hb2', hb3'⟩
      exact ih (mY - pY) (by omega) X _ hinv' hb0' hb1' hb2' hb3'
    · exact ⟨mY, Y, hinv, fun p hp0 hple hfm => hper ⟨p, hp0, hple, hfm⟩, hb0, hb1, hb2, hb3⟩

/-! ### Part 4: Closure of State 0 (`mY = mX`) and State 1 (`mY > mX`, no `p ≤ mY - d* - 2`) -/

theorem rect_state0_at_most_three {m q dstar : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hss : SingleStarInv X Y dstar c₀ c₁ c₂ c₃ :=
    ⟨hinv.hd1, hinv.hmX, hinv.hstar, hinv.hnq, hinv.huvz, hinv.hreach, hinv.hunreach⟩
  exact single_star_inv_at_most_three m X Y hss h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3

private theorem rect_state1_gap_isolated {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_per : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → ¬ FullMatch1 Y p)
    (u : VSlot mX mY) (hu : ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧
      mX - dstar - 1 ≤ j ∧ j ≤ mY - dstar - 2) :
    ¬ (vslotDist2 mX mY u ≤ dstar) ∧ (∀ v : VSlot mX mY, ¬ FullMatchEdge X Y u v) ∧
      ¬ Reach2 X Y dstar u ∧
      (∀ v : VSlot mX mY,
        (¬ ∃ (j' : Nat) (hj' : j' < mY), v = .inr ⟨j', hj'⟩ ∧
          mX - dstar - 1 ≤ j' ∧ j' ≤ mY - dstar - 2) →
        pairAt X Y u ≠ pairAt X Y v) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  rcases hu with ⟨j, hj, rfl, hge, hle⟩
  have hsh : ¬ (vslotDist2 mX mY (.inr ⟨j, hj⟩) ≤ dstar) := by
    intro hdis
    dsimp [vslotDist2, slotDist] at hdis
    omega
  have hdeg : ∀ v : VSlot mX mY, ¬ FullMatchEdge X Y (.inr ⟨j, hj⟩) v := by
    intro v he
    rcases he with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj12, hpair⟩ |
        ⟨ix, jy, delta, hfc, hrel, hpair⟩
    · cases h1
    · cases h1
    · have hp_ge : mY - dstar - 1 ≤ p := by
        apply Classical.byContradiction; intro hlt
        exact hno_per p hp0 (by omega) hfm
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · have : j = j₁.val := congrArg Fin.val (Sum.inr.inj h1)
        have := j₂.isLt
        omega
      · have : j = j₂.val := congrArg Fin.val (Sum.inr.inj h1)
        omega
    · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · have hjy : jy.val = j := (congrArg Fin.val (Sum.inr.inj h1)).symm
        have hXd : X ⟨dstar, by omega⟩ = .star :=
          (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        have hnoY : ∀ w : Fin mY, Y w ≠ .star := fun w hw => by
          have := (hinv.hstar (.inr w)).mp hw; cases this
        have hcr := rect_single_star_cross_range (by omega) (by omega) (by omega) hnoY hXd hXd hfc
        rcases hcr with hlo | hhi
        · have := ix.isLt; omega
        · have := ix.isLt; omega
  have hnr : ¬ Reach2 X Y dstar (.inr ⟨j, hj⟩) := by
    intro hr
    cases hr with
    | shell _ _ hdis => exact hsh hdis
    | step a _ _ he _ => exact hdeg a (fullMatchEdge_symm_os he)
  refine ⟨hsh, hdeg, hnr, ?_⟩
  intro v hnv heq
  have hnq_u : pairAt X Y (.inr ⟨j, hj⟩) ≠ .qmark := hinv.hnq (.inr ⟨j, hj⟩)
  have hnst_u : pairAt X Y (.inr ⟨j, hj⟩) ≠ .star := fun hst => by
    have := (hinv.hstar (.inr ⟨j, hj⟩)).mp hst; cases this
  cases hcol : pairAt X Y (.inr ⟨j, hj⟩) with
  | star => exact absurd hcol hnst_u
  | qmark => exact absurd hcol hnq_u
  | col c =>
    by_cases hc0 : c = c₀
    · exact hnr (hinv.hreach _ (Or.inl (hcol.trans (by rw [hc0]))))
    by_cases hc1 : c = c₁
    · exact hnr (hinv.hreach _ (Or.inr (Or.inl (hcol.trans (by rw [hc1])))))
    by_cases hc2 : c = c₂
    · exact hnr (hinv.hreach _ (Or.inr (Or.inr (Or.inl (hcol.trans (by rw [hc2]))))))
    by_cases hc3 : c = c₃
    · exact hnr (hinv.hreach _ (Or.inr (Or.inr (Or.inr (hcol.trans (by rw [hc3]))))))
    have hcc := hinv.hunreach c hc0 hc1 hc2 hc3 (.inr ⟨j, hj⟩) hcol hnr v (heq.symm.trans hcol)
    have hcc_eq : ∀ w : VSlot mX mY, ColorConn X Y c (.inr ⟨j, hj⟩) w → w = .inr ⟨j, hj⟩ := by
      intro w hw
      induction hw with
      | refl _ => rfl
      | @step a b _ hedge _ ih =>
        rw [ih] at hedge
        exact absurd hedge (hdeg b)
    exact hnv ⟨j, hj, hcc_eq v hcc, hge, hle⟩

theorem rect_state1_at_most_three {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmXY : mX < mY)
    (hno_per : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → ¬ FullMatch1 Y p)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  let L := mX - dstar - 1
  let Y' : PWord mX q := fun k =>
    if hk : k.val < L then Y ⟨k.val, by omega⟩ else Y ⟨k.val + (mY - mX), by omega⟩
  have hY'_lo : ∀ (k : Nat) (hk_lt : k < mX), k < L → Y' ⟨k, hk_lt⟩ = Y ⟨k, by omega⟩ :=
    fun k hk_lt hk => by dsimp [Y']; simp [hk]
  have hY'_hi : ∀ (k : Nat) (hk_lt : k < mX), ¬ k < L →
      Y' ⟨k, hk_lt⟩ = Y ⟨k + (mY - mX), by omega⟩ := fun k hk_lt hk => by
    dsimp [Y']; simp [hk]
  have hnoY : ∀ w : Fin mY, Y w ≠ .star := fun w hw => by
    have := (hinv.hstar (.inr w)).mp hw; cases this
  have hnoY' : ∀ w : Fin mX, Y' w ≠ .star := by
    intro w
    by_cases hw : w.val < L
    · rw [hY'_lo w.val w.isLt hw]; exact hnoY _
    · rw [hY'_hi w.val w.isLt hw]; exact hnoY _
  have hstar' : ∀ u : VSlot mX mX, pairAt X Y' u = .star ↔ u = .inl ⟨dstar, by omega⟩ := by
    intro u
    cases u with
    | inl i => simpa [pairAt] using hinv.hstar (.inl i)
    | inr w =>
      constructor
      · intro hw; exact absurd hw (hnoY' w)
      · intro heq; cases heq
  have hnq' : ∀ u : VSlot mX mX, pairAt X Y' u ≠ .qmark := by
    intro u
    cases u with
    | inl i => exact hinv.hnq (.inl i)
    | inr w =>
      dsimp [pairAt]
      by_cases hw : w.val < L
      · rw [hY'_lo w.val w.isLt hw]; exact hinv.hnq (.inr _)
      · rw [hY'_hi w.val w.isLt hw]; exact hinv.hnq (.inr _)
  have huvz' : FullMatchCross X Y' ((dstar : Int) + 1) := by
    constructor
    · intro _; omega
    · intro x hx y hy hrel
      have hyL : y < L := by dsimp [L]; omega
      rw [hY'_lo y hy hyL]
      exact hinv.huvz.2 x hx y (by omega) hrel
  let Gap1 (u : VSlot mX mY) : Prop :=
    ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ L ≤ j ∧ j ≤ mY - dstar - 2
  let ι : VSlot mX mX → VSlot mX mY := fun u =>
    match u with
    | .inl i => .inl i
    | .inr j => if hj : j.val < L then .inr ⟨j.val, by omega⟩ else .inr ⟨j.val + (mY - mX), by omega⟩
  let π : VSlot mX mY → VSlot mX mX := fun u =>
    match u with
    | .inl i => .inl i
    | .inr j => if hj : j.val < L then .inr ⟨j.val, by dsimp [L] at *; omega⟩
        else .inr ⟨j.val - (mY - mX), by omega⟩
  have hπ_Y_lo : ∀ (j : Fin mY) (hj : j.val < L), π (.inr j) = .inr ⟨j.val, by dsimp [L] at *; omega⟩ :=
    fun j hj => by dsimp [π]; simp [hj]
  have hπ_Y_hi : ∀ j : Fin mY, ¬ j.val < L → π (.inr j) = .inr ⟨j.val - (mY - mX), by omega⟩ :=
    fun j hj => by dsimp [π]; simp [hj]
  have hπ_ι : ∀ u' : VSlot mX mX, π (ι u') = u' := by
    intro u'
    cases u' with
    | inl i => rfl
    | inr j =>
      by_cases hj : j.val < L
      · have hι : ι (.inr j) = .inr ⟨j.val, by omega⟩ := by dsimp [ι]; simp [hj]
        rw [hι, hπ_Y_lo _ hj]
      · have hι : ι (.inr j) = .inr ⟨j.val + (mY - mX), by omega⟩ := by dsimp [ι]; simp [hj]
        have h2 : ¬ j.val + (mY - mX) < L := by omega
        rw [hι, hπ_Y_hi _ h2]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hι_not_gap : ∀ u', ¬ Gap1 (ι u') := by
    intro u' ⟨j, _, heq, hge, hle⟩
    cases u' with
    | inl _ => cases heq
    | inr w =>
      by_cases hw : w.val < L
      · have hι : ι (.inr w) = .inr ⟨w.val, by omega⟩ := by dsimp [ι]; simp [hw]
        rw [hι] at heq
        have hv := congrArg Fin.val (Sum.inr.inj heq.symm)
        dsimp [L] at *; omega
      · have hι : ι (.inr w) = .inr ⟨w.val + (mY - mX), by omega⟩ := by dsimp [ι]; simp [hw]
        rw [hι] at heq
        have hv := congrArg Fin.val (Sum.inr.inj heq.symm)
        dsimp [L] at *; omega
  have hpair_π : ∀ u, ¬ Gap1 u → pairAt X Y' (π u) = pairAt X Y u := by
    intro u hng
    cases u with
    | inl i => rfl
    | inr j =>
      by_cases hj : j.val < L
      · rw [hπ_Y_lo j hj]; exact hY'_lo j.val (by dsimp [L] at *; omega) hj
      · have hj_hi : mY - dstar - 1 ≤ j.val := by
          apply Classical.byContradiction; intro hlt
          exact hng ⟨j.val, j.isLt, rfl, by omega, by omega⟩
        have h1 : ¬ j.val - (mY - mX) < L := by dsimp [L]; omega
        rw [hπ_Y_hi j hj]; dsimp [pairAt]
        rw [hY'_hi _ (by omega) h1]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hedge_push : ∀ {a b : VSlot mX mY}, ¬ Gap1 a → ¬ Gap1 b → FullMatchEdge X Y a b →
      FullMatchEdge X Y' (π a) (π b) := by
    intro a b hna hnb he
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨ix, jy, delta, hfc, hrel, hpair⟩
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩
    · have hp_ge : mY - dstar - 1 ≤ p := by
        apply Classical.byContradiction; intro hlt
        exact hno_per p hp0 (by omega) hfm
      have hj1_lo : j₁.val < L := by
        have := j₂.isLt
        dsimp [L]
        omega
      have hj2_hi : mY - dstar - 1 ≤ j₂.val := by
        dsimp [L] at *; omega
      let p' := p - (mY - mX)
      have hp'_pos : 0 < p' := by dsimp [p', L]; omega
      have hfm' : FullMatch1 Y' p' := by
        intro k hk
        have hk_lo : k < L := by dsimp [p', L] at *; omega
        have hk_hi : ¬ k + p' < L := by dsimp [p', L] at *; omega
        rw [hY'_lo k (by omega) hk_lo, hY'_hi (k + p') hk hk_hi]
        have heq := hfm k (by dsimp [p'] at *; omega)
        have hidx : (⟨k + p' + (mY - mX), by omega⟩ : Fin mY) = ⟨k + p, by omega⟩ :=
          Fin.ext (by dsimp [p']; omega)
        rwa [hidx]
      have hπ1 : π (.inr j₁) = .inr ⟨j₁.val, by dsimp [L] at *; omega⟩ := hπ_Y_lo j₁ hj1_lo
      have hπ2 : π (.inr j₂) = .inr ⟨j₂.val - (mY - mX), by omega⟩ :=
        hπ_Y_hi j₂ (by dsimp [L]; omega)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hπ1, hπ2]
        exact Or.inr (Or.inl ⟨⟨j₁.val, by dsimp [L] at *; omega⟩, ⟨j₂.val - (mY - mX), by omega⟩,
          p', hp'_pos, hfm', by dsimp [p']; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hπ1, hπ2]
        exact Or.inr (Or.inl ⟨⟨j₁.val, by dsimp [L] at *; omega⟩, ⟨j₂.val - (mY - mX), by omega⟩,
          p', hp'_pos, hfm', by dsimp [p']; omega, Or.inr ⟨rfl, rfl⟩⟩)
    · have hXd : X ⟨dstar, by omega⟩ = .star :=
        (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
      have hcr := rect_single_star_cross_range (by omega) (by omega) (by omega) hnoY hXd hXd hfc
      rcases hcr with hlo | hhi
      · have hjy_hi : mY - dstar - 1 ≤ jy.val := by have := ix.isLt; omega
        have hπy : π (.inr jy) = .inr ⟨jy.val - (mY - mX), by omega⟩ :=
          hπ_Y_hi jy (by dsimp [L]; omega)
        let delta' := delta + ((mY - mX : Nat) : Int)
        have hfc' : FullMatchCross X Y' delta' := by
          constructor
          · intro _; dsimp [delta']; omega
          · intro x hx y hy hkl
            have hy_hi : ¬ y < L := by dsimp [delta', L]; omega
            rw [hY'_hi y hy hy_hi]
            exact hfc.2 x hx (y + (mY - mX)) (by omega) (by dsimp [delta'] at *; omega)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hπy]
          exact Or.inr (Or.inr ⟨ix, ⟨jy.val - (mY - mX), by omega⟩, delta', hfc',
            by dsimp [delta']; omega, Or.inl ⟨rfl, rfl⟩⟩)
        · rw [hπy]
          exact Or.inr (Or.inr ⟨ix, ⟨jy.val - (mY - mX), by omega⟩, delta', hfc',
            by dsimp [delta']; omega, Or.inr ⟨rfl, rfl⟩⟩)
      · have hjy_lo : jy.val < L := by have := ix.isLt; dsimp [L]; omega
        have hπy : π (.inr jy) = .inr ⟨jy.val, by dsimp [L] at *; omega⟩ := hπ_Y_lo jy hjy_lo
        have hfc' : FullMatchCross X Y' delta := by
          constructor
          · intro _; omega
          · intro x hx y hy hkl
            have hy_lo : y < L := by dsimp [L]; omega
            rw [hY'_lo y hy hy_lo]
            exact hfc.2 x hx y (by omega) hkl
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hπy]
          exact Or.inr (Or.inr ⟨ix, ⟨jy.val, by dsimp [L] at *; omega⟩, delta, hfc', hrel, Or.inl ⟨rfl, rfl⟩⟩)
        · rw [hπy]
          exact Or.inr (Or.inr ⟨ix, ⟨jy.val, by dsimp [L] at *; omega⟩, delta, hfc', hrel, Or.inr ⟨rfl, rfl⟩⟩)
  have hreach_push : ∀ u, Reach2 X Y dstar u → ¬ Gap1 u → Reach2 X Y' dstar (π u) := by
    intro u hr
    induction hr with
    | shell a hnq_a hle =>
      intro hna
      cases a with
      | inl i => exact Reach2.shell _ hnq_a hle
      | inr j =>
        by_cases hj : j.val < L
        · rw [hπ_Y_lo j hj]
          apply Reach2.shell _ (by dsimp [pairAt]; rw [hY'_lo _ _ hj]; exact hnq_a)
          dsimp [vslotDist2, slotDist, L] at hle ⊢
          have : j.val ≤ dstar := by omega
          omega
        · have hj_hi : mY - dstar - 1 ≤ j.val := by
            apply Classical.byContradiction; intro hlt0
            exact hna ⟨j.val, j.isLt, rfl, by omega, by omega⟩
          have hnq_pi : pairAt X Y' (π (.inr j)) ≠ .qmark := by
            rw [hpair_π (.inr j) hna]; exact hnq_a
          rw [hπ_Y_hi j hj] at hnq_pi ⊢
          apply Reach2.shell _ hnq_pi
          dsimp [vslotDist2, slotDist] at hle ⊢
          omega
    | step a b _ he _ ih =>
      intro hnb
      have hna : ¬ Gap1 a := fun hga =>
        (rect_state1_gap_isolated hinv hmXY hno_per a hga).2.1 b he
      exact Reach2.step _ _ (ih hna) (hedge_push hna hnb he) (hnq' (π b))
  have hreach' : ∀ u : VSlot mX mX,
      (pairAt X Y' u = .col c₀ ∨ pairAt X Y' u = .col c₁ ∨
       pairAt X Y' u = .col c₂ ∨ pairAt X Y' u = .col c₃) →
      Reach2 X Y' dstar u := by
    intro u hcol
    have hng := hι_not_gap u
    have hu_eq : pairAt X Y (ι u) = pairAt X Y' u := by
      rw [← hpair_π _ hng, hπ_ι]
    rw [← hu_eq] at hcol
    have hr := hreach_push (ι u) (hinv.hreach (ι u) hcol) hng
    rwa [hπ_ι] at hr
  have hunreach' : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u : VSlot mX mX, pairAt X Y' u = .col c → ¬ Reach2 X Y' dstar u →
        ∀ v : VSlot mX mX, pairAt X Y' v = .col c → ColorConn X Y' c u v := by
    intro c hc0 hc1 hc2 hc3 u hu hnr v hv
    have hng_u := hι_not_gap u
    have hng_v := hι_not_gap v
    have hu_orig : pairAt X Y (ι u) = .col c := by rw [← hpair_π _ hng_u, hπ_ι]; exact hu
    have hv_orig : pairAt X Y (ι v) = .col c := by rw [← hpair_π _ hng_v, hπ_ι]; exact hv
    have hnr_orig : ¬ Reach2 X Y dstar (ι u) := fun hr =>
      hnr (by simpa [hπ_ι] using hreach_push (ι u) hr hng_u)
    have hcc := hinv.hunreach c hc0 hc1 hc2 hc3 (ι u) hu_orig hnr_orig (ι v) hv_orig
    have hpush_cc : ∀ {a b : VSlot mX mY}, ¬ Gap1 a → ColorConn X Y c a b →
        ¬ Gap1 b ∧ ColorConn X Y' c (π a) (π b) := by
      intro a b hna hpath
      induction hpath with
      | refl ha => exact ⟨hna, ColorConn.refl (π a) (by rw [hpair_π _ hna]; exact ha)⟩
      | @step x y _ hedge hy ih =>
        rcases ih with ⟨hnx, hcc_x⟩
        have hny : ¬ Gap1 y := fun hgy =>
          (rect_state1_gap_isolated hinv hmXY hno_per y hgy).2.1 x (fullMatchEdge_symm_os hedge)
        have hy' : pairAt X Y' (π y) = .col c := by rw [hpair_π _ hny]; exact hy
        exact ⟨hny, ColorConn.step hcc_x (hedge_push hnx hny hedge) hy'⟩
    have hres := (hpush_cc hng_u hcc).2
    rwa [hπ_ι, hπ_ι] at hres
  have hblocks' : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y c → Blocks2 X Y' c := by
    intro c hc_mem hb
    have hcol_reached : ∀ u : VSlot mX mY, pairAt X Y u = .col c → Reach2 X Y dstar u := by
      intro u hu
      rcases hc_mem with rfl | rfl | rfl | rfl
      · exact hinv.hreach u (Or.inl hu)
      · exact hinv.hreach u (Or.inr (Or.inl hu))
      · exact hinv.hreach u (Or.inr (Or.inr (Or.inl hu)))
      · exact hinv.hreach u (Or.inr (Or.inr (Or.inr hu)))
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · exact Or.inl ⟨s, hbX⟩
    · rcases blocks1_exists_star hbY with ⟨j, hj⟩
      exact absurd hj (hnoY j)
    · rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hycol⟩ | ⟨_, hyst⟩⟩
      · have hxd : x = dstar :=
          congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨x, hx⟩)).mp hxst))
        have hy_not_lo : ¬ y < L := by
          intro hyl
          let k_test := mX - 1 - y
          have hk_test : k_test < mX := by dsimp [k_test]; omega
          have hk_gt_d : dstar < k_test := by dsimp [k_test, L] at *; omega
          have hk_nst : X ⟨k_test, hk_test⟩ ≠ .star := fun hst => by
            have := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨k_test, hk_test⟩)).mp hst))
            dsimp at this; omega
          have hL_lt : L < mY := by dsimp [L]; omega
          have hrel_t := (hbC.1 k_test hk_test L hL_lt (by dsimp [k_test, L]; omega)).2.2
          have hne_pair := (rect_state1_gap_isolated hinv hmXY hno_per (.inr ⟨L, hL_lt⟩)
            ⟨L, hL_lt, rfl, Nat.le_refl _, by dsimp [L]; omega⟩).2.2.2 (.inl ⟨k_test, hk_test⟩)
            (by rintro ⟨j', _, heq, _⟩; cases heq)
          rcases hrel_t with heq | ⟨hst, _⟩ | ⟨_, hst⟩
          · exact hne_pair heq.symm
          · exact hk_nst hst
          · exact hnoY ⟨L, hL_lt⟩ hst
        have hy_not_gap : ¬ y ≤ mY - dstar - 2 := fun hle =>
          (rect_state1_gap_isolated hinv hmXY hno_per (.inr ⟨y, hy⟩)
            ⟨y, hy, rfl, by omega, hle⟩).2.2.1 (hcol_reached (.inr ⟨y, hy⟩) hycol)
        have hy_ge : mY - dstar - 1 ≤ y := by omega
        have hy_end : y = mY - 1 := by
          apply Classical.byContradiction; intro hne
          let l_test := mY - dstar - 2
          have hl_test : l_test < mY := by dsimp [l_test]; omega
          let k_test := mY - 2 - y
          have hk_test : k_test < mX := by dsimp [k_test]; omega
          have hk_lt_d : k_test < dstar := by dsimp [k_test]; omega
          have hk_nst : X ⟨k_test, hk_test⟩ ≠ .star := fun hst => by
            have := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨k_test, hk_test⟩)).mp hst))
            dsimp at this; omega
          have hrel_t := (hbC.1 k_test hk_test l_test hl_test (by dsimp [k_test, l_test]; omega)).2.2
          have hne_pair := (rect_state1_gap_isolated hinv hmXY hno_per (.inr ⟨l_test, hl_test⟩)
            ⟨l_test, hl_test, rfl, by dsimp [l_test, L]; omega, Nat.le_refl _⟩).2.2.2
            (.inl ⟨k_test, hk_test⟩) (by rintro ⟨j', _, heq, _⟩; cases heq)
          rcases hrel_t with heq | ⟨hst, _⟩ | ⟨_, hst⟩
          · exact hne_pair heq.symm
          · exact hk_nst hst
          · exact hnoY ⟨l_test, hl_test⟩ hst
        let delta' : Int := ((dstar : Int) + 1) - (mX : Int)
        have hY'end : Y' ⟨mX - 1, by omega⟩ = .col c := by
          have hnl : ¬ mX - 1 < L := by dsimp [L]; omega
          rw [hY'_hi (mX - 1) (by omega) hnl]
          have hidx : (⟨mX - 1 + (mY - mX), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]; exact hycol
        refine Or.inr (Or.inr ⟨delta', ?_, x, hx, mX - 1, by omega, by dsimp [delta']; omega,
          Or.inl ⟨hxst, hY'end⟩⟩)
        intro k hk l hl hkl
        have hl_nl : ¬ l < L := by dsimp [delta', L] at *; omega
        rw [hY'_hi l hl hl_nl]
        exact hbC.1 k hk (l + (mY - mX)) (by omega) (by dsimp [delta'] at *; omega)
      · exact absurd hyst (hnoY ⟨y, hy⟩)
  exact single_star_inv_at_most_three mX X Y'
    ⟨hd1, hmX, hstar', hnq', huvz', hreach', hunreach'⟩
    h01 h02 h03 h12 h13 h23
    (hblocks' (Or.inl rfl) hb0) (hblocks' (Or.inr (Or.inl rfl)) hb1)
    (hblocks' (Or.inr (Or.inr (Or.inl rfl))) hb2) (hblocks' (Or.inr (Or.inr (Or.inr rfl))) hb3)

end WordOverlapProofs.Pair
