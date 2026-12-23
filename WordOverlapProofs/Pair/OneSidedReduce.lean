/-
  Purpose:
    Arbitrary-length reduction steps for hole-free one-sided (`S ⊆ X ∨ S ⊆ Y`)
    configurations in the equal-length blocked-colour bound (`1 ≤ d*`,
    `2*d* + 3 ≤ m`).

  Main exports:
    `one_sided_forces_cross_at_max_target`, `OneSidedInv`,
    `single_star_cross_range`, `one_sided_X_contract_to_single_star`,
    `Y_contract_to_min`, and `longY_noShortPeriod_reduce_to_eqLen`.

  Key idea:
    Target-successor propagation forces a cross-overlap at `i_max + 1`; border
    contractions on `X` and `Y` then reduce the instance to `OneSidedInv` with
    minimal `Y`-period, and any remaining long `Y` without short periods
    contracts directly to an equal-length `OneSidedInv` pair.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.ModularCycle

namespace WordOverlapProofs.Pair

/-! ### Part 1: Single-Word `TargetConn1`, Pure Target-Set Lemma, and `UVZ`-at-`i_max` Forcing -/

/-- When `Y` is target-free, two-word `TargetConn X Y (.inl i) (.inl j)` restricts to `TargetConn1 X i j`. -/
private theorem targetConn1_of_noY {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hnoY : ∀ j : Fin mY, Y j ≠ .target) {i j : Fin mX}
    (hs : TargetConn X Y (.inl i) (.inl j)) : TargetConn1 X i j := by
  have hgen : ∀ {u v : PairPos mX mY}, TargetConn X Y u v →
      ∀ (a b : Fin mX), u = .inl a → v = .inl b → TargetConn1 X a b := by
    intro u v hsv
    induction hsv with
    | refl hu =>
      intro a b hua hub
      subst hua; cases hub
      exact SameSymPath.refl hu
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
            have hr := SameSymPath.stepRight p hp0 hfm (u := i₁) (by omega) hac
              (by rw [hidx, ← hbi]; exact hw)
            rwa [hidx, ← hbi] at hr
          · have hci : c = i₂ := Sum.inl.inj h1
            have hbi : b = i₁ := Sum.inl.inj h2
            rw [hci] at hac
            have hidx : (⟨i₂.val - p, by omega⟩ : Fin mX) = i₁ := Fin.ext (by dsimp; omega)
            have hl := SameSymPath.stepLeft p hp0 hfm (u := i₂) (by omega) hac
              (by rw [hidx, ← hbi]; exact hw)
            rwa [hidx, ← hbi] at hl
        · rcases hyy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
          · cases h2
          · cases h1
  exact hgen hs i j rfl rfl

private theorem targetConn1_has_edge_of_two {m q : Nat} {X : MaskedWord m q}
    {i j : Fin m} (hne : i ≠ j) (hs : TargetConn1 X i j) :
    ∃ (p : Nat) (k : Fin m), 0 < p ∧ SelfOverlap X p ∧ X k = .target ∧
      (k.val = i.val + p ∨ i.val = k.val + p) := by
  suffices h : ∀ {a b : Fin m}, TargetConn1 X a b → a ≠ b →
      ∃ (p : Nat) (k : Fin m), 0 < p ∧ SelfOverlap X p ∧ X k = .target ∧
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

private theorem selfOverlap_X_proj_sub {m q p₀ p : Nat} {X : MaskedWord m q}
    (hfm0 : SelfOverlap X p₀) (hp_gt : p₀ < p) (hfm : SelfOverlap X p) :
    SelfOverlap (fun u : Fin (m - p₀) => X ⟨u.val, by omega⟩) (p - p₀) := by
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

private theorem selfOverlap_contract_edge {m q p₀ p : Nat} {W : MaskedWord m q}
    (hp0_lt : p₀ < m) (hfm0 : SelfOverlap W p₀)
    (hmin : ∀ r, 0 < r → r < m → SelfOverlap W r → p₀ ≤ r)
    {a b : Nat} (ha : a < m) (hb : b < m) (hp0 : 0 < p) (hfp : SelfOverlap W p) (hab : a + p = b)
    (_hna : a < m - p₀ ∨ p₀ ≤ a) (_hnb : b < m - p₀ ∨ p₀ ≤ b) :
    let W' : MaskedWord (m - p₀) q := fun u => W ⟨u.val, by omega⟩
    let a' := if a < m - p₀ then a else a - p₀
    let b' := if b < m - p₀ then b else b - p₀
    a' < m - p₀ ∧ b' < m - p₀ ∧
      (a' = b' ∨ ∃ p' : Nat, 0 < p' ∧ SelfOverlap W' p' ∧ a' + p' = b') := by
  intro W' a' b'
  have hp_ge := hmin p hp0 (by omega) hfp
  by_cases hp_eq : p = p₀
  · subst p
    by_cases h1 : a < m - p₀ <;> by_cases h2 : b < m - p₀
    · exact ⟨by dsimp [a']; simp [h1], by dsimp [b']; simp [h2],
        Or.inr ⟨p₀, hp0, fun j hj => hfm0 j (by omega), by dsimp [a', b']; simp [h1, h2]; omega⟩⟩
    · exact ⟨by dsimp [a']; simp [h1], by dsimp [b']; simp [h2]; omega,
        Or.inl (by dsimp [a', b']; simp [h1, h2]; omega)⟩
    · omega
    · omega
  · have hp_gt : p₀ < p := by omega
    by_cases h1 : a < m - p₀ <;> by_cases h2 : b < m - p₀
    · exact ⟨by dsimp [a']; simp [h1], by dsimp [b']; simp [h2],
        Or.inr ⟨p, hp0, fun j hj => hfp j (by omega), by dsimp [a', b']; simp [h1, h2]; omega⟩⟩
    · exact ⟨by dsimp [a']; simp [h1], by dsimp [b']; simp [h2]; omega,
        Or.inr ⟨p - p₀, by omega, selfOverlap_X_proj_sub hfm0 hp_gt hfp,
          by dsimp [a', b']; simp [h1, h2]; omega⟩⟩
    · omega
    · exact ⟨by dsimp [a']; simp [h1]; omega, by dsimp [b']; simp [h2]; omega,
        Or.inr ⟨p, hp0, fun j hj => hfp j (by omega), by dsimp [a', b']; simp [h1, h2]; omega⟩⟩

private theorem targetConn1_min_period_data {m q dstar i_max : Nat} {X : MaskedWord m q}
    (hlt_im : dstar < i_max) (him_lt : i_max < m)
    (hXd : X ⟨dstar, by omega⟩ = .target) (hlt : ∀ i : Fin m, i.val < dstar → X i ≠ .target)
    (hXmax : X ⟨i_max, him_lt⟩ = .target) (hgt : ∀ i : Fin m, i_max < i.val → X i ≠ .target)
    (hsconn : ∀ i j : Fin m, X i = .target → X j = .target → TargetConn1 X i j) :
    ∃ p₀ : Nat, 0 < p₀ ∧ p₀ < m ∧ SelfOverlap X p₀ ∧
      (∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p) ∧
      dstar + 1 ≤ p₀ ∧ p₀ ≤ i_max - dstar ∧
      (∀ (s : Nat) (hs : s < m), m - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .target) := by
  have hne : (⟨dstar, by omega⟩ : Fin m) ≠ ⟨i_max, him_lt⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  rcases targetConn1_has_edge_of_two hne (hsconn ⟨dstar, by omega⟩ ⟨i_max, him_lt⟩ hXd hXmax) with
    ⟨p₁, k₁, hp1_pos, hfm₁, hk1_st, hdir₁⟩
  have hp1_lt : p₁ < m := by rcases hdir₁ with h1 | h2 <;> dsimp at * <;> omega
  rcases selfOverlap_V_min_exists ⟨p₁, hp1_pos, hp1_lt, hfm₁⟩ with ⟨p₀, hp0_pos, hp0_lt, hfm₀, hmin⟩
  have hp₀_ge : dstar + 1 ≤ p₀ := Classical.byContradiction fun hlt0 => by
    have heq := hfm₀ (dstar - p₀) (by omega)
    have hidx : (⟨dstar - p₀ + p₀, by omega⟩ : Fin m) = ⟨dstar, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hXd] at heq
    exact hlt ⟨dstar - p₀, by omega⟩ (by dsimp; omega) heq
  have hp₀_le_im : p₀ ≤ i_max - dstar := by
    rcases hdir₁ with h1 | h2
    · dsimp at h1
      have hk_le : k₁.val ≤ i_max := Classical.byContradiction fun hgt0 => hgt k₁ (by omega) hk1_st
      have := hmin p₁ hp1_pos hp1_lt hfm₁
      omega
    · dsimp at h2; exact absurd hk1_st (hlt k₁ (by omega))
  have hno_gap : ∀ (s : Nat) (hs : s < m), m - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .target := by
    intro s hs hge hlt0 hst
    have hsne : (⟨s, hs⟩ : Fin m) ≠ ⟨i_max, him_lt⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    rcases targetConn1_has_edge_of_two hsne (hsconn ⟨s, hs⟩ ⟨i_max, him_lt⟩ hst hXmax) with
      ⟨ps, ks, hps_pos, hfms, _, hdirs⟩
    have hps_lt : ps < m := by rcases hdirs with h1 | h2 <;> dsimp at * <;> omega
    have := hmin ps hps_pos hps_lt hfms
    rcases hdirs with h1 | h2 <;> dsimp at * <;> omega
  exact ⟨p₀, hp0_pos, hp0_lt, hfm₀, hmin, hp₀_ge, hp₀_le_im, hno_gap⟩


/-- Helper establishing `TargetConn1` for the contracted prefix `X' = X[0 .. m - p₀ - 1]`. -/
private theorem targetConn1_contractX {m q p₀ : Nat} {X : MaskedWord m q}
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < m)
    (hfm0 : SelfOverlap X p₀)
    (hmin : ∀ p, 0 < p → p < m → SelfOverlap X p → p₀ ≤ p)
    (hno_gap : ∀ (s : Nat) (hs : s < m), m - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .target)
    (hsconn : ∀ i j : Fin m, X i = .target → X j = .target → TargetConn1 X i j) :
    ∀ u v : Fin (m - p₀), X ⟨u.val, by omega⟩ = .target → X ⟨v.val, by omega⟩ = .target →
      TargetConn1 (fun w : Fin (m - p₀) => X ⟨w.val, by omega⟩) u v := by
  let m' := m - p₀
  let X' : MaskedWord m' q := fun w => X ⟨w.val, by omega⟩
  let π : Fin m → Fin m' := fun x =>
    if hx : x.val < m' then ⟨x.val, hx⟩ else ⟨x.val - p₀, by dsimp [m']; omega⟩
  have hπ_lt : ∀ x : Fin m, x.val < m' → (π x).val = x.val := fun x hx => by
    dsimp [π]; simp [hx]
  have hπ_ge : ∀ x : Fin m, m' ≤ x.val → (π x).val = x.val - p₀ := fun x hx => by
    have hnot : ¬ x.val < m' := by omega
    dsimp [π]; simp [hnot]
  have hπ_st : ∀ x : Fin m, X x = .target → X' (π x) = .target ∧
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
  have hstep_dir : ∀ {a b : Fin m'} {p : Nat}, 0 < p → SelfOverlap X' p →
      (b.val = a.val + p ∨ a.val = b.val + p) → X' b = .target →
      ∀ {u₀ : Fin m'}, TargetConn1 X' u₀ a → TargetConn1 X' u₀ b := by
    intro a b p hp hfp hdir hb u₀ hua
    rcases hdir with h1 | h2
    · have ha_lt : a.val + p < m' := by omega
      have hidx : (⟨a.val + p, ha_lt⟩ : Fin m') = b := Fin.ext h1.symm
      have hr := SameSymPath.stepRight p hp hfp ha_lt hua (by rw [hidx]; exact hb)
      rwa [hidx] at hr
    · have ha_ge : p ≤ a.val := by omega
      have hidx : (⟨a.val - p, by omega⟩ : Fin m') = b := Fin.ext (by dsimp; omega)
      have hl := SameSymPath.stepLeft p hp hfp ha_ge hua (by rw [hidx]; exact hb)
      rwa [hidx] at hl
  have hnot_gap : ∀ {x : Fin m}, X x = .target → x.val < m' ∨ p₀ ≤ x.val := fun {x} hx =>
    Classical.byContradiction fun h => hno_gap x.val x.isLt (by dsimp [m'] at *; omega) (by omega) hx
  have hπ_val : ∀ x : Fin m, (π x).val = if x.val < m - p₀ then x.val else x.val - p₀ :=
    fun x => by dsimp [π, m']; split <;> rfl
  have hlift : ∀ {a b : Fin m}, TargetConn1 X a b → TargetConn1 X' (π a) (π b) := by
    intro a b hs
    induction hs with
    | refl ha => exact SameSymPath.refl (hπ_st a ha).1
    | @stepRight u p hp0 hfp hb hprev hw ih =>
      have hus : X u = .target := sameSymPath_dst_eq hprev
      have hw_st' := (hπ_st ⟨u.val + p, hb⟩ hw).1
      rcases selfOverlap_contract_edge hp0_lt hfm0 hmin u.isLt hb hp0 hfp rfl (hnot_gap hus) (hnot_gap hw) with
        ⟨_, _, heq | ⟨p', hp', hfm', hadd⟩⟩
      · have hpi : π u = π ⟨u.val + p, hb⟩ := Fin.ext (by rw [hπ_val, hπ_val]; exact heq)
        rw [← hpi]; exact ih
      · exact hstep_dir hp' hfm' (Or.inl (by rw [hπ_val, hπ_val]; exact hadd.symm)) hw_st' ih
    | @stepLeft u p hp0 hfp hb hprev hw ih =>
      have hus : X u = .target := sameSymPath_dst_eq hprev
      have hw_st' := (hπ_st ⟨u.val - p, by omega⟩ hw).1
      rcases selfOverlap_contract_edge hp0_lt hfm0 hmin (by omega) u.isLt hp0 hfp (by dsimp; omega) (hnot_gap hw) (hnot_gap hus) with
        ⟨_, _, heq | ⟨p', hp', hfm', hadd⟩⟩
      · have hpi : π u = π ⟨u.val - p, by omega⟩ := Fin.ext (by rw [hπ_val, hπ_val]; exact heq.symm)
        rw [← hpi]; exact ih
      · exact hstep_dir hp' hfm' (Or.inr (by rw [hπ_val, hπ_val]; exact hadd.symm)) hw_st' ih
  intro u v hu hv
  have hu_lt : u.val < m' := u.isLt
  have hv_lt : v.val < m' := v.isLt
  have hres := hlift (hsconn ⟨u.val, by dsimp [m'] at *; omega⟩ ⟨v.val, by dsimp [m'] at *; omega⟩ hu hv)
  have hπu : π ⟨u.val, by dsimp [m'] at *; omega⟩ = u := Fin.ext (hπ_lt _ hu_lt)
  have hπv : π ⟨v.val, by dsimp [m'] at *; omega⟩ = v := Fin.ext (hπ_lt _ hv_lt)
  rwa [hπu, hπv] at hres

/-- **Pure Target-Set Lemma**: in any `1`-word `TargetConn1` configuration with `i_min = d*` and
    `d* < i_max ≤ m - d* - 3`, no target index `i` can satisfy `SelfOverlap X (i + 1)`. -/
private theorem targetConn1_no_xx_star_succ :
    ∀ (m : Nat) {q dstar i_max : Nat} (X : MaskedWord m q),
      (hd1 : 1 ≤ dstar) → (hm : 2 * dstar + 3 ≤ m) →
      (hlt_im : dstar < i_max) → (him_hi : i_max ≤ m - dstar - 3) →
      X ⟨dstar, by omega⟩ = .target →
      (∀ i : Fin m, i.val < dstar → X i ≠ .target) →
      X ⟨i_max, by omega⟩ = .target →
      (∀ i : Fin m, i_max < i.val → X i ≠ .target) →
      (∀ i j : Fin m, X i = .target → X j = .target → TargetConn1 X i j) →
      ∀ (i : Nat) (hi : i < m), X ⟨i, hi⟩ = .target → ¬ SelfOverlap X (i + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q dstar i_max X hd1 hm hlt_im him_hi hXd hlt hXmax hgt hsconn i hi hXi hfm
    rcases targetConn1_min_period_data hlt_im (by omega) hXd hlt hXmax hgt hsconn with
      ⟨p₀, hp0_pos, hp0_lt, hfm₀, hmin, hp₀_ge, hp₀_le_im, hno_gap⟩
    let m' := m - p₀
    have hm'_ge : 2 * dstar + 3 ≤ m' := by dsimp [m']; omega
    have him'_hi : i_max - p₀ ≤ m' - dstar - 3 := by dsimp [m']; omega
    let X' : MaskedWord m' q := fun u => X ⟨u.val, by dsimp [m']; omega⟩
    have hX'd : X' ⟨dstar, by omega⟩ = .target := hXd
    have hX'lt : ∀ u : Fin m', u.val < dstar → X' u ≠ .target := fun u hu => hlt ⟨u.val, by omega⟩ hu
    have him'_eq : X' ⟨i_max - p₀, by dsimp [m']; omega⟩ = .target := by
      dsimp [X']
      have heq := hfm₀ (i_max - p₀) (by omega)
      have hidx : (⟨i_max - p₀ + p₀, by omega⟩ : Fin m) = ⟨i_max, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXmax] at heq; exact heq
    have hX'gt : ∀ u : Fin m', i_max - p₀ < u.val → X' u ≠ .target := by
      intro u hu hst
      have hup : u.val + p₀ < m := by dsimp [m'] at *; omega
      have heq := hfm₀ u.val hup
      dsimp [X'] at hst; rw [hst] at heq
      exact hgt ⟨u.val + p₀, hup⟩ (by dsimp; omega) heq.symm
    have hconn' := targetConn1_contractX hp0_pos hp0_lt hfm₀ hmin hno_gap hsconn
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
            have hfm'_0 : SelfOverlap X' p₀ := fun j hj => hfm₀ j (by dsimp [m'] at *; omega)
            rwa [hi1_eq])
    · have hi1_gt : p₀ < i + 1 := by omega
      let i' := i - p₀
      have hi'_lt : i' < m' := by dsimp [i', m']; omega
      have hX'i' : X' ⟨i', hi'_lt⟩ = .target := by
        dsimp [X', i']
        have heq := hfm₀ (i - p₀) (by omega)
        have hidx : (⟨i - p₀ + p₀, by omega⟩ : Fin m) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hXi] at heq; exact heq
      have hfm'_i' : SelfOverlap X' (i' + 1) := by
        have heq : i' + 1 = (i + 1) - p₀ := by dsimp [i']; omega
        rw [heq]
        exact selfOverlap_X_proj_sub hfm₀ hi1_gt hfm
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

/-- Closure of the successor-of-target set `A` under `OverlapEdge` when `CrossOverlap X Y (i_max + 1)` fails. -/
private theorem target_succ_set_closed {m q dstar i_max : Nat} {X Y : MaskedWord m q}
    (hm : 2 * dstar + 3 ≤ m) (_hd_le_im : dstar ≤ i_max) (him_hi : i_max ≤ m - dstar - 3)
    (hnoY : ∀ j : Fin m, Y j ≠ .target)
    (hXd : X ⟨dstar, by omega⟩ = .target) (hlt : ∀ i : Fin m, i.val < dstar → X i ≠ .target)
    (hXmax : X ⟨i_max, by omega⟩ = .target) (hgt : ∀ i : Fin m, i_max < i.val → X i ≠ .target)
    (hno_succ : ∀ (i : Nat) (hi : i < m), X ⟨i, hi⟩ = .target → ¬ SelfOverlap X (i + 1))
    (hnofc : ¬ CrossOverlap X Y ((i_max : Int) + 1))
    {u v : PairPos m m}
    (hu : ∃ (i : Nat) (hi : i < m), u = .inl ⟨i, hi⟩ ∧ 0 < i ∧ X ⟨i - 1, by omega⟩ = .target)
    (he : OverlapEdge X Y u v) :
    ∃ (i : Nat) (hi : i < m), v = .inl ⟨i, hi⟩ ∧ 0 < i ∧ X ⟨i - 1, by omega⟩ = .target := by
  rcases hu with ⟨i, hi, hu_eq, hi0, hst⟩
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
        have hfm' : SelfOverlap X ((i - 1) + 1) := by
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

/-- Propagates `X[k + 1] = .col c` along a `TargetConn1` path from `i_max`. -/
private theorem target_succ_col_propagate {m q i_max : Nat} {X : MaskedWord m q} {c : Fin q}
    (him_lt : i_max < m) (him1_lt : i_max + 1 < m)
    (hgt : ∀ i : Fin m, i_max < i.val → X i ≠ .target)
    (hc_im : X ⟨i_max + 1, him1_lt⟩ = .col c)
    {k : Fin m} (hconn_k : TargetConn1 X ⟨i_max, him_lt⟩ k) :
    ∃ hk1 : k.val + 1 < m, X ⟨k.val + 1, hk1⟩ = .col c := by
  suffices h : ∀ {a b : Fin m}, TargetConn1 X a b →
      (∃ ha1 : a.val + 1 < m, X ⟨a.val + 1, ha1⟩ = .col c) →
      (∃ hb1 : b.val + 1 < m, X ⟨b.val + 1, hb1⟩ = .col c) from
    h hconn_k ⟨him1_lt, hc_im⟩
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

/-- Classifies every blocked colour when all `c`-positions lie in the target-successor set. -/
private theorem blocked_col_at_end_of_unreached_succ {m q : Nat} {X Y : MaskedWord m q} {c col : Fin q}
    (hm_pos : 0 < m)
    (hnoY : ∀ j : Fin m, Y j ≠ .target)
    (hsucc_col_c : ∀ {k : Fin m}, X k = .target → ∃ hk1 : k.val + 1 < m, X ⟨k.val + 1, hk1⟩ = .col c)
    (hc_in_A : ∀ v : PairPos m m, pairAt X Y v = .col c →
      ∃ (i : Nat) (hi : i < m), v = .inl ⟨i, hi⟩ ∧ 0 < i ∧ X ⟨i - 1, by omega⟩ = .target)
    (hb : Blocks X Y col) :
    col = c ∨ X ⟨m - 1, by omega⟩ = .col col ∨ Y ⟨m - 1, by omega⟩ = .col col := by
  by_cases hce : col = c
  · exact Or.inl hce
  · refine Or.inr ?_
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · rcases hbX.2.2.2 with ⟨j, hj, ⟨hst, hcol_j⟩ | ⟨hcol_j, hst⟩⟩
      · rcases hsucc_col_c hst with ⟨hj1, hj_col⟩
        have hjs_ge : m ≤ j + s + 1 := by
          apply Classical.byContradiction; intro hlt0
          have hrel := (hbX.2.2.1 (j + 1) (by omega)).2.2
          rw [hj_col] at hrel
          have hXjs1_c : X ⟨j + 1 + s, by omega⟩ = .col c := by
            rcases hrel with heq | ⟨hst', _⟩ | ⟨hc', _⟩
            · exact heq.symm
            · exact absurd hst' MaskedSym.col_ne_target
            · exact absurd (MaskedSym.col_inj hc'.symm) hce
          rcases hc_in_A (.inl ⟨j + 1 + s, by omega⟩) hXjs1_c with ⟨i', hi', heq_i, _, hst'⟩
          have hiv : j + 1 + s = i' := congrArg Fin.val (Sum.inl.inj heq_i)
          have hidx_js : (⟨i' - 1, by omega⟩ : Fin m) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
          rw [hidx_js, hcol_j] at hst'
          exact MaskedSym.col_ne_target hst'
        left
        have hidx_end : (⟨m - 1, by omega⟩ : Fin m) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_end]; exact hcol_j
      · exfalso
        rcases hsucc_col_c hst with ⟨hjs1, hjs_col⟩
        have hjs1' : j + s + 1 < m := by dsimp at hjs1; exact hjs1
        have hrel := (hbX.2.2.1 (j + 1) (by omega)).2.2
        have hidx : (⟨j + 1 + s, by omega⟩ : Fin m) = ⟨j + s + 1, hjs1'⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hjs_col] at hrel
        have hXj1_c : X ⟨j + 1, by omega⟩ = .col c := by
          rcases hrel with heq | ⟨_, hc'⟩ | ⟨_, hst'⟩
          · exact heq
          · exact absurd (MaskedSym.col_inj hc'.symm) hce
          · exact absurd hst' MaskedSym.col_ne_target
        rcases hc_in_A (.inl ⟨j + 1, by omega⟩) hXj1_c with ⟨i', hi', heq_i, _, hst'⟩
        have hiv : j + 1 = i' := congrArg Fin.val (Sum.inl.inj heq_i)
        have hidx_j : (⟨i' - 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_j, hcol_j] at hst'
        exact MaskedSym.col_ne_target hst'
    · rcases selfBlocks_exists_star hbY with ⟨j, hj⟩
      exact absurd hj (hnoY j)
    · rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hcol_y⟩ | ⟨_, hst⟩⟩
      · rcases hsucc_col_c hst with ⟨hx1, hx_col⟩
        have hy_ge : m ≤ y + 1 := by
          apply Classical.byContradiction; intro hlt0
          have hpr := (hbC.1 (x + 1) hx1 (y + 1) (by omega) (by omega)).2.2
          rw [hx_col] at hpr
          have hYy1_c : Y ⟨y + 1, by omega⟩ = .col c := by
            rcases hpr with heq | ⟨hst', _⟩ | ⟨hc', _⟩
            · exact heq.symm
            · exact absurd hst' MaskedSym.col_ne_target
            · exact absurd (MaskedSym.col_inj hc'.symm) hce
          rcases hc_in_A (.inr ⟨y + 1, by omega⟩) hYy1_c with ⟨_, _, heq, _, _⟩
          cases heq
        right
        have hidx_end : (⟨m - 1, by omega⟩ : Fin m) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_end]; exact hcol_y
      · exact absurd hst (hnoY ⟨y, hy⟩)

/-- **One-Sided Multi-Target `UVZ`-at-`i_max` Forcing**:
    under `S ⊆ X`, `i_min = d*`, `d* ≤ i_max ≤ m - d* - 3`, `TargetConn`, `ShellReach2`, and
    unreached `ColorConn`, four blocked colours force `CrossOverlap X Y (i_max + 1)`. -/
theorem one_sided_forces_cross_at_max_target {m q dstar i_max : Nat} {X Y : MaskedWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hd_le_im : dstar ≤ i_max) (him_hi : i_max ≤ m - dstar - 3)
    (hnoY : ∀ j : Fin m, Y j ≠ .target)
    (hXd : X ⟨dstar, by omega⟩ = .target)
    (hlt : ∀ i : Fin m, i.val < dstar → X i ≠ .target)
    (hXmax : X ⟨i_max, by omega⟩ = .target)
    (hgt : ∀ i : Fin m, i_max < i.val → X i ≠ .target)
    (hnq : ∀ u : PairPos m m, pairAt X Y u ≠ .hole)
    (hsconn : ∀ u v : PairPos m m, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {D : Distinct4 q}
    (hreach : ∀ u : PairPos m m, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, ¬ D.mem c →
      ∀ u : PairPos m m, pairAt X Y u = .col c → ∀ v : PairPos m m, pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb : Blocked4 X Y D) :
    CrossOverlap X Y ((i_max : Int) + 1) := by
  apply Classical.byContradiction
  intro hnofc
  have hsconn1 : ∀ a b : Fin m, X a = .target → X b = .target → TargetConn1 X a b :=
    fun a b ha hb => targetConn1_of_noY hnoY (hsconn (.inl a) (.inl b) ha hb)
  have hno_succ : ∀ (i : Nat) (hi : i < m), X ⟨i, hi⟩ = .target → ¬ SelfOverlap X (i + 1) := by
    by_cases hlt_im : dstar < i_max
    · exact targetConn1_no_xx_star_succ m X hd1 hm hlt_im him_hi hXd hlt hXmax hgt hsconn1
    · intro i hi hst hfm
      have hi_eq : i = dstar := Classical.byContradiction fun hne =>
        (by omega : i < dstar ∨ i_max < i).elim (hlt ⟨i, hi⟩ · hst) (hgt ⟨i, hi⟩ · hst)
      subst i
      exact hgt ⟨dstar + (dstar + 1), by omega⟩ (by dsimp; omega) ((hfm dstar (by omega)).symm.trans hst)
  let A (u : PairPos m m) : Prop :=
    ∃ (i : Nat) (hi : i < m), u = .inl ⟨i, hi⟩ ∧ 0 < i ∧ X ⟨i - 1, by omega⟩ = .target
  have hA_disj_shell : ∀ u, A u → ¬ (pairPosDist m m u ≤ dstar) := by
    rintro u ⟨i, hi, rfl, hi0, hst⟩ hle
    have hge_d : dstar ≤ i - 1 := Classical.byContradiction fun hlt0 => hlt ⟨i - 1, by omega⟩ (by dsimp; omega) hst
    have hle_im : i - 1 ≤ i_max := Classical.byContradiction fun hgt0 => hgt ⟨i - 1, by omega⟩ (by dsimp; omega) hst
    dsimp [pairPosDist, posDist] at hle; omega
  have hA_closed : ∀ {u v : PairPos m m}, A u → OverlapEdge X Y u v → A v :=
    fun hu he => target_succ_set_closed hm hd_le_im him_hi hnoY hXd hlt hXmax hgt hno_succ hnofc hu he
  have hA_unreach : ∀ u, A u → ¬ ShellReach2 X Y dstar u := by
    intro u hu hr
    induction hr with
    | shell _ _ hle => exact hA_disj_shell _ hu hle
    | step a _ _ he _ ih => exact ih (hA_closed hu (OverlapEdge.symm he))
  let u_im : PairPos m m := .inl ⟨i_max + 1, by omega⟩
  have hu_im_A : A u_im := ⟨i_max + 1, by omega, rfl, by omega, hXmax⟩
  have hnr : ¬ ShellReach2 X Y dstar u_im := hA_unreach u_im hu_im_A
  cases hc_im : X ⟨i_max + 1, by omega⟩ with
  | target => exact absurd hc_im (hgt ⟨i_max + 1, by omega⟩ (by dsimp; omega))
  | hole => exact absurd hc_im (hnq u_im)
  | col c =>
    have hnc : ¬ D.mem c := fun hm =>
      hnr (hreach u_im (by change D.symMem (X _); rw [hc_im]; exact Distinct4.symMem_col_iff.mpr hm))
    have hc_in_A : ∀ v : PairPos m m, pairAt X Y v = .col c → A v := by
      intro v hv
      have hcc := hcolconn c hnc u_im hc_im v hv
      clear hv
      induction hcc with
      | refl _ => exact hu_im_A
      | @step _ a b hedge _ ih => exact hA_closed ih hedge
    have hsucc_col_c : ∀ {k : Fin m}, X k = .target → ∃ hk1 : k.val + 1 < m, X ⟨k.val + 1, hk1⟩ = .col c :=
      fun {k} hk => target_succ_col_propagate (by omega) (by omega) hgt hc_im (hsconn1 ⟨i_max, by omega⟩ k hXmax hk)
    rcases pigeonhole_four_1_1_2 D
        (P₀ := fun a => a = c)
        (P₁ := fun a => X ⟨m - 1, by omega⟩ = .col a)
        (P₂ := fun a => Y ⟨m - 1, by omega⟩ = .col a)
        (fun a b ha hb => ha.trans hb.symm)
        (fun a b ha hb => MaskedSym.col_inj (ha.symm.trans hb))
        (fun a b d ha hb _ => Or.inl (MaskedSym.col_inj (ha.symm.trans hb)))
        (fun a ha => blocked_col_at_end_of_unreached_succ (by omega) hnoY hsucc_col_c hc_in_A (hb.blocks_of_mem ha)) with
      ⟨_, b, d, _, _, hbd, _, hb_P2, hd_P2⟩
    exact hbd (MaskedSym.col_inj (hb_P2.symm.trans hd_P2))

/-! ### Part 2: `OneSidedInv` and `X`-Only Border Contraction -/

/-- Structural invariant for an arbitrary-length single-target `UVZ` configuration
    (`S = {X[d*]}`, `L = mX - d* - 1 ≤ mY`, `CrossOverlap X Y (d* + 1)`). -/
structure OneSidedInv {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat)
    (D : Distinct4 q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 3 ≤ mX
  hmY : mX - dstar - 1 ≤ mY
  hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩
  hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole
  huvz : CrossOverlap X Y ((dstar : Int) + 1)
  hreach : ∀ u : PairPos mX mY, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u
  hunreach : ∀ c : Fin q, ¬ D.mem c →
    ∀ u : PairPos mX mY, pairAt X Y u = .col c → ¬ ShellReach2 X Y dstar u →
      ∀ v : PairPos mX mY, pairAt X Y v = .col c → ColorConn X Y c u v

/-- Excludes interior cross-overlaps between `-(mY - d*)` and `i_max + 1` when `Y` is target-free. -/
theorem single_star_cross_range {mX mY q dstar i_max : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {delta : Int}
    (hd_lt : dstar < mX) (him_lt : i_max < mX)
    (hd_le_Y : dstar ≤ mY) (him_le_Y : i_max - dstar ≤ mY)
    (hnoY : ∀ j : Fin mY, Y j ≠ .target)
    (hXd : X ⟨dstar, hd_lt⟩ = .target) (hXmax : X ⟨i_max, him_lt⟩ = .target)
    (hfc : CrossOverlap X Y delta) :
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

section XContract

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}

private theorem crossOverlap_X_proj_sub {p₀ : Nat} {delta : Int}
    (hp₀_lt : p₀ < mX) (hne0 : mX - p₀ = mY → delta ≠ (p₀ : Int))
    (hfm₀ : SelfOverlap X p₀) (hfc : CrossOverlap X Y delta) :
    CrossOverlap (fun u : Fin (mX - p₀) => X ⟨u.val, by omega⟩) Y (delta - (p₀ : Int)) := by
  constructor
  · intro hm_eq h0
    exact hne0 hm_eq (by omega)
  · intro x hx y hy hrel
    have heq1 := hfm₀ x (by omega)
    have heq2 := hfc.2 (x + p₀) (by omega) y hy (by omega)
    exact heq1.trans heq2

private theorem crossOverlap_X_restrict {p₀ : Nat} {delta : Int}
    (hp₀_lt : p₀ < mX) (hne0 : mX - p₀ = mY → delta ≠ 0)
    (hfc : CrossOverlap X Y delta) :
    CrossOverlap (fun u : Fin (mX - p₀) => X ⟨u.val, by omega⟩) Y delta := by
  constructor
  · exact hne0
  · intro x hx y hy hrel
    exact hfc.2 x (by omega) y hy hrel

private theorem X_gap_isolated {i_max p₀ : Nat}
    (hX_le_Y : mX ≤ mY)
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ mX - p₀)
    (hlt_im : dstar < i_max) (him_lt : i_max < mX)
    (hnoY : ∀ j : Fin mY, Y j ≠ .target)
    (hXd : X ⟨dstar, by omega⟩ = .target) (hXmax : X ⟨i_max, him_lt⟩ = .target)
    (_hp₀_pos : 0 < p₀) (_hp₀_le_im : p₀ ≤ i_max - dstar)
    (hmin : ∀ p, 0 < p → p < mX → SelfOverlap X p → p₀ ≤ p)
    (hno_gap : ∀ (s : Nat) (hs : s < mX), mX - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .target)
    (u : PairPos mX mY) (hu : ∃ (i : Nat) (hi : i < mX), u = .inl ⟨i, hi⟩ ∧ mX - p₀ ≤ i ∧ i < p₀) :
    ¬ (pairPosDist mX mY u ≤ dstar) ∧ (∀ v : PairPos mX mY, ¬ OverlapEdge X Y u v) ∧
      pairAt X Y u ≠ .target := by
  rcases hu with ⟨i, hi, rfl, hge, hlt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    dsimp [pairPosDist, posDist] at hle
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
        rcases single_star_cross_range (by omega) him_lt (by omega) (by omega) hnoY hXd hXmax hfc with hlo | hhi
        · have := jy.isLt; omega
        · omega
      · cases h1
  · exact hno_gap i hi hge hlt

private theorem isolated_gap_push_reach_unreach {mX' mY' : Nat}
    {X' : MaskedWord mX' q} {Y' : MaskedWord mY' q}
    {D : Distinct4 q}
    (Gap : PairPos mX mY → Prop)
    (π : PairPos mX mY → PairPos mX' mY') (ι : PairPos mX' mY' → PairPos mX mY)
    (hπ_ι : ∀ u, π (ι u) = u) (hι_not_gap : ∀ u, ¬ Gap (ι u))
    (hpair_π : ∀ u, ¬ Gap u → pairAt X' Y' (π u) = pairAt X Y u)
    (hnq' : ∀ u, pairAt X' Y' u ≠ .hole)
    (hgap_deg : ∀ u, Gap u → ∀ v, ¬ OverlapEdge X Y u v)
    (hedge_push : ∀ {a b}, ¬ Gap a → ¬ Gap b → OverlapEdge X Y a b →
      π a = π b ∨ OverlapEdge X' Y' (π a) (π b))
    (hshell_push : ∀ a, pairAt X Y a ≠ .hole → pairPosDist mX mY a ≤ dstar →
      ¬ Gap a → ShellReach2 X' Y' dstar (π a))
    (hreach : ∀ u, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u)
    (hunreach : ∀ c : Fin q, ¬ D.mem c →
      ∀ u, pairAt X Y u = .col c → ¬ ShellReach2 X Y dstar u →
        ∀ v, pairAt X Y v = .col c → ColorConn X Y c u v) :
    (∀ u, D.symMem (pairAt X' Y' u) → ShellReach2 X' Y' dstar u) ∧
    (∀ c : Fin q, ¬ D.mem c →
      ∀ u, pairAt X' Y' u = .col c → ¬ ShellReach2 X' Y' dstar u →
        ∀ v, pairAt X' Y' v = .col c → ColorConn X' Y' c u v) := by
  have hreach_push : ∀ u, ShellReach2 X Y dstar u → ¬ Gap u → ShellReach2 X' Y' dstar (π u) := by
    intro u hr
    induction hr with
    | shell a hnq_a hle => exact fun hna => hshell_push a hnq_a hle hna
    | step a b _ he _ ih =>
      intro hnb
      have hna : ¬ Gap a := fun hga => hgap_deg a hga b he
      rcases hedge_push hna hnb he with heq | he'
      · exact heq ▸ ih hna
      · exact ShellReach2.step _ _ (ih hna) he' (hnq' (π b))
  have hpair_ι : ∀ u, pairAt X Y (ι u) = pairAt X' Y' u := fun u => by
    rw [← hpair_π (ι u) (hι_not_gap u), hπ_ι]
  refine ⟨fun u hcol => ?_, fun c hnc u hu hnr v hv => ?_⟩
  · rw [← hpair_ι] at hcol
    simpa [hπ_ι] using hreach_push (ι u) (hreach (ι u) hcol) (hι_not_gap u)
  · have hu_orig : pairAt X Y (ι u) = .col c := by rw [hpair_ι]; exact hu
    have hv_orig : pairAt X Y (ι v) = .col c := by rw [hpair_ι]; exact hv
    have hnr_orig : ¬ ShellReach2 X Y dstar (ι u) := fun hr =>
      hnr (by simpa [hπ_ι] using hreach_push (ι u) hr (hι_not_gap u))
    have hcc := hunreach c hnc (ι u) hu_orig hnr_orig (ι v) hv_orig
    have hpush_cc : ∀ {a b}, ¬ Gap a → ColorConn X Y c a b →
        ¬ Gap b ∧ ColorConn X' Y' c (π a) (π b) := by
      intro a b hna hpath
      induction hpath with
      | refl ha => exact ⟨hna, ColorConn.refl (π a) (by rw [hpair_π _ hna]; exact ha)⟩
      | @step x y _ hedge hy ih =>
        rcases ih with ⟨hnx, hcc_x⟩
        have hny : ¬ Gap y := fun hgy => hgap_deg y hgy x hedge.symm
        have hy' : pairAt X' Y' (π y) = .col c := by rw [hpair_π _ hny]; exact hy
        rcases hedge_push hnx hny hedge with heq | he'
        · exact ⟨hny, heq ▸ hcc_x⟩
        · exact ⟨hny, ColorConn.step hcc_x he' hy'⟩
    simpa [hπ_ι] using (hpush_cc (hι_not_gap u) hcc).2

/-- Pushes any `OverlapEdge X Y a b` outside the `X`-border gap along the contraction map `π`. -/
private theorem one_sided_X_contract_edge_push {i_max p₀ : Nat}
    (hX_le_Y : mX ≤ mY) (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hlt_im : dstar < i_max) (him_hi : i_max ≤ mX - dstar - 3)
    (hnoY : ∀ j : Fin mY, Y j ≠ .target)
    (hXd : X ⟨dstar, by omega⟩ = .target) (hXmax : X ⟨i_max, by omega⟩ = .target)
    (hp₀_lt : p₀ < mX) (hfm₀ : SelfOverlap X p₀)
    (hmin : ∀ p, 0 < p → p < mX → SelfOverlap X p → p₀ ≤ p)
    (_hp₀_le_im : p₀ ≤ i_max - dstar)
    (π : PairPos mX mY → PairPos (mX - p₀) mY)
    (hπ_X_lt : ∀ (i : Fin mX) (hi : i.val < mX - p₀), π (.inl i) = .inl ⟨i.val, hi⟩)
    (hπ_X_ge : ∀ (i : Fin mX), mX - p₀ ≤ i.val → π (.inl i) = .inl ⟨i.val - p₀, by omega⟩)
    (hπ_Y : ∀ (j : Fin mY), π (.inr j) = .inr j)
    {a b : PairPos mX mY}
    (hna : ¬ ∃ (i : Nat) (hi : i < mX), a = .inl ⟨i, hi⟩ ∧ mX - p₀ ≤ i ∧ i < p₀)
    (hnb : ¬ ∃ (i : Nat) (hi : i < mX), b = .inl ⟨i, hi⟩ ∧ mX - p₀ ≤ i ∧ i < p₀)
    (he : OverlapEdge X Y a b) :
    let X' : MaskedWord (mX - p₀) q := fun u => X ⟨u.val, by omega⟩
    π a = π b ∨ OverlapEdge X' Y (π a) (π b) := by
  intro X'
  let GapX (u : PairPos mX mY) : Prop :=
    ∃ (i : Nat) (hi : i < mX), u = .inl ⟨i, hi⟩ ∧ mX - p₀ ≤ i ∧ i < p₀
  have hstep_X : ∀ {i₁ i₂ : Fin mX} {p : Nat}, 0 < p → SelfOverlap X p →
      i₁.val + p = i₂.val → ¬ GapX (.inl i₁) → ¬ GapX (.inl i₂) →
      π (.inl i₁) = π (.inl i₂) ∨ OverlapEdge X' Y (π (.inl i₁)) (π (.inl i₂)) := by
    intro i₁ i₂ p hp0 hfp hi12 hn1 hn2
    have hna' : i₁.val < mX - p₀ ∨ p₀ ≤ i₁.val := Classical.byContradiction fun h =>
      hn1 ⟨i₁.val, i₁.isLt, rfl, by omega, by omega⟩
    have hnb' : i₂.val < mX - p₀ ∨ p₀ ≤ i₂.val := Classical.byContradiction fun h =>
      hn2 ⟨i₂.val, i₂.isLt, rfl, by omega, by omega⟩
    rcases selfOverlap_contract_edge hp₀_lt hfm₀ hmin i₁.isLt i₂.isLt hp0 hfp hi12 hna' hnb' with
      ⟨h1', h2', heq | ⟨p', hp', hfm', hadd⟩⟩
    · left
      by_cases h1 : i₁.val < mX - p₀ <;> by_cases h2 : i₂.val < mX - p₀
      · rw [hπ_X_lt i₁ h1, hπ_X_lt i₂ h2]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
      · rw [hπ_X_lt i₁ h1, hπ_X_ge i₂ (by omega)]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
      · rw [hπ_X_ge i₁ (by omega), hπ_X_lt i₂ h2]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
      · rw [hπ_X_ge i₁ (by omega), hπ_X_ge i₂ (by omega)]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
    · right
      have hπ1 : ∃ h, π (.inl i₁) = .inl ⟨if i₁.val < mX - p₀ then i₁.val else i₁.val - p₀, h⟩ := by
        by_cases h1 : i₁.val < mX - p₀
        · exact ⟨by simp [h1], by simp [h1, hπ_X_lt i₁ h1]⟩
        · exact ⟨by simp [h1]; omega, by simp [h1, hπ_X_ge i₁ (by omega)]⟩
      have hπ2 : ∃ h, π (.inl i₂) = .inl ⟨if i₂.val < mX - p₀ then i₂.val else i₂.val - p₀, h⟩ := by
        by_cases h2 : i₂.val < mX - p₀
        · exact ⟨by simp [h2], by simp [h2, hπ_X_lt i₂ h2]⟩
        · exact ⟨by simp [h2]; omega, by simp [h2, hπ_X_ge i₂ (by omega)]⟩
      rcases hπ1 with ⟨_, hπ1⟩; rcases hπ2 with ⟨_, hπ2⟩
      exact Or.inl ⟨⟨_, h1'⟩, ⟨_, h2'⟩, p', hp', hfm', hadd.symm, Or.inl ⟨hπ1, hπ2⟩⟩
  rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
      ⟨ix, jy, delta, hfc, hrel, hpair⟩
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hstep_X hp0 hfm hi.symm hna hnb
    · rcases hstep_X hp0 hfm hi.symm hnb hna with heq | he'
      · exact Or.inl heq.symm
      · exact Or.inr (OverlapEdge.symm he')
  · right
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hπ_Y j₁, hπ_Y j₂]; exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [hπ_Y j₁, hπ_Y j₂]; exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inr ⟨rfl, rfl⟩⟩)
  · right
    have hcr := single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXmax hfc
    by_cases h1 : ix.val < mX - p₀
    · have hne0 : mX - p₀ = mY → delta ≠ 0 := fun _ => by rcases hcr with hlo | hhi <;> omega
      have hfc' := crossOverlap_X_restrict hp₀_lt hne0 hfc
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hπ_X_lt ix h1, hπ_Y jy]
        exact Or.inr (Or.inr ⟨⟨ix.val, h1⟩, jy, delta, hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hπ_X_lt ix h1, hπ_Y jy]
        exact Or.inr (Or.inr ⟨⟨ix.val, h1⟩, jy, delta, hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    · have hix_p : p₀ ≤ ix.val := Classical.byContradiction fun hlt0 => by
        rcases hpair with ⟨hpa, _⟩ | ⟨_, hpb⟩
        · exact hna (hpa ▸ ⟨ix.val, ix.isLt, rfl, by omega, by omega⟩)
        · exact hnb (hpb ▸ ⟨ix.val, ix.isLt, rfl, by omega, by omega⟩)
      have hne0 : mX - p₀ = mY → delta ≠ (p₀ : Int) := fun _ => by rcases hcr with hlo | hhi <;> omega
      have hfc' := crossOverlap_X_proj_sub hp₀_lt hne0 hfm₀ hfc
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hπ_X_ge ix (by omega), hπ_Y jy]
        exact Or.inr (Or.inr ⟨⟨ix.val - p₀, by omega⟩, jy, delta - (p₀ : Int), hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hπ_X_ge ix (by omega), hπ_Y jy]
        exact Or.inr (Or.inr ⟨⟨ix.val - p₀, by omega⟩, jy, delta - (p₀ : Int), hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)

/-- Structural properties preserved by one `X`-border contraction step. -/
private theorem one_sided_X_contract_basics {i_max p₀ : Nat}
    (hX_le_Y : mX ≤ mY) (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hlt_im : dstar < i_max) (him_hi : i_max ≤ mX - dstar - 3)
    (hnoY : ∀ j : Fin mY, Y j ≠ .target)
    (hXd : X ⟨dstar, by omega⟩ = .target) (hlt : ∀ i : Fin mX, i.val < dstar → X i ≠ .target)
    (hXmax : X ⟨i_max, by omega⟩ = .target) (hgt : ∀ i : Fin mX, i_max < i.val → X i ≠ .target)
    (hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole)
    (huvz : CrossOverlap X Y ((i_max : Int) + 1))
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hfm₀ : SelfOverlap X p₀)
    (hmin : ∀ p, 0 < p → p < mX → SelfOverlap X p → p₀ ≤ p)
    (_hp₀_le_im : p₀ ≤ i_max - dstar)
    (hno_gap : ∀ (s : Nat) (hs : s < mX), mX - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .target) :
    let mX' := mX - p₀
    let X' : MaskedWord mX' q := fun u => X ⟨u.val, by omega⟩
    let i_max' := i_max - p₀
    2 * dstar + 3 ≤ mX' ∧ mX' ≤ mY ∧ dstar ≤ i_max' ∧ i_max' ≤ mX' - dstar - 3 ∧
      X' ⟨dstar, by omega⟩ = .target ∧
      (∀ i : Fin mX', i.val < dstar → X' i ≠ .target) ∧
      X' ⟨i_max', by omega⟩ = .target ∧
      (∀ i : Fin mX', i_max' < i.val → X' i ≠ .target) ∧
      (∀ u : PairPos mX' mY, pairAt X' Y u ≠ .hole) ∧
      CrossOverlap X' Y ((i_max' : Int) + 1) ∧
      (∀ u v : PairPos mX' mY, pairAt X' Y u = .target → pairAt X' Y v = .target → TargetConn X' Y u v) := by
  intro mX' X' i_max'
  have hX'max : X' ⟨i_max', by omega⟩ = .target := by
    dsimp [X', i_max']
    have heq := hfm₀ (i_max - p₀) (by omega)
    have hidx : (⟨i_max - p₀ + p₀, by omega⟩ : Fin mX) = ⟨i_max, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hXmax] at heq; exact heq
  have hX'gt : ∀ i : Fin mX', i_max' < i.val → X' i ≠ .target := by
    intro i hi hst
    have hip : i.val + p₀ < mX := by dsimp [mX'] at *; omega
    have heq := hfm₀ i.val hip
    dsimp [X'] at hst; rw [hst] at heq
    exact hgt ⟨i.val + p₀, hip⟩ (by dsimp [i_max'] at *; omega) heq.symm
  have hnq' : ∀ u : PairPos mX' mY, pairAt X' Y u ≠ .hole := fun u => by
    cases u with
    | inl i => exact hnq (.inl ⟨i.val, by dsimp [mX'] at *; omega⟩)
    | inr j => exact hnq (.inr j)
  have huvz' : CrossOverlap X' Y ((i_max' : Int) + 1) := by
    have heq : ((i_max' : Int) + 1) = ((i_max : Int) + 1) - (p₀ : Int) := by dsimp [i_max']; omega
    rw [heq]
    exact crossOverlap_X_proj_sub hp₀_lt (fun _ => by omega) hfm₀ huvz
  have hsconn1 : ∀ a b : Fin mX, X a = .target → X b = .target → TargetConn1 X a b :=
    fun a b ha hb => targetConn1_of_noY hnoY (hsconn (.inl a) (.inl b) ha hb)
  have hsconn1' := targetConn1_contractX hp₀_pos hp₀_lt hfm₀ hmin hno_gap hsconn1
  have hsconn' : ∀ u v : PairPos mX' mY, pairAt X' Y u = .target → pairAt X' Y v = .target →
      TargetConn X' Y u v := fun u v hu hv => by
    cases u with
    | inr j => exact absurd hu (hnoY j)
    | inl a =>
      cases v with
      | inr j => exact absurd hv (hnoY j)
      | inl b => exact targetConn1_to_targetConn Y (hsconn1' a b hu hv)
  exact ⟨by dsimp [mX']; omega, by dsimp [mX']; omega, by dsimp [i_max']; omega, by dsimp [mX', i_max']; omega,
    hXd, fun i hi => hlt ⟨i.val, by omega⟩ hi, hX'max, hX'gt, hnq', huvz', hsconn'⟩

private theorem one_sided_X_contract_step {i_max p₀ : Nat}
    (hX_le_Y : mX ≤ mY)
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hlt_im : dstar < i_max) (him_hi : i_max ≤ mX - dstar - 3)
    (hnoY : ∀ j : Fin mY, Y j ≠ .target)
    (hXd : X ⟨dstar, by omega⟩ = .target) (hlt : ∀ i : Fin mX, i.val < dstar → X i ≠ .target)
    (hXmax : X ⟨i_max, by omega⟩ = .target) (hgt : ∀ i : Fin mX, i_max < i.val → X i ≠ .target)
    (hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole)
    (huvz : CrossOverlap X Y ((i_max : Int) + 1))
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < mX) (hfm₀ : SelfOverlap X p₀)
    (hmin : ∀ p, 0 < p → p < mX → SelfOverlap X p → p₀ ≤ p)
    (hp₀_ge : dstar + 1 ≤ p₀) (hp₀_le_im : p₀ ≤ i_max - dstar)
    (hno_gap : ∀ (s : Nat) (hs : s < mX), mX - p₀ ≤ s → s < p₀ → X ⟨s, hs⟩ ≠ .target)
    {D : Distinct4 q}
    (hreach : ∀ u : PairPos mX mY, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u)
    (hunreach : ∀ c : Fin q, ¬ D.mem c →
      ∀ u : PairPos mX mY, pairAt X Y u = .col c → ¬ ShellReach2 X Y dstar u →
        ∀ v : PairPos mX mY, pairAt X Y v = .col c → ColorConn X Y c u v)
    (hb : Blocked4 X Y D) :
    let mX' := mX - p₀
    let X' : MaskedWord mX' q := fun u => X ⟨u.val, by omega⟩
    let i_max' := i_max - p₀
    2 * dstar + 3 ≤ mX' ∧ mX' ≤ mY ∧ dstar ≤ i_max' ∧ i_max' ≤ mX' - dstar - 3 ∧
      X' ⟨dstar, by omega⟩ = .target ∧
      (∀ i : Fin mX', i.val < dstar → X' i ≠ .target) ∧
      X' ⟨i_max', by omega⟩ = .target ∧
      (∀ i : Fin mX', i_max' < i.val → X' i ≠ .target) ∧
      (∀ u : PairPos mX' mY, pairAt X' Y u ≠ .hole) ∧
      CrossOverlap X' Y ((i_max' : Int) + 1) ∧
      (∀ u v : PairPos mX' mY, pairAt X' Y u = .target → pairAt X' Y v = .target → TargetConn X' Y u v) ∧
      (∀ u : PairPos mX' mY, D.symMem (pairAt X' Y u) → ShellReach2 X' Y dstar u) ∧
      (∀ c : Fin q, ¬ D.mem c →
        ∀ u : PairPos mX' mY, pairAt X' Y u = .col c → ¬ ShellReach2 X' Y dstar u →
          ∀ v : PairPos mX' mY, pairAt X' Y v = .col c → ColorConn X' Y c u v) ∧
      Blocked4 X' Y D := by
  intro mX' X' i_max'
  rcases one_sided_X_contract_basics hX_le_Y hd1 hmX hlt_im him_hi hnoY hXd hlt hXmax hgt
      hnq huvz hsconn hp₀_pos hp₀_lt hfm₀ hmin hp₀_le_im hno_gap with
    ⟨hmX', hX'_le_Y, hd_le_im', him'_hi, hX'd, hX'lt, hX'max, hX'gt, hnq', huvz', hsconn'⟩
  let GapX (u : PairPos mX mY) : Prop :=
    ∃ (i : Nat) (hi : i < mX), u = .inl ⟨i, hi⟩ ∧ mX' ≤ i ∧ i < p₀
  let ι : PairPos mX' mY → PairPos mX mY := fun u =>
    match u with | .inl i => .inl ⟨i.val, by dsimp [mX'] at *; omega⟩ | .inr j => .inr j
  let π : PairPos mX mY → PairPos mX' mY := fun u =>
    match u with
    | .inl i => if hi : i.val < mX' then .inl ⟨i.val, hi⟩ else .inl ⟨i.val - p₀, by dsimp [mX']; omega⟩
    | .inr j => .inr j
  have hπ_ι : ∀ u' : PairPos mX' mY, π (ι u') = u' := fun u' => by
    cases u' with | inl i => dsimp [ι, π]; simp [i.isLt] | inr _ => rfl
  have hπ_X_lt : ∀ (i : Fin mX) (hi : i.val < mX'), π (.inl i) = .inl ⟨i.val, hi⟩ := fun i hi => by
    dsimp [π]; simp [hi]
  have hπ_X_ge : ∀ (i : Fin mX), mX' ≤ i.val →
      π (.inl i) = .inl ⟨i.val - p₀, by dsimp [mX']; omega⟩ := fun i hi => by
    have hnot : ¬ i.val < mX' := by omega
    dsimp [π]; simp [hnot]
  have hpair_π : ∀ u, ¬ GapX u → pairAt X' Y (π u) = pairAt X Y u := fun u hng => by
    cases u with
    | inr _ => rfl
    | inl i =>
      by_cases hi_lt : i.val < mX'
      · rw [hπ_X_lt i hi_lt]; rfl
      · have hxp : p₀ ≤ i.val := Classical.byContradiction fun hlt0 =>
          hng ⟨i.val, i.isLt, rfl, by omega, by omega⟩
        rw [hπ_X_ge i (by omega)]; dsimp [pairAt, X']
        have heq := hfm₀ (i.val - p₀) (by omega)
        have hidx : (⟨i.val - p₀ + p₀, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
        rwa [hidx] at heq
  have ⟨hreach', hunreach'⟩ := isolated_gap_push_reach_unreach GapX π ι hπ_ι
    (fun u ⟨i, _, heq, hge, _⟩ => by
      cases u with
      | inl x => have := congrArg Fin.val (Sum.inl.inj heq.symm); have := x.isLt; dsimp [mX'] at *; omega
      | inr _ => cases heq)
    hpair_π hnq'
    (fun u hgu v => (X_gap_isolated hX_le_Y hd1 hmX' hlt_im (by omega)
      hnoY hXd hXmax hp₀_pos hp₀_le_im hmin hno_gap u hgu).2.1 v)
    (fun hna hnb he => one_sided_X_contract_edge_push hX_le_Y hd1 hmX hlt_im him_hi hnoY
      hXd hXmax hp₀_lt hfm₀ hmin hp₀_le_im π hπ_X_lt hπ_X_ge (fun _ => rfl) hna hnb he)
    (fun a hnq_a hle hna => by
      cases a with
      | inr _ => exact ShellReach2.shell _ hnq_a hle
      | inl i =>
        by_cases h1 : i.val < mX'
        · rw [hπ_X_lt i h1]
          exact ShellReach2.shell _ (hnq (.inl i)) (by dsimp [pairPosDist, posDist, mX'] at hle ⊢; omega)
        · have hip : p₀ ≤ i.val := Classical.byContradiction fun hlt0 =>
            hna ⟨i.val, i.isLt, rfl, by omega, by omega⟩
          have hnq_pi : pairAt X' Y (π (.inl i)) ≠ .hole := by rw [hpair_π (.inl i) hna]; exact hnq_a
          rw [hπ_X_ge i (by omega)] at hnq_pi ⊢
          exact ShellReach2.shell _ hnq_pi (by dsimp [pairPosDist, posDist, mX'] at hle ⊢; omega))
    hreach hunreach
  have hmin_dist : HasMinTargetDist X Y dstar := by
    refine ⟨⟨.inl ⟨dstar, by omega⟩, hXd, by dsimp [pairPosDist, posDist]; omega⟩, fun v hv => ?_⟩
    cases v with
    | inr j => exact absurd hv (hnoY j)
    | inl i =>
      have h1 : dstar ≤ i.val := Classical.byContradiction fun h => hlt i (by omega) hv
      have h2 : i.val ≤ i_max := Classical.byContradiction fun h => hgt i (by omega) hv
      dsimp [pairPosDist, posDist]; omega
  have hblocks' : Blocked4 X' Y D :=
    hb.map fun c hc_mem hbc =>
      universal_blocks_transfer hmin_dist hnq' hsconn (Nat.le_refl mX') (by dsimp [mX']; omega)
        (fun _ _ => rfl)
        (fun k hk => by
          dsimp [X', mX']
          have heq := hfm₀ (mX - p₀ - 1 - k) (by omega)
          have hidx : (⟨mX - p₀ - 1 - k + p₀, by omega⟩ : Fin mX) = ⟨mX - 1 - k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at heq)
        hX'_le_Y hX'_le_Y (fun _ _ => rfl) (fun _ _ => rfl)
        ⟨.inl ⟨dstar, by omega⟩, .inl ⟨i_max, by omega⟩, hXd, hXmax,
          by dsimp [leftSpan, rightSpan, mX']; omega⟩
        (fun u hu => hreach u (by rw [hu]; exact Distinct4.symMem_col_iff.mpr hc_mem)) hbc
  exact ⟨hmX', hX'_le_Y, hd_le_im', him'_hi, hX'd, hX'lt, hX'max, hX'gt, hnq', huvz',
    hsconn', hreach', hunreach', hblocks'⟩

end XContract

/-- Repeatedly contracts `X` by its least self-overlap period to reach a single-target `OneSidedInv`. -/
theorem one_sided_X_contract_to_single_star :
    ∀ (mX : Nat) {mY q dstar i_max : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q),
      (hX_le_Y : mX ≤ mY) → (hd1 : 1 ≤ dstar) → (hmX : 2 * dstar + 3 ≤ mX) →
      (hd_le_im : dstar ≤ i_max) → (him_hi : i_max ≤ mX - dstar - 3) →
      (∀ j : Fin mY, Y j ≠ .target) →
      X ⟨dstar, by omega⟩ = .target →
      (∀ i : Fin mX, i.val < dstar → X i ≠ .target) →
      X ⟨i_max, by omega⟩ = .target →
      (∀ i : Fin mX, i_max < i.val → X i ≠ .target) →
      (∀ u : PairPos mX mY, pairAt X Y u ≠ .hole) →
      CrossOverlap X Y ((i_max : Int) + 1) →
      (∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v) →
      ∀ {D : Distinct4 q},
        (∀ u : PairPos mX mY, D.symMem (pairAt X Y u) → ShellReach2 X Y dstar u) →
        (∀ c : Fin q, ¬ D.mem c →
          ∀ u : PairPos mX mY, pairAt X Y u = .col c → ¬ ShellReach2 X Y dstar u →
            ∀ v : PairPos mX mY, pairAt X Y v = .col c → ColorConn X Y c u v) →
        Blocked4 X Y D →
        ∃ (mX' : Nat) (X' : MaskedWord mX' q),
          OneSidedInv X' Y dstar D ∧ Blocked4 X' Y D := by
  intro mX
  induction mX using Nat.strongRecOn with
  | ind mX ih =>
    intro mY q dstar i_max X Y hX_le_Y hd1 hmX hd_le_im him_hi hnoY hXd hlt hXmax hgt
      hnq huvz hsconn D hreach hunreach hb
    by_cases him_eq : i_max = dstar
    · subst i_max
      have hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩ := by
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
      exact ⟨mX, X, ⟨hd1, hmX, by omega, hstar, hnq, huvz, hreach, hunreach⟩, hb⟩
    · have hlt_im : dstar < i_max := by omega
      have hsconn1 : ∀ a b : Fin mX, X a = .target → X b = .target → TargetConn1 X a b :=
        fun a b ha hb => targetConn1_of_noY hnoY (hsconn (.inl a) (.inl b) ha hb)
      rcases targetConn1_min_period_data hlt_im (by omega) hXd hlt hXmax hgt hsconn1 with
        ⟨p₀, hp0_pos, hp0_lt, hfm₀, hmin, hp₀_ge, hp₀_le_im, hno_gap⟩
      rcases one_sided_X_contract_step hX_le_Y hd1 hmX hlt_im him_hi hnoY hXd hlt hXmax hgt
          hnq huvz hsconn hp0_pos hp0_lt hfm₀ hmin hp₀_ge hp₀_le_im hno_gap
          hreach hunreach hb with
        ⟨hmX', hX'_le_Y, hd_le_im', him'_hi, hX'd, hX'lt, hX'max, hX'gt, hnq', huvz',
         hsconn', hreach', hunreach', hb'⟩
      exact ih (mX - p₀) (by omega) (fun u => X ⟨u.val, by omega⟩) Y hX'_le_Y hd1 hmX'
        hd_le_im' him'_hi hnoY hX'd hX'lt hX'max hX'gt hnq' huvz' hsconn'
        hreach' hunreach' hb'

/-! ### Part 3: `Y`-Only Border Contraction (`Y_contract_to_min`) -/


section YContract

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}

private theorem crossOverlap_Y_proj_sub {pY : Nat} {delta : Int}
    (hpY_lt : pY < mY) (hne0 : mX = mY - pY → delta + (pY : Int) ≠ 0)
    (hfmY : SelfOverlap Y pY) (hfc : CrossOverlap X Y delta) :
    CrossOverlap X (fun w : Fin (mY - pY) => Y ⟨w.val, by omega⟩) (delta + (pY : Int)) := by
  constructor
  · exact hne0
  · intro x hx y hy hrel
    have heq1 := hfc.2 x hx (y + pY) (by omega) (by omega)
    have heq2 := hfmY y (by omega)
    exact heq1.trans heq2.symm

private theorem crossOverlap_Y_restrict {pY : Nat} {delta : Int}
    (hpY_lt : pY < mY) (hne0 : mX = mY - pY → delta ≠ 0)
    (hfc : CrossOverlap X Y delta) :
    CrossOverlap X (fun w : Fin (mY - pY) => Y ⟨w.val, by omega⟩) delta := by
  constructor
  · exact hne0
  · intro x hx y hy hrel
    exact hfc.2 x hx y (by omega) hrel

private theorem Y_gap_isolated {pY : Nat} {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D)
    (_hpY_pos : 0 < pY) (_hpY_le : pY ≤ mY - (mX - dstar - 1))
    (hmin : ∀ p, 0 < p → p < mY → SelfOverlap Y p → pY ≤ p)
    (u : PairPos mX mY) (hu : ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ mY - pY ≤ j ∧ j < pY) :
    ¬ (pairPosDist mX mY u ≤ dstar) ∧ (∀ v : PairPos mX mY, ¬ OverlapEdge X Y u v) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  have hmY := hinv.hmY
  rcases hu with ⟨j, hj, rfl, hge, hlt⟩
  refine ⟨?_, ?_⟩
  · intro hle
    dsimp [pairPosDist, posDist] at hle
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
        have hXd : X ⟨dstar, by omega⟩ = .target :=
          (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by
          have := (hinv.hstar (.inr w)).mp hw; cases this
        have hcr := single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc
        rcases hcr with hlo | hhi
        · have := ix.isLt; omega
        · have := ix.isLt; omega

/-- Pushes any `OverlapEdge X Y a b` outside the `Y`-border gap along the contraction map `π`. -/
private theorem Y_contract_edge_push {pY : Nat} {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D)
    (_hpY_le : pY ≤ mY - (mX - dstar - 1))
    (hfmY : SelfOverlap Y pY)
    (hmin : ∀ p, 0 < p → p < mY → SelfOverlap Y p → pY ≤ p)
    (hpY_lt : pY < mY)
    (π : PairPos mX mY → PairPos mX (mY - pY))
    (hπ_X : ∀ (i : Fin mX), π (.inl i) = .inl i)
    (hπ_Y_lt : ∀ (j : Fin mY) (hj : j.val < mY - pY), π (.inr j) = .inr ⟨j.val, hj⟩)
    (hπ_Y_hi : ∀ (j : Fin mY), mY - pY ≤ j.val → π (.inr j) = .inr ⟨j.val - pY, by have := j.isLt; omega⟩)
    {a b : PairPos mX mY}
    (hna : ¬ ∃ (j : Nat) (hj : j < mY), a = .inr ⟨j, hj⟩ ∧ mY - pY ≤ j ∧ j < pY)
    (hnb : ¬ ∃ (j : Nat) (hj : j < mY), b = .inr ⟨j, hj⟩ ∧ mY - pY ≤ j ∧ j < pY)
    (he : OverlapEdge X Y a b) :
    let Y' : MaskedWord (mY - pY) q := fun w => Y ⟨w.val, by omega⟩
    π a = π b ∨ OverlapEdge X Y' (π a) (π b) := by
  intro Y'
  have hd1 := hinv.hd1; have hmX := hinv.hmX; have hmY := hinv.hmY
  have hpY_lt : pY < mY := by omega
  have hXd : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
  have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by cases (hinv.hstar (.inr w)).mp hw
  let GapY (u : PairPos mX mY) : Prop :=
    ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ mY - pY ≤ j ∧ j < pY
  have hstep_Y : ∀ {j₁ j₂ : Fin mY} {p : Nat}, 0 < p → SelfOverlap Y p →
      j₁.val + p = j₂.val → ¬ GapY (.inr j₁) → ¬ GapY (.inr j₂) →
      π (.inr j₁) = π (.inr j₂) ∨ OverlapEdge X Y' (π (.inr j₁)) (π (.inr j₂)) := by
    intro j₁ j₂ p hp0 hfp hj12 hn1 hn2
    have hna' : j₁.val < mY - pY ∨ pY ≤ j₁.val := Classical.byContradiction fun h =>
      hn1 ⟨j₁.val, j₁.isLt, rfl, by omega, by omega⟩
    have hnb' : j₂.val < mY - pY ∨ pY ≤ j₂.val := Classical.byContradiction fun h =>
      hn2 ⟨j₂.val, j₂.isLt, rfl, by omega, by omega⟩
    rcases selfOverlap_contract_edge hpY_lt hfmY hmin j₁.isLt j₂.isLt hp0 hfp hj12 hna' hnb' with
      ⟨h1', h2', heq | ⟨p', hp', hfm', hadd⟩⟩
    · left
      by_cases h1 : j₁.val < mY - pY <;> by_cases h2 : j₂.val < mY - pY
      · rw [hπ_Y_lt j₁ h1, hπ_Y_lt j₂ h2]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
      · rw [hπ_Y_lt j₁ h1, hπ_Y_hi j₂ (by omega)]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
      · rw [hπ_Y_hi j₁ (by omega), hπ_Y_lt j₂ h2]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
      · rw [hπ_Y_hi j₁ (by omega), hπ_Y_hi j₂ (by omega)]; congr 1; exact Fin.ext (by simp [h1, h2] at heq; exact heq)
    · right
      have hπ1 : ∃ h, π (.inr j₁) = .inr ⟨if j₁.val < mY - pY then j₁.val else j₁.val - pY, h⟩ := by
        by_cases h1 : j₁.val < mY - pY
        · exact ⟨by simp [h1], by simp [h1, hπ_Y_lt j₁ h1]⟩
        · exact ⟨by simp [h1]; omega, by simp [h1, hπ_Y_hi j₁ (by omega)]⟩
      have hπ2 : ∃ h, π (.inr j₂) = .inr ⟨if j₂.val < mY - pY then j₂.val else j₂.val - pY, h⟩ := by
        by_cases h2 : j₂.val < mY - pY
        · exact ⟨by simp [h2], by simp [h2, hπ_Y_lt j₂ h2]⟩
        · exact ⟨by simp [h2]; omega, by simp [h2, hπ_Y_hi j₂ (by omega)]⟩
      rcases hπ1 with ⟨_, hπ1⟩; rcases hπ2 with ⟨_, hπ2⟩
      exact Or.inr (Or.inl ⟨⟨_, h1'⟩, ⟨_, h2'⟩, p', hp', hfm', hadd.symm, Or.inl ⟨hπ1, hπ2⟩⟩)
  rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
      ⟨ix, jy, delta, hfc, hrel, hpair⟩
  · right
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hπ_X i₁, hπ_X i₂]; exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hπ_X i₁, hπ_X i₂]; exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hstep_Y hp0 hfm hj.symm hna hnb
    · rcases hstep_Y hp0 hfm hj.symm hnb hna with heq | he'
      · exact Or.inl heq.symm
      · exact Or.inr (OverlapEdge.symm he')
  · right
    have hcr := single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc
    by_cases h1 : jy.val < mY - pY
    · have hne0 : mX = mY - pY → delta ≠ 0 := fun _ => by rcases hcr with hlo | hhi <;> omega
      have hfc' := crossOverlap_Y_restrict hpY_lt hne0 hfc
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hπ_X ix, hπ_Y_lt jy h1]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val, h1⟩, delta, hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hπ_X ix, hπ_Y_lt jy h1]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val, h1⟩, delta, hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    · have hjy_p : pY ≤ jy.val := Classical.byContradiction fun hlt0 => by
        rcases hpair with ⟨_, hpa⟩ | ⟨hpb, _⟩
        · exact hnb (hpa ▸ ⟨jy.val, jy.isLt, rfl, by omega, by omega⟩)
        · exact hna (hpb ▸ ⟨jy.val, jy.isLt, rfl, by omega, by omega⟩)
      have hne0 : mX = mY - pY → delta + (pY : Int) ≠ 0 := fun _ => by rcases hcr with hlo | hhi <;> omega
      have hfc' := crossOverlap_Y_proj_sub hpY_lt hne0 hfmY hfc
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hπ_X ix, hπ_Y_hi jy (by omega)]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val - pY, by omega⟩, delta + (pY : Int), hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hπ_X ix, hπ_Y_hi jy (by omega)]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val - pY, by omega⟩, delta + (pY : Int), hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)

/-- Descends `Blocked4 X Y D` across one `Y`-border contraction step. -/
private theorem Y_contract_blocks_descend {pY : Nat} {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D)
    (_hpY_le : pY ≤ mY - (mX - dstar - 1))
    (hfmY : SelfOverlap Y pY)
    (hgap_unreach : ∀ u, (∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ mY - pY ≤ j ∧ j < pY) →
      ¬ ShellReach2 X Y dstar u)
    (hb : Blocked4 X Y D) :
    Blocked4 X (fun w : Fin (mY - pY) => Y ⟨w.val, by omega⟩) D := by
  let Y' : MaskedWord (mY - pY) q := fun w => Y ⟨w.val, by omega⟩
  have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by cases (hinv.hstar (.inr w)).mp hw
  exact hb.map fun c hc_mem hbc => by
    have hcol_reached : ∀ u : PairPos mX mY, pairAt X Y u = .col c → ShellReach2 X Y dstar u :=
      fun u hu => hinv.hreach u (by rw [hu]; exact Distinct4.symMem_col_iff.mpr hc_mem)
    rcases hbc with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · exact Or.inl ⟨s, hbX⟩
    · rcases selfBlocks_exists_star hbY with ⟨j, hj⟩
      exact absurd hj (hnoY j)
    · rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hycol⟩ | ⟨_, hyst⟩⟩
      · have hy_not_gap : y < mY - pY ∨ pY ≤ y := Classical.byContradiction fun hnot =>
          hgap_unreach (.inr ⟨y, hy⟩) ⟨y, hy, rfl, by omega, by omega⟩ (hcol_reached (.inr ⟨y, hy⟩) hycol)
        rcases hy_not_gap with hy_lo | hy_hi
        · exact Or.inr (Or.inr ⟨delta, fun k hk l hl hkl => hbC.1 k hk l (by omega) hkl,
            x, hx, y, hy_lo, hrel, Or.inl ⟨hxst, hycol⟩⟩)
        · refine Or.inr (Or.inr ⟨delta + (pY : Int), ?_, x, hx, y - pY, by omega, by omega, Or.inl ⟨hxst, ?_⟩⟩)
          · intro k hk l hl hkl
            have hrel' := hbC.1 k hk (l + pY) (by omega) (by omega)
            have heq0 := hfmY l (by omega)
            dsimp [Y']; rw [heq0]; exact hrel'
          · have heq0 := hfmY (y - pY) (by omega)
            have hidx : (⟨y - pY + pY, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hycol] at heq0; exact heq0
      · exact absurd hyst (hnoY ⟨y, hy⟩)

private theorem Y_contract_step {pY : Nat} {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D)
    (hpY_pos : 0 < pY) (hpY_le : pY ≤ mY - (mX - dstar - 1))
    (hfmY : SelfOverlap Y pY)
    (hmin : ∀ p, 0 < p → p < mY → SelfOverlap Y p → pY ≤ p)
    (hb : Blocked4 X Y D) :
    let mY' := mY - pY
    let Y' : MaskedWord mY' q := fun w => Y ⟨w.val, by omega⟩
    OneSidedInv X Y' dstar D ∧ Blocked4 X Y' D := by
  intro mY' Y'
  have hd1 := hinv.hd1; have hmX := hinv.hmX; have hmY := hinv.hmY
  have hpY_lt : pY < mY := by omega
  have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by cases (hinv.hstar (.inr w)).mp hw
  have hstar' : ∀ u : PairPos mX mY', pairAt X Y' u = .target ↔ u = .inl ⟨dstar, by omega⟩ := fun u => by
    cases u with
    | inl i => simpa [pairAt] using hinv.hstar (.inl i)
    | inr w => exact ⟨fun hw => absurd hw (hnoY ⟨w.val, by omega⟩), fun h => by cases h⟩
  have hnq' : ∀ u : PairPos mX mY', pairAt X Y' u ≠ .hole := fun u => by
    cases u with
    | inl i => exact hinv.hnq (.inl i)
    | inr w => exact hinv.hnq (.inr ⟨w.val, by omega⟩)
  have huvz' : CrossOverlap X Y' ((dstar : Int) + 1) :=
    crossOverlap_Y_restrict hpY_lt (fun _ => by omega) hinv.huvz
  let GapY (u : PairPos mX mY) : Prop :=
    ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ mY' ≤ j ∧ j < pY
  let ι : PairPos mX mY' → PairPos mX mY := fun u =>
    match u with | .inl i => .inl i | .inr j => .inr ⟨j.val, by dsimp [mY'] at *; omega⟩
  let π : PairPos mX mY → PairPos mX mY' := fun u =>
    match u with
    | .inl i => .inl i
    | .inr j => if hj : j.val < mY' then .inr ⟨j.val, hj⟩ else .inr ⟨j.val - pY, by dsimp [mY']; omega⟩
  have hπ_ι : ∀ u' : PairPos mX mY', π (ι u') = u' := fun u' => by
    cases u' with | inl _ => rfl | inr j => dsimp [ι, π]; simp [j.isLt]
  have hπ_Y_lt : ∀ (j : Fin mY) (hj : j.val < mY'), π (.inr j) = .inr ⟨j.val, hj⟩ := fun j hj => by
    dsimp [π]; simp [hj]
  have hπ_Y_hi : ∀ j : Fin mY, mY' ≤ j.val →
      π (.inr j) = .inr ⟨j.val - pY, by dsimp [mY']; omega⟩ := fun j hj => by
    have hnot : ¬ j.val < mY' := by omega
    dsimp [π]; simp [hnot]
  have hgap_unreach : ∀ u, GapY u → ¬ ShellReach2 X Y dstar u := fun u hu hr => by
    cases hr with
    | shell _ _ hle => exact (Y_gap_isolated hinv hpY_pos hpY_le hmin u hu).1 hle
    | step a _ _ he _ => exact (Y_gap_isolated hinv hpY_pos hpY_le hmin u hu).2 a (OverlapEdge.symm he)
  have hpair_π : ∀ u, ¬ GapY u → pairAt X Y' (π u) = pairAt X Y u := fun u hng => by
    cases u with
    | inl _ => rfl
    | inr j =>
      by_cases hj_lt : j.val < mY'
      · rw [hπ_Y_lt j hj_lt]; rfl
      · have hjp : pY ≤ j.val := Classical.byContradiction fun hlt0 =>
          hng ⟨j.val, j.isLt, rfl, by omega, by omega⟩
        rw [hπ_Y_hi j (by omega)]; dsimp [pairAt, Y']
        have heq := hfmY (j.val - pY) (by omega)
        have hidx : (⟨j.val - pY + pY, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
        rwa [hidx] at heq
  have ⟨hreach', hunreach'⟩ := isolated_gap_push_reach_unreach GapY π ι hπ_ι
    (fun u ⟨j, _, heq, hge, _⟩ => by
      cases u with
      | inl _ => cases heq
      | inr w => have := congrArg Fin.val (Sum.inr.inj heq.symm); have := w.isLt; dsimp [mY'] at *; omega)
    hpair_π hnq'
    (fun u hgu v => (Y_gap_isolated hinv hpY_pos hpY_le hmin u hgu).2 v)
    (fun hna hnb he => Y_contract_edge_push hinv hpY_le hfmY hmin hpY_lt π (fun _ => rfl) hπ_Y_lt hπ_Y_hi hna hnb he)
    (fun a hnq_a hle hna => by
      cases a with
      | inl _ => exact ShellReach2.shell _ hnq_a hle
      | inr j =>
        by_cases h1 : j.val < mY'
        · rw [hπ_Y_lt j h1]
          exact ShellReach2.shell (.inr ⟨j.val, h1⟩)
            (hinv.hnq (.inr ⟨j.val, by dsimp [mY'] at *; omega⟩))
            (by dsimp [pairPosDist, posDist, mY'] at hle ⊢; omega)
        · have hjp : pY ≤ j.val := Classical.byContradiction fun hlt0 =>
            hna ⟨j.val, j.isLt, rfl, by omega, by omega⟩
          have hnq_pi : pairAt X Y' (π (.inr j)) ≠ .hole := by rw [hpair_π (.inr j) hna]; exact hnq_a
          rw [hπ_Y_hi j (by omega)] at hnq_pi ⊢
          exact ShellReach2.shell _ hnq_pi (by dsimp [pairPosDist, posDist, mY'] at hle ⊢; omega))
    hinv.hreach hinv.hunreach
  exact ⟨⟨hd1, hmX, by dsimp [mY']; omega, hstar', hnq', huvz', hreach', hunreach'⟩,
    Y_contract_blocks_descend hinv hpY_le hfmY hgap_unreach hb⟩

end YContract

/-- Repeatedly contracts `Y` to minimal length `≥ mX - d* - 1` with no short self-overlap period. -/
theorem Y_contract_to_min :
    ∀ (mY : Nat) {mX q dstar : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q)
      {D : Distinct4 q},
      OneSidedInv X Y dstar D →
      Blocked4 X Y D →
      ∃ (mY' : Nat) (Y' : MaskedWord mY' q),
        OneSidedInv X Y' dstar D ∧
        (∀ p : Nat, 0 < p → p ≤ mY' - (mX - dstar - 1) → ¬ SelfOverlap Y' p) ∧
        Blocked4 X Y' D := by
  intro mY
  induction mY using Nat.strongRecOn with
  | ind mY ih =>
    intro mX q dstar X Y D hinv hb
    by_cases hper : ∃ p, 0 < p ∧ p ≤ mY - (mX - dstar - 1) ∧ SelfOverlap Y p
    · have hmX := hinv.hmX; have hmY := hinv.hmY
      rcases selfOverlap_V_min_exists (by rcases hper with ⟨p, h1, hle, hf⟩; exact ⟨p, h1, by omega, hf⟩) with
        ⟨pY, hpY_pos, hpY_lt, hfmY, hmin⟩
      have hpY_le : pY ≤ mY - (mX - dstar - 1) := by
        rcases hper with ⟨p, h1, hle, hf⟩; exact Nat.le_trans (hmin p h1 (by omega) hf) hle
      rcases Y_contract_step hinv hpY_pos hpY_le hfmY hmin hb with ⟨hinv', hb'⟩
      exact ih (mY - pY) (by omega) X _ hinv' hb'
    · exact ⟨mY, Y, hinv, fun p hp0 hple hfm => hper ⟨p, hp0, hple, hfm⟩, hb⟩

/-! ### Part 4: Reduction of State 1 (`mY > mX`, no `p ≤ mY - d* - 2`) to Equal Lengths -/

section LongYNoShortPeriod

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}

private theorem longY_noShortPeriod_gap_isolated {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D)
    (hmXY : mX < mY)
    (hno_per : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → ¬ SelfOverlap Y p)
    (u : PairPos mX mY) (hu : ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧
      mX - dstar - 1 ≤ j ∧ j ≤ mY - dstar - 2) :
    ¬ (pairPosDist mX mY u ≤ dstar) ∧ (∀ v : PairPos mX mY, ¬ OverlapEdge X Y u v) ∧
      ¬ ShellReach2 X Y dstar u ∧
      (∀ v : PairPos mX mY,
        (¬ ∃ (j' : Nat) (hj' : j' < mY), v = .inr ⟨j', hj'⟩ ∧
          mX - dstar - 1 ≤ j' ∧ j' ≤ mY - dstar - 2) →
        pairAt X Y u ≠ pairAt X Y v) := by
  have hd1 := hinv.hd1
  have hmX := hinv.hmX
  rcases hu with ⟨j, hj, rfl, hge, hle⟩
  have hsh : ¬ (pairPosDist mX mY (.inr ⟨j, hj⟩) ≤ dstar) := by
    intro hdis
    dsimp [pairPosDist, posDist] at hdis
    omega
  have hdeg : ∀ v : PairPos mX mY, ¬ OverlapEdge X Y (.inr ⟨j, hj⟩) v := by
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
        have hXd : X ⟨dstar, by omega⟩ = .target :=
          (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by
          have := (hinv.hstar (.inr w)).mp hw; cases this
        have hcr := single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc
        rcases hcr with hlo | hhi
        · have := ix.isLt; omega
        · have := ix.isLt; omega
  have hnr : ¬ ShellReach2 X Y dstar (.inr ⟨j, hj⟩) := by
    intro hr
    cases hr with
    | shell _ _ hdis => exact hsh hdis
    | step a _ _ he _ => exact hdeg a (OverlapEdge.symm he)
  refine ⟨hsh, hdeg, hnr, ?_⟩
  intro v hnv heq
  have hnq_u : pairAt X Y (.inr ⟨j, hj⟩) ≠ .hole := hinv.hnq (.inr ⟨j, hj⟩)
  have hnst_u : pairAt X Y (.inr ⟨j, hj⟩) ≠ .target := fun hst => by
    have := (hinv.hstar (.inr ⟨j, hj⟩)).mp hst; cases this
  cases hcol : pairAt X Y (.inr ⟨j, hj⟩) with
  | target => exact absurd hcol hnst_u
  | hole => exact absurd hcol hnq_u
  | col c =>
    by_cases hcm : D.mem c
    · exact hnr (hinv.hreach _ (by rw [hcol]; exact Distinct4.symMem_col_iff.mpr hcm))
    have hcc := hinv.hunreach c hcm (.inr ⟨j, hj⟩) hcol hnr v (heq.symm.trans hcol)
    have hcc_eq : ∀ w : PairPos mX mY, ColorConn X Y c (.inr ⟨j, hj⟩) w → w = .inr ⟨j, hj⟩ := by
      intro w hw
      induction hw with
      | refl _ => rfl
      | @step a b _ hedge _ ih =>
        rw [ih] at hedge
        exact absurd hedge (hdeg b)
    exact hnv ⟨j, hj, hcc_eq v hcc, hge, hle⟩

/-- Pushes any `OverlapEdge X Y a b` outside the isolated middle of `Y` to the equal-length pair `(X, Y')`. -/
private theorem longY_noShortPeriod_edge_push {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D) (hmXY : mX < mY)
    (hno_per : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → ¬ SelfOverlap Y p)
    (Y' : MaskedWord mX q)
    (hY'_lo : ∀ (k : Nat) (hk_lt : k < mX), k < mX - dstar - 1 → Y' ⟨k, hk_lt⟩ = Y ⟨k, by omega⟩)
    (hY'_hi : ∀ (k : Nat) (hk_lt : k < mX), ¬ k < mX - dstar - 1 → Y' ⟨k, hk_lt⟩ = Y ⟨k + (mY - mX), by omega⟩)
    (hmX_pos : 0 < mX)
    (π : PairPos mX mY → PairPos mX mX)
    (hπ_X : ∀ (i : Fin mX), π (.inl i) = .inl i)
    (hπ_Y_lo : ∀ (j : Fin mY) (hj : j.val < mX - dstar - 1), π (.inr j) = .inr ⟨j.val, by omega⟩)
    (hπ_Y_hi : ∀ (j : Fin mY), ¬ j.val < mX - dstar - 1 → π (.inr j) = .inr ⟨j.val - (mY - mX), by have := j.isLt; omega⟩)
    {a b : PairPos mX mY} (he : OverlapEdge X Y a b) :
    OverlapEdge X Y' (π a) (π b) := by
  have hd1 := hinv.hd1; have hmX := hinv.hmX
  have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by cases (hinv.hstar (.inr w)).mp hw
  let L := mX - dstar - 1
  rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
      ⟨ix, jy, delta, hfc, hrel, hpair⟩
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hπ_X i₁, hπ_X i₂]; exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hπ_X i₁, hπ_X i₂]; exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩
  · have hp_ge : mY - dstar - 1 ≤ p := Classical.byContradiction fun hlt => hno_per p hp0 (by omega) hfm
    have hj1_lo : j₁.val < L := by have := j₂.isLt; dsimp [L]; omega
    let p' := p - (mY - mX)
    have hfm' : SelfOverlap Y' p' := fun k hk => by
      have hk_lo : k < L := by dsimp [p', L] at *; omega
      have hk_hi : ¬ k + p' < L := by dsimp [p', L] at *; omega
      rw [hY'_lo k (by omega) hk_lo, hY'_hi (k + p') hk hk_hi]
      have heq := hfm k (by dsimp [p'] at *; omega)
      have hidx : (⟨k + p' + (mY - mX), by omega⟩ : Fin mY) = ⟨k + p, by omega⟩ :=
        Fin.ext (by dsimp [p']; omega)
      rwa [hidx]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hπ_Y_lo j₁ hj1_lo, hπ_Y_hi j₂ (by omega)]
      exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - (mY - mX), by omega⟩,
        p', by dsimp [p', L]; omega, hfm', by dsimp [p']; omega, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [hπ_Y_lo j₁ hj1_lo, hπ_Y_hi j₂ (by omega)]
      exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - (mY - mX), by omega⟩,
        p', by dsimp [p', L]; omega, hfm', by dsimp [p']; omega, Or.inr ⟨rfl, rfl⟩⟩)
  · have hXd : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rcases single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc with hlo | hhi
    · let delta' : Int := delta + ((mY - mX : Nat) : Int)
      have hfc' : CrossOverlap X Y' delta' := ⟨fun _ => by dsimp [delta']; omega, fun x hx y hy hkl => by
        rw [hY'_hi y hy (by dsimp [delta'] at *; omega)]
        exact hfc.2 x hx (y + (mY - mX)) (by omega) (by dsimp [delta'] at *; omega)⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hπ_X ix, hπ_Y_hi jy (by have := ix.isLt; omega)]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val - (mY - mX), by omega⟩, delta', hfc', by dsimp [delta']; omega, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hπ_X ix, hπ_Y_hi jy (by have := ix.isLt; omega)]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val - (mY - mX), by omega⟩, delta', hfc', by dsimp [delta']; omega, Or.inr ⟨rfl, rfl⟩⟩)
    · have hjy_lo : jy.val < L := by have := ix.isLt; dsimp [L]; omega
      have hfc' : CrossOverlap X Y' delta := ⟨fun _ => by omega, fun x hx y hy hkl => by
        rw [hY'_lo y hy (by omega)]
        exact hfc.2 x hx y (by omega) hkl⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hπ_X ix, hπ_Y_lo jy hjy_lo]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val, by omega⟩, delta, hfc', hrel, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hπ_X ix, hπ_Y_lo jy hjy_lo]
        exact Or.inr (Or.inr ⟨ix, ⟨jy.val, by omega⟩, delta, hfc', hrel, Or.inr ⟨rfl, rfl⟩⟩)

/-- Descends `Blocked4 X Y D` to the equal-length pair `(X, Y')` when `Y` has no short period. -/
private theorem longY_noShortPeriod_blocks_descend {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D) (hmXY : mX < mY)
    (hno_per : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → ¬ SelfOverlap Y p)
    (Y' : MaskedWord mX q)
    (hY'_hi : ∀ (k : Nat) (hk_lt : k < mX), ¬ k < mX - dstar - 1 → Y' ⟨k, hk_lt⟩ = Y ⟨k + (mY - mX), by omega⟩)
    (hb : Blocked4 X Y D) : Blocked4 X Y' D := by
  have hd1 := hinv.hd1; have hmX := hinv.hmX
  have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by cases (hinv.hstar (.inr w)).mp hw
  let L := mX - dstar - 1
  exact hb.map fun c hc_mem hbc => by
    have hcol_reached : ∀ u : PairPos mX mY, pairAt X Y u = .col c → ShellReach2 X Y dstar u :=
      fun u hu => hinv.hreach u (by rw [hu]; exact Distinct4.symMem_col_iff.mpr hc_mem)
    rcases hbc with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · exact Or.inl ⟨s, hbX⟩
    · rcases selfBlocks_exists_star hbY with ⟨j, hj⟩
      exact absurd hj (hnoY j)
    · rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hycol⟩ | ⟨_, hyst⟩⟩
      · have hxd : x = dstar := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨x, hx⟩)).mp hxst))
        have hy_not_lo : ¬ y < L := fun hyl => by
          let k_test := mX - 1 - y
          have hk_test : k_test < mX := by dsimp [k_test]; omega
          have hk_nst : X ⟨k_test, hk_test⟩ ≠ .target := fun hst => by
            have := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨k_test, hk_test⟩)).mp hst))
            dsimp at this; omega
          have hL_lt : L < mY := by dsimp [L]; omega
          have hrel_t := (hbC.1 k_test hk_test L hL_lt (by dsimp [k_test, L]; omega)).2.2
          have hne_pair := (longY_noShortPeriod_gap_isolated hinv hmXY hno_per (.inr ⟨L, hL_lt⟩)
            ⟨L, hL_lt, rfl, Nat.le_refl _, by dsimp [L]; omega⟩).2.2.2 (.inl ⟨k_test, hk_test⟩)
            (by rintro ⟨_, _, heq, _⟩; cases heq)
          rcases hrel_t with heq | ⟨hst, _⟩ | ⟨_, hst⟩
          · exact hne_pair heq.symm
          · exact hk_nst hst
          · exact hnoY ⟨L, hL_lt⟩ hst
        have hy_not_gap : ¬ y ≤ mY - dstar - 2 := fun hle =>
          (longY_noShortPeriod_gap_isolated hinv hmXY hno_per (.inr ⟨y, hy⟩)
            ⟨y, hy, rfl, by omega, hle⟩).2.2.1 (hcol_reached (.inr ⟨y, hy⟩) hycol)
        have hy_end : y = mY - 1 := Classical.byContradiction fun hne => by
          let l_test := mY - dstar - 2
          have hl_test : l_test < mY := by dsimp [l_test]; omega
          let k_test := mY - 2 - y
          have hk_test : k_test < mX := by dsimp [k_test]; omega
          have hk_nst : X ⟨k_test, hk_test⟩ ≠ .target := fun hst => by
            have := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨k_test, hk_test⟩)).mp hst))
            dsimp at this; omega
          have hrel_t := (hbC.1 k_test hk_test l_test hl_test (by dsimp [k_test, l_test]; omega)).2.2
          have hne_pair := (longY_noShortPeriod_gap_isolated hinv hmXY hno_per (.inr ⟨l_test, hl_test⟩)
            ⟨l_test, hl_test, rfl, by dsimp [l_test, L]; omega, Nat.le_refl _⟩).2.2.2
            (.inl ⟨k_test, hk_test⟩) (by rintro ⟨_, _, heq, _⟩; cases heq)
          rcases hrel_t with heq | ⟨hst, _⟩ | ⟨_, hst⟩
          · exact hne_pair heq.symm
          · exact hk_nst hst
          · exact hnoY ⟨l_test, hl_test⟩ hst
        let delta' : Int := ((dstar : Int) + 1) - (mX : Int)
        have hY'end : Y' ⟨mX - 1, by omega⟩ = .col c := by
          rw [hY'_hi (mX - 1) (by omega) (by omega)]
          have hidx : (⟨mX - 1 + (mY - mX), by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hycol
        refine Or.inr (Or.inr ⟨delta', fun k hk l hl hkl => ?_, x, hx, mX - 1, by omega, by dsimp [delta']; omega,
          Or.inl ⟨hxst, hY'end⟩⟩)
        rw [hY'_hi l hl (by dsimp [delta'] at *; omega)]
        exact hbC.1 k hk (l + (mY - mX)) (by omega) (by dsimp [delta'] at *; omega)
      · exact absurd hyst (hnoY ⟨y, hy⟩)

/-- Excises the isolated middle of a long `Y` without short self-overlap periods to reach equal length. -/
theorem longY_noShortPeriod_reduce_to_eqLen {D : Distinct4 q}
    (hinv : OneSidedInv X Y dstar D)
    (hmXY : mX < mY)
    (hno_per : ∀ p : Nat, 0 < p → p ≤ mY - dstar - 2 → ¬ SelfOverlap Y p)
    (hb : Blocked4 X Y D) :
    ∃ Y' : MaskedWord mX q,
      OneSidedInv X Y' dstar D ∧ Blocked4 X Y' D := by
  have hd1 := hinv.hd1; have hmX := hinv.hmX
  let L := mX - dstar - 1
  let Y' : MaskedWord mX q := fun k =>
    if hk : k.val < L then Y ⟨k.val, by omega⟩ else Y ⟨k.val + (mY - mX), by omega⟩
  have hY'_lo : ∀ (k : Nat) (hk_lt : k < mX), k < L → Y' ⟨k, hk_lt⟩ = Y ⟨k, by omega⟩ :=
    fun k hk_lt hk => by dsimp [Y']; simp [hk]
  have hY'_hi : ∀ (k : Nat) (hk_lt : k < mX), ¬ k < L →
      Y' ⟨k, hk_lt⟩ = Y ⟨k + (mY - mX), by omega⟩ := fun k hk_lt hk => by dsimp [Y']; simp [hk]
  have hnoY : ∀ w : Fin mY, Y w ≠ .target := fun w hw => by cases (hinv.hstar (.inr w)).mp hw
  have hstar' : ∀ u : PairPos mX mX, pairAt X Y' u = .target ↔ u = .inl ⟨dstar, by omega⟩ := fun u => by
    cases u with
    | inl i => simpa [pairAt] using hinv.hstar (.inl i)
    | inr w =>
      refine ⟨fun hw => ?_, fun h => by cases h⟩
      dsimp [pairAt] at hw
      by_cases h : w.val < L
      · rw [hY'_lo w.val w.isLt h] at hw; exact absurd hw (hnoY _)
      · rw [hY'_hi w.val w.isLt h] at hw; exact absurd hw (hnoY _)
  have hnq' : ∀ u : PairPos mX mX, pairAt X Y' u ≠ .hole := fun u => by
    cases u with
    | inl i => exact hinv.hnq (.inl i)
    | inr w =>
      dsimp [pairAt]; by_cases h : w.val < L
      · rw [hY'_lo w.val w.isLt h]; exact hinv.hnq (.inr _)
      · rw [hY'_hi w.val w.isLt h]; exact hinv.hnq (.inr _)
  have huvz' : CrossOverlap X Y' ((dstar : Int) + 1) :=
    ⟨fun _ => by omega, fun x hx y hy hrel => by
      rw [hY'_lo y hy (by dsimp [L]; omega)]; exact hinv.huvz.2 x hx y (by omega) hrel⟩
  let Gap1 (u : PairPos mX mY) : Prop :=
    ∃ (j : Nat) (hj : j < mY), u = .inr ⟨j, hj⟩ ∧ L ≤ j ∧ j ≤ mY - dstar - 2
  let ι : PairPos mX mX → PairPos mX mY := fun u =>
    match u with
    | .inl i => .inl i
    | .inr j => if hj : j.val < L then .inr ⟨j.val, by omega⟩ else .inr ⟨j.val + (mY - mX), by omega⟩
  let π : PairPos mX mY → PairPos mX mX := fun u =>
    match u with
    | .inl i => .inl i
    | .inr j => if hj : j.val < L then .inr ⟨j.val, by dsimp [L] at *; omega⟩
        else .inr ⟨j.val - (mY - mX), by omega⟩
  have hπ_Y_lo : ∀ (j : Fin mY) (hj : j.val < L), π (.inr j) = .inr ⟨j.val, by dsimp [L] at *; omega⟩ :=
    fun j hj => by dsimp [π]; simp [hj]
  have hπ_Y_hi : ∀ j : Fin mY, ¬ j.val < L → π (.inr j) = .inr ⟨j.val - (mY - mX), by omega⟩ :=
    fun j hj => by dsimp [π]; simp [hj]
  have hπ_ι : ∀ u' : PairPos mX mX, π (ι u') = u' := fun u' => by
    cases u' with
    | inl _ => rfl
    | inr j =>
      by_cases hj : j.val < L
      · have hι : ι (.inr j) = .inr ⟨j.val, by omega⟩ := by dsimp [ι]; simp [hj]
        rw [hι, hπ_Y_lo _ hj]
      · have hι : ι (.inr j) = .inr ⟨j.val + (mY - mX), by omega⟩ := by dsimp [ι]; simp [hj]
        rw [hι, hπ_Y_hi _ (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have hι_not_gap : ∀ u', ¬ Gap1 (ι u') := fun u' ⟨j, _, heq, hge, hle⟩ => by
    cases u' with
    | inl _ => cases heq
    | inr w =>
      by_cases hw : w.val < L
      · have hι : ι (.inr w) = .inr ⟨w.val, by omega⟩ := by dsimp [ι]; simp [hw]
        rw [hι] at heq; have := congrArg Fin.val (Sum.inr.inj heq.symm); dsimp [L] at *; omega
      · have hι : ι (.inr w) = .inr ⟨w.val + (mY - mX), by omega⟩ := by dsimp [ι]; simp [hw]
        rw [hι] at heq; have := congrArg Fin.val (Sum.inr.inj heq.symm); dsimp [L] at *; omega
  have hpair_π : ∀ u, ¬ Gap1 u → pairAt X Y' (π u) = pairAt X Y u := fun u hng => by
    cases u with
    | inl _ => rfl
    | inr j =>
      by_cases hj : j.val < L
      · rw [hπ_Y_lo j hj]; exact hY'_lo j.val (by dsimp [L] at *; omega) hj
      · have hj_hi : mY - dstar - 1 ≤ j.val := Classical.byContradiction fun hlt =>
          hng ⟨j.val, j.isLt, rfl, by omega, by omega⟩
        rw [hπ_Y_hi j hj]; dsimp [pairAt]
        rw [hY'_hi _ (by omega) (by dsimp [L]; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have ⟨hreach', hunreach'⟩ := isolated_gap_push_reach_unreach Gap1 π ι hπ_ι hι_not_gap
    hpair_π hnq'
    (fun u hgu v => (longY_noShortPeriod_gap_isolated hinv hmXY hno_per u hgu).2.1 v)
    (fun _ _ he => Or.inr (longY_noShortPeriod_edge_push hinv hmXY hno_per Y' hY'_lo hY'_hi (by omega)
      π (fun _ => rfl) hπ_Y_lo hπ_Y_hi he))
    (fun a hnq_a hle hna => by
      cases a with
      | inl _ => exact ShellReach2.shell _ hnq_a hle
      | inr j =>
        by_cases hj : j.val < L
        · rw [hπ_Y_lo j hj]
          exact ShellReach2.shell _ (by dsimp [pairAt]; rw [hY'_lo _ _ hj]; exact hnq_a)
            (by dsimp [pairPosDist, posDist, L] at hle ⊢; omega)
        · have hj_hi : mY - dstar - 1 ≤ j.val := Classical.byContradiction fun hlt0 =>
            hna ⟨j.val, j.isLt, rfl, by omega, by omega⟩
          have hnq_pi : pairAt X Y' (π (.inr j)) ≠ .hole := by rw [hpair_π (.inr j) hna]; exact hnq_a
          rw [hπ_Y_hi j hj] at hnq_pi ⊢
          exact ShellReach2.shell _ hnq_pi (by dsimp [pairPosDist, posDist] at hle ⊢; omega))
    hinv.hreach hinv.hunreach
  exact ⟨Y', ⟨hd1, hmX, by omega, hstar', hnq', huvz', hreach', hunreach'⟩,
    longY_noShortPeriod_blocks_descend hinv hmXY hno_per Y' hY'_hi hb⟩

end LongYNoShortPeriod

end WordOverlapProofs.Pair
