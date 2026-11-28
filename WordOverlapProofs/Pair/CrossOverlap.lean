/-
  Overlap and period constraints for general Two-Word Regime 2 (`|S| >= 2`, `XX + YY`):
    1. `blocks1_ge_dstar_add_one_of_two`: any two distinct colours blocked within one word
       require blocking shifts `≥ d* + 1`.
    2. `starConn_exists_star_cross`: when `S` intersects both `X` and `Y`, `StarConn` forces a
       cross-word full-match shift `S(delta)` aligning a `*` of `X` with a `*` of `Y`
       (hence of overlap width `crossWidth mX mY delta ≥ 2 * d* + 1`).
    3. `xx_yy_star_cross_short_at_most_one`: along any `*`-aligning cross-word full-match shift
       `S(delta)`, `XX` and `YY` cannot simultaneously block distinct colours at short shifts
       `≤ d*` (for arbitrary rectangular shapes `(mX, mY)`).
    4. `xx2_yy2_structural_constraints`: structural bounds forced whenever `XX` blocks
       two distinct colours `c₀ ≠ c₁` and `YY` blocks two distinct colours `c₂ ≠ c₃` under
       `HasMinStarDist2` and `StarConn`.

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.VisibilityBridge
import WordOverlapProofs.Pair.UniversalPush
import WordOverlapProofs.Pair.OneWord2HMin

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_co {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_co {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_co {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

/-! ### Single-Word Shift Lower Bounds and `StarConn` Crossing -/

/-- If `W` admits blocking self-shifts for two distinct colours `c₁ ≠ c₂` and every `*` lies
    at boundary distance `≥ d*`, then both blocking shifts are at least `d* + 1`. -/
theorem blocks1_ge_dstar_add_one_of_two {m q dstar s₁ s₂ : Nat} {W : PWord m q} {c₁ c₂ : Fin q}
    (hmin : ∀ u : Fin m, W u = .star → dstar ≤ slotDist m u)
    (h12 : c₁ ≠ c₂) (hb₁ : Blocks1 W c₁ s₁) (hb₂ : Blocks1 W c₂ s₂) :
    dstar + 1 ≤ s₁ ∧ dstar + 1 ≤ s₂ := by
  by_cases hlt₁ : s₁ < s₂
  · have hs1 := xx_push_lemma hb₁ hb₂ h12 hlt₁ hmin
    omega
  · by_cases hlt₂ : s₂ < s₁
    · have hs2 := xx_push_lemma hb₂ hb₁ h12.symm hlt₂ hmin
      omega
    · have heq : s₁ = s₂ := by omega
      subst heq
      exact absurd (blocks1_same_shift_eq_col hb₁ hb₂) h12

private theorem starConn_dst_star {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (hc : StarConn X Y u v) : pairAt X Y v = .star := by
  induction hc with
  | refl h => exact h
  | step _ _ h => exact h

/-- Whenever `S` touches both `X` and `Y`, `StarConn` forces a cross-word full-match shift
    `S(delta)` that aligns some `*` of `X` with some `*` of `Y`. -/
theorem starConn_exists_star_cross {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (hx : ∃ i : Fin mX, X i = .star) (hy : ∃ j : Fin mY, Y j = .star) :
    ∃ (delta : Int) (i : Fin mX) (j : Fin mY),
      FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
      X i = .star ∧ Y j = .star := by
  rcases hx with ⟨i₀, hi₀⟩
  rcases hy with ⟨j₀, hj₀⟩
  have hc := hsconn (.inl i₀) (.inr j₀) hi₀ hj₀
  have aux : ∀ {v : VSlot mX mY}, StarConn X Y (.inl i₀) v →
      (∃ j : Fin mY, v = .inr j) →
      ∃ (delta : Int) (i : Fin mX) (j : Fin mY),
        FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
        X i = .star ∧ Y j = .star := by
    intro v hsc
    induction hsc with
    | refl _ =>
      rintro ⟨j, hj⟩
      cases hj
    | @step b _ hsc_b hedge hwc ih =>
      rintro ⟨j, rfl⟩
      cases b with
      | inl i =>
        have hbi : X i = .star := starConn_dst_star hsc_b
        have hcj : Y j = .star := hwc
        rcases hedge with ⟨_, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
            ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
            ⟨i', j', delta, hfc, hrel, hpair⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · rcases hpair with ⟨hi, hj⟩ | ⟨h1, _⟩
          · have hii : i' = i := Sum.inl.inj hi.symm
            have hjj : j' = j := Sum.inr.inj hj.symm
            subst hii
            subst hjj
            exact ⟨delta, i', j', hfc, hrel, hbi, hcj⟩
          · cases h1
      | inr jb =>
        exact ih ⟨jb, rfl⟩
  exact aux hc ⟨j₀, rfl⟩

/-- Any cross-word shift aligning a `*` of `X` with a `*` of `Y` under `d*` has overlap
    width at least `2 * d* + 1`. -/
theorem crossWidth_ge_of_star_pair {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    {delta : Int} {i : Fin mX} {j : Fin mY}
    (hrel : (i.val : Int) - delta = (j.val : Int))
    (hXi : X i = .star) (hYj : Y j = .star) :
    2 * dstar + 1 ≤ crossWidth mX mY delta := by
  have hdi := hmin (.inl i) hXi
  have hdj := hmin (.inr j) hYj
  dsimp [vslotDist2, slotDist] at hdi hdj
  dsimp [crossWidth]
  omega

/-! ### Short-Period No-Go Along `*`-Aligning Cross-Shifts -/

/-- No partial word with a `*` and minimum `*`-boundary distance `d*` can have a positive
    full-match period `p ≤ d*`. -/
theorem fullMatch1_no_short_period_of_star {L q dstar p : Nat} {V : PWord L q}
    (hmin : ∀ k : Fin L, V k = .star → dstar ≤ slotDist L k)
    (hstar : ∃ k : Fin L, V k = .star)
    (hp0 : 0 < p) (hp_le : p ≤ dstar) (hfm : FullMatch1 V p) : False := by
  rcases hstar with ⟨k₀, hk₀⟩
  have hperiod : ∀ (k : Nat) (hk : k < L),
      V ⟨k, hk⟩ = V ⟨k % p, by
        have hlt := Nat.mod_lt k hp0
        have hdk := hmin k₀ hk₀
        dsimp [slotDist] at hdk
        omega⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hlt : k < p
      · have hmod : k % p = k := Nat.mod_eq_of_lt hlt
        have hidx : (⟨k % p, by
            have hlt' := Nat.mod_lt k hp0
            have hdk := hmin k₀ hk₀
            dsimp [slotDist] at hdk
            omega⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx]
      · have hstep := hfm (k - p) (by omega)
        have hidx1 : (⟨k - p + p, by omega⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hstep
        have hih := ih (k - p) (by omega) (by omega)
        have hmod_eq : (k - p) % p = k % p := by
          have h := Nat.add_mod_right (k - p) p
          have hadd : k - p + p = k := by omega
          rw [hadd] at h
          exact h.symm
        have hidx2 : (⟨(k - p) % p, by
            have hlt' := Nat.mod_lt (k - p) hp0
            have hdk := hmin k₀ hk₀
            dsimp [slotDist] at hdk
            omega⟩ : Fin L) =
            ⟨k % p, by
              have hlt' := Nat.mod_lt k hp0
              have hdk := hmin k₀ hk₀
              dsimp [slotDist] at hdk
              omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
        rw [hidx2] at hih
        exact hstep.symm.trans hih
  have hdk := hmin k₀ hk₀
  dsimp [slotDist] at hdk
  have hr_lt : k₀.val % p < L := by
    have := Nat.mod_lt k₀.val hp0
    omega
  have hr_st : V ⟨k₀.val % p, hr_lt⟩ = .star := by
    rw [← hperiod k₀.val k₀.isLt]
    exact hk₀
  have hrm := hmin ⟨k₀.val % p, hr_lt⟩ hr_st
  have hlt := Nat.mod_lt k₀.val hp0
  dsimp [slotDist] at hrm
  omega

private theorem blocks1_restrict_short {m L q dstar s : Nat}
    {W : PWord m q} {V : PWord L q} (off : Nat) (hoff : off + L ≤ m)
    (hagree : ∀ k : Fin L, V k = W ⟨off + k.val, by omega⟩)
    (hminV : ∀ k : Fin L, V k = .star → dstar ≤ slotDist L k)
    (hstarV : ∃ k : Fin L, V k = .star)
    {c : Fin q} (hs_le : s ≤ dstar) (hb : Blocks1 W c s) :
    Blocks1 V c s := by
  have hL : 2 * dstar + 1 ≤ L := by
    rcases hstarV with ⟨k₀, hk₀⟩
    have hdk := hminV k₀ hk₀
    dsimp [slotDist] at hdk
    omega
  refine ⟨hb.1, by omega, ?_, ?_⟩
  · intro u hu
    have hu' : (off + u) + s < m := by omega
    have hrel := hb.2.2.1 (off + u) hu'
    have hv1 : V ⟨u, by omega⟩ = W ⟨off + u, by omega⟩ := hagree ⟨u, by omega⟩
    have hv2 : V ⟨u + s, hu⟩ = W ⟨off + u + s, hu'⟩ := by
      have h1 := hagree ⟨u + s, hu⟩
      have hidx : (⟨off + (u + s), by omega⟩ : Fin m) = ⟨off + u + s, hu'⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      exact h1
    rw [hv1, hv2]
    exact hrel
  · apply Classical.byContradiction
    intro hno_wit
    have hfm : FullMatch1 V s := by
      intro u hu
      have hu' : (off + u) + s < m := by omega
      have hrel := hb.2.2.1 (off + u) hu'
      have hv1 : V ⟨u, by omega⟩ = W ⟨off + u, by omega⟩ := hagree ⟨u, by omega⟩
      have hv2 : V ⟨u + s, hu⟩ = W ⟨off + u + s, hu'⟩ := by
        have h1 := hagree ⟨u + s, hu⟩
        have hidx : (⟨off + (u + s), by omega⟩ : Fin m) = ⟨off + u + s, hu'⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1
      rw [hv1, hv2]
      rcases hrel.2.2 with heq | hsc | hcs
      · exact heq
      · exfalso
        apply hno_wit
        refine ⟨u, hu, Or.inl ?_⟩
        rw [hv1, hv2]
        exact hsc
      · exfalso
        apply hno_wit
        refine ⟨u, hu, Or.inr ?_⟩
        rw [hv1, hv2]
        exact hcs
    exact fullMatch1_no_short_period_of_star hminV hstarV hb.1 hs_le hfm

private theorem xx_yy_star_cross_short_aux {mX mY q dstar t r : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    {delta : Int} (hdelta : 0 ≤ delta) (hfc : FullMatchCross X Y delta)
    {i : Fin mX} {j : Fin mY} (hrel : (i.val : Int) - delta = (j.val : Int))
    (hXi : X i = .star) (hYj : Y j = .star)
    {c₁ c₂ : Fin q} (h12 : c₁ ≠ c₂)
    (ht : t ≤ dstar) (hr : r ≤ dstar)
    (hbX : Blocks1 X c₁ t) (hbY : Blocks1 Y c₂ r) : False := by
  let x₀ : Nat := delta.toNat
  let L : Nat := crossWidth mX mY delta
  have hcw : L = min (mX - x₀) mY := by
    dsimp [L, crossWidth, x₀]
    omega
  have hwidth : 2 * dstar + 1 ≤ L :=
    crossWidth_ge_of_star_pair hmin hrel hXi hYj
  have hLx : x₀ + L ≤ mX := by omega
  have hLy : 0 + L ≤ mY := by omega
  let V : PWord L q := fun k => Y ⟨k.val, by omega⟩
  have hagreeY : ∀ k : Fin L, V k = Y ⟨0 + k.val, by omega⟩ := fun k => by
    dsimp [V]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hagreeX : ∀ k : Fin L, V k = X ⟨x₀ + k.val, by omega⟩ := fun k => by
    dsimp [V]
    exact (hfc.2 (x₀ + k.val) (by omega) k.val (by omega) (by dsimp [x₀]; omega)).symm
  have hminV : ∀ k : Fin L, V k = .star → dstar ≤ slotDist L k := by
    intro k hk
    have hYk : Y ⟨k.val, by omega⟩ = .star := hk
    have hXk : X ⟨x₀ + k.val, by omega⟩ = .star := by
      rw [← hagreeX k]
      exact hk
    have hdy := hmin (.inr ⟨k.val, by omega⟩) hYk
    have hdx := hmin (.inl ⟨x₀ + k.val, by omega⟩) hXk
    dsimp [vslotDist2, slotDist] at hdy hdx ⊢
    omega
  have hj_lt : j.val < L := by
    have hdi := hmin (.inl i) hXi
    have hdj := hmin (.inr j) hYj
    dsimp [vslotDist2, slotDist] at hdi hdj
    omega
  have hstarV : ∃ k : Fin L, V k = .star := ⟨⟨j.val, hj_lt⟩, hYj⟩
  have hbV₁ : Blocks1 V c₁ t :=
    blocks1_restrict_short x₀ hLx hagreeX hminV hstarV ht hbX
  have hbV₂ : Blocks1 V c₂ r :=
    blocks1_restrict_short 0 hLy hagreeY hminV hstarV hr hbY
  by_cases hlt₁ : t < r
  · have hpush := xx_push_lemma hbV₁ hbV₂ h12 hlt₁ hminV
    omega
  · by_cases hlt₂ : r < t
    · have hpush := xx_push_lemma hbV₂ hbV₁ h12.symm hlt₂ hminV
      omega
    · have heq : t = r := by omega
      subst heq
      exact absurd (blocks1_same_shift_eq_col hbV₁ hbV₂) h12

/-- Along any cross-word full-match shift `S(delta)` aligning a `*` of `X` with a `*` of `Y`,
    `XX` and `YY` cannot simultaneously block distinct colours at short shifts `t, r ≤ d*`. -/
theorem xx_yy_star_cross_short_at_most_one {mX mY q dstar t r : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    {delta : Int} (hfc : FullMatchCross X Y delta)
    {i : Fin mX} {j : Fin mY} (hrel : (i.val : Int) - delta = (j.val : Int))
    (hXi : X i = .star) (hYj : Y j = .star)
    {c₁ c₂ : Fin q} (h12 : c₁ ≠ c₂)
    (ht : t ≤ dstar) (hr : r ≤ dstar)
    (hbX : Blocks1 X c₁ t) (hbY : Blocks1 Y c₂ r) : False := by
  by_cases hdelta : 0 ≤ delta
  · exact xx_yy_star_cross_short_aux hmin hdelta hfc hrel hXi hYj h12 ht hr hbX hbY
  · have hfc_sw : FullMatchCross Y X (-delta) :=
      ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
       fun y hy x hx hrel' => (hfc.2 x hx y hy (by omega)).symm⟩
    have hmin_sw : ∀ u : VSlot mY mX, pairAt Y X u = .star → dstar ≤ vslotDist2 mY mX u := by
      intro u hu
      cases u with
      | inl j => exact hmin (.inr j) hu
      | inr i => exact hmin (.inl i) hu
    exact xx_yy_star_cross_short_aux hmin_sw (by omega) hfc_sw (by omega) hYj hXi h12.symm
      hr ht hbY hbX

/-- Combining `StarConn` with `xx_yy_star_cross_short_at_most_one`: if `S` touches both `X`
    and `Y`, `XX` and `YY` cannot block distinct colours at short shifts `≤ d*`. -/
theorem xx_yy_starConn_short_at_most_one {mX mY q dstar t r : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmin : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c₁ c₂ : Fin q} (h12 : c₁ ≠ c₂)
    (ht : t ≤ dstar) (hr : r ≤ dstar)
    (hbX : Blocks1 X c₁ t) (hbY : Blocks1 Y c₂ r) : False := by
  rcases blocks1_exists_star hbX with ⟨i₀, hi₀⟩
  rcases blocks1_exists_star hbY with ⟨j₀, hj₀⟩
  rcases starConn_exists_star_cross hsconn ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ with
    ⟨delta, i, j, hfc, hrel, hXi, hYj⟩
  exact xx_yy_star_cross_short_at_most_one hmin hfc hrel hXi hYj h12 ht hr hbX hbY

/-- Structural constraints forced whenever `XX` blocks two distinct colours `c₀ ≠ c₁` and `YY`
    blocks two distinct colours `c₂ ≠ c₃` (including the `1c_overlap3` case where `{c₀, c₁}` and
    `{c₂, c₃}` intersect). Every blocking shift lies in `[d* + 1, m - 1 - d*]`, and `StarConn`
    forces a wide cross-shift aligning a `*` of `X` with a `*` of `Y`. -/
theorem xx2_yy2_structural_constraints {m q dstar s₀ s₁ r₀ r₁ : Nat}
    {X Y : PWord m q}
    (hmin : ∀ u : VSlot m m, pairAt X Y u = .star → dstar ≤ vslotDist2 m m u)
    (hsconn : ∀ u v : VSlot m m, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h23 : c₂ ≠ c₃)
    (hbX0 : Blocks1 X c₀ s₀) (hbX1 : Blocks1 X c₁ s₁)
    (hbY0 : Blocks1 Y c₂ r₀) (hbY1 : Blocks1 Y c₃ r₁) :
    (dstar + 1 ≤ s₀ ∧ s₀ ≤ m - 1 - dstar) ∧
    (dstar + 1 ≤ s₁ ∧ s₁ ≤ m - 1 - dstar) ∧
    (dstar + 1 ≤ r₀ ∧ r₀ ≤ m - 1 - dstar) ∧
    (dstar + 1 ≤ r₁ ∧ r₁ ≤ m - 1 - dstar) ∧
    ∃ (delta : Int) (i j : Fin m),
      FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
      X i = .star ∧ Y j = .star ∧ 2 * dstar + 1 ≤ crossWidth m m delta := by
  have hminX : ∀ i : Fin m, X i = .star → dstar ≤ slotDist m i := fun i hi => hmin (.inl i) hi
  have hminY : ∀ j : Fin m, Y j = .star → dstar ≤ slotDist m j := fun j hj => hmin (.inr j) hj
  have hs01 := blocks1_ge_dstar_add_one_of_two hminX h01 hbX0 hbX1
  have hr01 := blocks1_ge_dstar_add_one_of_two hminY h23 hbY0 hbY1
  have hs0_hi := blocks1_le_sub_dstar hbX0 hminX
  have hs1_hi := blocks1_le_sub_dstar hbX1 hminX
  have hr0_hi := blocks1_le_sub_dstar hbY0 hminY
  have hr1_hi := blocks1_le_sub_dstar hbY1 hminY
  rcases blocks1_exists_star hbX0 with ⟨i₀, hi₀⟩
  rcases blocks1_exists_star hbY0 with ⟨j₀, hj₀⟩
  rcases starConn_exists_star_cross hsconn ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ with
    ⟨delta, i, j, hfc, hrel, hXi, hYj⟩
  refine ⟨⟨hs01.1, hs0_hi⟩, ⟨hs01.2, hs1_hi⟩, ⟨hr01.1, hr0_hi⟩, ⟨hr01.2, hr1_hi⟩,
    delta, i, j, hfc, hrel, hXi, hYj, crossWidth_ge_of_star_pair hmin hrel hXi hYj⟩

end WordOverlapProofs.Pair
