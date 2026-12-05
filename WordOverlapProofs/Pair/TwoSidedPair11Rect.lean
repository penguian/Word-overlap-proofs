/-
  Rectangular Two-Sided `1+1` (`|S_X| = 1`, `|S_Y| = 1`, arbitrary `mX, mY`) Impossibility Theorem.

  Proves `rect_two_sided_11_false` in Lean 4.36.0 core with zero external dependencies,
  zero `sorry`, zero `axiom`, and zero `maxHeartbeats` overrides.
-/
import WordOverlapProofs.Pair.TwoSidedMultiDefs
import WordOverlapProofs.Pair.TwoSidedPair11

namespace WordOverlapProofs.Pair

/-! ### Part 1: Elementary Symbol Helpers & Normalization -/

private theorem sym_col_inj_r {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h; rfl

private theorem sym_star_ne_col_r {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_r {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

/-- If `mX ≤ 2 * dstar + 2` and `mY ≤ 2 * dstar + 2`, every slot lies in `Shell`. -/
private theorem rect_ccenter_false {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2) : False := by
  have hvis : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark → Reach2 X Y dstar u := by
    intro u hnq
    apply Reach2.shell u hnq
    cases u with
    | inl i => dsimp [vslotDist2, slotDist]; omega
    | inr j => dsimp [vslotDist2, slotDist]; omega
  exact two_word_ccenter_at_most_three hinv.hmin hmX_le hmY_le hvis hinv.hsconn
    hinv.h01 hinv.h02 hinv.h03 hinv.h12 hinv.h13 hinv.h23
    hinv.hb0 hinv.hb1 hinv.hb2 hinv.hb3

/-- Normalized rectangular `1+1` invariant:
    `Y[dstar] = .star`, `X[dstar + delta₀] = .star` (both unique), `FullMatchCross X Y delta₀`,
    `2 * dstar + 1 ≤ mX`, `2 * dstar + 1 ≤ mY`, `2 * dstar + 3 ≤ mX ∨ 2 * dstar + 3 ≤ mY`,
    `delta₀ ≤ mX - 2 * dstar - 1`, and if `delta₀ = 0` then `mY < mX`. -/
structure Rect11Norm {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 1 ≤ mX
  hmY : 2 * dstar + 1 ≤ mY
  hbig : 2 * dstar + 3 ≤ mX ∨ 2 * dstar + 3 ≤ mY
  hdelta_le : delta₀ ≤ mX - 2 * dstar - 1
  hdelta0_lt : delta₀ = 0 → mY < mX
  hstarY : ∀ j : Fin mY, Y j = .star ↔ j.val = dstar
  hstarX : ∀ i : Fin mX, X i = .star ↔ i.val = dstar + delta₀
  hfc0 : FullMatchCross X Y (delta₀ : Int)
  hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark
  hreach : ∀ u : VSlot mX mY,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    Reach2 X Y dstar u
  h01 : c₀ ≠ c₁
  h02 : c₀ ≠ c₂
  h03 : c₀ ≠ c₃
  h12 : c₁ ≠ c₂
  h13 : c₁ ≠ c₃
  h23 : c₂ ≠ c₃
  hb0 : Blocks2 X Y c₀
  hb1 : Blocks2 X Y c₁
  hb2 : Blocks2 X Y c₂
  hb3 : Blocks2 X Y c₃

private theorem rect11Norm_hasMin {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃) :
    HasMinStarDist2 X Y dstar := by
  refine ⟨⟨.inr ⟨dstar, by have := hn.hmY; omega⟩, ?_, ?_⟩, ?_⟩
  · exact (hn.hstarY ⟨dstar, by have := hn.hmY; omega⟩).mpr rfl
  · dsimp [vslotDist2, slotDist]; have := hn.hmY; omega
  · intro u hu
    cases u with
    | inl i =>
      have hi := (hn.hstarX i).mp hu
      dsimp [vslotDist2, slotDist]
      have := hn.hmX
      have := hn.hdelta_le
      exact Nat.le_min.mpr ⟨by omega, by omega⟩
    | inr j =>
      have hj := (hn.hstarY j).mp hu
      dsimp [vslotDist2, slotDist]
      have := hn.hmY
      exact Nat.le_min.mpr ⟨by omega, by omega⟩

private theorem rect11Norm_from_aligned {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (huniqX : ∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → i₁ = i₂)
    (huniqY : ∀ j₁ j₂ : Fin mY, Y j₁ = .star → Y j₂ = .star → j₁ = j₂)
    (hbig : 2 * dstar + 3 ≤ mX ∨ 2 * dstar + 3 ≤ mY)
    (hord : delta₀ = 0 → mY ≤ mX)
    {i₀ : Fin mX} {j₀ : Fin mY}
    (hXi₀ : X i₀ = .star) (hYj₀ : Y j₀ = .star)
    (hfc : FullMatchCross X Y (delta₀ : Int))
    (hrel : (i₀.val : Int) - (delta₀ : Int) = (j₀.val : Int))
    (hj₀_eq : j₀.val = dstar) :
    Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃ := by
  have hi₀_min : dstar ≤ slotDist mX i₀ := hinv.hmin.2 (.inl i₀) hXi₀
  dsimp [slotDist] at hi₀_min
  have hi₀_eq : i₀.val = dstar + delta₀ := by omega
  have hdelta_le : delta₀ ≤ mX - 2 * dstar - 1 := by omega
  have hstarY : ∀ j : Fin mY, Y j = .star ↔ j.val = dstar := by
    intro j
    constructor
    · intro hj
      have := huniqY j j₀ hj hYj₀
      subst this; exact hj₀_eq
    · intro hj
      have : j = j₀ := Fin.ext (by omega)
      subst this; exact hYj₀
  have hstarX : ∀ i : Fin mX, X i = .star ↔ i.val = dstar + delta₀ := by
    intro i
    constructor
    · intro hi
      have := huniqX i i₀ hi hXi₀
      subst this; exact hi₀_eq
    · intro hi
      have : i = i₀ := Fin.ext (by omega)
      subst this; exact hXi₀
  have hdelta0_lt : delta₀ = 0 → mY < mX := by
    intro hd0
    have hm_le := hord hd0
    by_cases heq : mX = mY
    · exfalso
      apply hinv.hne_sq heq
      funext j
      exact hfc.2 j.val (by omega) j.val j.isLt (by omega)
    · omega
  exact {
    hd1 := hinv.hd1
    hmX := hinv.hmX
    hmY := hinv.hmY
    hbig := hbig
    hdelta_le := hdelta_le
    hdelta0_lt := hdelta0_lt
    hstarY := hstarY
    hstarX := hstarX
    hfc0 := hfc
    hnq := hinv.hnq
    hreach := hinv.hreach
    h01 := hinv.h01
    h02 := hinv.h02
    h03 := hinv.h03
    h12 := hinv.h12
    h13 := hinv.h13
    h23 := hinv.h23
    hb0 := hinv.hb0
    hb1 := hinv.hb1
    hb2 := hinv.hb2
    hb3 := hinv.hb3
  }

/-- Normalize `RectTwoSidedInv` + `1+1` into `Rect11Norm` using `hinv.hmin.1`
    and swap/reverse symmetries. -/
private theorem norm_rect_11 {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (huniqX : ∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → i₁ = i₂)
    (huniqY : ∀ j₁ j₂ : Fin mY, Y j₁ = .star → Y j₂ = .star → j₁ = j₂)
    (hgoal : ∀ {mX' mY' delta₀ : Nat} {X' : PWord mX' q} {Y' : PWord mY' q},
      Rect11Norm X' Y' dstar delta₀ c₀ c₁ c₂ c₃ → False) :
    False := by
  by_cases hcc : mX ≤ 2 * dstar + 2 ∧ mY ≤ 2 * dstar + 2
  · exact rect_ccenter_false hinv hcc.1 hcc.2
  · have hbig : 2 * dstar + 3 ≤ mX ∨ 2 * dstar + 3 ≤ mY := by omega
    have step_Y_min :
        ∀ {mA mB : Nat} {A : PWord mA q} {B : PWord mB q}
          (hAB : RectTwoSidedInv A B dstar c₀ c₁ c₂ c₃)
          (huA : ∀ i₁ i₂ : Fin mA, A i₁ = .star → A i₂ = .star → i₁ = i₂)
          (huB : ∀ j₁ j₂ : Fin mB, B j₁ = .star → B j₂ = .star → j₁ = j₂)
          (hbigAB : 2 * dstar + 3 ≤ mA ∨ 2 * dstar + 3 ≤ mB)
          {jB : Fin mB} (hBj : B jB = .star) (hjd : slotDist mB jB = dstar),
          False := by
      intro mA mB A B hAB huA huB hbigAB jB hBj hjd
      have step_j_eq :
          ∀ {mA' mB' : Nat} {A' : PWord mA' q} {B' : PWord mB' q}
            (hAB' : RectTwoSidedInv A' B' dstar c₀ c₁ c₂ c₃)
            (huA' : ∀ i₁ i₂ : Fin mA', A' i₁ = .star → A' i₂ = .star → i₁ = i₂)
            (huB' : ∀ j₁ j₂ : Fin mB', B' j₁ = .star → B' j₂ = .star → j₁ = j₂)
            (hbigAB' : 2 * dstar + 3 ≤ mA' ∨ 2 * dstar + 3 ≤ mB')
            {jB' : Fin mB'} (hBj' : B' jB' = .star) (hval : jB'.val = dstar),
            False := by
        intro mA' mB' A' B' hAB' huA' huB' hbigAB' jB' hBj' hval
        rcases hAB'.hstarX with ⟨iA', hAi'⟩
        rcases starConn_exists_star_cross hAB'.hsconn ⟨iA', hAi'⟩ ⟨jB', hBj'⟩ with
          ⟨delta, i₁, j₁, hfc, hrel, hAi₁, hBj₁⟩
        have hi₁_eq : i₁ = iA' := huA' i₁ iA' hAi₁ hAi'
        have hj₁_eq : j₁ = jB' := huB' j₁ jB' hBj₁ hBj'
        subst hi₁_eq hj₁_eq
        have hiA_min := hAB'.hmin.2 (.inl i₁) hAi₁
        dsimp [vslotDist2, slotDist] at hiA_min
        have hdelta_nonneg : (0 : Int) ≤ delta := by omega
        let delta₀ : Nat := delta.toNat
        have hdelta_eq : (delta₀ : Int) = delta := by dsimp [delta₀]; omega
        rw [← hdelta_eq] at hfc hrel
        by_cases h0 : delta₀ = 0 ∧ mA' < mB'
        · have h0_eq : delta₀ = 0 := h0.1
          have h0_lt : mA' < mB' := h0.2
          have hi1_val : i₁.val = dstar := by omega
          have hsw := rectTwoSidedInv_swap hAB'
          have hfc_sw : FullMatchCross B' A' ((0 : Nat) : Int) := by
            refine ⟨fun h => absurd h.symm (by omega), fun x hx y hy hxy => ?_⟩
            exact (hfc.2 y hy x hx (by omega)).symm
          have hnorm := rect11Norm_from_aligned hsw huB' huA'
            (by rcases hbigAB' with h | h; exact Or.inr h; exact Or.inl h)
            (fun _ => by omega) hBj₁ hAi₁ hfc_sw (by omega) hi1_val
          exact hgoal hnorm
        · have hord : delta₀ = 0 → mB' ≤ mA' := fun hd0 => by omega
          have hnorm := rect11Norm_from_aligned hAB' huA' huB' hbigAB' hord
            hAi₁ hBj₁ hfc hrel hval
          exact hgoal hnorm
      dsimp [slotDist] at hjd
      by_cases hjv : jB.val = dstar
      · exact step_j_eq hAB huA huB hbigAB hBj hjv
      · have hrev := rectTwoSidedInv_reverse hAB
        have huA_rev : ∀ i₁ i₂ : Fin mA, A.reverse i₁ = .star → A.reverse i₂ = .star → i₁ = i₂ := by
          intro i₁ i₂ h1 h2
          dsimp [PWord.reverse] at h1 h2
          have := congrArg Fin.val (huA _ _ h1 h2)
          dsimp at this
          exact Fin.ext (by omega)
        have huB_rev : ∀ j₁ j₂ : Fin mB, B.reverse j₁ = .star → B.reverse j₂ = .star → j₁ = j₂ := by
          intro j₁ j₂ h1 h2
          dsimp [PWord.reverse] at h1 h2
          have := congrArg Fin.val (huB _ _ h1 h2)
          dsimp at this
          exact Fin.ext (by omega)
        let jB_rev : Fin mB := ⟨mB - 1 - jB.val, by omega⟩
        have hBj_rev : B.reverse jB_rev = .star := by
          dsimp [PWord.reverse, jB_rev]
          have : (⟨mB - 1 - (mB - 1 - jB.val), by omega⟩ : Fin mB) = jB := Fin.ext (by dsimp; omega)
          rw [this]; exact hBj
        exact step_j_eq hrev huA_rev huB_rev hbigAB hBj_rev (by dsimp [jB_rev]; omega)
    rcases hinv.hmin.1 with ⟨u, hu_star, hu_dist⟩
    cases u with
    | inl i₀ =>
      exact step_Y_min (rectTwoSidedInv_swap hinv) huniqY huniqX
        (by rcases hbig with h | h; exact Or.inr h; exact Or.inl h) hu_star hu_dist
    | inr j₀ =>
      exact step_Y_min hinv huniqX huniqY hbig hu_star hu_dist

/-! ### Part 2: Edge Classification & `RectBlocksDisp11` -/

private theorem rect_no_wide_yy {mX mY q dstar delta₀ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0 : 0 < p) (hfm : FullMatch1 Y p) : mY - dstar ≤ p := by
  apply Classical.byContradiction
  intro hlt
  have hle : p ≤ mY - dstar - 1 := by omega
  by_cases hpd : p ≤ dstar
  · exact fullMatch1_no_short_period_of_star (fun j hj => by
      have := (hn.hstarY j).mp hj
      dsimp [slotDist]; have := hn.hmY; omega)
      ⟨⟨dstar, by have := hn.hmY; omega⟩, (hn.hstarY _).mpr rfl⟩ hp0 hpd hfm
  · have hmY := hn.hmY
    have heq := hfm dstar (by omega)
    have hst : Y ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
    rw [hst] at heq
    have hd2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp heq.symm
    dsimp at hd2
    omega

private theorem rect_no_wide_xy_pos {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    {delta : Int} (hgt : (delta₀ : Int) < delta) (hfm : FullMatchCross X Y delta) :
    ((mX - dstar : Nat) : Int) ≤ delta := by
  apply Classical.byContradiction
  intro hlt
  have hmX := hn.hmX
  have hmY := hn.hmY
  have hdelta_le := hn.hdelta_le
  have hle : delta < ((mX - dstar : Nat) : Int) := by omega
  by_cases hix : ((dstar + delta₀ : Nat) : Int) < delta
  · let x := delta.toNat + dstar
    have hx_lt : x < mX := by dsimp [x]; omega
    have hrel : (x : Int) - delta = ((dstar : Nat) : Int) := by dsimp [x]; omega
    have heq := hfm.2 x hx_lt dstar (by omega) hrel
    have hYj : Y ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
    rw [hYj] at heq
    have hxd := (hn.hstarX ⟨x, hx_lt⟩).mp heq
    dsimp [x] at hxd
    omega
  · have hix_le : delta ≤ ((dstar + delta₀ : Nat) : Int) := by omega
    let y := ((dstar + delta₀ : Nat) : Int) - delta
    have hy_nonneg : 0 ≤ y := by dsimp [y]; omega
    have hy_lt : y.toNat < mY := by dsimp [y]; omega
    have hrel : ((dstar + delta₀ : Nat) : Int) - delta = (y.toNat : Int) := by
      dsimp [y]; omega
    have heq := hfm.2 (dstar + delta₀) (by omega) y.toNat hy_lt hrel
    have hXi : X ⟨dstar + delta₀, by omega⟩ = .star := (hn.hstarX _).mpr rfl
    rw [hXi] at heq
    have hyd := (hn.hstarY ⟨y.toNat, hy_lt⟩).mp heq.symm
    dsimp [y] at hyd
    omega

private theorem rect_no_small_xy {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    {delta : Int} (h0 : 0 ≤ delta) (hlt : delta < (delta₀ : Int))
    (hfm : FullMatchCross X Y delta) : False := by
  have hmX := hn.hmX
  have hmY := hn.hmY
  have hdelta_le := hn.hdelta_le
  let x := dstar + delta.toNat
  have hx_lt : x < mX := by dsimp [x]; omega
  have hrel : (x : Int) - delta = (dstar : Int) := by dsimp [x]; omega
  have heq := hfm.2 x hx_lt dstar (by omega) hrel
  have hYj : Y ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
  rw [hYj] at heq
  have hxd := (hn.hstarX ⟨x, hx_lt⟩).mp heq
  dsimp [x] at hxd
  omega

private theorem rect_xx_bounds {mX mY q dstar delta₀ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    dstar + delta₀ < p ∧ mX - (dstar + delta₀) ≤ p := by
  have hmX := hn.hmX
  have hdelta_le := hn.hdelta_le
  have hL : dstar + delta₀ < p := by
    apply Classical.byContradiction
    intro hle
    have hle' : p ≤ dstar + delta₀ := by omega
    have heq := hfm (dstar + delta₀ - p) (by omega)
    have hidx : (⟨dstar + delta₀ - p + p, by omega⟩ : Fin mX) = ⟨dstar + delta₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at heq
    have hXi : X ⟨dstar + delta₀, by omega⟩ = .star := (hn.hstarX _).mpr rfl
    rw [hXi] at heq
    have hxd := (hn.hstarX ⟨dstar + delta₀ - p, by omega⟩).mp heq
    dsimp at hxd
    omega
  have hR : mX - (dstar + delta₀) ≤ p := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : dstar + delta₀ + p < mX := by omega
    have heq := hfm (dstar + delta₀) hlt'
    have hXi : X ⟨dstar + delta₀, by omega⟩ = .star := (hn.hstarX _).mpr rfl
    rw [hXi] at heq
    have hxd := (hn.hstarX ⟨dstar + delta₀ + p, hlt'⟩).mp heq.symm
    dsimp at hxd
    omega
  exact ⟨hL, hR⟩

private theorem rect_yx_bounds {mX mY q dstar delta₀ r : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0 : 0 < r) (hfm : FullMatchCross X Y (-(r : Int))) :
    dstar + 1 ≤ r ∧ mY - (dstar + delta₀) ≤ r := by
  have hmX := hn.hmX
  have hmY := hn.hmY
  have hdelta_le := hn.hdelta_le
  have h1 : dstar + 1 ≤ r := by
    apply Classical.byContradiction
    intro hle
    have hle' : r ≤ dstar := by omega
    have hrel : ((dstar - r : Nat) : Int) - (-(r : Int)) = (dstar : Int) := by omega
    have heq := hfm.2 (dstar - r) (by omega) dstar (by omega) hrel
    have hYj : Y ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
    rw [hYj] at heq
    have hxd := (hn.hstarX ⟨dstar - r, by omega⟩).mp heq
    dsimp at hxd
    omega
  have h2 : mY - (dstar + delta₀) ≤ r := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : dstar + delta₀ + r < mY := by omega
    have hrel : ((dstar + delta₀ : Nat) : Int) - (-(r : Int)) = ((dstar + delta₀ + r : Nat) : Int) := by omega
    have heq := hfm.2 (dstar + delta₀) (by omega) (dstar + delta₀ + r) hlt' hrel
    have hXi : X ⟨dstar + delta₀, by omega⟩ = .star := (hn.hstarX _).mpr rfl
    rw [hXi] at heq
    have hyd := (hn.hstarY ⟨dstar + delta₀ + r, hlt'⟩).mp heq.symm
    dsimp at hyd
    omega
  exact ⟨h1, h2⟩

/-- Rectangular blocking displacement relative to `(X, Y)` aligned at `delta₀`. -/
def RectBlocksDisp11 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  Blocks1 X c t ∨
  Blocks1 Y c t ∨
  BlocksCross X Y c ((delta₀ + t : Nat) : Int) ∨
  BlocksCross X Y c ((delta₀ : Int) - (t : Int))

private theorem rect_blocks2_to_disp {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hb : Blocks2 X Y c) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ max (mX - 1 - dstar) (mY - 1 - dstar) ∧
      RectBlocksDisp11 X Y delta₀ c t := by
  have hmin := rect11Norm_hasMin hn
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hmin.2 (.inl i) hi
  have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => hmin.2 (.inr j) hj
  have hmX := hn.hmX
  have hmY := hn.hmY
  have hdelta_le := hn.hdelta_le
  rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
  · have hs_le := blocks1_le_sub_dstar hbX hminX
    exact ⟨s, hbX.1, Nat.le_trans hs_le (Nat.le_max_left _ _), Or.inl hbX⟩
  · have hs_le := blocks1_le_sub_dstar hbY hminY
    exact ⟨s, hbY.1, Nat.le_trans hs_le (Nat.le_max_right _ _), Or.inr (Or.inl hbY)⟩
  · by_cases hgt : (delta₀ : Int) < delta
    · let t : Nat := (delta - (delta₀ : Int)).toNat
      have ht1 : 1 ≤ t := by dsimp [t]; omega
      have hdeq : ((delta₀ + t : Nat) : Int) = delta := by dsimp [t]; omega
      have ht_le : t ≤ mX - 1 - dstar := by
        rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, _⟩ | ⟨_, hyst⟩⟩
        · have hxd := (hn.hstarX ⟨x, hx⟩).mp hxst
          dsimp at hxd; omega
        · have hyd := (hn.hstarY ⟨y, hy⟩).mp hyst
          dsimp at hyd; omega
      rw [← hdeq] at hbC
      exact ⟨t, ht1, Nat.le_trans ht_le (Nat.le_max_left _ _), Or.inr (Or.inr (Or.inl hbC))⟩
    · by_cases heq : delta = (delta₀ : Int)
      · exfalso
        rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hcol⟩ | ⟨hcol, hyst⟩⟩
        · have hxd := (hn.hstarX ⟨x, hx⟩).mp hxst
          have hy_eq := hn.hfc0.2 x hx y hy (by omega)
          rw [hxst] at hy_eq
          have hy' : Y ⟨y, hy⟩ = .col c := hcol
          rw [hy'] at hy_eq
          exact sym_star_ne_col_r hy_eq
        · have hyd := (hn.hstarY ⟨y, hy⟩).mp hyst
          have hy_eq := hn.hfc0.2 x hx y hy (by omega)
          rw [hyst, hcol] at hy_eq
          exact sym_col_ne_star_r hy_eq
      · let t : Nat := ((delta₀ : Int) - delta).toNat
        have ht1 : 1 ≤ t := by dsimp [t]; omega
        have hdeq : (delta₀ : Int) - (t : Int) = delta := by dsimp [t]; omega
        have ht_le : t ≤ max (mX - 1 - dstar) (mY - 1 - dstar) := by
          rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, _⟩ | ⟨_, hyst⟩⟩
          · have hxd := (hn.hstarX ⟨x, hx⟩).mp hxst
            dsimp at hxd
            exact Nat.le_trans (by omega : t ≤ mY - 1 - dstar) (Nat.le_max_right _ _)
          · have hyd := (hn.hstarY ⟨y, hy⟩).mp hyst
            dsimp at hyd
            exact Nat.le_trans (by omega : t ≤ mX - 1 - dstar) (Nat.le_max_left _ _)
        rw [← hdeq] at hbC
        exact ⟨t, ht1, ht_le, Or.inr (Or.inr (Or.inr hbC))⟩

private def rectVcore {mY q : Nat} (Y : PWord mY q) (dstar : Nat)
    (hmY : 2 * dstar + 1 ≤ mY) : PWord (2 * dstar + 1) q :=
  fun k => Y ⟨k.val, by omega⟩

private theorem rectVcore_eq_X {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (k : Nat) (hk : k < 2 * dstar + 1) :
    Y ⟨k, by have := hn.hmY; omega⟩ = X ⟨delta₀ + k, by have := hn.hmX; have := hn.hdelta_le; omega⟩ := by
  have := hn.hmX
  have := hn.hmY
  have := hn.hdelta_le
  exact (hn.hfc0.2 (delta₀ + k) (by omega) k (by omega) (by omega)).symm

private theorem rect_disp_to_vcore {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht1 : 1 ≤ t) (htd : t ≤ dstar)
    (hb : RectBlocksDisp11 X Y delta₀ c t) :
    Blocks1 (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by have := hn.hmY; omega⟩) c t := by
  have hmX := hn.hmX
  have hmY := hn.hmY
  have hdelta_le := hn.hdelta_le
  let V : PWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
  have hV_star : V ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
  have ht_lt : t < 2 * dstar + 1 := by omega
  rcases hb with hbX | hbY | hbCp | hbCm
  · refine ⟨ht1, ht_lt, ?_, ?_⟩
    · intro j hj
      have h1 := hbX.2.2.1 (delta₀ + j) (by omega)
      have heq1 := rectVcore_eq_X hn j (by omega)
      have heq2 := rectVcore_eq_X hn (j + t) hj
      have hidx : (⟨delta₀ + j + t, by omega⟩ : Fin mX) = ⟨delta₀ + (j + t), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      dsimp [V]; rw [heq1, heq2]; exact h1
    · refine ⟨dstar - t, by omega, Or.inr ⟨?_, by
        show V ⟨dstar - t + t, by omega⟩ = .star
        rw [show (⟨dstar - t + t, by omega⟩ : Fin (2 * dstar + 1)) = ⟨dstar, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact hV_star⟩⟩
      have h1 := hbX.2.2.1 (delta₀ + (dstar - t)) (by omega)
      have hidx : (⟨delta₀ + (dstar - t) + t, by omega⟩ : Fin mX) = ⟨dstar + delta₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      have hst : X ⟨dstar + delta₀, by omega⟩ = .star := (hn.hstarX _).mpr rfl
      rw [hst] at h1
      rcases h1.2.2 with h | ⟨_, h2⟩ | ⟨hc, _⟩
      · exact absurd h (by
          intro heq
          have hd := (hn.hstarX ⟨delta₀ + (dstar - t), by omega⟩).mp heq
          dsimp at hd; omega)
      · exact absurd h2 sym_star_ne_col_r
      · dsimp [V]; rw [rectVcore_eq_X hn (dstar - t) (by omega)]; exact hc
  · refine ⟨ht1, ht_lt, ?_, ?_⟩
    · intro j hj
      exact hbY.2.2.1 j (by omega)
    · refine ⟨dstar - t, by omega, Or.inr ⟨?_, by
        show V ⟨dstar - t + t, by omega⟩ = .star
        rw [show (⟨dstar - t + t, by omega⟩ : Fin (2 * dstar + 1)) = ⟨dstar, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact hV_star⟩⟩
      have h1 := hbY.2.2.1 (dstar - t) (by omega)
      have hidx : (⟨dstar - t + t, by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      have hst : Y ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
      rw [hst] at h1
      rcases h1.2.2 with h | ⟨_, h2⟩ | ⟨hc, _⟩
      · exact absurd h (by
          intro heq
          have hd := (hn.hstarY ⟨dstar - t, by omega⟩).mp heq
          dsimp at hd; omega)
      · exact absurd h2 sym_star_ne_col_r
      · exact hc
  · refine ⟨ht1, ht_lt, ?_, ?_⟩
    · intro j hj
      have h1 := hbCp.1 (delta₀ + (j + t)) (by omega) j (by omega) (by omega)
      dsimp [V]
      rw [rectVcore_eq_X hn (j + t) hj]
      refine ⟨h1.2.1, h1.1, ?_⟩
      rcases h1.2.2 with h | ⟨h1s, h2c⟩ | ⟨h1c, h2s⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2c, h1s⟩)
      · exact Or.inr (Or.inl ⟨h2s, h1c⟩)
    · refine ⟨dstar - t, by omega, Or.inr ⟨?_, by
        show V ⟨dstar - t + t, by omega⟩ = .star
        rw [show (⟨dstar - t + t, by omega⟩ : Fin (2 * dstar + 1)) = ⟨dstar, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact hV_star⟩⟩
      have h1 := hbCp.1 (delta₀ + dstar) (by omega) (dstar - t) (by omega) (by omega)
      have hst : X ⟨delta₀ + dstar, by omega⟩ = .star := (hn.hstarX _).mpr (by dsimp; omega)
      rw [hst] at h1
      rcases h1.2.2 with h | ⟨_, hc⟩ | ⟨h1c, _⟩
      · exfalso
        have hd := (hn.hstarY ⟨dstar - t, by omega⟩).mp h.symm
        dsimp at hd; omega
      · exact hc
      · exact absurd h1c sym_star_ne_col_r
  · refine ⟨ht1, ht_lt, ?_, ?_⟩
    · intro j hj
      have h1 := hbCm.1 (delta₀ + j) (by omega) (j + t) (by omega) (by omega)
      dsimp [V]
      rw [rectVcore_eq_X hn j (by omega)]
      exact h1
    · refine ⟨dstar - t, by omega, Or.inr ⟨?_, by
        show V ⟨dstar - t + t, by omega⟩ = .star
        rw [show (⟨dstar - t + t, by omega⟩ : Fin (2 * dstar + 1)) = ⟨dstar, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact hV_star⟩⟩
      have h1 := hbCm.1 (delta₀ + (dstar - t)) (by omega) dstar (by omega) (by omega)
      have hst : Y ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
      rw [hst] at h1
      rcases h1.2.2 with h | ⟨_, h2⟩ | ⟨hc, _⟩
      · exfalso
        have hd := (hn.hstarX ⟨delta₀ + (dstar - t), by omega⟩).mp h
        dsimp at hd; omega
      · exact absurd h2 sym_star_ne_col_r
      · dsimp [V]; rw [rectVcore_eq_X hn (dstar - t) (by omega)]; exact hc

private theorem rect_short_disp_at_most_one {mX mY q dstar delta₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht1 : 1 ≤ t₁) (ht1d : t₁ ≤ dstar)
    (ht2 : 1 ≤ t₂) (ht2d : t₂ ≤ dstar)
    (ha : RectBlocksDisp11 X Y delta₀ a t₁) (hb : RectBlocksDisp11 X Y delta₀ b t₂) :
    a = b := by
  have hmY := hn.hmY
  let V : PWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
  have hminV : ∀ k : Fin (2 * dstar + 1), V k = .star → dstar ≤ slotDist (2 * dstar + 1) k := by
    intro k hk
    have hkd := (hn.hstarY ⟨k.val, by omega⟩).mp hk
    dsimp [slotDist] at hkd ⊢; omega
  have haV := rect_disp_to_vcore hn ht1 ht1d ha
  have hbV := rect_disp_to_vcore hn ht2 ht2d hb
  apply Classical.byContradiction
  intro hne
  have hbd := blocks1_ge_dstar_add_one_of_two hminV hne haV hbV
  omega

/-! ### Part 3: Side Predicates, `Vcore` Window Laws, and Short-Period Exclusions -/

private def OnXL {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  dstar + 1 ≤ t ∧ t ≤ dstar + delta₀ ∧
  (Blocks1 X c t ∨ BlocksCross X Y c ((delta₀ : Int) - (t : Int)))

private def OnXR {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  dstar + 1 ≤ t ∧ t ≤ mX - 1 - (dstar + delta₀) ∧
  (Blocks1 X c t ∨ BlocksCross X Y c ((delta₀ + t : Nat) : Int))

private def OnYR {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  dstar + 1 ≤ t ∧ t ≤ mY - 1 - dstar ∧
  (Blocks1 Y c t ∨ BlocksCross X Y c ((delta₀ : Int) - (t : Int)))

private theorem rect_disp_long_to_side {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht : dstar + 1 ≤ t)
    (hb : RectBlocksDisp11 X Y delta₀ c t) :
    OnXL X Y dstar delta₀ c t ∨ OnXR X Y dstar delta₀ c t ∨ OnYR X Y dstar delta₀ c t := by
  have hmX := hn.hmX
  have hmY := hn.hmY
  have hdelta_le := hn.hdelta_le
  rcases hb with hbX | hbY | hbCp | hbCm
  · rcases hbX.2.2.2 with ⟨j, hj, ⟨hjst, hcol⟩ | ⟨hcol, hjst⟩⟩
    · have hjd := (hn.hstarX ⟨j, by omega⟩).mp hjst
      dsimp at hjd
      exact Or.inr (Or.inl ⟨ht, by omega, Or.inl hbX⟩)
    · have hjd := (hn.hstarX ⟨j + t, hj⟩).mp hjst
      dsimp at hjd
      exact Or.inl ⟨ht, by omega, Or.inl hbX⟩
  · rcases hbY.2.2.2 with ⟨j, hj, ⟨hjst, hcol⟩ | ⟨hcol, hjst⟩⟩
    · have hjd := (hn.hstarY ⟨j, by omega⟩).mp hjst
      dsimp at hjd
      exact Or.inr (Or.inr ⟨ht, by omega, Or.inl hbY⟩)
    · have hjd := (hn.hstarY ⟨j + t, hj⟩).mp hjst
      dsimp at hjd
      omega
  · rcases hbCp.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hcol⟩ | ⟨hcol, hyst⟩⟩
    · have hxd := (hn.hstarX ⟨x, hx⟩).mp hxst
      dsimp at hxd; omega
    · have hyd := (hn.hstarY ⟨y, hy⟩).mp hyst
      dsimp at hyd
      exact Or.inr (Or.inl ⟨ht, by omega, Or.inr hbCp⟩)
  · rcases hbCm.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, hcol⟩ | ⟨hcol, hyst⟩⟩
    · have hxd := (hn.hstarX ⟨x, hx⟩).mp hxst
      dsimp at hxd
      exact Or.inr (Or.inr ⟨ht, by omega, Or.inr hbCm⟩)
    · have hyd := (hn.hstarY ⟨y, hy⟩).mp hyst
      dsimp at hyd
      exact Or.inl ⟨ht, by omega, Or.inr hbCm⟩

private theorem onXL_at {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnXL X Y dstar delta₀ c t) :
    X ⟨dstar + delta₀ - t, by have := hn.hmX; have := hn.hdelta_le; omega⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbX | hbCm⟩
  · have h1 := hbX.2.2.1 (dstar + delta₀ - t) (by omega)
    have hidx : (⟨dstar + delta₀ - t + t, by omega⟩ : Fin mX) = ⟨dstar + delta₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, (hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, h2⟩ | ⟨hc, _⟩
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t, by omega⟩).mp heq; dsimp at hd; omega
    · exact absurd h2 sym_star_ne_col_r
    · exact hc
  · have h1 := hbCm.1 (dstar + delta₀ - t) (by omega) dstar (by omega) (by omega)
    rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, h2⟩ | ⟨hc, _⟩
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t, by omega⟩).mp heq; dsimp at hd; omega
    · exact absurd h2 sym_star_ne_col_r
    · exact hc

private theorem onXL_shift_pos {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnXL X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar) :
    X ⟨dstar + delta₀ - t + j, by have := hn.hmX; have := hn.hdelta_le; omega⟩ =
      Y ⟨dstar + j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbX | hbCm⟩
  · have h1 := hbX.2.2.1 (dstar + delta₀ - t + j) (by omega)
    have hidx : (⟨dstar + delta₀ - t + j + t, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, ← rectVcore_eq_X hn (dstar + j) (by omega)] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t + j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + j, by omega⟩).mp hs; dsimp at hd; omega
  · have h1 := hbCm.1 (dstar + delta₀ - t + j) (by omega) (dstar + j) (by omega) (by omega)
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t + j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + j, by omega⟩).mp hs; dsimp at hd; omega

private theorem onXL_shift_pos_any {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnXL X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjt : j < t) (hmY_bd : dstar + j < mY) (hX_bd : dstar + delta₀ + j < mX) :
    X ⟨dstar + delta₀ - t + j, by have := hn.hmX; have := hn.hdelta_le; have := h.1; have := h.2.1; omega⟩ =
      Y ⟨dstar + j, hmY_bd⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbX | hbCm⟩
  · have h1 := hbX.2.2.1 (dstar + delta₀ - t + j) (by omega)
    have hidx : (⟨dstar + delta₀ - t + j + t, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + j, hX_bd⟩ :=
      Fin.ext (by dsimp; omega)
    have hC := hn.hfc0.2 (dstar + delta₀ + j) hX_bd (dstar + j) hmY_bd (by omega)
    rw [hidx, hC] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t + j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + j, hmY_bd⟩).mp hs; dsimp at hd; omega
  · have h1 := hbCm.1 (dstar + delta₀ - t + j) (by omega) (dstar + j) hmY_bd (by omega)
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t + j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + j, hmY_bd⟩).mp hs; dsimp at hd; omega

private theorem onXL_shift_neg {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnXL X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar) (hjt : t + j ≤ dstar + delta₀) :
    X ⟨dstar + delta₀ - t - j, by have := hn.hmX; have := hn.hdelta_le; omega⟩ =
      Y ⟨dstar - j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbX | hbCm⟩
  · have h1 := hbX.2.2.1 (dstar + delta₀ - t - j) (by omega)
    have hidx : (⟨dstar + delta₀ - t - j + t, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar - j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, ← rectVcore_eq_X hn (dstar - j) (by omega)] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t - j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar - j, by omega⟩).mp hs; dsimp at hd; omega
  · have h1 := hbCm.1 (dstar + delta₀ - t - j) (by omega) (dstar - j) (by omega) (by omega)
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t - j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar - j, by omega⟩).mp hs; dsimp at hd; omega

private theorem onXR_at {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnXR X Y dstar delta₀ c t) :
    X ⟨dstar + delta₀ + t, by have := hn.hmX; have := hn.hdelta_le; have := h.2.1; omega⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbX | hbCp⟩
  · have h1 := hbX.2.2.1 (dstar + delta₀) (by omega)
    rw [(hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, hc⟩ | ⟨hs, _⟩
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t, by omega⟩).mp heq.symm; dsimp at hd; omega
    · exact hc
    · exact absurd hs sym_star_ne_col_r
  · have h1 := hbCp.1 (dstar + delta₀ + t) (by omega) dstar (by omega) (by omega)
    rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, hs⟩ | ⟨hc, _⟩
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t, by omega⟩).mp heq; dsimp at hd; omega
    · exact absurd hs sym_star_ne_col_r
    · exact hc

private theorem onXR_shift_neg {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnXR X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar) :
    X ⟨dstar + delta₀ + t - j, by have := hn.hmX; have := hn.hdelta_le; have := h.2.1; omega⟩ =
      Y ⟨dstar - j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbX | hbCp⟩
  · have h1 := hbX.2.2.1 (dstar + delta₀ - j) (by omega)
    have hidx : (⟨dstar + delta₀ - j + t, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t - j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx0 : (⟨dstar + delta₀ - j, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar - j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hidx0, ← rectVcore_eq_X hn (dstar - j) (by omega)] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq.symm
    · exfalso; have hd := (hn.hstarY ⟨dstar - j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t - j, by omega⟩).mp hs; dsimp at hd; omega
  · have h1 := hbCp.1 (dstar + delta₀ + t - j) (by omega) (dstar - j) (by omega) (by omega)
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t - j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar - j, by omega⟩).mp hs; dsimp at hd; omega

private theorem onYR_at {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnYR X Y dstar delta₀ c t) :
    Y ⟨dstar + t, by have := hn.hmY; have := h.2.1; omega⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbY | hbCm⟩
  · have h1 := hbY.2.2.1 dstar (by omega)
    rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, hc⟩ | ⟨hs, _⟩
    · exfalso; have hd := (hn.hstarY ⟨dstar + t, by omega⟩).mp heq.symm; dsimp at hd; omega
    · exact hc
    · exact absurd hs sym_star_ne_col_r
  · have h1 := hbCm.1 (dstar + delta₀) (by omega) (dstar + t) (by omega) (by omega)
    rw [(hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, hc⟩ | ⟨hs, _⟩
    · exfalso; have hd := (hn.hstarY ⟨dstar + t, by omega⟩).mp heq.symm; dsimp at hd; omega
    · exact hc
    · exact absurd hs sym_star_ne_col_r

private theorem onYR_shift_neg {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnYR X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar) :
    Y ⟨dstar + t - j, by have := hn.hmY; have := h.2.1; omega⟩ =
      Y ⟨dstar - j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with ⟨ht1, ht2, hbY | hbCm⟩
  · have h1 := hbY.2.2.1 (dstar - j) (by omega)
    have hidx : (⟨dstar - j + t, by omega⟩ : Fin mY) = ⟨dstar + t - j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq.symm
    · exfalso; have hd := (hn.hstarY ⟨dstar - j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + t - j, by omega⟩).mp hs; dsimp at hd; omega
  · have h1 := hbCm.1 (dstar + delta₀ - j) (by omega) (dstar + t - j) (by omega) (by omega)
    have hidx0 : (⟨dstar + delta₀ - j, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar - j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx0, ← rectVcore_eq_X hn (dstar - j) (by omega)] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq.symm
    · exfalso; have hd := (hn.hstarY ⟨dstar - j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + t - j, by omega⟩).mp hs; dsimp at hd; omega

private theorem onYR_shift_pos {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnYR X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar) (htj : dstar + t + j < mY) :
    Y ⟨dstar + t + j, htj⟩ = Y ⟨dstar + j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := h.1
  rcases h.2.2 with hbY | hbCm
  · have h1 := hbY.2.2.1 (dstar + j) (by omega)
    have hidx : (⟨dstar + j + t, by omega⟩ : Fin mY) = ⟨dstar + t + j, htj⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq.symm
    · exfalso; have hd := (hn.hstarY ⟨dstar + j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + t + j, htj⟩).mp hs; dsimp at hd; omega
  · have h1 := hbCm.1 (dstar + delta₀ + j) (by omega) (dstar + t + j) htj (by omega)
    have hidx0 : (⟨dstar + delta₀ + j, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx0, ← rectVcore_eq_X hn (dstar + j) (by omega)] at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq.symm
    · exfalso; have hd := (hn.hstarY ⟨dstar + j, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarY ⟨dstar + t + j, htj⟩).mp hs; dsimp at hd; omega

/-- Window Law 2 on the right (`X_R` or `Y_R`) for a `2`-close pair `(a, b)` at distance `delta`. -/
structure VcoreRightTwoClose {mY q : Nat} (Y : PWord mY q) (dstar : Nat)
    (a b : Fin q) (delta : Nat) : Prop where
  hmY : 2 * dstar + 1 ≤ mY
  hd_pos : 1 ≤ delta
  hd_le : delta ≤ dstar
  hper : ∀ (i : Nat) (hi : i + delta < dstar), Y ⟨i, by omega⟩ = Y ⟨i + delta, by omega⟩
  ha : Y ⟨dstar - delta, by omega⟩ = .col a
  hb : Y ⟨dstar + delta, by omega⟩ = .col b
  hmir : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hjd : j < delta),
    Y ⟨dstar + j, by omega⟩ = Y ⟨dstar - (delta - j), by omega⟩

/-- Window Law 2 on the left (`X_L`) for a `2`-close pair `(a, b)` at distance `delta`. -/
structure VcoreLeftTwoClose {mY q : Nat} (Y : PWord mY q) (dstar : Nat)
    (a b : Fin q) (delta : Nat) : Prop where
  hmY : 2 * dstar + 1 ≤ mY
  hd_pos : 1 ≤ delta
  hd_le : delta ≤ dstar
  hb : Y ⟨dstar - delta, by omega⟩ = .col b
  ha : Y ⟨dstar + delta, by omega⟩ = .col a
  hmir : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hjd : j < delta),
    Y ⟨dstar + j, by omega⟩ = Y ⟨dstar - (delta - j), by omega⟩
  hstep : ∀ (j : Nat) (hdj : delta < j) (hjd : j ≤ dstar),
    Y ⟨dstar + j, by omega⟩ = Y ⟨dstar + j - delta, by omega⟩

private theorem onXR_two_close {mX mY q dstar delta₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnXR X Y dstar delta₀ a t₁) (hb : OnXR X Y dstar delta₀ b t₂)
    (hlt : t₁ < t₂) (hclose : t₂ - t₁ ≤ dstar) :
    VcoreRightTwoClose Y dstar a b (t₂ - t₁) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := ha.1; have ht1R := ha.2.1
  have ht2 := hb.1; have ht2R := hb.2.1
  let delta := t₂ - t₁
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro i hid
    have he1 := onXR_shift_neg hn hb (j := dstar - i) (by omega) (by omega)
    have he2 := onXR_shift_neg hn ha (j := dstar - (i + delta)) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ + t₂ - (dstar - i), by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + t₁ - (dstar - (i + delta)), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx1 : (⟨dstar - (dstar - i), by omega⟩ : Fin mY) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar - (dstar - (i + delta)), by omega⟩ : Fin mY) = ⟨i + delta, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, he2, hidx2] at he1
    rw [hidx1] at he1
    exact he1.symm
  · have he := onXR_shift_neg hn hb (j := delta) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ + t₂ - delta, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onXR_at hn ha] at he
    exact he.symm
  · have he := onXR_shift_neg hn ha (j := dstar) (by omega) (by omega)
    -- wait: `Y[dstar + delta] = X[delta₀ + dstar + delta]`, and `t₂ = t₁ + delta`!
    -- Pull `X[i* + t₂] = .col b` via `C₀`? Wait: `t₁` is `OnXR`, can `a` shift `X[i* + delta]` to `X[i* + t₂]`!
    rcases ha.2.2 with hbX | hbCp
    · have h1 := hbX.2.2.1 (dstar + delta₀ + delta) (by omega)
      have hidx : (⟨dstar + delta₀ + delta + t₁, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx0 : (⟨dstar + delta₀ + delta, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + delta), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, onXR_at hn hb, hidx0, ← rectVcore_eq_X hn (dstar + delta) (by omega)] at h1
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact heq
      · exfalso; have hd := (hn.hstarY ⟨dstar + delta, by omega⟩).mp hs; dsimp at hd; omega
      · exact absurd hs sym_col_ne_star_r
    · have h1 := hbCp.1 (dstar + delta₀ + t₂) (by omega) (dstar + delta) (by omega) (by omega)
      rw [onXR_at hn hb] at h1
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact heq.symm
      · exact absurd hs sym_col_ne_star_r
      · exfalso; have hd := (hn.hstarY ⟨dstar + delta, by omega⟩).mp hs; dsimp at hd; omega
  · intro j hj1 hjd
    have hidx_pos : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ dstar) (hkt : t₁ + k ≤ mX - 1 - (dstar + delta₀)),
        X ⟨dstar + delta₀ + t₁ + k, by omega⟩ = Y ⟨dstar + k, by omega⟩ := by
      intro k hk1 hk hkt
      rcases ha.2.2 with hbX | hbCp
      · have h1 := hbX.2.2.1 (dstar + delta₀ + k) (by omega)
        have hidx : (⟨dstar + delta₀ + k + t₁, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₁ + k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx0 : (⟨dstar + delta₀ + k, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + k), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hidx0, ← rectVcore_eq_X hn (dstar + k) (by omega)] at h1
        rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq.symm
        · exfalso; have hd := (hn.hstarY ⟨dstar + k, by omega⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t₁ + k, by omega⟩).mp hs; dsimp at hd; omega
      · have h1 := hbCp.1 (dstar + delta₀ + t₁ + k) (by omega) (dstar + k) (by omega) (by omega)
        rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq
        · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t₁ + k, by omega⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarY ⟨dstar + k, by omega⟩).mp hs; dsimp at hd; omega
    have hL := hidx_pos j hj1 (by omega) (by omega)
    have hR := onXR_shift_neg hn hb (j := delta - j) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ + t₁ + j, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + t₂ - (delta - j), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hR] at hL
    exact hL.symm

private theorem onYR_two_close {mX mY q dstar delta₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnYR X Y dstar delta₀ a t₁) (hb : OnYR X Y dstar delta₀ b t₂)
    (hlt : t₁ < t₂) (hclose : t₂ - t₁ ≤ dstar) :
    VcoreRightTwoClose Y dstar a b (t₂ - t₁) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := ha.1; have ht1R := ha.2.1
  have ht2 := hb.1; have ht2R := hb.2.1
  let delta := t₂ - t₁
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro i hid
    have he1 := onYR_shift_neg hn hb (j := dstar - i) (by omega) (by omega)
    have he2 := onYR_shift_neg hn ha (j := dstar - (i + delta)) (by omega) (by omega)
    have hidx : (⟨dstar + t₂ - (dstar - i), by omega⟩ : Fin mY) =
        ⟨dstar + t₁ - (dstar - (i + delta)), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx1 : (⟨dstar - (dstar - i), by omega⟩ : Fin mY) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar - (dstar - (i + delta)), by omega⟩ : Fin mY) = ⟨i + delta, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, he2, hidx2] at he1
    rw [hidx1] at he1
    exact he1.symm
  · have he := onYR_shift_neg hn hb (j := delta) (by omega) (by omega)
    have hidx : (⟨dstar + t₂ - delta, by omega⟩ : Fin mY) = ⟨dstar + t₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onYR_at hn ha] at he
    exact he.symm
  · rcases ha.2.2 with hbY | hbCm
    · have h1 := hbY.2.2.1 (dstar + delta) (by omega)
      have hidx : (⟨dstar + delta + t₁, by omega⟩ : Fin mY) = ⟨dstar + t₂, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, onYR_at hn hb] at h1
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact heq
      · exfalso; have hd := (hn.hstarY ⟨dstar + delta, by omega⟩).mp hs; dsimp at hd; omega
      · exact absurd hs sym_col_ne_star_r
    · have h1 := hbCm.1 (dstar + delta₀ + delta) (by omega) (dstar + t₂) (by omega) (by omega)
      rw [onYR_at hn hb] at h1
      have hidx0 : (⟨dstar + delta₀ + delta, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + delta), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx0, ← rectVcore_eq_X hn (dstar + delta) (by omega)] at h1
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact heq
      · exfalso; have hd := (hn.hstarY ⟨dstar + delta, by omega⟩).mp hs; dsimp at hd; omega
      · exact absurd hs sym_col_ne_star_r
  · intro j hj1 hjd
    have hidx_pos : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ dstar) (hkt : t₁ + k ≤ mY - 1 - dstar),
        Y ⟨dstar + t₁ + k, by omega⟩ = Y ⟨dstar + k, by omega⟩ := by
      intro k hk1 hk hkt
      rcases ha.2.2 with hbY | hbCm
      · have h1 := hbY.2.2.1 (dstar + k) (by omega)
        have hidx : (⟨dstar + k + t₁, by omega⟩ : Fin mY) = ⟨dstar + t₁ + k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq.symm
        · exfalso; have hd := (hn.hstarY ⟨dstar + k, by omega⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarY ⟨dstar + t₁ + k, by omega⟩).mp hs; dsimp at hd; omega
      · have h1 := hbCm.1 (dstar + delta₀ + k) (by omega) (dstar + t₁ + k) (by omega) (by omega)
        have hidx0 : (⟨dstar + delta₀ + k, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + k), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx0, ← rectVcore_eq_X hn (dstar + k) (by omega)] at h1
        rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq.symm
        · exfalso; have hd := (hn.hstarY ⟨dstar + k, by omega⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarY ⟨dstar + t₁ + k, by omega⟩).mp hs; dsimp at hd; omega
    have hL := hidx_pos j hj1 (by omega) (by omega)
    have hR := onYR_shift_neg hn hb (j := delta - j) (by omega) (by omega)
    have hidx : (⟨dstar + t₁ + j, by omega⟩ : Fin mY) =
        ⟨dstar + t₂ - (delta - j), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hR] at hL
    exact hL.symm

private theorem onXL_two_close {mX mY q dstar delta₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnXL X Y dstar delta₀ a t₁) (hb : OnXL X Y dstar delta₀ b t₂)
    (hlt : t₁ < t₂) (hclose : t₂ - t₁ ≤ dstar) :
    VcoreLeftTwoClose Y dstar a b (t₂ - t₁) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := ha.1; have ht1L := ha.2.1
  have ht2 := hb.1; have ht2L := hb.2.1
  let delta := t₂ - t₁
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have he2 := onXL_shift_neg hn ha (j := delta) (by omega) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ - t₁ - delta, by omega⟩ : Fin mX) = ⟨dstar + delta₀ - t₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onXL_at hn hb] at he2
    exact he2.symm
  · have he := onXL_shift_pos hn hb (j := delta) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ - t₂ + delta, by omega⟩ : Fin mX) = ⟨dstar + delta₀ - t₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onXL_at hn ha] at he
    exact he.symm
  · intro j hj1 hjd
    have hL := onXL_shift_pos hn hb (j := j) (by omega) (by omega)
    have hR := onXL_shift_neg hn ha (j := delta - j) (by omega) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ - t₂ + j, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ - t₁ - (delta - j), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hR] at hL
    exact hL.symm
  · intro j hdj hjd
    have hL := onXL_shift_pos hn hb (j := j) (by omega) (by omega)
    have hR := onXL_shift_pos hn ha (j := j - delta) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ - t₂ + j, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ - t₁ + (j - delta), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + (j - delta), by omega⟩ : Fin mY) = ⟨dstar + j - delta, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hR, hidx2] at hL
    exact hL.symm

private theorem vcore_right_forbids_short {mY q dstar t₀ delta : Nat}
    {Y : PWord mY q} {a b c₀ : Fin q}
    (hr : VcoreRightTwoClose Y dstar a b delta)
    (hstarY : ∀ j : Fin mY, Y j = .star ↔ j.val = dstar)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : Blocks1 (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by have := hr.hmY; omega⟩) c₀ t₀)
    (_hne_a : c₀ ≠ a) (hne_b : c₀ ≠ b) : False := by
  have hmY := hr.hmY; have hd1 := hr.hd_pos; have hdd := hr.hd_le
  have hstar : Y ⟨dstar, by omega⟩ = .star := (hstarY _).mpr rfl
  have hL : Y ⟨dstar - t₀, by omega⟩ = .col c₀ := by
    have h1 := hb0.2.2.1 (dstar - t₀) (by omega)
    dsimp at h1
    have hidx : (⟨(⟨dstar - t₀ + t₀, by omega⟩ : Fin (2 * dstar + 1)).val, by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hstar] at h1
    rcases h1.2.2 with heq | ⟨_, h2⟩ | ⟨hc, _⟩
    · exfalso; have hd := (hstarY ⟨dstar - t₀, by omega⟩).mp heq; dsimp at hd; omega
    · exact absurd h2 sym_star_ne_col_r
    · exact hc
  have hR : Y ⟨dstar + t₀, by omega⟩ = .col c₀ := by
    have h1 := hb0.2.2.1 dstar (by omega)
    dsimp at h1; rw [hstar] at h1
    rcases h1.2.2 with heq | ⟨_, hc⟩ | ⟨h2, _⟩
    · exfalso; have hd := (hstarY ⟨dstar + t₀, by omega⟩).mp heq.symm; dsimp at hd; omega
    · exact hc
    · exact absurd h2 sym_star_ne_col_r
  have hstep : ∀ (i : Nat) (hi : i + t₀ < 2 * dstar + 1), i ≠ dstar → i + t₀ ≠ dstar →
      Y ⟨i, by omega⟩ = Y ⟨i + t₀, by omega⟩ := by
    intro i hi hne1 hne2
    have h1 := hb0.2.2.1 i hi
    dsimp at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hstarY ⟨i, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hstarY ⟨i + t₀, by omega⟩).mp hs; dsimp at hd; omega
  by_cases heq : t₀ = delta
  · subst heq
    rw [hr.hb] at hR
    exact hne_b (sym_col_inj_r hR).symm
  · by_cases hlt : t₀ < delta
    · have h1 := hr.hmir (delta - t₀) (by omega) (by omega)
      have hidx : (⟨dstar - (delta - (delta - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hL] at h1
      have h2 := hstep (dstar + (delta - t₀)) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar + (delta - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + delta, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, hidx2, hr.hb] at h2
      exact hne_b (sym_col_inj_r h2)
    · have hgt : delta < t₀ := by omega
      have h1 := hr.hper (dstar - t₀) (by omega)
      have h2 := hstep (dstar - t₀ + delta) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar - t₀ + delta + t₀, by omega⟩ : Fin mY) = ⟨dstar + delta, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hL, h2, hidx2, hr.hb] at h1
      exact hne_b (sym_col_inj_r h1)

private theorem vcore_left_forbids_short {mY q dstar t₀ delta : Nat}
    {Y : PWord mY q} {a b c₀ : Fin q}
    (hl : VcoreLeftTwoClose Y dstar a b delta)
    (hstarY : ∀ j : Fin mY, Y j = .star ↔ j.val = dstar)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : Blocks1 (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by have := hl.hmY; omega⟩) c₀ t₀)
    (hne_a : c₀ ≠ a) (hne_b : c₀ ≠ b) : False := by
  have hmY := hl.hmY; have hd1 := hl.hd_pos; have hdd := hl.hd_le
  have hstar : Y ⟨dstar, by omega⟩ = .star := (hstarY _).mpr rfl
  have hL : Y ⟨dstar - t₀, by omega⟩ = .col c₀ := by
    have h1 := hb0.2.2.1 (dstar - t₀) (by omega)
    dsimp at h1
    have hidx : (⟨(⟨dstar - t₀ + t₀, by omega⟩ : Fin (2 * dstar + 1)).val, by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hstar] at h1
    rcases h1.2.2 with heq | ⟨_, h2⟩ | ⟨hc, _⟩
    · exfalso; have hd := (hstarY ⟨dstar - t₀, by omega⟩).mp heq; dsimp at hd; omega
    · exact absurd h2 sym_star_ne_col_r
    · exact hc
  have hR : Y ⟨dstar + t₀, by omega⟩ = .col c₀ := by
    have h1 := hb0.2.2.1 dstar (by omega)
    dsimp at h1; rw [hstar] at h1
    rcases h1.2.2 with heq | ⟨_, hc⟩ | ⟨h2, _⟩
    · exfalso; have hd := (hstarY ⟨dstar + t₀, by omega⟩).mp heq.symm; dsimp at hd; omega
    · exact hc
    · exact absurd h2 sym_star_ne_col_r
  have hstep : ∀ (i : Nat) (hi : i + t₀ < 2 * dstar + 1), i ≠ dstar → i + t₀ ≠ dstar →
      Y ⟨i, by omega⟩ = Y ⟨i + t₀, by omega⟩ := by
    intro i hi hne1 hne2
    have h1 := hb0.2.2.1 i hi
    dsimp at h1
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hstarY ⟨i, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hstarY ⟨i + t₀, by omega⟩).mp hs; dsimp at hd; omega
  by_cases heq : t₀ = delta
  · subst heq
    rw [hl.ha] at hR
    exact hne_a (sym_col_inj_r hR).symm
  · by_cases hlt : t₀ < delta
    · have h1 := hl.hmir (delta - t₀) (by omega) (by omega)
      have hidx : (⟨dstar - (delta - (delta - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hL] at h1
      have h2 := hstep (dstar + (delta - t₀)) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar + (delta - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + delta, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, hidx2, hl.ha] at h2
      exact hne_a (sym_col_inj_r h2)
    · have hgt : delta < t₀ := by omega
      have h1 := hl.hstep t₀ hgt ht0d
      have h2 := hstep (dstar - delta) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar - delta + t₀, by omega⟩ : Fin mY) = ⟨dstar + t₀ - delta, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx2, hl.hb] at h2
      rw [hR, ← h2] at h1
      exact hne_b (sym_col_inj_r h1)

private theorem vcore_22_rr_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c d : Fin q}
    (h1 : VcoreRightTwoClose Y dstar a b d₁)
    (h2 : VcoreRightTwoClose Y dstar c d d₂)
    (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) : False := by
  have hmY := h1.hmY
  have hd1p := h1.hd_pos; have hd1l := h1.hd_le
  have hd2p := h2.hd_pos; have hd2l := h2.hd_le
  by_cases heq : d₁ = d₂
  · subst heq
    have ha := h1.ha; rw [h2.ha] at ha
    exact hac (sym_col_inj_r ha).symm
  · by_cases hlt : d₁ < d₂
    · have hm := h2.hmir d₁ hd1p hlt
      have hp := h1.hper (dstar - d₂) (by omega)
      have hidx : (⟨dstar - d₂ + d₁, by omega⟩ : Fin mY) = ⟨dstar - (d₂ - d₁), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h2.ha, hidx, ← hm, h1.hb] at hp
      exact hbc (sym_col_inj_r hp).symm
    · have hlt2 : d₂ < d₁ := by omega
      have hm := h1.hmir d₂ hd2p hlt2
      have hp := h2.hper (dstar - d₁) (by omega)
      have hidx : (⟨dstar - d₁ + d₂, by omega⟩ : Fin mY) = ⟨dstar - (d₁ - d₂), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1.ha, hidx, ← hm, h2.hb] at hp
      exact had (sym_col_inj_r hp)

private theorem vcore_22_rl_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c d : Fin q}
    (hr : VcoreRightTwoClose Y dstar a b d₁)
    (hl : VcoreLeftTwoClose Y dstar c d d₂)
    (had : a ≠ d) (hbd : b ≠ d) : False := by
  have hmY := hr.hmY
  have hd1p := hr.hd_pos; have hd1l := hr.hd_le
  have hd2p := hl.hd_pos; have hd2l := hl.hd_le
  by_cases heq : d₁ = d₂
  · subst heq
    have ha := hr.ha; rw [hl.hb] at ha
    exact had (sym_col_inj_r ha).symm
  · by_cases hlt : d₁ < d₂
    · have hm := hl.hmir d₁ hd1p hlt
      have hp := hr.hper (dstar - d₂) (by omega)
      have hidx : (⟨dstar - d₂ + d₁, by omega⟩ : Fin mY) = ⟨dstar - (d₂ - d₁), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hl.hb, hidx, ← hm, hr.hb] at hp
      exact hbd (sym_col_inj_r hp).symm
    · have hgt : d₂ < d₁ := by omega
      have hs := hl.hstep d₁ hgt hd1l
      have hm := hr.hmir (d₁ - d₂) (by omega) (by omega)
      have hidx : (⟨dstar - (d₁ - (d₁ - d₂)), by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + d₁ - d₂, by omega⟩ : Fin mY) = ⟨dstar + (d₁ - d₂), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hl.hb] at hm
      rw [hr.hb, hidx2, hm] at hs
      exact hbd (sym_col_inj_r hs)

private theorem vcore_22_ll_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c d : Fin q}
    (h1 : VcoreLeftTwoClose Y dstar a b d₁)
    (h2 : VcoreLeftTwoClose Y dstar c d d₂)
    (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) : False := by
  have hmY := h1.hmY
  have hd1p := h1.hd_pos; have hd1l := h1.hd_le
  have hd2p := h2.hd_pos; have hd2l := h2.hd_le
  by_cases heq : d₁ = d₂
  · subst heq
    have ha := h1.ha; rw [h2.ha] at ha
    exact hac (sym_col_inj_r ha).symm
  · by_cases hlt : d₁ < d₂
    · have hs := h1.hstep d₂ hlt hd2l
      have hm := h2.hmir (d₂ - d₁) (by omega) (by omega)
      have hidx : (⟨dstar - (d₂ - (d₂ - d₁)), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + d₂ - d₁, by omega⟩ : Fin mY) = ⟨dstar + (d₂ - d₁), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h1.hb] at hm
      rw [h2.ha, hidx2, hm] at hs
      exact hbc (sym_col_inj_r hs).symm
    · have hgt : d₂ < d₁ := by omega
      have hs := h2.hstep d₁ hgt hd1l
      have hm := h1.hmir (d₁ - d₂) (by omega) (by omega)
      have hidx : (⟨dstar - (d₁ - (d₁ - d₂)), by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + d₁ - d₂, by omega⟩ : Fin mY) = ⟨dstar + (d₁ - d₂), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h2.hb] at hm
      rw [h1.ha, hidx2, hm] at hs
      exact had (sym_col_inj_r hs)

/-- `rect_short_forbids_both_right`: if `1 ≤ t₀ ≤ dstar` and `RectBlocksDisp11 X Y delta₀ c₀ t₀`,
    then `OnXR a₂ t₂` (`a₂ ≠ c₀`) and `OnYR a₃ t₃` (`a₃ ≠ c₀`) cannot both hold.
    (Note: assumes `¬ Blocks1 X c₀ t₀`, which is proved next in `rect_short_blocks1X_false`.) -/
private theorem rect_short_forbids_both_right_aux {mX mY q dstar delta₀ t₀ t₂ t₃ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₂ a₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hnotX : ¬ Blocks1 X c₀ t₀)
    (hb0 : RectBlocksDisp11 X Y delta₀ c₀ t₀)
    (hXR : OnXR X Y dstar delta₀ a₂ t₂) (hne₂ : a₂ ≠ c₀)
    (hYR : OnYR X Y dstar delta₀ a₃ t₃) (hne₃ : a₃ ≠ c₀) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht2 := hXR.1; have ht2R := hXR.2.1
  have ht3 := hYR.1; have ht3R := hYR.2.1
  -- Shared closure when `Blocks1 Y c₀ t₀` holds:
  have kill_YY : Blocks1 Y c₀ t₀ → False := by
    intro hbY0
    have heq_m := onYR_shift_neg hn hYR (j := t₀) ht01 ht0d
    have heq_y : Y ⟨dstar - t₀, by omega⟩ = .col c₀ := by
      have h1 := hbY0.2.2.1 (dstar - t₀) (by omega)
      have hidx : (⟨dstar - t₀ + t₀, by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, (hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h1
      rcases h1.2.2 with heq | ⟨_, h2⟩ | ⟨hc, _⟩
      · exfalso; have hd := (hn.hstarY ⟨dstar - t₀, by omega⟩).mp heq; dsimp at hd; omega
      · exact absurd h2 sym_star_ne_col_r
      · exact hc
    rw [heq_y] at heq_m
    have hstep := hbY0.2.2.1 (dstar + t₃ - t₀) (by omega)
    have hidx : (⟨dstar + t₃ - t₀ + t₀, by omega⟩ : Fin mY) = ⟨dstar + t₃, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, heq_m, onYR_at hn hYR] at hstep
    rcases hstep.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact hne₃ (sym_col_inj_r heq).symm
    · exact absurd hs sym_col_ne_star_r
    · exact absurd hs sym_col_ne_star_r
  rcases hb0 with hbX0 | hbY0 | hbCp0 | hbCm0
  · exact absurd hbX0 hnotX
  · exact kill_YY hbY0
  · by_cases hle : t₂ ≤ (mY - 1 - dstar) + t₀
    · have h1 := onXR_shift_neg hn hXR (j := t₀) ht01 ht0d
      have hXc0 : X ⟨dstar + delta₀ + t₂ - t₀, by omega⟩ = .col c₀ := by
        have hY0 : Y ⟨dstar - t₀, by omega⟩ = .col c₀ := by
          have h2 := hbCp0.1 (dstar + delta₀) (by omega) (dstar - t₀) (by omega) (by omega)
          rw [(hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h2
          rcases h2.2.2 with heq | ⟨_, hc⟩ | ⟨h1c, _⟩
          · exfalso; have hd := (hn.hstarY ⟨dstar - t₀, by omega⟩).mp heq.symm; dsimp at hd; omega
          · exact hc
          · exact absurd h1c sym_star_ne_col_r
        rw [hY0] at h1; exact h1
      have hC0 : X ⟨dstar + delta₀ + t₂ - t₀, by omega⟩ = Y ⟨dstar + t₂ - t₀, by omega⟩ :=
        hn.hfc0.2 (dstar + delta₀ + t₂ - t₀) (by omega) (dstar + t₂ - t₀) (by omega) (by omega)
      have hCp : X ⟨dstar + delta₀ + t₂, by omega⟩ = Y ⟨dstar + t₂ - t₀, by omega⟩ := by
        have h2 := hbCp0.1 (dstar + delta₀ + t₂) (by omega) (dstar + t₂ - t₀) (by omega) (by omega)
        rcases h2.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq
        · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t₂, by omega⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarY ⟨dstar + t₂ - t₀, by omega⟩).mp hs; dsimp at hd; omega
      rw [onXR_at hn hXR] at hCp
      rw [hXc0] at hC0
      rw [← hC0] at hCp
      exact hne₂ (sym_col_inj_r hCp)
    · have hgt : (mY - 1 - dstar) + t₀ < t₂ := by omega
      apply kill_YY
      refine ⟨ht01, by omega, ?_, ?_⟩
      · intro j hj
        have h2 := hbCp0.1 (delta₀ + (j + t₀)) (by omega) j (by omega) (by omega)
        have hC0 := (hn.hfc0.2 (delta₀ + (j + t₀)) (by omega) (j + t₀) hj (by omega)).symm
        rw [← hC0] at h2
        refine ⟨h2.2.1, h2.1, ?_⟩
        rcases h2.2.2 with h | ⟨h1s, h2c⟩ | ⟨h1c, h2s⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2c, h1s⟩)
        · exact Or.inr (Or.inl ⟨h2s, h1c⟩)
      · refine ⟨dstar - t₀, by omega, Or.inr ⟨?_, ?_⟩⟩
        · have h2 := hbCp0.1 (delta₀ + dstar) (by omega) (dstar - t₀) (by omega) (by omega)
          rw [(hn.hstarX ⟨delta₀ + dstar, by omega⟩).mpr (by dsimp; omega)] at h2
          rcases h2.2.2 with heq | ⟨_, hc⟩ | ⟨h1c, _⟩
          · exfalso; have hd := (hn.hstarY ⟨dstar - t₀, by omega⟩).mp heq.symm; dsimp at hd; omega
          · exact hc
          · exact absurd h1c sym_star_ne_col_r
        · have hidxY : (⟨dstar - t₀ + t₀, by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidxY]; exact (hn.hstarY ⟨dstar, by omega⟩).mpr rfl
  · by_cases hle : t₂ ≤ mY - 1 - dstar
    · have h1 := onXR_shift_neg hn hXR (j := t₀) ht01 ht0d
      have hX0 : X ⟨dstar + delta₀ - t₀, by omega⟩ = .col c₀ := by
        have h2 := hbCm0.1 (dstar + delta₀ - t₀) (by omega) dstar (by omega) (by omega)
        rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h2
        rcases h2.2.2 with heq | ⟨_, h2s⟩ | ⟨hc, _⟩
        · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t₀, by omega⟩).mp heq; dsimp at hd; omega
        · exact absurd h2s sym_star_ne_col_r
        · exact hc
      have hidx0 : (⟨dstar + delta₀ - t₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar - t₀), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx0, ← rectVcore_eq_X hn (dstar - t₀) (by omega)] at hX0
      rw [hX0] at h1
      have hCm : Y ⟨dstar + t₂, by omega⟩ = X ⟨dstar + delta₀ + t₂ - t₀, by omega⟩ := by
        have h2 := hbCm0.1 (dstar + delta₀ + t₂ - t₀) (by omega) (dstar + t₂) (by omega) (by omega)
        rcases h2.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq.symm
        · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t₂ - t₀, by omega⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarY ⟨dstar + t₂, by omega⟩).mp hs; dsimp at hd; omega
      have hC0 := hn.hfc0.2 (dstar + delta₀ + t₂) (by omega) (dstar + t₂) (by omega) (by omega)
      rw [onXR_at hn hXR] at hC0
      rw [← hC0, h1] at hCm
      exact hne₂ (sym_col_inj_r hCm)
    · have hgt : mY - 1 - dstar < t₂ := by omega
      have hY_c0 : Y ⟨dstar + t₃ - t₀, by omega⟩ = .col c₀ := by
        have h1 := onYR_shift_neg hn hYR (j := t₀) ht01 ht0d
        have h2 := hbCm0.1 (dstar + delta₀ - t₀) (by omega) dstar (by omega) (by omega)
        rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h2
        rcases h2.2.2 with heq | ⟨_, h2s⟩ | ⟨hc, _⟩
        · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t₀, by omega⟩).mp heq; dsimp at hd; omega
        · exact absurd h2s sym_star_ne_col_r
        · have hidx0 : (⟨dstar + delta₀ - t₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar - t₀), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx0, ← rectVcore_eq_X hn (dstar - t₀) (by omega)] at hc
          rw [hc] at h1
          exact h1
      have hCm : X ⟨dstar + delta₀ + t₃ - t₀, by omega⟩ = Y ⟨dstar + t₃, by omega⟩ := by
        have h2 := hbCm0.1 (dstar + delta₀ + t₃ - t₀) (by omega) (dstar + t₃) (by omega) (by omega)
        rcases h2.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq
        · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t₃ - t₀, by omega⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarY ⟨dstar + t₃, by omega⟩).mp hs; dsimp at hd; omega
      have hC0 := hn.hfc0.2 (dstar + delta₀ + t₃ - t₀) (by omega) (dstar + t₃ - t₀) (by omega) (by omega)
      rw [onYR_at hn hYR] at hCm
      rw [hCm, hY_c0] at hC0
      exact hne₃ (sym_col_inj_r hC0)

private theorem vcore_right_3_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (h12 : VcoreRightTwoClose Y dstar a b d₁)
    (h23 : VcoreRightTwoClose Y dstar b c d₂)
    (h13 : VcoreRightTwoClose Y dstar a c (d₁ + d₂))
    (hab : a ≠ b) : False := by
  have hmY := h12.hmY
  have hd1p := h12.hd_pos; have hd2p := h23.hd_pos; have hd13l := h13.hd_le
  have hp := h12.hper (dstar - (d₁ + d₂)) (by omega)
  have hidx : (⟨dstar - (d₁ + d₂) + d₁, by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h13.ha, hidx, h23.ha] at hp
  exact hab (sym_col_inj_r hp)

private theorem vcore_left_3_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (h12 : VcoreLeftTwoClose Y dstar a b d₁)
    (h23 : VcoreLeftTwoClose Y dstar b c d₂)
    (h13 : VcoreLeftTwoClose Y dstar a c (d₁ + d₂))
    (hab : a ≠ b) : False := by
  have hmY := h12.hmY
  have hd1p := h12.hd_pos; have hd2p := h23.hd_pos; have hd13l := h13.hd_le
  have hs := h12.hstep (d₁ + d₂) (by omega) hd13l
  have hidx : (⟨dstar + (d₁ + d₂) - d₁, by omega⟩ : Fin mY) = ⟨dstar + d₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h13.ha, hidx, h23.ha] at hs
  exact hab (sym_col_inj_r hs)

/-- Helper for `rect_short_blocks1X_false`: if `OnYR a ta` (`YX(ra)`) and `OnYR b tb` (`YX(rb)`)
    with `ra ≤ rb`, then `ta` and `tb` lie within `t₀ ≤ dstar`, contradicting `vcore_right_forbids_short`. -/
private theorem rect_short_blocks1X_yx_le {mX mY q dstar delta₀ t₀ tx ty rx ry : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hbX0 : Blocks1 X c₀ t₀)
    (hbX_step : ∀ (i : Nat) (hi : i + t₀ < mX), i ≠ dstar + delta₀ → i + t₀ ≠ dstar + delta₀ →
      X ⟨i, by omega⟩ = X ⟨i + t₀, hi⟩)
    (hbX_m : X ⟨dstar + delta₀ - t₀, by have := hn.hmX; have := hn.hdelta_le; omega⟩ = .col c₀)
    (hx0 : x ≠ c₀) (hy0 : y ≠ c₀) (hxy : x ≠ y)
    (hYRx : OnYR X Y dstar delta₀ x tx) (hYRy : OnYR X Y dstar delta₀ y ty)
    (hfmx : FullMatchCross X Y (-(rx : Int)))
    (hrxmin : mY - (dstar + delta₀) ≤ rx) (hrxle : rx ≤ dstar + tx) (hrxlt : dstar + tx < rx + t₀)
    (hryle : ry ≤ dstar + ty) (hrxry : rx ≤ ry) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have htx1 := hYRx.1; have htxR := hYRx.2.1
  have hty1 := hYRy.1; have htyR := hYRy.2.1
  have hYc0 : Y ⟨dstar + ty - t₀, by omega⟩ = .col c₀ := by
    have h1 := onYR_shift_neg hn hYRy (j := t₀) ht01 ht0d
    rw [rectVcore_eq_X hn (dstar - t₀) (by omega)] at h1
    have hidx0 : (⟨delta₀ + (dstar - t₀), by omega⟩ : Fin mX) = ⟨dstar + delta₀ - t₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx0, hbX_m] at h1
    exact h1
  have hlt_r : dstar + ty < rx + t₀ := by
    apply Classical.byContradiction
    intro hge
    have hC_1 := hfmx.2 (dstar + ty - rx) (by omega) (dstar + ty) (by omega) (by omega)
    have hC_2 := hfmx.2 (dstar + ty - rx - t₀) (by omega) (dstar + ty - t₀) (by omega) (by omega)
    have hs := hbX_step (dstar + ty - rx - t₀) (by omega) (by omega) (by omega)
    have hidx : (⟨dstar + ty - rx - t₀ + t₀, by omega⟩ : Fin mX) = ⟨dstar + ty - rx, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hC_1, hC_2, onYR_at hn hYRy, hYc0] at hs
    exact hy0 (sym_col_inj_r hs).symm
  by_cases heq : tx = ty
  · subst heq
    have hca := onYR_at hn hYRx; rw [onYR_at hn hYRy] at hca
    exact hxy (sym_col_inj_r hca.symm)
  · by_cases hlt : tx < ty
    · exact vcore_right_forbids_short (onYR_two_close hn hYRx hYRy hlt (by omega))
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d (Or.inl hbX0)) hx0.symm hy0.symm
    · have hgt : ty < tx := by omega
      exact vcore_right_forbids_short (onYR_two_close hn hYRy hYRx hgt (by omega))
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d (Or.inl hbX0)) hy0.symm hx0.symm

/-- If `1 ≤ t₀ ≤ dstar` and `Blocks1 X c₀ t₀` holds, contradiction with the 3 other blocking colours. -/
private theorem rect_short_blocks1X_false {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hbX0 : Blocks1 X c₀ t₀) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hbX_step : ∀ (i : Nat) (hi : i + t₀ < mX), i ≠ dstar + delta₀ → i + t₀ ≠ dstar + delta₀ →
      X ⟨i, by omega⟩ = X ⟨i + t₀, hi⟩ := by
    intro i hi hne1 hne2
    have h1 := hbX0.2.2.1 i hi
    rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have hd := (hn.hstarX ⟨i, by omega⟩).mp hs; dsimp at hd; omega
    · exfalso; have hd := (hn.hstarX ⟨i + t₀, hi⟩).mp hs; dsimp at hd; omega
  have hbX_m : X ⟨dstar + delta₀ - t₀, by omega⟩ = .col c₀ := by
    have h1 := hbX0.2.2.1 (dstar + delta₀ - t₀) (by omega)
    have hidx : (⟨dstar + delta₀ - t₀ + t₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, (hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, hs⟩ | ⟨hc, _⟩
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ - t₀, by omega⟩).mp heq; dsimp at hd; omega
    · exact absurd hs sym_star_ne_col_r
    · exact hc
  have hbX_p : X ⟨dstar + delta₀ + t₀, by omega⟩ = .col c₀ := by
    have h1 := hbX0.2.2.1 (dstar + delta₀) (by omega)
    rw [(hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h1
    rcases h1.2.2 with heq | ⟨_, hc⟩ | ⟨hs, _⟩
    · exfalso; have hd := (hn.hstarX ⟨dstar + delta₀ + t₀, by omega⟩).mp heq.symm; dsimp at hd; omega
    · exact hc
    · exact absurd hs sym_star_ne_col_r
  have no_XL : ∀ {c : Fin q} {t : Nat}, c ≠ c₀ → OnXL X Y dstar delta₀ c t → False := by
    intro c t hne hXL
    have ht1 := hXL.1; have htL := hXL.2.1
    let k := dstar + delta₀ - t + t₀
    have hk_eq : X ⟨k, by omega⟩ = .col c := by
      have hs := hbX_step (dstar + delta₀ - t) (by omega) (by omega) (by omega)
      rw [onXL_at hn hXL] at hs
      exact hs.symm
    rcases hXL.2.2 with hbX | hbCm
    · have h1 := hbX.2.2.1 k (by omega)
      have hidx : (⟨k + t, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₀, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx, hbX_p, hk_eq] at h1
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hne (sym_col_inj_r heq)
      · exact absurd hs sym_col_ne_star_r
      · exact absurd hs sym_col_ne_star_r
    · have h1 := hbCm.1 k (by omega) (dstar + t₀) (by omega) (by dsimp [k]; omega)
      rw [hk_eq, rectVcore_eq_X hn (dstar + t₀) (by omega)] at h1
      have hidx : (⟨delta₀ + (dstar + t₀), by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hbX_p] at h1
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hne (sym_col_inj_r heq)
      · exact absurd hs sym_col_ne_star_r
      · exact absurd hs sym_col_ne_star_r
  have no_XR : ∀ {c : Fin q} {t : Nat}, c ≠ c₀ → OnXR X Y dstar delta₀ c t → False := by
    intro c t hne hXR
    have ht1 := hXR.1; have htR := hXR.2.1
    have h1 := hbX_step (dstar + delta₀ + t - t₀) (by omega) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ + t - t₀ + t₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onXR_at hn hXR] at h1
    have h2 := onXR_shift_neg hn hXR (j := t₀) ht01 ht0d
    rw [rectVcore_eq_X hn (dstar - t₀) (by omega)] at h2
    have hidx0 : (⟨delta₀ + (dstar - t₀), by omega⟩ : Fin mX) = ⟨dstar + delta₀ - t₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx0, hbX_m, h1] at h2
    exact hne (sym_col_inj_r h2)
  have analyze_YR : ∀ {c : Fin q}, c ≠ c₀ → (c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      ∃ t : Nat, OnYR X Y dstar delta₀ c t ∧
        (mY - 1 - dstar ≤ dstar + t ∨
          ∃ r : Nat, FullMatchCross X Y (-(r : Int)) ∧
            mY - (dstar + delta₀) ≤ r ∧ r ≤ dstar + t ∧ dstar + t < r + t₀) := by
    intro c hne hc_mem hbc
    rcases rect_blocks2_to_disp hn hbc with ⟨t, ht1, _, hdisp⟩
    have ht_long : dstar + 1 ≤ t := by
      by_cases hle : t ≤ dstar
      · exact absurd (rect_short_disp_at_most_one hn ht01 ht0d ht1 hle (Or.inl hbX0) hdisp) hne.symm
      · omega
    have hYR : OnYR X Y dstar delta₀ c t := by
      rcases rect_disp_long_to_side hn ht_long hdisp with hXL | hXR | hYR
      · exact absurd hXL (no_XL hne)
      · exact absurd hXR (no_XR hne)
      · exact hYR
    have htR := hYR.2.1
    have hYc0 : Y ⟨dstar + t - t₀, by omega⟩ = .col c₀ := by
      have h1 := onYR_shift_neg hn hYR (j := t₀) ht01 ht0d
      rw [rectVcore_eq_X hn (dstar - t₀) (by omega)] at h1
      have hidx0 : (⟨delta₀ + (dstar - t₀), by omega⟩ : Fin mX) = ⟨dstar + delta₀ - t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx0, hbX_m] at h1
      exact h1
    have hge_mX : mX ≤ delta₀ + (dstar + t) := by
      apply Classical.byContradiction
      intro hlt
      have hC0_1 := hn.hfc0.2 (delta₀ + (dstar + t)) (by omega) (dstar + t) (by omega) (by omega)
      have hC0_2 := hn.hfc0.2 (delta₀ + (dstar + t) - t₀) (by omega) (dstar + t - t₀) (by omega) (by omega)
      have hs := hbX_step (delta₀ + (dstar + t) - t₀) (by omega) (by omega) (by omega)
      have hidx : (⟨delta₀ + (dstar + t) - t₀ + t₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + t), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hC0_1, hC0_2, onYR_at hn hYR, hYc0] at hs
      exact hne (sym_col_inj_r hs).symm
    have hreach := hn.hreach (.inr ⟨dstar + t, by omega⟩) (by
      dsimp [pairAt]; rw [onYR_at hn hYR]
      rcases hc_mem with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl)))
    refine ⟨t, hYR, ?_⟩
    cases hreach with
    | shell _ _ hd =>
      dsimp [vslotDist2, slotDist] at hd
      exact Or.inl (by omega)
    | step u _ _ hedge _ =>
      rcases hedge with ⟨i₁, i₂, p, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · cases h
      · cases h
      · have hjv : j₂.val = dstar + t := (congrArg Fin.val (Sum.inr.inj hv)).symm
        have hp_le := rect_no_wide_yy hn hp0 hfmY
        exact Or.inl (by omega)
      · have hjv : j₁.val = dstar + t := (congrArg Fin.val (Sum.inr.inj hv)).symm
        have hp_le := rect_no_wide_yy hn hp0 hfmY
        have hj2_lt := j₂.isLt
        omega
      · have hjv : j.val = dstar + t := (congrArg Fin.val (Sum.inr.inj hv)).symm
        by_cases hdeq : delta = (delta₀ : Int)
        · have hi_lt := i.isLt
          omega
        · by_cases hdgt : (delta₀ : Int) < delta
          · have hbd := rect_no_wide_xy_pos hn hdgt hfmC
            omega
          · by_cases hnn : 0 ≤ delta
            · exact absurd hfmC (rect_no_small_xy hn hnn (by omega))
            · let r := (-delta).toNat
              have hr0 : 0 < r := by dsimp [r]; omega
              have hdeq' : delta = -(r : Int) := by dsimp [r]; omega
              rw [hdeq'] at hfmC hrel
              have ⟨_, hr_bd⟩ := rect_yx_bounds hn hr0 hfmC
              have hi_eq : i.val + r = dstar + t := by omega
              by_cases hilt : t₀ ≤ i.val
              · exfalso
                have hC_1 := hfmC.2 i.val i.isLt (dstar + t) (by omega) (by omega)
                have hC_2 := hfmC.2 (i.val - t₀) (by omega) (dstar + t - t₀) (by omega) (by omega)
                have hs := hbX_step (i.val - t₀) (by omega) (by omega) (by omega)
                have hidx : (⟨i.val - t₀ + t₀, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
                rw [hidx, hC_1, hC_2, onYR_at hn hYR, hYc0] at hs
                exact hne (sym_col_inj_r hs).symm
              · exact Or.inr ⟨r, hfmC, hr_bd, by omega, by omega⟩
      · cases hv
  rcases analyze_YR hn.h01.symm (Or.inl rfl) hn.hb1 with ⟨t₁, hYR1, hr1⟩
  rcases analyze_YR hn.h02.symm (Or.inr (Or.inl rfl)) hn.hb2 with ⟨t₂, hYR2, hr2⟩
  rcases analyze_YR hn.h03.symm (Or.inr (Or.inr rfl)) hn.hb3 with ⟨t₃, hYR3, hr3⟩
  have close_pair : ∀ {a b : Fin q} {ta tb : Nat},
      a ≠ c₀ → b ≠ c₀ → a ≠ b →
      OnYR X Y dstar delta₀ a ta → OnYR X Y dstar delta₀ b tb →
      (ta < tb → tb - ta ≤ dstar) → (tb < ta → ta - tb ≤ dstar) → False := by
    intro a b ta tb ha0 hb0 hab hYRa hYRb hlt1 hlt2
    by_cases heq : ta = tb
    · subst heq
      have hca := onYR_at hn hYRa
      rw [onYR_at hn hYRb] at hca
      exact hab (sym_col_inj_r hca.symm)
    · by_cases hlt : ta < tb
      · exact vcore_right_forbids_short (onYR_two_close hn hYRa hYRb hlt (hlt1 hlt))
          hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d (Or.inl hbX0)) ha0.symm hb0.symm
      · have hgt : tb < ta := by omega
        exact vcore_right_forbids_short (onYR_two_close hn hYRb hYRa hgt (hlt2 hgt))
          hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d (Or.inl hbX0)) hb0.symm ha0.symm
  have close_yx : ∀ {a b : Fin q} {ta tb ra rb : Nat},
      a ≠ c₀ → b ≠ c₀ → a ≠ b →
      OnYR X Y dstar delta₀ a ta → OnYR X Y dstar delta₀ b tb →
      FullMatchCross X Y (-(ra : Int)) → mY - (dstar + delta₀) ≤ ra → ra ≤ dstar + ta → dstar + ta < ra + t₀ →
      FullMatchCross X Y (-(rb : Int)) → mY - (dstar + delta₀) ≤ rb → rb ≤ dstar + tb → dstar + tb < rb + t₀ →
      False := by
    intro a b ta tb ra rb ha0 hb0 hab hYRa hYRb hfma hramin hrale hralt hfmb hrbmin hrble hrblt
    rcases Nat.le_total ra rb with hle | hle
    · exact rect_short_blocks1X_yx_le hn ht01 ht0d hbX0 hbX_step hbX_m ha0 hb0 hab
        hYRa hYRb hfma hramin hrale hralt hrble hle
    · exact rect_short_blocks1X_yx_le hn ht01 ht0d hbX0 hbX_step hbX_m hb0 ha0 hab.symm
        hYRb hYRa hfmb hrbmin hrble hrblt hrale hle
  rcases hr1 with hs1 | ⟨r₁, hfm1, hr1m, hr1l, hr1u⟩
  · rcases hr2 with hs2 | ⟨r₂, hfm2, hr2m, hr2l, hr2u⟩
    · have := hYR1.2.1; have := hYR2.2.1
      exact close_pair hn.h01.symm hn.h02.symm hn.h12 hYR1 hYR2 (fun _ => by omega) (fun _ => by omega)
    · rcases hr3 with hs3 | ⟨r₃, hfm3, hr3m, hr3l, hr3u⟩
      · have := hYR1.2.1; have := hYR3.2.1
        exact close_pair hn.h01.symm hn.h03.symm hn.h13 hYR1 hYR3 (fun _ => by omega) (fun _ => by omega)
      · exact close_yx hn.h02.symm hn.h03.symm hn.h23 hYR2 hYR3 hfm2 hr2m hr2l hr2u hfm3 hr3m hr3l hr3u
  · rcases hr2 with hs2 | ⟨r₂, hfm2, hr2m, hr2l, hr2u⟩
    · rcases hr3 with hs3 | ⟨r₃, hfm3, hr3m, hr3l, hr3u⟩
      · have := hYR2.2.1; have := hYR3.2.1
        exact close_pair hn.h02.symm hn.h03.symm hn.h23 hYR2 hYR3 (fun _ => by omega) (fun _ => by omega)
      · exact close_yx hn.h01.symm hn.h03.symm hn.h13 hYR1 hYR3 hfm1 hr1m hr1l hr1u hfm3 hr3m hr3l hr3u
    · exact close_yx hn.h01.symm hn.h02.symm hn.h12 hYR1 hYR2 hfm1 hr1m hr1l hr1u hfm2 hr2m hr2l hr2u

private theorem rect_short_forbids_both_right {mX mY q dstar delta₀ t₀ t₂ t₃ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₂ a₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : RectBlocksDisp11 X Y delta₀ c₀ t₀)
    (hXR : OnXR X Y dstar delta₀ a₂ t₂) (hne₂ : a₂ ≠ c₀)
    (hYR : OnYR X Y dstar delta₀ a₃ t₃) (hne₃ : a₃ ≠ c₀) : False := by
  by_cases hX : Blocks1 X c₀ t₀
  · exact rect_short_blocks1X_false hn ht01 ht0d hX
  · exact rect_short_forbids_both_right_aux hn ht01 ht0d hX hb0 hXR hne₂ hYR hne₃

private theorem rect_short_forbids_2XR {mX mY q dstar delta₀ t₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ha : OnXR X Y dstar delta₀ a t₁) (hb : OnXR X Y dstar delta₀ b t₂)
    (hna : a ≠ s₀) (hnb : b ≠ s₀) (hab : a ≠ b) (hclose : t₂ - t₁ ≤ dstar ∧ t₁ - t₂ ≤ dstar) : False := by
  by_cases heq : t₁ = t₂
  · subst heq; have h1 := onXR_at hn ha; rw [onXR_at hn hb] at h1; exact hab (sym_col_inj_r h1.symm)
  · by_cases hlt : t₁ < t₂
    · exact vcore_right_forbids_short (onXR_two_close hn ha hb hlt hclose.1)
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hb0) hna.symm hnb.symm
    · have hgt : t₂ < t₁ := by omega
      exact vcore_right_forbids_short (onXR_two_close hn hb ha hgt hclose.2)
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hb0) hnb.symm hna.symm

private theorem rect_short_forbids_2YR {mX mY q dstar delta₀ t₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ha : OnYR X Y dstar delta₀ a t₁) (hb : OnYR X Y dstar delta₀ b t₂)
    (hna : a ≠ s₀) (hnb : b ≠ s₀) (hab : a ≠ b) (hclose : t₂ - t₁ ≤ dstar ∧ t₁ - t₂ ≤ dstar) : False := by
  by_cases heq : t₁ = t₂
  · subst heq; have h1 := onYR_at hn ha; rw [onYR_at hn hb] at h1; exact hab (sym_col_inj_r h1.symm)
  · by_cases hlt : t₁ < t₂
    · exact vcore_right_forbids_short (onYR_two_close hn ha hb hlt hclose.1)
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hb0) hna.symm hnb.symm
    · have hgt : t₂ < t₁ := by omega
      exact vcore_right_forbids_short (onYR_two_close hn hb ha hgt hclose.2)
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hb0) hnb.symm hna.symm

private theorem rect_short_forbids_2XL {mX mY q dstar delta₀ t₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ha : OnXL X Y dstar delta₀ a t₁) (hb : OnXL X Y dstar delta₀ b t₂)
    (hna : a ≠ s₀) (hnb : b ≠ s₀) (hab : a ≠ b) (hclose : t₂ - t₁ ≤ dstar ∧ t₁ - t₂ ≤ dstar) : False := by
  by_cases heq : t₁ = t₂
  · subst heq; have h1 := onXL_at hn ha; rw [onXL_at hn hb] at h1; exact hab (sym_col_inj_r h1.symm)
  · by_cases hlt : t₁ < t₂
    · exact vcore_left_forbids_short (onXL_two_close hn ha hb hlt hclose.1)
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hb0) hna.symm hnb.symm
    · have hgt : t₂ < t₁ := by omega
      exact vcore_left_forbids_short (onXL_two_close hn hb ha hgt hclose.2)
        hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hb0) hnb.symm hna.symm

private theorem onXR_3_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnXR X Y dstar delta₀ a ta) (hb : OnXR X Y dstar delta₀ b tb) (hc : OnXR X Y dstar delta₀ c tc)
    (hwab : tb - ta ≤ dstar ∧ ta - tb ≤ dstar)
    (hwac : tc - ta ≤ dstar ∧ ta - tc ≤ dstar)
    (hwbc : tc - tb ≤ dstar ∧ tb - tc ≤ dstar) : False := by
  have step3 : ∀ {x y z : Fin q} {tx ty tz : Nat},
      x ≠ y → OnXR X Y dstar delta₀ x tx → OnXR X Y dstar delta₀ y ty → OnXR X Y dstar delta₀ z tz →
      tx < ty → ty < tz → tz - tx ≤ dstar → False := by
    intro x y z tx ty tz hxy hx hy hz h12 h23 h13
    have h12' := onXR_two_close hn hx hy h12 (by omega)
    have h23' := onXR_two_close hn hy hz h23 (by omega)
    have h13' := onXR_two_close hn hx hz (by omega) h13
    rw [show tz - tx = (ty - tx) + (tz - ty) by omega] at h13'
    exact vcore_right_3_contra h12' h23' h13' hxy
  have ne_t : ∀ {x y : Fin q} {t : Nat}, x ≠ y → OnXR X Y dstar delta₀ x t → OnXR X Y dstar delta₀ y t → False := by
    intro x y t hxy hx hy; have h := onXR_at hn hx; rw [onXR_at hn hy] at h; exact hxy (sym_col_inj_r h.symm)
  rcases Nat.lt_trichotomy ta tb with hab_t | rfl | hba_t
  · rcases Nat.lt_trichotomy tb tc with hbc_t | rfl | hcb_t
    · exact step3 hab ha hb hc hab_t hbc_t hwac.1
    · exact ne_t hbc hb hc
    · rcases Nat.lt_trichotomy ta tc with hac_t | rfl | hca_t
      · exact step3 hac ha hc hb hac_t hcb_t hwab.1
      · exact ne_t hac ha hc
      · exact step3 hac.symm hc ha hb hca_t hab_t hwbc.2
  · exact ne_t hab ha hb
  · rcases Nat.lt_trichotomy ta tc with hac_t | rfl | hca_t
    · exact step3 hab.symm hb ha hc hba_t hac_t hwbc.1
    · exact ne_t hac ha hc
    · rcases Nat.lt_trichotomy tb tc with hbc_t | rfl | hcb_t
      · exact step3 hbc hb hc ha hbc_t hca_t hwab.2
      · exact ne_t hbc hb hc
      · exact step3 hbc.symm hc hb ha hcb_t hba_t hwac.2

private theorem onYR_3_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnYR X Y dstar delta₀ a ta) (hb : OnYR X Y dstar delta₀ b tb) (hc : OnYR X Y dstar delta₀ c tc)
    (hwab : tb - ta ≤ dstar ∧ ta - tb ≤ dstar)
    (hwac : tc - ta ≤ dstar ∧ ta - tc ≤ dstar)
    (hwbc : tc - tb ≤ dstar ∧ tb - tc ≤ dstar) : False := by
  have step3 : ∀ {x y z : Fin q} {tx ty tz : Nat},
      x ≠ y → OnYR X Y dstar delta₀ x tx → OnYR X Y dstar delta₀ y ty → OnYR X Y dstar delta₀ z tz →
      tx < ty → ty < tz → tz - tx ≤ dstar → False := by
    intro x y z tx ty tz hxy hx hy hz h12 h23 h13
    have h12' := onYR_two_close hn hx hy h12 (by omega)
    have h23' := onYR_two_close hn hy hz h23 (by omega)
    have h13' := onYR_two_close hn hx hz (by omega) h13
    rw [show tz - tx = (ty - tx) + (tz - ty) by omega] at h13'
    exact vcore_right_3_contra h12' h23' h13' hxy
  have ne_t : ∀ {x y : Fin q} {t : Nat}, x ≠ y → OnYR X Y dstar delta₀ x t → OnYR X Y dstar delta₀ y t → False := by
    intro x y t hxy hx hy; have h := onYR_at hn hx; rw [onYR_at hn hy] at h; exact hxy (sym_col_inj_r h.symm)
  rcases Nat.lt_trichotomy ta tb with hab_t | rfl | hba_t
  · rcases Nat.lt_trichotomy tb tc with hbc_t | rfl | hcb_t
    · exact step3 hab ha hb hc hab_t hbc_t hwac.1
    · exact ne_t hbc hb hc
    · rcases Nat.lt_trichotomy ta tc with hac_t | rfl | hca_t
      · exact step3 hac ha hc hb hac_t hcb_t hwab.1
      · exact ne_t hac ha hc
      · exact step3 hac.symm hc ha hb hca_t hab_t hwbc.2
  · exact ne_t hab ha hb
  · rcases Nat.lt_trichotomy ta tc with hac_t | rfl | hca_t
    · exact step3 hab.symm hb ha hc hba_t hac_t hwbc.1
    · exact ne_t hac ha hc
    · rcases Nat.lt_trichotomy tb tc with hbc_t | rfl | hcb_t
      · exact step3 hbc hb hc ha hbc_t hca_t hwab.2
      · exact ne_t hbc hb hc
      · exact step3 hbc.symm hc hb ha hcb_t hba_t hwac.2

private theorem onXL_3_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnXL X Y dstar delta₀ a ta) (hb : OnXL X Y dstar delta₀ b tb) (hc : OnXL X Y dstar delta₀ c tc)
    (hwab : tb - ta ≤ dstar ∧ ta - tb ≤ dstar)
    (hwac : tc - ta ≤ dstar ∧ ta - tc ≤ dstar)
    (hwbc : tc - tb ≤ dstar ∧ tb - tc ≤ dstar) : False := by
  have step3 : ∀ {x y z : Fin q} {tx ty tz : Nat},
      x ≠ y → OnXL X Y dstar delta₀ x tx → OnXL X Y dstar delta₀ y ty → OnXL X Y dstar delta₀ z tz →
      tx < ty → ty < tz → tz - tx ≤ dstar → False := by
    intro x y z tx ty tz hxy hx hy hz h12 h23 h13
    have h12' := onXL_two_close hn hx hy h12 (by omega)
    have h23' := onXL_two_close hn hy hz h23 (by omega)
    have h13' := onXL_two_close hn hx hz (by omega) h13
    rw [show tz - tx = (ty - tx) + (tz - ty) by omega] at h13'
    exact vcore_left_3_contra h12' h23' h13' hxy
  have ne_t : ∀ {x y : Fin q} {t : Nat}, x ≠ y → OnXL X Y dstar delta₀ x t → OnXL X Y dstar delta₀ y t → False := by
    intro x y t hxy hx hy; have h := onXL_at hn hx; rw [onXL_at hn hy] at h; exact hxy (sym_col_inj_r h.symm)
  rcases Nat.lt_trichotomy ta tb with hab_t | rfl | hba_t
  · rcases Nat.lt_trichotomy tb tc with hbc_t | rfl | hcb_t
    · exact step3 hab ha hb hc hab_t hbc_t hwac.1
    · exact ne_t hbc hb hc
    · rcases Nat.lt_trichotomy ta tc with hac_t | rfl | hca_t
      · exact step3 hac ha hc hb hac_t hcb_t hwab.1
      · exact ne_t hac ha hc
      · exact step3 hac.symm hc ha hb hca_t hab_t hwbc.2
  · exact ne_t hab ha hb
  · rcases Nat.lt_trichotomy ta tc with hac_t | rfl | hca_t
    · exact step3 hab.symm hb ha hc hba_t hac_t hwbc.1
    · exact ne_t hac ha hc
    · rcases Nat.lt_trichotomy tb tc with hbc_t | rfl | hcb_t
      · exact step3 hbc hb hc ha hbc_t hca_t hwab.2
      · exact ne_t hbc hb hc
      · exact step3 hbc.symm hc hb ha hcb_t hba_t hwac.2

private theorem pigeonhole_4_2 {q : Nat} {c₀ c₁ c₂ c₃ : Fin q}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    {P Q : Fin q → Prop}
    (h0 : P c₀ ∨ Q c₀) (h1 : P c₁ ∨ Q c₁) (h2 : P c₂ ∨ Q c₂) (h3 : P c₃ ∨ Q c₃)
    (hP3 : ∀ a b c : Fin q, a ≠ b → a ≠ c → b ≠ c → P a → P b → P c → False)
    (hQ3 : ∀ a b c : Fin q, a ≠ b → a ≠ c → b ≠ c → Q a → Q b → Q c → False)
    (hPQ22 : ∀ a b c d : Fin q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      P a → P b → Q c → Q d → False) : False := by
  rcases h0 with hp0 | hq0
  · rcases h1 with hp1 | hq1
    · rcases h2 with hp2 | hq2
      · exact hP3 c₀ c₁ c₂ hc01 hc02 hc12 hp0 hp1 hp2
      · rcases h3 with hp3 | hq3
        · exact hP3 c₀ c₁ c₃ hc01 hc03 hc13 hp0 hp1 hp3
        · exact hPQ22 c₀ c₁ c₂ c₃ hc01 hc02 hc03 hc12 hc13 hc23 hp0 hp1 hq2 hq3
    · rcases h2 with hp2 | hq2
      · rcases h3 with hp3 | hq3
        · exact hP3 c₀ c₂ c₃ hc02 hc03 hc23 hp0 hp2 hp3
        · exact hPQ22 c₀ c₂ c₁ c₃ hc02 hc01 hc03 hc12.symm hc23 hc13 hp0 hp2 hq1 hq3
      · rcases h3 with hp3 | hq3
        · exact hPQ22 c₀ c₃ c₁ c₂ hc03 hc01 hc02 hc13.symm hc23.symm hc12 hp0 hp3 hq1 hq2
        · exact hQ3 c₁ c₂ c₃ hc12 hc13 hc23 hq1 hq2 hq3
  · rcases h1 with hp1 | hq1
    · rcases h2 with hp2 | hq2
      · rcases h3 with hp3 | hq3
        · exact hP3 c₁ c₂ c₃ hc12 hc13 hc23 hp1 hp2 hp3
        · exact hPQ22 c₁ c₂ c₀ c₃ hc12 hc01.symm hc13 hc02.symm hc23 hc03 hp1 hp2 hq0 hq3
      · rcases h3 with hp3 | hq3
        · exact hPQ22 c₁ c₃ c₀ c₂ hc13 hc01.symm hc12 hc03.symm hc23.symm hc02 hp1 hp3 hq0 hq2
        · exact hQ3 c₀ c₂ c₃ hc02 hc03 hc23 hq0 hq2 hq3
    · rcases h2 with hp2 | hq2
      · rcases h3 with hp3 | hq3
        · exact hPQ22 c₂ c₃ c₀ c₁ hc23 hc02.symm hc12.symm hc03.symm hc13.symm hc01 hp2 hp3 hq0 hq1
        · exact hQ3 c₀ c₁ c₃ hc01 hc03 hc13 hq0 hq1 hq3
      · exact hQ3 c₀ c₁ c₂ hc01 hc02 hc12 hq0 hq1 hq2

/-! ### Part 4: Case 0 (`delta₀ = 0 ∧ mY < mX`) -/

private theorem rect_case0_reach2 {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar 0 c₀ c₁ c₂ c₃) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u →
      match u with
      | .inl i => i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val ∨ (i.val < mY ∧ mY - 1 - dstar ≤ i.val)
      | .inr j => j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val := by
  have hmX := hn.hmX; have hmY := hn.hmY
  have hmY_lt : mY < mX := hn.hdelta0_lt rfl
  have hmY_le : mY ≤ mX := by omega
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hd
      by_cases hi : i.val ≤ dstar
      · exact Or.inl hi
      · exact Or.inr (Or.inl (by omega))
    | inr j =>
      dsimp [vslotDist2, slotDist] at hd
      by_cases hj : j.val ≤ dstar
      · exact Or.inl hj
      · exact Or.inr (by omega)
  | step u v _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · subst hu hv
      have ⟨hL, hR⟩ := rect_xx_bounds hn hp0 hfmX
      have : mX - 1 - dstar ≤ i₂.val := by omega
      exact Or.inr (Or.inl this)
    · subst hu hv
      have ⟨hL, hR⟩ := rect_xx_bounds hn hp0 hfmX
      have hi2_lt := i₂.isLt
      exact Or.inl (by omega)
    · subst hu hv
      have hp_bd := rect_no_wide_yy hn hp0 hfmY
      exact Or.inr (by omega)
    · subst hu hv
      have hp_bd := rect_no_wide_yy hn hp0 hfmY
      have hj2_lt := j₂.isLt
      exact Or.inl (by omega)
    · subst hu hv
      by_cases hdeq : delta = 0
      · have hij : i.val = j.val := by omega
        dsimp at ih
        rcases ih with hi | hi | ⟨_, hi⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · by_cases hdgt : (0 : Int) < delta
        · have hbd := rect_no_wide_xy_pos hn hdgt hfmC
          have hi_lt := i.isLt
          exact Or.inl (by omega)
        · let r := (-delta).toNat
          have hr0 : 0 < r := by dsimp [r]; omega
          have hdeq' : delta = -(r : Int) := by dsimp [r]; omega
          rw [hdeq'] at hfmC hrel
          have ⟨_, hr_bd⟩ := rect_yx_bounds hn hr0 hfmC
          exact Or.inr (by omega)
    · subst hu hv
      by_cases hdeq : delta = 0
      · have hij : i.val = j.val := by omega
        dsimp at ih
        rcases ih with hj | hj
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · by_cases hdgt : (0 : Int) < delta
        · have hbd := rect_no_wide_xy_pos hn hdgt hfmC
          exact Or.inr (Or.inl (by omega))
        · let r := (-delta).toNat
          have hr0 : 0 < r := by dsimp [r]; omega
          have hdeq' : delta = -(r : Int) := by dsimp [r]; omega
          rw [hdeq'] at hfmC hrel
          have ⟨_, hr_bd⟩ := rect_yx_bounds hn hr0 hfmC
          have hj_lt := j.isLt
          exact Or.inl (by omega)

private theorem onXR_to_onYR_delta0 {mX mY q dstar t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar 0 c₀ c₁ c₂ c₃)
    (hXR : OnXR X Y dstar 0 c t) (hle : t ≤ mY - 1 - dstar) :
    OnYR X Y dstar 0 c t := by
  have hmX := hn.hmX; have hmY := hn.hmY
  have hmY_lt : mY < mX := hn.hdelta0_lt rfl
  have hmY_le : mY ≤ mX := by omega
  have ht1 := hXR.1
  refine ⟨ht1, hle, ?_⟩
  rcases hXR.2.2 with hbX | hbCp
  · refine Or.inl ⟨hbX.1, by omega, ?_, ?_⟩
    · intro j hj
      have h1 := hbX.2.2.1 j (by omega)
      have hC1 := hn.hfc0.2 j (by omega) j (by omega) (by omega)
      have hC2 := hn.hfc0.2 (j + t) (by omega) (j + t) hj (by omega)
      rw [← hC1, ← hC2]; exact h1
    · refine ⟨dstar, by omega, Or.inl ⟨(hn.hstarY ⟨dstar, by omega⟩).mpr rfl, ?_⟩⟩
      have hC := hn.hfc0.2 (dstar + t) (by omega) (dstar + t) (by omega) (by omega)
      rw [← hC]; exact onXR_at hn ⟨ht1, hXR.2.1, Or.inl hbX⟩
  · refine Or.inr ⟨?_, ?_⟩
    · intro x hx y hy hrel
      have hxy : x + t = y := by omega
      have hC1 := hn.hfc0.2 x (by omega) x (by omega) (by omega)
      have hC2 := hn.hfc0.2 y (by omega) y hy (by omega)
      have h1 := hbCp.1 y (by omega) x (by omega) (by omega)
      rw [hC1, ← hC2]
      refine ⟨h1.2.1, h1.1, ?_⟩
      rcases h1.2.2 with h | ⟨hs, hc⟩ | ⟨hc, hs⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨hc, hs⟩)
      · exact Or.inr (Or.inl ⟨hs, hc⟩)
    · refine ⟨dstar, by omega, dstar + t, by omega, by omega,
        Or.inl ⟨(hn.hstarX ⟨dstar, by omega⟩).mpr rfl, ?_⟩⟩
      have hC := hn.hfc0.2 (dstar + t) (by omega) (dstar + t) (by omega) (by omega)
      rw [← hC]; exact onXR_at hn ⟨ht1, hXR.2.1, Or.inr hbCp⟩

private theorem rect_case0_false {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar 0 c₀ c₁ c₂ c₃) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY
  have hmY_lt : mY < mX := hn.hdelta0_lt rfl
  have hmY_le : mY ≤ mX := by omega
  have classify : ∀ c : Fin q,
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      (∃ t, 1 ≤ t ∧ t ≤ dstar ∧ RectBlocksDisp11 X Y 0 c t) ∨
      (∃ t, OnXR X Y dstar 0 c t ∧ mY - 1 - dstar < t ∧ mX - 1 - 2 * dstar ≤ t) ∨
      (∃ t, OnYR X Y dstar 0 c t ∧ mY - 1 - 2 * dstar ≤ t) := by
    intro c hc_mem hbc
    have hmem : ∀ {y : Fin mY}, Y y = .col c →
        pairAt X Y (.inr y) = .col c₀ ∨ pairAt X Y (.inr y) = .col c₁ ∨
        pairAt X Y (.inr y) = .col c₂ ∨ pairAt X Y (.inr y) = .col c₃ := by
      intro y hy
      dsimp [pairAt]; rw [hy]
      rcases hc_mem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hmemX : ∀ {x : Fin mX}, X x = .col c →
        pairAt X Y (.inl x) = .col c₀ ∨ pairAt X Y (.inl x) = .col c₁ ∨
        pairAt X Y (.inl x) = .col c₂ ∨ pairAt X Y (.inl x) = .col c₃ := by
      intro x hx
      dsimp [pairAt]; rw [hx]
      rcases hc_mem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases rect_blocks2_to_disp hn hbc with ⟨t, ht1, _, hdisp⟩
    by_cases hts : t ≤ dstar
    · exact Or.inl ⟨t, ht1, hts, hdisp⟩
    · have ht_long : dstar + 1 ≤ t := by omega
      rcases rect_disp_long_to_side hn ht_long hdisp with hXL | hXR | hYR
      · have := hXL.1; have := hXL.2.1; omega
      · by_cases hle : t ≤ mY - 1 - dstar
        · have hYR := onXR_to_onYR_delta0 hn hXR hle
          have hreach := rect_case0_reach2 hn (.inr ⟨dstar + t, by omega⟩)
            (hn.hreach (.inr ⟨dstar + t, by omega⟩) (hmem (onYR_at hn hYR)))
          dsimp at hreach
          rcases hreach with hle' | hge
          · omega
          · exact Or.inr (Or.inr ⟨t, hYR, by omega⟩)
        · have htR := hXR.2.1
          have hreach := rect_case0_reach2 hn (.inl ⟨dstar + t, by omega⟩)
            (hn.hreach (.inl ⟨dstar + t, by omega⟩) (hmemX (onXR_at hn hXR)))
          dsimp at hreach
          rcases hreach with hle' | hge | ⟨hltm, _⟩
          · omega
          · exact Or.inr (Or.inl ⟨t, hXR, by omega, by omega⟩)
          · omega
      · have htR := hYR.2.1
        have hreach := rect_case0_reach2 hn (.inr ⟨dstar + t, by omega⟩)
          (hn.hreach (.inr ⟨dstar + t, by omega⟩) (hmem (onYR_at hn hYR)))
        dsimp at hreach
        rcases hreach with hle' | hge
        · omega
        · exact Or.inr (Or.inr ⟨t, hYR, by omega⟩)
  have kill_with_short : ∀ {s₀ : Fin q} {t₀ : Nat},
      1 ≤ t₀ → t₀ ≤ dstar → RectBlocksDisp11 X Y 0 s₀ t₀ →
      ∀ {a b c : Fin q},
      (a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃) → Blocks2 X Y a →
      (b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃) → Blocks2 X Y b →
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      s₀ ≠ a → s₀ ≠ b → s₀ ≠ c → a ≠ b → a ≠ c → b ≠ c → False := by
    intro s₀ t₀ ht01 ht0d hb0 a b c ha_m hba hb_m hbb hc_m hbc hsa hsb hsc hab hac hbc_ne
    have no_short : ∀ {x : Fin q}, (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) → Blocks2 X Y x → s₀ ≠ x →
        (∃ t, OnXR X Y dstar 0 x t ∧ mY - 1 - dstar < t ∧ mX - 1 - 2 * dstar ≤ t) ∨
        (∃ t, OnYR X Y dstar 0 x t ∧ mY - 1 - 2 * dstar ≤ t) := by
      intro x hx_m hbx hsx
      rcases classify x hx_m hbx with ⟨t, ht1, htd, hdisp⟩ | hXR | hYR
      · exact absurd (rect_short_disp_at_most_one hn ht01 ht0d ht1 htd hb0 hdisp) hsx
      · exact Or.inl hXR
      · exact Or.inr hYR
    have two_XR : ∀ {x y : Fin q}, s₀ ≠ x → s₀ ≠ y → x ≠ y →
        (∃ t, OnXR X Y dstar 0 x t ∧ mY - 1 - dstar < t ∧ mX - 1 - 2 * dstar ≤ t) →
        (∃ t, OnXR X Y dstar 0 y t ∧ mY - 1 - dstar < t ∧ mX - 1 - 2 * dstar ≤ t) → False := by
      intro x y hsx hsy hxy ⟨tx, hXRx, _, hxbd⟩ ⟨ty, hXRy, _, hybd⟩
      have := hXRx.2.1; have := hXRy.2.1
      exact rect_short_forbids_2XR hn ht01 ht0d hb0 hXRx hXRy hsx.symm hsy.symm hxy ⟨by omega, by omega⟩
    have two_YR : ∀ {x y : Fin q}, s₀ ≠ x → s₀ ≠ y → x ≠ y →
        (∃ t, OnYR X Y dstar 0 x t ∧ mY - 1 - 2 * dstar ≤ t) →
        (∃ t, OnYR X Y dstar 0 y t ∧ mY - 1 - 2 * dstar ≤ t) → False := by
      intro x y hsx hsy hxy ⟨tx, hYRx, hxbd⟩ ⟨ty, hYRy, hybd⟩
      have := hYRx.2.1; have := hYRy.2.1
      exact rect_short_forbids_2YR hn ht01 ht0d hb0 hYRx hYRy hsx.symm hsy.symm hxy ⟨by omega, by omega⟩
    rcases no_short ha_m hba hsa with ⟨ta, hXRa, _, hba'⟩ | ⟨ta, hYRa, hba'⟩
    · rcases no_short hb_m hbb hsb with ⟨tb, hXRb, _, hbb'⟩ | ⟨tb, hYRb, hbb'⟩
      · exact two_XR hsa hsb hab ⟨ta, hXRa, by omega, hba'⟩ ⟨tb, hXRb, by omega, hbb'⟩
      · rcases no_short hc_m hbc hsc with ⟨tc, hXRc, _, hbc'⟩ | ⟨tc, hYRc, hbc'⟩
        · exact two_XR hsa hsc hac ⟨ta, hXRa, by omega, hba'⟩ ⟨tc, hXRc, by omega, hbc'⟩
        · exact two_YR hsb hsc hbc_ne ⟨tb, hYRb, hbb'⟩ ⟨tc, hYRc, hbc'⟩
    · rcases no_short hb_m hbb hsb with ⟨tb, hXRb, _, hbb'⟩ | ⟨tb, hYRb, hbb'⟩
      · rcases no_short hc_m hbc hsc with ⟨tc, hXRc, _, hbc'⟩ | ⟨tc, hYRc, hbc'⟩
        · exact two_XR hsb hsc hbc_ne ⟨tb, hXRb, by omega, hbb'⟩ ⟨tc, hXRc, by omega, hbc'⟩
        · exact two_YR hsa hsc hac ⟨ta, hYRa, hba'⟩ ⟨tc, hYRc, hbc'⟩
      · exact two_YR hsa hsb hab ⟨ta, hYRa, hba'⟩ ⟨tb, hYRb, hbb'⟩
  have hP0123 : ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      (∃ t, OnXR X Y dstar 0 c t ∧ mY - 1 - dstar < t ∧ mX - 1 - 2 * dstar ≤ t) ∨
      (∃ t, OnYR X Y dstar 0 c t ∧ mY - 1 - 2 * dstar ≤ t) := by
    intro c hc hbc
    rcases classify c hc hbc with ⟨t, ht1, htd, hb0⟩ | hXR | hYR
    · exfalso
      rcases hc with rfl | rfl | rfl | rfl
      · exact kill_with_short ht1 htd hb0
          (Or.inr (Or.inl rfl)) hn.hb1 (Or.inr (Or.inr (Or.inl rfl))) hn.hb2 (Or.inr (Or.inr (Or.inr rfl))) hn.hb3
          hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23
      · exact kill_with_short ht1 htd hb0
          (Or.inl rfl) hn.hb0 (Or.inr (Or.inr (Or.inl rfl))) hn.hb2 (Or.inr (Or.inr (Or.inr rfl))) hn.hb3
          hn.h01.symm hn.h12 hn.h13 hn.h02 hn.h03 hn.h23
      · exact kill_with_short ht1 htd hb0
          (Or.inl rfl) hn.hb0 (Or.inr (Or.inl rfl)) hn.hb1 (Or.inr (Or.inr (Or.inr rfl))) hn.hb3
          hn.h02.symm hn.h12.symm hn.h23 hn.h01 hn.h03 hn.h13
      · exact kill_with_short ht1 htd hb0
          (Or.inl rfl) hn.hb0 (Or.inr (Or.inl rfl)) hn.hb1 (Or.inr (Or.inr (Or.inl rfl))) hn.hb2
          hn.h03.symm hn.h13.symm hn.h23.symm hn.h01 hn.h02 hn.h12
    · exact Or.inl hXR
    · exact Or.inr hYR
  refine pigeonhole_4_2 hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23
    (P := fun c => ∃ t, OnXR X Y dstar 0 c t ∧ mY - 1 - dstar < t ∧ mX - 1 - 2 * dstar ≤ t)
    (Q := fun c => ∃ t, OnYR X Y dstar 0 c t ∧ mY - 1 - 2 * dstar ≤ t)
    (hP0123 c₀ (Or.inl rfl) hn.hb0) (hP0123 c₁ (Or.inr (Or.inl rfl)) hn.hb1)
    (hP0123 c₂ (Or.inr (Or.inr (Or.inl rfl))) hn.hb2) (hP0123 c₃ (Or.inr (Or.inr (Or.inr rfl))) hn.hb3)
    (fun a b c hab hac hbc ⟨ta, hXa, _, hba⟩ ⟨tb, hXb, _, hbb⟩ ⟨tc, hXc, _, hbc'⟩ => by
      have := hXa.2.1; have := hXb.2.1; have := hXc.2.1
      exact onXR_3_contra hn hab hac hbc hXa hXb hXc
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    (fun a b c hab hac hbc ⟨ta, hYa, hba⟩ ⟨tb, hYb, hbb⟩ ⟨tc, hYc, hbc'⟩ => by
      have := hYa.2.1; have := hYb.2.1; have := hYc.2.1
      exact onYR_3_contra hn hab hac hbc hYa hYb hYc
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    (fun a b c d hab hac had hbc hbd hcd ⟨ta, hXa, _, hba⟩ ⟨tb, hXb, _, hbb⟩ ⟨tc, hYc, hbc'⟩ ⟨td, hYd, hbd'⟩ => by
      have := hXa.2.1; have := hXb.2.1; have := hYc.2.1; have := hYd.2.1
      have kill_2XR_2YR : ∀ {x y z w : Fin q} {tx ty tz tw : Nat},
          x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
          OnXR X Y dstar 0 x tx → OnXR X Y dstar 0 y ty →
          OnYR X Y dstar 0 z tz → OnYR X Y dstar 0 w tw →
          tx < ty → ty - tx ≤ dstar → tz < tw → tw - tz ≤ dstar → False := by
        intro x y z w tx ty tz tw _ hxz hxw hyz hyw _ hx hy hz hw hxy hxyw hzw hzww
        exact vcore_22_rr_contra (onXR_two_close hn hx hy hxy hxyw) (onYR_two_close hn hz hw hzw hzww)
          hxz hyz hxw
      rcases Nat.lt_trichotomy ta tb with hxy | rfl | hyx
      · rcases Nat.lt_trichotomy tc td with hzw | rfl | hwz
        · exact kill_2XR_2YR hab hac had hbc hbd hcd hXa hXb hYc hYd hxy (by omega) hzw (by omega)
        · have h := onYR_at hn hYc; rw [onYR_at hn hYd] at h; exact hcd (sym_col_inj_r h.symm)
        · exact kill_2XR_2YR hab had hac hbd hbc hcd.symm hXa hXb hYd hYc hxy (by omega) hwz (by omega)
      · have h := onXR_at hn hXa; rw [onXR_at hn hXb] at h; exact hab (sym_col_inj_r h.symm)
      · rcases Nat.lt_trichotomy tc td with hzw | rfl | hwz
        · exact kill_2XR_2YR hab.symm hbc hbd hac had hcd hXb hXa hYc hYd hyx (by omega) hzw (by omega)
        · have h := onYR_at hn hYc; rw [onYR_at hn hYd] at h; exact hcd (sym_col_inj_r h.symm)
        · exact kill_2XR_2YR hab.symm hbd hbc had hac hcd.symm hXb hXa hYd hYc hyx (by omega) hwz (by omega))


/-! ### Part 5: Pure Period Lemmas and Case B (`1 ≤ delta₀`, `¬ A1`, `¬ A2`) -/

private theorem strong_nat_ind {P : Nat → Prop} (hstep : ∀ n, (∀ k, k < n → P k) → P n) (n : Nat) :
    P n :=
  Nat.strongRecOn n hstep

private theorem hasPeriod_step {L Q : Nat} {w : Word L Q} {p : Nat} (i : Nat)
    (hp : HasPeriod w p) (hi : i + p < L) :
    w ⟨i, by omega⟩ = w ⟨i + p, hi⟩ := by
  have h := hp i (by omega)
  have hidx : (⟨i + p, hi⟩ : Fin L) = ⟨p + i, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx]; exact h.symm

private theorem hasPeriod_mk {L Q : Nat} {w : Word L Q} {p : Nat}
    (h : ∀ i, ∀ hi : i + p < L, w ⟨i + p, hi⟩ = w ⟨i, by omega⟩) : HasPeriod w p := by
  intro i hi
  have hidx : (⟨p + i, hi⟩ : Fin L) = ⟨i + p, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx]; exact h i (by omega)

private theorem hasPeriod_shift {L Q : Nat} {w : Word L Q} {p : Nat}
    (hp : HasPeriod w p) :
    ∀ (k a : Nat) (hk : a + k * p < L), w ⟨a, by omega⟩ = w ⟨a + k * p, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro a hk
    have hidx : (⟨a + 0 * p, hk⟩ : Fin L) = ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
  | succ k ih =>
    intro a hk
    have hk_add : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have h1 := ih a (by rw [hk_add] at hk; omega)
    have h2 := hasPeriod_step (a + k * p) hp (by rw [hk_add] at hk; omega)
    have hidx : (⟨a + (k + 1) * p, hk⟩ : Fin L) = ⟨a + k * p + p, by rw [hk_add] at hk; omega⟩ :=
      Fin.ext (by dsimp; rw [hk_add]; omega)
    rw [hidx]
    exact h1.trans h2

private theorem hasPeriod_mod_eq {L Q : Nat} {w : Word L Q} {p : Nat}
    (_hp0 : 0 < p) (hp : HasPeriod w p) {a b : Nat} (ha : a < L) (hb : b < L)
    (hmod : a % p = b % p) :
    w ⟨a, ha⟩ = w ⟨b, hb⟩ := by
  have hmulA : (a / p) * p = p * (a / p) := Nat.mul_comm _ _
  have hmulB : (b / p) * p = p * (b / p) := Nat.mul_comm _ _
  have hdivA : a = a % p + (a / p) * p := by
    have := Nat.div_add_mod a p; omega
  have hdivB : b = b % p + (b / p) * p := by
    have := Nat.div_add_mod b p; omega
  have h1 := hasPeriod_shift hp (a / p) (a % p) (by omega)
  have h2 := hasPeriod_shift hp (b / p) (b % p) (by omega)
  have ha_idx : (⟨a % p + (a / p) * p, by omega⟩ : Fin L) = ⟨a, ha⟩ := Fin.ext (by dsimp; omega)
  have hb_idx : (⟨b % p + (b / p) * p, by omega⟩ : Fin L) = ⟨b, hb⟩ := Fin.ext (by dsimp; omega)
  have hr_idx : (⟨a % p, by omega⟩ : Fin L) = ⟨b % p, by omega⟩ := Fin.ext (by dsimp; exact hmod)
  rw [ha_idx] at h1
  rw [hb_idx] at h2
  rw [← h1, hr_idx, h2]

private theorem mod_sub_eq_of_dvd {M a b g : Nat} (ha : a ≤ M) (hb : b ≤ M)
    (hda : g ∣ a) (hdb : g ∣ b) : (M - a) % g = (M - b) % g := by
  rcases hda with ⟨k₁, hk₁⟩
  rcases hdb with ⟨k₂, hk₂⟩
  have hm1 : M % g = (M - a) % g := by
    have h1 : M = (M - a) + g * k₁ := by omega
    exact (congrArg (· % g) h1).trans (Nat.add_mul_mod_self_left (M - a) g k₁)
  have hm2 : M % g = (M - b) % g := by
    have h2 : M = (M - b) + g * k₂ := by omega
    exact (congrArg (· % g) h2).trans (Nat.add_mul_mod_self_left (M - b) g k₂)
  exact hm1.symm.trans hm2

private theorem exists_max_below {P : Nat → Prop} :
    ∀ (N : Nat), (∃ j, j < N ∧ P j) → ∃ j, j < N ∧ P j ∧ ∀ j', j' < N → P j' → j' ≤ j
  | 0, ⟨_, hj0, _⟩ => absurd hj0 (Nat.not_lt_zero _)
  | n + 1, ⟨k, hk, hPk⟩ => by
    by_cases hPn : P n
    · refine ⟨n, Nat.lt_succ_self n, hPn, ?_⟩
      intro j' hj' _
      omega
    · have hk' : k < n := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hlt
        · exact absurd hPk hPn
      rcases exists_max_below n ⟨k, hk', hPk⟩ with ⟨m, hm, hPm, hmax⟩
      refine ⟨m, Nat.lt_trans hm (Nat.lt_succ_self n), hPm, ?_⟩
      intro j' hj' hPj'
      have hj'n : j' < n := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | rfl
        · exact hlt
        · exact absurd hPj' hPn
      exact hmax j' hj'n hPj'

private theorem two_periods_0 :
    ∀ (m : Nat) {Q : Nat} {w : Word m Q} {q₁ q₂ : Nat}
      (hq1pos : 0 < q₁) (hq12 : q₁ < q₂) (hq2m : q₂ < m),
      HasPeriod w q₁ → HasPeriod w q₂ →
      w ⟨0, by omega⟩ ≠ w ⟨m - q₁, by omega⟩ →
      w ⟨0, by omega⟩ ≠ w ⟨m - q₂, by omega⟩ →
      w ⟨m - q₁, by omega⟩ ≠ w ⟨m - q₂, by omega⟩ →
      ∃ j : Fin m, w j = w ⟨0, by omega⟩ ∧ 2 * m < j.val + q₁ + q₂ := by
  refine strong_nat_ind (fun m ih => ?_)
  intro Q w q₁ q₂ hq1pos hq12 hq2m hper1 hper2 hc01 hc02 hc12
  have hfw : m < q₁ + q₂ := by
    apply Classical.byContradiction
    intro hle
    have hlen : q₁ + q₂ - Nat.gcd q₁ q₂ ≤ m := by
      have := Nat.gcd_pos_of_pos_left q₂ hq1pos
      omega
    have hpg := fine_wilf hper1 hper2 hq1pos (by omega) hlen
    have hgpos := Nat.gcd_pos_of_pos_left q₂ hq1pos
    have hmod := mod_sub_eq_of_dvd (by omega : q₁ ≤ m) (by omega : q₂ ≤ m)
      (Nat.gcd_dvd_left q₁ q₂) (Nat.gcd_dvd_right q₁ q₂)
    exact hc12 (hasPeriod_mod_eq hgpos hpg (by omega) (by omega) hmod)
  by_cases h2q1 : 2 * q₁ < m
  · let m' := m - q₁
    let w' : Word m' Q := fun i => w ⟨i.val + q₁, by omega⟩
    have hper1' : HasPeriod w' q₁ := hasPeriod_mk fun i hi =>
      (hasPeriod_step (i + q₁) hper1 (by dsimp [m'] at hi; omega)).symm
    have hper2' : HasPeriod w' (q₂ - q₁) := hasPeriod_mk fun i hi => by
      have h1 := hasPeriod_step i hper2 (by dsimp [m'] at hi; omega)
      have h2 := hasPeriod_step i hper1 (by omega)
      have hidx : (⟨i + q₂, by dsimp [m'] at hi; omega⟩ : Fin m) = ⟨i + (q₂ - q₁) + q₁, by dsimp [m'] at hi; omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp [w']
      rw [← h2, h1, hidx]
    have hw0' : w' ⟨0, by dsimp [m']; omega⟩ = w ⟨0, by omega⟩ := by
      have h := hasPeriod_step 0 hper1 (by omega)
      have hidx : (⟨0 + q₁, by omega⟩ : Fin m) = ⟨(⟨0, by dsimp [m']; omega⟩ : Fin m').val + q₁, by omega⟩ :=
        Fin.ext rfl
      dsimp [w']
      rw [← hidx, ← h]
    have hw1' : w' ⟨m' - q₁, by dsimp [m']; omega⟩ = w ⟨m - q₁, by omega⟩ := by
      have hidx1 : (⟨m' - q₁ + q₁, by dsimp [m']; omega⟩ : Fin m) = ⟨m - q₁, by omega⟩ :=
        Fin.ext (by dsimp [m']; omega)
      dsimp [w']
      rw [hidx1]
    have hw2' : w' ⟨m' - (q₂ - q₁), by dsimp [m']; omega⟩ = w ⟨m - q₂, by omega⟩ := by
      have h := hasPeriod_step (m - q₂) hper1 (by omega)
      have hidx1 : (⟨m' - (q₂ - q₁) + q₁, by dsimp [m']; omega⟩ : Fin m) = ⟨m - q₂ + q₁, by omega⟩ :=
        Fin.ext (by dsimp [m']; omega)
      dsimp [w']
      rw [hidx1, ← h]
    have hq_ne : q₁ ≠ q₂ - q₁ := by
      intro heq
      have h := hasPeriod_step (m - q₂) hper1 (by omega)
      have hidx : (⟨m - q₂ + q₁, by omega⟩ : Fin m) = ⟨m - q₁, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h
      exact hc12 h.symm
    by_cases hord : q₁ < q₂ - q₁
    · rcases ih m' (by dsimp [m']; omega) hq1pos hord (by dsimp [m']; omega) hper1' hper2'
          (by rw [hw0', hw1']; exact hc01)
          (by rw [hw0', hw2']; exact hc02)
          (by rw [hw1', hw2']; exact hc12) with ⟨j', hj'eq, hj'bd⟩
      refine ⟨⟨j'.val + q₁, by have := j'.isLt; dsimp [m'] at *; omega⟩, ?_, ?_⟩
      · rw [← hw0']; exact hj'eq
      · dsimp [m'] at hj'bd ⊢; omega
    · have hord' : q₂ - q₁ < q₁ := by omega
      rcases ih m' (by dsimp [m']; omega) (by omega) hord' (by dsimp [m']; omega) hper2' hper1'
          (by rw [hw0', hw2']; exact hc02)
          (by rw [hw0', hw1']; exact hc01)
          (by rw [hw2', hw1']; exact hc12.symm) with ⟨j', hj'eq, hj'bd⟩
      refine ⟨⟨j'.val + q₁, by have := j'.isLt; dsimp [m'] at *; omega⟩, ?_, ?_⟩
      · rw [← hw0']; exact hj'eq
      · dsimp [m'] at hj'bd ⊢; omega
  · have h2q1_ne : 2 * q₁ ≠ m := by
      intro heq
      have h1 := hasPeriod_step 0 hper1 (by omega)
      have hidx : (⟨0 + q₁, by omega⟩ : Fin m) = ⟨m - q₁, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      exact hc01 h1
    have h2q1_gt : m < 2 * q₁ := by omega
    let m' := m - q₁
    let wL : Word m' Q := fun i => w ⟨i.val, by omega⟩
    have hperL : HasPeriod wL (q₂ - q₁) := hasPeriod_mk fun i hi => by
      have h1 := hasPeriod_step i hper2 (by dsimp [m'] at hi; omega)
      have h2 := hasPeriod_step (i + (q₂ - q₁)) hper1 (by dsimp [m'] at hi; omega)
      have hidx : (⟨i + (q₂ - q₁) + q₁, by dsimp [m'] at hi; omega⟩ : Fin m) = ⟨i + q₂, by dsimp [m'] at hi; omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp [wL]
      rw [h2, hidx, ← h1]
    have hm'pos : 0 < m' := by dsimp [m']; omega
    have hex0 : ∃ j, j < m' ∧ ∃ hj : j < m', wL ⟨j, hj⟩ = w ⟨0, by omega⟩ :=
      ⟨0, hm'pos, hm'pos, rfl⟩
    rcases exists_max_below m' hex0 with ⟨j₀, hj0_lt, ⟨_, hj0_eq⟩, hj0_max⟩
    have hj0_ge : m' - (q₂ - q₁) + 1 ≤ j₀ := by
      have hne_end : j₀ ≠ m' - (q₂ - q₁) := by
        intro heq
        subst heq
        have hidx : (⟨m' - (q₂ - q₁), by dsimp [m']; omega⟩ : Fin m) = ⟨m - q₂, by omega⟩ :=
          Fin.ext (by dsimp [m']; omega)
        dsimp [wL] at hj0_eq
        rw [hidx] at hj0_eq
        exact hc02 hj0_eq.symm
      have hge_step : m' ≤ j₀ + (q₂ - q₁) := by
        apply Classical.byContradiction
        intro hlt
        have hlt' : j₀ + (q₂ - q₁) < m' := by omega
        have hstep := hasPeriod_step j₀ hperL hlt'
        have hle := hj0_max (j₀ + (q₂ - q₁)) hlt' ⟨hlt', by
          rw [← hstep]; exact hj0_eq⟩
        omega
      omega
    refine ⟨⟨j₀ + q₁, by dsimp [m'] at hj0_lt; omega⟩, ?_, ?_⟩
    · have h1 := hasPeriod_step j₀ hper1 (by dsimp [m'] at hj0_lt; omega)
      rw [← h1]; exact hj0_eq
    · dsimp [m'] at hj0_ge hj0_lt ⊢; omega

private theorem two_periods_strict_between :
    ∀ (M : Nat) {Q : Nat} {w : Word M Q} {a b : Nat}
      (ha0 : 0 < a) (haM : a < M) (hb0 : 0 < b) (hbM : b < M),
      HasPeriod w a → HasPeriod w b →
      w ⟨M - a, by omega⟩ ≠ w ⟨M - b, by omega⟩ →
      ∃ j : Fin M, w j = w ⟨M - b, by omega⟩ ∧ M - a < j.val ∧ j.val < b := by
  refine strong_nat_ind (fun M ih => ?_)
  intro Q w a b ha0 haM hb0 hbM hpera hperb hne
  have hab_ne : a ≠ b := by
    intro heq; subst heq; exact hne rfl
  have hfw : M < a + b := by
    apply Classical.byContradiction
    intro hle
    have hlen : a + b - Nat.gcd a b ≤ M := by
      have := Nat.gcd_pos_of_pos_left b ha0; omega
    have hpg := fine_wilf hpera hperb ha0 hb0 hlen
    have hgpos := Nat.gcd_pos_of_pos_left b ha0
    have hmod := mod_sub_eq_of_dvd (by omega : a ≤ M) (by omega : b ≤ M)
      (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    exact hne (hasPeriod_mod_eq hgpos hpg (by omega) (by omega) hmod)
  rcases Nat.lt_or_gt_of_ne hab_ne with hab | hba
  · by_cases h2a : 2 * a < M
    · let M' := M - a
      let wR : Word M' Q := fun i => w ⟨i.val + a, by omega⟩
      have hpera' : HasPeriod wR a := hasPeriod_mk fun i hi =>
        (hasPeriod_step (i + a) hpera (by dsimp [M'] at hi; omega)).symm
      have hperb' : HasPeriod wR (b - a) := hasPeriod_mk fun i hi => by
        have h1 := hasPeriod_step i hperb (by dsimp [M'] at hi; omega)
        have h2 := hasPeriod_step i hpera (by omega)
        have hidx : (⟨i + b, by dsimp [M'] at hi; omega⟩ : Fin M) = ⟨i + (b - a) + a, by dsimp [M'] at hi; omega⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp [wR]
        rw [← h2, h1, hidx]
      have hwa' : wR ⟨M' - a, by dsimp [M']; omega⟩ = w ⟨M - a, by omega⟩ := by
        have hidx : (⟨M' - a + a, by dsimp [M']; omega⟩ : Fin M) = ⟨M - a, by omega⟩ :=
          Fin.ext (by dsimp [M']; omega)
        dsimp [wR]; rw [hidx]
      have hwb' : wR ⟨M' - (b - a), by dsimp [M']; omega⟩ = w ⟨M - b, by omega⟩ := by
        have h := hasPeriod_step (M - b) hpera (by omega)
        have hidx : (⟨M' - (b - a) + a, by dsimp [M']; omega⟩ : Fin M) = ⟨M - b + a, by omega⟩ :=
          Fin.ext (by dsimp [M']; omega)
        dsimp [wR]; rw [hidx, ← h]
      rcases ih M' (by dsimp [M']; omega) ha0 (by dsimp [M']; omega) (by omega) (by dsimp [M']; omega)
          hpera' hperb' (by rw [hwa', hwb']; exact hne) with ⟨j', hj'eq, hj'lo, hj'hi⟩
      refine ⟨⟨j'.val + a, by have := j'.isLt; dsimp [M'] at *; omega⟩, ?_, ?_, ?_⟩
      · rw [← hwb']; exact hj'eq
      · dsimp [M'] at hj'lo ⊢; omega
      · dsimp; omega
    · have h2ale : M ≤ 2 * a := by omega
      let M' := M - a
      let wL : Word M' Q := fun i => w ⟨i.val, by omega⟩
      have hperL : HasPeriod wL (b - a) := hasPeriod_mk fun i hi => by
        have h1 := hasPeriod_step i hperb (by dsimp [M'] at hi; omega)
        have h2 := hasPeriod_step (i + (b - a)) hpera (by dsimp [M'] at hi; omega)
        have hidx : (⟨i + (b - a) + a, by dsimp [M'] at hi; omega⟩ : Fin M) = ⟨i + b, by dsimp [M'] at hi; omega⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp [wL]
        rw [h2, hidx, ← h1]
      let j₀ := (M - b) % (b - a)
      have hj0_lt : j₀ < b - a := Nat.mod_lt _ (by omega)
      have hj0_le : j₀ ≤ M - b := Nat.mod_le _ _
      have hj0_ltM' : j₀ < M' := by dsimp [M']; omega
      have hmod_eq : j₀ % (b - a) = (M - b) % (b - a) := Nat.mod_mod _ _
      have heqL := hasPeriod_mod_eq (by omega) hperL hj0_ltM' (by dsimp [M']; omega) hmod_eq
      have hj0_m : j₀ + a < M := by omega
      have hstep := hasPeriod_step j₀ hpera hj0_m
      have hj0_pos_if_eq : 2 * a = M → 0 < j₀ := by
        intro h2eq
        by_cases hj0z : j₀ = 0
        · exfalso
          have h0 : wL ⟨0, by dsimp [M']; omega⟩ = w ⟨M - b, by omega⟩ := by
            have hidx : (⟨0, by dsimp [M']; omega⟩ : Fin M') = ⟨j₀, hj0_ltM'⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; exact heqL
          have ha0_step := hasPeriod_step 0 hpera (by omega)
          have hidx_a : (⟨0 + a, by omega⟩ : Fin M) = ⟨M - a, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp [wL] at h0
          rw [hidx_a] at ha0_step
          exact hne (ha0_step.symm.trans h0)
        · omega
      have hlt_lo : M - a < j₀ + a := by
        by_cases h2eq : 2 * a = M
        · have := hj0_pos_if_eq h2eq; omega
        · omega
      refine ⟨⟨j₀ + a, hj0_m⟩, ?_, by dsimp; omega, by dsimp; omega⟩
      rw [← hstep]
      exact heqL
  · by_cases h2b : M < 2 * b
    · exact ⟨⟨M - b, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
    · by_cases h2beq : 2 * b = M
      · let wL : Word b Q := fun i => w ⟨i.val, by omega⟩
        have hperL : HasPeriod wL (a - b) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hpera (by omega)
          have h2 := hasPeriod_step (i + (a - b)) hperb (by omega)
          have hidx : (⟨i + (a - b) + b, by omega⟩ : Fin M) = ⟨i + a, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]
          rw [h2, hidx, ← h1]
        have hwb0 : w ⟨M - b, by omega⟩ = wL ⟨0, hb0⟩ := by
          have h := hasPeriod_step 0 hperb (by omega)
          have hidx : (⟨0 + b, by omega⟩ : Fin M) = ⟨M - b, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp [wL]
          rw [← hidx, ← h]
        have hex0 : ∃ j, j < b ∧ ∃ hj : j < b, wL ⟨j, hj⟩ = w ⟨M - b, by omega⟩ :=
          ⟨0, hb0, hb0, hwb0.symm⟩
        rcases exists_max_below b hex0 with ⟨j₀, hj0_lt, ⟨_, hj0_eq⟩, hj0_max⟩
        have hj0_gt : M - a < j₀ := by
          have hne_end : j₀ ≠ b - (a - b) := by
            intro heq; subst heq
            have hidx : (⟨b - (a - b), by omega⟩ : Fin M) = ⟨M - a, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            dsimp [wL] at hj0_eq
            rw [hidx] at hj0_eq
            exact hne hj0_eq
          have hge : b ≤ j₀ + (a - b) := by
            apply Classical.byContradiction
            intro hlt
            have hlt' : j₀ + (a - b) < b := by omega
            have hstep := hasPeriod_step j₀ hperL hlt'
            have hle := hj0_max (j₀ + (a - b)) hlt' ⟨hlt', by rw [← hstep]; exact hj0_eq⟩
            omega
          omega
        exact ⟨⟨j₀, by omega⟩, hj0_eq, by dsimp; omega, by dsimp; omega⟩
      · have h2blt : 2 * b < M := by omega
        let M' := M - b
        let wL : Word M' Q := fun i => w ⟨i.val, by omega⟩
        have hpera' : HasPeriod wL (a - b) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hpera (by dsimp [M'] at hi; omega)
          have h2 := hasPeriod_step (i + (a - b)) hperb (by dsimp [M'] at hi; omega)
          have hidx : (⟨i + (a - b) + b, by dsimp [M'] at hi; omega⟩ : Fin M) = ⟨i + a, by dsimp [M'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]
          rw [h2, hidx, ← h1]
        have hperb' : HasPeriod wL b := hasPeriod_mk fun i hi =>
          (hasPeriod_step i hperb (by dsimp [M'] at hi; omega)).symm
        have hwa' : wL ⟨M' - (a - b), by dsimp [M']; omega⟩ = w ⟨M - a, by omega⟩ := by
          have hidx : (⟨M' - (a - b), by dsimp [M']; omega⟩ : Fin M) = ⟨M - a, by omega⟩ :=
            Fin.ext (by dsimp [M']; omega)
          dsimp [wL]; rw [hidx]
        have hwb' : wL ⟨M' - b, by dsimp [M']; omega⟩ = w ⟨M - b, by omega⟩ := by
          have h := hasPeriod_step (M - 2 * b) hperb (by omega)
          have hidx1 : (⟨M - 2 * b + b, by omega⟩ : Fin M) = ⟨M - b, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨M' - b, by dsimp [M']; omega⟩ : Fin M) = ⟨M - 2 * b, by omega⟩ :=
            Fin.ext (by dsimp [M']; omega)
          dsimp [wL]
          rw [hidx2, h, hidx1]
        rcases ih M' (by dsimp [M']; omega) (by omega) (by dsimp [M']; omega) hb0 (by dsimp [M']; omega)
            hpera' hperb' (by rw [hwa', hwb']; exact hne) with ⟨j, hj_eq, hj_lo, hj_hi⟩
        refine ⟨⟨j.val, by have := j.isLt; dsimp [M'] at *; omega⟩, ?_, ?_, hj_hi⟩
        · rw [← hwb']; exact hj_eq
        · dsimp [M'] at hj_lo ⊢; omega

private theorem three_periods_distinct_strict_in_dp :
    ∀ (L : Nat) {Q : Nat} {w : Word L Q} {p₁ p₂ p₃ : Nat}
      (hp10 : 0 < p₁) (hp1L : p₁ < L) (hp20 : 0 < p₂) (hp2L : p₂ < L) (hp30 : 0 < p₃) (hp3L : p₃ < L),
      HasPeriod w p₁ → HasPeriod w p₂ → HasPeriod w p₃ →
      w ⟨L - p₁, by omega⟩ ≠ w ⟨L - p₂, by omega⟩ →
      w ⟨L - p₁, by omega⟩ ≠ w ⟨L - p₃, by omega⟩ →
      w ⟨L - p₂, by omega⟩ ≠ w ⟨L - p₃, by omega⟩ →
      ∃ j : Fin L, w j = w ⟨L - p₃, by omega⟩ ∧ 2 * L < j.val + p₁ + p₂ ∧ j.val < p₃ := by
  refine strong_nat_ind (fun L ih => ?_)
  intro Q w p₁ p₂ p₃ hp10 hp1L hp20 hp2L hp30 hp3L hw1 hw2 hw3 hc12 hc13 hc23
  have hfw12 : L < p₁ + p₂ := by
    apply Classical.byContradiction
    intro hle
    have hlen : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ L := by
      have := Nat.gcd_pos_of_pos_left p₂ hp10; omega
    have hpg := fine_wilf hw1 hw2 hp10 hp20 hlen
    have hgpos := Nat.gcd_pos_of_pos_left p₂ hp10
    have hmod := mod_sub_eq_of_dvd (by omega : p₁ ≤ L) (by omega : p₂ ≤ L)
      (Nat.gcd_dvd_left p₁ p₂) (Nat.gcd_dvd_right p₁ p₂)
    exact hc12 (hasPeriod_mod_eq hgpos hpg (by omega) (by omega) hmod)
  by_cases h3min : p₃ < p₁ ∧ p₃ < p₂
  · have hp13 := h3min.1; have hp23 := h3min.2
    by_cases h2p3 : L < 2 * p₃
    · have hgt : L + p₃ < p₁ + p₂ := by
        apply Classical.byContradiction
        intro hle
        let L' := L - p₃
        let wL : Word L' Q := fun i => w ⟨i.val, by omega⟩
        have hp1' : HasPeriod wL (p₁ - p₃) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw1 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step (i + (p₁ - p₃)) hw3 (by dsimp [L'] at hi; omega)
          have hidx : (⟨i + (p₁ - p₃) + p₃, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + p₁, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hp2' : HasPeriod wL (p₂ - p₃) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw2 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step (i + (p₂ - p₃)) hw3 (by dsimp [L'] at hi; omega)
          have hidx : (⟨i + (p₂ - p₃) + p₃, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + p₂, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hlen : (p₁ - p₃) + (p₂ - p₃) - Nat.gcd (p₁ - p₃) (p₂ - p₃) ≤ L' := by
          have := Nat.gcd_pos_of_pos_left (p₂ - p₃) (by omega : 0 < p₁ - p₃)
          dsimp [L']; omega
        have hpg := fine_wilf hp1' hp2' (by omega) (by omega) hlen
        have hgpos := Nat.gcd_pos_of_pos_left (p₂ - p₃) (by omega : 0 < p₁ - p₃)
        have hmod := mod_sub_eq_of_dvd (by dsimp [L']; omega : p₁ - p₃ ≤ L')
          (by dsimp [L']; omega : p₂ - p₃ ≤ L')
          (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have heq := hasPeriod_mod_eq hgpos hpg (by dsimp [L']; omega) (by dsimp [L']; omega) hmod
        have hidx1 : (⟨L' - (p₁ - p₃), by dsimp [L']; omega⟩ : Fin L) = ⟨L - p₁, by omega⟩ :=
          Fin.ext (by dsimp [L']; omega)
        have hidx2 : (⟨L' - (p₂ - p₃), by dsimp [L']; omega⟩ : Fin L) = ⟨L - p₂, by omega⟩ :=
          Fin.ext (by dsimp [L']; omega)
        dsimp [wL] at heq; rw [hidx1, hidx2] at heq
        exact hc12 heq
      exact ⟨⟨L - p₃, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
    · by_cases h2eq : 2 * p₃ = L
      · let q₁ := min (p₁ - p₃) (p₂ - p₃)
        let q₂ := max (p₁ - p₃) (p₂ - p₃)
        let wL : Word p₃ Q := fun i => w ⟨i.val, by omega⟩
        have hp1' : HasPeriod wL (p₁ - p₃) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw1 (by omega)
          have h2 := hasPeriod_step (i + (p₁ - p₃)) hw3 (by omega)
          have hidx : (⟨i + (p₁ - p₃) + p₃, by omega⟩ : Fin L) = ⟨i + p₁, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hp2' : HasPeriod wL (p₂ - p₃) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw2 (by omega)
          have h2 := hasPeriod_step (i + (p₂ - p₃)) hw3 (by omega)
          have hidx : (⟨i + (p₂ - p₃) + p₃, by omega⟩ : Fin L) = ⟨i + p₂, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hw30 : wL ⟨0, hp30⟩ = w ⟨L - p₃, by omega⟩ := by
          have h := hasPeriod_step 0 hw3 (by omega)
          have hidx : (⟨0 + p₃, by omega⟩ : Fin L) = ⟨L - p₃, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [← hidx, ← h]
        have hq_ne : p₁ - p₃ ≠ p₂ - p₃ := by
          intro heq
          have : p₁ = p₂ := by omega
          subst this; exact hc12 rfl
        have hq1_lt : q₁ < q₂ := by
          dsimp [q₁, q₂]; omega
        have hperq1 : HasPeriod wL q₁ := by
          dsimp [q₁]; by_cases h : p₁ - p₃ ≤ p₂ - p₃
          · rw [Nat.min_eq_left h]; exact hp1'
          · rw [Nat.min_eq_right (by omega)]; exact hp2'
        have hperq2 : HasPeriod wL q₂ := by
          dsimp [q₂]; by_cases h : p₁ - p₃ ≤ p₂ - p₃
          · rw [Nat.max_eq_right h]; exact hp2'
          · rw [Nat.max_eq_left (by omega)]; exact hp1'
        have hneq01 : wL ⟨0, hp30⟩ ≠ wL ⟨p₃ - q₁, by dsimp [q₁]; omega⟩ := by
          rw [hw30]
          dsimp [wL]
          by_cases h : p₁ - p₃ ≤ p₂ - p₃
          · have hidx : (⟨p₃ - q₁, by dsimp [q₁]; omega⟩ : Fin L) = ⟨L - p₁, by omega⟩ :=
              Fin.ext (by dsimp [q₁]; omega)
            rw [hidx]; exact hc13.symm
          · have hidx : (⟨p₃ - q₁, by dsimp [q₁]; omega⟩ : Fin L) = ⟨L - p₂, by omega⟩ :=
              Fin.ext (by dsimp [q₁]; omega)
            rw [hidx]; exact hc23.symm
        have hneq02 : wL ⟨0, hp30⟩ ≠ wL ⟨p₃ - q₂, by dsimp [q₂]; omega⟩ := by
          rw [hw30]
          dsimp [wL]
          by_cases h : p₁ - p₃ ≤ p₂ - p₃
          · have hidx : (⟨p₃ - q₂, by dsimp [q₂]; omega⟩ : Fin L) = ⟨L - p₂, by omega⟩ :=
              Fin.ext (by dsimp [q₂]; omega)
            rw [hidx]; exact hc23.symm
          · have hidx : (⟨p₃ - q₂, by dsimp [q₂]; omega⟩ : Fin L) = ⟨L - p₁, by omega⟩ :=
              Fin.ext (by dsimp [q₂]; omega)
            rw [hidx]; exact hc13.symm
        have hneq12 : wL ⟨p₃ - q₁, by dsimp [q₁]; omega⟩ ≠ wL ⟨p₃ - q₂, by dsimp [q₂]; omega⟩ := by
          dsimp [wL]
          by_cases h : p₁ - p₃ ≤ p₂ - p₃
          · have hidx1 : (⟨p₃ - q₁, by dsimp [q₁]; omega⟩ : Fin L) = ⟨L - p₁, by omega⟩ :=
              Fin.ext (by dsimp [q₁]; omega)
            have hidx2 : (⟨p₃ - q₂, by dsimp [q₂]; omega⟩ : Fin L) = ⟨L - p₂, by omega⟩ :=
              Fin.ext (by dsimp [q₂]; omega)
            rw [hidx1, hidx2]; exact hc12
          · have hidx1 : (⟨p₃ - q₁, by dsimp [q₁]; omega⟩ : Fin L) = ⟨L - p₂, by omega⟩ :=
              Fin.ext (by dsimp [q₁]; omega)
            have hidx2 : (⟨p₃ - q₂, by dsimp [q₂]; omega⟩ : Fin L) = ⟨L - p₁, by omega⟩ :=
              Fin.ext (by dsimp [q₂]; omega)
            rw [hidx1, hidx2]; exact hc12.symm
        rcases two_periods_0 p₃ (by dsimp [q₁]; omega) hq1_lt (by dsimp [q₂]; omega) hperq1 hperq2
            hneq01 hneq02 hneq12 with ⟨j, hj_eq, hj_bd⟩
        refine ⟨⟨j.val, by omega⟩, ?_, ?_, j.isLt⟩
        · rw [← hw30]; exact hj_eq
        · dsimp [q₁, q₂] at hj_bd ⊢; omega
      · have h2plt : 2 * p₃ < L := by omega
        let L' := L - p₃
        let wL : Word L' Q := fun i => w ⟨i.val, by omega⟩
        have hp1' : HasPeriod wL (p₁ - p₃) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw1 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step (i + (p₁ - p₃)) hw3 (by dsimp [L'] at hi; omega)
          have hidx : (⟨i + (p₁ - p₃) + p₃, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + p₁, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hp2' : HasPeriod wL (p₂ - p₃) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw2 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step (i + (p₂ - p₃)) hw3 (by dsimp [L'] at hi; omega)
          have hidx : (⟨i + (p₂ - p₃) + p₃, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + p₂, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hp3' : HasPeriod wL p₃ := hasPeriod_mk fun i hi =>
          (hasPeriod_step i hw3 (by dsimp [L'] at hi; omega)).symm
        have hw1' : wL ⟨L' - (p₁ - p₃), by dsimp [L']; omega⟩ = w ⟨L - p₁, by omega⟩ := by
          have hidx : (⟨L' - (p₁ - p₃), by dsimp [L']; omega⟩ : Fin L) = ⟨L - p₁, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          dsimp [wL]; rw [hidx]
        have hw2' : wL ⟨L' - (p₂ - p₃), by dsimp [L']; omega⟩ = w ⟨L - p₂, by omega⟩ := by
          have hidx : (⟨L' - (p₂ - p₃), by dsimp [L']; omega⟩ : Fin L) = ⟨L - p₂, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          dsimp [wL]; rw [hidx]
        have hw3' : wL ⟨L' - p₃, by dsimp [L']; omega⟩ = w ⟨L - p₃, by omega⟩ := by
          have h := hasPeriod_step (L - 2 * p₃) hw3 (by omega)
          have hidx1 : (⟨L - 2 * p₃ + p₃, by dsimp [L'] at *; omega⟩ : Fin L) = ⟨L - p₃, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨L' - p₃, by dsimp [L']; omega⟩ : Fin L) = ⟨L - 2 * p₃, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          dsimp [wL]; rw [hidx2, h, hidx1]
        rcases ih L' (by dsimp [L']; omega) (by omega) (by dsimp [L']; omega) (by omega) (by dsimp [L']; omega)
            hp30 (by dsimp [L']; omega) hp1' hp2' hp3'
            (by rw [hw1', hw2']; exact hc12)
            (by rw [hw1', hw3']; exact hc13)
            (by rw [hw2', hw3']; exact hc23) with ⟨j, hj_eq, hj_bd, hj_lt⟩
        refine ⟨⟨j.val, by have := j.isLt; dsimp [L'] at *; omega⟩, ?_, ?_, hj_lt⟩
        · rw [← hw3']; exact hj_eq
        · dsimp [L'] at hj_bd ⊢; omega
  · have hp12_ne : p₁ ≠ p₂ := by intro heq; subst heq; exact hc12 rfl
    have hp13_ne : p₁ ≠ p₃ := by intro heq; subst heq; exact hc13 rfl
    have hp23_ne : p₂ ≠ p₃ := by intro heq; subst heq; exact hc23 rfl
    have step_p1_min : ∀ {q₁ q₂ : Nat}
        (hq10 : 0 < q₁) (hq1L : q₁ < L) (hq20 : 0 < q₂) (hq2L : q₂ < L) (hq12 : q₁ < q₂) (hq13 : q₁ < p₃),
        HasPeriod w q₁ → HasPeriod w q₂ →
        w ⟨L - q₁, by omega⟩ ≠ w ⟨L - q₂, by omega⟩ →
        w ⟨L - q₁, by omega⟩ ≠ w ⟨L - p₃, by omega⟩ →
        w ⟨L - q₂, by omega⟩ ≠ w ⟨L - p₃, by omega⟩ →
        ∃ j : Fin L, w j = w ⟨L - p₃, by omega⟩ ∧ 2 * L < j.val + q₁ + q₂ ∧ j.val < p₃ := by
      intro q₁ q₂ hq10 hq1L hq20 hq2L hq12 hq13 hper1 hper2 hq12c hq13c hq23c
      by_cases h2q1 : 2 * q₁ < L
      · let L' := L - q₁
        let wR : Word L' Q := fun i => w ⟨i.val + q₁, by omega⟩
        have hp1' : HasPeriod wR q₁ := hasPeriod_mk fun i hi =>
          (hasPeriod_step (i + q₁) hper1 (by dsimp [L'] at hi; omega)).symm
        have hp2' : HasPeriod wR (q₂ - q₁) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hper2 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step i hper1 (by omega)
          have hidx : (⟨i + q₂, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + (q₂ - q₁) + q₁, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wR]; rw [← h2, h1, hidx]
        have hp3' : HasPeriod wR (p₃ - q₁) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw3 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step i hper1 (by omega)
          have hidx : (⟨i + p₃, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + (p₃ - q₁) + q₁, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wR]; rw [← h2, h1, hidx]
        have hw1' : wR ⟨L' - q₁, by dsimp [L']; omega⟩ = w ⟨L - q₁, by omega⟩ := by
          have hidx : (⟨L' - q₁ + q₁, by dsimp [L']; omega⟩ : Fin L) = ⟨L - q₁, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          dsimp [wR]; rw [hidx]
        have hw2' : wR ⟨L' - (q₂ - q₁), by dsimp [L']; omega⟩ = w ⟨L - q₂, by omega⟩ := by
          have h := hasPeriod_step (L - q₂) hper1 (by omega)
          have hidx : (⟨L' - (q₂ - q₁) + q₁, by dsimp [L']; omega⟩ : Fin L) = ⟨L - q₂ + q₁, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          dsimp [wR]; rw [hidx, ← h]
        have hw3' : wR ⟨L' - (p₃ - q₁), by dsimp [L']; omega⟩ = w ⟨L - p₃, by omega⟩ := by
          have h := hasPeriod_step (L - p₃) hper1 (by omega)
          have hidx : (⟨L' - (p₃ - q₁) + q₁, by dsimp [L']; omega⟩ : Fin L) = ⟨L - p₃ + q₁, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          dsimp [wR]; rw [hidx, ← h]
        rcases ih L' (by dsimp [L']; omega) hq10 (by dsimp [L']; omega) (by omega) (by dsimp [L']; omega)
            (by omega) (by dsimp [L']; omega) hp1' hp2' hp3'
            (by rw [hw1', hw2']; exact hq12c)
            (by rw [hw1', hw3']; exact hq13c)
            (by rw [hw2', hw3']; exact hq23c) with ⟨j', hj'eq, hj'bd, hj'lt⟩
        refine ⟨⟨j'.val + q₁, by have := j'.isLt; dsimp [L'] at *; omega⟩, ?_, ?_, by dsimp; omega⟩
        · rw [← hw3']; exact hj'eq
        · dsimp [L'] at hj'bd ⊢; omega
      · let L' := L - q₁
        let wL : Word L' Q := fun i => w ⟨i.val, by omega⟩
        have hp2' : HasPeriod wL (q₂ - q₁) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hper2 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step (i + (q₂ - q₁)) hper1 (by dsimp [L'] at hi; omega)
          have hidx : (⟨i + (q₂ - q₁) + q₁, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + q₂, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hp3' : HasPeriod wL (p₃ - q₁) := hasPeriod_mk fun i hi => by
          have h1 := hasPeriod_step i hw3 (by dsimp [L'] at hi; omega)
          have h2 := hasPeriod_step (i + (p₃ - q₁)) hper1 (by dsimp [L'] at hi; omega)
          have hidx : (⟨i + (p₃ - q₁) + q₁, by dsimp [L'] at hi; omega⟩ : Fin L) = ⟨i + p₃, by dsimp [L'] at hi; omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp [wL]; rw [h2, hidx, ← h1]
        have hne23' : wL ⟨L' - (q₂ - q₁), by dsimp [L']; omega⟩ ≠ wL ⟨L' - (p₃ - q₁), by dsimp [L']; omega⟩ := by
          have hidx2 : (⟨L' - (q₂ - q₁), by dsimp [L']; omega⟩ : Fin L) = ⟨L - q₂, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          have hidx3 : (⟨L' - (p₃ - q₁), by dsimp [L']; omega⟩ : Fin L) = ⟨L - p₃, by omega⟩ :=
            Fin.ext (by dsimp [L']; omega)
          dsimp [wL]; rw [hidx2, hidx3]; exact hq23c
        rcases two_periods_strict_between L' (by omega) (by dsimp [L']; omega) (by omega) (by dsimp [L']; omega)
            hp2' hp3' hne23' with ⟨j₀, hj0_eq, hj0_lo, hj0_hi⟩
        have hidx3 : (⟨L' - (p₃ - q₁), by dsimp [L']; omega⟩ : Fin L) = ⟨L - p₃, by omega⟩ :=
          Fin.ext (by dsimp [L']; omega)
        dsimp [wL] at hj0_eq; rw [hidx3] at hj0_eq
        have hj_m : j₀.val + q₁ < L := by have := j₀.isLt; dsimp [L'] at *; omega
        have hstep := hasPeriod_step j₀.val hper1 hj_m
        refine ⟨⟨j₀.val + q₁, hj_m⟩, ?_, ?_, by dsimp; omega⟩
        · rw [← hstep]; exact hj0_eq
        · dsimp [L'] at hj0_lo ⊢; omega
    rcases Nat.lt_or_gt_of_ne hp12_ne with hp12 | hp21
    · have hp13 : p₁ < p₃ := by omega
      exact step_p1_min hp10 hp1L hp20 hp2L hp12 hp13 hw1 hw2 hc12 hc13 hc23
    · have hp23 : p₂ < p₃ := by omega
      rcases step_p1_min hp20 hp2L hp10 hp1L hp21 hp23 hw2 hw1 hc12.symm hc23 hc13 with ⟨j, hj1, hj2, hj3⟩
      exact ⟨j, hj1, by omega, hj3⟩

private def symToFin {q : Nat} : Sym q → Fin (q + 2)
  | .star => ⟨0, by omega⟩
  | .qmark => ⟨1, by omega⟩
  | .col c => ⟨c.val + 2, by omega⟩

private theorem symToFin_inj {q : Nat} {s₁ s₂ : Sym q} (h : symToFin s₁ = symToFin s₂) : s₁ = s₂ := by
  cases s₁ with
  | star =>
    cases s₂ with
    | star => rfl
    | qmark => simp [symToFin, Fin.ext_iff] at h
    | col b => simp [symToFin, Fin.ext_iff] at h
  | qmark =>
    cases s₂ with
    | star => simp [symToFin, Fin.ext_iff] at h
    | qmark => rfl
    | col b => simp [symToFin, Fin.ext_iff] at h
  | col a =>
    cases s₂ with
    | star => simp [symToFin, Fin.ext_iff] at h
    | qmark => simp [symToFin, Fin.ext_iff] at h
    | col b =>
      simp [symToFin, Fin.ext_iff] at h
      exact congrArg Sym.col (Fin.ext h)

private theorem sym_three_periods_distinct_strict_in_dp {L q : Nat} {w : PWord L q} {p₁ p₂ p₃ : Nat}
    (hp10 : 0 < p₁) (hp1L : p₁ < L) (hp20 : 0 < p₂) (hp2L : p₂ < L) (hp30 : 0 < p₃) (hp3L : p₃ < L)
    (hw1 : ∀ i, ∀ hi : i + p₁ < L, w ⟨i, by omega⟩ = w ⟨i + p₁, hi⟩)
    (hw2 : ∀ i, ∀ hi : i + p₂ < L, w ⟨i, by omega⟩ = w ⟨i + p₂, hi⟩)
    (hw3 : ∀ i, ∀ hi : i + p₃ < L, w ⟨i, by omega⟩ = w ⟨i + p₃, hi⟩)
    (hc12 : w ⟨L - p₁, by omega⟩ ≠ w ⟨L - p₂, by omega⟩)
    (hc13 : w ⟨L - p₁, by omega⟩ ≠ w ⟨L - p₃, by omega⟩)
    (hc23 : w ⟨L - p₂, by omega⟩ ≠ w ⟨L - p₃, by omega⟩) :
    ∃ j : Fin L, w j = w ⟨L - p₃, by omega⟩ ∧ 2 * L < j.val + p₁ + p₂ ∧ j.val < p₃ := by
  let wf : Word L (q + 2) := fun i => symToFin (w i)
  have hwf1 : HasPeriod wf p₁ := hasPeriod_mk fun i hi => congrArg symToFin (hw1 i hi).symm
  have hwf2 : HasPeriod wf p₂ := hasPeriod_mk fun i hi => congrArg symToFin (hw2 i hi).symm
  have hwf3 : HasPeriod wf p₃ := hasPeriod_mk fun i hi => congrArg symToFin (hw3 i hi).symm
  rcases three_periods_distinct_strict_in_dp L hp10 hp1L hp20 hp2L hp30 hp3L hwf1 hwf2 hwf3
      (fun h => hc12 (symToFin_inj h))
      (fun h => hc13 (symToFin_inj h))
      (fun h => hc23 (symToFin_inj h)) with ⟨j, hj, hbd, hjlt⟩
  exact ⟨j, symToFin_inj hj, hbd, hjlt⟩

private theorem sym_two_periods_0 {L q : Nat} {w : PWord L q} {q₁ q₂ : Nat}
    (hq1pos : 0 < q₁) (hq12 : q₁ < q₂) (hq2L : q₂ < L)
    (hw1 : ∀ i, ∀ hi : i + q₁ < L, w ⟨i, by omega⟩ = w ⟨i + q₁, hi⟩)
    (hw2 : ∀ i, ∀ hi : i + q₂ < L, w ⟨i, by omega⟩ = w ⟨i + q₂, hi⟩)
    (hc01 : w ⟨0, by omega⟩ ≠ w ⟨L - q₁, by omega⟩)
    (hc02 : w ⟨0, by omega⟩ ≠ w ⟨L - q₂, by omega⟩)
    (hc12 : w ⟨L - q₁, by omega⟩ ≠ w ⟨L - q₂, by omega⟩) :
    ∃ j : Fin L, w j = w ⟨0, by omega⟩ ∧ 2 * L < j.val + q₁ + q₂ := by
  let wf : Word L (q + 2) := fun i => symToFin (w i)
  have hwf1 : HasPeriod wf q₁ := hasPeriod_mk fun i hi => congrArg symToFin (hw1 i hi).symm
  have hwf2 : HasPeriod wf q₂ := hasPeriod_mk fun i hi => congrArg symToFin (hw2 i hi).symm
  rcases two_periods_0 L hq1pos hq12 hq2L hwf1 hwf2
      (fun h => hc01 (symToFin_inj h))
      (fun h => hc02 (symToFin_inj h))
      (fun h => hc12 (symToFin_inj h)) with ⟨j, hj, hbd⟩
  exact ⟨j, symToFin_inj hj, hbd⟩

private theorem sym_two_periods_strict_between {L q : Nat} {w : PWord L q} {a b : Nat}
    (ha0 : 0 < a) (haL : a < L) (hb0 : 0 < b) (hbL : b < L)
    (hwa : ∀ i, ∀ hi : i + a < L, w ⟨i, by omega⟩ = w ⟨i + a, hi⟩)
    (hwb : ∀ i, ∀ hi : i + b < L, w ⟨i, by omega⟩ = w ⟨i + b, hi⟩)
    (hne : w ⟨L - a, by omega⟩ ≠ w ⟨L - b, by omega⟩) :
    ∃ j : Fin L, w j = w ⟨L - b, by omega⟩ ∧ L - a < j.val ∧ j.val < b := by
  let wf : Word L (q + 2) := fun i => symToFin (w i)
  have hwfa : HasPeriod wf a := hasPeriod_mk fun i hi => congrArg symToFin (hwa i hi).symm
  have hwfb : HasPeriod wf b := hasPeriod_mk fun i hi => congrArg symToFin (hwb i hi).symm
  rcases two_periods_strict_between L ha0 haL hb0 hbL hwfa hwfb
      (fun h => hne (symToFin_inj h)) with ⟨j, hj, hlo, hhi⟩
  exact ⟨j, symToFin_inj hj, hlo, hhi⟩

private def CaseBSlot (mX mY dstar delta₀ : Nat) : VSlot mX mY → Prop
  | .inl i => i.val ≤ dstar ∨ (delta₀ ≤ i.val ∧ i.val ≤ delta₀ + dstar) ∨
      mX - 1 - dstar ≤ i.val ∨ (delta₀ + (mY - 1 - dstar) ≤ i.val ∧ i.val < delta₀ + mY)
  | .inr j => j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val ∨
      (mX - 1 - dstar ≤ delta₀ + j.val ∧ delta₀ + j.val < mX)

private theorem rect_caseB_reach2 {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (_hd0 : 1 ≤ delta₀)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int))) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [CaseBSlot]
      by_cases hi : i.val ≤ dstar
      · exact Or.inl hi
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    | inr j =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [CaseBSlot]
      by_cases hj : j.val ≤ dstar
      · exact Or.inl hj
      · exact Or.inr (Or.inl (by omega))
  | step u v _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · subst hu hv
      have hge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt =>
        hnoA1 p hp0 (by omega) hfmX
      dsimp [CaseBSlot]; exact Or.inr (Or.inr (Or.inl (by omega)))
    · subst hu hv
      have hge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt =>
        hnoA1 p hp0 (by omega) hfmX
      have hi2_lt := i₂.isLt
      dsimp [CaseBSlot]; exact Or.inl (by omega)
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      dsimp [CaseBSlot]; exact Or.inr (Or.inl (by omega))
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      have hj2_lt := j₂.isLt
      dsimp [CaseBSlot]; exact Or.inl (by omega)
    · subst hu hv
      dsimp [CaseBSlot] at ih ⊢
      by_cases hpos : (0 : Int) ≤ delta
      · by_cases hlt : delta < (delta₀ : Int)
        · exact absurd hfmC (rect_no_small_xy hn hpos hlt)
        · by_cases heq : delta = (delta₀ : Int)
          · have hij : i.val = delta₀ + j.val := by omega
            rcases ih with hi | ⟨hi1, hi2⟩ | hi | ⟨hi1, hi2⟩
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr ⟨by omega, by have := i.isLt; omega⟩)
            · exact Or.inr (Or.inl (by omega))
          · have hgt' : (delta₀ : Int) < delta := by omega
            have hge := rect_no_wide_xy_pos hn hgt' hfmC
            have hi_lt := i.isLt
            exact Or.inl (by omega)
      · have hneg : delta < 0 := by omega
        let r := (-delta).toNat
        have hr0 : 0 < r := by dsimp [r]; omega
        have hdeq : delta = -(r : Int) := by dsimp [r]; omega
        rw [hdeq] at hfmC hrel
        have hge : mY - 1 - dstar ≤ r := Classical.byContradiction fun hlt =>
          hnoA2 r hr0 (by omega) hfmC
        exact Or.inr (Or.inl (by omega))
    · subst hu hv
      dsimp [CaseBSlot] at ih ⊢
      by_cases hpos : (0 : Int) ≤ delta
      · by_cases hlt : delta < (delta₀ : Int)
        · exact absurd hfmC (rect_no_small_xy hn hpos hlt)
        · by_cases heq : delta = (delta₀ : Int)
          · have hij : i.val = delta₀ + j.val := by omega
            have hj_lt := j.isLt
            rcases ih with hj | hj | ⟨hj1, hj2⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inl (by omega)))
          · have hgt' : (delta₀ : Int) < delta := by omega
            have hge := rect_no_wide_xy_pos hn hgt' hfmC
            exact Or.inr (Or.inr (Or.inl (by omega)))
      · have hneg : delta < 0 := by omega
        let r := (-delta).toNat
        have hr0 : 0 < r := by dsimp [r]; omega
        have hdeq : delta = -(r : Int) := by dsimp [r]; omega
        rw [hdeq] at hfmC hrel
        have hge : mY - 1 - dstar ≤ r := Classical.byContradiction fun hlt =>
          hnoA2 r hr0 (by omega) hfmC
        have hj_lt := j.isLt
        exact Or.inl (by omega)

private theorem caseB_slot_of_X {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hmem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {i : Fin mX} (hi : X i = .col c) :
    CaseBSlot mX mY dstar delta₀ (.inl i) := by
  apply hcb (.inl i)
  apply hn.hreach (.inl i)
  dsimp [pairAt]; rw [hi]
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem caseB_slot_of_Y {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hmem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {j : Fin mY} (hj : Y j = .col c) :
    CaseBSlot mX mY dstar delta₀ (.inr j) := by
  apply hcb (.inr j)
  apply hn.hreach (.inr j)
  dsimp [pairAt]; rw [hj]
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem caseB_onXL_bounds {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hmem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXL : OnXL X Y dstar delta₀ c t) :
    delta₀ ≤ t ∧ t ≤ dstar + delta₀ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hXL.1; have ht2 := hXL.2.1
  have hs := caseB_slot_of_X hn hcb hmem (onXL_at hn hXL)
  dsimp [CaseBSlot] at hs
  omega

private theorem caseB_onXR_bounds {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hmem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXR : OnXR X Y dstar delta₀ c t) :
    mX - 1 - (dstar + delta₀) - dstar ≤ t ∨ (mY - 1 - dstar - dstar ≤ t ∧ t ≤ mY - 1 - dstar) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hXR.1; have ht2 := hXR.2.1
  have hs := caseB_slot_of_X hn hcb hmem (onXR_at hn hXR)
  dsimp [CaseBSlot] at hs
  rcases hs with h1 | ⟨_, h2⟩ | h3 | ⟨h4a, h4b⟩
  · omega
  · omega
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem caseB_onYR_bounds {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hmem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hYR : OnYR X Y dstar delta₀ c t) :
    mY - 1 - dstar - dstar ≤ t ∨ (mX - 1 - (dstar + delta₀) - dstar ≤ t ∧ t ≤ mX - 1 - (dstar + delta₀)) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hYR.1; have ht2 := hYR.2.1
  have hs := caseB_slot_of_Y hn hcb hmem (onYR_at hn hYR)
  dsimp [CaseBSlot] at hs
  rcases hs with h1 | h2 | ⟨h3a, h3b⟩
  · omega
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem onXR_to_onYR_of_le {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hXR : OnXR X Y dstar delta₀ a t)
    (hle : mY - 1 - dstar ≤ mX - 1 - (dstar + delta₀))
    (htRY : t ≤ mY - 1 - dstar) :
    OnYR X Y dstar delta₀ a t := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hXR.1
  refine ⟨ht1, htRY, Or.inl ⟨by omega, by omega, ?_, ?_⟩⟩
  · intro j hj
    have hC1 := hn.hfc0.2 (delta₀ + j) (by omega) j (by omega) (by omega)
    have hC2 := hn.hfc0.2 (delta₀ + (j + t)) (by omega) (j + t) hj (by omega)
    rcases hXR.2.2 with hbX | hbCp
    · have h1 := hbX.2.2.1 (delta₀ + j) (by omega)
      have hidx : (⟨delta₀ + j + t, by omega⟩ : Fin mX) = ⟨delta₀ + (j + t), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      rw [← hC1, ← hC2]; exact h1
    · have h1 := hbCp.1 (delta₀ + (j + t)) (by omega) j (by omega) (by omega)
      rw [hC2] at h1
      refine ⟨h1.2.1, h1.1, ?_⟩
      rcases h1.2.2 with h | ⟨hs, hc⟩ | ⟨hc, hs⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨hc, hs⟩)
      · exact Or.inr (Or.inl ⟨hs, hc⟩)
  · refine ⟨dstar, by omega, Or.inl ⟨(hn.hstarY ⟨dstar, by omega⟩).mpr rfl, ?_⟩⟩
    have hC := hn.hfc0.2 (delta₀ + (dstar + t)) (by omega) (dstar + t) (by omega) (by omega)
    have hidx : (⟨delta₀ + (dstar + t), by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hC
    rw [← hC]; exact onXR_at hn hXR

private theorem onYR_to_onXR_of_le {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hYR : OnYR X Y dstar delta₀ a t)
    (hle : mX - 1 - (dstar + delta₀) ≤ mY - 1 - dstar)
    (htRX : t ≤ mX - 1 - (dstar + delta₀)) :
    OnXR X Y dstar delta₀ a t := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hYR.1
  refine ⟨ht1, htRX, Or.inr ⟨?_, ?_⟩⟩
  · intro x hx y hy hrel
    have hC2 := hn.hfc0.2 x hx (y + t) (by omega) (by omega)
    rcases hYR.2.2 with hbY | hbCm
    · have h1 := hbY.2.2.1 y (by omega)
      rw [← hC2] at h1
      refine ⟨h1.2.1, h1.1, ?_⟩
      rcases h1.2.2 with h | ⟨hs, hc⟩ | ⟨hc, hs⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨hc, hs⟩)
      · exact Or.inr (Or.inl ⟨hs, hc⟩)
    · have hC1 := hn.hfc0.2 (delta₀ + y) (by omega) y hy (by omega)
      have h1 := hbCm.1 (delta₀ + y) (by omega) (y + t) (by omega) (by omega)
      rw [hC1, ← hC2] at h1
      refine ⟨h1.2.1, h1.1, ?_⟩
      rcases h1.2.2 with h | ⟨hs, hc⟩ | ⟨hc, hs⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨hc, hs⟩)
      · exact Or.inr (Or.inl ⟨hs, hc⟩)
  · refine ⟨dstar + delta₀ + t, by omega, dstar, by omega, by omega,
      Or.inr ⟨?_, (hn.hstarY ⟨dstar, by omega⟩).mpr rfl⟩⟩
    have hC := hn.hfc0.2 (dstar + delta₀ + t) (by omega) (dstar + t) (by omega) (by omega)
    rw [hC]; exact onYR_at hn hYR

private def OnRLow {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  t ≤ min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) ∧
  (OnXR X Y dstar delta₀ c t ∨ OnYR X Y dstar delta₀ c t)

private def OnRHi {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) < t ∧
  (OnXR X Y dstar delta₀ c t ∨ OnYR X Y dstar delta₀ c t)

private def PureOnXL {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  OnXL X Y dstar delta₀ c t ∧
  (Blocks1 X c t → mX - 1 - (dstar + delta₀) < t) ∧
  (BlocksCross X Y c ((delta₀ : Int) - (t : Int)) → mY - 1 - dstar < t)

private theorem onRLow_at_X {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnRLow X Y dstar delta₀ a t) :
    X ⟨dstar + delta₀ + t, by have := hn.hmX; have := hn.hdelta_le; have := h.1; omega⟩ = .col a := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hle := h.1
  rcases h.2 with hXR | hYR
  · exact onXR_at hn hXR
  · have hC := hn.hfc0.2 (dstar + delta₀ + t) (by omega) (dstar + t) (by omega) (by omega)
    rw [hC]; exact onYR_at hn hYR

private theorem onRLow_at_Y {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnRLow X Y dstar delta₀ a t) :
    Y ⟨dstar + t, by have := hn.hmY; have := h.1; omega⟩ = .col a := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hle := h.1
  rcases h.2 with hXR | hYR
  · have hC := hn.hfc0.2 (dstar + delta₀ + t) (by omega) (dstar + t) (by omega) (by omega)
    rw [← hC]; exact onXR_at hn hXR
  · exact onYR_at hn hYR

private theorem onRLow_shift_neg_Y {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnRLow X Y dstar delta₀ a t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar) :
    Y ⟨dstar + t - j, by have := hn.hmY; have := h.1; omega⟩ =
      Y ⟨dstar - j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hle := h.1
  rcases h.2 with hXR | hYR
  · have hC := hn.hfc0.2 (dstar + delta₀ + t - j) (by omega) (dstar + t - j) (by omega) (by omega)
    rw [← hC]; exact onXR_shift_neg hn hXR hj1 hjd
  · exact onYR_shift_neg hn hYR hj1 hjd

private theorem onRLow_pos {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (h : OnRLow X Y dstar delta₀ c t) : dstar + 1 ≤ t := by
  rcases h.2 with hXR | hYR
  · exact hXR.1
  · exact hYR.1

private theorem onRHi_bounds {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hmem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (h : OnRHi X Y dstar delta₀ c t) :
    (mY - 1 - dstar < mX - 1 - (dstar + delta₀) ∧
      OnXR X Y dstar delta₀ c t ∧
      mX - 1 - (dstar + delta₀) - dstar ≤ t ∧ t ≤ mX - 1 - (dstar + delta₀)) ∨
    (mX - 1 - (dstar + delta₀) < mY - 1 - dstar ∧
      OnYR X Y dstar delta₀ c t ∧
      mY - 1 - dstar - dstar ≤ t ∧ t ≤ mY - 1 - dstar) := by
  have hlt := h.1
  rcases h.2 with hXR | hYR
  · have htR := hXR.2.1
    rcases caseB_onXR_bounds hn hcb hmem hXR with h1 | ⟨_, h2⟩
    · exact Or.inl ⟨by omega, hXR, h1, htR⟩
    · exfalso; omega
  · have htR := hYR.2.1
    rcases caseB_onYR_bounds hn hcb hmem hYR with h1 | ⟨_, h2⟩
    · exact Or.inr ⟨by omega, hYR, h1, htR⟩
    · exfalso; omega

private theorem onRLow_bounds {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hmem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (h : OnRLow X Y dstar delta₀ c t) :
    min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) - dstar ≤ t ∧
    t ≤ min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) := by
  have hle := h.1
  rcases h.2 with hXR | hYR
  · rcases caseB_onXR_bounds hn hcb hmem hXR with h1 | ⟨h2a, h2b⟩
    · exact ⟨by omega, hle⟩
    · exact ⟨by omega, hle⟩
  · rcases caseB_onYR_bounds hn hcb hmem hYR with h1 | ⟨h2a, h2b⟩
    · exact ⟨by omega, hle⟩
    · exact ⟨by omega, hle⟩

private theorem rect11Norm_mk_perm {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₀ a₁ a₂ a₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h0 : a₀ = c₀ ∨ a₀ = c₁ ∨ a₀ = c₂ ∨ a₀ = c₃)
    (h1 : a₁ = c₀ ∨ a₁ = c₁ ∨ a₁ = c₂ ∨ a₁ = c₃)
    (h2 : a₂ = c₀ ∨ a₂ = c₁ ∨ a₂ = c₂ ∨ a₂ = c₃)
    (h3 : a₃ = c₀ ∨ a₃ = c₁ ∨ a₃ = c₂ ∨ a₃ = c₃)
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha03 : a₀ ≠ a₃)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) :
    Rect11Norm X Y dstar delta₀ a₀ a₁ a₂ a₃ := by
  have hb_of : ∀ {x : Fin q}, (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) → Blocks2 X Y x := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hn.hb0
    · exact hn.hb1
    · exact hn.hb2
    · exact hn.hb3
  refine ⟨hn.hd1, hn.hmX, hn.hmY, hn.hbig, hn.hdelta_le, hn.hdelta0_lt, hn.hstarY, hn.hstarX,
    hn.hfc0, hn.hnq, ?_, ha01, ha02, ha03, ha12, ha13, ha23,
    hb_of h0, hb_of h1, hb_of h2, hb_of h3⟩
  intro u hu
  apply hn.hreach u
  have toC : ∀ {x : Fin q}, (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) → pairAt X Y u = .col x →
      pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
      pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃ := by
    intro x hx hux
    rw [hux]
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hu with hu0 | hu1 | hu2 | hu3
  · exact toC h0 hu0
  · exact toC h1 hu1
  · exact toC h2 hu2
  · exact toC h3 hu3

private theorem onR_two_close_right {mX mY q dstar delta₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (_hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (ha : OnRLow X Y dstar delta₀ a ta)
    (hb : OnRLow X Y dstar delta₀ b tb)
    (hlt : ta < tb) :
    VcoreRightTwoClose Y dstar a b (tb - ta) := by
  have ⟨hlo, _⟩ := onRLow_bounds hn hcb ha_mem ha
  have hle_b := hb.1
  have hclose : tb - ta ≤ dstar := by omega
  by_cases hcmp : mY - 1 - dstar ≤ mX - 1 - (dstar + delta₀)
  · have haY : OnYR X Y dstar delta₀ a ta := by
      rcases ha.2 with hXR | hYR
      · exact onXR_to_onYR_of_le hn hXR hcmp (by have := ha.1; omega)
      · exact hYR
    have hbY : OnYR X Y dstar delta₀ b tb := by
      rcases hb.2 with hXR | hYR
      · exact onXR_to_onYR_of_le hn hXR hcmp (by omega)
      · exact hYR
    exact onYR_two_close hn haY hbY hlt hclose
  · have hcmp' : mX - 1 - (dstar + delta₀) ≤ mY - 1 - dstar := by omega
    have haX : OnXR X Y dstar delta₀ a ta := by
      rcases ha.2 with hXR | hYR
      · exact hXR
      · exact onYR_to_onXR_of_le hn hYR hcmp' (by have := ha.1; omega)
    have hbX : OnXR X Y dstar delta₀ b tb := by
      rcases hb.2 with hXR | hYR
      · exact hXR
      · exact onYR_to_onXR_of_le hn hYR hcmp' (by omega)
    exact onXR_two_close hn haX hbX hlt hclose

private theorem onRLow_3_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnRLow X Y dstar delta₀ a ta)
    (hb : OnRLow X Y dstar delta₀ b tb)
    (hc : OnRLow X Y dstar delta₀ c tc) : False := by
  have step3 : ∀ {x y z : Fin q} {tx ty tz : Nat},
      (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) →
      (y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) →
      (z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) →
      x ≠ y → y ≠ z →
      OnRLow X Y dstar delta₀ x tx → OnRLow X Y dstar delta₀ y ty → OnRLow X Y dstar delta₀ z tz →
      tx ≤ ty → ty ≤ tz → False := by
    intro x y z tx ty tz hx hy hz hxy hyz hox hoy hoz h12 h23
    have hne12 : tx ≠ ty := by
      intro heq; subst heq
      have h1 := onRLow_at_Y hn hox; rw [onRLow_at_Y hn hoy] at h1
      exact hxy (sym_col_inj_r h1.symm)
    have hne23 : ty ≠ tz := by
      intro heq; subst heq
      have h1 := onRLow_at_Y hn hoy; rw [onRLow_at_Y hn hoz] at h1
      exact hyz (sym_col_inj_r h1.symm)
    have h12_lt : tx < ty := by omega
    have h23_lt : ty < tz := by omega
    have h13_lt : tx < tz := by omega
    have h12_v := onR_two_close_right hn hcb hx hy hox hoy h12_lt
    have h23_v := onR_two_close_right hn hcb hy hz hoy hoz h23_lt
    have h13_v := onR_two_close_right hn hcb hx hz hox hoz h13_lt
    have hidx : tz - tx = (ty - tx) + (tz - ty) := by omega
    rw [hidx] at h13_v
    exact vcore_right_3_contra h12_v h23_v h13_v hxy
  rcases Nat.le_total ta tb with hab_le | hba_le
  · rcases Nat.le_total tb tc with hbc_le | hcb_le
    · exact step3 ha_mem hb_mem hc_mem hab hbc ha hb hc hab_le hbc_le
    · rcases Nat.le_total ta tc with hac_le | hca_le
      · exact step3 ha_mem hc_mem hb_mem hac hbc.symm ha hc hb hac_le hcb_le
      · exact step3 hc_mem ha_mem hb_mem hac.symm hab hc ha hb hca_le hab_le
  · rcases Nat.le_total ta tc with hac_le | hca_le
    · exact step3 hb_mem ha_mem hc_mem hab.symm hac hb ha hc hba_le hac_le
    · rcases Nat.le_total tb tc with hbc_le | hcb_le
      · exact step3 hb_mem hc_mem ha_mem hbc hac.symm hb hc ha hbc_le hca_le
      · exact step3 hc_mem hb_mem ha_mem hbc.symm hab.symm hc hb ha hcb_le hba_le

private theorem onRHi_3_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnRHi X Y dstar delta₀ a ta)
    (hb : OnRHi X Y dstar delta₀ b tb)
    (hc : OnRHi X Y dstar delta₀ c tc) : False := by
  rcases onRHi_bounds hn hcb ha_mem ha with ⟨hcmp, haX, ha1, ha2⟩ | ⟨hcmp, haY, ha1, ha2⟩
  · rcases onRHi_bounds hn hcb hb_mem hb with ⟨_, hbX, hb1, hb2⟩ | ⟨hcmp', _, _, _⟩
    · rcases onRHi_bounds hn hcb hc_mem hc with ⟨_, hcX, hc1, hc2⟩ | ⟨hcmp', _, _, _⟩
      · exact onXR_3_contra hn hab hac hbc haX hbX hcX
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      · omega
    · omega
  · rcases onRHi_bounds hn hcb hb_mem hb with ⟨hcmp', _, _, _⟩ | ⟨_, hbY, hb1, hb2⟩
    · omega
    · rcases onRHi_bounds hn hcb hc_mem hc with ⟨hcmp', _, _, _⟩ | ⟨_, hcY, hc1, hc2⟩
      · omega
      · exact onYR_3_contra hn hab hac hbc haY hbY hcY
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem caseB_classify {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    {c : Fin q} (hbc : Blocks2 X Y c) :
    (∃ t, 1 ≤ t ∧ t ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ c t) ∨
    (∃ t, PureOnXL X Y dstar delta₀ c t) ∨
    (∃ t, OnRLow X Y dstar delta₀ c t) ∨
    (∃ t, OnRHi X Y dstar delta₀ c t) := by
  rcases rect_blocks2_to_disp hn hbc with ⟨t, ht1, _, hdisp⟩
  by_cases hts : t ≤ dstar
  · exact Or.inl ⟨t, ht1, hts, hdisp⟩
  · have ht_long : dstar + 1 ≤ t := by omega
    have classify_R : ∀ {t' : Nat}, (OnXR X Y dstar delta₀ c t' ∨ OnYR X Y dstar delta₀ c t') →
        (∃ u, OnRLow X Y dstar delta₀ c u) ∨ (∃ u, OnRHi X Y dstar delta₀ c u) := by
      intro t' hR
      by_cases hle : t' ≤ min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar)
      · exact Or.inl ⟨t', hle, hR⟩
      · exact Or.inr ⟨t', by omega, hR⟩
    rcases rect_disp_long_to_side hn ht_long hdisp with hXL | hXR | hYR
    · by_cases hX : Blocks1 X c t ∧ t ≤ mX - 1 - (dstar + delta₀)
      · exact Or.inr (Or.inr (classify_R (Or.inl ⟨hXL.1, hX.2, Or.inl hX.1⟩)))
      · by_cases hCm : BlocksCross X Y c ((delta₀ : Int) - (t : Int)) ∧ t ≤ mY - 1 - dstar
        · exact Or.inr (Or.inr (classify_R (Or.inr ⟨hXL.1, hCm.2, Or.inr hCm.1⟩)))
        · refine Or.inr (Or.inl ⟨t, hXL, ?_, ?_⟩)
          · intro hbX
            apply Classical.byContradiction; intro hle
            exact hX ⟨hbX, by omega⟩
          · intro hbCm
            apply Classical.byContradiction; intro hle
            exact hCm ⟨hbCm, by omega⟩
    · exact Or.inr (Or.inr (classify_R (Or.inl hXR)))
    · exact Or.inr (Or.inr (classify_R (Or.inr hYR)))

private theorem rect_caseB_no_short {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {s₀ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ s₀ x y z)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) : False := by
  have hx_mem : x = s₀ ∨ x = x ∨ x = y ∨ x = z := Or.inr (Or.inl rfl)
  have hy_mem : y = s₀ ∨ y = x ∨ y = y ∨ y = z := Or.inr (Or.inr (Or.inl rfl))
  have hz_mem : z = s₀ ∨ z = x ∨ z = y ∨ z = z := Or.inr (Or.inr (Or.inr rfl))
  have hxs : x ≠ s₀ := hn.h01.symm
  have hys : y ≠ s₀ := hn.h02.symm
  have hzs : z ≠ s₀ := hn.h03.symm
  have hxy : x ≠ y := hn.h12
  have hxz : x ≠ z := hn.h13
  have hyz : y ≠ z := hn.h23
  have hbx : Blocks2 X Y x := hn.hb1
  have hby : Blocks2 X Y y := hn.hb2
  have hbz : Blocks2 X Y z := hn.hb3
  have kill_2XL : ∀ {a b : Fin q} {ta tb : Nat},
      (a = s₀ ∨ a = x ∨ a = y ∨ a = z) →
      (b = s₀ ∨ b = x ∨ b = y ∨ b = z) →
      a ≠ s₀ → b ≠ s₀ → a ≠ b →
      PureOnXL X Y dstar delta₀ a ta → PureOnXL X Y dstar delta₀ b tb → False := by
    intro a b ta tb ha_mem hb_mem has hbs hab ha hb
    have hba := caseB_onXL_bounds hn hcb ha_mem ha.1
    have hbb := caseB_onXL_bounds hn hcb hb_mem hb.1
    exact rect_short_forbids_2XL hn ht01 ht0d hs0 ha.1 hb.1 has hbs hab ⟨by omega, by omega⟩
  have kill_2RLow : ∀ {a b : Fin q} {ta tb : Nat},
      (a = s₀ ∨ a = x ∨ a = y ∨ a = z) →
      (b = s₀ ∨ b = x ∨ b = y ∨ b = z) →
      a ≠ s₀ → b ≠ s₀ → a ≠ b →
      OnRLow X Y dstar delta₀ a ta → OnRLow X Y dstar delta₀ b tb → False := by
    intro a b ta tb ha_mem hb_mem has hbs hab ha hb
    by_cases heq : ta = tb
    · subst heq; have h1 := onRLow_at_Y hn ha; rw [onRLow_at_Y hn hb] at h1
      exact hab (sym_col_inj_r h1.symm)
    · by_cases hlt : ta < tb
      · exact vcore_right_forbids_short (onR_two_close_right hn hcb ha_mem hb_mem ha hb hlt)
          hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) has.symm hbs.symm
      · exact vcore_right_forbids_short (onR_two_close_right hn hcb hb_mem ha_mem hb ha (by omega))
          hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) hbs.symm has.symm
  have kill_2RHi : ∀ {a b : Fin q} {ta tb : Nat},
      (a = s₀ ∨ a = x ∨ a = y ∨ a = z) →
      (b = s₀ ∨ b = x ∨ b = y ∨ b = z) →
      a ≠ s₀ → b ≠ s₀ → a ≠ b →
      OnRHi X Y dstar delta₀ a ta → OnRHi X Y dstar delta₀ b tb → False := by
    intro a b ta tb ha_mem hb_mem has hbs hab ha hb
    rcases onRHi_bounds hn hcb ha_mem ha with ⟨_, haX, ha1, ha2⟩ | ⟨_, haY, ha1, ha2⟩
    · rcases onRHi_bounds hn hcb hb_mem hb with ⟨_, hbX, hb1, hb2⟩ | ⟨_, _, _, _⟩
      · exact rect_short_forbids_2XR hn ht01 ht0d hs0 haX hbX has hbs hab ⟨by omega, by omega⟩
      · omega
    · rcases onRHi_bounds hn hcb hb_mem hb with ⟨_, _, _, _⟩ | ⟨_, hbY, hb1, hb2⟩
      · omega
      · exact rect_short_forbids_2YR hn ht01 ht0d hs0 haY hbY has hbs hab ⟨by omega, by omega⟩
  have kill_Low_Hi : ∀ {a b : Fin q} {ta tb : Nat},
      (a = s₀ ∨ a = x ∨ a = y ∨ a = z) →
      (b = s₀ ∨ b = x ∨ b = y ∨ b = z) →
      a ≠ s₀ → b ≠ s₀ → a ≠ b →
      OnRLow X Y dstar delta₀ a ta → OnRHi X Y dstar delta₀ b tb → False := by
    intro a b ta tb ha_mem hb_mem has hbs _hab ha hb
    rcases onRHi_bounds hn hcb hb_mem hb with ⟨hcmp, hbX, _, _⟩ | ⟨hcmp, hbY, _, _⟩
    · have haY : OnYR X Y dstar delta₀ a ta := by
        rcases ha.2 with haX | haY
        · exact onXR_to_onYR_of_le hn haX (by omega) (by have := ha.1; omega)
        · exact haY
      exact rect_short_forbids_both_right hn ht01 ht0d hs0 hbX hbs haY has
    · have haX : OnXR X Y dstar delta₀ a ta := by
        rcases ha.2 with haX | haY
        · exact haX
        · exact onYR_to_onXR_of_le hn haY (by omega) (by have := ha.1; omega)
      exact rect_short_forbids_both_right hn ht01 ht0d hs0 haX has hbY hbs
  have no_short_other : ∀ {a : Fin q}, a ≠ s₀ → Blocks2 X Y a →
      (∃ t, PureOnXL X Y dstar delta₀ a t) ∨
      (∃ t, OnRLow X Y dstar delta₀ a t) ∨
      (∃ t, OnRHi X Y dstar delta₀ a t) := by
    intro a has hba
    rcases caseB_classify hn hba with ⟨t, ht1, htd, hdisp⟩ | hrest
    · exact absurd (rect_short_disp_at_most_one hn ht01 ht0d ht1 htd hs0 hdisp) has.symm
    · exact hrest
  rcases no_short_other hxs hbx with ⟨tx, hPx⟩ | ⟨tx, hLx⟩ | ⟨tx, hHx⟩ <;>
  rcases no_short_other hys hby with ⟨ty, hPy⟩ | ⟨ty, hLy⟩ | ⟨ty, hHy⟩ <;>
  rcases no_short_other hzs hbz with ⟨tz, hPz⟩ | ⟨tz, hLz⟩ | ⟨tz, hHz⟩
  · exact kill_2XL hx_mem hy_mem hxs hys hxy hPx hPy
  · exact kill_2XL hx_mem hy_mem hxs hys hxy hPx hPy
  · exact kill_2XL hx_mem hy_mem hxs hys hxy hPx hPy
  · exact kill_2XL hx_mem hz_mem hxs hzs hxz hPx hPz
  · exact kill_2RLow hy_mem hz_mem hys hzs hyz hLy hLz
  · exact kill_Low_Hi hy_mem hz_mem hys hzs hyz hLy hHz
  · exact kill_2XL hx_mem hz_mem hxs hzs hxz hPx hPz
  · exact kill_Low_Hi hz_mem hy_mem hzs hys hyz.symm hLz hHy
  · exact kill_2RHi hy_mem hz_mem hys hzs hyz hHy hHz
  · exact kill_2XL hy_mem hz_mem hys hzs hyz hPy hPz
  · exact kill_2RLow hx_mem hz_mem hxs hzs hxz hLx hLz
  · exact kill_Low_Hi hx_mem hz_mem hxs hzs hxz hLx hHz
  · exact kill_2RLow hx_mem hy_mem hxs hys hxy hLx hLy
  · exact kill_2RLow hx_mem hy_mem hxs hys hxy hLx hLy
  · exact kill_2RLow hx_mem hy_mem hxs hys hxy hLx hLy
  · exact kill_Low_Hi hx_mem hy_mem hxs hys hxy hLx hHy
  · exact kill_Low_Hi hx_mem hy_mem hxs hys hxy hLx hHy
  · exact kill_2RHi hy_mem hz_mem hys hzs hyz hHy hHz
  · exact kill_2XL hy_mem hz_mem hys hzs hyz hPy hPz
  · exact kill_Low_Hi hz_mem hx_mem hzs hxs hxz.symm hLz hHx
  · exact kill_2RHi hx_mem hz_mem hxs hzs hxz hHx hHz
  · exact kill_Low_Hi hy_mem hx_mem hys hxs hxy.symm hLy hHx
  · exact kill_2RLow hy_mem hz_mem hys hzs hyz hLy hLz
  · exact kill_Low_Hi hy_mem hz_mem hys hzs hyz hLy hHz
  · exact kill_2RHi hx_mem hy_mem hxs hys hxy hHx hHy
  · exact kill_2RHi hx_mem hy_mem hxs hys hxy hHx hHy
  · exact kill_2RHi hx_mem hy_mem hxs hys hxy hHx hHy

private theorem caseB_121_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hab : a ≠ b)
    (ha : OnRLow X Y dstar delta₀ a ta)
    (hb : OnRLow X Y dstar delta₀ b tb)
    (hc : OnRHi X Y dstar delta₀ c tc) : False := by
  have hmY := hn.hmY; have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have htc_gt := hc.1
  have htc_le : tc ≤ max (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) := by
    rcases onRHi_bounds hn hcb hc_mem hc with ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> omega
  have step : ∀ {x y : Fin q} {tx ty : Nat},
      (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) →
      (y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) →
      OnRLow X Y dstar delta₀ x tx → OnRLow X Y dstar delta₀ y ty → tx < ty → False := by
    intro x y tx ty hx_m hy_m hx hy hlt
    have htx1 := onRLow_pos hx
    have hty_le := hy.1
    have hv := onR_two_close_right hn hcb hx_m hy_m hx hy hlt
    have hdp_pos := hv.hd_pos
    have hdp_le := hv.hd_le
    have hYdp : Y ⟨dstar + (ty - tx), by omega⟩ = .col y := hv.hb
    have hs := caseB_slot_of_Y hn hcb hy_m hYdp
    dsimp [CaseBSlot] at hs
    rcases hs with h1 | h2 | ⟨h3a, _⟩ <;> omega
  rcases Nat.lt_trichotomy ta tb with hlt | heq | hgt
  · exact step ha_mem hb_mem ha hb hlt
  · subst heq; have h1 := onRLow_at_Y hn ha; rw [onRLow_at_Y hn hb] at h1
    exact hab (sym_col_inj_r h1.symm)
  · exact step hb_mem ha_mem hb ha hgt

private theorem caseB_211_contra {mX mY q dstar delta₀ t₁ t₂ ta : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ d₁ d₂ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hd1_mem : d₁ = c₀ ∨ d₁ = c₁ ∨ d₁ = c₂ ∨ d₁ = c₃)
    (hd2_mem : d₂ = c₀ ∨ d₂ = c₁ ∨ d₂ = c₂ ∨ d₂ = c₃)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (_hd12 : d₁ ≠ d₂) (hd2a : d₂ ≠ a)
    (h1 : PureOnXL X Y dstar delta₀ d₁ t₁)
    (h2 : PureOnXL X Y dstar delta₀ d₂ t₂)
    (ha : OnRLow X Y dstar delta₀ a ta)
    (hlt : t₁ < t₂) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have h1b := caseB_onXL_bounds hn hcb hd1_mem h1.1
  have h2b := caseB_onXL_bounds hn hcb hd2_mem h2.1
  have hta1 := onRLow_pos ha
  have hta_le := ha.1
  have ht1_gt : ta < t₁ := by
    rcases h1.1.2.2 with hbX | hbCm
    · have := h1.2.1 hbX; omega
    · have := h1.2.2 hbCm; omega
  have ht2_gt : ta < t₂ := by omega
  have hclose : t₂ - t₁ ≤ dstar := by omega
  have hv := onXL_two_close hn h1.1 h2.1 hlt hclose
  let d := t₂ - t₁
  have hd_pos : 1 ≤ d := hv.hd_pos
  have hd_le : d ≤ dstar := hv.hd_le
  have hYd_hi : Y ⟨dstar + d, by omega⟩ = .col d₁ := hv.ha
  have hYd_lo : Y ⟨dstar - d, by omega⟩ = .col d₂ := hv.hb
  have hs_d := caseB_slot_of_Y hn hcb hd1_mem hYd_hi
  dsimp [CaseBSlot] at hs_d
  have hRmin_le : min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) ≤ dstar + d := by
    rcases hs_d with hs1 | hs2 | ⟨hs3, _⟩ <;> omega
  have hta_d : ta ≤ dstar + d := by omega
  let k₂ := dstar + delta₀ + ta - t₂
  have hk2_lt : k₂ < mX := by dsimp [k₂]; omega
  have hk2_lt_star : k₂ < dstar + delta₀ := by dsimp [k₂]; omega
  have hXk2 : X ⟨k₂, hk2_lt⟩ = .col a := by
    rcases h2.1.2.2 with hbX | hbCm
    · have hmatch := hbX.2.2.1 k₂ (by dsimp [k₂]; omega)
      have hidx : (⟨k₂ + t₂, by dsimp [k₂]; omega⟩ : Fin mX) = ⟨dstar + delta₀ + ta, by omega⟩ :=
        Fin.ext (by dsimp [k₂]; omega)
      rw [hidx, onRLow_at_X hn ha] at hmatch
      rcases hmatch.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨k₂, hk2_lt⟩).mp hs; dsimp at this; omega
      · exact absurd hs sym_col_ne_star_r
    · have hmatch := hbCm.1 k₂ hk2_lt (dstar + ta) (by omega) (by dsimp [k₂]; omega)
      rw [onRLow_at_Y hn ha] at hmatch
      rcases hmatch.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨k₂, hk2_lt⟩).mp hs; dsimp at this; omega
      · exact absurd hs sym_col_ne_star_r
  have hs_k2 := caseB_slot_of_X hn hcb ha_mem hXk2
  dsimp [CaseBSlot] at hs_k2
  have hk2_mid : delta₀ ≤ k₂ ∧ k₂ ≤ delta₀ + dstar := by
    rcases hs_k2 with hk1 | ⟨hk2a, hk2b⟩ | hk3 | ⟨hk4a, _⟩
    · dsimp [k₂] at hk1; omega
    · exact ⟨hk2a, hk2b⟩
    · dsimp [k₂] at hk3; omega
    · dsimp [k₂] at hk4a; omega
  let ja₂ := k₂ - delta₀
  have hja2_lt : ja₂ < dstar := by
    have hle : ja₂ ≤ dstar := by dsimp [ja₂]; omega
    have hne : ja₂ ≠ dstar := by
      intro heq
      have hC := hn.hfc0.2 k₂ hk2_lt ja₂ (by omega) (by dsimp [ja₂]; omega)
      rw [hXk2] at hC
      have hidx : (⟨ja₂, by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ := Fin.ext heq
      rw [hidx, (hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hC
      exact sym_col_ne_star_r hC
    omega
  have hYja2 : Y ⟨ja₂, by omega⟩ = .col a := by
    have hC := hn.hfc0.2 k₂ hk2_lt ja₂ (by omega) (by dsimp [ja₂]; omega)
    rw [← hC]; exact hXk2
  have hstep_X : X ⟨dstar + delta₀ + (ta - d), by omega⟩ = .col d₂ := by
    have hC := hn.hfc0.2 (dstar + delta₀ + (ta - d)) (by omega) (dstar + ta - d) (by omega) (by omega)
    have hshift := onRLow_shift_neg_Y hn ha hd_pos hd_le
    rw [hC, hshift, hYd_lo]
  have hXk2_c2 : X ⟨k₂, hk2_lt⟩ = .col d₂ := by
    rcases h1.1.2.2 with hbX | hbCm
    · have hmatch := hbX.2.2.1 k₂ (by dsimp [k₂, ja₂] at *; omega)
      have hidx : (⟨k₂ + t₁, by dsimp [k₂]; omega⟩ : Fin mX) = ⟨dstar + delta₀ + (ta - d), by omega⟩ :=
        Fin.ext (by dsimp [k₂, d]; omega)
      rw [hidx, hstep_X] at hmatch
      rcases hmatch.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨k₂, hk2_lt⟩).mp hs; dsimp at this; omega
      · exact absurd hs sym_col_ne_star_r
    · have hmatch := hbCm.1 k₂ hk2_lt (dstar + ta - d) (by omega) (by dsimp [k₂, d]; omega)
      have hshift := onRLow_shift_neg_Y hn ha hd_pos hd_le
      rw [hshift, hYd_lo] at hmatch
      rcases hmatch.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨k₂, hk2_lt⟩).mp hs; dsimp at this; omega
      · exact absurd hs sym_col_ne_star_r
  rw [hXk2] at hXk2_c2
  exact hd2a (sym_col_inj_r hXk2_c2.symm)

private theorem caseB_112_contra {mX mY q dstar delta₀ td ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ d a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcb : ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseBSlot mX mY dstar delta₀ u)
    (hd_mem : d = c₀ ∨ d = c₁ ∨ d = c₂ ∨ d = c₃)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : PureOnXL X Y dstar delta₀ d td)
    (ha : OnRLow X Y dstar delta₀ a ta)
    (hb : OnRHi X Y dstar delta₀ b tb)
    (hc : OnRHi X Y dstar delta₀ c tc)
    (hlt : tb < tc) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hd_bd := caseB_onXL_bounds hn hcb hd_mem hd.1
  have hta1 := onRLow_pos ha
  have hta_le := ha.1
  have hv : VcoreRightTwoClose Y dstar b c (tc - tb) := by
    rcases onRHi_bounds hn hcb hb_mem hb with ⟨_, hbX, hb1, hb2⟩ | ⟨_, hbY, hb1, hb2⟩
    · rcases onRHi_bounds hn hcb hc_mem hc with ⟨_, hcX, hc1, hc2⟩ | ⟨_, _, _, _⟩
      · exact onXR_two_close hn hbX hcX hlt (by omega)
      · omega
    · rcases onRHi_bounds hn hcb hc_mem hc with ⟨_, _, _, _⟩ | ⟨_, hcY, hc1, hc2⟩
      · omega
      · exact onYR_two_close hn hbY hcY hlt (by omega)
  let dp := tc - tb
  have hdp_pos : 1 ≤ dp := hv.hd_pos
  have hdp_le : dp ≤ dstar := hv.hd_le
  have hYdp_lo : Y ⟨dstar - dp, by omega⟩ = .col b := hv.ha
  have hYdp_hi : Y ⟨dstar + dp, by omega⟩ = .col c := hv.hb
  have htb_gt : min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) < tb := hb.1
  have htc_le : tc ≤ max (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) := by
    rcases onRHi_bounds hn hcb hc_mem hc with ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> omega
  have hs_dp := caseB_slot_of_Y hn hcb hc_mem hYdp_hi
  dsimp [CaseBSlot] at hs_dp
  have hRmin_le : min (mX - 1 - (dstar + delta₀)) (mY - 1 - dstar) ≤ dstar + dp := by
    rcases hs_dp with hs1 | hs2 | ⟨hs3, _⟩
    · omega
    · omega
    · omega
  have hta_dp : ta ≤ dstar + dp := by omega
  have htd_gt : ta < td := by
    rcases hd.1.2.2 with hbX | hbCm
    · have := hd.2.1 hbX; omega
    · have := hd.2.2 hbCm; omega
  let id_ := dstar + delta₀ - td
  let k₁ := id_ + ta
  have hk1_lt : k₁ < mX := by dsimp [k₁, id_]; omega
  have hk1_lt_star : k₁ < dstar + delta₀ := by dsimp [k₁, id_]; omega
  have hXk1 : X ⟨k₁, hk1_lt⟩ = .col a := by
    rcases hd.1.2.2 with hbX | hbCm
    · have hmatch := hbX.2.2.1 k₁ (by dsimp [k₁, id_]; omega)
      have hidx : (⟨k₁ + td, by dsimp [k₁, id_]; omega⟩ : Fin mX) = ⟨dstar + delta₀ + ta, by omega⟩ :=
        Fin.ext (by dsimp [k₁, id_]; omega)
      rw [hidx, onRLow_at_X hn ha] at hmatch
      rcases hmatch.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨k₁, hk1_lt⟩).mp hs; dsimp at this; omega
      · exact absurd hs sym_col_ne_star_r
    · have hmatch := hbCm.1 k₁ hk1_lt (dstar + ta) (by omega) (by dsimp [k₁, id_]; omega)
      rw [onRLow_at_Y hn ha] at hmatch
      rcases hmatch.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨k₁, hk1_lt⟩).mp hs; dsimp at this; omega
      · exact absurd hs sym_col_ne_star_r
  have hs_k1 := caseB_slot_of_X hn hcb ha_mem hXk1
  dsimp [CaseBSlot] at hs_k1
  have hk1_mid : delta₀ ≤ k₁ ∧ k₁ ≤ delta₀ + dstar := by
    rcases hs_k1 with hk1 | ⟨hk2a, hk2b⟩ | hk3 | ⟨hk4a, _⟩
    · dsimp [k₁, id_] at hk1; omega
    · exact ⟨hk2a, hk2b⟩
    · dsimp [k₁, id_] at hk3; omega
    · dsimp [k₁, id_] at hk4a; omega
  let ja := k₁ - delta₀
  have hja_lt : ja < dstar := by
    have hle : ja ≤ dstar := by dsimp [ja]; omega
    have hne : ja ≠ dstar := by
      intro heq
      have hC := hn.hfc0.2 k₁ hk1_lt ja (by omega) (by dsimp [ja]; omega)
      rw [hXk1] at hC
      have hidx : (⟨ja, by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ := Fin.ext heq
      rw [hidx, (hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hC
      exact sym_col_ne_star_r hC
    omega
  have hYja : Y ⟨ja, by omega⟩ = .col a := by
    have hC := hn.hfc0.2 k₁ hk1_lt ja (by omega) (by dsimp [ja]; omega)
    rw [← hC]; exact hXk1
  -- Period word Y0 := Y[0..dstar-1]
  let Y0 : PWord dstar q := fun i => Y ⟨i.val, by omega⟩
  have hdstar_pos : 0 < dstar := hn.hd1
  have hper_dp : ∀ i, ∀ hi : i + dp < dstar, Y0 ⟨i, by omega⟩ = Y0 ⟨i + dp, hi⟩ := by
    intro i hi
    exact hv.hper i hi
  have hper_p2 : ∀ i, ∀ hi : i + (ta - dp) < dstar,
      Y0 ⟨i, by omega⟩ = Y0 ⟨i + (ta - dp), hi⟩ := by
    intro i hi
    have hsh := onRLow_shift_neg_Y hn ha (j := dstar - i) (by omega) (by omega)
    have hm_pos : 1 ≤ i + ta - dstar := by omega
    have hm_lt : i + ta - dstar < dp := by omega
    have hmir := hv.hmir (i + ta - dstar) hm_pos hm_lt
    have hidx0 : (⟨i, by omega⟩ : Fin mY) = ⟨dstar - (dstar - i), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx1 : (⟨dstar + ta - (dstar - i), by omega⟩ : Fin mY) = ⟨dstar + (i + ta - dstar), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar - (dp - (i + ta - dstar)), by omega⟩ : Fin mY) = ⟨i + (ta - dp), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    dsimp [Y0]
    rw [hidx0, ← hsh, hidx1, hmir, hidx2]
  let p₃ := td - ta
  have hp3_pos : 0 < p₃ := by dsimp [p₃]; omega
  have hp3_le : p₃ ≤ dstar := by dsimp [p₃, ja, k₁, id_] at *; omega
  have hper_p3 : ∀ i, ∀ hi : i + p₃ < dstar, Y0 ⟨i, by omega⟩ = Y0 ⟨i + p₃, hi⟩ := by
    intro i hi
    have hC1 := hn.hfc0.2 (delta₀ + i) (by omega) i (by omega) (by omega)
    have hsh := onRLow_shift_neg_Y hn ha (j := dstar - (i + p₃)) (by omega) (by omega)
    have hidx0 : (⟨i + p₃, by omega⟩ : Fin mY) = ⟨dstar - (dstar - (i + p₃)), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidxY : (⟨dstar + ta - (dstar - (i + p₃)), by omega⟩ : Fin mY) = ⟨i + td, by dsimp [p₃] at *; omega⟩ :=
      Fin.ext (by dsimp [p₃]; omega)
    dsimp [Y0]
    rw [hidx0, ← hsh, hidxY, ← hC1]
    rcases hd.1.2.2 with hbX | hbCm
    · have hX := hbX.2.2.1 (delta₀ + i) (by dsimp [p₃] at hi; omega)
      have hC2 := hn.hfc0.2 (delta₀ + i + td) (by dsimp [p₃] at hi; omega) (i + td) (by dsimp [p₃] at hi; omega) (by omega)
      rw [← hC2]
      rcases hX.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨delta₀ + i, by omega⟩).mp hs; dsimp at this; omega
      · exfalso; have := (hn.hstarX ⟨delta₀ + i + td, by dsimp [p₃] at hi; omega⟩).mp hs; dsimp at this; omega
    · have hC_m := hbCm.1 (delta₀ + i) (by omega) (i + td) (by dsimp [p₃] at hi; omega) (by omega)
      rcases hC_m.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact hEq
      · exfalso; have := (hn.hstarX ⟨delta₀ + i, by omega⟩).mp hs; dsimp at this; omega
      · exfalso; have := (hn.hstarY ⟨i + td, by dsimp [p₃] at hi; omega⟩).mp hs; dsimp at this; omega
  have hstep_k2 : ∀ {j : Nat}, (hj_lt : j < p₃) → 2 * dstar < j + ta → Y ⟨j, by omega⟩ = .col a → False := by
    intro j hj_lt hbd hYj
    let k₂ := id_ + ta + j - dstar
    have hk2_lt_mX : k₂ < mX := by dsimp [k₂, id_, p₃] at *; omega
    have hk2_lo : dstar < k₂ := by dsimp [k₂, id_, p₃] at *; omega
    have hk2_hi : k₂ < delta₀ := by dsimp [k₂, id_, p₃] at *; omega
    have hXk2_a : X ⟨k₂, hk2_lt_mX⟩ = .col a := by
      have hsh := onRLow_shift_neg_Y hn ha (j := dstar - j) (by omega) (by omega)
      have hidxY : (⟨dstar + ta - (dstar - j), by omega⟩ : Fin mY) = ⟨ta + j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx_j : (⟨dstar - (dstar - j), by omega⟩ : Fin mY) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidxY, hidx_j, hYj] at hsh
      rcases hd.1.2.2 with hbX | hbCm
      · have hX := hbX.2.2.1 k₂ (by dsimp [k₂, id_, p₃] at *; omega)
        have hC2 := hn.hfc0.2 (k₂ + td) (by dsimp [k₂, id_, p₃] at *; omega) (ta + j) (by dsimp [p₃] at *; omega) (by dsimp [k₂, id_]; omega)
        rw [hC2, hsh] at hX
        rcases hX.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact hEq
        · exfalso; have := (hn.hstarX ⟨k₂, hk2_lt_mX⟩).mp hs; dsimp at this; omega
        · exact absurd hs sym_col_ne_star_r
      · have hC_m := hbCm.1 k₂ hk2_lt_mX (ta + j) (by dsimp [p₃] at *; omega) (by dsimp [k₂, id_]; omega)
        rw [hsh] at hC_m
        rcases hC_m.2.2 with hEq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact hEq
        · exfalso; have := (hn.hstarX ⟨k₂, hk2_lt_mX⟩).mp hs; dsimp at this; omega
        · exact absurd hs sym_col_ne_star_r
    have hs2 := caseB_slot_of_X hn hcb ha_mem hXk2_a
    dsimp [CaseBSlot] at hs2
    omega
  have hY0_dp_lo : Y0 ⟨dstar - dp, by omega⟩ = .col b := by dsimp [Y0]; exact hYdp_lo
  have hY0_p2_c : Y0 ⟨dstar - (ta - dp), by omega⟩ = .col c := by
    have hsh := onRLow_shift_neg_Y hn ha (j := ta - dp) (by omega) (by omega)
    have hidx : (⟨dstar + ta - (ta - dp), by omega⟩ : Fin mY) = ⟨dstar + dp, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hYdp_hi] at hsh
    dsimp [Y0]; exact hsh.symm
  have hY0_p3_a : Y0 ⟨dstar - p₃, by omega⟩ = .col a := by
    have hidx : (⟨dstar - p₃, by omega⟩ : Fin mY) = ⟨ja, by omega⟩ := Fin.ext (by dsimp [p₃, ja, k₁, id_]; omega)
    dsimp [Y0]; rw [hidx]; exact hYja
  by_cases hp3_eq : p₃ = dstar
  · have hY0_0_a : Y0 ⟨0, hdstar_pos⟩ = .col a := by
      have hidx : (⟨0, hdstar_pos⟩ : Fin dstar) = ⟨dstar - p₃, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hY0_p3_a
    by_cases hdp_eq : dp = dstar
    · have hY0_0_b : Y0 ⟨0, hdstar_pos⟩ = .col b := by
        have hidx : (⟨0, hdstar_pos⟩ : Fin dstar) = ⟨dstar - dp, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hY0_dp_lo
      rw [hY0_0_a] at hY0_0_b; exact hab (sym_col_inj_r hY0_0_b)
    · have hdp_lt : dp < dstar := by omega
      by_cases hp2_eq : ta - dp = dstar
      · have hY0_0_c : Y0 ⟨0, hdstar_pos⟩ = .col c := by
          have hidx : (⟨0, hdstar_pos⟩ : Fin dstar) = ⟨dstar - (ta - dp), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hY0_p2_c
        rw [hY0_0_a] at hY0_0_c; exact hac (sym_col_inj_r hY0_0_c)
      · have hp2_lt : ta - dp < dstar := by omega
        have hp2_pos : 0 < ta - dp := by omega
        have hne_dp_p2 : dp ≠ ta - dp := by
          intro heq
          have hidx : (⟨dstar - dp, by omega⟩ : Fin dstar) = ⟨dstar - (ta - dp), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hb' := hY0_dp_lo
          rw [hidx, hY0_p2_c] at hb'
          exact hbc (sym_col_inj_r hb'.symm)
        by_cases hord : dp < ta - dp
        · rcases sym_two_periods_0 hdp_pos hord hp2_lt hper_dp hper_p2
              (by rw [hY0_0_a, hY0_dp_lo]; exact fun h => hab (sym_col_inj_r h))
              (by rw [hY0_0_a, hY0_p2_c]; exact fun h => hac (sym_col_inj_r h))
              (by rw [hY0_dp_lo, hY0_p2_c]; exact fun h => hbc (sym_col_inj_r h)) with ⟨j, hj_eq, hj_bd⟩
          rw [hY0_0_a] at hj_eq
          exact hstep_k2 (by omega) (by omega) hj_eq
        · have hord' : ta - dp < dp := by omega
          rcases sym_two_periods_0 hp2_pos hord' hdp_lt hper_p2 hper_dp
              (by rw [hY0_0_a, hY0_p2_c]; exact fun h => hac (sym_col_inj_r h))
              (by rw [hY0_0_a, hY0_dp_lo]; exact fun h => hab (sym_col_inj_r h))
              (by rw [hY0_p2_c, hY0_dp_lo]; exact fun h => hbc.symm (sym_col_inj_r h)) with ⟨j, hj_eq, hj_bd⟩
          rw [hY0_0_a] at hj_eq
          exact hstep_k2 (by omega) (by omega) hj_eq
  · have hp3_lt : p₃ < dstar := by omega
    by_cases hdp_eq : dp = dstar
    · have hY0_0_b : Y0 ⟨0, hdstar_pos⟩ = .col b := by
        have hidx : (⟨0, hdstar_pos⟩ : Fin dstar) = ⟨dstar - dp, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hY0_dp_lo
      have hp2_lt : ta - dp < dstar := by
        have hle : ta - dp ≤ dstar := by omega
        have hne : ta - dp ≠ dstar := by
          intro heq
          have hidx : (⟨0, hdstar_pos⟩ : Fin dstar) = ⟨dstar - (ta - dp), by omega⟩ := Fin.ext (by dsimp; omega)
          have hb' := hY0_0_b
          rw [hidx, hY0_p2_c] at hb'
          exact hbc (sym_col_inj_r hb'.symm)
        omega
      rcases sym_two_periods_strict_between (by omega) hp2_lt hp3_pos hp3_lt hper_p2 hper_p3
          (by rw [hY0_p2_c, hY0_p3_a]; exact fun h => hac.symm (sym_col_inj_r h)) with
        ⟨j, hj_eq, hj_lo, hj_hi⟩
      rw [hY0_p3_a] at hj_eq
      exact hstep_k2 hj_hi (by omega) hj_eq
    · have hdp_lt : dp < dstar := by omega
      by_cases hp2_eq : ta - dp = dstar
      · rcases sym_two_periods_strict_between hdp_pos hdp_lt hp3_pos hp3_lt hper_dp hper_p3
            (by rw [hY0_dp_lo, hY0_p3_a]; exact fun h => hab.symm (sym_col_inj_r h)) with
          ⟨j, hj_eq, hj_lo, hj_hi⟩
        rw [hY0_p3_a] at hj_eq
        exact hstep_k2 hj_hi (by omega) hj_eq
      · have hp2_lt : ta - dp < dstar := by omega
        rcases sym_three_periods_distinct_strict_in_dp hdp_pos hdp_lt (by omega) hp2_lt hp3_pos hp3_lt
            hper_dp hper_p2 hper_p3
            (by rw [hY0_dp_lo, hY0_p2_c]; exact fun h => hbc (sym_col_inj_r h))
            (by rw [hY0_dp_lo, hY0_p3_a]; exact fun h => hab.symm (sym_col_inj_r h))
            (by rw [hY0_p2_c, hY0_p3_a]; exact fun h => hac.symm (sym_col_inj_r h)) with
          ⟨j, hj_eq, hj_bd, hj_hi⟩
        rw [hY0_p3_a] at hj_eq
        exact hstep_k2 hj_hi (by omega) hj_eq

private theorem rect_caseB_false {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int))) :
    False := by
  have hcb := rect_caseB_reach2 hn hd0 hnoA1 hnoA2
  have no_short : ∀ {s₀ : Fin q}, (s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃) →
      ∀ {t₀ : Nat}, 1 ≤ t₀ → t₀ ≤ dstar → RectBlocksDisp11 X Y delta₀ s₀ t₀ → False := by
    intro s₀ hs_mem t₀ ht01 ht0d hdisp
    rcases hs_mem with rfl | rfl | rfl | rfl
    · exact rect_caseB_no_short hn hcb ht01 ht0d hdisp
    · exact rect_caseB_no_short (rect11Norm_mk_perm hn
        (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        hn.h01.symm hn.h12 hn.h13 hn.h02 hn.h03 hn.h23) hcb ht01 ht0d hdisp
    · exact rect_caseB_no_short (rect11Norm_mk_perm hn
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
        hn.h02.symm hn.h12.symm hn.h23 hn.h01 hn.h03 hn.h13) hcb ht01 ht0d hdisp
    · exact rect_caseB_no_short (rect11Norm_mk_perm hn
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        hn.h03.symm hn.h13.symm hn.h23.symm hn.h01 hn.h02 hn.h12) hcb ht01 ht0d hdisp
  have cl_long : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      (∃ t, PureOnXL X Y dstar delta₀ c t) ∨
      (∃ t, OnRLow X Y dstar delta₀ c t) ∨
      (∃ t, OnRHi X Y dstar delta₀ c t) := by
    intro c hc_mem hbc
    rcases caseB_classify hn hbc with ⟨t, ht1, htd, hdisp⟩ | hrest
    · exact absurd hdisp (no_short hc_mem ht1 htd)
    · exact hrest
  let Pm := fun c => (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) ∧ ∃ t, PureOnXL X Y dstar delta₀ c t
  let Qm := fun c => (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) ∧ ∃ t, OnRLow X Y dstar delta₀ c t
  let Rm := fun c => (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) ∧ ∃ t, OnRHi X Y dstar delta₀ c t
  have toPQR : ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      Pm c ∨ Qm c ∨ Rm c := by
    intro c hc hbc
    rcases cl_long hc hbc with hP | hL | hH
    · exact Or.inl ⟨hc, hP⟩
    · exact Or.inr (Or.inl ⟨hc, hL⟩)
    · exact Or.inr (Or.inr ⟨hc, hH⟩)
  have hP3 : ∀ a b c : Fin q, a ≠ b → a ≠ c → b ≠ c → Pm a → Pm b → Pm c → False := by
    intro a b c hab hac hbc ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩
    have hba := caseB_onXL_bounds hn hcb ha_m ha.1
    have hbb := caseB_onXL_bounds hn hcb hb_m hb.1
    have hbc' := caseB_onXL_bounds hn hcb hc_m hc.1
    exact onXL_3_contra hn hab hac hbc ha.1 hb.1 hc.1
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hQ3 : ∀ a b c : Fin q, a ≠ b → a ≠ c → b ≠ c → Qm a → Qm b → Qm c → False := by
    intro a b c hab hac hbc ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩
    exact onRLow_3_contra hn hcb ha_m hb_m hc_m hab hac hbc ha hb hc
  have hR3 : ∀ a b c : Fin q, a ≠ b → a ≠ c → b ≠ c → Rm a → Rm b → Rm c → False := by
    intro a b c hab hac hbc ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩
    exact onRHi_3_contra hn hcb ha_m hb_m hc_m hab hac hbc ha hb hc
  have mk_XL_vcore : ∀ {a b : Fin q} {ta tb : Nat},
      (a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃) →
      (b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃) →
      a ≠ b →
      PureOnXL X Y dstar delta₀ a ta → PureOnXL X Y dstar delta₀ b tb →
      ∃ d a' b', (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ VcoreLeftTwoClose Y dstar a' b' d := by
    intro a b ta tb ha_m hb_m hab ha hb
    have hba := caseB_onXL_bounds hn hcb ha_m ha.1
    have hbb := caseB_onXL_bounds hn hcb hb_m hb.1
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onXL_at hn ha.1; rw [onXL_at hn hb.1] at h1
      exact hab (sym_col_inj_r h1.symm)
    by_cases hlt : ta < tb
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, onXL_two_close hn ha.1 hb.1 hlt (by omega)⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, onXL_two_close hn hb.1 ha.1 (by omega) (by omega)⟩
  have mk_RLow_vcore : ∀ {a b : Fin q} {ta tb : Nat},
      (a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃) →
      (b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃) →
      a ≠ b →
      OnRLow X Y dstar delta₀ a ta → OnRLow X Y dstar delta₀ b tb →
      ∃ d a' b', (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ VcoreRightTwoClose Y dstar a' b' d := by
    intro a b ta tb ha_m hb_m hab ha hb
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onRLow_at_Y hn ha; rw [onRLow_at_Y hn hb] at h1
      exact hab (sym_col_inj_r h1.symm)
    by_cases hlt : ta < tb
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, onR_two_close_right hn hcb ha_m hb_m ha hb hlt⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, onR_two_close_right hn hcb hb_m ha_m hb ha (by omega)⟩
  have mk_RHi_vcore : ∀ {a b : Fin q} {ta tb : Nat},
      (a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃) →
      (b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃) →
      a ≠ b →
      OnRHi X Y dstar delta₀ a ta → OnRHi X Y dstar delta₀ b tb →
      ∃ d a' b', (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ VcoreRightTwoClose Y dstar a' b' d := by
    intro a b ta tb ha_m hb_m hab ha hb
    rcases onRHi_bounds hn hcb ha_m ha with ⟨_, haX, ha1, ha2⟩ | ⟨_, haY, ha1, ha2⟩
    · rcases onRHi_bounds hn hcb hb_m hb with ⟨_, hbX, hb1, hb2⟩ | ⟨_, _, _, _⟩
      · have hne : ta ≠ tb := by
          intro heq; subst heq; have h1 := onXR_at hn haX; rw [onXR_at hn hbX] at h1
          exact hab (sym_col_inj_r h1.symm)
        by_cases hlt : ta < tb
        · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, onXR_two_close hn haX hbX hlt (by omega)⟩
        · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, onXR_two_close hn hbX haX (by omega) (by omega)⟩
      · omega
    · rcases onRHi_bounds hn hcb hb_m hb with ⟨_, _, _, _⟩ | ⟨_, hbY, hb1, hb2⟩
      · omega
      · have hne : ta ≠ tb := by
          intro heq; subst heq; have h1 := onYR_at hn haY; rw [onYR_at hn hbY] at h1
          exact hab (sym_col_inj_r h1.symm)
        by_cases hlt : ta < tb
        · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, onYR_two_close hn haY hbY hlt (by omega)⟩
        · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, onYR_two_close hn hbY haY (by omega) (by omega)⟩
  have hPQ22 : ∀ a b c d : Fin q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Pm a → Pm b → Qm c → Qm d → False := by
    intro a b c d hab hac had hbc hbd hcd ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩ ⟨hd_m, td, hd'⟩
    rcases mk_XL_vcore ha_m hb_m hab ha hb with ⟨dl, l1, l2, hl_ord, hl⟩
    rcases mk_RLow_vcore hc_m hd_m hcd hc hd' with ⟨dr, r1, r2, hr_ord, hr⟩
    have hr1_ne : r1 ≠ l2 := by
      rcases hl_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbc.symm
      · exact hbd.symm
      · exact hac.symm
      · exact had.symm
    have hr2_ne : r2 ≠ l2 := by
      rcases hl_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbd.symm
      · exact hbc.symm
      · exact had.symm
      · exact hac.symm
    exact vcore_22_rl_contra hr hl hr1_ne hr2_ne
  have hPR22 : ∀ a b c d : Fin q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Pm a → Pm b → Rm c → Rm d → False := by
    intro a b c d hab hac had hbc hbd hcd ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩ ⟨hd_m, td, hd'⟩
    rcases mk_XL_vcore ha_m hb_m hab ha hb with ⟨dl, l1, l2, hl_ord, hl⟩
    rcases mk_RHi_vcore hc_m hd_m hcd hc hd' with ⟨dr, r1, r2, hr_ord, hr⟩
    have hr1_ne : r1 ≠ l2 := by
      rcases hl_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbc.symm
      · exact hbd.symm
      · exact hac.symm
      · exact had.symm
    have hr2_ne : r2 ≠ l2 := by
      rcases hl_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbd.symm
      · exact hbc.symm
      · exact had.symm
      · exact hac.symm
    exact vcore_22_rl_contra hr hl hr1_ne hr2_ne
  have hQR22 : ∀ a b c d : Fin q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Qm a → Qm b → Rm c → Rm d → False := by
    intro a b c d hab hac had hbc hbd hcd ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩ ⟨hd_m, td, hd'⟩
    rcases mk_RLow_vcore ha_m hb_m hab ha hb with ⟨d1, a1, b1, h1_ord, hr1⟩
    rcases mk_RHi_vcore hc_m hd_m hcd hc hd' with ⟨d2, c1, d1', h2_ord, hr2⟩
    have h_ac : a1 ≠ c1 := by
      rcases h1_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hac | exact had | exact hbc | exact hbd
    have h_bc : b1 ≠ c1 := by
      rcases h1_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hbc | exact hbd | exact hac | exact had
    have h_ad : a1 ≠ d1' := by
      rcases h1_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact had | exact hac | exact hbd | exact hbc
    exact vcore_22_rr_contra hr1 hr2 h_ac h_bc h_ad
  have hPQR211 : ∀ a b c d : Fin q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Pm a → Pm b → Qm c → Rm d → False := by
    intro a b c d hab hac had hbc hbd hcd ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩ _
    have hba := caseB_onXL_bounds hn hcb ha_m ha.1
    have hbb := caseB_onXL_bounds hn hcb hb_m hb.1
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onXL_at hn ha.1; rw [onXL_at hn hb.1] at h1
      exact hab (sym_col_inj_r h1.symm)
    by_cases hlt : ta < tb
    · exact caseB_211_contra hn hcb ha_m hb_m hc_m hab hbc ha hb hc hlt
    · exact caseB_211_contra hn hcb hb_m ha_m hc_m hab.symm hac hb ha hc (by omega)
  have hPQR121 : ∀ d a b c : Fin q, d ≠ a → d ≠ b → d ≠ c → a ≠ b → a ≠ c → b ≠ c →
      Pm d → Qm a → Qm b → Rm c → False := by
    intro d a b c _ _ _ hab _ _ _ ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩
    exact caseB_121_contra hn hcb ha_m hb_m hc_m hab ha hb hc
  have hPQR112 : ∀ d a b c : Fin q, d ≠ a → d ≠ b → d ≠ c → a ≠ b → a ≠ c → b ≠ c →
      Pm d → Qm a → Rm b → Rm c → False := by
    intro d a b c _ _ _ hab hac hbc ⟨hd_m, td, hd'⟩ ⟨ha_m, ta, ha⟩ ⟨hb_m, tb, hb⟩ ⟨hc_m, tc, hc⟩
    have hne : tb ≠ tc := by
      intro heq; subst heq
      rcases onRHi_bounds hn hcb hb_m hb with ⟨_, hbX, _, _⟩ | ⟨_, hbY, _, _⟩
      · rcases onRHi_bounds hn hcb hc_m hc with ⟨_, hcX, _, _⟩ | ⟨_, _, _, _⟩
        · have h1 := onXR_at hn hbX; rw [onXR_at hn hcX] at h1; exact hbc (sym_col_inj_r h1.symm)
        · omega
      · rcases onRHi_bounds hn hcb hc_m hc with ⟨_, _, _, _⟩ | ⟨_, hcY, _, _⟩
        · omega
        · have h1 := onYR_at hn hbY; rw [onYR_at hn hcY] at h1; exact hbc (sym_col_inj_r h1.symm)
    by_cases hlt : tb < tc
    · exact caseB_112_contra hn hcb hd_m ha_m hb_m hc_m hab hac hbc hd' ha hb hc hlt
    · exact caseB_112_contra hn hcb hd_m ha_m hc_m hb_m hac hab hbc.symm hd' ha hc hb (by omega)
  have solve_22 : ∀ {a b c d : Fin q},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Pm a → Pm b → (Qm c ∨ Rm c) → (Qm d ∨ Rm d) → False := by
    intro a b c d hab hac had hbc hbd hcd hpa hpb hqrc hqrd
    rcases hqrc with hqc | hrc <;> rcases hqrd with hqd | hrd
    · exact hPQ22 a b c d hab hac had hbc hbd hcd hpa hpb hqc hqd
    · exact hPQR211 a b c d hab hac had hbc hbd hcd hpa hpb hqc hrd
    · exact hPQR211 a b d c hab had hac hbd hbc hcd.symm hpa hpb hqd hrc
    · exact hPR22 a b c d hab hac had hbc hbd hcd hpa hpb hrc hrd
  have solve_13 : ∀ {d a b c : Fin q},
      d ≠ a → d ≠ b → d ≠ c → a ≠ b → a ≠ c → b ≠ c →
      Pm d → (Qm a ∨ Rm a) → (Qm b ∨ Rm b) → (Qm c ∨ Rm c) → False := by
    intro d a b c hda hdb hdc hab hac hbc hpd hqra hqrb hqrc
    rcases hqra with hqa | hra <;> rcases hqrb with hqb | hrb <;> rcases hqrc with hqc | hrc
    · exact hQ3 a b c hab hac hbc hqa hqb hqc
    · exact hPQR121 d a b c hda hdb hdc hab hac hbc hpd hqa hqb hrc
    · exact hPQR121 d a c b hda hdc hdb hac hab hbc.symm hpd hqa hqc hrb
    · exact hPQR112 d a b c hda hdb hdc hab hac hbc hpd hqa hrb hrc
    · exact hPQR121 d b c a hdb hdc hda hbc hab.symm hac.symm hpd hqb hqc hra
    · exact hPQR112 d b a c hdb hda hdc hab.symm hbc hac hpd hqb hra hrc
    · exact hPQR112 d c a b hdc hda hdb hac.symm hbc.symm hab hpd hqc hra hrb
    · exact hR3 a b c hab hac hbc hra hrb hrc
  have h0 := toPQR (Or.inl rfl) hn.hb0
  have h1 := toPQR (Or.inr (Or.inl rfl)) hn.hb1
  have h2 := toPQR (Or.inr (Or.inr (Or.inl rfl))) hn.hb2
  have h3 := toPQR (Or.inr (Or.inr (Or.inr rfl))) hn.hb3
  rcases h0 with hp0 | hqr0
  · rcases h1 with hp1 | hqr1
    · rcases h2 with hp2 | hqr2
      · exact hP3 c₀ c₁ c₂ hn.h01 hn.h02 hn.h12 hp0 hp1 hp2
      · rcases h3 with hp3 | hqr3
        · exact hP3 c₀ c₁ c₃ hn.h01 hn.h03 hn.h13 hp0 hp1 hp3
        · exact solve_22 hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23 hp0 hp1 hqr2 hqr3
    · rcases h2 with hp2 | hqr2
      · rcases h3 with hp3 | hqr3
        · exact hP3 c₀ c₂ c₃ hn.h02 hn.h03 hn.h23 hp0 hp2 hp3
        · exact solve_22 hn.h02 hn.h01 hn.h03 hn.h12.symm hn.h23 hn.h13 hp0 hp2 hqr1 hqr3
      · rcases h3 with hp3 | hqr3
        · exact solve_22 hn.h03 hn.h01 hn.h02 hn.h13.symm hn.h23.symm hn.h12 hp0 hp3 hqr1 hqr2
        · exact solve_13 hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23 hp0 hqr1 hqr2 hqr3
  · rcases h1 with hp1 | hqr1
    · rcases h2 with hp2 | hqr2
      · rcases h3 with hp3 | hqr3
        · exact hP3 c₁ c₂ c₃ hn.h12 hn.h13 hn.h23 hp1 hp2 hp3
        · exact solve_22 hn.h12 hn.h01.symm hn.h13 hn.h02.symm hn.h23 hn.h03 hp1 hp2 hqr0 hqr3
      · rcases h3 with hp3 | hqr3
        · exact solve_22 hn.h13 hn.h01.symm hn.h12 hn.h03.symm hn.h23.symm hn.h02 hp1 hp3 hqr0 hqr2
        · exact solve_13 hn.h01.symm hn.h12 hn.h13 hn.h02 hn.h03 hn.h23 hp1 hqr0 hqr2 hqr3
    · rcases h2 with hp2 | hqr2
      · rcases h3 with hp3 | hqr3
        · exact solve_22 hn.h23 hn.h02.symm hn.h12.symm hn.h03.symm hn.h13.symm hn.h01 hp2 hp3 hqr0 hqr1
        · exact solve_13 hn.h02.symm hn.h12.symm hn.h23 hn.h01 hn.h03 hn.h13 hp2 hqr0 hqr1 hqr3
      · rcases h3 with hp3 | hqr3
        · exact solve_13 hn.h03.symm hn.h13.symm hn.h23.symm hn.h01 hn.h02 hn.h12 hp3 hqr0 hqr1 hqr2
        · exact pigeonhole_4_2 hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23
            hqr0 hqr1 hqr2 hqr3 hQ3 hR3 hQR22

/-! ## Part 6: Rectangular `1 + 1` Case A (`1 ≤ delta₀` and `¬ Case B`) -/

private theorem rect_shell_color {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb : Blocks2 X Y c) :
    ∃ v : VSlot mX mY, vslotDist2 mX mY v ≤ dstar ∧ pairAt X Y v = .col c := by
  rcases blocks2_color_occurs hb with ⟨u, hu⟩
  have hreach := hn.hreach u (by
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl hu
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr (Or.inl hu))
    · exact Or.inr (Or.inr (Or.inr hu)))
  rcases reach2_preserves_sym hreach with ⟨v, hvd, hveq⟩
  exact ⟨v, hvd, hveq.trans hu⟩

private theorem rect_disp_classify {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hb : Blocks2 X Y c) :
    (∃ t : Nat, 1 ≤ t ∧ t ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ c t) ∨
    (∃ t : Nat, OnXL X Y dstar delta₀ c t) ∨
    (∃ t : Nat, OnXR X Y dstar delta₀ c t) ∨
    (∃ t : Nat, OnYR X Y dstar delta₀ c t) := by
  rcases rect_blocks2_to_disp hn hb with ⟨t, ht1, _, hdisp⟩
  by_cases htd : t ≤ dstar
  · exact Or.inl ⟨t, ht1, htd, hdisp⟩
  · rcases rect_disp_long_to_side hn (by omega) hdisp with hXL | hXR | hYR
    · exact Or.inr (Or.inl ⟨t, hXL⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, hXR⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, hYR⟩))

private def CaseA1Slot (mX mY dstar delta₀ p₀ : Nat) : VSlot mX mY → Prop
  | .inl i =>
      i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val ∨
      (delta₀ ≤ i.val ∧ i.val ≤ delta₀ + dstar) ∨
      (delta₀ + mY - 1 - dstar ≤ i.val ∧ i.val ≤ delta₀ + mY - 1) ∨
      p₀ ≤ i.val ∨ i.val < mX - p₀
  | .inr j =>
      j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val ∨
      p₀ ≤ delta₀ + j.val ∨ delta₀ + j.val < mX - p₀

private theorem rect_caseA1_bounds {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar)
    (hfm : FullMatch1 X p₀) :
    dstar + delta₀ + 1 ≤ p₀ ∧ mX - (dstar + delta₀) ≤ p₀ ∧ 2 ≤ delta₀ ∧ 2 * dstar + delta₀ + 3 ≤ mX := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have h1 : dstar + delta₀ + 1 ≤ p₀ := by
    apply Classical.byContradiction
    intro hle
    have hlt : p₀ ≤ dstar + delta₀ := by omega
    have hstar1 : X ⟨dstar + delta₀ - p₀, by omega⟩ = .star := by
      have h := hfm (dstar + delta₀ - p₀) (by omega)
      have hidx : (⟨dstar + delta₀ - p₀ + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, (hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h
      exact h
    have h2 := (hn.hstarX ⟨dstar + delta₀ - p₀, by omega⟩).mp hstar1
    dsimp at h2; omega
  have h2 : mX - (dstar + delta₀) ≤ p₀ := by
    apply Classical.byContradiction
    intro hle
    have hlt : dstar + delta₀ + p₀ < mX := by omega
    have hstar1 : X ⟨dstar + delta₀ + p₀, hlt⟩ = .star := by
      have h := hfm (dstar + delta₀) hlt
      rw [(hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h
      exact h.symm
    have h3 := (hn.hstarX ⟨dstar + delta₀ + p₀, hlt⟩).mp hstar1
    dsimp at h3; omega
  exact ⟨h1, h2, by omega, by omega⟩

private theorem rect_caseA1_reach2 {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int))) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseA1Slot mX mY dstar delta₀ p₀ u := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hb1, hb2, hb3, hb4⟩
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [CaseA1Slot]
      by_cases hi : i.val ≤ dstar
      · exact Or.inl hi
      · exact Or.inr (Or.inl (by omega))
    | inr j =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [CaseA1Slot]
      by_cases hj : j.val ≤ dstar
      · exact Or.inl hj
      · exact Or.inr (Or.inl (by omega))
  | step u v _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · subst hu hv
      dsimp [CaseA1Slot]
      by_cases hlt : p < mX - 1 - dstar
      · have hp0_le := hp0_min p hp0 hlt hfmX
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inl (by omega))
    · subst hu hv
      dsimp [CaseA1Slot]
      by_cases hlt : p < mX - 1 - dstar
      · have hp0_le := hp0_min p hp0 hlt hfmX
        have hi2_lt := i₂.isLt
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      · have hi2_lt := i₂.isLt
        exact Or.inl (by omega)
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      dsimp [CaseA1Slot]; exact Or.inr (Or.inl (by omega))
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      have hj2_lt := j₂.isLt
      dsimp [CaseA1Slot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        have hr_ge : mY - 1 - dstar ≤ r := Classical.byContradiction fun hlt_r =>
          hnoA2 r hr_pos (by omega) hfmC
        have hbd := rect_yx_bounds hn hr_pos hfmC
        have hj_lt := j.isLt
        dsimp [CaseA1Slot]; exact Or.inr (Or.inl (by omega))
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [CaseA1Slot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4 | h5 | h6
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hi_lt := i.isLt
          dsimp [CaseA1Slot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        have hr_ge : mY - 1 - dstar ≤ r := Classical.byContradiction fun hlt_r =>
          hnoA2 r hr_pos (by omega) hfmC
        have hbd := rect_yx_bounds hn hr_pos hfmC
        have hj_lt := j.isLt
        dsimp [CaseA1Slot]; exact Or.inl (by omega)
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [CaseA1Slot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hj_lt := j.isLt
          dsimp [CaseA1Slot]; exact Or.inr (Or.inl (by omega))

private def CaseA2Slot (mX mY dstar delta₀ r₀ : Nat) : VSlot mX mY → Prop
  | .inl i =>
      i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val ∨
      (delta₀ ≤ i.val ∧ i.val ≤ delta₀ + dstar) ∨
      (delta₀ + r₀ ≤ i.val ∧ i.val ≤ delta₀ + mY - 1) ∨
      i.val < mY - r₀
  | .inr j =>
      j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val ∨
      r₀ ≤ j.val ∨ mX - 1 - dstar ≤ delta₀ + j.val ∨ delta₀ + j.val < mY - r₀

private theorem rect_caseA2_bounds {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar)
    (hfm : FullMatchCross X Y (-(r₀ : Int))) :
    dstar + 1 ≤ r₀ ∧ mY - (dstar + delta₀) ≤ r₀ ∧ 2 * dstar + 3 ≤ mY := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have h1 : dstar + 1 ≤ r₀ := by
    apply Classical.byContradiction
    intro hle
    have hlt : r₀ ≤ dstar := by omega
    have h0 := hfm.2 (dstar - r₀) (by omega) dstar (by omega) (by omega)
    rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
    have hst := (hn.hstarX ⟨dstar - r₀, by omega⟩).mp h0
    dsimp at hst; omega
  have h2 : mY - (dstar + delta₀) ≤ r₀ := by
    apply Classical.byContradiction
    intro hle
    have hlt : dstar + delta₀ + r₀ < mY := by omega
    have h0 := hfm.2 (dstar + delta₀) (by omega) (dstar + delta₀ + r₀) hlt (by omega)
    rw [(hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h0
    have hst := (hn.hstarY ⟨dstar + delta₀ + r₀, hlt⟩).mp h0.symm
    dsimp at hst; omega
  exact ⟨h1, h2, by omega⟩

private theorem rect_caseA2_reach2 {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseA2Slot mX mY dstar delta₀ r₀ u := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [CaseA2Slot]
      by_cases hi : i.val ≤ dstar
      · exact Or.inl hi
      · exact Or.inr (Or.inl (by omega))
    | inr j =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [CaseA2Slot]
      by_cases hj : j.val ≤ dstar
      · exact Or.inl hj
      · exact Or.inr (Or.inl (by omega))
  | step u v _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · subst hu hv
      have hge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt =>
        hnoA1 p hp0 (by omega) hfmX
      dsimp [CaseA2Slot]; exact Or.inr (Or.inl (by omega))
    · subst hu hv
      have hge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt =>
        hnoA1 p hp0 (by omega) hfmX
      have hi2_lt := i₂.isLt
      dsimp [CaseA2Slot]; exact Or.inl (by omega)
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      dsimp [CaseA2Slot]; exact Or.inr (Or.inl (by omega))
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      have hj2_lt := j₂.isLt
      dsimp [CaseA2Slot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        dsimp [CaseA2Slot]
        by_cases hlt_r : r < mY - 1 - dstar
        · have hr0_le := hr0_min r hr_pos hlt_r hfmC
          exact Or.inr (Or.inr (Or.inl (by omega)))
        · have hbd := rect_yx_bounds hn hr_pos hfmC
          have hj_lt := j.isLt
          exact Or.inr (Or.inl (by omega))
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [CaseA2Slot] at ih ⊢
          rcases ih with h1 | h2 | h3 | ⟨h4a, h4b⟩ | h5
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hi_lt := i.isLt
          dsimp [CaseA2Slot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        dsimp [CaseA2Slot]
        by_cases hlt_r : r < mY - 1 - dstar
        · have hr0_le := hr0_min r hr_pos hlt_r hfmC
          have hj_lt := j.isLt
          exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · have hbd := rect_yx_bounds hn hr_pos hfmC
          have hj_lt := j.isLt
          exact Or.inl (by omega)
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [CaseA2Slot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4 | h5
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hj_lt := j.isLt
          dsimp [CaseA2Slot]; exact Or.inr (Or.inl (by omega))

/-! ### Part 6.1: Shared `OnR`, Conversion, and Shift-Copy Helpers -/

private def OnR {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  OnXR X Y dstar delta₀ c t ∨ OnYR X Y dstar delta₀ c t

private theorem onR_pos {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (h : OnR X Y dstar delta₀ c t) : dstar + 1 ≤ t := by
  rcases h with hXR | hYR
  · exact hXR.1
  · exact hYR.1

private theorem onR_at_X {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnR X Y dstar delta₀ c t)
    (htX : t ≤ mX - 1 - (dstar + delta₀)) :
    X ⟨dstar + delta₀ + t, by have := hn.hmX; have := hn.hdelta_le; omega⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with hXR | hYR
  · exact onXR_at hn hXR
  · have hC := hn.hfc0.2 (dstar + delta₀ + t) (by omega) (dstar + t) (by have := hYR.2.1; omega) (by omega)
    rw [hC]; exact onYR_at hn hYR

private theorem onR_at_Y {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnR X Y dstar delta₀ c t)
    (htY : t ≤ mY - 1 - dstar) :
    Y ⟨dstar + t, by have := hn.hmY; omega⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with hXR | hYR
  · have hC := hn.hfc0.2 (dstar + delta₀ + t) (by have := hXR.2.1; omega) (dstar + t) (by omega) (by omega)
    rw [← hC]; exact onXR_at hn hXR
  · exact onYR_at hn hYR

private theorem onR_shift_neg_Y {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnR X Y dstar delta₀ c t)
    (htY : t ≤ mY - 1 - dstar) (hj1 : 1 ≤ j) (hjd : j ≤ dstar) :
    Y ⟨dstar + t - j, by have := hn.hmY; omega⟩ =
      Y ⟨dstar - j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with hXR | hYR
  · have hC := hn.hfc0.2 (dstar + delta₀ + t - j) (by have := hXR.2.1; omega) (dstar + t - j) (by omega) (by have := hXR.1; omega)
    rw [← hC]
    exact onXR_shift_neg hn hXR hj1 hjd
  · exact onYR_shift_neg hn hYR hj1 hjd

private theorem onR_shift_neg_X {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnR X Y dstar delta₀ c t)
    (htX : t ≤ mX - 1 - (dstar + delta₀)) (hj1 : 1 ≤ j) (hjd : j ≤ dstar) :
    X ⟨dstar + delta₀ + t - j, by have := hn.hmX; have := hn.hdelta_le; omega⟩ =
      Y ⟨dstar - j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with hXR | hYR
  · exact onXR_shift_neg hn hXR hj1 hjd
  · have hC := hn.hfc0.2 (dstar + delta₀ + t - j) (by omega) (dstar + t - j) (by have := hYR.2.1; omega) (by have := hYR.1; omega)
    rw [hC]
    exact onYR_shift_neg hn hYR hj1 hjd

private theorem onR_two_close_low {mX mY q dstar delta₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnR X Y dstar delta₀ a ta) (hb : OnR X Y dstar delta₀ b tb)
    (haX : ta ≤ mX - 1 - (dstar + delta₀)) (haY : ta ≤ mY - 1 - dstar)
    (hbX : tb ≤ mX - 1 - (dstar + delta₀)) (hbY : tb ≤ mY - 1 - dstar)
    (hlt : ta < tb) (hclose : tb - ta ≤ dstar) :
    VcoreRightTwoClose Y dstar a b (tb - ta) := by
  by_cases hle : mX - 1 - (dstar + delta₀) ≤ mY - 1 - dstar
  · have ha' : OnXR X Y dstar delta₀ a ta :=
      ha.elim id fun h => onYR_to_onXR_of_le hn h hle haX
    have hb' : OnXR X Y dstar delta₀ b tb :=
      hb.elim id fun h => onYR_to_onXR_of_le hn h hle hbX
    exact onXR_two_close hn ha' hb' hlt hclose
  · have hle' : mY - 1 - dstar ≤ mX - 1 - (dstar + delta₀) := by omega
    have ha' : OnYR X Y dstar delta₀ a ta :=
      ha.elim (fun h => onXR_to_onYR_of_le hn h hle' haY) id
    have hb' : OnYR X Y dstar delta₀ b tb :=
      hb.elim (fun h => onXR_to_onYR_of_le hn h hle' hbY) id
    exact onYR_two_close hn ha' hb' hlt hclose

private theorem onR_two_close_hi {mX mY q dstar delta₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnR X Y dstar delta₀ a ta) (hb : OnR X Y dstar delta₀ b tb)
    (ha_hi : mX - 1 - (dstar + delta₀) < ta ∨ mY - 1 - dstar < ta)
    (hb_hi : mX - 1 - (dstar + delta₀) < tb ∨ mY - 1 - dstar < tb)
    (hlt : ta < tb) (hclose : tb - ta ≤ dstar) :
    VcoreRightTwoClose Y dstar a b (tb - ta) := by
  rcases ha with hXa | hYa
  · rcases hb with hXb | hYb
    · exact onXR_two_close hn hXa hXb hlt hclose
    · have hXaR := hXa.2.1; have hYbR := hYb.2.1; omega
  · rcases hb with hXb | hYb
    · have hYaR := hYa.2.1; have hXbR := hXb.2.1; omega
    · exact onYR_two_close hn hYa hYb hlt hclose

private theorem onR_3_low_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnR X Y dstar delta₀ a ta)
    (hb : OnR X Y dstar delta₀ b tb)
    (hc : OnR X Y dstar delta₀ c tc)
    (haX : ta ≤ mX - 1 - (dstar + delta₀)) (haY : ta ≤ mY - 1 - dstar)
    (hbX : tb ≤ mX - 1 - (dstar + delta₀)) (hbY : tb ≤ mY - 1 - dstar)
    (hcX : tc ≤ mX - 1 - (dstar + delta₀)) (hcY : tc ≤ mY - 1 - dstar)
    (hwab : tb - ta ≤ dstar ∧ ta - tb ≤ dstar)
    (hwac : tc - ta ≤ dstar ∧ ta - tc ≤ dstar)
    (hwbc : tc - tb ≤ dstar ∧ tb - tc ≤ dstar) : False := by
  by_cases hle : mX - 1 - (dstar + delta₀) ≤ mY - 1 - dstar
  · have ha' : OnXR X Y dstar delta₀ a ta := ha.elim id fun h => onYR_to_onXR_of_le hn h hle haX
    have hb' : OnXR X Y dstar delta₀ b tb := hb.elim id fun h => onYR_to_onXR_of_le hn h hle hbX
    have hc' : OnXR X Y dstar delta₀ c tc := hc.elim id fun h => onYR_to_onXR_of_le hn h hle hcX
    exact onXR_3_contra hn hab hac hbc ha' hb' hc' hwab hwac hwbc
  · have hle' : mY - 1 - dstar ≤ mX - 1 - (dstar + delta₀) := by omega
    have ha' : OnYR X Y dstar delta₀ a ta := ha.elim (fun h => onXR_to_onYR_of_le hn h hle' haY) id
    have hb' : OnYR X Y dstar delta₀ b tb := hb.elim (fun h => onXR_to_onYR_of_le hn h hle' hbY) id
    have hc' : OnYR X Y dstar delta₀ c tc := hc.elim (fun h => onXR_to_onYR_of_le hn h hle' hcY) id
    exact onYR_3_contra hn hab hac hbc ha' hb' hc' hwab hwac hwbc

private theorem onR_3_hi_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnR X Y dstar delta₀ a ta)
    (hb : OnR X Y dstar delta₀ b tb)
    (hc : OnR X Y dstar delta₀ c tc)
    (ha_hi : mX - 1 - (dstar + delta₀) < ta ∨ mY - 1 - dstar < ta)
    (hb_hi : mX - 1 - (dstar + delta₀) < tb ∨ mY - 1 - dstar < tb)
    (hc_hi : mX - 1 - (dstar + delta₀) < tc ∨ mY - 1 - dstar < tc)
    (hwab : tb - ta ≤ dstar ∧ ta - tb ≤ dstar)
    (hwac : tc - ta ≤ dstar ∧ ta - tc ≤ dstar)
    (hwbc : tc - tb ≤ dstar ∧ tb - tc ≤ dstar) : False := by
  rcases ha with hXa | hYa
  · rcases hb with hXb | hYb
    · rcases hc with hXc | hYc
      · exact onXR_3_contra hn hab hac hbc hXa hXb hXc hwab hwac hwbc
      · have := hXa.2.1; have := hYc.2.1; omega
    · have := hXa.2.1; have := hYb.2.1; omega
  · rcases hb with hXb | hYb
    · have := hYa.2.1; have := hXb.2.1; omega
    · rcases hc with hXc | hYc
      · have := hYa.2.1; have := hXc.2.1; omega
      · exact onYR_3_contra hn hab hac hbc hYa hYb hYc hwab hwac hwbc

private theorem onXL_to_onXR_of_blocks1 {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hXL : OnXL X Y dstar delta₀ c t) (hbX : Blocks1 X c t)
    (htX : t ≤ mX - 1 - (dstar + delta₀)) :
    OnXR X Y dstar delta₀ c t :=
  ⟨hXL.1, htX, Or.inl hbX⟩

private theorem onXL_to_onYR_of_cross {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hXL : OnXL X Y dstar delta₀ c t)
    (hbC : BlocksCross X Y c ((delta₀ : Int) - (t : Int)))
    (htY : t ≤ mY - 1 - dstar) :
    OnYR X Y dstar delta₀ c t :=
  ⟨hXL.1, htY, Or.inr hbC⟩

private theorem onXL_blocks1_copy_X {mX mY q dstar delta₀ t i' : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hbX : Blocks1 X a t)
    (hi' : i' + t < mX)
    (hne1 : i' ≠ dstar + delta₀) (hne2 : i' + t ≠ dstar + delta₀) :
    X ⟨i', by omega⟩ = X ⟨i' + t, hi'⟩ := by
  rcases (hbX.2.2.1 i' hi').2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hEq
  · exact absurd ((hn.hstarX ⟨i', by omega⟩).mp h1) (by dsimp; omega)
  · exact absurd ((hn.hstarX ⟨i' + t, hi'⟩).mp h2) (by dsimp; omega)

private theorem onXL_blocks1_copy_right {mX mY q dstar delta₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hXL : OnXL X Y dstar delta₀ a t₁) (hbX : Blocks1 X a t₁)
    (hXR : OnXR X Y dstar delta₀ b t₂) (hlt : t₂ < t₁) :
    X ⟨dstar + delta₀ - t₁ + t₂, by have := hn.hmX; have := hn.hdelta_le; have := hXL.2.1; omega⟩ = .col b := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have ht1 := hXL.1; have ht1L := hXL.2.1
  have ht2 := hXR.1; have ht2R := hXR.2.1
  have hEq := onXL_blocks1_copy_X hn hbX (i' := dstar + delta₀ - t₁ + t₂) (by omega) (by omega) (by omega)
  have hidx : (⟨dstar + delta₀ - t₁ + t₂ + t₁, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, onXR_at hn hXR] at hEq
  exact hEq

private theorem onXL_cross_copy_right {mX mY q dstar delta₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hXL : OnXL X Y dstar delta₀ a t₁)
    (hbC : BlocksCross X Y a ((delta₀ : Int) - (t₁ : Int)))
    (hYR : OnYR X Y dstar delta₀ b t₂) (hlt : t₂ < t₁) :
    X ⟨dstar + delta₀ - t₁ + t₂, by have := hn.hmX; have := hn.hdelta_le; have := hXL.2.1; omega⟩ = .col b := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hXL.1; have ht1L := hXL.2.1
  have ht2 := hYR.1; have ht2R := hYR.2.1
  rcases (hbC.1 (dstar + delta₀ - t₁ + t₂) (by omega) (dstar + t₂) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
  · rw [hEq]; exact onYR_at hn hYR
  · exact absurd ((hn.hstarX ⟨dstar + delta₀ - t₁ + t₂, by omega⟩).mp h1) (by dsimp; omega)
  · exact absurd ((hn.hstarY ⟨dstar + t₂, by omega⟩).mp h2) (by dsimp; omega)

private theorem onXR_blocks1_copy_left {mX mY q dstar delta₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hXR : OnXR X Y dstar delta₀ a t₁) (hbX : Blocks1 X a t₁)
    (hXL : OnXL X Y dstar delta₀ b t₂) (hlt : t₂ < t₁) :
    X ⟨dstar + delta₀ + t₁ - t₂, by have := hn.hmX; have := hn.hdelta_le; have := hXR.2.1; omega⟩ = .col b := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have ht1 := hXR.1; have ht1R := hXR.2.1
  have ht2 := hXL.1; have ht2L := hXL.2.1
  have hEq := onXL_blocks1_copy_X hn hbX (i' := dstar + delta₀ - t₂) (by omega) (by omega) (by omega)
  have hidx : (⟨dstar + delta₀ - t₂ + t₁, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₁ - t₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, onXL_at hn hXL] at hEq
  exact hEq.symm

private theorem vcore_at_minus_of_short {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) :
    Y ⟨dstar - t₀, by have := hn.hmY; omega⟩ = .col s₀ := by
  have hmY := hn.hmY
  have hV := rect_disp_to_vcore hn ht01 ht0d hs0
  rcases (hV.2.2.1 (dstar - t₀) (by omega)).2.2 with hEq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have hidx : (⟨dstar - t₀ + t₀, by omega⟩ : Fin (2 * dstar + 1)) = ⟨dstar, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hEq
    dsimp at hEq
    rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hEq
    have hst := (hn.hstarY ⟨dstar - t₀, by omega⟩).mp hEq
    dsimp at hst; omega
  · exfalso
    have hst := (hn.hstarY ⟨dstar - t₀, by omega⟩).mp h1
    dsimp at hst; omega
  · exact h1

private theorem short_forbids_onXR_le_mY {mX mY q dstar delta₀ t₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hXR : OnXR X Y dstar delta₀ c t) (hne : c ≠ s₀)
    (htY : t ≤ mY - 1 - dstar) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hXR.1; have htR := hXR.2.1
  have hYs0 := vcore_at_minus_of_short hn ht01 ht0d hs0
  have hXsh := onXR_shift_neg hn hXR ht01 ht0d
  have hXat := onXR_at hn hXR
  have hC1 := hn.hfc0.2 (dstar + delta₀ + t) (by omega) (dstar + t) (by omega) (by omega)
  have hC2 := hn.hfc0.2 (dstar + delta₀ + t - t₀) (by omega) (dstar + t - t₀) (by omega) (by omega)
  rcases hs0 with hbX | hbY | hbCp | hbCm
  · rcases (hbX.2.2.1 (dstar + delta₀ + t - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨dstar + delta₀ + t - t₀ + t₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hXat, hXsh, hYs0] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbY.2.2.1 (dstar + t - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨dstar + t - t₀ + t₀, by omega⟩ : Fin mY) = ⟨dstar + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, ← hC1, hXat, ← hC2, hXsh, hYs0] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarY ⟨dstar + t - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨dstar + t - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCp.1 (dstar + delta₀ + t) (by omega) (dstar + t - t₀) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXat, ← hC2, hXsh, hYs0] at hEq
      exact hne (sym_col_inj_r hEq)
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨dstar + t - t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCm.1 (dstar + delta₀ + t - t₀) (by omega) (dstar + t) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXsh, hYs0, ← hC1, hXat] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨dstar + t, by omega⟩).mp h2) (by dsimp; omega)

private theorem short_forbids_onYR_le_mX {mX mY q dstar delta₀ t₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hYR : OnYR X Y dstar delta₀ c t) (hne : c ≠ s₀)
    (htX : t ≤ mX - 1 - (dstar + delta₀)) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hYR.1; have htR := hYR.2.1
  have hYs0 := vcore_at_minus_of_short hn ht01 ht0d hs0
  have hYsh := onYR_shift_neg hn hYR ht01 ht0d
  have hYat := onYR_at hn hYR
  have hC1 := hn.hfc0.2 (dstar + delta₀ + t) (by omega) (dstar + t) (by omega) (by omega)
  have hC2 := hn.hfc0.2 (dstar + delta₀ + t - t₀) (by omega) (dstar + t - t₀) (by omega) (by omega)
  rcases hs0 with hbX | hbY | hbCp | hbCm
  · rcases (hbX.2.2.1 (dstar + delta₀ + t - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨dstar + delta₀ + t - t₀ + t₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hC1, hYat, hC2, hYsh, hYs0] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbY.2.2.1 (dstar + t - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨dstar + t - t₀ + t₀, by omega⟩ : Fin mY) = ⟨dstar + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hYat, hYsh, hYs0] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarY ⟨dstar + t - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨dstar + t - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCp.1 (dstar + delta₀ + t) (by omega) (dstar + t - t₀) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hC1, hYat, hYsh, hYs0] at hEq
      exact hne (sym_col_inj_r hEq)
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨dstar + t - t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCm.1 (dstar + delta₀ + t - t₀) (by omega) (dstar + t) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hC2, hYsh, hYs0, hYat] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨dstar + t, by omega⟩).mp h2) (by dsimp; omega)

private noncomputable def gcdPred (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let _ := Classical.propDecidable (P (n + 1))
    let g := gcdPred P n
    if P (n + 1) then Nat.gcd g (n + 1) else g

private theorem gcdPred_dvd (P : Nat → Prop) :
    ∀ N k : Nat, k ≤ N → P k → gcdPred P N ∣ k
  | 0, k, hk, _ => by
    have : k = 0 := by omega
    subst this; exact Nat.dvd_refl 0
  | n + 1, k, hk, hPk => by
    dsimp [gcdPred]
    by_cases hPn1 : P (n + 1)
    · simp only [hPn1, ↓reduceIte]
      by_cases hkn : k = n + 1
      · subst hkn; exact Nat.gcd_dvd_right (gcdPred P n) (n + 1)
      · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (gcdPred_dvd P n k (by omega) hPk)
    · simp only [hPn1, ↓reduceIte]
      have hkn : k ≤ n := by
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact absurd hPk hPn1
        · omega
      exact gcdPred_dvd P n k hkn hPk

private theorem gcdPred_pos (P : Nat → Prop) :
    ∀ N : Nat, (∃ k : Nat, 0 < k ∧ k ≤ N ∧ P k) → 0 < gcdPred P N
  | 0, ⟨k, hk0, hkle, _⟩ => by omega
  | n + 1, ⟨k, hk0, hkle, hPk⟩ => by
    dsimp [gcdPred]
    by_cases hPn1 : P (n + 1)
    · simp only [hPn1, ↓reduceIte]
      exact Nat.gcd_pos_of_pos_right (gcdPred P n) (by omega)
    · simp only [hPn1, ↓reduceIte]
      have hkn : k ≤ n := by
        rcases Nat.eq_or_lt_of_le hkle with rfl | hlt
        · exact absurd hPk hPn1
        · omega
      exact gcdPred_pos P n ⟨k, hk0, hkn, hPk⟩

private def A1aSlot (mX mY dstar delta₀ p₀ : Nat) : VSlot mX mY → Prop
  | .inl i =>
      i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val ∨
      (delta₀ ≤ i.val ∧ i.val ≤ delta₀ + dstar) ∨
      (delta₀ + mY - 1 - dstar ≤ i.val ∧ i.val ≤ delta₀ + mY - 1) ∨
      (p₀ ≤ i.val ∧ i.val ≤ p₀ + dstar) ∨
      (mX - 1 - dstar ≤ i.val + p₀ ∧ i.val + p₀ ≤ mX - 1) ∨
      (delta₀ + mY - 1 - dstar ≤ i.val + p₀ ∧ i.val + p₀ ≤ delta₀ + mY - 1 ∧ i.val + p₀ < mX)
  | .inr j =>
      j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val ∨
      (p₀ ≤ delta₀ + j.val ∧ delta₀ + j.val ≤ p₀ + dstar) ∨
      (mX - 1 - dstar ≤ delta₀ + j.val ∧ delta₀ + j.val < mX) ∨
      (delta₀ + mY - 1 - dstar ≤ delta₀ + j.val + p₀ ∧
        delta₀ + j.val + p₀ ≤ delta₀ + mY - 1 ∧ delta₀ + j.val + p₀ < mX)

private theorem rect_caseA1a_reach2 {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int))) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u → A1aSlot mX mY dstar delta₀ p₀ u := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hb1, hb2, hb3, hb4⟩
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [A1aSlot]
      by_cases hi : i.val ≤ dstar
      · exact Or.inl hi
      · exact Or.inr (Or.inl (by omega))
    | inr j =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [A1aSlot]
      by_cases hj : j.val ≤ dstar
      · exact Or.inl hj
      · exact Or.inr (Or.inl (by omega))
  | step u v _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · subst hu hv
      dsimp [A1aSlot] at ih ⊢
      by_cases hlt : p < mX - 1 - dstar
      · have hle := hp0_min p hp0 hlt hfmX
        have hpeq : p = p₀ := by
          apply Classical.byContradiction
          intro hne
          exact hnoP1 p (by omega) hlt hfmX
        subst hpeq
        have hi2_lt := i₂.isLt
        rcases ih with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        · omega
        · exact Or.inr (Or.inl (by omega))
        · omega
        · omega
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inl (by omega))
    · subst hu hv
      dsimp [A1aSlot] at ih ⊢
      by_cases hlt : p < mX - 1 - dstar
      · have hle := hp0_min p hp0 hlt hfmX
        have hpeq : p = p₀ := by
          apply Classical.byContradiction
          intro hne
          exact hnoP1 p (by omega) hlt hfmX
        subst hpeq
        have hi2_lt := i₂.isLt
        rcases ih with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
        · omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))
        · exact Or.inl (by omega)
        · omega
        · omega
      · have hi2_lt := i₂.isLt
        exact Or.inl (by omega)
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      dsimp [A1aSlot]; exact Or.inr (Or.inl (by omega))
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      have hj2_lt := j₂.isLt
      dsimp [A1aSlot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        have hr_ge : mY - 1 - dstar ≤ r := Classical.byContradiction fun hlt_r =>
          hnoA2 r hr_pos (by omega) hfmC
        have hbd := rect_yx_bounds hn hr_pos hfmC
        have hj_lt := j.isLt
        dsimp [A1aSlot]; exact Or.inr (Or.inl (by omega))
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [A1aSlot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hi_lt := i.isLt
          dsimp [A1aSlot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        have hr_ge : mY - 1 - dstar ≤ r := Classical.byContradiction fun hlt_r =>
          hnoA2 r hr_pos (by omega) hfmC
        have hbd := rect_yx_bounds hn hr_pos hfmC
        have hj_lt := j.isLt
        dsimp [A1aSlot]; exact Or.inl (by omega)
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [A1aSlot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4 | h5
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hj_lt := j.isLt
          dsimp [A1aSlot]; exact Or.inr (Or.inl (by omega))

private theorem onR_two_close_prefix {mX mY q dstar delta₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnR X Y dstar delta₀ a ta) (hb : OnR X Y dstar delta₀ b tb)
    (hlt : ta < tb) (hclose : tb - ta ≤ dstar) :
    (∀ (i : Nat) (hi : i + (tb - ta) < dstar),
      Y ⟨i, by have := hn.hmY; omega⟩ = Y ⟨i + (tb - ta), by have := hn.hmY; omega⟩) ∧
    Y ⟨dstar - (tb - ta), by have := hn.hmY; omega⟩ = .col a := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hta1 := onR_pos ha
  rcases hb with hXb | hYb
  · have htbX := hXb.2.1
    have htaX : ta ≤ mX - 1 - (dstar + delta₀) := by omega
    have h1 := onXR_shift_neg hn hXb (j := tb - ta) (by omega) hclose
    have hidx : (⟨dstar + delta₀ + tb - (tb - ta), by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + ta, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn ha htaX] at h1
    refine ⟨?_, h1.symm⟩
    intro i hi
    have hk1 : 1 ≤ dstar - (i + (tb - ta)) := by omega
    have hkd : dstar - (i + (tb - ta)) ≤ dstar := by omega
    have hkj : (tb - ta) + (dstar - (i + (tb - ta))) ≤ dstar := by omega
    have ha_sh := onR_shift_neg_X hn ha htaX hk1 hkd
    have hb_sh := onXR_shift_neg hn hXb (j := (tb - ta) + (dstar - (i + (tb - ta)))) (by omega) hkj
    have hidx1 : (⟨dstar + delta₀ + ta - (dstar - (i + (tb - ta))), by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + tb - ((tb - ta) + (dstar - (i + (tb - ta)))), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar - ((tb - ta) + (dstar - (i + (tb - ta)))), by omega⟩ : Fin mY) =
        ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx3 : (⟨dstar - (dstar - (i + (tb - ta))), by omega⟩ : Fin mY) =
        ⟨i + (tb - ta), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1, hb_sh, hidx2] at ha_sh
    rw [hidx3] at ha_sh
    exact ha_sh
  · have htbY := hYb.2.1
    have htaY : ta ≤ mY - 1 - dstar := by omega
    have h1 := onYR_shift_neg hn hYb (j := tb - ta) (by omega) hclose
    have hidx : (⟨dstar + tb - (tb - ta), by omega⟩ : Fin mY) =
        ⟨dstar + ta, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_Y hn ha htaY] at h1
    refine ⟨?_, h1.symm⟩
    intro i hi
    have hk1 : 1 ≤ dstar - (i + (tb - ta)) := by omega
    have hkd : dstar - (i + (tb - ta)) ≤ dstar := by omega
    have hkj : (tb - ta) + (dstar - (i + (tb - ta))) ≤ dstar := by omega
    have ha_sh := onR_shift_neg_Y hn ha htaY hk1 hkd
    have hb_sh := onYR_shift_neg hn hYb (j := (tb - ta) + (dstar - (i + (tb - ta)))) (by omega) hkj
    have hidx1 : (⟨dstar + ta - (dstar - (i + (tb - ta))), by omega⟩ : Fin mY) =
        ⟨dstar + tb - ((tb - ta) + (dstar - (i + (tb - ta)))), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar - ((tb - ta) + (dstar - (i + (tb - ta)))), by omega⟩ : Fin mY) =
        ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx3 : (⟨dstar - (dstar - (i + (tb - ta))), by omega⟩ : Fin mY) =
        ⟨i + (tb - ta), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1, hb_sh, hidx2] at ha_sh
    rw [hidx3] at ha_sh
    exact ha_sh

private theorem onR_3_ordered_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b)
    (ha : OnR X Y dstar delta₀ a ta) (hb : OnR X Y dstar delta₀ b tb) (hc : OnR X Y dstar delta₀ c tc)
    (htab : ta < tb) (htbc : tb < tc) (hclose : tc - ta ≤ dstar) : False := by
  have hmY := hn.hmY
  have h1 := onR_two_close_prefix hn ha hb htab (by omega)
  have h2 := onR_two_close_prefix hn hb hc htbc (by omega)
  have h3 := onR_two_close_prefix hn ha hc (by omega) hclose
  have hp := h1.1 (dstar - (tc - ta)) (by omega)
  have hidx1 : (⟨dstar - (tc - ta) + (tb - ta), by omega⟩ : Fin mY) =
      ⟨dstar - (tc - tb), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx1] at hp
  have h32 : Y ⟨dstar - (tc - ta), by omega⟩ = .col a := h3.2
  have h22 : Y ⟨dstar - (tc - tb), by omega⟩ = .col b := h2.2
  rw [h32, h22] at hp
  exact hab (sym_col_inj_r hp)

private theorem onR_at_eq {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnR X Y dstar delta₀ a t) (hb : OnR X Y dstar delta₀ b t) : a = b := by
  rcases ha with hXa | hYa <;> rcases hb with hXb | hYb
  · exact sym_col_inj_r ((onXR_at hn hXa).symm.trans (onXR_at hn hXb))
  · exact sym_col_inj_r ((onXR_at hn hXa).symm.trans (onR_at_X hn (Or.inr hYb) hXa.2.1))
  · exact sym_col_inj_r ((onYR_at hn hYa).symm.trans (onR_at_Y hn (Or.inl hXb) hYa.2.1))
  · exact sym_col_inj_r ((onYR_at hn hYa).symm.trans (onYR_at hn hYb))

private theorem onR_3_contra {mX mY q dstar delta₀ ta tb tc : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnR X Y dstar delta₀ a ta) (hb : OnR X Y dstar delta₀ b tb) (hc : OnR X Y dstar delta₀ c tc)
    (hwab : tb - ta ≤ dstar ∧ ta - tb ≤ dstar)
    (hwac : tc - ta ≤ dstar ∧ ta - tc ≤ dstar)
    (hwbc : tc - tb ≤ dstar ∧ tb - tc ≤ dstar) : False := by
  have hne_ab : ta ≠ tb := fun h => hab (onR_at_eq hn ha (h ▸ hb))
  have hne_ac : ta ≠ tc := fun h => hac (onR_at_eq hn ha (h ▸ hc))
  have hne_bc : tb ≠ tc := fun h => hbc (onR_at_eq hn hb (h ▸ hc))
  rcases Nat.lt_or_gt_of_ne hne_ab with hab_lt | hba_lt
  · rcases Nat.lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
    · exact onR_3_ordered_contra hn hab ha hb hc hab_lt hbc_lt hwac.1
    · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
      · exact onR_3_ordered_contra hn hac ha hc hb hac_lt hcb_lt hwab.1
      · exact onR_3_ordered_contra hn hac.symm hc ha hb hca_lt hab_lt hwbc.2
  · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
    · exact onR_3_ordered_contra hn hab.symm hb ha hc hba_lt hac_lt hwbc.1
    · rcases Nat.lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
      · exact onR_3_ordered_contra hn hbc hb hc ha hbc_lt hca_lt hwab.2
      · exact onR_3_ordered_contra hn hbc.symm hc hb ha hcb_lt hba_lt hwac.2

private theorem vcore_at_plus_of_short {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) :
    Y ⟨dstar + t₀, by have := hn.hmY; omega⟩ = .col s₀ := by
  have hmY := hn.hmY
  have hV := rect_disp_to_vcore hn ht01 ht0d hs0
  rcases (hV.2.2.1 dstar (by omega)).2.2 with hEq | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    dsimp at hEq
    rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hEq
    have hst := (hn.hstarY ⟨dstar + t₀, by omega⟩).mp hEq.symm
    dsimp at hst; omega
  · exact h2
  · exfalso
    have hst := (hn.hstarY ⟨dstar + t₀, by omega⟩).mp h2
    dsimp at hst; omega

private theorem rect_short_vcore_step {mX mY q dstar delta₀ t₀ i : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hi : i + t₀ < 2 * dstar + 1) (hne1 : i ≠ dstar) (hne2 : i + t₀ ≠ dstar) :
    Y ⟨i, by have := hn.hmY; omega⟩ = Y ⟨i + t₀, by have := hn.hmY; omega⟩ := by
  have hmY := hn.hmY
  have hV := rect_disp_to_vcore hn ht01 ht0d hs0
  rcases (hV.2.2.1 i hi).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hEq
  · exact absurd ((hn.hstarY ⟨i, by omega⟩).mp h1) (by dsimp; exact hne1)
  · exact absurd ((hn.hstarY ⟨i + t₀, by omega⟩).mp h2) (by dsimp; exact hne2)

private theorem onXR_shift_pos_Y {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hb : OnXR X Y dstar delta₀ b t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar)
    (hbd : dstar + delta₀ + t + j < mX) :
    X ⟨dstar + delta₀ + t + j, hbd⟩ = Y ⟨dstar + j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := hb.1; have htR := hb.2.1
  rcases hb.2.2 with hbX | hbCp
  · have hEq := hbX.2.2.1 (dstar + delta₀ + j) (by omega)
    have hidx : (⟨dstar + delta₀ + j + t, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t + j, hbd⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hEq
    rcases hEq.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · have hC := hn.hfc0.2 (dstar + delta₀ + j) (by omega) (dstar + j) (by omega) (by omega)
      rw [← hC]; exact heq.symm
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + j, by omega⟩).mp hs) (by dsimp; omega)
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t + j, hbd⟩).mp hs) (by dsimp; omega)
  · have hEq := hbCp.1 (dstar + delta₀ + t + j) hbd (dstar + j) (by omega) (by omega)
    rcases hEq.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exact absurd ((hn.hstarX ⟨dstar + delta₀ + t + j, hbd⟩).mp hs) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨dstar + j, by omega⟩).mp hs) (by dsimp; omega)

private theorem vcore_cycle_short_contra {mX mY q dstar delta₀ t₀ d : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u v : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hd1 : 1 ≤ d) (hdt : d < t₀)
    (hL : Y ⟨dstar - d, by have := hn.hmY; omega⟩ = .col u)
    (hR : Y ⟨dstar + d, by have := hn.hmY; omega⟩ = .col v)
    (hstep : ∀ r : Nat, 1 ≤ r → r < t₀ → r ≠ t₀ - d →
      (∀ (hr : r < t₀ - d),
        Y ⟨dstar + r, by have := hn.hmY; have := ht0d; omega⟩ =
          Y ⟨dstar + (r + d), by have := hn.hmY; have := ht0d; omega⟩) ∧
      (∀ (hr1 : t₀ - d < r) (hr2 : r < t₀),
        Y ⟨dstar + r, by have := hn.hmY; have := ht0d; omega⟩ =
          Y ⟨dstar + (r + d - t₀), by have := hn.hmY; have := ht0d; have := hdt; have := hr1; omega⟩))
    (huv : u ≠ v) : False := by
  have hmY := hn.hmY
  have hex : ∃ k : Nat, 0 < k ∧ t₀ ∣ k * d := ⟨t₀, by omega, ⟨d, rfl⟩⟩
  rcases exists_min_nat hex with ⟨k, ⟨hk0, hkdvd⟩, hkmin⟩
  have hk2 : 2 ≤ k := by
    apply Classical.byContradiction
    intro hlt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [Nat.one_mul] at hkdvd
    have hle := Nat.le_of_dvd (by omega) hkdvd
    omega
  have hwalk : ∀ m : Nat, 1 ≤ m → m ≤ k - 1 →
      Y ⟨dstar + (m * d) % t₀, by have := Nat.mod_lt (m * d) (by omega : 0 < t₀); omega⟩ = .col v := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hmod : (1 * d) % t₀ = d := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hdt
        have hidx : (⟨dstar + (1 * d) % t₀, by have := Nat.mod_lt (1 * d) (by omega : 0 < t₀); omega⟩ : Fin mY) =
            ⟨dstar + d, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hR
      · have hm1' : 1 ≤ m := by omega
        have ihm := ih hm1' (by omega)
        let r := (m * d) % t₀
        have hr_lt : r < t₀ := Nat.mod_lt (m * d) (by omega)
        have hndvd1 : ¬ (t₀ ∣ m * d) := fun h => by have := hkmin m ⟨hm1', h⟩; omega
        have hr_pos : 1 ≤ r := by
          apply Classical.byContradiction
          intro hr0
          have h0 : r = 0 := by omega
          exact hndvd1 (Nat.dvd_of_mod_eq_zero h0)
        have hndvd2 : ¬ (t₀ ∣ (m + 1) * d) := fun h => by have := hkmin (m + 1) ⟨by omega, h⟩; omega
        have hr_ne : r ≠ t₀ - d := by
          intro heq
          apply hndvd2
          have hmod0 : ((m + 1) * d) % t₀ = 0 := by
            have hadd : (m + 1) * d = m * d + d := Nat.succ_mul m d
            rw [hadd, Nat.add_mod, Nat.mod_eq_of_lt hdt]
            change (r + d) % t₀ = 0
            rw [heq]
            have : t₀ - d + d = t₀ := by omega
            rw [this, Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero hmod0
        have hm_add : ((m + 1) * d) % t₀ = if r < t₀ - d then r + d else r + d - t₀ := by
          have hadd : (m + 1) * d = m * d + d := Nat.succ_mul m d
          rw [hadd, Nat.add_mod, Nat.mod_eq_of_lt hdt]
          change (r + d) % t₀ = _
          by_cases hlt : r < t₀ - d
          · simp only [hlt, ↓reduceIte]
            exact Nat.mod_eq_of_lt (by omega)
          · simp only [hlt, ↓reduceIte]
            have hge : t₀ ≤ r + d := by omega
            rw [Nat.mod_eq_sub_mod hge]
            exact Nat.mod_eq_of_lt (by omega)
        have hst := hstep r hr_pos hr_lt hr_ne
        by_cases hlt : r < t₀ - d
        · have hidx : (⟨dstar + ((m + 1) * d) % t₀, by have := Nat.mod_lt ((m + 1) * d) (by omega : 0 < t₀); omega⟩ : Fin mY) =
              ⟨dstar + (r + d), by omega⟩ := by
            refine Fin.ext (by dsimp; simp only [hm_add, hlt, ↓reduceIte])
          rw [hidx, ← hst.1 hlt]; exact ihm
        · have hgt : t₀ - d < r := by omega
          have hidx : (⟨dstar + ((m + 1) * d) % t₀, by have := Nat.mod_lt ((m + 1) * d) (by omega : 0 < t₀); omega⟩ : Fin mY) =
              ⟨dstar + (r + d - t₀), by omega⟩ := by
            refine Fin.ext (by dsimp; simp only [hm_add, hlt, ↓reduceIte])
          rw [hidx, ← hst.2 hgt hr_lt]; exact ihm
  have hlast := hwalk (k - 1) (by omega) (by omega)
  have hndvd : ¬ (t₀ ∣ (k - 1) * d) := fun h => by have := hkmin (k - 1) ⟨by omega, h⟩; omega
  have hr_last : ((k - 1) * d) % t₀ = t₀ - d := by
    have hk_eq : k * d = (k - 1) * d + d := by
      have h1 : (k - 1 + 1) * d = (k - 1) * d + d := Nat.succ_mul (k - 1) d
      have h2 : k = k - 1 + 1 := by omega
      calc k * d = (k - 1 + 1) * d := congrArg (· * d) h2
        _ = (k - 1) * d + d := h1
    have hmod0 : ((k - 1) * d + d) % t₀ = 0 := by rw [← hk_eq]; exact Nat.mod_eq_zero_of_dvd hkdvd
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdt] at hmod0
    have hlt := Nat.mod_lt ((k - 1) * d) (by omega : 0 < t₀)
    have hpos : 0 < ((k - 1) * d) % t₀ := by
      apply Classical.byContradiction
      intro h0
      exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
    by_cases hlt2 : ((k - 1) * d) % t₀ + d < t₀
    · rw [Nat.mod_eq_of_lt hlt2] at hmod0; omega
    · rw [Nat.mod_eq_sub_mod (by omega)] at hmod0
      rw [Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
  have hidx_last : (⟨dstar + ((k - 1) * d) % t₀, by have := Nat.mod_lt ((k - 1) * d) (by omega : 0 < t₀); omega⟩ : Fin mY) =
      ⟨dstar - d + t₀, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx_last] at hlast
  have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - d) (by omega) (by omega) (by omega)
  rw [hL] at hV
  rw [← hV] at hlast
  exact huv (sym_col_inj_r hlast)

private theorem short_xl2_r1_false {mX mY q dstar delta₀ p₀ t₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (ha : OnXL X Y dstar delta₀ a t₁)
    (hi1_gt : dstar < dstar + delta₀ - t₁)
    (ha_b : mX - 1 - dstar ≤ dstar + delta₀ - t₁ + p₀ ∧ dstar + delta₀ - t₁ + p₀ ≤ mX - 1)
    (hb : OnR X Y dstar delta₀ b t₂)
    (hb_b : mX - 1 - dstar - (dstar + delta₀) ≤ t₂ ∧ t₂ ≤ mX - 1 - (dstar + delta₀))
    (hne_a : a ≠ s₀) (hne_b : b ≠ s₀) (hab : a ≠ b) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hbd := rect_caseA1_bounds hn hp0_pos hp0_lt hfm0
  have hbXR : OnXR X Y dstar delta₀ b t₂ := by
    rcases hb with hXb | hYb
    · exact hXb
    · exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYb hne_b hb_b.2)
  have hta1 := ha.1; have htaL := ha.2.1
  let i₁ := dstar + delta₀ - t₁
  let i₂ := dstar + delta₀ + t₂
  have hXi1p : X ⟨i₁ + p₀, by omega⟩ = .col a := by
    have h := hfm0 i₁ (by omega)
    rw [← h]; exact onXL_at hn ha
  have hXi2 : X ⟨i₂, by have := hbXR.2.1; omega⟩ = .col b := onXR_at hn hbXR
  have hne_idx : i₁ + p₀ ≠ i₂ := by
    intro heq
    have hidx : (⟨i₁ + p₀, by omega⟩ : Fin mX) = ⟨i₂, by have := hbXR.2.1; omega⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [hidx, hXi2] at hXi1p
    exact hab (sym_col_inj_r hXi1p).symm
  rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
  · let d := i₂ - (i₁ + p₀)
    have hd1 : 1 ≤ d := by omega
    have hdd : d ≤ dstar := by omega
    have hYdL : Y ⟨dstar - d, by omega⟩ = .col a := by
      have h1 := onXR_shift_neg hn hbXR hd1 hdd
      have hidx : (⟨dstar + delta₀ + t₂ - d, by have := hbXR.2.1; omega⟩ : Fin mX) =
          ⟨i₁ + p₀, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXi1p] at h1; exact h1.symm
    have hYdR : Y ⟨dstar + d, by omega⟩ = .col b := by
      have h1 := onXL_shift_pos hn ha hd1 hdd
      have h2 := hfm0 (i₁ + d) (by omega)
      have hidx : (⟨i₁ + d + p₀, by omega⟩ : Fin mX) = ⟨i₂, by have := hbXR.2.1; omega⟩ :=
          Fin.ext (by dsimp; omega)
      rw [hidx, hXi2] at h2
      rw [h2] at h1; exact h1.symm
    have hmir : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjd : j < d),
        Y ⟨dstar + j, by have := hmY; have := hdd; omega⟩ =
          Y ⟨dstar - (d - j), by have := hmY; omega⟩ := by
      intro j hj1 hjd
      have h1 := onXL_shift_pos hn ha hj1 (by omega)
      have h2 := hfm0 (i₁ + j) (by omega)
      have h3 := onXR_shift_neg hn hbXR (j := d - j) (by omega) (by omega)
      have hidx : (⟨i₁ + j + p₀, by omega⟩ : Fin mX) =
          ⟨dstar + delta₀ + t₂ - (d - j), by have := hbXR.2.1; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h3] at h2
      rw [← h1, h2]
    have hstep_right : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjle : j ≤ dstar + 1 - (i₁ + d)) (hdj : d + j ≤ dstar),
        Y ⟨dstar + j, by have := hmY; omega⟩ = Y ⟨dstar + d + j, by have := hmY; omega⟩ := by
      intro j hj1 hjle hdj
      have hbd1 : dstar + delta₀ + t₂ + j < mX := by omega
      have h1 := onXR_shift_pos_Y hn hbXR hj1 (by omega) hbd1
      have h2 := hfm0 (i₁ + d + j) (by omega)
      have hidx : (⟨i₁ + d + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂ + j, hbd1⟩ :=
        Fin.ext (by dsimp; omega)
      have h3 := onXL_shift_pos hn ha (j := d + j) (by omega) hdj
      have hidx2 : (⟨dstar + delta₀ - t₁ + (d + j), by omega⟩ : Fin mX) = ⟨i₁ + d + j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx2] at h3
      rw [hidx, h1] at h2
      rw [← h2, h3]
      exact congrArg Y (Fin.ext (by dsimp; omega))
    by_cases heq : t₀ = d
    · subst heq
      rw [vcore_at_plus_of_short hn ht01 ht0d hs0] at hYdR
      exact hne_b (sym_col_inj_r hYdR).symm
    · by_cases hlt0 : t₀ < d
      · have h1 := hmir (d - t₀) (by omega) (by omega)
        have hidx : (⟨dstar - (d - (d - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, vcore_at_minus_of_short hn ht01 ht0d hs0] at h1
        have h2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar + (d - t₀)) (by omega) (by omega) (by omega)
        have hidx2 : (⟨dstar + (d - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, hidx2, hYdR] at h2
        exact hne_b (sym_col_inj_r h2).symm
      · have hgt0 : d < t₀ := by omega
        by_cases hle_left : t₀ - d ≤ i₁
        · have h1 := onXL_shift_neg hn ha (j := t₀ - d) (by omega) (by omega) (by omega)
          have h2 := hfm0 (i₁ - (t₀ - d)) (by omega)
          have hidx : (⟨i₁ - (t₀ - d) + p₀, by omega⟩ : Fin mX) =
              ⟨dstar + delta₀ + t₂ - t₀, by have := hbXR.2.1; omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h3 := onXR_shift_neg hn hbXR ht01 ht0d
          rw [hidx, h3, vcore_at_minus_of_short hn ht01 ht0d hs0] at h2
          rw [h2] at h1
          have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - d)) (by omega) (by omega) (by omega)
          have hidx2 : (⟨dstar - (t₀ - d) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [← h1, hidx2, hYdR] at hV
          exact hne_b (sym_col_inj_r hV).symm
        · have hleft_lt : i₁ + d < t₀ := by omega
          have hi1_pos : 1 ≤ i₁ := by omega
          by_cases hle_top : i₁ + t₀ ≤ dstar + 1
          · have hs := hstep_right (t₀ - d) (by omega) (by omega) (by omega)
            have hidx : (⟨dstar + d + (t₀ - d), by omega⟩ : Fin mY) = ⟨dstar + t₀, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, vcore_at_plus_of_short hn ht01 ht0d hs0] at hs
            have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - d) (by omega) (by omega) (by omega)
            have hidx2 : (⟨dstar - d + t₀, by omega⟩ : Fin mY) = ⟨dstar + (t₀ - d), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hYdL, hidx2, hs] at hV
            exact hne_a (sym_col_inj_r hV)
          · refine vcore_cycle_short_contra hn hs0 ht01 ht0d hd1 hgt0 hYdL hYdR ?_ hab
            intro r hr1 hrt hrne
            refine ⟨?_, ?_⟩
            · intro hlt_r
              by_cases hr_step : r ≤ dstar + 1 - (i₁ + d)
              · exact (hstep_right r hr1 hr_step (by omega)).trans
                  (congrArg Y (Fin.ext (by dsimp; omega)))
              · have hk1 : 1 ≤ t₀ - d - r := by omega
                have htl1 : t₁ + (t₀ - d - r) ≤ dstar + delta₀ := by omega
                have hxa := onXL_shift_neg hn ha hk1 (by omega) htl1
                have hidx_a : (⟨dstar + delta₀ - t₁ - (t₀ - d - r), by omega⟩ : Fin mX) =
                    ⟨i₁ - (t₀ - d - r), by omega⟩ := rfl
                have hfm := hfm0 (i₁ - (t₀ - d - r)) (by omega)
                have hidx_f : (⟨i₁ - (t₀ - d - r) + p₀, by omega⟩ : Fin mX) =
                    ⟨dstar + delta₀ + t₂ - (t₀ - r), by have := hbXR.2.1; omega⟩ :=
                  Fin.ext (by dsimp; omega)
                have hxr := onXR_shift_neg hn hbXR (j := t₀ - r) (by omega) (by omega)
                rw [hidx_f, hxr] at hfm
                rw [hidx_a, hfm] at hxa
                have hV1 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
                have hV2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - d - r)) (by omega) (by omega) (by omega)
                have hi1 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                have hi2 : (⟨dstar - (t₀ - d - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + (r + d), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hi1] at hV1; rw [hi2] at hV2
                rw [← hV1, hxa, hV2]
            · intro hgt_r _
              have hm := hmir (r + d - t₀) (by omega) (by omega)
              have hidx : (⟨dstar - (d - (r + d - t₀)), by omega⟩ : Fin mY) = ⟨dstar - (t₀ - r), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hm
              have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
              have hidx2 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx2] at hV
              rw [← hV, ← hm]
  · let d := (i₁ + p₀) - i₂
    have hd1 : 1 ≤ d := by omega
    have hdd : d ≤ dstar := by omega
    have hi1_d : d ≤ i₁ := by omega
    have hYdL : Y ⟨dstar - d, by omega⟩ = .col b := by
      have h1 := onXL_shift_neg hn ha hd1 hdd (by omega)
      have h2 := hfm0 (i₁ - d) (by omega)
      have hidx : (⟨i₁ - d + p₀, by omega⟩ : Fin mX) = ⟨i₂, by have := hbXR.2.1; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hXi2] at h2
      have hidx2 : (⟨dstar + delta₀ - t₁ - d, by omega⟩ : Fin mX) = ⟨i₁ - d, by omega⟩ :=
        Fin.ext rfl
      rw [hidx2, h2] at h1; exact h1.symm
    have hYdR : Y ⟨dstar + d, by omega⟩ = .col a := by
      have hbd1 : dstar + delta₀ + t₂ + d < mX := by omega
      have h1 := onXR_shift_pos_Y hn hbXR hd1 hdd hbd1
      have hidx : (⟨dstar + delta₀ + t₂ + d, hbd1⟩ : Fin mX) = ⟨i₁ + p₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hXi1p] at h1; exact h1.symm
    have hmir : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjd : j < d),
        Y ⟨dstar + j, by have := hmY; omega⟩ = Y ⟨dstar - (d - j), by have := hmY; omega⟩ := by
      intro j hj1 hjd
      have hbd1 : dstar + delta₀ + t₂ + j < mX := by omega
      have h1 := onXR_shift_pos_Y hn hbXR hj1 (by omega) hbd1
      have h2 := hfm0 (i₁ - (d - j)) (by omega)
      have hidx : (⟨i₁ - (d - j) + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂ + j, hbd1⟩ :=
        Fin.ext (by dsimp; omega)
      have h3 := onXL_shift_neg hn ha (j := d - j) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar + delta₀ - t₁ - (d - j), by omega⟩ : Fin mX) = ⟨i₁ - (d - j), by omega⟩ :=
        Fin.ext rfl
      rw [hidx, h1] at h2
      rw [hidx2, h2] at h3
      exact h3
    by_cases heq : t₀ = d
    · subst heq
      rw [vcore_at_plus_of_short hn ht01 ht0d hs0] at hYdR
      exact hne_a (sym_col_inj_r hYdR).symm
    · by_cases hlt0 : t₀ < d
      · have h1 := hmir (d - t₀) (by omega) (by omega)
        have hidx : (⟨dstar - (d - (d - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, vcore_at_minus_of_short hn ht01 ht0d hs0] at h1
        have h2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar + (d - t₀)) (by omega) (by omega) (by omega)
        have hidx2 : (⟨dstar + (d - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, hidx2, hYdR] at h2
        exact hne_a (sym_col_inj_r h2).symm
      · have hgt0 : d < t₀ := by omega
        have ht0_le_i1 : t₀ ≤ i₁ := by omega
        have h1 := onXL_shift_neg hn ha ht01 ht0d (by omega)
        have h2 := hfm0 (i₁ - t₀) (by omega)
        have hidx : (⟨i₁ - t₀ + p₀, by omega⟩ : Fin mX) =
            ⟨dstar + delta₀ + t₂ - (t₀ - d), by have := hbXR.2.1; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h3 := onXR_shift_neg hn hbXR (j := t₀ - d) (by omega) (by omega)
        have hidx2 : (⟨dstar + delta₀ - t₁ - t₀, by omega⟩ : Fin mX) = ⟨i₁ - t₀, by omega⟩ :=
          Fin.ext rfl
        rw [hidx2] at h1
        rw [hidx, h3] at h2
        rw [h1, vcore_at_minus_of_short hn ht01 ht0d hs0] at h2
        have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - d)) (by omega) (by omega) (by omega)
        have hidx3 : (⟨dstar - (t₀ - d) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← h2, hidx3, hYdR] at hV
        exact hne_a (sym_col_inj_r hV).symm

private theorem short_xl1_r2_lt_false {mX mY q dstar delta₀ p₀ t₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (ha : OnXL X Y dstar delta₀ a t₁)
    (hb : OnR X Y dstar delta₀ b t₂)
    (hi2_lt : dstar + delta₀ + t₂ < mX - 1 - dstar)
    (hb_b : p₀ - (dstar + delta₀) ≤ t₂ ∧ t₂ ≤ p₀ - delta₀)
    (hne_a : a ≠ s₀) (hne_b : b ≠ s₀) (hab : a ≠ b)
    (hlt : dstar + delta₀ - t₁ < dstar + delta₀ + t₂ - p₀) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hbd := rect_caseA1_bounds hn hp0_pos hp0_lt hfm0
  have hbXR : OnXR X Y dstar delta₀ b t₂ := by
    rcases hb with hXb | hYb
    · exact hXb
    · exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYb hne_b (by omega))
  have hta1 := ha.1; have htaL := ha.2.1
  let i₁ := dstar + delta₀ - t₁
  let i₂ := dstar + delta₀ + t₂
  let k₂ := i₂ - p₀
  have hk2_eq : k₂ + p₀ = i₂ := by omega
  have hXa : X ⟨i₁, by omega⟩ = .col a := onXL_at hn ha
  have hXk2 : X ⟨k₂, by omega⟩ = .col b := by
    have h := hfm0 k₂ (by omega)
    have hidx : (⟨k₂ + p₀, by omega⟩ : Fin mX) = ⟨i₂, by have := hbXR.2.1; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onXR_at hn hbXR] at h
    exact h
  let d := k₂ - i₁
  have hd1 : 1 ≤ d := by omega
  have hdd : d ≤ dstar := by omega
  have hYdL : Y ⟨dstar - d, by omega⟩ = .col a := by
    have h1 := onXR_shift_neg hn hbXR hd1 hdd
    have hidx : (⟨dstar + delta₀ + t₂ - d, by have := hbXR.2.1; omega⟩ : Fin mX) =
        ⟨i₁ + p₀, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 := hfm0 i₁ (by omega)
    rw [hidx, ← h2, hXa] at h1
    exact h1.symm
  have hYdR : Y ⟨dstar + d, by omega⟩ = .col b := by
    have h1 := onXL_shift_pos hn ha hd1 hdd
    have hidx : (⟨dstar + delta₀ - t₁ + d, by omega⟩ : Fin mX) = ⟨k₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hXk2] at h1
    exact h1.symm
  have hmir : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjd : j < d),
      Y ⟨dstar + j, by have := hmY; have := hdd; omega⟩ =
        Y ⟨dstar - (d - j), by have := hmY; omega⟩ := by
    intro j hj1 hjd
    have h1 := onXL_shift_pos hn ha hj1 (by omega)
    have h2 := hfm0 (i₁ + j) (by omega)
    have h3 := onXR_shift_neg hn hbXR (j := d - j) (by omega) (by omega)
    have hidx : (⟨i₁ + j + p₀, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + t₂ - (d - j), by have := hbXR.2.1; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, h3] at h2
    rw [← h1, h2]
  have hstep_right : ∀ (j : Nat) (hj1 : 1 ≤ j) (hdj : d + j ≤ dstar),
      Y ⟨dstar + j, by have := hmY; omega⟩ =
        Y ⟨dstar + d + j, by have := hmY; omega⟩ := by
    intro j hj1 hdj
    have hbd1 : dstar + delta₀ + t₂ + j < mX := by omega
    have h1 := onXR_shift_pos_Y hn hbXR hj1 (by omega) hbd1
    have h2 := hfm0 (i₁ + d + j) (by omega)
    have hidx : (⟨i₁ + d + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂ + j, hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := onXL_shift_pos hn ha (j := d + j) (by omega) hdj
    have hidx2 : (⟨dstar + delta₀ - t₁ + (d + j), by omega⟩ : Fin mX) = ⟨i₁ + d + j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h3
    rw [hidx, h1] at h2
    rw [← h2, h3]
    exact congrArg Y (Fin.ext (by dsimp; omega))
  by_cases heq : t₀ = d
  · subst heq
    rw [vcore_at_plus_of_short hn ht01 ht0d hs0] at hYdR
    exact hne_b (sym_col_inj_r hYdR).symm
  · by_cases hlt0 : t₀ < d
    · have h1 := hmir (d - t₀) (by omega) (by omega)
      have hidx : (⟨dstar - (d - (d - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, vcore_at_minus_of_short hn ht01 ht0d hs0] at h1
      have h2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar + (d - t₀)) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar + (d - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, hidx2, hYdR] at h2
      exact hne_b (sym_col_inj_r h2).symm
    · have hgt0 : d < t₀ := by omega
      have hs := hstep_right (t₀ - d) (by omega) (by omega)
      have hidx : (⟨dstar + d + (t₀ - d), by omega⟩ : Fin mY) = ⟨dstar + t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, vcore_at_plus_of_short hn ht01 ht0d hs0] at hs
      have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - d) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar - d + t₀, by omega⟩ : Fin mY) = ⟨dstar + (t₀ - d), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hYdL, hidx2, hs] at hV
      exact hne_a (sym_col_inj_r hV)

private theorem short_xl1_r2_gt_false {mX mY q dstar delta₀ p₀ t₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (ha : OnXL X Y dstar delta₀ a t₁) (ha_b : dstar + delta₀ - t₁ ≤ dstar)
    (hb : OnR X Y dstar delta₀ b t₂)
    (hi2_lt : dstar + delta₀ + t₂ < mX - 1 - dstar)
    (hb_b : p₀ - (dstar + delta₀) ≤ t₂ ∧ t₂ ≤ p₀ - delta₀)
    (hne_a : a ≠ s₀) (hne_b : b ≠ s₀) (hab : a ≠ b)
    (hgt : dstar + delta₀ + t₂ - p₀ < dstar + delta₀ - t₁) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hbd := rect_caseA1_bounds hn hp0_pos hp0_lt hfm0
  have hbXR : OnXR X Y dstar delta₀ b t₂ := by
    rcases hb with hXb | hYb
    · exact hXb
    · exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYb hne_b (by omega))
  have hta1 := ha.1; have htaL := ha.2.1
  let i₁ := dstar + delta₀ - t₁
  let i₂ := dstar + delta₀ + t₂
  let k₂ := i₂ - p₀
  have hk2_eq : k₂ + p₀ = i₂ := by omega
  have hXa : X ⟨i₁, by omega⟩ = .col a := onXL_at hn ha
  have hXk2 : X ⟨k₂, by omega⟩ = .col b := by
    have h := hfm0 k₂ (by omega)
    have hidx : (⟨k₂ + p₀, by omega⟩ : Fin mX) = ⟨i₂, by have := hbXR.2.1; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onXR_at hn hbXR] at h
    exact h
  let d := i₁ - k₂
  have hd1 : 1 ≤ d := by omega
  have hdd : d ≤ dstar := by omega
  have hYdL : Y ⟨dstar - d, by omega⟩ = .col b := by
    have h1 := onXL_shift_neg hn ha hd1 hdd (by omega)
    have hidx : (⟨dstar + delta₀ - t₁ - d, by omega⟩ : Fin mX) = ⟨k₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hXk2] at h1; exact h1.symm
  have hYdR : Y ⟨dstar + d, by omega⟩ = .col a := by
    have hbd1 : dstar + delta₀ + t₂ + d < mX := by omega
    have h1 := onXR_shift_pos_Y hn hbXR hd1 hdd hbd1
    have h2 := hfm0 i₁ (by omega)
    have hidx : (⟨i₁ + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂ + d, hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, h1] at h2
    rw [hXa] at h2; exact h2.symm
  have hmir : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjd : j < d),
      Y ⟨dstar + j, by have := hmY; have := hdd; omega⟩ =
        Y ⟨dstar - (d - j), by have := hmY; omega⟩ := by
    intro j hj1 hjd
    have hbd1 : dstar + delta₀ + t₂ + j < mX := by omega
    have h1 := onXR_shift_pos_Y hn hbXR hj1 (by omega) hbd1
    have h2 := hfm0 (k₂ + j) (by omega)
    have hidx : (⟨k₂ + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂ + j, hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := onXL_shift_neg hn ha (j := d - j) (by omega) (by omega) (by omega)
    have hidx2 : (⟨dstar + delta₀ - t₁ - (d - j), by omega⟩ : Fin mX) = ⟨k₂ + j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, h1] at h2
    rw [hidx2, h2] at h3
    exact h3
  have hstep_left : ∀ (j : Nat) (hdj : d < j) (hjle : j ≤ dstar + 1 - k₂) (hjd : j ≤ dstar),
      Y ⟨dstar + j, by have := hmY; omega⟩ = Y ⟨dstar + j - d, by have := hmY; omega⟩ := by
    intro j hdj hjle hjd
    have hbd1 : dstar + delta₀ + t₂ + j < mX := by omega
    have h1 := onXR_shift_pos_Y hn hbXR (by omega) hjd hbd1
    have h2 := hfm0 (k₂ + j) (by omega)
    have hidx : (⟨k₂ + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂ + j, hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := onXL_shift_pos hn ha (j := j - d) (by omega) (by omega)
    have hidx2 : (⟨dstar + delta₀ - t₁ + (j - d), by omega⟩ : Fin mX) = ⟨k₂ + j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h3
    rw [hidx, h1] at h2
    rw [← h2, h3]
    exact congrArg Y (Fin.ext (by dsimp; omega))
  by_cases heq : t₀ = d
  · subst heq
    rw [vcore_at_plus_of_short hn ht01 ht0d hs0] at hYdR
    exact hne_a (sym_col_inj_r hYdR).symm
  · by_cases hlt0 : t₀ < d
    · have h1 := hmir (d - t₀) (by omega) (by omega)
      have hidx : (⟨dstar - (d - (d - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, vcore_at_minus_of_short hn ht01 ht0d hs0] at h1
      have h2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar + (d - t₀)) (by omega) (by omega) (by omega)
      have hidx2 : (⟨dstar + (d - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, hidx2, hYdR] at h2
      exact hne_a (sym_col_inj_r h2).symm
    · have hgt0 : d < t₀ := by omega
      by_cases hle_k2 : t₀ - d ≤ k₂
      · have ht1_le : t₁ + t₀ ≤ dstar + delta₀ := by omega
        have hi1m_lt : i₁ - t₀ + p₀ < mX := by omega
        have h1 := onXL_shift_neg hn ha ht01 ht0d ht1_le
        have h2 := hfm0 (i₁ - t₀) hi1m_lt
        have hidx : (⟨i₁ - t₀ + p₀, hi1m_lt⟩ : Fin mX) =
            ⟨dstar + delta₀ + t₂ - (t₀ - d), by have := hbXR.2.1; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h3 := onXR_shift_neg hn hbXR (j := t₀ - d) (by omega) (by omega)
        have hidx2 : (⟨dstar + delta₀ - t₁ - t₀, by omega⟩ : Fin mX) = ⟨i₁ - t₀, by omega⟩ :=
          Fin.ext (by dsimp)
        rw [hidx2] at h1
        rw [hidx, h3] at h2
        rw [h1, vcore_at_minus_of_short hn ht01 ht0d hs0] at h2
        have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - d)) (by omega) (by omega) (by omega)
        have hidx3 : (⟨dstar - (t₀ - d) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← h2, hidx3, hYdR] at hV
        exact hne_a (sym_col_inj_r hV).symm
      · by_cases hle_top : k₂ + t₀ ≤ dstar + 1
        · have hs := hstep_left t₀ hgt0 (by omega) ht0d
          rw [vcore_at_plus_of_short hn ht01 ht0d hs0] at hs
          have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - d) (by omega) (by omega) (by omega)
          have hidx2 : (⟨dstar - d + t₀, by omega⟩ : Fin mY) = ⟨dstar + t₀ - d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hYdL, hidx2, ← hs] at hV
          exact hne_b (sym_col_inj_r hV)
        · refine vcore_cycle_short_contra hn hs0 ht01 ht0d hd1 hgt0 hYdL hYdR ?_ hab.symm
          intro r hr1 hrt hrne
          refine ⟨?_, ?_⟩
          · intro hlt_r
            by_cases hr_step : r + d ≤ dstar + 1 - k₂
            · have hs := hstep_left (r + d) (by omega) hr_step (by omega)
              have hidx : (⟨dstar + (r + d) - d, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hs; exact hs.symm
            · have hkd1 : 1 ≤ t₀ - d - r := by omega
              have htr1 : 1 ≤ t₀ - r := by omega
              have htrd : t₀ - r ≤ dstar := by omega
              have htl : t₁ + (t₀ - r) ≤ dstar + delta₀ := by omega
              have hdx_lt : dstar + delta₀ - t₁ - (t₀ - r) < mX := by omega
              have hxb := onXL_shift_neg hn ha htr1 htrd htl
              have hk_lt : k₂ - (t₀ - d - r) < mX := by omega
              have heq_idx : dstar + delta₀ - t₁ - (t₀ - r) = k₂ - (t₀ - d - r) := by omega
              have hidx_b : (⟨dstar + delta₀ - t₁ - (t₀ - r), hdx_lt⟩ : Fin mX) =
                  ⟨k₂ - (t₀ - d - r), hk_lt⟩ := Fin.ext heq_idx
              rw [hidx_b] at hxb
              have hkm_p : k₂ - (t₀ - d - r) + p₀ < mX := by omega
              have hfm := hfm0 (k₂ - (t₀ - d - r)) hkm_p
              have heq_f : k₂ - (t₀ - d - r) + p₀ = dstar + delta₀ + t₂ - (t₀ - d - r) := by omega
              have hx_lt2 : dstar + delta₀ + t₂ - (t₀ - d - r) < mX := by have := hbXR.2.1; omega
              have hidx_f : (⟨k₂ - (t₀ - d - r) + p₀, hkm_p⟩ : Fin mX) =
                  ⟨dstar + delta₀ + t₂ - (t₀ - d - r), hx_lt2⟩ := Fin.ext heq_f
              have hxr := onXR_shift_neg hn hbXR hkd1 (by omega)
              rw [hidx_f, hxr, hxb] at hfm
              have hV1 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
              have hV2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - d - r)) (by omega) (by omega) (by omega)
              have hi1 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hi2 : (⟨dstar - (t₀ - d - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + (r + d), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hi1] at hV1; rw [hi2] at hV2
              rw [← hV1, hfm, hV2]
          · intro hgt_r _
            have hm := hmir (r + d - t₀) (by omega) (by omega)
            have hidx : (⟨dstar - (d - (r + d - t₀)), by omega⟩ : Fin mY) = ⟨dstar - (t₀ - r), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hm
            have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
            have hidx2 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx2] at hV
            rw [← hV, ← hm]

private theorem short_xl1_r2_false {mX mY q dstar delta₀ p₀ t₀ t₁ t₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (ha : OnXL X Y dstar delta₀ a t₁) (ha_b : dstar + delta₀ - t₁ ≤ dstar)
    (hb : OnR X Y dstar delta₀ b t₂)
    (hi2_lt : dstar + delta₀ + t₂ < mX - 1 - dstar)
    (hb_b : p₀ - (dstar + delta₀) ≤ t₂ ∧ t₂ ≤ p₀ - delta₀)
    (hne_a : a ≠ s₀) (hne_b : b ≠ s₀) (hab : a ≠ b) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have hbd := rect_caseA1_bounds hn hp0_pos hp0_lt hfm0
  have hbXR : OnXR X Y dstar delta₀ b t₂ := by
    rcases hb with hXb | hYb
    · exact hXb
    · exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYb hne_b (by omega))
  have hta1 := ha.1; have htaL := ha.2.1
  have hne_ik : dstar + delta₀ - t₁ ≠ dstar + delta₀ + t₂ - p₀ := by
    intro heq
    have hk2_lt : dstar + delta₀ + t₂ - p₀ < mX - p₀ := by omega
    have h1 := onXL_at hn ha
    have h2 := hfm0 (dstar + delta₀ + t₂ - p₀) (by omega)
    have hidx : (⟨dstar + delta₀ + t₂ - p₀ + p₀, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + t₂, by have := hbXR.2.1; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onXR_at hn hbXR] at h2
    have hidx2 : (⟨dstar + delta₀ - t₁, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t₂ - p₀, by omega⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [hidx2, h2] at h1
    exact hab (sym_col_inj_r h1).symm
  rcases Nat.lt_or_gt_of_ne hne_ik with hlt | hgt
  · exact short_xl1_r2_lt_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d ha hb hi2_lt hb_b hne_a hne_b hab hlt
  · exact short_xl1_r2_gt_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d ha ha_b hb hi2_lt hb_b hne_a hne_b hab hgt

private theorem short_xl_tail_gt_false {mX mY q dstar delta₀ p₀ t₀ t₁ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (ha : OnXL X Y dstar delta₀ a t₁)
    (hi1_gt : dstar < dstar + delta₀ - t₁)
    (ha_b : dstar + delta₀ - t₁ + p₀ ≤ delta₀ + mY - 1 ∧ dstar + delta₀ - t₁ + p₀ < mX)
    (hne_a : a ≠ s₀) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hbd := rect_caseA1_bounds hn hp0_pos hp0_lt hfm0
  have hta1 := ha.1; have htaL := ha.2.1
  let i₁ := dstar + delta₀ - t₁
  let k := i₁ + p₀
  let u := k - delta₀
  have hu_hi : u < mY := by omega
  have hXk : X ⟨k, by omega⟩ = .col a := by
    have h := hfm0 i₁ (by omega)
    rw [← h]; exact onXL_at hn ha
  have hC1 := hn.hfc0.2 k (by omega) u hu_hi (by omega)
  have hYu : Y ⟨u, hu_hi⟩ = .col a := by rw [← hC1]; exact hXk
  have hu_ne_star : u ≠ dstar := by
    intro heq
    have hst := (hn.hstarY ⟨u, hu_hi⟩).mpr heq
    rw [hYu] at hst; exact sym_star_ne_col_r hst.symm
  have hu_gt : dstar < u := by omega
  have hXsh := onXL_shift_neg hn ha ht01 ht0d (by omega)
  have hfm_sh := hfm0 (i₁ - t₀) (by omega)
  have hidx_f : (⟨i₁ - t₀ + p₀, by omega⟩ : Fin mX) = ⟨k - t₀, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hidx_x : (⟨dstar + delta₀ - t₁ - t₀, by omega⟩ : Fin mX) = ⟨i₁ - t₀, by omega⟩ :=
    Fin.ext rfl
  rw [hidx_x] at hXsh
  rw [hidx_f] at hfm_sh
  have hXk_sh : X ⟨k - t₀, by omega⟩ = .col s₀ := by
    rw [← hfm_sh, hXsh]; exact vcore_at_minus_of_short hn ht01 ht0d hs0
  have hC2 := hn.hfc0.2 (k - t₀) (by omega) (u - t₀) (by omega) (by omega)
  have hYu_sh : Y ⟨u - t₀, by omega⟩ = .col s₀ := by rw [← hC2]; exact hXk_sh
  have hu_sh_ne : u - t₀ ≠ dstar := by
    intro heq
    have hidx : (⟨u, hu_hi⟩ : Fin mY) = ⟨dstar + t₀, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, vcore_at_plus_of_short hn ht01 ht0d hs0] at hYu
    exact hne_a (sym_col_inj_r hYu).symm
  rcases hs0 with hbX | hbY | hbCp | hbCm
  · rcases (hbX.2.2.1 (k - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXk_sh] at hEq
      have hidx : (⟨k - t₀ + t₀, by omega⟩ : Fin mX) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXk] at hEq
      exact hne_a (sym_col_inj_r hEq.symm)
    · exact absurd ((hn.hstarX ⟨k - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarX ⟨k - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbY.2.2.1 (u - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨u - t₀ + t₀, by omega⟩ : Fin mY) = ⟨u, hu_hi⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hYu, hYu_sh] at hEq
      exact hne_a (sym_col_inj_r hEq.symm)
    · exact absurd ((hn.hstarY ⟨u - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨u - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCp.1 k (by omega) (u - t₀) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXk, hYu_sh] at hEq
      exact hne_a (sym_col_inj_r hEq)
    · exact absurd ((hn.hstarX ⟨k, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨u - t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCm.1 (k - t₀) (by omega) u hu_hi (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXk_sh, hYu] at hEq
      exact hne_a (sym_col_inj_r hEq.symm)
    · exact absurd ((hn.hstarX ⟨k - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨u, hu_hi⟩).mp h2) (by dsimp; omega)

private theorem short_xl1_lt_mX_false {mX mY q dstar delta₀ p₀ t₀ t₁ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (ha : OnXL X Y dstar delta₀ a t₁) (ha_b : dstar + delta₀ - t₁ ≤ dstar)
    (hmX_lt : mX < delta₀ + mY) (hne_a : a ≠ s₀) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hbd := rect_caseA1_bounds hn hp0_pos hp0_lt hfm0
  have hta1 := ha.1; have htaL := ha.2.1
  have hYper : ∀ (j : Nat) (hj : j + t₀ < mX - delta₀), j ≠ dstar → j + t₀ ≠ dstar →
      Y ⟨j, by omega⟩ = Y ⟨j + t₀, by omega⟩ := by
    intro j hj h1 h2
    rcases hs0 with hbX | hbY | hbCp | hbCm
    · rcases (hbX.2.2.1 (delta₀ + j) (by omega)).2.2 with hEq | ⟨hs1, _⟩ | ⟨_, hs2⟩
      · have hC1 := hn.hfc0.2 (delta₀ + j) (by omega) j (by omega) (by omega)
        have hC2 := hn.hfc0.2 (delta₀ + j + t₀) (by omega) (j + t₀) (by omega) (by omega)
        rw [← hC1, ← hC2]; exact hEq
      · exact absurd ((hn.hstarX ⟨delta₀ + j, by omega⟩).mp hs1) (by dsimp; omega)
      · exact absurd ((hn.hstarX ⟨delta₀ + j + t₀, by omega⟩).mp hs2) (by dsimp; omega)
    · rcases (hbY.2.2.1 j (by omega)).2.2 with hEq | ⟨hs1, _⟩ | ⟨_, hs2⟩
      · exact hEq
      · exact absurd ((hn.hstarY ⟨j, by omega⟩).mp hs1) (by dsimp; omega)
      · exact absurd ((hn.hstarY ⟨j + t₀, by omega⟩).mp hs2) (by dsimp; omega)
    · rcases (hbCp.1 (delta₀ + t₀ + j) (by omega) j (by omega) (by omega)).2.2 with hEq | ⟨hs1, _⟩ | ⟨_, hs2⟩
      · have hC := hn.hfc0.2 (delta₀ + t₀ + j) (by omega) (j + t₀) (by omega) (by omega)
        rw [← hC]; exact hEq.symm
      · exact absurd ((hn.hstarX ⟨delta₀ + t₀ + j, by omega⟩).mp hs1) (by dsimp; omega)
      · exact absurd ((hn.hstarY ⟨j, by omega⟩).mp hs2) (by dsimp; omega)
    · have hC1 := hn.hfc0.2 (delta₀ + j) (by omega) j (by omega) (by omega)
      rcases (hbCm.1 (delta₀ + j) (by omega) (j + t₀) (by omega) (by omega)).2.2 with hEq | ⟨hs1, _⟩ | ⟨_, hs2⟩
      · rw [← hC1]; exact hEq
      · exact absurd ((hn.hstarX ⟨delta₀ + j, by omega⟩).mp hs1) (by dsimp; omega)
      · exact absurd ((hn.hstarY ⟨j + t₀, by omega⟩).mp hs2) (by dsimp; omega)
  have hY_up : ∀ (q x : Nat) (hxq : x + q * t₀ < mX - delta₀),
      (∀ m : Nat, m ≤ q → x + m * t₀ ≠ dstar) →
      Y ⟨x, by omega⟩ = Y ⟨x + q * t₀, by omega⟩ := by
    intro q
    induction q with
    | zero =>
      intro x hxq _
      exact congrArg Y (Fin.ext (by dsimp; omega))
    | succ q ih =>
      intro x hxq hns
      have hxq1 : x + q * t₀ < mX - delta₀ := by
        have : (q + 1) * t₀ = q * t₀ + t₀ := Nat.succ_mul q t₀
        omega
      have hstep1 := ih x hxq1 (fun m hm => hns m (by omega))
      have hsucc : x + (q + 1) * t₀ = (x + q * t₀) + t₀ := by rw [Nat.succ_mul]; omega
      have hstep2 := hYper (x + q * t₀) (by omega) (hns q (by omega)) (by rw [← hsucc]; exact hns (q + 1) (by omega))
      have hidx : (⟨x + q * t₀ + t₀, by omega⟩ : Fin mY) = ⟨x + (q + 1) * t₀, by omega⟩ :=
        Fin.ext (by dsimp; exact hsucc.symm)
      rw [hidx] at hstep2
      exact hstep1.trans hstep2
  have hY_div_c0 : ∀ (x : Nat) (hx : x < mX - delta₀), x ≠ dstar →
      (dstar ≤ x ∧ (x - dstar) % t₀ = 0) ∨ (x < dstar ∧ (dstar - x) % t₀ = 0) →
      Y ⟨x, by omega⟩ = .col s₀ := by
    intro x hx hne hdiv
    rcases hdiv with ⟨hle, hmod⟩ | ⟨hlt, hmod⟩
    · have hlt_x : dstar < x := by omega
      have hdvd : t₀ ∣ x - dstar := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        apply Classical.byContradiction
        intro hltq
        have : q = 0 := by omega
        subst this; omega
      have hxq : dstar + t₀ + (q - 1) * t₀ = x := by
        have h1 : (q - 1 + 1) * t₀ = (q - 1) * t₀ + t₀ := Nat.succ_mul (q - 1) t₀
        have h2 : q = q - 1 + 1 := by omega
        have h3 : t₀ * q = (q - 1) * t₀ + t₀ := by rw [Nat.mul_comm, h2]; exact h1
        omega
      have hup := hY_up (q - 1) (dstar + t₀) (by omega) (fun m hm => by omega)
      have hidx : (⟨dstar + t₀ + (q - 1) * t₀, by omega⟩ : Fin mY) = ⟨x, by omega⟩ :=
        Fin.ext (by dsimp; exact hxq)
      rw [hidx] at hup
      rw [← hup]; exact vcore_at_plus_of_short hn ht01 ht0d hs0
    · have hdvd : t₀ ∣ dstar - x := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        apply Classical.byContradiction
        intro hltq
        have : q = 0 := by omega
        subst this; omega
      have hxq : x + (q - 1) * t₀ = dstar - t₀ := by
        have h1 : (q - 1 + 1) * t₀ = (q - 1) * t₀ + t₀ := Nat.succ_mul (q - 1) t₀
        have h2 : q = q - 1 + 1 := by omega
        have h3 : t₀ * q = (q - 1) * t₀ + t₀ := by rw [Nat.mul_comm, h2]; exact h1
        omega
      have hxq1 : x + (q - 1) * t₀ < mX - delta₀ := by omega
      have hns : ∀ (m : Nat), m ≤ q - 1 → x + m * t₀ ≠ dstar := by
        intro m hm
        have := Nat.mul_le_mul_right t₀ hm
        omega
      have hup := hY_up (q - 1) x hxq1 hns
      have hidx : (⟨x + (q - 1) * t₀, by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
        Fin.ext (by dsimp; exact hxq)
      rw [hidx, vcore_at_minus_of_short hn ht01 ht0d hs0] at hup
      exact hup
  have hY_res : ∀ (x m : Nat) (hx : x < mX - delta₀) (hm1 : 1 ≤ m) (hmt : m < t₀),
      (dstar ≤ x ∧ (x - dstar) % t₀ = m) ∨ (x < dstar ∧ (dstar - x) % t₀ = t₀ - m) →
      Y ⟨x, by omega⟩ = Y ⟨dstar + m, by omega⟩ := by
    intro x m hx hm1 hmt hres
    rcases hres with ⟨hle, hmod⟩ | ⟨hlt, hmod⟩
    · have hdm := Nat.div_add_mod (x - dstar) t₀
      let q := (x - dstar) / t₀
      have hxq : dstar + m + q * t₀ = x := by
        dsimp [q] at hdm ⊢
        rw [Nat.mul_comm]
        omega
      have hup := hY_up q (dstar + m) (by omega) (fun k hk => by omega)
      have hidx : (⟨dstar + m + q * t₀, by omega⟩ : Fin mY) = ⟨x, by omega⟩ :=
        Fin.ext (by dsimp; exact hxq)
      rw [hidx] at hup; exact hup.symm
    · have hdm := Nat.div_add_mod (dstar - x) t₀
      let q := (dstar - x) / t₀
      have hxq : x + (q + 1) * t₀ = dstar + m := by
        rw [Nat.succ_mul, Nat.mul_comm q t₀]
        dsimp [q] at hdm ⊢
        omega
      have hns : ∀ k : Nat, k ≤ q + 1 → x + k * t₀ ≠ dstar := by
        intro k hk heq
        have hdvd : t₀ ∣ dstar - x := ⟨k, by rw [Nat.mul_comm]; omega⟩
        have hz := Nat.mod_eq_zero_of_dvd hdvd
        omega
      have hup := hY_up (q + 1) x (by omega) hns
      have hidx : (⟨x + (q + 1) * t₀, by omega⟩ : Fin mY) = ⟨dstar + m, by omega⟩ :=
        Fin.ext (by dsimp; exact hxq)
      rw [hidx] at hup; exact hup
  let i₁ := dstar + delta₀ - t₁
  let d := i₁ + p₀ - delta₀ - dstar
  have hd1 : 1 ≤ d := by omega
  have hdd_lt : dstar + d < mX - delta₀ := by omega
  have hYd : Y ⟨dstar + d, by omega⟩ = .col a := by
    have h1 := hfm0 i₁ (by omega)
    have h2 := hn.hfc0.2 (i₁ + p₀) (by omega) (dstar + d) (by omega) (by omega)
    rw [onXL_at hn ha] at h1
    rw [← h2]; exact h1.symm
  by_cases hdz : d % t₀ = 0
  · have hc0 := hY_div_c0 (dstar + d) hdd_lt (by omega)
      (Or.inl ⟨by omega, by simp only [Nat.add_sub_cancel_left]; exact hdz⟩)
    rw [hYd] at hc0
    exact hne_a (sym_col_inj_r hc0)
  · let rem := d % t₀
    have hrem1 : 1 ≤ rem := by omega
    have hremt : rem < t₀ := Nat.mod_lt d (by omega)
    have hYrem : Y ⟨dstar + rem, by omega⟩ = .col a := by
      have h := hY_res (dstar + d) rem hdd_lt hrem1 hremt
        (Or.inl ⟨by omega, by simp only [Nat.add_sub_cancel_left]; rfl⟩)
      rw [hYd] at h; exact h.symm
    have hstep_m : ∀ (m : Nat) (hm1 : 1 ≤ m) (hmt : m < t₀),
        ((m + rem) % t₀ = 0 → Y ⟨dstar + m, by have := hmY; have := ht0d; omega⟩ = .col s₀) ∧
        ((m + rem) % t₀ ≠ 0 → Y ⟨dstar + m, by have := hmY; have := ht0d; omega⟩ =
          Y ⟨dstar + (m + rem) % t₀, by have := hmY; have := ht0d; have := Nat.mod_lt (m + rem) (by omega : 0 < t₀); omega⟩) := by
      intro m hm1 hmt
      have h_tgt_lt : (if m ≤ dstar - i₁ then dstar + d + m else dstar + d + m - t₀) < mX - delta₀ := by
        by_cases hle : m ≤ dstar - i₁
        · simp only [hle, ↓reduceIte]; omega
        · simp only [hle, ↓reduceIte]; omega
      have h_tgt_ltY : (if m ≤ dstar - i₁ then dstar + d + m else dstar + d + m - t₀) < mY := by omega
      have hXr_eq : Y ⟨dstar + m, by omega⟩ =
          Y ⟨(if m ≤ dstar - i₁ then dstar + d + m else dstar + d + m - t₀), h_tgt_ltY⟩ := by
        by_cases hle : m ≤ dstar - i₁
        · simp only [hle, ↓reduceIte]
          have h1 := onXL_shift_pos hn ha hm1 (by omega : m ≤ dstar)
          have hidx : (⟨dstar + delta₀ - t₁ + m, by omega⟩ : Fin mX) = ⟨i₁ + m, by omega⟩ := Fin.ext rfl
          rw [hidx] at h1
          have h2 := hfm0 (i₁ + m) (by omega)
          have h3 := hn.hfc0.2 (i₁ + m + p₀) (by omega) (dstar + d + m) (by omega) (by omega)
          rw [← h1, h2, h3]
        · simp only [hle, ↓reduceIte]
          have hj1 : 1 ≤ t₀ - m := by omega
          have hjd : t₀ - m ≤ dstar := by omega
          have htl : t₁ + (t₀ - m) ≤ dstar + delta₀ := by omega
          have h1 := onXL_shift_neg hn ha hj1 hjd htl
          have hidx : (⟨dstar + delta₀ - t₁ - (t₀ - m), by omega⟩ : Fin mX) = ⟨i₁ + m - t₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          have h2 := hfm0 (i₁ + m - t₀) (by omega)
          have h3 := hn.hfc0.2 (i₁ + m - t₀ + p₀) (by omega) (dstar + d + m - t₀) (by omega) (by omega)
          have hres := hY_res (dstar - (t₀ - m)) m (by omega) hm1 hmt (Or.inr ⟨by omega, by
            have : dstar - (dstar - (t₀ - m)) = t₀ - m := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)⟩)
          rw [← hres, ← h1, h2, h3]
      have hmod_dm : (d + m) % t₀ = (m + rem) % t₀ := by
        calc (d + m) % t₀ = (d % t₀ + m % t₀) % t₀ := Nat.add_mod d m t₀
          _ = (rem + m % t₀) % t₀ := rfl
          _ = (m % t₀ + rem % t₀) % t₀ := by rw [Nat.add_comm rem (m % t₀), Nat.mod_eq_of_lt hremt]
          _ = (m + rem) % t₀ := (Nat.add_mod m rem t₀).symm
      refine ⟨fun hmz => ?_, fun hmnz => ?_⟩
      · rw [hXr_eq]
        by_cases hle : m ≤ dstar - i₁
        · simp only [hle, ↓reduceIte]
          exact hY_div_c0 (dstar + d + m) (by omega) (by omega) (Or.inl ⟨by omega, by
            have heq : dstar + d + m - dstar = d + m := by omega
            rw [heq, hmod_dm]; exact hmz⟩)
        · simp only [hle, ↓reduceIte]
          exact hY_div_c0 (dstar + d + m - t₀) (by omega) (by omega) (Or.inl ⟨by omega, by
            have heq : dstar + d + m - t₀ - dstar = d + m - t₀ := by omega
            have hge : t₀ ≤ d + m := by omega
            have hdvd : t₀ ∣ d + m := Nat.dvd_of_mod_eq_zero (by rw [hmod_dm]; exact hmz)
            have hdvd2 : t₀ ∣ d + m - t₀ := Nat.dvd_sub hdvd (Nat.dvd_refl t₀)
            rw [heq]; exact Nat.mod_eq_zero_of_dvd hdvd2⟩)
      · rw [hXr_eq]
        have hltm : 1 ≤ (m + rem) % t₀ := by omega
        have hltt : (m + rem) % t₀ < t₀ := Nat.mod_lt (m + rem) (by omega)
        by_cases hle : m ≤ dstar - i₁
        · simp only [hle, ↓reduceIte]
          exact hY_res (dstar + d + m) ((m + rem) % t₀) (by omega) hltm hltt (Or.inl ⟨by omega, by
            have heq : dstar + d + m - dstar = d + m := by omega
            rw [heq, hmod_dm]⟩)
        · simp only [hle, ↓reduceIte]
          exact hY_res (dstar + d + m - t₀) ((m + rem) % t₀) (by omega) hltm hltt (Or.inl ⟨by omega, by
            have heq : dstar + d + m - t₀ - dstar = d + m - t₀ := by omega
            have hge : t₀ ≤ d + m := by omega
            have hsub : (d + m - t₀) % t₀ = (d + m) % t₀ := by
              have := Nat.add_mod (d + m - t₀) t₀ t₀
              have heq2 : d + m - t₀ + t₀ = d + m := by omega
              rw [heq2, Nat.mod_self, Nat.add_zero, Nat.mod_mod] at this
              exact this.symm
            rw [heq, hsub, hmod_dm]⟩)
    have hex : ∃ k : Nat, 0 < k ∧ t₀ ∣ k * rem := ⟨t₀, by omega, ⟨rem, rfl⟩⟩
    rcases exists_min_nat hex with ⟨k, ⟨hk0, hkdvd⟩, hkmin⟩
    have hk2 : 2 ≤ k := by
      apply Classical.byContradiction
      intro hlt
      have hk1 : k = 1 := by omega
      subst hk1; rw [Nat.one_mul] at hkdvd
      have hle := Nat.le_of_dvd (by omega) hkdvd; omega
    have hwalk : ∀ m : Nat, 1 ≤ m → m ≤ k - 1 →
        Y ⟨dstar + (m * rem) % t₀, by have := Nat.mod_lt (m * rem) (by omega : 0 < t₀); omega⟩ = .col a := by
      intro m hm1 hmk
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have hmod : (1 * rem) % t₀ = rem := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hremt
          have hidx : (⟨dstar + (1 * rem) % t₀, by have := Nat.mod_lt (1 * rem) (by omega : 0 < t₀); omega⟩ : Fin mY) =
              ⟨dstar + rem, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hYrem
        · have hm1' : 1 ≤ m := by omega
          have ihm := ih hm1' (by omega)
          have hndvd : ¬ (t₀ ∣ m * rem) := fun h => by have := hkmin m ⟨hm1', h⟩; omega
          have hr_pos : 1 ≤ (m * rem) % t₀ := by
            apply Classical.byContradiction
            intro h0
            exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
          have hr_lt : (m * rem) % t₀ < t₀ := Nat.mod_lt (m * rem) (by omega)
          have hndvd2 : ¬ (t₀ ∣ (m + 1) * rem) := fun h => by have := hkmin (m + 1) ⟨by omega, h⟩; omega
          have hm_add : ((m + 1) * rem) % t₀ = (((m * rem) % t₀) + rem) % t₀ := by
            calc ((m + 1) * rem) % t₀ = (m * rem + rem) % t₀ := by rw [Nat.succ_mul]
              _ = ((m * rem) % t₀ + rem % t₀) % t₀ := Nat.add_mod (m * rem) rem t₀
              _ = (((m * rem) % t₀) + rem) % t₀ := by rw [Nat.mod_eq_of_lt hremt]
          have hne0 : (((m * rem) % t₀) + rem) % t₀ ≠ 0 := by
            intro hz
            rw [← hm_add] at hz
            exact hndvd2 (Nat.dvd_of_mod_eq_zero hz)
          have hstep := (hstep_m ((m * rem) % t₀) hr_pos hr_lt).2 hne0
          have hidx : (⟨dstar + ((m + 1) * rem) % t₀, by have := Nat.mod_lt ((m + 1) * rem) (by omega : 0 < t₀); omega⟩ : Fin mY) =
              ⟨dstar + (((m * rem) % t₀) + rem) % t₀, by have := Nat.mod_lt (((m * rem) % t₀) + rem) (by omega : 0 < t₀); omega⟩ :=
            Fin.ext (by dsimp; rw [hm_add])
          rw [hidx, ← hstep]; exact ihm
    have hlast := hwalk (k - 1) (by omega) (by omega)
    have hndvd : ¬ (t₀ ∣ (k - 1) * rem) := fun h => by have := hkmin (k - 1) ⟨by omega, h⟩; omega
    have hr_pos : 1 ≤ ((k - 1) * rem) % t₀ := by
      apply Classical.byContradiction
      intro h0; exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hr_lt : ((k - 1) * rem) % t₀ < t₀ := Nat.mod_lt ((k - 1) * rem) (by omega)
    have hz_last : (((k - 1) * rem) % t₀ + rem) % t₀ = 0 := by
      have hk_eq : k * rem = (k - 1) * rem + rem := by
        have h1 : (k - 1 + 1) * rem = (k - 1) * rem + rem := Nat.succ_mul (k - 1) rem
        have h2 : k = k - 1 + 1 := by omega
        calc k * rem = (k - 1 + 1) * rem := congrArg (· * rem) h2
          _ = (k - 1) * rem + rem := h1
      have hmod0 : ((k - 1) * rem + rem) % t₀ = 0 := by rw [← hk_eq]; exact Nat.mod_eq_zero_of_dvd hkdvd
      calc (((k - 1) * rem) % t₀ + rem) % t₀
          = (((k - 1) * rem) % t₀ + rem % t₀) % t₀ := by rw [Nat.mod_eq_of_lt hremt]
        _ = ((k - 1) * rem + rem) % t₀ := (Nat.add_mod ((k - 1) * rem) rem t₀).symm
        _ = 0 := hmod0
    have hc0 := (hstep_m (((k - 1) * rem) % t₀) hr_pos hr_lt).1 hz_last
    rw [hlast] at hc0
    exact hne_a (sym_col_inj_r hc0)

private theorem rect_caseA1a_short_c0_false {mX mY q dstar delta₀ p₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ c₀ t₀) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hbd := rect_caseA1_bounds hn hp0_pos hp0_lt hfm0
  have hreach := rect_caseA1a_reach2 hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
  let InA (c : Fin q) : Prop :=
    (∃ t : Nat, OnXL X Y dstar delta₀ c t ∧ dstar + delta₀ - t ≤ dstar) ∨
    (∃ t : Nat, OnR X Y dstar delta₀ c t ∧ dstar + delta₀ + t < mX - 1 - dstar ∧
      p₀ ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t ≤ p₀ + dstar)
  let InB (c : Fin q) : Prop :=
    (∃ t : Nat, OnXL X Y dstar delta₀ c t ∧ dstar < dstar + delta₀ - t ∧
      mX - 1 - dstar ≤ dstar + delta₀ - t + p₀ ∧ dstar + delta₀ - t + p₀ ≤ mX - 1) ∨
    (∃ t : Nat, OnR X Y dstar delta₀ c t ∧
      mX - 1 - dstar ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t < mX)
  let InR3 (c : Fin q) : Prop :=
    ∃ t : Nat, OnYR X Y dstar delta₀ c t ∧
      mY - 1 - dstar ≤ dstar + t ∧ dstar + t ≤ mY - 1 ∧ mX ≤ dstar + delta₀ + t
  have hclass : ∀ {c : Fin q}, (c = c₁ ∨ c = c₂ ∨ c = c₃) → InA c ∨ InB c ∨ InR3 c := by
    intro c hc
    have hbc : Blocks2 X Y c := by
      rcases hc with rfl | rfl | rfl
      · exact hn.hb1
      · exact hn.hb2
      · exact hn.hb3
    have hne0 : c ≠ c₀ := by
      rcases hc with rfl | rfl | rfl
      · exact hn.h01.symm
      · exact hn.h02.symm
      · exact hn.h03.symm
    have hmem : ∀ u, pairAt X Y u = .col c →
        Reach2 X Y dstar u := fun u hu => hn.hreach u (by
      rw [hu]; rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl)))
    rcases rect_disp_classify hn hbc with
        ⟨t', ht'1, ht'd, hdisp'⟩ | ⟨t₁, hXL⟩ | ⟨t₂, hXR⟩ | ⟨t₂, hYR⟩
    · exact absurd (rect_short_disp_at_most_one hn ht'1 ht'd ht01 ht0d hdisp' hs0) hne0
    · have ht1 := hXL.1; have htL := hXL.2.1
      have hslot := hreach (.inl ⟨dstar + delta₀ - t₁, by omega⟩) (hmem _ (onXL_at hn hXL))
      dsimp [A1aSlot] at hslot
      rcases hslot with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact Or.inl (Or.inl ⟨t₁, hXL, h1⟩)
      · omega
      · omega
      · omega
      · omega
      · by_cases hi1 : dstar + delta₀ - t₁ ≤ dstar
        · exact Or.inl (Or.inl ⟨t₁, hXL, hi1⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨t₁, hXL, by omega, h6.1, h6.2⟩))
      · by_cases hi1 : dstar + delta₀ - t₁ ≤ dstar
        · exact Or.inl (Or.inl ⟨t₁, hXL, hi1⟩)
        · exact False.elim (short_xl_tail_gt_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d hXL
            (by omega) ⟨h7.2.1, h7.2.2⟩ hne0)
    · have ht1 := hXR.1; have htR := hXR.2.1
      have hslot := hreach (.inl ⟨dstar + delta₀ + t₂, by omega⟩) (hmem _ (onXR_at hn hXR))
      dsimp [A1aSlot] at hslot
      rcases hslot with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · omega
      · exact Or.inr (Or.inl (Or.inr ⟨t₂, Or.inl hXR, h2, by omega⟩))
      · omega
      · exact False.elim (short_forbids_onXR_le_mY hn ht01 ht0d hs0 hXR hne0 (by omega))
      · by_cases hi2 : dstar + delta₀ + t₂ < mX - 1 - dstar
        · exact Or.inl (Or.inr ⟨t₂, Or.inl hXR, hi2, h5.1, h5.2⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨t₂, Or.inl hXR, by omega, by omega⟩))
      · omega
      · omega
    · have ht1 := hYR.1; have htR := hYR.2.1
      have hslot := hreach (.inr ⟨dstar + t₂, by omega⟩) (hmem _ (onYR_at hn hYR))
      dsimp [A1aSlot] at hslot
      rcases hslot with h1 | h2 | h3 | h4 | h5
      · omega
      · by_cases hi2 : dstar + delta₀ + t₂ < mX
        · exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYR hne0 (by omega))
        · exact Or.inr (Or.inr ⟨t₂, hYR, h2, by omega, by omega⟩)
      · exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYR hne0 (by omega))
      · exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYR hne0 (by omega))
      · omega
  have hno_R3 : ∀ {a b : Fin q}, a ≠ b →
      (a = c₁ ∨ a = c₂ ∨ a = c₃) → (b = c₁ ∨ b = c₂ ∨ b = c₃) → InR3 a → False := by
    intro a b hab ha hc_b ⟨ta, hYRa, hta_lo, hta_hi, hta_mX⟩
    have hna : a ≠ c₀ := by
      rcases ha with rfl | rfl | rfl; exact hn.h01.symm; exact hn.h02.symm; exact hn.h03.symm
    have hnb : b ≠ c₀ := by
      rcases hc_b with rfl | rfl | rfl; exact hn.h01.symm; exact hn.h02.symm; exact hn.h03.symm
    have hmX_lt : mX < delta₀ + mY := by have := hYRa.2.1; omega
    rcases hclass hc_b with hA | hB | hR3
    · rcases hA with ⟨tb, hXLb, htb_le⟩ | ⟨tb, hRb, htb_lt, htb_lo, htb_hi⟩
      · exact short_xl1_lt_mX_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d hXLb htb_le hmX_lt hnb
      · rcases hRb with hXRb | hYRb
        · exact rect_short_forbids_both_right hn ht01 ht0d hs0 hXRb hnb hYRa hna
        · exact short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYRb hnb (by omega)
    · rcases hB with ⟨tb, hXLb, htb_gt, htb_lo, htb_hi⟩ | ⟨tb, hRb, htb_lo, htb_hi⟩
      · exact short_xl_tail_gt_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d hXLb htb_gt ⟨by omega, by omega⟩ hnb
      · rcases hRb with hXRb | hYRb
        · exact rect_short_forbids_both_right hn ht01 ht0d hs0 hXRb hnb hYRa hna
        · exact short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYRb hnb (by omega)
    · rcases hR3 with ⟨tb, hYRb, htb_lo, htb_hi, _⟩
      exact rect_short_forbids_2YR hn ht01 ht0d hs0 hYRa hYRb hna hnb hab ⟨by omega, by omega⟩
  have hAB : ∀ {c : Fin q}, (c = c₁ ∨ c = c₂ ∨ c = c₃) → InA c ∨ InB c := by
    intro c hc
    rcases hclass hc with hA | hB | hR3
    · exact Or.inl hA
    · exact Or.inr hB
    · exfalso
      rcases hc with rfl | rfl | rfl
      · exact hno_R3 hn.h12 (Or.inl rfl) (Or.inr (Or.inl rfl)) hR3
      · exact hno_R3 hn.h12.symm (Or.inr (Or.inl rfl)) (Or.inl rfl) hR3
      · exact hno_R3 hn.h13.symm (Or.inr (Or.inr rfl)) (Or.inl rfl) hR3
  have hA_uni : ∀ {a b : Fin q}, a ≠ b → a ≠ c₀ → b ≠ c₀ → InA a → InA b → False := by
    intro a b hab hna hnb hAa hAb
    rcases hAa with ⟨ta, hXLa, hta_le⟩ | ⟨ta, hRa, hta_lt, hta_lo, hta_hi⟩ <;>
    rcases hAb with ⟨tb, hXLb, htb_le⟩ | ⟨tb, hRb, htb_lt, htb_lo, htb_hi⟩
    · have := hXLa.2.1; have := hXLb.2.1
      exact rect_short_forbids_2XL hn ht01 ht0d hs0 hXLa hXLb hna hnb hab ⟨by omega, by omega⟩
    · exact short_xl1_r2_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d hXLa hta_le hRb htb_lt
        ⟨by omega, by omega⟩ hna hnb hab
    · exact short_xl1_r2_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d hXLb htb_le hRa hta_lt
        ⟨by omega, by omega⟩ hnb hna hab.symm
    · have hXRa : OnXR X Y dstar delta₀ a ta := by
        rcases hRa with h | h; exact h; exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 h hna (by omega))
      have hXRb : OnXR X Y dstar delta₀ b tb := by
        rcases hRb with h | h; exact h; exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 h hnb (by omega))
      exact rect_short_forbids_2XR hn ht01 ht0d hs0 hXRa hXRb hna hnb hab ⟨by omega, by omega⟩
  have hB_uni : ∀ {a b : Fin q}, a ≠ b → a ≠ c₀ → b ≠ c₀ → InB a → InB b → False := by
    intro a b hab hna hnb hBa hBb
    rcases hBa with ⟨ta, hXLa, hta_gt, hta_lo, hta_hi⟩ | ⟨ta, hRa, hta_lo, hta_hi⟩ <;>
    rcases hBb with ⟨tb, hXLb, htb_gt, htb_lo, htb_hi⟩ | ⟨tb, hRb, htb_lo, htb_hi⟩
    · exact rect_short_forbids_2XL hn ht01 ht0d hs0 hXLa hXLb hna hnb hab ⟨by omega, by omega⟩
    · exact short_xl2_r1_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d hXLa hta_gt ⟨hta_lo, hta_hi⟩ hRb
        ⟨by omega, by omega⟩ hna hnb hab
    · exact short_xl2_r1_false hn hp0_pos hp0_lt hfm0 hs0 ht01 ht0d hXLb htb_gt ⟨htb_lo, htb_hi⟩ hRa
        ⟨by omega, by omega⟩ hnb hna hab.symm
    · have hXRa : OnXR X Y dstar delta₀ a ta := by
        rcases hRa with h | h; exact h; exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 h hna (by omega))
      have hXRb : OnXR X Y dstar delta₀ b tb := by
        rcases hRb with h | h; exact h; exact False.elim (short_forbids_onYR_le_mX hn ht01 ht0d hs0 h hnb (by omega))
      exact rect_short_forbids_2XR hn ht01 ht0d hs0 hXRa hXRb hna hnb hab ⟨by omega, by omega⟩
  rcases hAB (Or.inl rfl) with h1A | h1B <;>
  rcases hAB (Or.inr (Or.inl rfl)) with h2A | h2B <;>
  rcases hAB (Or.inr (Or.inr rfl)) with h3A | h3B
  · exact hA_uni hn.h12 hn.h01.symm hn.h02.symm h1A h2A
  · exact hA_uni hn.h12 hn.h01.symm hn.h02.symm h1A h2A
  · exact hA_uni hn.h13 hn.h01.symm hn.h03.symm h1A h3A
  · exact hB_uni hn.h23 hn.h02.symm hn.h03.symm h2B h3B
  · exact hA_uni hn.h23 hn.h02.symm hn.h03.symm h2A h3A
  · exact hB_uni hn.h13 hn.h01.symm hn.h03.symm h1B h3B
  · exact hB_uni hn.h12 hn.h01.symm hn.h02.symm h1B h2B
  · exact hB_uni hn.h12 hn.h01.symm hn.h02.symm h1B h2B

private theorem rect_caseA1a_short_false {mX mY q dstar delta₀ p₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hs0_col : s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀) : False := by
  rcases hs0_col with rfl | rfl | rfl | rfl
  · exact rect_caseA1a_short_c0_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 ht01 ht0d hs0
  · exact rect_caseA1a_short_c0_false
      (rect11Norm_mk_perm hn (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        hn.h01.symm hn.h12 hn.h13 hn.h02 hn.h03 hn.h23)
      hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 ht01 ht0d hs0
  · exact rect_caseA1a_short_c0_false
      (rect11Norm_mk_perm hn (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
        hn.h02.symm hn.h12.symm hn.h23 hn.h01 hn.h03 hn.h13)
      hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 ht01 ht0d hs0
  · exact rect_caseA1a_short_c0_false
      (rect11Norm_mk_perm hn (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        hn.h03.symm hn.h13.symm hn.h23.symm hn.h01 hn.h02 hn.h12)
      hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 ht01 ht0d hs0

private theorem vcore_22_ll_same_a {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (h1 : VcoreLeftTwoClose Y dstar a b d₁)
    (h2 : VcoreLeftTwoClose Y dstar a c d₂)
    (hne : d₁ ≠ d₂) (hab : a ≠ b) (hac : a ≠ c) : False := by
  have hmY := h1.hmY
  have hd1p := h1.hd_pos; have hd2p := h2.hd_pos
  have hd1l := h1.hd_le; have hd2l := h2.hd_le
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hs := h1.hstep d₂ hlt hd2l
    have hm := h2.hmir (d₂ - d₁) (by omega) (by omega)
    have hidx : (⟨dstar - (d₂ - (d₂ - d₁)), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + d₂ - d₁, by omega⟩ : Fin mY) = ⟨dstar + (d₂ - d₁), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, h1.hb] at hm
    rw [h2.ha, hidx2, hm] at hs
    exact hab (sym_col_inj_r hs)
  · have hs := h2.hstep d₁ hgt hd1l
    have hm := h1.hmir (d₁ - d₂) (by omega) (by omega)
    have hidx : (⟨dstar - (d₁ - (d₁ - d₂)), by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + d₁ - d₂, by omega⟩ : Fin mY) = ⟨dstar + (d₁ - d₂), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, h2.hb] at hm
    rw [h1.ha, hidx2, hm] at hs
    exact hac (sym_col_inj_r hs)

private theorem vcore_22_rr_same_a {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (h1 : VcoreRightTwoClose Y dstar a b d₁)
    (h2 : VcoreRightTwoClose Y dstar a c d₂)
    (hne : d₁ ≠ d₂) (hab : a ≠ b) (hac : a ≠ c) : False := by
  have hmY := h1.hmY
  have hd1p := h1.hd_pos; have hd2p := h2.hd_pos
  have hd1l := h1.hd_le; have hd2l := h2.hd_le
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm := h2.hmir d₁ hd1p hlt
    have hp := h1.hper (dstar - d₂) (by omega)
    have hidx : (⟨dstar - d₂ + d₁, by omega⟩ : Fin mY) = ⟨dstar - (d₂ - d₁), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h2.ha, hidx, ← hm, h1.hb] at hp
    exact hab (sym_col_inj_r hp)
  · have hm := h1.hmir d₂ hd2p hgt
    have hp := h2.hper (dstar - d₁) (by omega)
    have hidx : (⟨dstar - d₁ + d₂, by omega⟩ : Fin mY) = ⟨dstar - (d₁ - d₂), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1.ha, hidx, ← hm, h2.hb] at hp
    exact hac (sym_col_inj_r hp)

private def FullOnR {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  OnXR X Y dstar delta₀ c t ∨ (OnYR X Y dstar delta₀ c t ∧ t + dstar ≤ mY - 1 - dstar)

private theorem fullOnR_to_onR {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (h : FullOnR X Y dstar delta₀ c t) : OnR X Y dstar delta₀ c t :=
  h.elim Or.inl (fun hY => Or.inr hY.1)

private theorem fullOnR_shift_pos_X {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : FullOnR X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar)
    (hbd : dstar + delta₀ + t + j < mX) :
    X ⟨dstar + delta₀ + t + j, hbd⟩ = Y ⟨dstar + j, by have := hn.hmY; omega⟩ := by
  have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with hXR | ⟨hYR, htd⟩
  · exact onXR_shift_pos_Y hn hXR hj1 hjd hbd
  · have htj : dstar + t + j < mY := by omega
    have h1 := onYR_shift_pos hn hYR hj1 hjd htj
    have hC := hn.hfc0.2 (dstar + delta₀ + t + j) hbd (dstar + t + j) htj (by omega)
    rw [hC]; exact h1

private theorem onR_shift_pos_X_of_bd {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnR X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar)
    (hbd : dstar + delta₀ + t + j < mX)
    (hsafe : OnXR X Y dstar delta₀ c t ∨ dstar + t + j < mY) :
    X ⟨dstar + delta₀ + t + j, hbd⟩ = Y ⟨dstar + j, by have := hn.hmY; omega⟩ := by
  have hdelta_le := hn.hdelta_le
  rcases h with hXR | hYR
  · exact onXR_shift_pos_Y hn hXR hj1 hjd hbd
  · rcases hsafe with hXR | htj
    · exact onXR_shift_pos_Y hn hXR hj1 hjd hbd
    · have h1 := onYR_shift_pos hn hYR hj1 hjd htj
      have hC := hn.hfc0.2 (dstar + delta₀ + t + j) hbd (dstar + t + j) htj (by omega)
      rw [hC]; exact h1

private theorem fullOnR_two_close_X {mX mY q dstar delta₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : FullOnR X Y dstar delta₀ a ta) (hb : FullOnR X Y dstar delta₀ b tb)
    (haX : ta ≤ mX - 1 - (dstar + delta₀)) (hbX : tb ≤ mX - 1 - (dstar + delta₀))
    (hlt : ta < tb) (hclose : tb - ta ≤ dstar) :
    VcoreRightTwoClose Y dstar a b (tb - ta) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  by_cases hle : mX - 1 - (dstar + delta₀) ≤ mY - 1 - dstar
  · have ha' : OnXR X Y dstar delta₀ a ta :=
      ha.elim id (fun h => onYR_to_onXR_of_le hn h.1 hle haX)
    have hb' : OnXR X Y dstar delta₀ b tb :=
      hb.elim id (fun h => onYR_to_onXR_of_le hn h.1 hle hbX)
    exact onXR_two_close hn ha' hb' hlt hclose
  · have hle' : mY - 1 - dstar ≤ mX - 1 - (dstar + delta₀) := by omega
    by_cases htbY : tb ≤ mY - 1 - dstar
    · have ha' : OnYR X Y dstar delta₀ a ta :=
        ha.elim (fun h => onXR_to_onYR_of_le hn h hle' (by omega)) (fun h => h.1)
      have hb' : OnYR X Y dstar delta₀ b tb :=
        hb.elim (fun h => onXR_to_onYR_of_le hn h hle' htbY) (fun h => h.1)
      exact onYR_two_close hn ha' hb' hlt hclose
    · rcases ha with hXa | ⟨_, hta⟩
      · rcases hb with hXb | ⟨_, htb⟩
        · exact onXR_two_close hn hXa hXb hlt hclose
        · omega
      · omega

private theorem cp_r_two_close {mX mY q dstar delta₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnYR X Y dstar delta₀ a ta ∨
      (OnXR X Y dstar delta₀ a ta ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + ta ∧ dstar + delta₀ + ta < mX)))
    (hb : OnYR X Y dstar delta₀ b tb ∨
      (OnXR X Y dstar delta₀ b tb ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + tb ∧ dstar + delta₀ + tb < mX)))
    (haY : ta ≤ mY - 1 - dstar) (hbY : tb ≤ mY - 1 - dstar)
    (hlt : ta < tb) (hclose : tb - ta ≤ dstar) :
    VcoreRightTwoClose Y dstar a b (tb - ta) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases ha with hYa | ⟨hXa, ha_nR1⟩ <;> rcases hb with hYb | ⟨hXb, hb_nR1⟩
  · exact onYR_two_close hn hYa hYb hlt hclose
  · have htbX := hXb.2.1
    by_cases hle : mX - 1 - (dstar + delta₀) ≤ mY - 1 - dstar
    · exact onXR_two_close hn (onYR_to_onXR_of_le hn hYa hle (by omega)) hXb hlt hclose
    · exact onYR_two_close hn hYa (onXR_to_onYR_of_le hn hXb (by omega) hbY) hlt hclose
  · have htaX := hXa.2.1
    have htb_bd : tb ≤ mX - 1 - (dstar + delta₀) := by omega
    by_cases hle : mX - 1 - (dstar + delta₀) ≤ mY - 1 - dstar
    · exact onXR_two_close hn hXa (onYR_to_onXR_of_le hn hYb hle htb_bd) hlt hclose
    · exact onYR_two_close hn (onXR_to_onYR_of_le hn hXa (by omega) haY) hYb hlt hclose
  · exact onXR_two_close hn hXa hXb hlt hclose

private theorem xl1_r2_vcore_lt {mX mY q dstar delta₀ p₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : OnXL X Y dstar delta₀ a ta) (ha_le : dstar + delta₀ - ta ≤ dstar)
    (hb : FullOnR X Y dstar delta₀ b tb) (hb_lt : dstar + delta₀ + tb < mX - 1 - dstar)
    (hb_lo : p₀ ≤ dstar + delta₀ + tb) (hb_hi : dstar + delta₀ + tb ≤ p₀ + dstar)
    (hlt : dstar + delta₀ - ta < dstar + delta₀ + tb - p₀) :
    VcoreLeftTwoClose Y dstar b a ((dstar + delta₀ + tb - p₀) - (dstar + delta₀ - ta)) := by
  have hds1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have hta1 := ha.1; have htaL := ha.2.1
  have hbR := fullOnR_to_onR hb
  have htb1 := onR_pos hbR
  let i₁ := dstar + delta₀ - ta
  let i₂ := dstar + delta₀ + tb
  let k₂ := i₂ - p₀
  let d := k₂ - i₁
  have hXk2 : X ⟨k₂, by omega⟩ = .col b := by
    have h := hfm0 k₂ (by omega)
    have hidx : (⟨k₂ + p₀, by omega⟩ : Fin mX) = ⟨i₂, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn hbR (by omega)] at h; exact h
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have h1 := onR_shift_neg_X hn hbR (by omega) (j := d) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ + tb - d, by omega⟩ : Fin mX) = ⟨i₁ + p₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 := hfm0 i₁ (by omega)
    rw [hidx, ← h2, onXL_at hn ha] at h1; exact h1.symm
  · have h1 := onXL_shift_pos hn ha (j := d) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ - ta + d, by omega⟩ : Fin mX) = ⟨k₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hXk2] at h1; exact h1.symm
  · intro j hj1 hjd
    have h1 := onXL_shift_pos hn ha hj1 (by omega)
    have h2 := hfm0 (i₁ + j) (by omega)
    have h3 := onR_shift_neg_X hn hbR (by omega) (j := d - j) (by omega) (by omega)
    have hidx : (⟨i₁ + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb - (d - j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + delta₀ - ta + j, by omega⟩ : Fin mX) = ⟨i₁ + j, by omega⟩ :=
      Fin.ext (by dsimp)
    rw [hidx2] at h1
    rw [hidx, h3] at h2
    rw [← h1, h2]
  · intro j hdj hjd
    have hbd1 : dstar + delta₀ + tb + (j - d) < mX := by omega
    have h1 := onXL_shift_pos hn ha (by omega) hjd
    have hidx : (⟨dstar + delta₀ - ta + j, by omega⟩ : Fin mX) = ⟨i₁ + j, by omega⟩ :=
      Fin.ext (by dsimp)
    have h2 := hfm0 (i₁ + j) (by omega)
    have hidx2 : (⟨i₁ + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb + (j - d), hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := fullOnR_shift_pos_X hn hb (by omega) (by omega) hbd1
    rw [hidx] at h1
    rw [hidx2, h3] at h2
    rw [← h1, h2]
    exact congrArg Y (Fin.ext (by dsimp; omega))

private theorem xl1_r2_vcore_gt {mX mY q dstar delta₀ p₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : OnXL X Y dstar delta₀ a ta) (ha_le : dstar + delta₀ - ta ≤ dstar)
    (hb : FullOnR X Y dstar delta₀ b tb) (hb_lt : dstar + delta₀ + tb < mX - 1 - dstar)
    (hb_lo : p₀ ≤ dstar + delta₀ + tb) (hb_hi : dstar + delta₀ + tb ≤ p₀ + dstar)
    (hgt : dstar + delta₀ + tb - p₀ < dstar + delta₀ - ta) :
    VcoreLeftTwoClose Y dstar a b ((dstar + delta₀ - ta) - (dstar + delta₀ + tb - p₀)) := by
  have hds1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have hta1 := ha.1; have htaL := ha.2.1
  have hbR := fullOnR_to_onR hb
  have htb1 := onR_pos hbR
  let i₁ := dstar + delta₀ - ta
  let i₂ := dstar + delta₀ + tb
  let k₂ := i₂ - p₀
  let d := i₁ - k₂
  have hXk2 : X ⟨k₂, by omega⟩ = .col b := by
    have h := hfm0 k₂ (by omega)
    have hidx : (⟨k₂ + p₀, by omega⟩ : Fin mX) = ⟨i₂, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn hbR (by omega)] at h; exact h
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have h1 := onXL_shift_neg hn ha (j := d) (by omega) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ - ta - d, by omega⟩ : Fin mX) = ⟨k₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hXk2] at h1; exact h1.symm
  · have hbd1 : dstar + delta₀ + tb + d < mX := by omega
    have h1 := fullOnR_shift_pos_X hn hb (j := d) (by omega) (by omega) hbd1
    have hidx : (⟨dstar + delta₀ + tb + d, hbd1⟩ : Fin mX) = ⟨i₁ + p₀, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 := hfm0 i₁ (by omega)
    rw [hidx, ← h2, onXL_at hn ha] at h1; exact h1.symm
  · intro j hj1 hjd
    have hbd1 : dstar + delta₀ + tb + j < mX := by omega
    have h1 := fullOnR_shift_pos_X hn hb hj1 (by omega) hbd1
    have h2 := hfm0 (k₂ + j) (by omega)
    have hidx : (⟨k₂ + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb + j, hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := onXL_shift_neg hn ha (j := d - j) (by omega) (by omega) (by omega)
    have hidx2 : (⟨dstar + delta₀ - ta - (d - j), by omega⟩ : Fin mX) = ⟨k₂ + j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, h1] at h2
    rw [hidx2, h2] at h3; exact h3
  · intro j hdj hjd
    have hbd1 : dstar + delta₀ + tb + j < mX := by omega
    have h1 := fullOnR_shift_pos_X hn hb (by omega) hjd hbd1
    have h2 := hfm0 (k₂ + j) (by omega)
    have hidx : (⟨k₂ + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb + j, hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := onXL_shift_pos hn ha (j := j - d) (by omega) (by omega)
    have hidx2 : (⟨dstar + delta₀ - ta + (j - d), by omega⟩ : Fin mX) = ⟨k₂ + j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h3; rw [hidx, h1] at h2
    rw [← h2, h3]
    exact congrArg Y (Fin.ext (by dsimp; omega))

private theorem xl_tail_r_vcore_lt {mX mY q dstar delta₀ p₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : OnXL X Y dstar delta₀ a ta) (ha_gt : dstar < dstar + delta₀ - ta)
    (hb : OnR X Y dstar delta₀ b tb) (hb_hi : dstar + delta₀ + tb < mX)
    (hlt : dstar + delta₀ - ta + p₀ < dstar + delta₀ + tb)
    (hclose : (dstar + delta₀ + tb) - (dstar + delta₀ - ta + p₀) ≤ dstar) :
    VcoreRightTwoClose Y dstar a b ((dstar + delta₀ + tb) - (dstar + delta₀ - ta + p₀)) := by
  have hds1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have hta1 := ha.1; have htaL := ha.2.1; have htb1 := onR_pos hb
  let i₁ := dstar + delta₀ - ta
  let k₁ := i₁ + p₀
  let i₂ := dstar + delta₀ + tb
  let d := i₂ - k₁
  have hXk1 : X ⟨k₁, by omega⟩ = .col a := by
    have h := hfm0 i₁ (by omega); rw [← h]; exact onXL_at hn ha
  refine ⟨hmY, by omega, hclose, ?_, ?_, ?_, ?_⟩
  · intro i hid
    have h1 := onXL_shift_neg hn ha (j := dstar - (i + d)) (by omega) (by omega) (by omega)
    have h2 := hfm0 (i₁ - (dstar - (i + d))) (by omega)
    have h3 := onR_shift_neg_X hn hb (by omega) (j := dstar - i) (by omega) (by omega)
    have hidx : (⟨i₁ - (dstar - (i + d)) + p₀, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + tb - (dstar - i), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + delta₀ - ta - (dstar - (i + d)), by omega⟩ : Fin mX) =
        ⟨i₁ - (dstar - (i + d)), by omega⟩ := Fin.ext (by dsimp)
    have hi1 : (⟨dstar - (dstar - (i + d)), by omega⟩ : Fin mY) = ⟨i + d, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hi2 : (⟨dstar - (dstar - i), by omega⟩ : Fin mY) = ⟨i, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx2] at h1; rw [hidx, h3, hi2] at h2; rw [hi1] at h1
    exact (h1.symm.trans h2).symm
  · have h1 := onR_shift_neg_X hn hb (by omega) (j := d) (by omega) hclose
    have hidx : (⟨dstar + delta₀ + tb - d, by omega⟩ : Fin mX) = ⟨k₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hXk1] at h1; exact h1.symm
  · have h1 := onXL_shift_pos hn ha (j := d) (by omega) hclose
    have hidx : (⟨dstar + delta₀ - ta + d, by omega⟩ : Fin mX) = ⟨i₁ + d, by omega⟩ :=
      Fin.ext (by dsimp)
    have h2 := hfm0 (i₁ + d) (by omega)
    have hidx2 : (⟨i₁ + d + p₀, by omega⟩ : Fin mX) = ⟨i₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1; rw [hidx2, onR_at_X hn hb (by omega)] at h2
    rw [← h2]; exact h1.symm
  · intro j hj1 hjd
    have h1 := onXL_shift_pos hn ha hj1 (by omega)
    have hidx : (⟨dstar + delta₀ - ta + j, by omega⟩ : Fin mX) = ⟨i₁ + j, by omega⟩ :=
      Fin.ext (by dsimp)
    have h2 := hfm0 (i₁ + j) (by omega)
    have hidx2 : (⟨i₁ + j + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb - (d - j), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := onR_shift_neg_X hn hb (by omega) (j := d - j) (by omega) (by omega)
    rw [hidx] at h1; rw [hidx2, h3] at h2
    rw [← h1, h2]

private theorem xl_tail_r_vcore_gt {mX mY q dstar delta₀ p₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : OnXL X Y dstar delta₀ a ta) (ha_gt : dstar < dstar + delta₀ - ta)
    (hb : OnR X Y dstar delta₀ b tb) (hb_hi : dstar + delta₀ + tb < mX)
    (hk1_lt : dstar + delta₀ - ta + p₀ < mX)
    (hgt : dstar + delta₀ + tb < dstar + delta₀ - ta + p₀)
    (hclose : (dstar + delta₀ - ta + p₀) - (dstar + delta₀ + tb) ≤ dstar)
    (hsafe : OnXR X Y dstar delta₀ b tb ∨ tb + dstar ≤ mY - 1 - dstar ∨
      dstar + delta₀ - ta + p₀ ≤ delta₀ + mY - 1) :
    VcoreRightTwoClose Y dstar b a ((dstar + delta₀ - ta + p₀) - (dstar + delta₀ + tb)) := by
  have hds1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have hta1 := ha.1; have htaL := ha.2.1; have htb1 := onR_pos hb
  let i₁ := dstar + delta₀ - ta
  let k₁ := i₁ + p₀
  let i₂ := dstar + delta₀ + tb
  let d := k₁ - i₂
  have hXk1 : X ⟨k₁, by omega⟩ = .col a := by
    have h := hfm0 i₁ (by omega); rw [← h]; exact onXL_at hn ha
  have hsafefn : ∀ j : Nat, j ≤ d → OnXR X Y dstar delta₀ b tb ∨ dstar + tb + j < mY := by
    intro j hj
    rcases hsafe with hXR | hY1 | hY2
    · exact Or.inl hXR
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  refine ⟨hmY, by omega, hclose, ?_, ?_, ?_, ?_⟩
  · intro i hid
    have h1 := onXL_shift_neg hn ha (j := dstar - i) (by omega) (by omega) (by omega)
    have hidx : (⟨dstar + delta₀ - ta - (dstar - i), by omega⟩ : Fin mX) =
        ⟨i₁ - (dstar - i), by omega⟩ := Fin.ext (by dsimp)
    have h2 := hfm0 (i₁ - (dstar - i)) (by omega)
    have hidx2 : (⟨i₁ - (dstar - i) + p₀, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + tb - (dstar - (i + d)), by omega⟩ := Fin.ext (by dsimp; omega)
    have h3 := onR_shift_neg_X hn hb (by omega) (j := dstar - (i + d)) (by omega) (by omega)
    have hi1 : (⟨dstar - (dstar - i), by omega⟩ : Fin mY) = ⟨i, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hi2 : (⟨dstar - (dstar - (i + d)), by omega⟩ : Fin mY) = ⟨i + d, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hi1] at h1; rw [hidx2, h3, hi2] at h2
    exact h1.symm.trans h2
  · have h1 := onXL_shift_neg hn ha (j := d) (by omega) hclose (by omega)
    have hidx : (⟨dstar + delta₀ - ta - d, by omega⟩ : Fin mX) = ⟨i₁ - d, by omega⟩ :=
      Fin.ext (by dsimp)
    have h2 := hfm0 (i₁ - d) (by omega)
    have hidx2 : (⟨i₁ - d + p₀, by omega⟩ : Fin mX) = ⟨i₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1; rw [hidx2, onR_at_X hn hb (by omega)] at h2
    rw [← h2]; exact h1.symm
  · have hbd1 : dstar + delta₀ + tb + d < mX := by omega
    have h1 := onR_shift_pos_X_of_bd hn hb (j := d) (by omega) hclose hbd1 (hsafefn d (by omega))
    have hidx : (⟨dstar + delta₀ + tb + d, hbd1⟩ : Fin mX) = ⟨k₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hXk1] at h1; exact h1.symm
  · intro j hj1 hjd
    have hbd1 : dstar + delta₀ + tb + j < mX := by omega
    have h1 := onR_shift_pos_X_of_bd hn hb hj1 (by omega) hbd1 (hsafefn j (by omega))
    have h2 := hfm0 (i₁ - (d - j)) (by omega)
    have hidx : (⟨i₁ - (d - j) + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb + j, hbd1⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 := onXL_shift_neg hn ha (j := d - j) (by omega) (by omega) (by omega)
    have hidx2 : (⟨dstar + delta₀ - ta - (d - j), by omega⟩ : Fin mX) = ⟨i₁ - (d - j), by omega⟩ :=
      Fin.ext (by dsimp)
    rw [hidx, h1] at h2; rw [hidx2, h2] at h3; exact h3

private def A1aBucketA {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ p₀ : Nat) (c : Fin q) : Prop :=
  (∃ t : Nat, OnXL X Y dstar delta₀ c t ∧ dstar + delta₀ - t ≤ dstar) ∨
  (∃ t : Nat, FullOnR X Y dstar delta₀ c t ∧ dstar + delta₀ + t < mX - 1 - dstar ∧
    p₀ ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t ≤ p₀ + dstar)

private def A1aBucketB {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ p₀ : Nat) (c : Fin q) : Prop :=
  (∃ t : Nat, OnXL X Y dstar delta₀ c t ∧ dstar < dstar + delta₀ - t ∧
    mX - 1 - dstar ≤ dstar + delta₀ - t + p₀ ∧ dstar + delta₀ - t + p₀ ≤ mX - 1) ∨
  (∃ t : Nat, FullOnR X Y dstar delta₀ c t ∧
    mX - 1 - dstar ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t < mX)

private def A1aBucketC {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ p₀ : Nat) (c : Fin q) : Prop :=
  (∃ t : Nat, OnXL X Y dstar delta₀ c t ∧ dstar < dstar + delta₀ - t ∧
    ¬ (mX - 1 - dstar ≤ dstar + delta₀ - t + p₀ ∧ dstar + delta₀ - t + p₀ ≤ mX - 1) ∧
    delta₀ + mY - 1 - dstar ≤ dstar + delta₀ - t + p₀ ∧
    dstar + delta₀ - t + p₀ ≤ delta₀ + mY - 1 ∧ dstar + delta₀ - t + p₀ < mX) ∨
  (∃ t : Nat, (OnYR X Y dstar delta₀ c t ∨
    (OnXR X Y dstar delta₀ c t ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t < mX))) ∧
    mY - 1 - dstar ≤ dstar + t ∧ dstar + t ≤ mY - 1)

private theorem a_pair_vcore {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hab : a ≠ b) (ha : A1aBucketA X Y dstar delta₀ p₀ a) (hb : A1aBucketA X Y dstar delta₀ p₀ b) :
    (∃ d : Nat, ∃ x y : Fin q, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
      (VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d)) := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  rcases ha with ⟨ta, hXLa, hta_le⟩ | ⟨ta, hFa, hta_lt, hta_lo, hta_hi⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_le⟩ | ⟨tb, hFb, htb_lt, htb_lo, htb_hi⟩
  · have htaL := hXLa.2.1; have htbL := hXLb.2.1
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onXL_at hn hXLa; rw [onXL_at hn hXLb] at h1
      exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, Or.inl (onXL_two_close hn hXLa hXLb hlt (by omega))⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, Or.inl (onXL_two_close hn hXLb hXLa hgt (by omega))⟩
  · have hta1 := hXLa.1; have htaL := hXLa.2.1
    have hRb := fullOnR_to_onR hFb
    have hne : dstar + delta₀ - ta ≠ dstar + delta₀ + tb - p₀ := by
      intro heq
      have h1 := onXL_at hn hXLa
      have h2 := hfm0 (dstar + delta₀ + tb - p₀) (by omega)
      have hidx : (⟨dstar + delta₀ + tb - p₀ + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, onR_at_X hn hRb (by omega)] at h2
      have hidx2 : (⟨dstar + delta₀ - ta, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb - p₀, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [hidx2, h2] at h1; exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, b, a, Or.inr ⟨rfl, rfl⟩, Or.inl (xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hXLa hta_le hFb htb_lt htb_lo htb_hi hlt)⟩
    · exact ⟨_, a, b, Or.inl ⟨rfl, rfl⟩, Or.inl (xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hXLa hta_le hFb htb_lt htb_lo htb_hi hgt)⟩
  · have htb1 := hXLb.1; have htbL := hXLb.2.1
    have hRa := fullOnR_to_onR hFa
    have hne : dstar + delta₀ - tb ≠ dstar + delta₀ + ta - p₀ := by
      intro heq
      have h1 := onXL_at hn hXLb
      have h2 := hfm0 (dstar + delta₀ + ta - p₀) (by omega)
      have hidx : (⟨dstar + delta₀ + ta - p₀ + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + ta, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, onR_at_X hn hRa (by omega)] at h2
      have hidx2 : (⟨dstar + delta₀ - tb, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + ta - p₀, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [hidx2, h2] at h1; exact hab (sym_col_inj_r h1.symm).symm
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, a, b, Or.inl ⟨rfl, rfl⟩, Or.inl (xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hXLb htb_le hFa hta_lt hta_lo hta_hi hlt)⟩
    · exact ⟨_, b, a, Or.inr ⟨rfl, rfl⟩, Or.inl (xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hXLb htb_le hFa hta_lt hta_lo hta_hi hgt)⟩
  · have hRa := fullOnR_to_onR hFa; have hRb := fullOnR_to_onR hFb
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onR_at_X hn hRa (by omega)
      rw [onR_at_X hn hRb (by omega)] at h1; exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, Or.inr (fullOnR_two_close_X hn hFa hFb (by omega) (by omega) hlt (by omega))⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, Or.inr (fullOnR_two_close_X hn hFb hFa (by omega) (by omega) hgt (by omega))⟩

private theorem b_pair_vcore {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hab : a ≠ b) (ha : A1aBucketB X Y dstar delta₀ p₀ a) (hb : A1aBucketB X Y dstar delta₀ p₀ b) :
    (∃ d : Nat, ∃ x y : Fin q, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
      (VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d)) := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  rcases ha with ⟨ta, hXLa, hta_gt, hta_lo, hta_hi⟩ | ⟨ta, hFa, hta_lo, hta_hi⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_gt, htb_lo, htb_hi⟩ | ⟨tb, hFb, htb_lo, htb_hi⟩
  · have hta1 := hXLa.1; have htaL := hXLa.2.1; have htb1 := hXLb.1; have htbL := hXLb.2.1
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onXL_at hn hXLa; rw [onXL_at hn hXLb] at h1
      exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, Or.inl (onXL_two_close hn hXLa hXLb hlt (by omega))⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, Or.inl (onXL_two_close hn hXLb hXLa hgt (by omega))⟩
  · have hta1 := hXLa.1; have htaL := hXLa.2.1
    have hRb := fullOnR_to_onR hFb
    have hsafe : OnXR X Y dstar delta₀ b tb ∨ tb + dstar ≤ mY - 1 - dstar ∨
        dstar + delta₀ - ta + p₀ ≤ delta₀ + mY - 1 :=
      hFb.elim Or.inl (fun hY => Or.inr (Or.inl hY.2))
    have hne : dstar + delta₀ - ta + p₀ ≠ dstar + delta₀ + tb := by
      intro heq
      have h1 := hfm0 (dstar + delta₀ - ta) (by omega)
      have hidx : (⟨dstar + delta₀ - ta + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [onXL_at hn hXLa, hidx, onR_at_X hn hRb (by omega)] at h1
      exact hab (sym_col_inj_r h1)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, a, b, Or.inl ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hXLa hta_gt hRb htb_hi hlt (by omega))⟩
    · exact ⟨_, b, a, Or.inr ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hXLa hta_gt hRb htb_hi (by omega) hgt (by omega) hsafe)⟩
  · have htb1 := hXLb.1; have htbL := hXLb.2.1
    have hRa := fullOnR_to_onR hFa
    have hsafe : OnXR X Y dstar delta₀ a ta ∨ ta + dstar ≤ mY - 1 - dstar ∨
        dstar + delta₀ - tb + p₀ ≤ delta₀ + mY - 1 :=
      hFa.elim Or.inl (fun hY => Or.inr (Or.inl hY.2))
    have hne : dstar + delta₀ - tb + p₀ ≠ dstar + delta₀ + ta := by
      intro heq
      have h1 := hfm0 (dstar + delta₀ - tb) (by omega)
      have hidx : (⟨dstar + delta₀ - tb + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + ta, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [onXL_at hn hXLb, hidx, onR_at_X hn hRa (by omega)] at h1
      exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, b, a, Or.inr ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hXLb htb_gt hRa hta_hi hlt (by omega))⟩
    · exact ⟨_, a, b, Or.inl ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hXLb htb_gt hRa hta_hi (by omega) hgt (by omega) hsafe)⟩
  · have hRa := fullOnR_to_onR hFa; have hRb := fullOnR_to_onR hFb
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onR_at_X hn hRa (by omega)
      rw [onR_at_X hn hRb (by omega)] at h1; exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, Or.inr (fullOnR_two_close_X hn hFa hFb (by omega) (by omega) hlt (by omega))⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, Or.inr (fullOnR_two_close_X hn hFb hFa (by omega) (by omega) hgt (by omega))⟩

private theorem c_pair_vcore {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hab : a ≠ b) (ha : A1aBucketC X Y dstar delta₀ p₀ a) (hb : A1aBucketC X Y dstar delta₀ p₀ b) :
    (∃ d : Nat, ∃ x y : Fin q, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
      (VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d)) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  rcases ha with ⟨ta, hXLa, hta_gt, hta_nB, hta_lo, hta_hi, hta_mX⟩ | ⟨ta, hCa, hta_lo, hta_hi⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_gt, htb_nB, htb_lo, htb_hi, htb_mX⟩ | ⟨tb, hCb, htb_lo, htb_hi⟩
  · have hta1 := hXLa.1; have htaL := hXLa.2.1; have htb1 := hXLb.1; have htbL := hXLb.2.1
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onXL_at hn hXLa; rw [onXL_at hn hXLb] at h1
      exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, Or.inl (onXL_two_close hn hXLa hXLb hlt (by omega))⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, Or.inl (onXL_two_close hn hXLb hXLa hgt (by omega))⟩
  · have hta1 := hXLa.1; have htaL := hXLa.2.1
    have hRb : OnR X Y dstar delta₀ b tb := hCb.elim Or.inr (fun h => Or.inl h.1)
    have hne : dstar + delta₀ - ta + p₀ ≠ dstar + delta₀ + tb := by
      intro heq
      have h1 := hfm0 (dstar + delta₀ - ta) (by omega)
      have hidx : (⟨dstar + delta₀ - ta + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tb, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [onXL_at hn hXLa, hidx, onR_at_X hn hRb (by omega)] at h1
      exact hab (sym_col_inj_r h1)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, a, b, Or.inl ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hXLa hta_gt hRb (by omega) hlt (by omega))⟩
    · exact ⟨_, b, a, Or.inr ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hXLa hta_gt hRb (by omega) hta_mX hgt (by omega) (Or.inr (Or.inr hta_hi)))⟩
  · have htb1 := hXLb.1; have htbL := hXLb.2.1
    have hRa : OnR X Y dstar delta₀ a ta := hCa.elim Or.inr (fun h => Or.inl h.1)
    have hne : dstar + delta₀ - tb + p₀ ≠ dstar + delta₀ + ta := by
      intro heq
      have h1 := hfm0 (dstar + delta₀ - tb) (by omega)
      have hidx : (⟨dstar + delta₀ - tb + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + ta, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [onXL_at hn hXLb, hidx, onR_at_X hn hRa (by omega)] at h1
      exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, b, a, Or.inr ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hXLb htb_gt hRa (by omega) hlt (by omega))⟩
    · exact ⟨_, a, b, Or.inl ⟨rfl, rfl⟩, Or.inr (xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hXLb htb_gt hRa (by omega) htb_mX hgt (by omega) (Or.inr (Or.inr htb_hi)))⟩
  · have hRa : OnR X Y dstar delta₀ a ta := hCa.elim Or.inr (fun h => Or.inl h.1)
    have hRb : OnR X Y dstar delta₀ b tb := hCb.elim Or.inr (fun h => Or.inl h.1)
    have hne : ta ≠ tb := by
      intro heq; subst heq; have h1 := onR_at_Y hn hRa (by omega)
      rw [onR_at_Y hn hRb (by omega)] at h1; exact hab (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨tb - ta, a, b, Or.inl ⟨rfl, rfl⟩, Or.inr (cp_r_two_close hn hCa hCb (by omega) (by omega) hlt (by omega))⟩
    · exact ⟨ta - tb, b, a, Or.inr ⟨rfl, rfl⟩, Or.inr (cp_r_two_close hn hCb hCa (by omega) (by omega) hgt (by omega))⟩

private theorem vcore_22_any_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a₁ b₁ a₂ b₂ : Fin q}
    (h1 : VcoreLeftTwoClose Y dstar a₁ b₁ d₁ ∨ VcoreRightTwoClose Y dstar a₁ b₁ d₁)
    (h2 : VcoreLeftTwoClose Y dstar a₂ b₂ d₂ ∨ VcoreRightTwoClose Y dstar a₂ b₂ d₂)
    (h11 : a₁ ≠ a₂) (h12 : a₁ ≠ b₂) (h21 : b₁ ≠ a₂) (h22 : b₁ ≠ b₂) : False := by
  rcases h1 with hl1 | hr1 <;> rcases h2 with hl2 | hr2
  · exact vcore_22_ll_contra hl1 hl2 h11 h21 h12
  · exact vcore_22_rl_contra hr2 hl1 h21.symm h22.symm
  · exact vcore_22_rl_contra hr1 hl2 h12 h22
  · exact vcore_22_rr_contra hr1 hr2 h11 h21 h12

private theorem vcore_2r_pair_contra_lt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hbc : VcoreRightTwoClose Y dstar b c d₁)
    (hac : VcoreRightTwoClose Y dstar a c (d₁ + d₂))
    (hba : VcoreLeftTwoClose Y dstar b a d₂)
    (hac_ne : a ≠ c) : False := by
  have hmY := hbc.hmY; have hd1p := hbc.hd_pos; have hd2p := hba.hd_pos; have hsum := hac.hd_le
  have hm := hac.hmir d₁ hd1p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₁), by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hbc.hb, hidx, hba.hb] at hm
  exact hac_ne (sym_col_inj_r hm.symm)

private theorem vcore_2r_pair_contra_gt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hca : VcoreRightTwoClose Y dstar c a d₁)
    (hcb : VcoreRightTwoClose Y dstar c b (d₁ + d₂))
    (hba : VcoreLeftTwoClose Y dstar b a d₂)
    (hac : a ≠ c) : False := by
  have hmY := hca.hmY; have hd1p := hca.hd_pos; have hd2p := hba.hd_pos; have hsum := hcb.hd_le
  have hp := hca.hper (dstar - (d₁ + d₂)) (by omega)
  have hidx : (⟨dstar - (d₁ + d₂) + d₁, by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hcb.ha, hidx, hba.hb] at hp
  exact hac (sym_col_inj_r hp.symm)

private theorem vcore_2r_pair_contra_mid {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hac : VcoreRightTwoClose Y dstar a c d₁)
    (hcb : VcoreRightTwoClose Y dstar c b d₂)
    (hba : VcoreLeftTwoClose Y dstar b a (d₁ + d₂))
    (hab_ne : a ≠ b) : False := by
  have hmY := hac.hmY; have hd1p := hac.hd_pos; have hd2p := hcb.hd_pos; have hsum := hba.hd_le
  have hm := hba.hmir d₂ hd2p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₂), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hcb.hb, hidx, hac.ha] at hm
  exact hab_ne (sym_col_inj_r hm.symm)

private theorem vcore_1xl_2r_lt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hab : VcoreRightTwoClose Y dstar a b d₁)
    (hac : VcoreRightTwoClose Y dstar a c (d₁ + d₂))
    (hbc : VcoreRightTwoClose Y dstar b c d₂)
    (hne : a ≠ b) : False := by
  have hmY := hab.hmY; have hd1p := hab.hd_pos; have hd2p := hbc.hd_pos; have hsum := hac.hd_le
  have hp := hab.hper (dstar - (d₁ + d₂)) (by omega)
  have hidx : (⟨dstar - (d₁ + d₂) + d₁, by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hac.ha, hidx, hbc.ha] at hp
  exact hne (sym_col_inj_r hp)

private theorem vcore_1xl_2r_gt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hca : VcoreRightTwoClose Y dstar c a d₁)
    (hba : VcoreRightTwoClose Y dstar b a (d₁ + d₂))
    (hbc : VcoreRightTwoClose Y dstar b c d₂)
    (hne : b ≠ c) : False := by
  have hmY := hca.hmY; have hd1p := hca.hd_pos; have hd2p := hbc.hd_pos; have hsum := hba.hd_le
  have hp := hbc.hper (dstar - (d₁ + d₂)) (by omega)
  have hidx : (⟨dstar - (d₁ + d₂) + d₂, by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hba.ha, hidx, hca.ha] at hp
  exact hne (sym_col_inj_r hp)

private theorem vcore_1xl_2r_mid {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hba : VcoreRightTwoClose Y dstar b a d₁)
    (hac : VcoreRightTwoClose Y dstar a c d₂)
    (hbc : VcoreRightTwoClose Y dstar b c (d₁ + d₂))
    (hne : b ≠ c) : False := by
  have hmY := hba.hmY; have hd1p := hba.hd_pos; have hd2p := hac.hd_pos; have hsum := hbc.hd_le
  have hm := hbc.hmir d₂ hd2p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₂), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hac.hb, hidx, hba.ha] at hm
  exact hne (sym_col_inj_r hm.symm)

private theorem vcore_a_2xl_1r_lt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hca : VcoreLeftTwoClose Y dstar c a (d₁ + d₂))
    (hcb : VcoreLeftTwoClose Y dstar c b d₁)
    (hba : VcoreLeftTwoClose Y dstar b a d₂)
    (hbc : b ≠ c) : False := by
  have hmY := hcb.hmY; have hd1p := hcb.hd_pos; have hd2p := hba.hd_pos; have hsum := hca.hd_le
  have hs := hcb.hstep (d₁ + d₂) (by omega) hsum
  have hidx : (⟨dstar + (d₁ + d₂) - d₁, by omega⟩ : Fin mY) = ⟨dstar + d₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hca.ha, hidx, hba.ha] at hs
  exact hbc (sym_col_inj_r hs.symm)

private theorem vcore_a_2xl_1r_gt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hac : VcoreLeftTwoClose Y dstar a c d₁)
    (hbc : VcoreLeftTwoClose Y dstar b c (d₁ + d₂))
    (hba : VcoreLeftTwoClose Y dstar b a d₂)
    (hbc_ne : b ≠ c) : False := by
  have hmY := hac.hmY; have hd1p := hac.hd_pos; have hd2p := hba.hd_pos; have hsum := hbc.hd_le
  have hm := hbc.hmir d₂ hd2p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₂), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hba.ha, hidx, hac.hb] at hm
  exact hbc_ne (sym_col_inj_r hm)

private theorem vcore_a_2xl_1r_mid {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hca : VcoreLeftTwoClose Y dstar c a d₁)
    (hbc : VcoreLeftTwoClose Y dstar b c d₂)
    (hba : VcoreLeftTwoClose Y dstar b a (d₁ + d₂))
    (hne : a ≠ b) : False := by
  have hmY := hca.hmY; have hd1p := hca.hd_pos; have hd2p := hbc.hd_pos; have hsum := hba.hd_le
  have hm := hba.hmir d₂ hd2p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₂), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hbc.ha, hidx, hca.hb] at hm
  exact hne (sym_col_inj_r hm.symm)

private theorem vcore_a_1xl_2r_lt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hba : VcoreLeftTwoClose Y dstar b a d₁)
    (hca : VcoreLeftTwoClose Y dstar c a (d₁ + d₂))
    (hbc : VcoreRightTwoClose Y dstar b c d₂)
    (hne : a ≠ c) : False := by
  have hmY := hba.hmY; have hd1p := hba.hd_pos; have hd2p := hbc.hd_pos; have hsum := hca.hd_le
  have hm := hca.hmir d₂ hd2p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₂), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hbc.hb, hidx, hba.hb] at hm
  exact hne (sym_col_inj_r hm.symm)

private theorem vcore_a_1xl_2r_gt {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hac : VcoreLeftTwoClose Y dstar a c d₁)
    (hab : VcoreLeftTwoClose Y dstar a b (d₁ + d₂))
    (hbc : VcoreRightTwoClose Y dstar b c d₂)
    (hne : a ≠ b) : False := by
  have hmY := hac.hmY; have hd1p := hac.hd_pos; have hd2p := hbc.hd_pos; have hsum := hab.hd_le
  have hm := hab.hmir d₁ hd1p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₁), by omega⟩ : Fin mY) = ⟨dstar - d₂, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hac.ha, hidx, hbc.ha] at hm
  exact hne (sym_col_inj_r hm)

private theorem vcore_a_1xl_2r_mid {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hab : VcoreLeftTwoClose Y dstar a b d₁)
    (hca : VcoreLeftTwoClose Y dstar c a d₂)
    (hbc : VcoreRightTwoClose Y dstar b c (d₁ + d₂))
    (hne : b ≠ c) : False := by
  have hmY := hab.hmY; have hd1p := hab.hd_pos; have hd2p := hca.hd_pos; have hsum := hbc.hd_le
  have hm := hbc.hmir d₂ hd2p (by omega)
  have hidx : (⟨dstar - (d₁ + d₂ - d₂), by omega⟩ : Fin mY) = ⟨dstar - d₁, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hca.ha, hidx, hab.hb] at hm
  exact hne (sym_col_inj_r hm.symm)

private theorem noshort_aabb_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ b₁ b₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂) (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂)
    (ha1 : A1aBucketA X Y dstar delta₀ p₀ a₁) (ha2 : A1aBucketA X Y dstar delta₀ p₀ a₂)
    (hb1 : A1aBucketB X Y dstar delta₀ p₀ b₁) (hb2 : A1aBucketB X Y dstar delta₀ p₀ b₂) : False := by
  rcases a_pair_vcore hn hp0_pos hp0_lt hfm0 ha ha1 ha2 with ⟨d₁, x₁, y₁, hx, hv1⟩
  rcases b_pair_vcore hn hp0_pos hp0_lt hfm0 hb hb1 hb2 with ⟨d₂, x₂, y₂, hy, hv2⟩
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vcore_22_any_contra hv1 hv2 h11 h12 h21 h22
  · exact vcore_22_any_contra hv1 hv2 h12 h11 h22 h21
  · exact vcore_22_any_contra hv1 hv2 h21 h22 h11 h12
  · exact vcore_22_any_contra hv1 hv2 h22 h21 h12 h11

private theorem noshort_bbcc_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ b₁ b₂ c₁' c₂' : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hb : b₁ ≠ b₂) (hc : c₁' ≠ c₂') (h11 : b₁ ≠ c₁') (h12 : b₁ ≠ c₂') (h21 : b₂ ≠ c₁') (h22 : b₂ ≠ c₂')
    (hb1 : A1aBucketB X Y dstar delta₀ p₀ b₁) (hb2 : A1aBucketB X Y dstar delta₀ p₀ b₂)
    (hc1 : A1aBucketC X Y dstar delta₀ p₀ c₁') (hc2 : A1aBucketC X Y dstar delta₀ p₀ c₂') : False := by
  rcases b_pair_vcore hn hp0_pos hp0_lt hfm0 hb hb1 hb2 with ⟨d₁, x₁, y₁, hx, hv1⟩
  rcases c_pair_vcore hn hp0_pos hp0_lt hfm0 hc hc1 hc2 with ⟨d₂, x₂, y₂, hy, hv2⟩
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vcore_22_any_contra hv1 hv2 h11 h12 h21 h22
  · exact vcore_22_any_contra hv1 hv2 h12 h11 h22 h21
  · exact vcore_22_any_contra hv1 hv2 h21 h22 h11 h12
  · exact vcore_22_any_contra hv1 hv2 h22 h21 h12 h11

private theorem aaa_two_xl_one_r_ord {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_le : dstar + delta₀ - tx ≤ dstar)
    (hy : OnXL X Y dstar delta₀ y ty) (hy_le : dstar + delta₀ - ty ≤ dstar)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lt : dstar + delta₀ + tz < mX - 1 - dstar)
    (hz_lo : p₀ ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz ≤ p₀ + dstar)
    (hlt_xy : dstar + delta₀ - tx < dstar + delta₀ - ty) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have htx1 := hx.1; have htxL := hx.2.1; have hty1 := hy.1; have htyL := hy.2.1
  have hRz := fullOnR_to_onR hz
  let ix := dstar + delta₀ - tx; let iy := dstar + delta₀ - ty; let kz := dstar + delta₀ + tz - p₀
  have hdiff : tx - ty = iy - ix := by omega
  have hx_ne : ix ≠ kz := by
    intro heq
    have h1 := onXL_at hn hx; have h2 := hfm0 kz (by omega)
    have hidx : (⟨kz + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tz, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn hRz (by omega)] at h2
    have hidx2 : (⟨ix, by omega⟩ : Fin mX) = ⟨kz, by omega⟩ := Fin.ext (by dsimp; exact heq)
    rw [hidx2, h2] at h1; exact hxz (sym_col_inj_r h1.symm)
  have hy_ne : iy ≠ kz := by
    intro heq
    have h1 := onXL_at hn hy; have h2 := hfm0 kz (by omega)
    have hidx : (⟨kz + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tz, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn hRz (by omega)] at h2
    have hidx2 : (⟨iy, by omega⟩ : Fin mX) = ⟨kz, by omega⟩ := Fin.ext (by dsimp; exact heq)
    rw [hidx2, h2] at h1; exact hyz (sym_col_inj_r h1.symm)
  have hL := onXL_two_close hn hy hx (by omega) (by omega)
  rw [hdiff] at hL
  rcases Nat.lt_or_gt_of_ne hx_ne with hxz_lt | hxz_gt
  · rcases Nat.lt_or_gt_of_ne hy_ne with hyz_lt | hyz_gt
    · have h1 := xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_le hz hz_lt hz_lo hz_hi hxz_lt
      have h2 := xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hy hy_le hz hz_lt hz_lo hz_hi hyz_lt
      have hidx : kz - ix = (kz - iy) + (iy - ix) := by omega
      rw [hidx] at h1
      exact vcore_a_2xl_1r_lt h1 h2 hL hyz
    · have h1 := xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_le hz hz_lt hz_lo hz_hi hxz_lt
      have h2 := xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hy hy_le hz hz_lt hz_lo hz_hi hyz_gt
      have hidx : iy - ix = (kz - ix) + (iy - kz) := by omega
      rw [hidx] at hL
      exact vcore_a_2xl_1r_mid h1 h2 hL hxy
  · have h1 := xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_le hz hz_lt hz_lo hz_hi hxz_gt
    have h2 := xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hy hy_le hz hz_lt hz_lo hz_hi (by omega)
    have hidx : iy - kz = (ix - kz) + (iy - ix) := by omega
    rw [hidx] at h2
    exact vcore_a_2xl_1r_gt h1 h2 hL hyz

private theorem aaa_two_xl_one_r {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_le : dstar + delta₀ - tx ≤ dstar)
    (hy : OnXL X Y dstar delta₀ y ty) (hy_le : dstar + delta₀ - ty ≤ dstar)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lt : dstar + delta₀ + tz < mX - 1 - dstar)
    (hz_lo : p₀ ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz ≤ p₀ + dstar) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have htxL := hx.2.1; have htyL := hy.2.1
  have hne : dstar + delta₀ - tx ≠ dstar + delta₀ - ty := by
    intro heq
    have h1 := onXL_at hn hx
    have hidx : (⟨dstar + delta₀ - tx, by omega⟩ : Fin mX) = ⟨dstar + delta₀ - ty, by omega⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [hidx, onXL_at hn hy] at h1; exact hxy (sym_col_inj_r h1.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact aaa_two_xl_one_r_ord hn hp0_pos hp0_lt hfm0 hxy hxz hyz hx hx_le hy hy_le hz hz_lt hz_lo hz_hi hlt
  · exact aaa_two_xl_one_r_ord hn hp0_pos hp0_lt hfm0 hxy.symm hyz hxz hy hy_le hx hx_le hz hz_lt hz_lo hz_hi hgt

private theorem aaa_one_xl_two_r_ord {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_le : dstar + delta₀ - tx ≤ dstar)
    (hy : FullOnR X Y dstar delta₀ y ty) (hy_lt : dstar + delta₀ + ty < mX - 1 - dstar)
    (hy_lo : p₀ ≤ dstar + delta₀ + ty) (hy_hi : dstar + delta₀ + ty ≤ p₀ + dstar)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lt : dstar + delta₀ + tz < mX - 1 - dstar)
    (hz_lo : p₀ ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz ≤ p₀ + dstar)
    (hlt_yz : ty < tz) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have htx1 := hx.1; have htxL := hx.2.1
  have hRy := fullOnR_to_onR hy; have hRz := fullOnR_to_onR hz
  let ix := dstar + delta₀ - tx; let ky := dstar + delta₀ + ty - p₀; let kz := dstar + delta₀ + tz - p₀
  have hdiff : tz - ty = kz - ky := by omega
  have hxy_ne : ix ≠ ky := by
    intro heq
    have h1 := onXL_at hn hx; have h2 := hfm0 ky (by omega)
    have hidx : (⟨ky + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + ty, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn hRy (by omega)] at h2
    have hidx2 : (⟨ix, by omega⟩ : Fin mX) = ⟨ky, by omega⟩ := Fin.ext (by dsimp; exact heq)
    rw [hidx2, h2] at h1; exact hxy (sym_col_inj_r h1.symm)
  have hxz_ne : ix ≠ kz := by
    intro heq
    have h1 := onXL_at hn hx; have h2 := hfm0 kz (by omega)
    have hidx : (⟨kz + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + tz, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn hRz (by omega)] at h2
    have hidx2 : (⟨ix, by omega⟩ : Fin mX) = ⟨kz, by omega⟩ := Fin.ext (by dsimp; exact heq)
    rw [hidx2, h2] at h1; exact hxz (sym_col_inj_r h1.symm)
  have hR := fullOnR_two_close_X hn hy hz (by omega) (by omega) hlt_yz (by omega)
  rw [hdiff] at hR
  rcases Nat.lt_or_gt_of_ne hxy_ne with hxy_lt | hxy_gt
  · have h1 := xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_le hy hy_lt hy_lo hy_hi hxy_lt
    have h2 := xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_le hz hz_lt hz_lo hz_hi (by omega)
    have hidx : kz - ix = (ky - ix) + (kz - ky) := by omega
    rw [hidx] at h2
    exact vcore_a_1xl_2r_lt h1 h2 hR hxz
  · rcases Nat.lt_or_gt_of_ne hxz_ne with hxz_lt | hxz_gt
    · have h1 := xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_le hy hy_lt hy_lo hy_hi hxy_gt
      have h2 := xl1_r2_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_le hz hz_lt hz_lo hz_hi hxz_lt
      have hidx : kz - ky = (ix - ky) + (kz - ix) := by omega
      rw [hidx] at hR
      exact vcore_a_1xl_2r_mid h1 h2 hR hyz
    · have h1 := xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_le hz hz_lt hz_lo hz_hi hxz_gt
      have h2 := xl1_r2_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_le hy hy_lt hy_lo hy_hi hxy_gt
      have hidx : ix - ky = (ix - kz) + (kz - ky) := by omega
      rw [hidx] at h2
      exact vcore_a_1xl_2r_gt h1 h2 hR hxy

private theorem aaa_one_xl_two_r {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_le : dstar + delta₀ - tx ≤ dstar)
    (hy : FullOnR X Y dstar delta₀ y ty) (hy_lt : dstar + delta₀ + ty < mX - 1 - dstar)
    (hy_lo : p₀ ≤ dstar + delta₀ + ty) (hy_hi : dstar + delta₀ + ty ≤ p₀ + dstar)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lt : dstar + delta₀ + tz < mX - 1 - dstar)
    (hz_lo : p₀ ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz ≤ p₀ + dstar) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have hRy := fullOnR_to_onR hy; have hRz := fullOnR_to_onR hz
  have hne : ty ≠ tz := by
    intro heq; subst heq; have h1 := onR_at_X hn hRy (by omega)
    rw [onR_at_X hn hRz (by omega)] at h1; exact hyz (sym_col_inj_r h1.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact aaa_one_xl_two_r_ord hn hp0_pos hp0_lt hfm0 hxy hxz hyz hx hx_le hy hy_lt hy_lo hy_hi hz hz_lt hz_lo hz_hi hlt
  · exact aaa_one_xl_two_r_ord hn hp0_pos hp0_lt hfm0 hxz hxy hyz.symm hx hx_le hz hz_lt hz_lo hz_hi hy hy_lt hy_lo hy_hi hgt

private theorem noshort_aaa_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : A1aBucketA X Y dstar delta₀ p₀ a)
    (hb : A1aBucketA X Y dstar delta₀ p₀ b)
    (hc : A1aBucketA X Y dstar delta₀ p₀ c) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  rcases ha with ⟨ta, hXLa, hta_le⟩ | ⟨ta, hFa, hta_lt, hta_lo, hta_hi⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_le⟩ | ⟨tb, hFb, htb_lt, htb_lo, htb_hi⟩ <;>
  rcases hc with ⟨tc, hXLc, htc_le⟩ | ⟨tc, hFc, htc_lt, htc_lo, htc_hi⟩
  · have := hXLa.2.1; have := hXLb.2.1; have := hXLc.2.1
    exact onXL_3_contra hn hab hac hbc hXLa hXLb hXLc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · exact aaa_two_xl_one_r hn hp0_pos hp0_lt hfm0 hab hac hbc hXLa hta_le hXLb htb_le hFc htc_lt htc_lo htc_hi
  · exact aaa_two_xl_one_r hn hp0_pos hp0_lt hfm0 hac hab hbc.symm hXLa hta_le hXLc htc_le hFb htb_lt htb_lo htb_hi
  · exact aaa_one_xl_two_r hn hp0_pos hp0_lt hfm0 hab hac hbc hXLa hta_le hFb htb_lt htb_lo htb_hi hFc htc_lt htc_lo htc_hi
  · exact aaa_two_xl_one_r hn hp0_pos hp0_lt hfm0 hbc hab.symm hac.symm hXLb htb_le hXLc htc_le hFa hta_lt hta_lo hta_hi
  · exact aaa_one_xl_two_r hn hp0_pos hp0_lt hfm0 hab.symm hbc hac hXLb htb_le hFa hta_lt hta_lo hta_hi hFc htc_lt htc_lo htc_hi
  · exact aaa_one_xl_two_r hn hp0_pos hp0_lt hfm0 hac.symm hbc.symm hab hXLc htc_le hFa hta_lt hta_lo hta_hi hFb htb_lt htb_lo htb_hi
  · exact onR_3_contra hn hab hac hbc (fullOnR_to_onR hFa) (fullOnR_to_onR hFb) (fullOnR_to_onR hFc)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem bbb_two_xl_one_r_ord {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_lo : mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀) (hx_hi : dstar + delta₀ - tx + p₀ ≤ mX - 1)
    (hy : OnXL X Y dstar delta₀ y ty) (hy_gt : dstar < dstar + delta₀ - ty)
    (_hy_lo : mX - 1 - dstar ≤ dstar + delta₀ - ty + p₀) (hy_hi : dstar + delta₀ - ty + p₀ ≤ mX - 1)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lo : mX - 1 - dstar ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz < mX)
    (hlt_xy : dstar + delta₀ - tx < dstar + delta₀ - ty) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have htx1 := hx.1; have htxL := hx.2.1; have hty1 := hy.1; have htyL := hy.2.1
  have hRz := fullOnR_to_onR hz
  have hsafe : OnXR X Y dstar delta₀ z tz ∨ tz + dstar ≤ mY - 1 - dstar := hz.elim Or.inl (fun hY => Or.inr hY.2)
  let kx := dstar + delta₀ - tx + p₀; let ky := dstar + delta₀ - ty + p₀; let iz := dstar + delta₀ + tz
  have hdiff : tx - ty = ky - kx := by omega
  have hx_ne : kx ≠ iz := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - tx) (by omega)
    have hidx : (⟨kx, by omega⟩ : Fin mX) = ⟨iz, hz_hi⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hx, hidx, onR_at_X hn hRz (by omega)] at h1; exact hxz (sym_col_inj_r h1)
  have hy_ne : ky ≠ iz := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - ty) (by omega)
    have hidx : (⟨ky, by omega⟩ : Fin mX) = ⟨iz, hz_hi⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hy, hidx, onR_at_X hn hRz (by omega)] at h1; exact hyz (sym_col_inj_r h1)
  have hL := onXL_two_close hn hy hx (by omega) (by omega)
  rw [hdiff] at hL
  rcases Nat.lt_or_gt_of_ne hy_ne with hyz_lt | hyz_gt
  · have h1 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz hz_hi (by omega) (by omega)
    have h2 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hy hy_gt hRz hz_hi hyz_lt (by omega)
    have hidx : iz - kx = (iz - ky) + (ky - kx) := by omega
    rw [hidx] at h1
    exact vcore_2r_pair_contra_lt h2 h1 hL hxz
  · rcases Nat.lt_or_gt_of_ne hx_ne with hxz_lt | hxz_gt
    · have h1 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz hz_hi hxz_lt (by omega)
      have h2 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hy hy_gt hRz hz_hi (by omega) hyz_gt (by omega)
        (hsafe.elim Or.inl (fun h => Or.inr (Or.inl h)))
      have hidx : ky - kx = (iz - kx) + (ky - iz) := by omega
      rw [hidx] at hL
      exact vcore_2r_pair_contra_mid h1 h2 hL hxy
    · have h1 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz hz_hi (by omega) hxz_gt (by omega)
        (hsafe.elim Or.inl (fun h => Or.inr (Or.inl h)))
      have h2 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hy hy_gt hRz hz_hi (by omega) hyz_gt (by omega)
        (hsafe.elim Or.inl (fun h => Or.inr (Or.inl h)))
      have hidx : ky - iz = (kx - iz) + (ky - kx) := by omega
      rw [hidx] at h2
      exact vcore_2r_pair_contra_gt h1 h2 hL hxz

private theorem bbb_two_xl_one_r {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_lo : mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀) (hx_hi : dstar + delta₀ - tx + p₀ ≤ mX - 1)
    (hy : OnXL X Y dstar delta₀ y ty) (hy_gt : dstar < dstar + delta₀ - ty)
    (_hy_lo : mX - 1 - dstar ≤ dstar + delta₀ - ty + p₀) (hy_hi : dstar + delta₀ - ty + p₀ ≤ mX - 1)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lo : mX - 1 - dstar ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz < mX) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have htxL := hx.2.1; have htyL := hy.2.1
  have hne : dstar + delta₀ - tx ≠ dstar + delta₀ - ty := by
    intro heq
    have h1 := onXL_at hn hx
    have hidx : (⟨dstar + delta₀ - tx, by omega⟩ : Fin mX) = ⟨dstar + delta₀ - ty, by omega⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [hidx, onXL_at hn hy] at h1; exact hxy (sym_col_inj_r h1.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact bbb_two_xl_one_r_ord hn hp0_pos hp0_lt hfm0 hxy hxz hyz hx hx_gt hx_lo hx_hi hy hy_gt _hy_lo hy_hi hz hz_lo hz_hi hlt
  · exact bbb_two_xl_one_r_ord hn hp0_pos hp0_lt hfm0 hxy.symm hyz hxz hy hy_gt _hy_lo hy_hi hx hx_gt hx_lo hx_hi hz hz_lo hz_hi hgt

private theorem bbb_one_xl_two_r_ord {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_lo : mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀) (hx_hi : dstar + delta₀ - tx + p₀ ≤ mX - 1)
    (hy : FullOnR X Y dstar delta₀ y ty) (hy_lo : mX - 1 - dstar ≤ dstar + delta₀ + ty) (hy_hi : dstar + delta₀ + ty < mX)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lo : mX - 1 - dstar ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz < mX)
    (hlt_yz : ty < tz) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have htx1 := hx.1; have htxL := hx.2.1
  have hRy := fullOnR_to_onR hy; have hRz := fullOnR_to_onR hz
  have hsafey : OnXR X Y dstar delta₀ y ty ∨ ty + dstar ≤ mY - 1 - dstar ∨
      dstar + delta₀ - tx + p₀ ≤ delta₀ + mY - 1 := hy.elim Or.inl (fun hY => Or.inr (Or.inl hY.2))
  have hsafez : OnXR X Y dstar delta₀ z tz ∨ tz + dstar ≤ mY - 1 - dstar ∨
      dstar + delta₀ - tx + p₀ ≤ delta₀ + mY - 1 := hz.elim Or.inl (fun hY => Or.inr (Or.inl hY.2))
  let kx := dstar + delta₀ - tx + p₀; let iy := dstar + delta₀ + ty; let iz := dstar + delta₀ + tz
  have hdiff : tz - ty = iz - iy := by omega
  have hxy_ne : kx ≠ iy := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - tx) (by omega)
    have hidx : (⟨kx, by omega⟩ : Fin mX) = ⟨iy, hy_hi⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hx, hidx, onR_at_X hn hRy (by omega)] at h1; exact hxy (sym_col_inj_r h1)
  have hxz_ne : kx ≠ iz := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - tx) (by omega)
    have hidx : (⟨kx, by omega⟩ : Fin mX) = ⟨iz, hz_hi⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hx, hidx, onR_at_X hn hRz (by omega)] at h1; exact hxz (sym_col_inj_r h1)
  have hR := fullOnR_two_close_X hn hy hz (by omega) (by omega) hlt_yz (by omega)
  rw [hdiff] at hR
  rcases Nat.lt_or_gt_of_ne hxy_ne with hxy_lt | hxy_gt
  · have h1 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRy hy_hi hxy_lt (by omega)
    have h2 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz hz_hi (by omega) (by omega)
    have hidx : iz - kx = (iy - kx) + (iz - iy) := by omega
    rw [hidx] at h2
    exact vcore_1xl_2r_lt h1 h2 hR hxy
  · rcases Nat.lt_or_gt_of_ne hxz_ne with hxz_lt | hxz_gt
    · have h1 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRy hy_hi (by omega) hxy_gt (by omega) hsafey
      have h2 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz hz_hi hxz_lt (by omega)
      have hidx : iz - iy = (kx - iy) + (iz - kx) := by omega
      rw [hidx] at hR
      exact vcore_1xl_2r_mid h1 h2 hR hyz
    · have h1 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz hz_hi (by omega) hxz_gt (by omega) hsafez
      have h2 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRy hy_hi (by omega) hxy_gt (by omega) hsafey
      have hidx : kx - iy = (kx - iz) + (iz - iy) := by omega
      rw [hidx] at h2
      exact vcore_1xl_2r_gt h1 h2 hR hyz

private theorem bbb_one_xl_two_r {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_lo : mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀) (hx_hi : dstar + delta₀ - tx + p₀ ≤ mX - 1)
    (hy : FullOnR X Y dstar delta₀ y ty) (hy_lo : mX - 1 - dstar ≤ dstar + delta₀ + ty) (hy_hi : dstar + delta₀ + ty < mX)
    (hz : FullOnR X Y dstar delta₀ z tz) (hz_lo : mX - 1 - dstar ≤ dstar + delta₀ + tz) (hz_hi : dstar + delta₀ + tz < mX) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have hRy := fullOnR_to_onR hy; have hRz := fullOnR_to_onR hz
  have hne : ty ≠ tz := by
    intro heq; subst heq; have h1 := onR_at_X hn hRy (by omega)
    rw [onR_at_X hn hRz (by omega)] at h1; exact hyz (sym_col_inj_r h1.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact bbb_one_xl_two_r_ord hn hp0_pos hp0_lt hfm0 hxy hxz hyz hx hx_gt hx_lo hx_hi hy hy_lo hy_hi hz hz_lo hz_hi hlt
  · exact bbb_one_xl_two_r_ord hn hp0_pos hp0_lt hfm0 hxz hxy hyz.symm hx hx_gt hx_lo hx_hi hz hz_lo hz_hi hy hy_lo hy_hi hgt

private theorem noshort_bbb_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : A1aBucketB X Y dstar delta₀ p₀ a)
    (hb : A1aBucketB X Y dstar delta₀ p₀ b)
    (hc : A1aBucketB X Y dstar delta₀ p₀ c) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  rcases ha with ⟨ta, hXLa, hta_gt, hta_lo, hta_hi⟩ | ⟨ta, hFa, hta_lo, hta_hi⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_gt, htb_lo, htb_hi⟩ | ⟨tb, hFb, htb_lo, htb_hi⟩ <;>
  rcases hc with ⟨tc, hXLc, htc_gt, htc_lo, htc_hi⟩ | ⟨tc, hFc, htc_lo, htc_hi⟩
  · have := hXLa.2.1; have := hXLb.2.1; have := hXLc.2.1
    exact onXL_3_contra hn hab hac hbc hXLa hXLb hXLc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · exact bbb_two_xl_one_r hn hp0_pos hp0_lt hfm0 hab hac hbc hXLa hta_gt hta_lo hta_hi hXLb htb_gt htb_lo htb_hi hFc htc_lo htc_hi
  · exact bbb_two_xl_one_r hn hp0_pos hp0_lt hfm0 hac hab hbc.symm hXLa hta_gt hta_lo hta_hi hXLc htc_gt htc_lo htc_hi hFb htb_lo htb_hi
  · exact bbb_one_xl_two_r hn hp0_pos hp0_lt hfm0 hab hac hbc hXLa hta_gt hta_lo hta_hi hFb htb_lo htb_hi hFc htc_lo htc_hi
  · exact bbb_two_xl_one_r hn hp0_pos hp0_lt hfm0 hbc hab.symm hac.symm hXLb htb_gt htb_lo htb_hi hXLc htc_gt htc_lo htc_hi hFa hta_lo hta_hi
  · exact bbb_one_xl_two_r hn hp0_pos hp0_lt hfm0 hab.symm hbc hac hXLb htb_gt htb_lo htb_hi hFa hta_lo hta_hi hFc htc_lo htc_hi
  · exact bbb_one_xl_two_r hn hp0_pos hp0_lt hfm0 hac.symm hbc.symm hab hXLc htc_gt htc_lo htc_hi hFa hta_lo hta_hi hFb htb_lo htb_hi
  · exact onR_3_contra hn hab hac hbc (fullOnR_to_onR hFa) (fullOnR_to_onR hFb) (fullOnR_to_onR hFc)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem ccc_two_xl_one_r_ord {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_nB : ¬ (mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀ ∧ dstar + delta₀ - tx + p₀ ≤ mX - 1))
    (hx_lo : delta₀ + mY - 1 - dstar ≤ dstar + delta₀ - tx + p₀)
    (hx_hi : dstar + delta₀ - tx + p₀ ≤ delta₀ + mY - 1) (hx_mX : dstar + delta₀ - tx + p₀ < mX)
    (hy : OnXL X Y dstar delta₀ y ty) (hy_gt : dstar < dstar + delta₀ - ty)
    (hy_lo : delta₀ + mY - 1 - dstar ≤ dstar + delta₀ - ty + p₀)
    (hy_hi : dstar + delta₀ - ty + p₀ ≤ delta₀ + mY - 1) (hy_mX : dstar + delta₀ - ty + p₀ < mX)
    (hz : OnYR X Y dstar delta₀ z tz ∨
      (OnXR X Y dstar delta₀ z tz ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + tz ∧ dstar + delta₀ + tz < mX)))
    (_hz_lo : mY - 1 - dstar ≤ dstar + tz) (hz_hi : dstar + tz ≤ mY - 1)
    (hlt_xy : dstar + delta₀ - tx < dstar + delta₀ - ty) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have htx1 := hx.1; have htxL := hx.2.1; have hty1 := hy.1; have htyL := hy.2.1
  have hRz : OnR X Y dstar delta₀ z tz := hz.elim Or.inr (fun h => Or.inl h.1)
  have htz_bd : dstar + delta₀ + tz < mX := by omega
  let kx := dstar + delta₀ - tx + p₀; let ky := dstar + delta₀ - ty + p₀; let iz := dstar + delta₀ + tz
  have hdiff : tx - ty = ky - kx := by omega
  have hx_ne : kx ≠ iz := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - tx) (by omega)
    have hidx : (⟨kx, by omega⟩ : Fin mX) = ⟨iz, htz_bd⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hx, hidx, onR_at_X hn hRz (by omega)] at h1; exact hxz (sym_col_inj_r h1)
  have hy_ne : ky ≠ iz := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - ty) (by omega)
    have hidx : (⟨ky, by omega⟩ : Fin mX) = ⟨iz, htz_bd⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hy, hidx, onR_at_X hn hRz (by omega)] at h1; exact hyz (sym_col_inj_r h1)
  have hL := onXL_two_close hn hy hx (by omega) (by omega)
  rw [hdiff] at hL
  rcases Nat.lt_or_gt_of_ne hy_ne with hyz_lt | hyz_gt
  · have h1 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz htz_bd (by omega) (by omega)
    have h2 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hy hy_gt hRz htz_bd hyz_lt (by omega)
    have hidx : iz - kx = (iz - ky) + (ky - kx) := by omega
    rw [hidx] at h1
    exact vcore_2r_pair_contra_lt h2 h1 hL hxz
  · rcases Nat.lt_or_gt_of_ne hx_ne with hxz_lt | hxz_gt
    · have h1 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz htz_bd hxz_lt (by omega)
      have h2 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hy hy_gt hRz htz_bd hy_mX hyz_gt (by omega) (Or.inr (Or.inr hy_hi))
      have hidx : ky - kx = (iz - kx) + (ky - iz) := by omega
      rw [hidx] at hL
      exact vcore_2r_pair_contra_mid h1 h2 hL hxy
    · have h1 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz htz_bd hx_mX hxz_gt (by omega) (Or.inr (Or.inr hx_hi))
      have h2 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hy hy_gt hRz htz_bd hy_mX hyz_gt (by omega) (Or.inr (Or.inr hy_hi))
      have hidx : ky - iz = (kx - iz) + (ky - kx) := by omega
      rw [hidx] at h2
      exact vcore_2r_pair_contra_gt h1 h2 hL hxz

private theorem ccc_two_xl_one_r {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_nB : ¬ (mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀ ∧ dstar + delta₀ - tx + p₀ ≤ mX - 1))
    (hx_lo : delta₀ + mY - 1 - dstar ≤ dstar + delta₀ - tx + p₀)
    (hx_hi : dstar + delta₀ - tx + p₀ ≤ delta₀ + mY - 1) (hx_mX : dstar + delta₀ - tx + p₀ < mX)
    (hy : OnXL X Y dstar delta₀ y ty) (hy_gt : dstar < dstar + delta₀ - ty)
    (hy_nB : ¬ (mX - 1 - dstar ≤ dstar + delta₀ - ty + p₀ ∧ dstar + delta₀ - ty + p₀ ≤ mX - 1))
    (hy_lo : delta₀ + mY - 1 - dstar ≤ dstar + delta₀ - ty + p₀)
    (hy_hi : dstar + delta₀ - ty + p₀ ≤ delta₀ + mY - 1) (hy_mX : dstar + delta₀ - ty + p₀ < mX)
    (hz : OnYR X Y dstar delta₀ z tz ∨
      (OnXR X Y dstar delta₀ z tz ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + tz ∧ dstar + delta₀ + tz < mX)))
    (_hz_lo : mY - 1 - dstar ≤ dstar + tz) (hz_hi : dstar + tz ≤ mY - 1) : False := by
  have hmX := hn.hmX; have hdelta_le := hn.hdelta_le
  have htxL := hx.2.1; have htyL := hy.2.1
  have hne : dstar + delta₀ - tx ≠ dstar + delta₀ - ty := by
    intro heq
    have h1 := onXL_at hn hx
    have hidx : (⟨dstar + delta₀ - tx, by omega⟩ : Fin mX) = ⟨dstar + delta₀ - ty, by omega⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [hidx, onXL_at hn hy] at h1; exact hxy (sym_col_inj_r h1.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ccc_two_xl_one_r_ord hn hp0_pos hp0_lt hfm0 hxy hxz hyz hx hx_gt hx_nB hx_lo hx_hi hx_mX
      hy hy_gt hy_lo hy_hi hy_mX hz _hz_lo hz_hi hlt
  · exact ccc_two_xl_one_r_ord hn hp0_pos hp0_lt hfm0 hxy.symm hyz hxz hy hy_gt hy_nB hy_lo hy_hi hy_mX
      hx hx_gt hx_lo hx_hi hx_mX hz _hz_lo hz_hi hgt

private theorem ccc_one_xl_two_r_ord {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_nB : ¬ (mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀ ∧ dstar + delta₀ - tx + p₀ ≤ mX - 1))
    (hx_lo : delta₀ + mY - 1 - dstar ≤ dstar + delta₀ - tx + p₀)
    (hx_hi : dstar + delta₀ - tx + p₀ ≤ delta₀ + mY - 1) (hx_mX : dstar + delta₀ - tx + p₀ < mX)
    (hy : OnYR X Y dstar delta₀ y ty ∨
      (OnXR X Y dstar delta₀ y ty ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + ty ∧ dstar + delta₀ + ty < mX)))
    (hy_lo : mY - 1 - dstar ≤ dstar + ty) (hy_hi : dstar + ty ≤ mY - 1)
    (hz : OnYR X Y dstar delta₀ z tz ∨
      (OnXR X Y dstar delta₀ z tz ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + tz ∧ dstar + delta₀ + tz < mX)))
    (_hz_lo : mY - 1 - dstar ≤ dstar + tz) (hz_hi : dstar + tz ≤ mY - 1)
    (hlt_yz : ty < tz) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have htx1 := hx.1; have htxL := hx.2.1
  have hRy : OnR X Y dstar delta₀ y ty := hy.elim Or.inr (fun h => Or.inl h.1)
  have hRz : OnR X Y dstar delta₀ z tz := hz.elim Or.inr (fun h => Or.inl h.1)
  have hty_bd : dstar + delta₀ + ty < mX := by omega
  have htz_bd : dstar + delta₀ + tz < mX := by omega
  let kx := dstar + delta₀ - tx + p₀; let iy := dstar + delta₀ + ty; let iz := dstar + delta₀ + tz
  have hdiff : tz - ty = iz - iy := by omega
  have hxy_ne : kx ≠ iy := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - tx) (by omega)
    have hidx : (⟨kx, by omega⟩ : Fin mX) = ⟨iy, hty_bd⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hx, hidx, onR_at_X hn hRy (by omega)] at h1; exact hxy (sym_col_inj_r h1)
  have hxz_ne : kx ≠ iz := by
    intro heq
    have h1 := hfm0 (dstar + delta₀ - tx) (by omega)
    have hidx : (⟨kx, by omega⟩ : Fin mX) = ⟨iz, htz_bd⟩ := Fin.ext (by dsimp; exact heq)
    rw [onXL_at hn hx, hidx, onR_at_X hn hRz (by omega)] at h1; exact hxz (sym_col_inj_r h1)
  have hR := cp_r_two_close hn hy hz (by omega) (by omega) hlt_yz (by omega)
  rw [hdiff] at hR
  rcases Nat.lt_or_gt_of_ne hxy_ne with hxy_lt | hxy_gt
  · have h1 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRy hty_bd hxy_lt (by omega)
    have h2 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz htz_bd (by omega) (by omega)
    have hidx : iz - kx = (iy - kx) + (iz - iy) := by omega
    rw [hidx] at h2
    exact vcore_1xl_2r_lt h1 h2 hR hxy
  · rcases Nat.lt_or_gt_of_ne hxz_ne with hxz_lt | hxz_gt
    · have h1 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRy hty_bd hx_mX hxy_gt (by omega) (Or.inr (Or.inr hx_hi))
      have h2 := xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz htz_bd hxz_lt (by omega)
      have hidx : iz - iy = (kx - iy) + (iz - kx) := by omega
      rw [hidx] at hR
      exact vcore_1xl_2r_mid h1 h2 hR hyz
    · have h1 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRz htz_bd hx_mX hxz_gt (by omega) (Or.inr (Or.inr hx_hi))
      have h2 := xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hx hx_gt hRy hty_bd hx_mX hxy_gt (by omega) (Or.inr (Or.inr hx_hi))
      have hidx : kx - iy = (kx - iz) + (iz - iy) := by omega
      rw [hidx] at h2
      exact vcore_1xl_2r_gt h1 h2 hR hyz

private theorem ccc_one_xl_two_r {mX mY q dstar delta₀ p₀ tx ty tz : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : OnXL X Y dstar delta₀ x tx) (hx_gt : dstar < dstar + delta₀ - tx)
    (hx_nB : ¬ (mX - 1 - dstar ≤ dstar + delta₀ - tx + p₀ ∧ dstar + delta₀ - tx + p₀ ≤ mX - 1))
    (hx_lo : delta₀ + mY - 1 - dstar ≤ dstar + delta₀ - tx + p₀)
    (hx_hi : dstar + delta₀ - tx + p₀ ≤ delta₀ + mY - 1) (hx_mX : dstar + delta₀ - tx + p₀ < mX)
    (hy : OnYR X Y dstar delta₀ y ty ∨
      (OnXR X Y dstar delta₀ y ty ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + ty ∧ dstar + delta₀ + ty < mX)))
    (hy_lo : mY - 1 - dstar ≤ dstar + ty) (hy_hi : dstar + ty ≤ mY - 1)
    (hz : OnYR X Y dstar delta₀ z tz ∨
      (OnXR X Y dstar delta₀ z tz ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + tz ∧ dstar + delta₀ + tz < mX)))
    (_hz_lo : mY - 1 - dstar ≤ dstar + tz) (hz_hi : dstar + tz ≤ mY - 1) : False := by
  have hmY := hn.hmY
  have hRy : OnR X Y dstar delta₀ y ty := hy.elim Or.inr (fun h => Or.inl h.1)
  have hRz : OnR X Y dstar delta₀ z tz := hz.elim Or.inr (fun h => Or.inl h.1)
  have hne : ty ≠ tz := by
    intro heq; subst heq; have h1 := onR_at_Y hn hRy (by omega)
    rw [onR_at_Y hn hRz (by omega)] at h1; exact hyz (sym_col_inj_r h1.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ccc_one_xl_two_r_ord hn hp0_pos hp0_lt hfm0 hxy hxz hyz hx hx_gt hx_nB hx_lo hx_hi hx_mX hy hy_lo hy_hi hz _hz_lo hz_hi hlt
  · exact ccc_one_xl_two_r_ord hn hp0_pos hp0_lt hfm0 hxz hxy hyz.symm hx hx_gt hx_nB hx_lo hx_hi hx_mX hz _hz_lo hz_hi hy hy_lo hy_hi hgt

private theorem noshort_ccc_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : A1aBucketC X Y dstar delta₀ p₀ a)
    (hb : A1aBucketC X Y dstar delta₀ p₀ b)
    (hc : A1aBucketC X Y dstar delta₀ p₀ c) : False := by
  have hmY := hn.hmY
  rcases ha with ⟨ta, hXLa, hta_gt, hta_nB, hta_lo, hta_hi, hta_mX⟩ | ⟨ta, hCa, hta_lo, hta_hi⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_gt, htb_nB, htb_lo, htb_hi, htb_mX⟩ | ⟨tb, hCb, htb_lo, htb_hi⟩ <;>
  rcases hc with ⟨tc, hXLc, htc_gt, htc_nB, htc_lo, htc_hi, htc_mX⟩ | ⟨tc, hCc, htc_lo, htc_hi⟩
  · have := hXLa.2.1; have := hXLb.2.1; have := hXLc.2.1
    exact onXL_3_contra hn hab hac hbc hXLa hXLb hXLc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · exact ccc_two_xl_one_r hn hp0_pos hp0_lt hfm0 hab hac hbc hXLa hta_gt hta_nB hta_lo hta_hi hta_mX
      hXLb htb_gt htb_nB htb_lo htb_hi htb_mX hCc htc_lo htc_hi
  · exact ccc_two_xl_one_r hn hp0_pos hp0_lt hfm0 hac hab hbc.symm hXLa hta_gt hta_nB hta_lo hta_hi hta_mX
      hXLc htc_gt htc_nB htc_lo htc_hi htc_mX hCb htb_lo htb_hi
  · exact ccc_one_xl_two_r hn hp0_pos hp0_lt hfm0 hab hac hbc hXLa hta_gt hta_nB hta_lo hta_hi hta_mX
      hCb htb_lo htb_hi hCc htc_lo htc_hi
  · exact ccc_two_xl_one_r hn hp0_pos hp0_lt hfm0 hbc hab.symm hac.symm hXLb htb_gt htb_nB htb_lo htb_hi htb_mX
      hXLc htc_gt htc_nB htc_lo htc_hi htc_mX hCa hta_lo hta_hi
  · exact ccc_one_xl_two_r hn hp0_pos hp0_lt hfm0 hab.symm hbc hac hXLb htb_gt htb_nB htb_lo htb_hi htb_mX
      hCa hta_lo hta_hi hCc htc_lo htc_hi
  · exact ccc_one_xl_two_r hn hp0_pos hp0_lt hfm0 hac.symm hbc.symm hab hXLc htc_gt htc_nB htc_lo htc_hi htc_mX
      hCa hta_lo hta_hi hCb htb_lo htb_hi
  · have hRa : OnR X Y dstar delta₀ a ta := hCa.elim Or.inr (fun h => Or.inl h.1)
    have hRb : OnR X Y dstar delta₀ b tb := hCb.elim Or.inr (fun h => Or.inl h.1)
    have hRc : OnR X Y dstar delta₀ c tc := hCc.elim Or.inr (fun h => Or.inl h.1)
    exact onR_3_contra hn hab hac hbc hRa hRb hRc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem noshort_aacc_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ c₁' c₂' : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : a₁ ≠ a₂) (hc : c₁' ≠ c₂') (h11 : a₁ ≠ c₁') (h12 : a₁ ≠ c₂') (h21 : a₂ ≠ c₁') (h22 : a₂ ≠ c₂')
    (ha1 : A1aBucketA X Y dstar delta₀ p₀ a₁) (ha2 : A1aBucketA X Y dstar delta₀ p₀ a₂)
    (hc1 : A1aBucketC X Y dstar delta₀ p₀ c₁') (hc2 : A1aBucketC X Y dstar delta₀ p₀ c₂') : False := by
  rcases a_pair_vcore hn hp0_pos hp0_lt hfm0 ha ha1 ha2 with ⟨d₁, x₁, y₁, hx, hv1⟩
  rcases c_pair_vcore hn hp0_pos hp0_lt hfm0 hc hc1 hc2 with ⟨d₂, x₂, y₂, hy, hv2⟩
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vcore_22_any_contra hv1 hv2 h11 h12 h21 h22
  · exact vcore_22_any_contra hv1 hv2 h12 h11 h22 h21
  · exact vcore_22_any_contra hv1 hv2 h21 h22 h11 h12
  · exact vcore_22_any_contra hv1 hv2 h22 h21 h12 h11

private theorem a1a_slot_Y_of_col {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    {j : Nat} (hj_lt : j < mY) (hYj : Y ⟨j, hj_lt⟩ = .col x) :
    A1aSlot mX mY dstar delta₀ p₀ (.inr ⟨j, hj_lt⟩) := by
  apply rect_caseA1a_reach2 hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 (.inr ⟨j, hj_lt⟩)
  apply hn.hreach (.inr ⟨j, hj_lt⟩)
  change Y ⟨j, hj_lt⟩ = .col c₀ ∨ Y ⟨j, hj_lt⟩ = .col c₁ ∨
    Y ⟨j, hj_lt⟩ = .col c₂ ∨ Y ⟨j, hj_lt⟩ = .col c₃
  rcases hx_mem with rfl | rfl | rfl | rfl
  · exact Or.inl hYj
  · exact Or.inr (Or.inl hYj)
  · exact Or.inr (Or.inr (Or.inl hYj))
  · exact Or.inr (Or.inr (Or.inr hYj))

private theorem a1a_slot_inr_br3_of_lt {mX mY q dstar delta₀ p₀ r : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hr1 : 1 ≤ r) (hrd : r ≤ dstar) (hr_lt : dstar + r < mY - 1 - dstar)
    (hslot : A1aSlot mX mY dstar delta₀ p₀ (.inr ⟨dstar + r, by have := hn.hmY; omega⟩)) :
    p₀ ≤ delta₀ + (dstar + r) ∧ delta₀ + (dstar + r) ≤ p₀ + dstar := by
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  dsimp [A1aSlot] at hslot
  rcases hslot with h1 | h2 | h3 | h4 | h5
  · omega
  · omega
  · exact h3
  · exact ⟨by omega, by omega⟩
  · exfalso; omega

private structure AnchorX {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar : Nat) (a : Fin q) (ka : Nat) : Prop where
  hmX : 2 * dstar + 1 ≤ mX
  hmY : 2 * dstar + 1 ≤ mY
  hka_le : ka ≤ dstar
  hX : X ⟨ka, by have := hmX; have := hka_le; omega⟩ = .col a
  hpos : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hjd : j ≤ dstar),
    X ⟨ka + j, by have := hmX; have := hka_le; omega⟩ = Y ⟨dstar + j, by have := hmY; omega⟩
  hneg : ∀ (j : Nat) (_hj1 : 1 ≤ j) (hjk : j ≤ ka),
    X ⟨ka - j, by have := hmX; have := hka_le; omega⟩ = Y ⟨dstar - j, by have := hmY; omega⟩

private theorem anchorX_of_XL1 {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ha : OnXL X Y dstar delta₀ a t) (ha_le : dstar + delta₀ - t ≤ dstar) :
    AnchorX X Y dstar a (dstar + delta₀ - t) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have ht1 := ha.1; have ht2 := ha.2.1
  refine ⟨hmX, hmY, ha_le, onXL_at hn ha, ?_, ?_⟩
  · intro j hj1 hjd
    exact onXL_shift_pos hn ha hj1 hjd
  · intro j hj1 hjk
    exact onXL_shift_neg hn ha hj1 (by omega) (by omega)

private theorem anchorX_of_AR {mX mY q dstar delta₀ p₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : FullOnR X Y dstar delta₀ a t) (ha_lt : dstar + delta₀ + t < mX - 1 - dstar)
    (ha_lo : p₀ ≤ dstar + delta₀ + t) (ha_hi : dstar + delta₀ + t ≤ p₀ + dstar) :
    AnchorX X Y dstar a (dstar + delta₀ + t - p₀) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have hRa := fullOnR_to_onR ha
  have hta := onR_pos hRa
  refine ⟨hmX, hmY, by omega, ?_, ?_, ?_⟩
  · have h := hfm0 (dstar + delta₀ + t - p₀) (by omega)
    have hidx : (⟨dstar + delta₀ + t - p₀ + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, onR_at_X hn hRa (by omega)] at h
    exact h
  · intro j hj1 hjd
    have h := hfm0 (dstar + delta₀ + t - p₀ + j) (by omega)
    have hidx : (⟨dstar + delta₀ + t - p₀ + j + p₀, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + t + j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, fullOnR_shift_pos_X hn ha hj1 hjd (by omega)] at h
    exact h
  · intro j hj1 hjk
    have h := hfm0 (dstar + delta₀ + t - p₀ - j) (by omega)
    have hidx : (⟨dstar + delta₀ + t - p₀ - j + p₀, by omega⟩ : Fin mX) =
        ⟨dstar + delta₀ + t - j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, onR_shift_neg_X hn hRa (by omega) hj1 (by omega)] at h
    exact h

private theorem vcore_r_mod_step {mY q dstar d : Nat}
    {Y : PWord mY q} {a b : Fin q}
    (hr : VcoreRightTwoClose Y dstar a b d) :
    ∀ (r : Nat) (hr1 : 1 ≤ r) (hrd : r ≤ dstar),
      ∃ (s : Nat) (hs : 1 ≤ s ∧ s ≤ d),
        Y ⟨dstar - s, by have := hr.hmY; have := hr.hd_le; have := hs.2; omega⟩ =
        Y ⟨dstar - r, by have := hr.hmY; omega⟩ := by
  intro r
  refine Nat.strongRecOn (motive := fun r => (hr1 : 1 ≤ r) → (hrd : r ≤ dstar) →
      ∃ (s : Nat) (hs : 1 ≤ s ∧ s ≤ d),
        Y ⟨dstar - s, by have := hr.hmY; have := hr.hd_le; have := hs.2; omega⟩ =
        Y ⟨dstar - r, by have := hr.hmY; omega⟩) r (fun r ih => ?_)
  intro hr1 hrd
  by_cases hle : r ≤ d
  · exact ⟨r, ⟨hr1, hle⟩, rfl⟩
  · have hmY := hr.hmY; have hdp := hr.hd_pos; have hdl := hr.hd_le
    rcases ih (r - d) (by omega) (by omega) (by omega) with ⟨s, ⟨hs1, hsd⟩, hs_eq⟩
    have hp := hr.hper (dstar - r) (by omega)
    have hidx : (⟨dstar - r + d, by omega⟩ : Fin mY) = ⟨dstar - (r - d), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hp
    exact ⟨s, ⟨hs1, hsd⟩, hs_eq.trans hp.symm⟩

private theorem vcore_l_mod_step {mY q dstar d : Nat}
    {Y : PWord mY q} {x y : Fin q}
    (hl : VcoreLeftTwoClose Y dstar x y d) :
    ∀ (s : Nat) (_hs1 : 1 ≤ s) (hsd : s ≤ dstar),
      ∃ (s' : Nat) (hs' : 1 ≤ s' ∧ s' ≤ d),
        Y ⟨dstar + s', by have := hl.hmY; have := hl.hd_le; have := hs'.2; omega⟩ =
        Y ⟨dstar + s, by have := hl.hmY; omega⟩ := by
  intro s
  refine Nat.strongRecOn (motive := fun s => (_hs1 : 1 ≤ s) → (hsd : s ≤ dstar) →
      ∃ (s' : Nat) (hs' : 1 ≤ s' ∧ s' ≤ d),
        Y ⟨dstar + s', by have := hl.hmY; have := hl.hd_le; have := hs'.2; omega⟩ =
        Y ⟨dstar + s, by have := hl.hmY; omega⟩) s (fun s ih => ?_)
  intro hs1 hsd
  by_cases hle : s ≤ d
  · exact ⟨s, ⟨hs1, hle⟩, rfl⟩
  · have hmY := hl.hmY; have hdp := hl.hd_pos; have hdl := hl.hd_le
    rcases ih (s - d) (by omega) (by omega) (by omega) with ⟨s', ⟨hs1', hsd'⟩, hs_eq⟩
    have hs := hl.hstep s (by omega) hsd
    have hidx : (⟨dstar + s - d, by omega⟩ : Fin mY) = ⟨dstar + (s - d), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hs
    exact ⟨s', ⟨hs1', hsd'⟩, hs_eq.trans hs.symm⟩

private theorem nat_bezout (c d : Nat) (hc : 0 < c) (hd : 0 < d) :
    ∃ x y : Nat, x * c = y * d + Nat.gcd c d := by
  have hmain : ∀ n : Nat, ∀ a b : Nat, a + b = n → 0 < a → 0 < b →
      ∃ x y : Nat, x * a = y * b + Nat.gcd a b := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ a b : Nat, a + b = n → 0 < a → 0 < b →
        ∃ x y : Nat, x * a = y * b + Nat.gcd a b) n (fun n ih => ?_)
    intro a b hab ha hb
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · have hsub : Nat.gcd a b = Nat.gcd a (b - a) := by
        rw [Nat.gcd_rec a b, Nat.gcd_rec a (b - a), Nat.gcd_comm (b % a) a, Nat.gcd_comm ((b - a) % a) a]
        have hm : b % a = (b - a) % a := by rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hlt)]
        rw [hm]
      rcases ih (a + (b - a)) (by omega) a (b - a) rfl ha (by omega) with ⟨x, y, hxy⟩
      refine ⟨x + y, y, ?_⟩
      rw [hsub, Nat.add_mul, hxy, Nat.mul_sub]
      have : y * a ≤ y * b := Nat.mul_le_mul_left y (Nat.le_of_lt hlt); omega
    · subst heq; refine ⟨2, 1, ?_⟩; rw [Nat.gcd_self]; omega
    · have hsub : Nat.gcd b a = Nat.gcd b (a - b) := by
        rw [Nat.gcd_rec b a, Nat.gcd_rec b (a - b), Nat.gcd_comm (a % b) b, Nat.gcd_comm ((a - b) % b) b]
        have hm : a % b = (a - b) % b := by rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hgt)]
        rw [hm]
      rcases ih (b + (a - b)) (by omega) b (a - b) rfl hb (by omega) with ⟨x, y, hxy⟩
      have hswap : (x + y) * b = y * a + Nat.gcd a b := by
        rw [Nat.gcd_comm a b, hsub, Nat.add_mul, hxy, Nat.mul_sub]
        have : y * b ≤ y * a := Nat.mul_le_mul_left y (Nat.le_of_lt hgt); omega
      let k := x + y + 1
      have hk1 : y ≤ k * b := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right k hb)
      have hk2 : x + y ≤ k * a := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right k ha)
      refine ⟨k * b - y, k * a - (x + y), ?_⟩
      rw [Nat.sub_mul, Nat.sub_mul]
      have hka : k * a * b = k * b * a := by rw [Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc]
      have h1 : y * a ≤ k * b * a := Nat.mul_le_mul_right a hk1
      have h2 : (x + y) * b ≤ k * a * b := Nat.mul_le_mul_right b hk2
      omega
  exact hmain (c + d) c d rfl hc hd

private theorem bezout_hit_lt_K {c d K r0 : Nat} (hc : 0 < c) (hd : 0 < d)
    (hgK : Nat.gcd c d ≤ K) (hKd : K ≤ d) :
    ∃ t : Nat, (r0 + t * (d - c % d)) % d < K := by
  let g := Nat.gcd c d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c hd
  rcases nat_bezout c d hc hd with ⟨x, y, hxy⟩
  let rm := r0 % g
  have hrm_lt : rm < g := Nat.mod_lt r0 hg_pos
  let q' := r0 / g
  have hq : q' * g + rm = r0 := by rw [Nat.mul_comm q' g]; exact Nat.div_add_mod r0 g
  let t := q' * x
  refine ⟨t, ?_⟩
  have htc : t * c = (q' * y) * d + q' * g := by
    dsimp [t]
    calc (q' * x) * c = q' * (x * c) := Nat.mul_assoc q' x c
      _ = q' * (y * d + g) := by rw [hxy]
      _ = q' * (y * d) + q' * g := Nat.mul_add q' (y * d) g
      _ = (q' * y) * d + q' * g := by rw [← Nat.mul_assoc q' y d]
  have hcd : (c / d) * d + c % d = c := by rw [Nat.mul_comm (c / d) d]; exact Nat.div_add_mod c d
  have hcm : c % d ≤ d := Nat.le_of_lt (Nat.mod_lt c hd)
  have h1 : t * (d - c % d) + t * c = (t + t * (c / d)) * d := by
    have ha : t * (d - c % d) + t * (c % d) = t * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcm]
    have hb : t * c = t * (c / d) * d + t * (c % d) := by
      calc t * c = t * ((c / d) * d + c % d) := by rw [hcd]
        _ = t * ((c / d) * d) + t * (c % d) := Nat.mul_add _ _ _
        _ = t * (c / d) * d + t * (c % d) := by rw [← Nat.mul_assoc]
    rw [hb, Nat.add_mul]; omega
  have hcancel : r0 + t * (d - c % d) + (q' * y) * d = rm + (t + t * (c / d)) * d := by omega
  have hmod : (r0 + t * (d - c % d)) % d = rm := by
    have hL : (r0 + t * (d - c % d) + (q' * y) * d) % d = (r0 + t * (d - c % d)) % d :=
      Nat.add_mul_mod_self_right _ _ _
    have hR : (rm + (t + t * (c / d)) * d) % d = rm := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [← hL, hcancel, hR]
  rw [hmod]; omega

private theorem vcore_r_br3_contra {mX mY q dstar delta₀ p₀ d ka : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (_hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y) (hay : a ≠ y)
    (hr : VcoreRightTwoClose Y dstar x y d)
    (hKd : p₀ - (dstar + delta₀) ≤ d)
    (hK_small : ∀ j, 1 ≤ j → j < p₀ - (dstar + delta₀) → dstar + j < mY - 1 - dstar)
    (hanch : AnchorX X Y dstar a ka) :
    ∀ (i₀ : Nat) (hi0 : i₀ < d), X ⟨i₀, by have := hn.hmX; have := hr.hd_le; omega⟩ = .col y → False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hdp := hr.hd_pos; have hdl := hr.hd_le; have hka_le := hanch.hka_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  let K := p₀ - (dstar + delta₀)
  have hK1 : 1 ≤ K := by omega
  have hKd : K ≤ d := hKd
  let k0 := ka % d
  have hk0_lt : k0 < d := Nat.mod_lt ka hdp
  let col0 : Fin q := if ka < d then a else x
  have hcol0_ne : col0 ≠ y := by
    by_cases hka_lt : ka < d
    · simpa [col0, hka_lt] using hay
    · simpa [col0, hka_lt] using hxy
  have hX_per_ka : ∀ (i : Nat) (hid : i + d < ka), X ⟨i, by omega⟩ = X ⟨i + d, by omega⟩ := by
    intro i hid
    have h1 := hanch.hneg (ka - i) (by omega) (by omega)
    have h2 := hanch.hneg (ka - (i + d)) (by omega) (by omega)
    have hp := hr.hper (dstar - (ka - i)) (by omega)
    have hidx1 : (⟨ka - (ka - i), by omega⟩ : Fin mX) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨ka - (ka - (i + d)), by omega⟩ : Fin mX) = ⟨i + d, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx3 : (⟨dstar - (ka - i) + d, by omega⟩ : Fin mY) = ⟨dstar - (ka - (i + d)), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1; rw [hidx2] at h2; rw [hidx3] at hp
    exact h1.trans (hp.trans h2.symm)
  have hX_step_ka : ∀ (i : Nat) (hika : i < ka),
      X ⟨i, by omega⟩ = X ⟨i % d, by have := Nat.mod_lt i hdp; omega⟩ := by
    intro i
    refine Nat.strongRecOn (motive := fun i => (hika : i < ka) →
        X ⟨i, by omega⟩ = X ⟨i % d, by have := Nat.mod_lt i hdp; omega⟩) i (fun i ih => ?_)
    intro hika
    by_cases hlt : i < d
    · have hm : i % d = i := Nat.mod_eq_of_lt hlt
      exact congrArg X (Fin.ext (by dsimp; exact hm.symm))
    · have hp := hX_per_ka (i - d) (by omega)
      have hidx1 : (⟨i - d + d, by omega⟩ : Fin mX) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hp
      have ih' := ih (i - d) (by omega) (by omega)
      have hm : (i - d) % d = i % d := by
        have h1 : (i - d + d) % d = i % d := congrArg (· % d) (by omega)
        rw [← h1, Nat.add_mod_right]
      have hidx2 : (⟨(i - d) % d, by have := Nat.mod_lt (i - d) hdp; omega⟩ : Fin mX) =
          ⟨i % d, by have := Nat.mod_lt i hdp; omega⟩ := Fin.ext (by dsimp; exact hm)
      rw [hidx2] at ih'
      exact hp.symm.trans ih'
  have hk0_X : X ⟨k0, by omega⟩ = .col col0 := by
    by_cases hka_lt : ka < d
    · have hm : k0 = ka := Nat.mod_eq_of_lt hka_lt
      have hidx : (⟨k0, by omega⟩ : Fin mX) = ⟨ka, by omega⟩ := Fin.ext (by dsimp; exact hm)
      rw [hidx, hanch.hX]; simp [col0, hka_lt]
    · have hka_ge : d ≤ ka := by omega
      have h1 := hX_step_ka (ka - d) (by omega)
      have hm : (ka - d) % d = k0 := by
        have hadd : (ka - d + d) % d = k0 := congrArg (· % d) (by omega)
        rw [← hadd, Nat.add_mod_right]
      have hidx : (⟨(ka - d) % d, by have := Nat.mod_lt (ka - d) hdp; omega⟩ : Fin mX) =
          ⟨k0, by omega⟩ := Fin.ext (by dsimp; exact hm)
      rw [hidx] at h1
      have hn := hanch.hneg d (by omega) hka_ge
      rw [hr.ha] at hn
      simpa [col0, hka_lt] using h1.symm.trans hn
  have hk0_pos : ∀ (j : Nat) (hj1 : 1 ≤ j) (hkj : k0 + j < d),
      X ⟨k0 + j, by omega⟩ = Y ⟨dstar + j, by omega⟩ := by
    intro j hj1 hkj
    by_cases hka_lt : ka < d
    · have hm : k0 = ka := Nat.mod_eq_of_lt hka_lt
      have hidx : (⟨k0 + j, by omega⟩ : Fin mX) = ⟨ka + j, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hanch.hpos j hj1 (by omega)
    · have hka_ge : d ≤ ka := by omega
      have hm_sub : (ka - (d - j)) % d = k0 + j := by
        have hq : (ka / d) * d + k0 = ka := by rw [Nat.mul_comm (ka / d) d]; exact Nat.div_add_mod ka d
        have hq1 : 1 ≤ ka / d := Nat.pos_of_ne_zero fun hz => by
          rw [hz, Nat.zero_mul, Nat.zero_add] at hq
          have : ka < d := by rw [← hq]; exact hk0_lt
          exact absurd this hka_lt
        have heq : ka - (d - j) = ((ka / d) - 1) * d + (k0 + j) := by
          have : (ka / d) * d = ((ka / d) - 1) * d + d := by
            have := Nat.sub_add_cancel hq1
            calc (ka / d) * d = ((ka / d - 1) + 1) * d := by rw [this]
              _ = (ka / d - 1) * d + 1 * d := Nat.add_mul _ _ _
              _ = (ka / d - 1) * d + d := by rw [Nat.one_mul]
          omega
        rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkj]
      have hs := hX_step_ka (ka - (d - j)) (by omega)
      have hidx : (⟨(ka - (d - j)) % d, by have := Nat.mod_lt (ka - (d - j)) hdp; omega⟩ : Fin mX) =
          ⟨k0 + j, by omega⟩ := Fin.ext (by dsimp; exact hm_sub)
      rw [hidx] at hs
      have hn := hanch.hneg (d - j) (by omega) (by omega)
      have hmir := hr.hmir j hj1 (by omega)
      exact hs.symm.trans (hn.trans hmir.symm)
  have hk0_neg : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k0),
      X ⟨k0 - j, by omega⟩ = Y ⟨dstar - j, by omega⟩ := by
    intro j hj1 hjk
    by_cases hka_lt : ka < d
    · have hm : k0 = ka := Nat.mod_eq_of_lt hka_lt
      have hidx : (⟨k0 - j, by omega⟩ : Fin mX) = ⟨ka - j, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hanch.hneg j hj1 (by omega)
    · have hka_ge : d ≤ ka := by omega
      have hm_sub : (ka - j) % d = k0 - j := by
        have hq : (ka / d) * d + k0 = ka := by rw [Nat.mul_comm (ka / d) d]; exact Nat.div_add_mod ka d
        have heq : ka - j = (ka / d) * d + (k0 - j) := by omega
        rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hs := hX_step_ka (ka - j) (by omega)
      have hidx : (⟨(ka - j) % d, by have := Nat.mod_lt (ka - j) hdp; omega⟩ : Fin mX) =
          ⟨k0 - j, by omega⟩ := Fin.ext (by dsimp; exact hm_sub)
      rw [hidx] at hs
      exact hs.symm.trans (hanch.hneg j hj1 (by omega))
  let c := k0 + K
  have hc1 : 1 ≤ c := by omega
  let g := Nat.gcd c d
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right c hdp
  have hgdvd_c : g ∣ c := Nat.gcd_dvd_left c d
  have hgdvd_d : g ∣ d := Nat.gcd_dvd_right c d
  by_cases hKg : K < g
  · have hcd : c ≤ d := by
      rcases hgdvd_c with ⟨qc, hqc⟩
      rcases hgdvd_d with ⟨qd, hqd⟩
      by_cases hgt : c ≤ d
      · exact hgt
      · have hlt : d < c := by omega
        have hqc_ge : qd + 1 ≤ qc := by
          by_cases hle : qd + 1 ≤ qc
          · exact hle
          · have : qc ≤ qd := by omega
            have : g * qc ≤ g * qd := Nat.mul_le_mul_left g this
            omega
        have hc_ge : d + g ≤ c := by
          calc d + g = g * qd + g * 1 := by rw [hqd, Nat.mul_one]
            _ = g * (qd + 1) := (Nat.mul_add g qd 1).symm
            _ ≤ g * qc := Nat.mul_le_mul_left g hqc_ge
            _ = c := hqc.symm
        omega
    let stepIdx (k : Nat) : Nat := if (k * c) % d = 0 then d else (k * c) % d
    have hstep_bd : ∀ k, stepIdx k ≤ d := fun k => by
      dsimp [stepIdx]
      by_cases hz : (k * c) % d = 0
      · simp [hz]
      · have hlt := Nat.mod_lt (k * c) hdp
        simp [hz]; omega
    have hwalk_a : ∀ k : Nat, 1 ≤ k → (∀ t, 1 ≤ t → t < k → (t * c) % d ≠ 0) →
        Y ⟨dstar + stepIdx k, by have := hstep_bd k; omega⟩ = .col col0 := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ k ih =>
        intro _ hnz
        by_cases hk0 : k = 0
        · subst hk0
          have hm1 : 1 * c = c := Nat.one_mul c
          have hp := hfm0 k0 (by omega)
          have hidx : (⟨k0 + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + c), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hfc := hn.hfc0.2 (delta₀ + (dstar + c)) (by omega) (dstar + c) (by omega) (by omega)
          rw [hk0_X] at hp; rw [hidx, hfc] at hp
          by_cases hcd_eq : c = d
          · have hs1 : stepIdx 1 = c := by
              have hmod : (1 * c) % d = 0 := by rw [hm1, hcd_eq, Nat.mod_self]
              dsimp [stepIdx]; split
              · exact hcd_eq.symm
              · contradiction
            have hidx2 : (⟨dstar + stepIdx 1, by have := hstep_bd 1; omega⟩ : Fin mY) =
                ⟨dstar + c, by omega⟩ := Fin.ext (by dsimp; rw [hs1])
            rw [hidx2]; exact hp.symm
          · have hlt : c < d := by omega
            have hs1 : stepIdx 1 = c := by
              have hmod : (1 * c) % d = c := by rw [hm1, Nat.mod_eq_of_lt hlt]
              dsimp [stepIdx]; split
              · omega
              · exact hmod
            have hidx2 : (⟨dstar + stepIdx 1, by have := hstep_bd 1; omega⟩ : Fin mY) =
                ⟨dstar + c, by omega⟩ := Fin.ext (by dsimp; rw [hs1])
            rw [hidx2]; exact hp.symm
        · have ih' := ih (by omega) (fun t ht1 htk => hnz t ht1 (by omega))
          let u := (k * c) % d
          have hu_nz : u ≠ 0 := hnz k (by omega) (by omega)
          have hu_lt : u < d := Nat.mod_lt (k * c) hdp
          have hu1 : 1 ≤ u := by omega
          have hYu : Y ⟨dstar + u, by omega⟩ = .col col0 := by
            have hsu : stepIdx k = u := by
              dsimp [stepIdx]; split
              · contradiction
              · rfl
            have hidx : (⟨dstar + stepIdx k, by have := hstep_bd k; omega⟩ : Fin mY) =
                ⟨dstar + u, by omega⟩ := Fin.ext (by dsimp; rw [hsu])
            rw [← hidx]; exact ih'
          have hdiv_u : g ∣ u := by
            rcases hgdvd_c with ⟨qc, hqc⟩
            rcases hgdvd_d with ⟨qd, hqd⟩
            have hkc : k * c = g * (k * qc) := by rw [hqc, ← Nat.mul_assoc, Nat.mul_comm k g, Nat.mul_assoc]
            have hu_eq : u + d * (k * c / d) = k * c := Nat.mod_add_div (k * c) d
            have hps : d * (k * c / d) = g * (qd * (k * c / d)) := by rw [hqd, Nat.mul_assoc]
            refine ⟨k * qc - qd * (k * c / d), ?_⟩
            have hmul : g * (k * qc - qd * (k * c / d)) + g * (qd * (k * c / d)) = g * (k * qc) := by
              have hle : qd * (k * c / d) ≤ k * qc := by
                have : d * (k * c / d) ≤ k * c := Nat.mul_div_le (k * c) d
                have : g * (qd * (k * c / d)) ≤ g * (k * qc) := by
                  calc g * (qd * (k * c / d)) = d * (k * c / d) := hps.symm
                    _ ≤ k * c := this
                    _ = g * (k * qc) := hkc
                exact Nat.le_of_mul_le_mul_left this hg1
              rw [← Nat.mul_add, Nat.sub_add_cancel hle]
            omega
          have hmod_next : ((k + 1) * c) % d = (u + c) % d := by
            calc ((k + 1) * c) % d = (k * c + c) % d := by rw [Nat.succ_mul]
              _ = (k * c % d + c % d) % d := Nat.add_mod (k * c) c d
              _ = (u % d + c % d) % d := by dsimp [u]; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl d)]
              _ = (u + c) % d := (Nat.add_mod u c d).symm
          by_cases huc : u + c ≤ d
          · have hXu : X ⟨k0 + u, by omega⟩ = .col col0 := by
              have hpos := hk0_pos u hu1 (by omega)
              exact hpos.trans hYu
            have hp := hfm0 (k0 + u) (by omega)
            have hidx : (⟨k0 + u + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + (u + c)), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hfc := hn.hfc0.2 (delta₀ + (dstar + (u + c))) (by omega) (dstar + (u + c)) (by omega) (by omega)
            rw [hXu] at hp; rw [hidx, hfc] at hp
            by_cases huc_eq : u + c = d
            · have hs_next : stepIdx (k + 1) = u + c := by
                have hmod0 : ((k + 1) * c) % d = 0 := by rw [hmod_next, huc_eq, Nat.mod_self]
                dsimp [stepIdx]; split
                · exact huc_eq.symm
                · contradiction
              have hidx2 : (⟨dstar + stepIdx (k + 1), by have := hstep_bd (k + 1); omega⟩ : Fin mY) =
                  ⟨dstar + (u + c), by omega⟩ := Fin.ext (by dsimp; rw [hs_next])
              rw [hidx2]; exact hp.symm
            · have hlt : u + c < d := by omega
              have hmodv : ((k + 1) * c) % d = u + c := by rw [hmod_next, Nat.mod_eq_of_lt hlt]
              have hs_next : stepIdx (k + 1) = u + c := by
                dsimp [stepIdx]; split
                · omega
                · exact hmodv
              have hidx2 : (⟨dstar + stepIdx (k + 1), by have := hstep_bd (k + 1); omega⟩ : Fin mY) =
                  ⟨dstar + (u + c), by omega⟩ := Fin.ext (by dsimp; rw [hs_next])
              rw [hidx2]; exact hp.symm
          · have hlt : d < u + c := by omega
            let r := d - u
            have hr1 : 1 ≤ r := by omega
            have hrc : r < c := by omega
            have hg_sub : g ∣ c - r := by
              rcases hgdvd_c with ⟨qc, hqc⟩
              rcases hgdvd_d with ⟨qd, hqd⟩
              rcases hdiv_u with ⟨qu, hqu⟩
              refine ⟨qc - (qd - qu), ?_⟩
              have hqu_le : qu ≤ qd := by
                have : g * qu ≤ g * qd := by omega
                exact Nat.le_of_mul_le_mul_left this hg1
              have hqr_le : qd - qu ≤ qc := by
                have : g * (qd - qu) ≤ g * qc := by
                  rw [Nat.mul_sub, ← hqd, ← hqu, ← hqc]; omega
                exact Nat.le_of_mul_le_mul_left this hg1
              rw [Nat.mul_sub, Nat.mul_sub, ← hqc, ← hqd, ← hqu]
            have hcr_ge : g ≤ c - r := Nat.le_of_dvd (by omega) hg_sub
            have hr_k0 : r ≤ k0 := by omega
            have hm := hr.hmir u hu1 hu_lt
            have hidx_r : (⟨dstar - (d - u), by omega⟩ : Fin mY) = ⟨dstar - r, by omega⟩ :=
              Fin.ext rfl
            rw [hYu, hidx_r] at hm
            have hneg := hk0_neg r hr1 hr_k0
            rw [← hm] at hneg
            have hp := hfm0 (k0 - r) (by omega)
            have hidx2 : (⟨k0 - r + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + (u + c - d)), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hfc := hn.hfc0.2 (delta₀ + (dstar + (u + c - d))) (by omega) (dstar + (u + c - d)) (by omega) (by omega)
            rw [hneg] at hp; rw [hidx2, hfc] at hp
            have hmodv : ((k + 1) * c) % d = u + c - d := by
              have h1 : (d + (u + c - d)) % d = (u + c) % d := congrArg (· % d) (by omega)
              rw [hmod_next, ← h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hs_next : stepIdx (k + 1) = u + c - d := by
              dsimp [stepIdx]; split
              · omega
              · exact hmodv
            have hidx3 : (⟨dstar + stepIdx (k + 1), by have := hstep_bd (k + 1); omega⟩ : Fin mY) =
                ⟨dstar + (u + c - d), by omega⟩ := Fin.ext (by dsimp; rw [hs_next])
            rw [hidx3]; exact hp.symm
    have hhit : ∀ k : Nat, 1 ≤ k → (∃ t, 1 ≤ t ∧ t ≤ k ∧ (t * c) % d = 0) → False := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ k ih =>
        intro _ hex
        by_cases hprev : ∃ t, 1 ≤ t ∧ t ≤ k ∧ (t * c) % d = 0
        · exact ih (Nat.pos_of_ne_zero fun hz => by subst hz; rcases hprev with ⟨t, ht1, htk, _⟩; omega) hprev
        · have hnz : ∀ t, 1 ≤ t → t < k + 1 → (t * c) % d ≠ 0 := by
            intro t ht1 htk hz; exact hprev ⟨t, ht1, by omega, hz⟩
          have hlast : ((k + 1) * c) % d = 0 := by
            rcases hex with ⟨t, ht1, htk, htz⟩
            by_cases htle : t ≤ k
            · exact False.elim (hprev ⟨t, ht1, htle, htz⟩)
            · have : t = k + 1 := by omega
              subst this; exact htz
          have hw := hwalk_a (k + 1) (by omega) hnz
          have hs_last : stepIdx (k + 1) = d := by
            dsimp [stepIdx]; split
            · rfl
            · contradiction
          have hidx : (⟨dstar + stepIdx (k + 1), by have := hstep_bd (k + 1); omega⟩ : Fin mY) =
              ⟨dstar + d, by omega⟩ := Fin.ext (by dsimp; rw [hs_last])
          rw [hidx, hr.hb] at hw
          exact hcol0_ne (sym_col_inj_r hw.symm)
    exact False.elim (hhit d hdp ⟨d, hdp, Nat.le_refl d, by simp⟩)
  · have hgK : g ≤ K := by omega
    intro i₀ hi0 hXi0
    rcases bezout_hit_lt_K (r0 := (i₀ + d - k0) % d) hc1 hdp hgK hKd with ⟨T, hT⟩
    have hstep : ∀ (t i_cur : Nat) (hic : i_cur < d),
        X ⟨i_cur, by omega⟩ = .col y →
        ((i_cur + d - k0) % d + t * (d - c % d)) % d < K → False := by
      intro t
      induction t with
      | zero =>
        intro i_cur hic hXic hltK
        rw [Nat.zero_mul, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d)] at hltK
        by_cases heq : i_cur = k0
        · have hidx : (⟨i_cur, by omega⟩ : Fin mX) = ⟨k0, by omega⟩ := Fin.ext (by dsimp; exact heq)
          rw [hidx, hk0_X] at hXic
          exact hcol0_ne (sym_col_inj_r hXic)
        · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · let r := k0 - i_cur
            have hYr : Y ⟨dstar - r, by omega⟩ = .col y := by
              have h := hk0_neg r (by omega) (by omega)
              have hidx : (⟨k0 - r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx, hXic] at h; exact h.symm
            have hm := hr.hmir (d - r) (by omega) (by omega)
            have hidx : (⟨dstar - (d - (d - r)), by omega⟩ : Fin mY) = ⟨dstar - r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hYr] at hm
            have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hm
            have hrm : (i_cur + d - k0) % d = d - r := by
              have h1 : i_cur + d - k0 = d - r := by omega
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            rw [hrm] at hltK
            have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 (by omega) (by omega)
              (hK_small (d - r) (by omega) hltK) hslot
            omega
          · let r := i_cur - k0
            have hYr : Y ⟨dstar + r, by omega⟩ = .col y := by
              have h := hk0_pos r (by omega) (by omega)
              have hidx : (⟨k0 + r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx, hXic] at h; exact h.symm
            have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hYr
            have hrm : (i_cur + d - k0) % d = r := by
              have h1 : i_cur + d - k0 = r + d := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hrm] at hltK
            have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 (by omega) (by omega)
              (hK_small r (by omega) hltK) hslot
            omega
      | succ t ih =>
        intro i_cur hic hXic hltK
        let r_cur := (i_cur + d - k0) % d
        by_cases hnow : r_cur < K
        · by_cases heq : i_cur = k0
          · have hidx : (⟨i_cur, by omega⟩ : Fin mX) = ⟨k0, by omega⟩ := Fin.ext (by dsimp; exact heq)
            rw [hidx, hk0_X] at hXic
            exact hcol0_ne (sym_col_inj_r hXic)
          · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
            · let r := k0 - i_cur
              have hYr : Y ⟨dstar - r, by omega⟩ = .col y := by
                have h := hk0_neg r (by omega) (by omega)
                have hidx : (⟨k0 - r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx, hXic] at h; exact h.symm
              have hm := hr.hmir (d - r) (by omega) (by omega)
              have hidx : (⟨dstar - (d - (d - r)), by omega⟩ : Fin mY) = ⟨dstar - r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx, hYr] at hm
              have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hm
              have hrm : r_cur = d - r := by
                have h1 : i_cur + d - k0 = d - r := by omega
                dsimp [r_cur]; rw [h1, Nat.mod_eq_of_lt (by omega)]
              rw [hrm] at hnow
              have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 (by omega) (by omega)
                (hK_small (d - r) (by omega) hnow) hslot
              omega
            · let r := i_cur - k0
              have hYr : Y ⟨dstar + r, by omega⟩ = .col y := by
                have h := hk0_pos r (by omega) (by omega)
                have hidx : (⟨k0 + r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx, hXic] at h; exact h.symm
              have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hYr
              have hrm : r_cur = r := by
                have h1 : i_cur + d - k0 = r + d := by omega
                dsimp [r_cur]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hrm] at hnow
              have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 (by omega) (by omega)
                (hK_small r (by omega) hnow) hslot
              omega
        · have hr_ge : K ≤ r_cur := by omega
          have hr_lt : r_cur < d := Nat.mod_lt _ hdp
          have hr_pos : 1 ≤ r_cur := by omega
          have hYr : Y ⟨dstar + r_cur, by omega⟩ = .col y := by
            by_cases heq : i_cur = k0
            · have : r_cur = 0 := by
                have h1 : k0 + d - k0 = d := by omega
                dsimp [r_cur]; rw [heq, h1, Nat.mod_self]
              omega
            · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
              · let r := k0 - i_cur
                have hrm : r_cur = d - r := by
                  have h1 : i_cur + d - k0 = d - r := by omega
                  dsimp [r_cur]; rw [h1, Nat.mod_eq_of_lt (by omega)]
                have hy1 : Y ⟨dstar - r, by omega⟩ = .col y := by
                  have h := hk0_neg r (by omega) (by omega)
                  have hidx : (⟨k0 - r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx, hXic] at h; exact h.symm
                have hm := hr.hmir (d - r) (by omega) (by omega)
                have hidx : (⟨dstar - (d - (d - r)), by omega⟩ : Fin mY) = ⟨dstar - r, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx, hy1] at hm
                have hidx2 : (⟨dstar + (d - r), by omega⟩ : Fin mY) = ⟨dstar + r_cur, by omega⟩ :=
                  Fin.ext (by dsimp; rw [hrm])
                rw [← hidx2]; exact hm
              · let r := i_cur - k0
                have hrm : r_cur = r := by
                  have h1 : i_cur + d - k0 = r + d := by omega
                  dsimp [r_cur]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have h := hk0_pos r (by omega) (by omega)
                have hidx : (⟨k0 + r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx, hXic] at h
                have hidx2 : (⟨dstar + r, by omega⟩ : Fin mY) = ⟨dstar + r_cur, by omega⟩ :=
                  Fin.ext (by dsimp; rw [hrm])
                rw [← hidx2]; exact h.symm
          let i_next := r_cur - K
          have hin_lt : i_next < d := by omega
          have hX_next : X ⟨i_next, by omega⟩ = .col y := by
            have hp := hfm0 i_next (by omega)
            have hidx : (⟨i_next + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + r_cur), by omega⟩ :=
              Fin.ext (by dsimp [i_next]; omega)
            have hfc := hn.hfc0.2 (delta₀ + (dstar + r_cur)) (by omega) (dstar + r_cur) (by omega) (by omega)
            rw [hidx, hfc, hYr] at hp
            exact hp
          have hmod_next : (i_next + d - k0) % d = (r_cur + (d - c % d)) % d := by
            have hcm : c % d ≤ d := Nat.le_of_lt (Nat.mod_lt c hdp)
            have hcd : (c / d) * d + c % d = k0 + K := by
              rw [Nat.mul_comm (c / d) d]; exact Nat.div_add_mod c d
            have hL2 : ((i_next + d - k0) + c % d) % d = r_cur % d := by
              have h1 : i_next + d - k0 + c % d + (c / d) * d = r_cur + d := by
                dsimp [i_next]; omega
              have h2 := congrArg (· % d) h1
              rw [Nat.add_mul_mod_self_right, Nat.add_mod_right] at h2
              exact h2
            have hR2 : ((r_cur + (d - c % d)) + c % d) % d = r_cur % d := by
              have h1 : r_cur + (d - c % d) + c % d = r_cur + d := by omega
              rw [h1, Nat.add_mod_right]
            have hmod_step : ∀ a b e : Nat, (a + e) % d = (b + e) % d → a % d = b % d := by
              intro a b e hab
              have h1 : (a + e + (d - e % d)) % d = (b + e + (d - e % d)) % d := by
                rw [Nat.add_mod, hab, ← Nat.add_mod]
              have hsub : ∀ z : Nat, (z + e + (d - e % d)) % d = z % d := by
                intro z
                have hem : e % d ≤ d := Nat.le_of_lt (Nat.mod_lt e hdp)
                have hed : (e / d) * d + e % d = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e d
                have h2 : z + e + (d - e % d) = z + (e / d + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
                rw [h2, Nat.add_mul_mod_self_right]
              rw [hsub a, hsub b] at h1; exact h1
            exact hmod_step _ _ (c % d) (by rw [hL2, hR2])
          have hltK' : ((i_next + d - k0) % d + t * (d - c % d)) % d < K := by
            rw [hmod_next, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d), ← Nat.add_mod]
            have h1 : r_cur + (d - c % d) + t * (d - c % d) = r_cur + (t + 1) * (d - c % d) := by
              rw [Nat.succ_mul]; omega
            rw [h1]
            exact hltK
          exact ih i_next hin_lt hX_next hltK'
    exact hstep T i₀ hi0 hXi0 hT

private theorem cycle_eq_zero {q d c : Nat} (hd : 0 < d) (hc1 : 1 ≤ c) (hcd : c < d)
    (f : Fin d → Sym q)
    (hstep : ∀ (s : Nat), 1 ≤ s → (hsd : s < d) → f ⟨s, hsd⟩ = f ⟨(c + s) % d, Nat.mod_lt _ hd⟩) :
    f ⟨0, hd⟩ = f ⟨c, hcd⟩ := by
  have hwalk : ∀ k : Nat, 1 ≤ k → (∀ j, 1 ≤ j → j ≤ k → (j * c) % d ≠ 0) →
      f ⟨(k * c) % d, Nat.mod_lt _ hd⟩ = f ⟨c, hcd⟩ := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hnz
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : (1 * c) % d = c := by rw [Nat.one_mul, Nat.mod_eq_of_lt hcd]
        exact congrArg f (Fin.ext (by dsimp; exact h1))
      · have ih' := ih (by omega) (fun j hj1 hjk => hnz j hj1 (by omega))
        have hkc_pos : 1 ≤ (k * c) % d := by
          have := hnz k (by omega) (by omega); omega
        have hkc_lt : (k * c) % d < d := Nat.mod_lt _ hd
        have hs := hstep ((k * c) % d) hkc_pos hkc_lt
        have hmod : (c + (k * c) % d) % d = ((k + 1) * c) % d := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d), ← Nat.add_mod]
          congr 1; rw [Nat.succ_mul]; omega
        have hidx : (⟨(c + (k * c) % d) % d, Nat.mod_lt _ hd⟩ : Fin d) =
            ⟨((k + 1) * c) % d, Nat.mod_lt _ hd⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx] at hs
        exact hs.symm.trans ih'
  have hmain : ∀ k : Nat, 1 ≤ k → (∃ j, 1 ≤ j ∧ j ≤ k ∧ (j * c) % d = 0) →
      f ⟨0, hd⟩ = f ⟨c, hcd⟩ := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hex
      by_cases hprev : ∃ j, 1 ≤ j ∧ j ≤ k ∧ (j * c) % d = 0
      · exact ih (Nat.pos_of_ne_zero fun hz => by subst hz; rcases hprev with ⟨j, hj1, hjk, _⟩; omega) hprev
      · have hk0 : k ≠ 0 := by
          intro hz; subst hz
          rcases hex with ⟨j, hj1, hj2, hjz⟩
          have hj_eq : j = 1 := by omega
          subst hj_eq; rw [Nat.one_mul, Nat.mod_eq_of_lt hcd] at hjz; omega
        have hnz : ∀ j, 1 ≤ j → j ≤ k → (j * c) % d ≠ 0 := by
          intro j hj1 hjk hzd; exact hprev ⟨j, hj1, hjk, hzd⟩
        have hwk := hwalk k (by omega) hnz
        have hkc_pos : 1 ≤ (k * c) % d := by have := hnz k (by omega) (by omega); omega
        have hkc_lt : (k * c) % d < d := Nat.mod_lt _ hd
        have hs := hstep ((k * c) % d) hkc_pos hkc_lt
        have hmod : (c + (k * c) % d) % d = ((k + 1) * c) % d := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d), ← Nat.add_mod]
          congr 1; rw [Nat.succ_mul]; omega
        have hlast : ((k + 1) * c) % d = 0 := by
          rcases hex with ⟨j, hj1, hjle, hjz⟩
          by_cases hjk : j ≤ k
          · exact False.elim (hprev ⟨j, hj1, hjk, hjz⟩)
          · have : j = k + 1 := by omega
            subst this; exact hjz
        have hidx : (⟨(c + (k * c) % d) % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨0, hd⟩ :=
          Fin.ext (by dsimp; rw [hmod, hlast])
        rw [hidx] at hs
        exact hs.symm.trans hwk
  exact hmain d hd ⟨d, hd, Nat.le_refl d, by simp⟩

private theorem vcore_l_cornerA_contra {mX mY q dstar delta₀ d kx ky : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hdelta2 : 2 ≤ delta₀) (hxy : x ≠ y)
    (hl : VcoreLeftTwoClose Y dstar x y d)
    (hkx : AnchorX X Y dstar x kx) (hky : AnchorX X Y dstar y ky)
    (hd_eq : d = kx - ky) (hlt_k : ky < kx)
    (hdelta_kx : delta₀ ≤ kx) (h2kx : dstar + delta₀ ≤ 2 * kx) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hdp := hl.hd_pos; have hdl := hl.hd_le; have hkx_le := hkx.hka_le; have hky_le := hky.hka_le
  have hd_X_per : ∀ (i : Nat) (hid : i + d < kx),
      X ⟨i, by omega⟩ = X ⟨i + d, by omega⟩ := by
    intro i hid
    have h1 := hky.hneg (ky - i) (by omega) (by omega)
    have h2 := hkx.hneg (ky - i) (by omega) (by omega)
    have hidx1 : (⟨ky - (ky - i), by omega⟩ : Fin mX) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨kx - (ky - i), by omega⟩ : Fin mX) = ⟨i + d, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h1; rw [hidx2] at h2
    exact h1.trans h2.symm
  have hd_Y_per : ∀ (j : Nat) (hj1 : dstar - kx ≤ j) (hjd : j + d < dstar),
      Y ⟨j, by omega⟩ = Y ⟨j + d, by omega⟩ := by
    intro j hj1 hjd
    have h1 := hkx.hneg (dstar - j) (by omega) (by omega)
    have h2 := hkx.hneg (dstar - (j + d)) (by omega) (by omega)
    have hidx1 : (⟨dstar - (dstar - j), by omega⟩ : Fin mY) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar - (dstar - (j + d)), by omega⟩ : Fin mY) = ⟨j + d, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h1; rw [hidx2] at h2
    exact h1.symm.trans ((hd_X_per (kx - (dstar - j)) (by omega)).trans (by
      have hidx3 : (⟨kx - (dstar - j) + d, by omega⟩ : Fin mX) =
          ⟨kx - (dstar - (j + d)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx3]; exact h2))
  have hYz_shift : ∀ (z : Nat) (hz1 : dstar - kx ≤ z) (hz2 : z < dstar),
      ∃ z', ∃ (hz : z ≤ z' ∧ dstar - d ≤ z' ∧ z' < dstar ∧ (z' - z) % d = 0),
        Y ⟨z', by have := hz.2.2.1; omega⟩ = Y ⟨z, by omega⟩ := by
    intro z hz1 hz2
    have hup : ∀ k : Nat, ∀ (z0 : Nat) (hz01 : dstar - kx ≤ z0) (hz02 : z0 < dstar), z0 + k * d ≥ dstar - d →
        ∃ z', ∃ (hz : z0 ≤ z' ∧ dstar - d ≤ z' ∧ z' < dstar ∧ (z' - z0) % d = 0),
          Y ⟨z', by have := hz.2.2.1; omega⟩ = Y ⟨z0, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro z0 hz01 hz02 hge
        exact ⟨z0, ⟨Nat.le_refl z0, by omega, hz02, by simp⟩, rfl⟩
      | succ k ih =>
        intro z0 hz01 hz02 hge
        by_cases hzd : dstar - d ≤ z0
        · exact ⟨z0, ⟨Nat.le_refl z0, hzd, hz02, by simp⟩, rfl⟩
        · have hz_lt : z0 + d < dstar := by omega
          rcases ih (z0 + d) (by omega) hz_lt (by rw [Nat.succ_mul] at hge; omega) with
            ⟨z', ⟨hle', hz1', hz2', hmod'⟩, heq'⟩
          have hp := hd_Y_per z0 hz01 hz_lt
          refine ⟨z', ⟨by omega, hz1', hz2', ?_⟩, heq'.trans hp.symm⟩
          have hsub : z' - z0 = (z' - (z0 + d)) + d := by omega
          rw [hsub, Nat.add_mod_right]; exact hmod'
    exact hup dstar z hz1 hz2 (by
      have : dstar ≤ dstar * d := Nat.le_mul_of_pos_right dstar hdp
      omega)
  let zx := kx - delta₀
  have hzx_bd : dstar - kx ≤ zx := by omega
  have hzx_lt : zx < dstar := by omega
  have hYzx : Y ⟨zx, by omega⟩ = .col x := by
    have hfc := hn.hfc0.2 kx (by omega) zx (by omega) (by omega)
    rw [← hfc]; exact hkx.hX
  rcases hYz_shift zx hzx_bd hzx_lt with ⟨zx', ⟨hzx_le, hzx1, hzx2, hzx_mod⟩, hYzx'⟩
  rw [hYzx] at hYzx'
  let f : Fin d → Sym q := fun u => Y ⟨dstar - d + u.val, by omega⟩
  have hf0 : f ⟨0, hdp⟩ = .col y := by
    dsimp [f]
    exact hl.hb
  let c := zx' - (dstar - d)
  have hcd : c < d := by omega
  have hfc : f ⟨c, hcd⟩ = .col x := by
    dsimp [f]
    have hidx : (⟨dstar - d + c, by omega⟩ : Fin mY) = ⟨zx', by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hYzx'
  by_cases hc0 : c = 0
  · have hidx : (⟨0, hdp⟩ : Fin d) = ⟨c, hcd⟩ := Fin.ext (by dsimp; exact hc0.symm)
    rw [hidx, hfc] at hf0
    exact hxy (sym_col_inj_r hf0)
  · have hc1 : 1 ≤ c := by omega
    have hstep : ∀ (s : Nat), 1 ≤ s → (hsd : s < d) → f ⟨s, hsd⟩ = f ⟨(c + s) % d, Nat.mod_lt _ hdp⟩ := by
      intro s hs1 hsd
      dsimp [f]
      have hm := hl.hmir s hs1 hsd
      have hidx : (⟨dstar - (d - s), by omega⟩ : Fin mY) = ⟨dstar - d + s, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hm
      by_cases hzs : zx + s < dstar
      · have hpos := hkx.hpos s (by omega) (by omega)
        have hfc' := hn.hfc0.2 (kx + s) (by omega) (zx + s) (by omega) (by omega)
        rcases hYz_shift (zx + s) (by omega) hzs with ⟨zs', ⟨hzs_le, hzs1, hzs2, hzs_mod⟩, hYzs⟩
        have hsum : zs' - (dstar - d) + (zx' - zx) = (zs' - (zx + s)) + (c + s) := by omega
        have hmod : zs' - (dstar - d) = (c + s) % d := by
          have hL : (zs' - (dstar - d) + (zx' - zx)) % d = (zs' - (dstar - d)) % d := by
            rw [Nat.add_mod, hzx_mod, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d)]
          have hR : ((zs' - (zx + s)) + (c + s)) % d = (c + s) % d := by
            rw [Nat.add_mod, hzs_mod, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d)]
          calc zs' - (dstar - d)
              = (zs' - (dstar - d)) % d := (Nat.mod_eq_of_lt (by omega)).symm
            _ = (zs' - (dstar - d) + (zx' - zx)) % d := hL.symm
            _ = ((zs' - (zx + s)) + (c + s)) % d := by rw [hsum]
            _ = (c + s) % d := hR
        have hidx_z : (⟨zs', by omega⟩ : Fin mY) = ⟨dstar - d + (c + s) % d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← hm, ← hpos, hfc', ← hYzs, hidx_z]
      · have hzs_ge : dstar ≤ zx + s := by omega
        have hpos := hky.hpos s (by omega) (by omega)
        have hfc' := hn.hfc0.2 (ky + s) (by omega) (zx + s - d) (by omega) (by omega)
        rcases hYz_shift (zx + s - d) (by omega) (by omega) with ⟨zs', ⟨hzs_le, hzs1, hzs2, hzs_mod⟩, hYzs⟩
        have hsum : zs' - (dstar - d) + (zx' - zx) + d = (zs' - (zx + s - d)) + (c + s) := by omega
        have hmod : zs' - (dstar - d) = (c + s) % d := by
          have hL : (zs' - (dstar - d) + (zx' - zx) + d) % d = (zs' - (dstar - d)) % d := by
            rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d),
              Nat.add_mod, hzx_mod, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d)]
          have hR : ((zs' - (zx + s - d)) + (c + s)) % d = (c + s) % d := by
            rw [Nat.add_mod, hzs_mod, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d)]
          calc zs' - (dstar - d)
              = (zs' - (dstar - d)) % d := (Nat.mod_eq_of_lt (by omega)).symm
            _ = (zs' - (dstar - d) + (zx' - zx) + d) % d := hL.symm
            _ = ((zs' - (zx + s - d)) + (c + s)) % d := by rw [hsum]
            _ = (c + s) % d := hR
        have hidx_z : (⟨zs', by omega⟩ : Fin mY) = ⟨dstar - d + (c + s) % d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← hm, ← hpos, hfc', ← hYzs, hidx_z]
    have hfin := cycle_eq_zero hdp hc1 hcd f hstep
    rw [hf0, hfc] at hfin
    exact hxy (sym_col_inj_r hfin.symm)

private theorem vcore_l_br3_contra {mX mY q dstar delta₀ p₀ d kx ky ty : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (_hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y)
    (hl : VcoreLeftTwoClose Y dstar x y d)
    (_hKd : p₀ - (dstar + delta₀) ≤ d)
    (hK_small : ∀ j, 1 ≤ j → j < p₀ - (dstar + delta₀) → dstar + j < mY - 1 - dstar)
    (hY_bd : dstar + d < mY - 1 - dstar ∨ p₀ < delta₀ + (mY - 1 - dstar))
    (hkx : AnchorX X Y dstar x kx) (hky : AnchorX X Y dstar y ky)
    (hky_xl : OnXL X Y dstar delta₀ y ty) (hky_eq : ky = dstar + delta₀ - ty)
    (hd_eq : d = kx - ky) (hlt_k : ky < kx) :
    ∀ (j_cur : Nat) (_hj1 : 1 ≤ j_cur) (hjd : j_cur ≤ d),
      p₀ ≤ delta₀ + (dstar + j_cur) → delta₀ + (dstar + j_cur) ≤ p₀ + dstar →
      Y ⟨dstar + j_cur, by have := hn.hmY; have := hl.hd_le; omega⟩ = .col x → False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hdp := hl.hd_pos; have hdl := hl.hd_le; have hkx_le := hkx.hka_le; have hky_le := hky.hka_le
  have hty1 := hky_xl.1; have hty2 := hky_xl.2.1
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  let K := p₀ - (dstar + delta₀)
  have hK1 : 1 ≤ K := by omega
  intro j_cur
  refine Nat.strongRecOn (motive := fun j_cur => (_hj1 : 1 ≤ j_cur) → (hjd : j_cur ≤ d) →
      p₀ ≤ delta₀ + (dstar + j_cur) → delta₀ + (dstar + j_cur) ≤ p₀ + dstar →
      Y ⟨dstar + j_cur, by have := hn.hmY; have := hl.hd_le; omega⟩ = .col x → False) j_cur (fun j_cur ih => ?_)
  intro hj1 hjd hlo hhi hYj
  let i₀ := delta₀ + (dstar + j_cur) - p₀
  have hi0_lt : i₀ < d := by omega
  have hXx : X ⟨i₀, by omega⟩ = .col x := by
    have hp := hfm0 i₀ (by omega)
    have hidx : (⟨i₀ + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + j_cur), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hfc := hn.hfc0.2 (delta₀ + (dstar + j_cur)) (by omega) (dstar + j_cur) (by omega) (by omega)
    rw [hidx, hfc, hYj] at hp
    exact hp
  by_cases heq : i₀ = ky
  · have hidx : (⟨i₀, by omega⟩ : Fin mX) = ⟨ky, by omega⟩ := Fin.ext (by dsimp; exact heq)
    rw [hidx, hky.hX] at hXx; exact hxy (sym_col_inj_r hXx.symm)
  · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · let r := ky - i₀
      have hYr : Y ⟨dstar - r, by omega⟩ = .col x := by
        have h := hky.hneg r (by omega) (by omega)
        have hidx : (⟨ky - r, by omega⟩ : Fin mX) = ⟨i₀, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hXx] at h; exact h.symm
      by_cases hrd_eq : r = d
      · subst hrd_eq; rw [hl.hb] at hYr; exact hxy (sym_col_inj_r hYr.symm)
      · by_cases hrd_lt : r < d
        · by_cases hty_lt : r + d + j_cur < ty
          · have hidx2_val : dstar + (r + d + j_cur) = kx + p₀ - delta₀ := by omega
            have hmY_bd : dstar + (r + d + j_cur) < mY := by
              rcases hY_bd with hbr3 | hp0_s
              · omega
              · rw [hidx2_val]; omega
            have hX_bd_eq : dstar + delta₀ + (r + d + j_cur) = kx + p₀ := by omega
            have hX_bd : dstar + delta₀ + (r + d + j_cur) < mX := by rw [hX_bd_eq]; omega
            have hpos_ky := onXL_shift_pos_any hn hky_xl (by omega) hty_lt hmY_bd hX_bd
            have hidx1 : (⟨dstar + delta₀ - ty + (r + d + j_cur), by omega⟩ : Fin mX) =
                ⟨kx + (r + j_cur), by omega⟩ := Fin.ext (by dsimp; omega)
            have hidx2 : (⟨dstar + (r + d + j_cur), hmY_bd⟩ : Fin mY) =
                ⟨kx + p₀ - delta₀, by omega⟩ := Fin.ext (by dsimp; exact hidx2_val)
            have hXkx_p0 : X ⟨kx + p₀, by omega⟩ = .col x := by
              have hp := hfm0 kx (by omega)
              rw [hkx.hX] at hp; exact hp.symm
            have hfc_kx := hn.hfc0.2 (kx + p₀) (by omega) (kx + p₀ - delta₀) (by omega) (by omega)
            rw [hidx1, hidx2, ← hfc_kx, hXkx_p0] at hpos_ky
            have hpos_kx := hkx.hpos (r + j_cur) (by omega) (by omega)
            have hXky_p0 : X ⟨ky + p₀, by omega⟩ = .col y := by
              have hp := hfm0 ky (by omega)
              rw [hky.hX] at hp; exact hp.symm
            have hmY_bd2 : dstar + (r + j_cur) < mY := Nat.lt_trans (by omega) hmY_bd
            have hfc_ky := hn.hfc0.2 (ky + p₀) (by omega) (dstar + (r + j_cur)) hmY_bd2 (by omega)
            rw [hpos_ky, ← hfc_ky, hXky_p0] at hpos_kx
            exact hxy (sym_col_inj_r hpos_kx)
          · by_cases hcor : delta₀ ≤ kx ∧ dstar + delta₀ ≤ 2 * kx
            · exact vcore_l_cornerA_contra hn hdelta2 hxy hl hkx hky hd_eq hlt_k hcor.1 hcor.2
            · have hm := hl.hmir (d - r) (by omega) (by omega)
              have hidx : (⟨dstar - (d - (d - r)), by omega⟩ : Fin mY) = ⟨dstar - r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx, hYr] at hm
              have hj_lt : d - r < j_cur := by omega
              have hj_pos : 1 ≤ d - r := by omega
              have hj_le : d - r ≤ d := by omega
              by_cases hjK : d - r < K
              · have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem (by omega) hm
                have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hj_pos (by omega)
                  (hK_small (d - r) hj_pos hjK) hslot
                omega
              · have hlo' : p₀ ≤ delta₀ + (dstar + (d - r)) := by dsimp [K] at hjK; omega
                have hhi' : delta₀ + (dstar + (d - r)) ≤ p₀ + dstar := by omega
                exact ih (d - r) hj_lt hj_pos hj_le hlo' hhi' hm
        · by_cases hty_lt : r + d + j_cur < ty
          · have hidx2_val : dstar + (r + d + j_cur) = kx + p₀ - delta₀ := by omega
            have hmY_bd : dstar + (r + d + j_cur) < mY := by
              rcases hY_bd with hbr3 | hp0_s
              · omega
              · rw [hidx2_val]; omega
            have hX_bd_eq : dstar + delta₀ + (r + d + j_cur) = kx + p₀ := by omega
            have hX_bd : dstar + delta₀ + (r + d + j_cur) < mX := by rw [hX_bd_eq]; omega
            have hpos_ky := onXL_shift_pos_any hn hky_xl (by omega) hty_lt hmY_bd hX_bd
            have hidx1 : (⟨dstar + delta₀ - ty + (r + d + j_cur), by omega⟩ : Fin mX) =
                ⟨kx + (r + j_cur), by omega⟩ := Fin.ext (by dsimp; omega)
            have hidx2 : (⟨dstar + (r + d + j_cur), hmY_bd⟩ : Fin mY) =
                ⟨kx + p₀ - delta₀, by omega⟩ := Fin.ext (by dsimp; exact hidx2_val)
            have hXkx_p0 : X ⟨kx + p₀, by omega⟩ = .col x := by
              have hp := hfm0 kx (by omega)
              rw [hkx.hX] at hp; exact hp.symm
            have hfc_kx := hn.hfc0.2 (kx + p₀) (by omega) (kx + p₀ - delta₀) (by omega) (by omega)
            rw [hidx1, hidx2, ← hfc_kx, hXkx_p0] at hpos_ky
            have hpos_kx := hkx.hpos (r + j_cur) (by omega) (by omega)
            have hXky_p0 : X ⟨ky + p₀, by omega⟩ = .col y := by
              have hp := hfm0 ky (by omega)
              rw [hky.hX] at hp; exact hp.symm
            have hmY_bd2 : dstar + (r + j_cur) < mY := Nat.lt_trans (by omega) hmY_bd
            have hfc_ky := hn.hfc0.2 (ky + p₀) (by omega) (dstar + (r + j_cur)) hmY_bd2 (by omega)
            rw [hpos_ky, ← hfc_ky, hXky_p0] at hpos_kx
            exact hxy (sym_col_inj_r hpos_kx)
          · exact vcore_l_cornerA_contra hn hdelta2 hxy hl hkx hky hd_eq hlt_k (by omega) (by omega)
    · let r := i₀ - ky
      have hYr : Y ⟨dstar + r, by omega⟩ = .col x := by
        have h := hky.hpos r (by omega) (by omega)
        have hidx : (⟨ky + r, by omega⟩ : Fin mX) = ⟨i₀, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hXx] at h; exact h.symm
      have hj_lt : r < j_cur := by omega
      have hj_pos : 1 ≤ r := by omega
      have hj_le : r ≤ d := by omega
      by_cases hjK : r < K
      · have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem (by omega) hYr
        have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hj_pos (by omega)
          (hK_small r hj_pos hjK) hslot
        omega
      · have hlo' : p₀ ≤ delta₀ + (dstar + r) := by dsimp [K] at hjK; omega
        have hhi' : delta₀ + (dstar + r) ≤ p₀ + dstar := by omega
        exact ih r hj_lt hj_pos hj_le hlo' hhi' hYr

private theorem find_first_nat_ge1 (P : Nat → Prop) [DecidablePred P] (N : Nat) (hN1 : 1 ≤ N)
    (hPN : P N) :
    ∃ T : Nat, 1 ≤ T ∧ T ≤ N ∧ P T ∧ (∀ j, 1 ≤ j → j < T → ¬ P j) := by
  have haux : ∀ m : Nat, (∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧ P k) →
      ∃ T : Nat, 1 ≤ T ∧ T ≤ m ∧ P T ∧ (∀ j, 1 ≤ j → j < T → ¬ P j) := by
    intro m
    induction m with
    | zero => intro ⟨k, hk1, hkm, _⟩; omega
    | succ m ih =>
      intro ⟨k, hk1, hkm, hPk⟩
      by_cases hex : ∃ k', 1 ≤ k' ∧ k' ≤ m ∧ P k'
      · rcases ih hex with ⟨T, hT1, hTm, hPT, hmin⟩
        exact ⟨T, hT1, Nat.le_trans hTm (Nat.le_succ m), hPT, hmin⟩
      · have hkm_eq : k = m + 1 := by
          by_cases hle : k ≤ m
          · exact absurd ⟨k, hk1, hle, hPk⟩ hex
          · omega
        subst hkm_eq
        refine ⟨m + 1, hk1, Nat.le_refl _, hPk, fun j hj1 hjl => ?_⟩
        intro hPj
        exact hex ⟨j, hj1, by omega, hPj⟩
  exact haux N ⟨N, hN1, Nat.le_refl N, hPN⟩

private theorem cycle_two_sided_hit {dstar d K M : Nat}
    (hdp : 1 ≤ d) (hdl : d ≤ dstar) (_hK1 : 1 ≤ K) (hKd : K ≤ d)
    (hM_lo : dstar + 1 ≤ M) (hM_hi : M ≤ dstar + K) :
    (∃ T : Nat, 1 ≤ T ∧
      (∀ j : Nat, 1 ≤ j → j < T →
        (j * M) % d ≠ 0 ∧ K ≤ (j * M) % d ∧ M + (j * M) % d ≤ dstar + d) ∧
      ((T * M) % d = 0 ∨ (1 ≤ (T * M) % d ∧ (T * M) % d < K))) ∨
    (∃ T : Nat, 1 ≤ T ∧
      (∀ j : Nat, j < T →
        let r := (d - (j * M) % d) % d
        let s := ((dstar - r) / d) * d + r
        K ≤ s ∧ s ≤ dstar ∧ M - d ≤ s ∧ 1 ≤ M - s ∧ M - s < d ∧
          (j = 0 ∨ (r ≠ 0 ∧ K ≤ r))) ∧
      (1 ≤ (d - (T * M) % d) % d ∧ (d - (T * M) % d) % d < K)) := by
  let Pf : Nat → Prop := fun j => (j * M) % d = 0 ∨ (j * M) % d < K ∨ dstar + d < M + (j * M) % d
  have hPf_d : Pf d := Or.inl (by rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod])
  rcases find_first_nat_ge1 Pf d hdp hPf_d with ⟨T, hT1, _hTd, hPT, hmin⟩
  have hprev : ∀ j, 1 ≤ j → j < T →
      (j * M) % d ≠ 0 ∧ K ≤ (j * M) % d ∧ M + (j * M) % d ≤ dstar + d := by
    intro j hj1 hjT
    have hnp := hmin j hj1 hjT
    refine ⟨fun h => hnp (Or.inl h), ?_, ?_⟩
    · by_cases hlt : (j * M) % d < K
      · exact absurd (Or.inr (Or.inl hlt)) hnp
      · omega
    · by_cases hgt : dstar + d < M + (j * M) % d
      · exact absurd (Or.inr (Or.inr hgt)) hnp
      · omega
  by_cases hhit : (T * M) % d = 0 ∨ (T * M) % d < K
  · refine Or.inl ⟨T, hT1, hprev, ?_⟩
    rcases hhit with h0 | hlt
    · exact Or.inl h0
    · by_cases h0 : (T * M) % d = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, hlt⟩
  · have hT_nz : (T * M) % d ≠ 0 := fun h => hhit (Or.inl h)
    have hT_ge : K ≤ (T * M) % d := by
      by_cases hlt : (T * M) % d < K
      · exact absurd (Or.inr hlt) hhit
      · omega
    have hT_ov : dstar + d < M + (T * M) % d := by
      rcases hPT with h0 | hlt | hov
      · exact absurd h0 hT_nz
      · exact absurd hlt (by omega)
      · exact hov
    have ha_props : ∀ j, 1 ≤ j → j ≤ T → (j * M) % d ≠ 0 ∧ K ≤ (j * M) % d := by
      intro j hj1 hjT
      rcases Nat.eq_or_lt_of_le hjT with rfl | hlt
      · exact ⟨hT_nz, hT_ge⟩
      · have hp := hprev j hj1 hlt; exact ⟨hp.1, hp.2.1⟩
    have h1M_ge : K ≤ M % d := by
      have h := ha_props 1 (Nat.le_refl 1) hT1
      simpa using h.2
    let Pb : Nat → Prop := fun j => (d - (j * M) % d) % d < K
    have hPb_T : Pb T := by
      have hTm : (T * M) % d < d := Nat.mod_lt _ hdp
      have h1 : (d - (T * M) % d) % d = d - (T * M) % d := Nat.mod_eq_of_lt (by omega)
      dsimp [Pb]; rw [h1]; omega
    rcases find_first_nat_ge1 Pb T hT1 hPb_T with ⟨Tb, hTb1, hTbT, hPb_Tb, hmin_b⟩
    have hTb_pos : 1 ≤ (d - (Tb * M) % d) % d := by
      have haT := ha_props Tb hTb1 hTbT
      have hm : (Tb * M) % d < d := Nat.mod_lt _ hdp
      have h1 : (d - (Tb * M) % d) % d = d - (Tb * M) % d := Nat.mod_eq_of_lt (by omega)
      rw [h1]; omega
    refine Or.inr ⟨Tb, hTb1, ?_, hTb_pos, hPb_Tb⟩
    intro j hjTb
    let r := (d - (j * M) % d) % d
    let s := ((dstar - r) / d) * d + r
    have hr_lt : r < d := Nat.mod_lt _ hdp
    have hs_le : s ≤ dstar := by
      have hdm := Nat.div_mul_le_self (dstar - r) d
      have hdr : r ≤ dstar := by omega
      dsimp [s]; omega
    have hs_gt : dstar - d < s := by
      have hdm := Nat.div_add_mod (dstar - r) d
      have hm := Nat.mod_lt (dstar - r) hdp
      have hmul : d * ((dstar - r) / d) = ((dstar - r) / d) * d := Nat.mul_comm _ _
      dsimp [s]; omega
    have hs_geK : K ≤ s := by
      by_cases hj0 : j = 0
      · subst hj0
        have hr0 : r = 0 := by dsimp [r]; rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
        have hq_pos : 1 ≤ dstar / d := Nat.div_pos hdl hdp
        have hdq_le : d ≤ (dstar / d) * d := by
          have hmul := Nat.mul_le_mul_right d hq_pos
          simpa [Nat.one_mul] using hmul
        dsimp [s]; rw [hr0, Nat.sub_zero, Nat.add_zero]; omega
      · have hnp := hmin_b j (by omega) hjTb
        dsimp [Pb] at hnp
        have hrK : K ≤ r := Nat.le_of_not_lt hnp
        dsimp [s]; omega
    have hs_ltM : 1 ≤ M - s := by dsimp [s] at hs_le ⊢; omega
    have hs_ge_M : M - d ≤ s := by
      by_cases hj0 : j = 0
      · subst hj0
        have hr0 : r = 0 := by dsimp [r]; rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
        have hdm : s = (dstar / d) * d := by dsimp [s]; rw [hr0, Nat.sub_zero, Nat.add_zero]
        by_cases hbad : s < M - d
        · let q := dstar / d
          have hq1 : q * d ≤ dstar := Nat.div_mul_le_self dstar d
          have hq2 : dstar < (q + 1) * d := by
            have hda := Nat.div_add_mod dstar d
            have hm := Nat.mod_lt dstar hdp
            have hmul : q * d + dstar % d = dstar := by dsimp [q]; rw [Nat.mul_comm]; exact hda
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hq3 : (q + 1) * d < M := by dsimp [q]; rw [Nat.add_mul, Nat.one_mul]; omega
          have hq4 : M < (q + 2) * d := by
            have h1 : (q + 2) * d = q * d + 2 * d := Nat.add_mul q 2 d
            have h2 : (q + 1) * d = q * d + d := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hMmod : M % d = M - (q + 1) * d := by
            have h1 : (M - (q + 1) * d) + (q + 1) * d = M := by omega
            have h2 : (q + 2) * d = q * d + 2 * d := Nat.add_mul q 2 d
            have h3 : (q + 1) * d = q * d + d := by rw [Nat.add_mul, Nat.one_mul]
            have hlt : M - (q + 1) * d < d := by omega
            have hm := congrArg (· % d) h1
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt] at hm
            exact hm.symm
          omega
        · omega
      · by_cases hbad : s < M - d
        · let t := M - dstar
          let u := s + d - dstar
          have hu1 : 1 ≤ u := by omega
          have hu_lt : u < t := by omega
          let w := d - t + u
          have hw1 : 1 ≤ w := by omega
          have hw_lt : w < d := by omega
          have hap := ha_props j (by omega) (by omega)
          have ham : (j * M) % d < d := Nat.mod_lt _ hdp
          have hr_eq : r = d - (j * M) % d := by
            dsimp [r]; exact Nat.mod_eq_of_lt (by omega)
          have hjMr : ((j * M) % d + r) % d = 0 := by
            have h1 : (j * M) % d + r = d := by omega
            rw [h1, Nat.mod_self]
          have hs_eq : s + 2 * d = r + (((dstar - r) / d) + 2) * d := by
            dsimp [s]; rw [Nat.add_mul]; omega
          have hsum : (j + 1) * M + w = (j * M + r) + (((dstar - r) / d) + 2) * d := by
            have h1 : (j + 1) * M = j * M + M := by rw [Nat.add_mul, Nat.one_mul]
            have h2 : M = dstar + t := by dsimp [t]; omega
            have h3 : s + 2 * d = dstar + d + u := by dsimp [u]; omega
            dsimp [w]; rw [h1]; omega
          have hmod0 : (((j + 1) * M) % d + w) % d = 0 := by
            have hjm_mod : (j * M + r) % d = 0 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt, hjMr]
            have h1 := congrArg (· % d) hsum
            rw [Nat.add_mul_mod_self_right, hjm_mod] at h1
            have h2 : (((j + 1) * M) % d + w) % d = ((j + 1) * M + w) % d := by
              rw [Nat.add_mod ((j + 1) * M) w d, Nat.mod_eq_of_lt hw_lt]
            rw [h2, h1]
          have hzm : ((j + 1) * M) % d < d := Nat.mod_lt _ hdp
          have hzw_eq : ((j + 1) * M) % d + w = d := by
            have h1 : (((j + 1) * M) % d + w) / d * d + (((j + 1) * M) % d + w) % d =
                ((j + 1) * M) % d + w := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
            rw [hmod0, Nat.add_zero] at h1
            have hq_pos' : 1 ≤ (((j + 1) * M) % d + w) / d := by
              by_cases hq0 : (((j + 1) * M) % d + w) / d = 0
              · have hzero : ((j + 1) * M) % d + w = 0 := by rw [← h1, hq0, Nat.zero_mul]
                exact absurd hzero (by dsimp [w]; omega)
              · exact Nat.pos_of_ne_zero hq0
            have hq_le : (((j + 1) * M) % d + w) / d ≤ 1 := by
              have hlt2 : ((j + 1) * M) % d + w < d * 2 := by dsimp [w]; omega
              exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt2)
            have hq1 : (((j + 1) * M) % d + w) / d = 1 := Nat.le_antisymm hq_le hq_pos'
            rw [hq1, Nat.one_mul] at h1; exact h1.symm
          have hap1 := (ha_props (j + 1) (by omega) (by omega)).2
          omega
        · omega
    have hs_lt_d : M - s < d := by
      by_cases heq : M - s = d
      · have hs_eq : s = M - d := by omega
        have hs_mod : (j * M + s) % d = 0 := by
          have ham : (j * M) % d < d := Nat.mod_lt _ hdp
          have hs_m : s % d = r := by
            dsimp [s]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          rw [Nat.add_mod, hs_m]
          by_cases hm0 : (j * M) % d = 0
          · have hr0 : r = 0 := by dsimp [r]; rw [hm0, Nat.sub_zero, Nat.mod_self]
            rw [hm0, hr0, Nat.add_zero, Nat.zero_mod]
          · have hr_eq' : r = d - (j * M) % d := Nat.mod_eq_of_lt (by omega)
            rw [hr_eq']; have h1 : (j * M) % d + (d - (j * M) % d) = d := by omega
            rw [h1, Nat.mod_self]
        have hsucc0 : ((j + 1) * M) % d = 0 := by
          have h1 : (j + 1) * M = j * M + s + d := by
            have h2 : (j + 1) * M = j * M + M := by rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [h1, Nat.add_mod_right]; exact hs_mod
        exact absurd hsucc0 (ha_props (j + 1) (by omega) (by omega)).1
      · omega
    refine ⟨hs_geK, hs_le, hs_ge_M, hs_ltM, hs_lt_d, ?_⟩
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · refine Or.inr ⟨?_, ?_⟩
      · have hap := ha_props j (by omega) (by omega)
        have ham : (j * M) % d < d := Nat.mod_lt _ hdp
        have hr_eq : r = d - (j * M) % d := Nat.mod_eq_of_lt (by omega)
        omega
      · have hnp := hmin_b j (by omega) hjTb
        dsimp [Pb] at hnp; exact Nat.le_of_not_lt hnp

private theorem bucketC_br2_K_lt {mX mY q dstar delta₀ p₀ d : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y cC : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y)
    (hv : VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d)
    (hbr2 : mY - 1 - dstar ≤ dstar + d)
    (hcC : A1aBucketC X Y dstar delta₀ p₀ cC) :
    p₀ < delta₀ + (mY - 1 - dstar) ∧ 1 ≤ mY - 1 - 2 * dstar := by
  have hmY := hn.hmY; have hds1 := hn.hd1
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have hdp : 1 ≤ d := hv.elim (fun hl => hl.hd_pos) (fun hr => hr.hd_pos)
  have hdl : d ≤ dstar := hv.elim (fun hl => hl.hd_le) (fun hr => hr.hd_le)
  rcases hcC with ⟨tc, _hXL, htc_gt, _hnotB, _hlo, hhi, _hltX⟩ | ⟨tc, hRY, htc_lo, htc_hi⟩
  · exact ⟨by omega, by omega⟩
  · have hR : OnR X Y dstar delta₀ cC tc := hRY.elim Or.inr (fun h => Or.inl h.1)
    have htc1 : dstar + 1 ≤ tc := onR_pos hR
    let s_max := mY - 1 - 2 * dstar
    have hsmax1 : 1 ≤ s_max := by omega
    have hsmax_le : s_max ≤ d := by omega
    have htc_le_s : tc ≤ dstar + s_max := by omega
    rcases hv with hl | hr
    · have hhstep : ∀ (s : Nat) (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hsnz : s % d ≠ 0),
          Y ⟨dstar + s, by omega⟩ = Y ⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ := by
        intro s
        refine Nat.strongRecOn (motive := fun s => ∀ (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hsnz : s % d ≠ 0),
            Y ⟨dstar + s, by omega⟩ = Y ⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩) s (fun s ih => ?_)
        intro hs1 hsd hsnz
        by_cases hlt : s < d
        · have hidx : (⟨dstar + s, by omega⟩ : Fin mY) =
              ⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt])
          rw [hidx]
        · have hgt : d < s := by
            by_cases heq : s = d
            · subst heq; rw [Nat.mod_self] at hsnz; exact absurd rfl hsnz
            · omega
          have h1 := hl.hstep s hgt hsd
          have hs' : (s - d) % d ≠ 0 := by
            have h2 : s - d + d = s := by omega
            intro h0
            have h3 : s % d = 0 := by
              rw [← h2, Nat.add_mod_right]; exact h0
            exact hsnz h3
          have hih := ih (s - d) (by omega) (by
            by_cases h0 : s - d = 0
            · rw [h0, Nat.zero_mod] at hs'; exact absurd rfl hs'
            · omega) (by omega) hs'
          have hidx : (⟨dstar + s - d, by omega⟩ : Fin mY) = ⟨dstar + (s - d), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hm : (s - d) % d = s % d := by
            have h2 : s - d + d = s := by omega
            have h3 := congrArg (· % d) h2
            rw [Nat.add_mod_right] at h3; exact h3
          have hidx2 : (⟨dstar + (s - d) % d, by have := Nat.mod_lt (s - d) hdp; omega⟩ : Fin mY) =
              ⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ := Fin.ext (by dsimp; rw [hm])
          rw [h1, hidx, hih, hidx2]
      have hhstep0 : ∀ (s : Nat) (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hs0 : s % d = 0),
          Y ⟨dstar + s, by omega⟩ = .col x := by
        intro s
        refine Nat.strongRecOn (motive := fun s => ∀ (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hs0 : s % d = 0),
            Y ⟨dstar + s, by omega⟩ = .col x) s (fun s ih => ?_)
        intro hs1 hsd hs0
        by_cases heq : s = d
        · have hidx : (⟨dstar + s, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hl.ha
        · have hgt : d < s := by
            by_cases hlt : s < d
            · rw [Nat.mod_eq_of_lt hlt] at hs0; omega
            · omega
          have h1 := hl.hstep s hgt hsd
          have hidx : (⟨dstar + s - d, by omega⟩ : Fin mY) = ⟨dstar + (s - d), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hs0' : (s - d) % d = 0 := by
            have h2 : s - d + d = s := by omega
            rw [← h2, Nat.add_mod_right] at hs0; exact hs0
          have h1_pos : 1 ≤ s - d := by
            by_cases h0 : s - d = 0
            · omega
            · omega
          have hih := ih (s - d) (by omega) h1_pos (by omega) hs0'
          rw [h1, hidx, hih]
      have hY_tcd : Y ⟨dstar + (tc - d), by omega⟩ = .col y := by
        have h1 := onR_shift_neg_Y hn hR (by omega) hdp hdl
        have hidx : (⟨dstar + tc - d, by omega⟩ : Fin mY) = ⟨dstar + (tc - d), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← hidx, h1]; exact hl.hb
      rcases cycle_two_sided_hit hdp hdl hsmax1 hsmax_le htc1 htc_le_s with
          ⟨T, hT1, hstep, hhit⟩ | ⟨T, hT1, hstep, hhit1, hhit2⟩
      · have hwalk : ∀ k : Nat, 1 ≤ k → k ≤ T →
            (∀ j, 1 ≤ j → j < k → (j * tc) % d ≠ 0 ∧ s_max ≤ (j * tc) % d ∧ tc + (j * tc) % d ≤ dstar + d) →
            ((k * tc) % d = 0 → Y ⟨dstar + d, by omega⟩ = .col y) ∧
            ((k * tc) % d ≠ 0 → Y ⟨dstar + (k * tc) % d, by have := Nat.mod_lt (k * tc) hdp; omega⟩ = .col y) := by
          intro k
          induction k with
          | zero => intro h0; omega
          | succ k ih =>
            intro hk1 hkT hprev
            by_cases hk0 : k = 0
            · subst hk0
              have hm1 : 1 * tc = tc := Nat.one_mul tc
              have htcd : (tc - d) % d = tc % d := by
                have h1 : tc - d + d = tc := by omega
                have h2 := congrArg (· % d) h1
                rw [Nat.add_mod_right] at h2; exact h2
              constructor
              · intro h0
                rw [hm1] at h0
                have hs0' : (tc - d) % d = 0 := by rw [htcd]; exact h0
                have hx := hhstep0 (tc - d) (by omega) (by omega) hs0'
                exact hl.ha.trans (hx.symm.trans hY_tcd)
              · intro hnz
                rw [hm1] at hnz
                have hs' : (tc - d) % d ≠ 0 := by rw [htcd]; exact hnz
                have hy := hhstep (tc - d) (by omega) (by omega) hs'
                have hidx : (⟨dstar + (tc - d) % d, by have := Nat.mod_lt (tc - d) hdp; omega⟩ : Fin mY) =
                    ⟨dstar + (1 * tc) % d, by have := Nat.mod_lt (1 * tc) hdp; omega⟩ :=
                  Fin.ext (by dsimp; rw [htcd, hm1])
                rw [← hidx]; exact hy.symm.trans hY_tcd
            · have hk1' : 1 ≤ k := by omega
              have hpk := hprev k hk1' (by omega)
              have hih := ih hk1' (by omega) (fun j hj1 hjk => hprev j hj1 (by omega))
              have hkm : (k * tc) % d < d := Nat.mod_lt _ hdp
              have hYk : Y ⟨dstar + (k * tc) % d, by omega⟩ = .col y := hih.2 hpk.1
              have hmir := hl.hmir ((k * tc) % d) (by omega) hkm
              have hR' := onR_shift_neg_Y hn hR (by omega) (j := d - (k * tc) % d) (by omega) (by omega)
              have hidx1 : (⟨dstar + tc - (d - (k * tc) % d), by omega⟩ : Fin mY) =
                  ⟨dstar + (tc - d + (k * tc) % d), by omega⟩ := Fin.ext (by dsimp; omega)
              have hYstep : Y ⟨dstar + (tc - d + (k * tc) % d), by omega⟩ = .col y := by
                rw [← hidx1, hR', ← hmir, hYk]
              have hmod_eq : (tc - d + (k * tc) % d) % d = ((k + 1) * tc) % d := by
                have h1 : tc - d + (k * tc) % d + d = (k * tc) % d + tc := by omega
                have h2 : (k + 1) * tc = k * tc + tc := by rw [Nat.add_mul, Nat.one_mul]
                rw [← Nat.add_mod_right _ d, h1, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d),
                  ← Nat.add_mod, h2]
              constructor
              · intro h0
                have h0' : (tc - d + (k * tc) % d) % d = 0 := by rw [hmod_eq]; exact h0
                have hx := hhstep0 (tc - d + (k * tc) % d) (by omega) (by omega) h0'
                exact hl.ha.trans (hx.symm.trans hYstep)
              · intro hnz
                have hnz' : (tc - d + (k * tc) % d) % d ≠ 0 := by rw [hmod_eq]; exact hnz
                have hy := hhstep (tc - d + (k * tc) % d) (by omega) (by omega) hnz'
                have hidx : (⟨dstar + (tc - d + (k * tc) % d) % d, by have := Nat.mod_lt (tc - d + (k * tc) % d) hdp; omega⟩ : Fin mY) =
                    ⟨dstar + ((k + 1) * tc) % d, by have := Nat.mod_lt ((k + 1) * tc) hdp; omega⟩ :=
                  Fin.ext (by dsimp; rw [hmod_eq])
                rw [← hidx]; exact hy.symm.trans hYstep
        have hres := hwalk T hT1 (Nat.le_refl T) hstep
        rcases hhit with h0 | ⟨h1, hlt⟩
        · have hx := hres.1 h0
          rw [hl.ha] at hx
          exact absurd (sym_col_inj_r hx) hxy
        · have hy := hres.2 (by omega)
          have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hy
          have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 h1 (by omega) (by omega) hslot
          exact ⟨by omega, hsmax1⟩
      · have hwalk : ∀ k : Nat, k ≤ T →
            ((d - (k * tc) % d) % d = 0 → Y ⟨dstar + d, by omega⟩ = .col x) ∧
            ((d - (k * tc) % d) % d ≠ 0 →
              Y ⟨dstar + (d - (k * tc) % d) % d, by have := Nat.mod_lt (d - (k * tc) % d) hdp; omega⟩ = .col x) := by
          intro k
          induction k with
          | zero =>
            intro _
            have hr0 : (d - (0 * tc) % d) % d = 0 := by
              rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
            exact ⟨fun _ => hl.ha, fun h => absurd hr0 h⟩
          | succ k ih =>
            intro hkT
            have hpk := hstep k (by omega)
            have hih := ih (by omega)
            let r := (d - (k * tc) % d) % d
            let s := ((dstar - r) / d) * d + r
            have hr_lt : r < d := Nat.mod_lt _ hdp
            have hs_mod : s % d = r := by
              dsimp [s]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
            have hs1 : 1 ≤ s := Nat.le_trans hsmax1 hpk.1
            have hs_le : s ≤ dstar := hpk.2.1
            have hYs : Y ⟨dstar + s, by omega⟩ = .col x := by
              rcases hpk.2.2.2.2.2 with hk0 | ⟨hr_nz, _⟩
              · subst hk0
                have hr0 : r = 0 := by dsimp [r]; rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
                have hx := hih.1 hr0
                have hs0 : s % d = 0 := by rw [hs_mod, hr0]
                exact hhstep0 s hs1 hs_le hs0
              · have hx := hih.2 hr_nz
                have hs_nz : s % d ≠ 0 := by rw [hs_mod]; exact hr_nz
                have hy := hhstep s hs1 hs_le hs_nz
                have hidx : (⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
                  Fin.ext (by dsimp; rw [hs_mod])
                rw [hy, hidx]; exact hx
            let u := tc - s
            have hu1 : 1 ≤ u := hpk.2.2.2.1
            have hu_lt_d : u < d := hpk.2.2.2.2.1
            have hud : u ≤ dstar := Nat.le_trans (Nat.le_of_lt hu_lt_d) hdl
            have hR' := onR_shift_neg_Y hn hR (by omega) hu1 hud
            have hidx1 : (⟨dstar + tc - u, by omega⟩ : Fin mY) = ⟨dstar + s, by omega⟩ :=
              Fin.ext (by dsimp [u]; omega)
            have hYu : Y ⟨dstar - u, by omega⟩ = .col x := by
              rw [← hYs, ← hidx1, hR']
            have hm := hl.hmir (d - u) (by omega) (by omega)
            have hidx2 : (⟨dstar - (d - (d - u)), by omega⟩ : Fin mY) = ⟨dstar - u, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hmod_next : (d - ((k + 1) * tc) % d) % d = d - u := by
              have hkm : (k * tc) % d < d := Nat.mod_lt _ hdp
              have hjMr : ((k * tc) % d + r) % d = 0 := by
                by_cases hm0 : (k * tc) % d = 0
                · have hr0 : r = 0 := by dsimp [r]; rw [hm0, Nat.sub_zero, Nat.mod_self]
                  rw [hm0, hr0, Nat.add_zero, Nat.zero_mod]
                · have hr_eq : r = d - (k * tc) % d := by dsimp [r]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hr_eq]; have h1 : (k * tc) % d + (d - (k * tc) % d) = d := by omega
                  rw [h1, Nat.mod_self]
              have hsum : (k + 1) * tc + (d - u) = (k * tc + r) + (((dstar - r) / d) + 1) * d := by
                have h1 : (k + 1) * tc = k * tc + tc := by rw [Nat.add_mul, Nat.one_mul]
                have h2 : s + d = r + (((dstar - r) / d) + 1) * d := by
                  dsimp [s]; rw [Nat.add_mul]; omega
                dsimp [u]; rw [h1]; omega
              have hmod0 : (((k + 1) * tc) % d + (d - u)) % d = 0 := by
                have hjm_mod : (k * tc + r) % d = 0 := by
                  rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt, hjMr]
                have h1 := congrArg (· % d) hsum
                rw [Nat.add_mul_mod_self_right, hjm_mod] at h1
                have h2 : (((k + 1) * tc) % d + (d - u)) % d = ((k + 1) * tc + (d - u)) % d := by
                  rw [Nat.add_mod ((k + 1) * tc) (d - u) d, Nat.mod_eq_of_lt (by omega : d - u < d)]
                rw [h2, h1]
              have hzm : ((k + 1) * tc) % d < d := Nat.mod_lt _ hdp
              have hzw : ((k + 1) * tc) % d + (d - u) = d := by
                have h1 : (((k + 1) * tc) % d + (d - u)) / d * d + (((k + 1) * tc) % d + (d - u)) % d =
                    ((k + 1) * tc) % d + (d - u) := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
                rw [hmod0, Nat.add_zero] at h1
                have hq1 : (((k + 1) * tc) % d + (d - u)) / d = 1 := by
                  have hlt2 : ((k + 1) * tc) % d + (d - u) < d * 2 := by omega
                  have hq_le : (((k + 1) * tc) % d + (d - u)) / d ≤ 1 :=
                    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt2)
                  by_cases hq0 : (((k + 1) * tc) % d + (d - u)) / d = 0
                  · have hzero : ((k + 1) * tc) % d + (d - u) = 0 := by rw [← h1, hq0, Nat.zero_mul]
                    exact absurd hzero (by omega)
                  · exact Nat.le_antisymm hq_le (Nat.pos_of_ne_zero hq0)
                rw [hq1, Nat.one_mul] at h1; exact h1.symm
              have hsub : d - ((k + 1) * tc) % d = d - u := by omega
              rw [hsub, Nat.mod_eq_of_lt (by omega)]
            constructor
            · intro h0; rw [hmod_next] at h0; omega
            · intro _
              have hidx3 : (⟨dstar + (d - ((k + 1) * tc) % d) % d,
                  by have := Nat.mod_lt (d - ((k + 1) * tc) % d) hdp; omega⟩ : Fin mY) =
                  ⟨dstar + (d - u), by omega⟩ := Fin.ext (by dsimp; rw [hmod_next])
              rw [hidx3, hm, hidx2, hYu]
        have hx := (hwalk T (Nat.le_refl T)).2 (by omega)
        have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem (by omega) hx
        have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hhit1 (by omega) (by omega) hslot
        exact ⟨by omega, hsmax1⟩
    · have hY_per_rem : ∀ (u : Nat) (_hu1 : 1 ≤ u) (hud : u ≤ dstar) (_hu0 : u % d = 0),
          Y ⟨dstar - u, by omega⟩ = .col x := by
        intro u
        refine Nat.strongRecOn (motive := fun u => ∀ (_hu1 : 1 ≤ u) (hud : u ≤ dstar) (_hu0 : u % d = 0),
            Y ⟨dstar - u, by omega⟩ = .col x) u (fun u ih => ?_)
        intro hu1 hud hu0
        by_cases heq : u = d
        · have hidx : (⟨dstar - u, by omega⟩ : Fin mY) = ⟨dstar - d, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hr.ha
        · have hgt : d < u := by
            by_cases hlt : u < d
            · rw [Nat.mod_eq_of_lt hlt] at hu0; omega
            · omega
          have h1 := hr.hper (dstar - u) (by omega)
          have hidx : (⟨dstar - u + d, by omega⟩ : Fin mY) = ⟨dstar - (u - d), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hu0' : (u - d) % d = 0 := by
            have h2 : u - d + d = u := by omega
            have h3 := congrArg (· % d) h2
            rw [Nat.add_mod_right] at h3; rw [h3]; exact hu0
          rw [h1, hidx]
          exact ih (u - d) (by omega) (by omega) (by omega) hu0'
      have hY_per_nz : ∀ (u : Nat) (_hu1 : 1 ≤ u) (hud : u ≤ dstar) (_hunz : u % d ≠ 0),
          Y ⟨dstar - u, by omega⟩ = Y ⟨dstar + (d - u % d), by have := Nat.mod_lt u hdp; omega⟩ := by
        intro u
        refine Nat.strongRecOn (motive := fun u => ∀ (_hu1 : 1 ≤ u) (hud : u ≤ dstar) (_hunz : u % d ≠ 0),
            Y ⟨dstar - u, by omega⟩ = Y ⟨dstar + (d - u % d), by have := Nat.mod_lt u hdp; omega⟩) u (fun u ih => ?_)
        intro hu1 hud hunz
        by_cases hlt : u < d
        · have hm := hr.hmir (d - u) (by omega) (by omega)
          have hidx : (⟨dstar - (d - (d - u)), by omega⟩ : Fin mY) = ⟨dstar - u, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨dstar + (d - u % d), by have := Nat.mod_lt u hdp; omega⟩ : Fin mY) =
              ⟨dstar + (d - u), by omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt])
          rw [← hidx, ← hm, hidx2]
        · have hgt : d < u := by
            by_cases heq : u = d
            · subst heq; rw [Nat.mod_self] at hunz; exact absurd rfl hunz
            · omega
          have h1 := hr.hper (dstar - u) (by omega)
          have hidx : (⟨dstar - u + d, by omega⟩ : Fin mY) = ⟨dstar - (u - d), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hm : (u - d) % d = u % d := by
            have h2 : u - d + d = u := by omega
            have h3 := congrArg (· % d) h2
            rw [Nat.add_mod_right] at h3; exact h3
          have hunz' : (u - d) % d ≠ 0 := by rw [hm]; exact hunz
          have hih := ih (u - d) (by omega) (by
            by_cases h0 : u - d = 0
            · rw [h0, Nat.zero_mod] at hunz'; exact absurd rfl hunz'
            · omega) (by omega) hunz'
          have hidx2 : (⟨dstar + (d - (u - d) % d), by have := Nat.mod_lt (u - d) hdp; omega⟩ : Fin mY) =
              ⟨dstar + (d - u % d), by have := Nat.mod_lt u hdp; omega⟩ := Fin.ext (by dsimp; rw [hm])
          rw [h1, hidx, hih, hidx2]
      let c := tc % d
      by_cases hc0 : c = 0
      · have hR' := onR_shift_neg_Y hn hR (by omega) (j := tc - d) (by omega) (by omega)
        have hidx : (⟨dstar + tc - (tc - d), by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hu0 : (tc - d) % d = 0 := by
          have h1 : tc - d + d = tc := by omega
          have h2 := congrArg (· % d) h1
          rw [Nat.add_mod_right] at h2; rw [h2]; exact hc0
        have hx := hY_per_rem (tc - d) (by omega) (by omega) hu0
        have hhb := hr.hb
        rw [← hidx, hR', hx] at hhb
        exact absurd (sym_col_inj_r hhb) hxy
      · have hc1 : 1 ≤ c := by omega
        have hcd : c < d := Nat.mod_lt _ hdp
        have hwalk : ∀ k : Nat, ∀ (r_cur : Nat) (_hr1 : 1 ≤ r_cur) (hr_lt : r_cur < d),
            Y ⟨dstar + r_cur, by omega⟩ = .col y →
            ((r_cur + k * (d - c)) % d = 0) →
            (∃ j, ∃ (_hj1 : 1 ≤ j), ∃ (_hj_lt : j < s_max), Y ⟨dstar + j, by omega⟩ = .col y) := by
          intro k
          induction k with
          | zero =>
            intro r_cur hr1 hr_lt _ h0
            rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hr_lt] at h0
            omega
          | succ k ih =>
            intro r_cur hr1 hr_lt hYr h0
            by_cases hnow : r_cur < s_max
            · exact ⟨r_cur, hr1, hnow, hYr⟩
            · have hr_ge : s_max ≤ r_cur := by omega
              let u := tc - r_cur
              have hu1 : 1 ≤ u := by omega
              have hud : u ≤ dstar := by omega
              have hR' := onR_shift_neg_Y hn hR (by omega) hu1 hud
              have hidx : (⟨dstar + tc - u, by omega⟩ : Fin mY) = ⟨dstar + r_cur, by omega⟩ :=
                Fin.ext (by dsimp [u]; omega)
              have hYu : Y ⟨dstar - u, by omega⟩ = .col y := by rw [← hYr, ← hidx, hR']
              by_cases hu0 : u % d = 0
              · exfalso; have hx := hY_per_rem u hu1 hud hu0
                rw [hYu] at hx; exact hxy (sym_col_inj_r hx.symm)
              · let r_next := d - u % d
                have hum_lt : u % d < d := Nat.mod_lt u hdp
                have hrn1 : 1 ≤ r_next := by dsimp [r_next]; omega
                have hrn_lt : r_next < d := by
                  have hnz : u % d ≠ 0 := hu0
                  dsimp [r_next]; omega
                have hy' := (hY_per_nz u hu1 hud hu0).symm.trans hYu
                have hmod_next : r_next % d = (r_cur + (d - c)) % d := by
                  have htd : (tc / d) * d + c = tc := by
                    dsimp [c]; rw [Nat.mul_comm]; exact Nat.div_add_mod tc d
                  have hud_eq : (u / d) * d + u % d = u := by
                    rw [Nat.mul_comm]; exact Nat.div_add_mod u d
                  have hrc_le : r_cur ≤ tc := by omega
                  have hc_le : c ≤ d := Nat.le_of_lt hcd
                  have hum_le : u % d ≤ d := Nat.le_of_lt hum_lt
                  have hsum : r_next + (tc / d + 1) * d = r_cur + (d - c) + (u / d + 1) * d := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
                    have hrn_eq : r_next = d - u % d := rfl
                    have hu_eq : u = tc - r_cur := rfl
                    rw [hrn_eq]; omega
                  have h2 := congrArg (· % d) hsum
                  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h2
                  exact h2
                have h0' : (r_next + k * (d - c)) % d = 0 := by
                  rw [Nat.add_mod, hmod_next, ← Nat.add_mod]
                  have h1 : r_cur + (d - c) + k * (d - c) = r_cur + (k + 1) * (d - c) := by
                    rw [Nat.succ_mul]; omega
                  rw [h1]; exact h0
                exact ih r_next hrn1 hrn_lt hy' h0'
        have hstep0 : ∃ j, ∃ (_hj1 : 1 ≤ j), ∃ (_hj_lt : j < s_max), Y ⟨dstar + j, by omega⟩ = .col y := by
          let u0 := tc - d
          have hu01 : 1 ≤ u0 := by omega
          have hu0d : u0 ≤ dstar := by omega
          have hR0 := onR_shift_neg_Y hn hR (by omega) hu01 hu0d
          have hidx0 : (⟨dstar + tc - u0, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
            Fin.ext (by dsimp [u0]; omega)
          have hYu0 : Y ⟨dstar - u0, by omega⟩ = .col y := by
            have hhb := hr.hb
            rw [← hhb, ← hidx0, hR0]
          have hu0m_eq : u0 % d = c := by
            have h1 : u0 + d = tc := by dsimp [u0]; omega
            have h2 := congrArg (· % d) h1
            rw [Nat.add_mod_right] at h2; exact h2
          have hu0_nz : u0 % d ≠ 0 := by rw [hu0m_eq]; exact hc0
          let r1 := d - u0 % d
          have hu0m : u0 % d < d := Nat.mod_lt u0 hdp
          have hr1_pos : 1 ≤ r1 := by dsimp [r1]; omega
          have hr1_lt : r1 < d := by have : u0 % d ≠ 0 := hu0_nz; dsimp [r1]; omega
          have hy1 := (hY_per_nz u0 hu01 hu0d hu0_nz).symm.trans hYu0
          have hr1_eq : r1 = d - c := by dsimp [r1]; rw [hu0m_eq]
          have hsum0 : (r1 + (d - 1) * (d - c)) % d = 0 := by
            have h1 : r1 + (d - 1) * (d - c) = d * (d - c) := by
              rw [hr1_eq]
              have h2 : (d - c) + (d - 1) * (d - c) = (1 + (d - 1)) * (d - c) := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [h2]; congr 1; omega
            rw [h1, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
          exact hwalk (d - 1) r1 hr1_pos hr1_lt hy1 hsum0
        rcases hstep0 with ⟨j, hj1, hj_lt, hYj⟩
        have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hYj
        have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hj1 (by omega) (by omega) hslot
        exact ⟨by omega, hsmax1⟩

private theorem vcore_l_hstep_nz {mY q dstar d : Nat} {Y : PWord mY q} {x y : Fin q}
    (hl : VcoreLeftTwoClose Y dstar x y d) :
    ∀ (s : Nat) (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hsnz : s % d ≠ 0),
      Y ⟨dstar + s, by have := hl.hmY; have := hl.hd_le; omega⟩ =
        Y ⟨dstar + s % d, by have := hl.hmY; have := hl.hd_le; have := Nat.mod_lt s hl.hd_pos; omega⟩ := by
  have hmY := hl.hmY; have hdp := hl.hd_pos; have hdl := hl.hd_le
  intro s
  refine Nat.strongRecOn (motive := fun s => ∀ (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hsnz : s % d ≠ 0),
      Y ⟨dstar + s, by omega⟩ = Y ⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩) s (fun s ih => ?_)
  intro hs1 hsd hsnz
  by_cases hlt : s < d
  · have hidx : (⟨dstar + s, by omega⟩ : Fin mY) =
        ⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt])
    rw [hidx]
  · have hgt : d < s := by
      by_cases heq : s = d
      · subst heq; rw [Nat.mod_self] at hsnz; exact absurd rfl hsnz
      · omega
    have h1 := hl.hstep s hgt hsd
    have hs' : (s - d) % d ≠ 0 := by
      have h2 : s - d + d = s := by omega
      have h3 := congrArg (· % d) h2
      rw [Nat.add_mod_right] at h3
      intro h0; rw [h3] at h0; exact hsnz h0
    have hs'_pos : 1 ≤ s - d := by
      by_cases h0 : s - d = 0
      · rw [h0, Nat.zero_mod] at hs'; exact absurd rfl hs'
      · omega
    have hih := ih (s - d) (by omega) hs'_pos (by omega) hs'
    have hidx : (⟨dstar + s - d, by omega⟩ : Fin mY) = ⟨dstar + (s - d), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hm : (s - d) % d = s % d := by
      have h2 : s - d + d = s := by omega
      have h3 := congrArg (· % d) h2
      rw [Nat.add_mod_right] at h3; exact h3
    have hidx2 : (⟨dstar + (s - d) % d, by have := Nat.mod_lt (s - d) hdp; omega⟩ : Fin mY) =
        ⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ := Fin.ext (by dsimp; rw [hm])
    rw [h1, hidx, hih, hidx2]

private theorem vcore_l_hstep_rem {mY q dstar d : Nat} {Y : PWord mY q} {x y : Fin q}
    (hl : VcoreLeftTwoClose Y dstar x y d) :
    ∀ (s : Nat) (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hs0 : s % d = 0),
      Y ⟨dstar + s, by have := hl.hmY; have := hl.hd_le; omega⟩ = .col x := by
  have hmY := hl.hmY; have hdp := hl.hd_pos; have hdl := hl.hd_le
  intro s
  refine Nat.strongRecOn (motive := fun s => ∀ (_hs1 : 1 ≤ s) (hsd : s ≤ dstar) (_hs0 : s % d = 0),
      Y ⟨dstar + s, by omega⟩ = .col x) s (fun s ih => ?_)
  intro hs1 hsd hs0
  by_cases heq : s = d
  · have hidx : (⟨dstar + s, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hl.ha
  · have hgt : d < s := by
      by_cases hlt : s < d
      · rw [Nat.mod_eq_of_lt hlt] at hs0; omega
      · omega
    have h1 := hl.hstep s hgt hsd
    have hidx : (⟨dstar + s - d, by omega⟩ : Fin mY) = ⟨dstar + (s - d), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hs0' : (s - d) % d = 0 := by
      have h2 : s - d + d = s := by omega
      have h3 := congrArg (· % d) h2
      rw [Nat.add_mod_right] at h3; rw [h3]; exact hs0
    have hih := ih (s - d) (by omega) (by omega) (by omega) hs0'
    rw [h1, hidx, hih]

private theorem vcore_l_anch_contra {mX mY q dstar delta₀ p₀ d ka : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y) (hax : a ≠ x)
    (hl : VcoreLeftTwoClose Y dstar x y d)
    (hKd : p₀ - (dstar + delta₀) ≤ d)
    (hK_small : ∀ j, 1 ≤ j → j < p₀ - (dstar + delta₀) → dstar + j < mY - 1 - dstar)
    (hanch : AnchorX X Y dstar a ka) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hdp := hl.hd_pos; have hdl := hl.hd_le; have hka_le := hanch.hka_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  let K := p₀ - (dstar + delta₀)
  have hK1 : 1 ≤ K := by omega
  have hKd' : K ≤ d := hKd
  by_cases hka_lt : ka < d
  · have hstep_k : ∀ k : Nat, ∀ (i_cur : Nat) (_hic : i_cur < d),
        X ⟨i_cur, by omega⟩ = .col x →
        ((i_cur + d - ka) % d + k * (d - (ka + K) % d)) % d = 0 → False := by
      intro k
      induction k with
      | zero =>
        intro i_cur hic hXic h0
        rw [Nat.zero_mul, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d)] at h0
        have heq : i_cur = ka := by
          by_cases hlt : i_cur < ka
          · have h1 : i_cur + d - ka < d := by omega
            rw [Nat.mod_eq_of_lt h1] at h0; omega
          · have h1 : i_cur + d - ka = (i_cur - ka) + d := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        have hidx : (⟨i_cur, by omega⟩ : Fin mX) = ⟨ka, by omega⟩ := Fin.ext (by dsimp; exact heq)
        rw [hidx, hanch.hX] at hXic
        exact hax (sym_col_inj_r hXic)
      | succ k ih =>
        intro i_cur hic hXic h0
        by_cases heq : i_cur = ka
        · have hidx : (⟨i_cur, by omega⟩ : Fin mX) = ⟨ka, by omega⟩ := Fin.ext (by dsimp; exact heq)
          rw [hidx, hanch.hX] at hXic
          exact hax (sym_col_inj_r hXic)
        · let r_cur := (i_cur + d - ka) % d
          have hr1 : 1 ≤ r_cur := by
            rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
            · have h1 : i_cur + d - ka < d := by omega
              dsimp [r_cur]; rw [Nat.mod_eq_of_lt h1]; omega
            · have h1 : i_cur + d - ka = (i_cur - ka) + d := by omega
              dsimp [r_cur]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          have hr_lt : r_cur < d := Nat.mod_lt _ hdp
          have hYr : Y ⟨dstar + r_cur, by omega⟩ = .col x := by
            rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
            · let r := ka - i_cur
              have h1 : i_cur + d - ka = d - r := by omega
              have hrm : r_cur = d - r := by dsimp [r_cur]; rw [h1, Nat.mod_eq_of_lt (by omega)]
              have hneg := hanch.hneg r (by omega) (by omega)
              have hidx1 : (⟨ka - r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp [r]; omega)
              rw [hidx1, hXic] at hneg
              have hm := hl.hmir (d - r) (by omega) (by omega)
              have hidx2 : (⟨dstar - (d - (d - r)), by omega⟩ : Fin mY) = ⟨dstar - r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx3 : (⟨dstar + (d - r), by omega⟩ : Fin mY) = ⟨dstar + r_cur, by omega⟩ :=
                Fin.ext (by dsimp; rw [hrm])
              rw [← hidx3, hm, hidx2, ← hneg]
            · let r := i_cur - ka
              have h1 : i_cur + d - ka = r + d := by omega
              have hrm : r_cur = r := by
                dsimp [r_cur]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hpos := hanch.hpos r (by omega) (by omega)
              have hidx1 : (⟨ka + r, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp [r]; omega)
              have hidx2 : (⟨dstar + r, by omega⟩ : Fin mY) = ⟨dstar + r_cur, by omega⟩ :=
                Fin.ext (by dsimp; rw [hrm])
              rw [hidx1, hXic, hidx2] at hpos
              exact hpos.symm
          by_cases hltK : r_cur < K
          · have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem (by omega) hYr
            have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hr1 (by omega)
              (hK_small r_cur hr1 hltK) hslot
            omega
          · let i_next := r_cur - K
            have hin_lt : i_next < d := by omega
            have hX_next : X ⟨i_next, by omega⟩ = .col x := by
              have hp := hfm0 i_next (by omega)
              have hidx : (⟨i_next + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + r_cur), by omega⟩ :=
                Fin.ext (by dsimp [i_next, K]; omega)
              have hfc := hn.hfc0.2 (delta₀ + (dstar + r_cur)) (by omega) (dstar + r_cur) (by omega) (by omega)
              rw [hidx, hfc, hYr] at hp; exact hp
            have hcm : (ka + K) % d < d := Nat.mod_lt _ hdp
            have hmod_next : (i_next + d - ka) % d = (r_cur + (d - (ka + K) % d)) % d := by
              have hkd : ((ka + K) / d) * d + (ka + K) % d = ka + K := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
              have hsum : (i_next + d - ka) + ((ka + K) / d + 1) * d =
                  r_cur + (d - (ka + K) % d) + d := by
                rw [Nat.add_mul, Nat.one_mul]; dsimp [i_next, K] at *; omega
              have h1 := congrArg (· % d) hsum
              rw [Nat.add_mul_mod_self_right, Nat.add_mod_right] at h1
              exact h1
            have h0' : ((i_next + d - ka) % d + k * (d - (ka + K) % d)) % d = 0 := by
              rw [Nat.add_mod, hmod_next, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d), ← Nat.add_mod]
              have h1 : r_cur + (d - (ka + K) % d) + k * (d - (ka + K) % d) =
                  r_cur + (k + 1) * (d - (ka + K) % d) := by rw [Nat.succ_mul]; omega
              rw [h1]
              have h2 : (r_cur + (k + 1) * (d - (ka + K) % d)) % d = 0 := h0
              exact h2
            exact ih i_next hin_lt hX_next h0'
    let i₀ := d - K
    have hi0_lt : i₀ < d := by omega
    have hXi0 : X ⟨i₀, by omega⟩ = .col x := by
      have hp := hfm0 i₀ (by omega)
      have hidx : (⟨i₀ + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + d), by omega⟩ :=
        Fin.ext (by dsimp [i₀, K]; omega)
      have hfc := hn.hfc0.2 (delta₀ + (dstar + d)) (by omega) (dstar + d) (by omega) (by omega)
      rw [hidx, hfc, hl.ha] at hp; exact hp
    by_cases heq0 : i₀ = ka
    · have hidx : (⟨i₀, by omega⟩ : Fin mX) = ⟨ka, by omega⟩ := Fin.ext (by dsimp; exact heq0)
      rw [hidx, hanch.hX] at hXi0
      exact hax (sym_col_inj_r hXi0)
    · by_cases hcm0 : (ka + K) % d = 0
      · have : i₀ = ka := by
          have hkd : ((ka + K) / d) * d + (ka + K) % d = ka + K := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
          rw [hcm0, Nat.add_zero] at hkd
          have h1 : (ka + K) / d = 1 := by
            have hq_pos : 1 ≤ (ka + K) / d := by
              by_cases hq0 : (ka + K) / d = 0
              · rw [hq0, Nat.zero_mul] at hkd; omega
              · exact Nat.pos_of_ne_zero hq0
            have hq_lt : (ka + K) / d < 2 := Nat.div_lt_of_lt_mul (by omega : ka + K < d * 2)
            omega
          rw [h1, Nat.one_mul] at hkd
          dsimp [i₀]; omega
        exact heq0 this
      · have hinit : ((i₀ + d - ka) % d + (d - 1) * (d - (ka + K) % d)) % d = 0 := by
          have hcm : (ka + K) % d < d := Nat.mod_lt _ hdp
          have hkd : ((ka + K) / d) * d + (ka + K) % d = ka + K := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
          have hsum : (i₀ + d - ka) + ((ka + K) / d) * d = (d - (ka + K) % d) + d := by
            dsimp [i₀]; omega
          have h1 : (i₀ + d - ka) % d = d - (ka + K) % d := by
            have h2 := congrArg (· % d) hsum
            rw [Nat.add_mul_mod_self_right, Nat.add_mod_right] at h2
            rw [Nat.mod_eq_of_lt (by omega : d - (ka + K) % d < d)] at h2
            exact h2
          rw [h1]
          have hmul : (d - (ka + K) % d) + (d - 1) * (d - (ka + K) % d) = d * (d - (ka + K) % d) := by
            have h2 : (d - (ka + K) % d) + (d - 1) * (d - (ka + K) % d) =
                (1 + (d - 1)) * (d - (ka + K) % d) := by rw [Nat.add_mul, Nat.one_mul]
            rw [h2]; congr 1; omega
          rw [hmul, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
        exact hstep_k (d - 1) i₀ hi0_lt hXi0 hinit
  · have hka_ge : d ≤ ka := by omega
    by_cases hM_le : ka + K ≤ dstar
    · let M := ka + K
      let c := M % d
      by_cases hc0 : c = 0
      · have hs1 : 1 ≤ M - d := by dsimp [M]; omega
        have hsd : M - d ≤ dstar := by dsimp [M]; omega
        have hs0 : (M - d) % d = 0 := by
          have h1 : M - d + d = M := by dsimp [M]; omega
          have h2 := congrArg (· % d) h1
          rw [Nat.add_mod_right] at h2; rw [h2]; exact hc0
        have hYx := vcore_l_hstep_rem hl (M - d) hs1 hsd hs0
        have hp := hfm0 (ka - d) (by omega)
        have hidx : (⟨ka - d + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + (M - d)), by omega⟩ :=
          Fin.ext (by dsimp [M, K]; omega)
        have hfc := hn.hfc0.2 (delta₀ + (dstar + (M - d))) (by omega) (dstar + (M - d)) (by omega) (by omega)
        have hneg := hanch.hneg d hdp hka_ge
        rw [hidx, hfc, hYx, hneg, hl.hb] at hp
        exact hxy (sym_col_inj_r hp.symm)
      · have hc_lt : c < d := Nat.mod_lt _ hdp
        have hwalk : ∀ k : Nat, ∀ (r_cur : Nat) (_hr1 : 1 ≤ r_cur) (hr_lt : r_cur < d),
            Y ⟨dstar + r_cur, by omega⟩ = .col x →
            ((r_cur + k * (d - c)) % d = 0) → False := by
          intro k
          induction k with
          | zero =>
            intro r_cur hr1 hr_lt _ h0
            rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hr_lt] at h0
            omega
          | succ k ih =>
            intro r_cur hr1 hr_lt hYr h0
            by_cases hnow : r_cur < K
            · have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem (by omega) hYr
              have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hr1 (by omega)
                (hK_small r_cur hr1 hnow) hslot
              omega
            · let t := (M - 1 - r_cur) % d
              have ht_lt : t < d := Nat.mod_lt _ hdp
              let s := M - 1 - t
              have hs_lo : M - d ≤ s := by dsimp [s]; omega
              have hs_hi : s ≤ M - 1 := by dsimp [s]; omega
              have hs1 : 1 ≤ s := by dsimp [M] at *; omega
              have hsd : s ≤ dstar := by dsimp [M] at *; omega
              have hs_mod : s % d = r_cur := by
                have htd : ((M - 1 - r_cur) / d) * d + t = M - 1 - r_cur := by
                  dsimp [t]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
                have h1 : s = ((M - 1 - r_cur) / d) * d + r_cur := by dsimp [s]; omega
                rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
              have hYs : Y ⟨dstar + s, by omega⟩ = .col x := by
                have hst := vcore_l_hstep_nz hl s hs1 hsd (by rw [hs_mod]; omega)
                have hidx : (⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ : Fin mY) =
                    ⟨dstar + r_cur, by omega⟩ := Fin.ext (by dsimp; rw [hs_mod])
                rw [hst, hidx, hYr]
              let i_cur := s - K
              have hi_lt : i_cur < ka := by dsimp [i_cur, M] at *; omega
              have hi_ge : ka - d ≤ i_cur := by dsimp [i_cur, M] at *; omega
              have hXi : X ⟨i_cur, by omega⟩ = .col x := by
                have hp := hfm0 i_cur (by omega)
                have hidx : (⟨i_cur + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + s), by omega⟩ :=
                  Fin.ext (by dsimp [i_cur, K]; omega)
                have hfc := hn.hfc0.2 (delta₀ + (dstar + s)) (by omega) (dstar + s) (by omega) (by omega)
                rw [hidx, hfc, hYs] at hp; exact hp
              let u := ka - i_cur
              have hu1 : 1 ≤ u := by omega
              have hud : u ≤ d := by omega
              have hneg := hanch.hneg u hu1 (by omega)
              have hidx1 : (⟨ka - u, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp [u]; omega)
              rw [hidx1, hXi] at hneg
              by_cases hueq : u = d
              · have hidx2 : (⟨dstar - u, by omega⟩ : Fin mY) = ⟨dstar - d, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx2, hl.hb] at hneg
                exact hxy (sym_col_inj_r hneg)
              · let r_next := d - u
                have hrn1 : 1 ≤ r_next := by dsimp [r_next]; omega
                have hrn_lt : r_next < d := by dsimp [r_next]; omega
                have hm := hl.hmir r_next hrn1 hrn_lt
                have hidx2 : (⟨dstar - (d - r_next), by omega⟩ : Fin mY) = ⟨dstar - u, by omega⟩ :=
                  Fin.ext (by dsimp [r_next]; omega)
                have hYr_next : Y ⟨dstar + r_next, by omega⟩ = .col x := by
                  rw [hm, hidx2, ← hneg]
                have hmod_next : r_next % d = (r_cur + (d - c)) % d := by
                  have hmd : (M / d) * d + c = M := by dsimp [c]; rw [Nat.mul_comm]; exact Nat.div_add_mod M d
                  have hsd_eq : (s / d) * d + r_cur = s := by
                    have h1 := Nat.div_add_mod s d
                    rw [hs_mod, Nat.mul_comm] at h1; exact h1
                  have hsum : r_next + (M / d + 1) * d = r_cur + (d - c) + (s / d + 1) * d := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
                    have hc_le : c ≤ d := Nat.le_of_lt hc_lt
                    dsimp [M] at hmd
                    dsimp [r_next, u, i_cur, M]; omega
                  have h1 := congrArg (· % d) hsum
                  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
                  exact h1
                have h0' : (r_next + k * (d - c)) % d = 0 := by
                  rw [Nat.add_mod, hmod_next, ← Nat.add_mod]
                  have h1 : r_cur + (d - c) + k * (d - c) = r_cur + (k + 1) * (d - c) := by
                    rw [Nat.succ_mul]; omega
                  rw [h1]; exact h0
                exact ih r_next hrn1 hrn_lt hYr_next h0'
        let u0 := M - ((M - 1) - (M - 1) % d)
        have hM1 : 1 ≤ M - 1 := by dsimp [M]; omega
        let t0 := (M - 1) % d
        have ht0_lt : t0 < d := Nat.mod_lt _ hdp
        let s0 := M - 1 - t0
        have hs0_lo : M - d ≤ s0 := by dsimp [s0]; omega
        have hs0_hi : s0 ≤ M - 1 := by dsimp [s0]; omega
        have hs0_1 : 1 ≤ s0 := by dsimp [M] at *; omega
        have hs0_d : s0 ≤ dstar := by dsimp [M] at *; omega
        have hs0_m : s0 % d = 0 := by
          have h1 : ((M - 1) / d) * d + t0 = M - 1 := by
            dsimp [t0]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
          have h2 : s0 = ((M - 1) / d) * d := by dsimp [s0]; omega
          rw [h2, Nat.mul_mod_left]
        have hYs0 := vcore_l_hstep_rem hl s0 hs0_1 hs0_d hs0_m
        let i0 := s0 - K
        have hXi0 : X ⟨i0, by omega⟩ = .col x := by
          have hp := hfm0 i0 (by omega)
          have hidx : (⟨i0 + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + s0), by omega⟩ :=
            Fin.ext (by dsimp [i0, K]; omega)
          have hfc := hn.hfc0.2 (delta₀ + (dstar + s0)) (by omega) (dstar + s0) (by omega) (by omega)
          rw [hidx, hfc, hYs0] at hp; exact hp
        let u1 := ka - i0
        have hu1_1 : 1 ≤ u1 := by dsimp [u1, i0, M] at *; omega
        have hu1_d : u1 ≤ d := by dsimp [u1, i0, M] at *; omega
        have hneg0 := hanch.hneg u1 hu1_1 (by omega)
        have hidx0 : (⟨ka - u1, by omega⟩ : Fin mX) = ⟨i0, by omega⟩ := Fin.ext (by dsimp [u1]; omega)
        rw [hidx0, hXi0] at hneg0
        by_cases hu1_eq : u1 = d
        · have hidx1 : (⟨dstar - u1, by omega⟩ : Fin mY) = ⟨dstar - d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1, hl.hb] at hneg0
          exact hxy (sym_col_inj_r hneg0)
        · let r1 := d - u1
          have hr1_1 : 1 ≤ r1 := by dsimp [r1]; omega
          have hr1_lt : r1 < d := by dsimp [r1]; omega
          have hm1 := hl.hmir r1 hr1_1 hr1_lt
          have hidx1 : (⟨dstar - (d - r1), by omega⟩ : Fin mY) = ⟨dstar - u1, by omega⟩ :=
            Fin.ext (by dsimp [r1]; omega)
          have hYr1 : Y ⟨dstar + r1, by omega⟩ = .col x := by rw [hm1, hidx1, ← hneg0]
          have hr1_eq : r1 = d - c := by
            have hmd : (M / d) * d + c = M := by dsimp [c]; rw [Nat.mul_comm]; exact Nat.div_add_mod M d
            have hsd_eq : (s0 / d) * d = s0 := by
              have h1 := Nat.div_add_mod s0 d
              rw [hs0_m, Nat.add_zero, Nat.mul_comm] at h1; exact h1
            have hsum : r1 + (M / d) * d = (d - c) + (s0 / d) * d := by
              have hc_le : c ≤ d := Nat.le_of_lt hc_lt
              dsimp [M] at hmd
              dsimp [r1, u1, i0, M]; omega
            have h1 := congrArg (· % d) hsum
            rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt (by omega)] at h1
            exact h1
          have hsum0 : (r1 + (d - 1) * (d - c)) % d = 0 := by
            rw [hr1_eq]
            have h1 : (d - c) + (d - 1) * (d - c) = d * (d - c) := by
              have h2 : (d - c) + (d - 1) * (d - c) = (1 + (d - 1)) * (d - c) := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [h2]; congr 1; omega
            rw [h1, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
          exact hwalk (d - 1) r1 hr1_1 hr1_lt hYr1 hsum0
    · let M := ka + K
      have hM_lo : dstar + 1 ≤ M := by omega
      have hM_hi : M ≤ dstar + K := by dsimp [M]; omega
      have hY_Md : Y ⟨dstar + (M - d), by omega⟩ = .col y := by
        have hneg := hanch.hneg d hdp hka_ge
        have hp := hfm0 (ka - d) (by omega)
        have hidx : (⟨ka - d + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + (M - d)), by omega⟩ :=
          Fin.ext (by dsimp [M, K]; omega)
        have hfc := hn.hfc0.2 (delta₀ + (dstar + (M - d))) (by omega) (dstar + (M - d)) (by omega) (by omega)
        rw [hneg, hl.hb] at hp
        rw [hidx, hfc] at hp; exact hp.symm
      rcases cycle_two_sided_hit hdp hdl hK1 hKd' hM_lo hM_hi with
          ⟨T, hT1, hstep, hhit⟩ | ⟨T, hT1, hstep, hhit1, hhit2⟩
      · have hwalk : ∀ k : Nat, 1 ≤ k → k ≤ T →
            (∀ j, 1 ≤ j → j < k → (j * M) % d ≠ 0 ∧ K ≤ (j * M) % d ∧ M + (j * M) % d ≤ dstar + d) →
            ((k * M) % d = 0 → Y ⟨dstar + d, by omega⟩ = .col y) ∧
            ((k * M) % d ≠ 0 → Y ⟨dstar + (k * M) % d, by have := Nat.mod_lt (k * M) hdp; omega⟩ = .col y) := by
          intro k
          induction k with
          | zero => intro h0; omega
          | succ k ih =>
            intro hk1 hkT hprev
            by_cases hk0 : k = 0
            · subst hk0
              have hm1 : 1 * M = M := Nat.one_mul M
              have hMd : (M - d) % d = M % d := by
                have h1 : M - d + d = M := by omega
                have h2 := congrArg (· % d) h1
                rw [Nat.add_mod_right] at h2; exact h2
              constructor
              · intro h0
                rw [hm1] at h0
                have hs0' : (M - d) % d = 0 := by rw [hMd]; exact h0
                have hx := vcore_l_hstep_rem hl (M - d) (by omega) (by dsimp [M]; omega) hs0'
                exact hl.ha.trans (hx.symm.trans hY_Md)
              · intro hnz
                rw [hm1] at hnz
                have hs' : (M - d) % d ≠ 0 := by rw [hMd]; exact hnz
                have hy := vcore_l_hstep_nz hl (M - d) (by omega) (by dsimp [M]; omega) hs'
                have hidx : (⟨dstar + (M - d) % d, by have := Nat.mod_lt (M - d) hdp; omega⟩ : Fin mY) =
                    ⟨dstar + (1 * M) % d, by have := Nat.mod_lt (1 * M) hdp; omega⟩ :=
                  Fin.ext (by dsimp; rw [hMd, hm1])
                rw [← hidx]; exact hy.symm.trans hY_Md
            · have hk1' : 1 ≤ k := by omega
              have hpk := hprev k hk1' (by omega)
              have hih := ih hk1' (by omega) (fun j hj1 hjk => hprev j hj1 (by omega))
              have hkm : (k * M) % d < d := Nat.mod_lt _ hdp
              have hYk : Y ⟨dstar + (k * M) % d, by omega⟩ = .col y := hih.2 hpk.1
              have hmir := hl.hmir ((k * M) % d) (by omega) hkm
              have hidx1 : (⟨dstar - (d - (k * M) % d), by omega⟩ : Fin mY) =
                  ⟨dstar - (d - (k * M) % d), by omega⟩ := rfl
              let i_cur := ka - (d - (k * M) % d)
              have hi_pos : 1 ≤ d - (k * M) % d := by omega
              have hi_le : d - (k * M) % d ≤ ka := by omega
              have hneg := hanch.hneg (d - (k * M) % d) hi_pos hi_le
              have hidx_i : (⟨ka - (d - (k * M) % d), by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := rfl
              have hXi : X ⟨i_cur, by omega⟩ = .col y := by
                rw [← hYk, hmir, ← hneg, hidx_i]
              have hp := hfm0 i_cur (by omega)
              have hidx_p : (⟨i_cur + p₀, by omega⟩ : Fin mX) =
                  ⟨delta₀ + (dstar + (M - d + (k * M) % d)), by omega⟩ :=
                Fin.ext (by
                  have hkm_le : (k * M) % d ≤ d := Nat.le_of_lt hkm
                  have hMeq : M = ka + K := rfl
                  dsimp [i_cur]; omega)
              have hfc := hn.hfc0.2 (delta₀ + (dstar + (M - d + (k * M) % d))) (by omega)
                (dstar + (M - d + (k * M) % d)) (by omega) (by omega)
              have hYstep : Y ⟨dstar + (M - d + (k * M) % d), by omega⟩ = .col y := by
                rw [← hXi, hp, hidx_p, hfc]
              have hmod_eq : (M - d + (k * M) % d) % d = ((k + 1) * M) % d := by
                have h1 : M - d + (k * M) % d + d = (k * M) % d + M := by omega
                have h2 : (k + 1) * M = k * M + M := by rw [Nat.add_mul, Nat.one_mul]
                have h3 := congrArg (· % d) h1
                rw [Nat.add_mod_right] at h3
                rw [h3, Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl d), ← Nat.add_mod, h2]
              constructor
              · intro h0
                have h0' : (M - d + (k * M) % d) % d = 0 := by rw [hmod_eq]; exact h0
                have hx := vcore_l_hstep_rem hl (M - d + (k * M) % d) (by omega) (by omega) h0'
                exact hl.ha.trans (hx.symm.trans hYstep)
              · intro hnz
                have hnz' : (M - d + (k * M) % d) % d ≠ 0 := by rw [hmod_eq]; exact hnz
                have hy := vcore_l_hstep_nz hl (M - d + (k * M) % d) (by omega) (by omega) hnz'
                have hidx : (⟨dstar + (M - d + (k * M) % d) % d, by have := Nat.mod_lt (M - d + (k * M) % d) hdp; omega⟩ : Fin mY) =
                    ⟨dstar + ((k + 1) * M) % d, by have := Nat.mod_lt ((k + 1) * M) hdp; omega⟩ :=
                  Fin.ext (by dsimp; rw [hmod_eq])
                rw [← hidx]; exact hy.symm.trans hYstep
        have hres := hwalk T hT1 (Nat.le_refl T) hstep
        rcases hhit with h0 | ⟨h1, hlt⟩
        · have hx := hres.1 h0
          rw [hl.ha] at hx
          exact hxy (sym_col_inj_r hx)
        · have hy := hres.2 (by omega)
          have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hy
          have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 h1 (by omega)
            (hK_small ((T * M) % d) h1 hlt) hslot
          omega
      · have hwalk : ∀ k : Nat, k ≤ T →
            ((d - (k * M) % d) % d = 0 → Y ⟨dstar + d, by omega⟩ = .col x) ∧
            ((d - (k * M) % d) % d ≠ 0 →
              Y ⟨dstar + (d - (k * M) % d) % d, by have := Nat.mod_lt (d - (k * M) % d) hdp; omega⟩ = .col x) := by
          intro k
          induction k with
          | zero =>
            intro _
            have hr0 : (d - (0 * M) % d) % d = 0 := by
              rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
            exact ⟨fun _ => hl.ha, fun h => absurd hr0 h⟩
          | succ k ih =>
            intro hkT
            have hpk := hstep k (by omega)
            have hih := ih (by omega)
            let r := (d - (k * M) % d) % d
            let s := ((dstar - r) / d) * d + r
            have hr_lt : r < d := Nat.mod_lt _ hdp
            have hs_mod : s % d = r := by
              dsimp [s]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
            have hs1 : 1 ≤ s := Nat.le_trans hK1 hpk.1
            have hs_le : s ≤ dstar := hpk.2.1
            have hYs : Y ⟨dstar + s, by omega⟩ = .col x := by
              rcases hpk.2.2.2.2.2 with hk0 | ⟨hr_nz, _⟩
              · subst hk0
                have hr0 : r = 0 := by dsimp [r]; rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
                have hs0 : s % d = 0 := by rw [hs_mod, hr0]
                exact vcore_l_hstep_rem hl s hs1 hs_le hs0
              · have hx := hih.2 hr_nz
                have hs_nz : s % d ≠ 0 := by rw [hs_mod]; exact hr_nz
                have hy := vcore_l_hstep_nz hl s hs1 hs_le hs_nz
                have hidx : (⟨dstar + s % d, by have := Nat.mod_lt s hdp; omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
                  Fin.ext (by dsimp; rw [hs_mod])
                rw [hy, hidx]; exact hx
            let u := M - s
            have hu1 : 1 ≤ u := hpk.2.2.2.1
            have hu_lt_d : u < d := hpk.2.2.2.2.1
            have hud : u ≤ dstar := Nat.le_trans (Nat.le_of_lt hu_lt_d) hdl
            let i_cur := s - K
            have hi_eq : ka - u = i_cur := by dsimp [u, i_cur, M]; omega
            have hXi : X ⟨i_cur, by omega⟩ = .col x := by
              have hp := hfm0 i_cur (by have := hpk.1; omega)
              have hidx : (⟨i_cur + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + s), by have := hpk.1; omega⟩ :=
                Fin.ext (by dsimp [i_cur, K]; have := hpk.1; omega)
              have hfc := hn.hfc0.2 (delta₀ + (dstar + s)) (by have := hpk.1; omega) (dstar + s) (by omega) (by omega)
              rw [hidx, hfc, hYs] at hp; exact hp
            have hneg := hanch.hneg u hu1 (by dsimp [u, M]; omega)
            have hidx_u : (⟨ka - u, by omega⟩ : Fin mX) = ⟨i_cur, by omega⟩ := Fin.ext (by dsimp; exact hi_eq)
            have hYu : Y ⟨dstar - u, by omega⟩ = .col x := by rw [← hXi, ← hidx_u, hneg]
            have hm := hl.hmir (d - u) (by omega) (by omega)
            have hidx2 : (⟨dstar - (d - (d - u)), by omega⟩ : Fin mY) = ⟨dstar - u, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hmod_next : (d - ((k + 1) * M) % d) % d = d - u := by
              have hkm : (k * M) % d < d := Nat.mod_lt _ hdp
              have hjMr : ((k * M) % d + r) % d = 0 := by
                by_cases hm0 : (k * M) % d = 0
                · have hr0 : r = 0 := by dsimp [r]; rw [hm0, Nat.sub_zero, Nat.mod_self]
                  rw [hm0, hr0, Nat.add_zero, Nat.zero_mod]
                · have hr_eq : r = d - (k * M) % d := by dsimp [r]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hr_eq]; have h1 : (k * M) % d + (d - (k * M) % d) = d := by omega
                  rw [h1, Nat.mod_self]
              have hsum : (k + 1) * M + (d - u) = (k * M + r) + (((dstar - r) / d) + 1) * d := by
                have h1 : (k + 1) * M = k * M + M := by rw [Nat.add_mul, Nat.one_mul]
                have h2 : s + d = r + (((dstar - r) / d) + 1) * d := by
                  dsimp [s]; rw [Nat.add_mul]; omega
                dsimp [u]; rw [h1]; omega
              have hmod0 : (((k + 1) * M) % d + (d - u)) % d = 0 := by
                have hjm_mod : (k * M + r) % d = 0 := by
                  rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt, hjMr]
                have h1 := congrArg (· % d) hsum
                rw [Nat.add_mul_mod_self_right, hjm_mod] at h1
                have h2 : (((k + 1) * M) % d + (d - u)) % d = ((k + 1) * M + (d - u)) % d := by
                  rw [Nat.add_mod ((k + 1) * M) (d - u) d, Nat.mod_eq_of_lt (by omega : d - u < d)]
                rw [h2, h1]
              have hzm : ((k + 1) * M) % d < d := Nat.mod_lt _ hdp
              have hzw : ((k + 1) * M) % d + (d - u) = d := by
                have h1 : (((k + 1) * M) % d + (d - u)) / d * d + (((k + 1) * M) % d + (d - u)) % d =
                    ((k + 1) * M) % d + (d - u) := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
                rw [hmod0, Nat.add_zero] at h1
                have hq1 : (((k + 1) * M) % d + (d - u)) / d = 1 := by
                  have hlt2 : ((k + 1) * M) % d + (d - u) < d * 2 := by omega
                  have hq_le : (((k + 1) * M) % d + (d - u)) / d ≤ 1 :=
                    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt2)
                  by_cases hq0 : (((k + 1) * M) % d + (d - u)) / d = 0
                  · have hzero : ((k + 1) * M) % d + (d - u) = 0 := by rw [← h1, hq0, Nat.zero_mul]
                    exact absurd hzero (by omega)
                  · exact Nat.le_antisymm hq_le (Nat.pos_of_ne_zero hq0)
                rw [hq1, Nat.one_mul] at h1; exact h1.symm
              have hsub : d - ((k + 1) * M) % d = d - u := by omega
              rw [hsub, Nat.mod_eq_of_lt (by omega)]
            constructor
            · intro h0; rw [hmod_next] at h0; omega
            · intro _
              have hidx3 : (⟨dstar + (d - ((k + 1) * M) % d) % d,
                  by have := Nat.mod_lt (d - ((k + 1) * M) % d) hdp; omega⟩ : Fin mY) =
                  ⟨dstar + (d - u), by omega⟩ := Fin.ext (by dsimp; rw [hmod_next])
              rw [hidx3, hm, hidx2, hYu]
        have hx := (hwalk T (Nat.le_refl T)).2 (by omega)
        have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem (by omega) hx
        have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hhit1 (by omega)
          (hK_small ((d - (T * M) % d) % d) hhit1 hhit2) hslot
        omega

private theorem abbc_2bxl_le_contra {mX mY q dstar delta₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hab : a ≠ b)
    (ha : OnXL X Y dstar delta₀ a ta) (hb : OnXL X Y dstar delta₀ b tb)
    (hlt : ta < tb) (hclose : tb - ta ≤ dstar)
    (_htb_gt : dstar < dstar + delta₀ - tb) (htb_le : tb ≤ dstar) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hta1 := ha.1; have htaL := ha.2.1; have htb1 := hb.1; have htbL := hb.2.1
  let d := tb - ta
  have hdp : 1 ≤ d := by omega
  have hl := onXL_two_close hn ha hb hlt hclose
  have hf_ta : Y ⟨dstar - ta, by omega⟩ = .col a := by
    have h1 := onXL_at hn ha
    have hfc := hn.hfc0.2 (dstar + delta₀ - ta) (by omega) (dstar - ta) (by omega) (by omega)
    rw [hfc] at h1; exact h1
  have hstep : ∀ (s : Nat) (_hs1 : 1 ≤ s) (hslt : s < tb),
      (s % d = 0 → Y ⟨dstar - (tb - s), by omega⟩ = .col a) ∧
      (s % d ≠ 0 → Y ⟨dstar - (tb - s), by omega⟩ = Y ⟨dstar - (d - s % d), by have := Nat.mod_lt s hdp; omega⟩) := by
    intro s hs1 hslt
    have hpos := onXL_shift_pos hn hb hs1 (by omega)
    have hfc := hn.hfc0.2 (dstar + delta₀ - tb + s) (by omega) (dstar - (tb - s)) (by omega) (by omega)
    rw [hfc] at hpos
    constructor
    · intro hs0
      have ha' := vcore_l_hstep_rem hl s hs1 (by omega) hs0
      exact hpos.trans ha'
    · intro hsnz
      have hnz := vcore_l_hstep_nz hl s hs1 (by omega) hsnz
      have hm := hl.hmir (s % d) (by
        by_cases h0 : s % d = 0
        · exact absurd h0 hsnz
        · omega) (Nat.mod_lt s hdp)
      rw [hpos, hnz, hm]
  by_cases hta0 : ta % d = 0
  · have h1 := (hstep ta (by omega) hlt).1 hta0
    have hidx : (⟨dstar - (tb - ta), by omega⟩ : Fin mY) = ⟨dstar - d, by omega⟩ := Fin.ext (by dsimp [d])
    rw [hidx, hl.hb] at h1
    exact hab (sym_col_inj_r h1.symm)
  · have hc1 : 1 ≤ d - ta % d := by have := Nat.mod_lt ta hdp; omega
    have hcd : d - ta % d < d := by omega
    let c := d - ta % d
    have hf_c : Y ⟨dstar - c, by omega⟩ = .col b := by
      have h1 := (hstep ta (by omega) hlt).2 hta0
      have hidx1 : (⟨dstar - (tb - ta), by omega⟩ : Fin mY) = ⟨dstar - d, by omega⟩ :=
        Fin.ext (by dsimp [d])
      have hidx2 : (⟨dstar - (d - ta % d), by have := Nat.mod_lt ta hdp; omega⟩ : Fin mY) =
          ⟨dstar - c, by omega⟩ := Fin.ext rfl
      rw [hidx1, hl.hb, hidx2] at h1
      exact h1.symm
    let f : Fin d → Sym q := fun ⟨u, _⟩ => if u = 0 then .col a else Y ⟨dstar - u, by omega⟩
    have hstep_f : ∀ (s : Nat), 1 ≤ s → (hsd : s < d) → f ⟨s, hsd⟩ = f ⟨(c + s) % d, Nat.mod_lt _ hdp⟩ := by
      intro s hs1 hsd
      have hsnz : s ≠ 0 := by omega
      have h1 := hstep (tb - s) (by dsimp [d] at *; omega) (by omega)
      have hidx_s : (⟨dstar - (tb - (tb - s)), by omega⟩ : Fin mY) = ⟨dstar - s, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have htam : ta % d < d := Nat.mod_lt _ hdp
      by_cases heq : s = ta % d
      · have hmod0 : (tb - s) % d = 0 := by
          have htd : (ta / d) * d + ta % d = ta := by rw [Nat.mul_comm]; exact Nat.div_add_mod ta d
          have h2 : tb - s = (ta / d + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; dsimp [d] at *; omega
          rw [h2, Nat.mul_mod_left]
        have hcs0 : (c + s) % d = 0 := by
          have h2 : c + s = d := by dsimp [c]; omega
          rw [h2, Nat.mod_self]
        have ha' := h1.1 hmod0
        rw [hidx_s] at ha'
        dsimp [f]
        simp only [hsnz, ↓reduceIte, hcs0]
        exact ha'
      · have hmod_nz : (tb - s) % d ≠ 0 := by
          intro h0
          have htd : (ta / d) * d + ta % d = ta := by rw [Nat.mul_comm]; exact Nat.div_add_mod ta d
          have hsum : (tb - s) + s = (ta / d + 1) * d + ta % d := by dsimp [d] at *; omega
          have h2 := congrArg (· % d) hsum
          rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_eq_of_lt hsd, Nat.add_comm,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htam] at h2
          rw [Nat.mod_eq_of_lt hsd] at h2
          exact heq h2
        have hcs_nz : (c + s) % d ≠ 0 := by
          intro h0
          have hlt2 : c + s < d * 2 := by dsimp [c]; omega
          have hpos : 1 ≤ c + s := by omega
          have hq1 : (c + s) / d = 1 := by
            have h1' := Nat.div_add_mod (c + s) d
            rw [h0, Nat.add_zero] at h1'
            by_cases hq0 : (c + s) / d = 0
            · rw [hq0, Nat.mul_zero] at h1'; omega
            · have hql := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt2)
              exact Nat.le_antisymm hql (Nat.pos_of_ne_zero hq0)
          have h1' := Nat.div_add_mod (c + s) d
          rw [hq1, h0, Nat.mul_one, Nat.add_zero] at h1'
          dsimp [c] at h1'; omega
        have hcs_eq : d - (tb - s) % d = (c + s) % d := by
          have htd : (ta / d) * d + ta % d = ta := by rw [Nat.mul_comm]; exact Nat.div_add_mod ta d
          have hbd : ((tb - s) / d) * d + (tb - s) % d = tb - s := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ d
          have hsum : (d - (tb - s) % d) + (ta / d + 1) * d = (c + s) + ((tb - s) / d + 1) * d := by
            have hm_le : (tb - s) % d ≤ d := Nat.le_of_lt (Nat.mod_lt _ hdp)
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
            dsimp [c, d] at *; omega
          have h2 := congrArg (· % d) hsum
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by have := Nat.mod_lt (tb - s) hdp; omega)] at h2
          exact h2
        have hb' := h1.2 hmod_nz
        rw [hidx_s] at hb'
        have hidx_cs : (⟨dstar - (d - (tb - s) % d), by have := Nat.mod_lt (tb - s) hdp; omega⟩ : Fin mY) =
            ⟨dstar - (c + s) % d, by have := Nat.mod_lt (c + s) hdp; omega⟩ :=
          Fin.ext (by dsimp; rw [hcs_eq])
        dsimp [f]
        simp only [hsnz, ↓reduceIte, hcs_nz]
        rw [← hidx_cs]; exact hb'
    have hfin := cycle_eq_zero hdp hc1 hcd f hstep_f
    have hcnz : c ≠ 0 := by omega
    have h0_eq : f ⟨0, hdp⟩ = .col a := rfl
    have hc_eq : f ⟨c, hcd⟩ = Y ⟨dstar - c, by omega⟩ := by
      dsimp [f]; split
      · omega
      · rfl
    rw [h0_eq, hc_eq, hf_c] at hfin
    exact hab (sym_col_inj_r hfin)

private theorem anchorX_of_A {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (ha : A1aBucketA X Y dstar delta₀ p₀ a) : ∃ ka, AnchorX X Y dstar a ka := by
  rcases ha with ⟨t, hXL, hle⟩ | ⟨t, hFR, hlt, hlo, hhi⟩
  · exact ⟨_, anchorX_of_XL1 hn hXL hle⟩
  · exact ⟨_, anchorX_of_AR hn hp0_pos hp0_lt hfm0 hFR hlt hlo hhi⟩

private theorem vcore_K_bd {mX mY q dstar delta₀ p₀ d : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y cC : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y)
    (hv : VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d)
    (hc : A1aBucketC X Y dstar delta₀ p₀ cC) :
    p₀ - (dstar + delta₀) ≤ d ∧
      ∀ j, 1 ≤ j → j < p₀ - (dstar + delta₀) → dstar + j < mY - 1 - dstar := by
  have hmY := hn.hmY
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  have hdp : 1 ≤ d := hv.elim (fun hl => hl.hd_pos) (fun hr => hr.hd_pos)
  have hdl : d ≤ dstar := hv.elim (fun hl => hl.hd_le) (fun hr => hr.hd_le)
  by_cases hbr : dstar + d < mY - 1 - dstar
  · rcases hv with hl | hr
    · have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem (by omega) hl.ha
      have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hdp hdl hbr hslot
      exact ⟨by omega, fun j _ _ => by omega⟩
    · have hslot := a1a_slot_Y_of_col hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_mem (by omega) hr.hb
      have hbr3 := a1a_slot_inr_br3_of_lt hn hp0_pos hp0_lt hfm0 hdp hdl hbr hslot
      exact ⟨by omega, fun j _ _ => by omega⟩
  · have hbr2 : mY - 1 - dstar ≤ dstar + d := by omega
    have hlt := bucketC_br2_K_lt hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy hv hbr2 hc
    exact ⟨by omega, fun j _ hjl => by omega⟩

private theorem noshort_aac_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ cC : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (ha1_mem : a₁ = c₀ ∨ a₁ = c₁ ∨ a₁ = c₂ ∨ a₁ = c₃)
    (ha2_mem : a₂ = c₀ ∨ a₂ = c₁ ∨ a₂ = c₂ ∨ a₂ = c₃)
    (ha : a₁ ≠ a₂)
    (ha1 : A1aBucketA X Y dstar delta₀ p₀ a₁) (ha2 : A1aBucketA X Y dstar delta₀ p₀ a₂)
    (hc : A1aBucketC X Y dstar delta₀ p₀ cC) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  rcases a_pair_vcore hn hp0_pos hp0_lt hfm0 ha ha1 ha2 with ⟨d, x, y, hxy_eq, hv⟩
  have hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃ := by
    rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃ := by
    rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxy : x ≠ y := by
    rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha
    · exact ha.symm
  have hanch_x : ∃ kx, AnchorX X Y dstar x kx := by
    rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact anchorX_of_A hn hp0_pos hp0_lt hfm0 ha1
    · exact anchorX_of_A hn hp0_pos hp0_lt hfm0 ha2
  have hanch_y : ∃ ky, AnchorX X Y dstar y ky := by
    rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact anchorX_of_A hn hp0_pos hp0_lt hfm0 ha2
    · exact anchorX_of_A hn hp0_pos hp0_lt hfm0 ha1
  rcases hanch_x with ⟨kx, hkx⟩
  rcases hanch_y with ⟨ky, hky⟩
  have hK_bd := vcore_K_bd hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy hv hc
  rcases hv with hl | hr
  · exact vcore_l_anch_contra hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem
      hxy hxy.symm hl hK_bd.1 hK_bd.2 hky
  · let K := p₀ - (dstar + delta₀)
    let i₀ := d - K
    have hK_le : K ≤ d := hK_bd.1
    have hdl : d ≤ dstar := hr.hd_le
    have hmX := hn.hmX
    have hi0_lt : i₀ < d := by dsimp [i₀, K]; omega
    have hXi0 : X ⟨i₀, by omega⟩ = .col y := by
      have hp := hfm0 i₀ (by dsimp [i₀, K]; omega)
      have hidx : (⟨i₀ + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + d), by omega⟩ :=
        Fin.ext (by dsimp [i₀, K]; omega)
      have hfc := hn.hfc0.2 (delta₀ + (dstar + d)) (by omega) (dstar + d) (by omega) (by omega)
      rw [hidx, hfc, hr.hb] at hp; exact hp
    exact vcore_r_br3_contra hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy hxy
      hr hK_bd.1 hK_bd.2 hkx i₀ hi0_lt hXi0

private theorem noshort_abbc_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b₁ b₂ cC : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hb1_mem : b₁ = c₀ ∨ b₁ = c₁ ∨ b₁ = c₂ ∨ b₁ = c₃)
    (hb2_mem : b₂ = c₀ ∨ b₂ = c₁ ∨ b₂ = c₂ ∨ b₂ = c₃)
    (hb : b₁ ≠ b₂) (hab1 : a ≠ b₁) (hab2 : a ≠ b₂)
    (ha : A1aBucketA X Y dstar delta₀ p₀ a)
    (hb1 : A1aBucketB X Y dstar delta₀ p₀ b₁) (hb2 : A1aBucketB X Y dstar delta₀ p₀ b₂)
    (hc : A1aBucketC X Y dstar delta₀ p₀ cC) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  rcases anchorX_of_A hn hp0_pos hp0_lt hfm0 ha with ⟨ka, hka⟩
  have hright_contra : ∀ {d : Nat} {x y : Fin q},
      (x = b₁ ∧ y = b₂ ∨ x = b₂ ∧ y = b₁) → VcoreRightTwoClose Y dstar x y d → False := by
    intro d x y hxy_eq hr
    have hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃ := by
      rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃ := by
      rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxy : x ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb; exact hb.symm
    have hay : a ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab2; exact hab1
    have hK_bd := vcore_K_bd hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy (Or.inr hr) hc
    have hdp := hr.hd_pos; have hdl := hr.hd_le
    let K := p₀ - (dstar + delta₀)
    let i₀ := d - K
    have hi0_lt : i₀ < d := by omega
    have hXi0 : X ⟨i₀, by omega⟩ = .col y := by
      have hp := hfm0 i₀ (by omega)
      have hidx : (⟨i₀ + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + d), by omega⟩ :=
        Fin.ext (by dsimp [i₀, K]; omega)
      have hfc := hn.hfc0.2 (delta₀ + (dstar + d)) (by omega) (dstar + d) (by omega) (by omega)
      rw [hidx, hfc, hr.hb] at hp; exact hp
    exact vcore_r_br3_contra hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy hay
      hr hK_bd.1 hK_bd.2 hka i₀ hi0_lt hXi0
  rcases hb1 with ⟨t1, hXL1, ht1_gt, ht1_lo, ht1_hi⟩ | ⟨t1, hF1, ht1_lo, ht1_hi⟩ <;>
  rcases hb2 with ⟨t2, hXL2, ht2_gt, ht2_lo, ht2_hi⟩ | ⟨t2, hF2, ht2_lo, ht2_hi⟩
  · have ht1_1 := hXL1.1; have ht1_L := hXL1.2.1; have ht2_1 := hXL2.1; have ht2_L := hXL2.2.1
    have hne : t1 ≠ t2 := by
      intro heq; subst heq; have h1 := onXL_at hn hXL1; rw [onXL_at hn hXL2] at h1
      exact hb (sym_col_inj_r h1.symm)
    have h2xl : ∀ {x y : Fin q} {tx ty : Nat},
        (x = b₁ ∧ y = b₂ ∨ x = b₂ ∧ y = b₁) →
        OnXL X Y dstar delta₀ x tx → OnXL X Y dstar delta₀ y ty →
        tx < ty → dstar < dstar + delta₀ - tx → dstar < dstar + delta₀ - ty →
        ty - tx ≤ dstar → False := by
      intro x y tx ty hxy_eq hXx hXy hlt htx_gt hty_gt hclose
      by_cases hty_le : ty ≤ dstar
      · have hxy : x ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb; exact hb.symm
        exact abbc_2bxl_le_contra hn hxy hXx hXy hlt hclose hty_gt hty_le
      · have hl := onXL_two_close hn hXx hXy hlt hclose
        have hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃ := by
          rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃ := by
          rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hxy : x ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb; exact hb.symm
        have hax : a ≠ x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab1; exact hab2
        have hK_bd := vcore_K_bd hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy (Or.inl hl) hc
        exact vcore_l_anch_contra hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem
          hxy hax hl hK_bd.1 hK_bd.2 hka
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact h2xl (Or.inl ⟨rfl, rfl⟩) hXL1 hXL2 hlt ht1_gt ht2_gt (by omega)
    · exact h2xl (Or.inr ⟨rfl, rfl⟩) hXL2 hXL1 hgt ht2_gt ht1_gt (by omega)
  · have ht1_1 := hXL1.1; have ht1_L := hXL1.2.1
    have hR2 := fullOnR_to_onR hF2
    have hsafe : OnXR X Y dstar delta₀ b₂ t2 ∨ t2 + dstar ≤ mY - 1 - dstar ∨
        dstar + delta₀ - t1 + p₀ ≤ delta₀ + mY - 1 :=
      hF2.elim Or.inl (fun hY => Or.inr (Or.inl hY.2))
    have hne : dstar + delta₀ - t1 + p₀ ≠ dstar + delta₀ + t2 := by
      intro heq
      have h1 := hfm0 (dstar + delta₀ - t1) (by omega)
      have hidx : (⟨dstar + delta₀ - t1 + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t2, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [onXL_at hn hXL1, hidx, onR_at_X hn hR2 (by omega)] at h1
      exact hb (sym_col_inj_r h1)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hright_contra (Or.inl ⟨rfl, rfl⟩)
        (xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hXL1 ht1_gt hR2 ht2_hi hlt (by omega))
    · exact hright_contra (Or.inr ⟨rfl, rfl⟩)
        (xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hXL1 ht1_gt hR2 ht2_hi (by omega) hgt (by omega) hsafe)
  · have ht2_1 := hXL2.1; have ht2_L := hXL2.2.1
    have hR1 := fullOnR_to_onR hF1
    have hsafe : OnXR X Y dstar delta₀ b₁ t1 ∨ t1 + dstar ≤ mY - 1 - dstar ∨
        dstar + delta₀ - t2 + p₀ ≤ delta₀ + mY - 1 :=
      hF1.elim Or.inl (fun hY => Or.inr (Or.inl hY.2))
    have hne : dstar + delta₀ - t2 + p₀ ≠ dstar + delta₀ + t1 := by
      intro heq
      have h1 := hfm0 (dstar + delta₀ - t2) (by omega)
      have hidx : (⟨dstar + delta₀ - t2 + p₀, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t1, by omega⟩ :=
        Fin.ext (by dsimp; exact heq)
      rw [onXL_at hn hXL2, hidx, onR_at_X hn hR1 (by omega)] at h1
      exact hb (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hright_contra (Or.inr ⟨rfl, rfl⟩)
        (xl_tail_r_vcore_lt hn hp0_pos hp0_lt hfm0 hXL2 ht2_gt hR1 ht1_hi hlt (by omega))
    · exact hright_contra (Or.inl ⟨rfl, rfl⟩)
        (xl_tail_r_vcore_gt hn hp0_pos hp0_lt hfm0 hXL2 ht2_gt hR1 ht1_hi (by omega) hgt (by omega) hsafe)
  · have hR1 := fullOnR_to_onR hF1; have hR2 := fullOnR_to_onR hF2
    have hne : t1 ≠ t2 := by
      intro heq; subst heq; have h1 := onR_at_X hn hR1 (by omega)
      rw [onR_at_X hn hR2 (by omega)] at h1; exact hb (sym_col_inj_r h1.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hright_contra (Or.inl ⟨rfl, rfl⟩)
        (fullOnR_two_close_X hn hF1 hF2 (by omega) (by omega) hlt (by omega))
    · exact hright_contra (Or.inr ⟨rfl, rfl⟩)
        (fullOnR_two_close_X hn hF2 hF1 (by omega) (by omega) hgt (by omega))

private theorem noshort_cca_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c₁' c₂' a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hc1_mem : c₁' = c₀ ∨ c₁' = c₁ ∨ c₁' = c₂ ∨ c₁' = c₃)
    (hc2_mem : c₂' = c₀ ∨ c₂' = c₁ ∨ c₂' = c₂ ∨ c₂' = c₃)
    (hc : c₁' ≠ c₂') (hac1 : a ≠ c₁') (hac2 : a ≠ c₂')
    (hc1 : A1aBucketC X Y dstar delta₀ p₀ c₁') (hc2 : A1aBucketC X Y dstar delta₀ p₀ c₂')
    (ha : A1aBucketA X Y dstar delta₀ p₀ a) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  rcases anchorX_of_A hn hp0_pos hp0_lt hfm0 ha with ⟨ka, hka⟩
  rcases c_pair_vcore hn hp0_pos hp0_lt hfm0 hc hc1 hc2 with ⟨d, x, y, hxy_eq, hv⟩
  have hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃ := by
    rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃ := by
    rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxy : x ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hc; exact hc.symm
  have hax : a ≠ x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hac1; exact hac2
  have hay : a ≠ y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hac2; exact hac1
  have hK_bd := vcore_K_bd hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy hv hc1
  rcases hv with hl | hr
  · exact vcore_l_anch_contra hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem
      hxy hax hl hK_bd.1 hK_bd.2 hka
  · have hdp := hr.hd_pos; have hdl := hr.hd_le
    let K := p₀ - (dstar + delta₀)
    let i₀ := d - K
    have hi0_lt : i₀ < d := by omega
    have hXi0 : X ⟨i₀, by omega⟩ = .col y := by
      have hp := hfm0 i₀ (by omega)
      have hidx : (⟨i₀ + p₀, by omega⟩ : Fin mX) = ⟨delta₀ + (dstar + d), by omega⟩ :=
        Fin.ext (by dsimp [i₀, K]; omega)
      have hfc := hn.hfc0.2 (delta₀ + (dstar + d)) (by omega) (dstar + d) (by omega) (by omega)
      rw [hidx, hfc, hr.hb] at hp; exact hp
    exact vcore_r_br3_contra hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_mem hy_mem hxy hay
      hr hK_bd.1 hK_bd.2 hka i₀ hi0_lt hXi0

private theorem classify_a1a_long {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hbc : Blocks2 X Y c)
    (hnoshort : ∀ t₀, 1 ≤ t₀ → t₀ ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t₀) :
    A1aBucketA X Y dstar delta₀ p₀ c ∨ A1aBucketB X Y dstar delta₀ p₀ c ∨
      A1aBucketC X Y dstar delta₀ p₀ c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le; have hds1 := hn.hd1
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hp0_1, hp0_2, hdelta2, hmX_bd⟩
  rcases rect_blocks2_to_disp hn hbc with ⟨t, ht1, _ht_bd, hdisp⟩
  have ht_long : dstar + 1 ≤ t := by
    by_cases hle : t ≤ dstar
    · exact absurd hdisp (hnoshort t ht1 hle)
    · omega
  have hmemX : ∀ {i : Nat} (hi : i < mX), X ⟨i, hi⟩ = .col c →
      pairAt X Y (.inl ⟨i, hi⟩) = .col c₀ ∨ pairAt X Y (.inl ⟨i, hi⟩) = .col c₁ ∨
      pairAt X Y (.inl ⟨i, hi⟩) = .col c₂ ∨ pairAt X Y (.inl ⟨i, hi⟩) = .col c₃ := by
    intro i hi hXi
    dsimp [pairAt]; rw [hXi]
    rcases hc_mem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hmemY : ∀ {j : Nat} (hj : j < mY), Y ⟨j, hj⟩ = .col c →
      pairAt X Y (.inr ⟨j, hj⟩) = .col c₀ ∨ pairAt X Y (.inr ⟨j, hj⟩) = .col c₁ ∨
      pairAt X Y (.inr ⟨j, hj⟩) = .col c₂ ∨ pairAt X Y (.inr ⟨j, hj⟩) = .col c₃ := by
    intro j hj hYj
    dsimp [pairAt]; rw [hYj]
    rcases hc_mem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases rect_disp_long_to_side hn ht_long hdisp with hXL | hXR | hYR
  · have ht1' := hXL.1; have htL := hXL.2.1
    have hXat := onXL_at hn hXL
    have hslot := rect_caseA1a_reach2 hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
      (.inl ⟨dstar + delta₀ - t, by omega⟩) (hn.hreach _ (hmemX _ hXat))
    dsimp [A1aSlot] at hslot
    by_cases hi_le : dstar + delta₀ - t ≤ dstar
    · exact Or.inl (Or.inl ⟨t, hXL, hi_le⟩)
    · rcases hslot with h1 | h2 | h3 | h4 | h5 | ⟨h6a, h6b⟩ | ⟨h7a, h7b, h7c⟩
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact Or.inr (Or.inl (Or.inl ⟨t, hXL, by omega, h6a, h6b⟩))
      · by_cases hB : mX - 1 - dstar ≤ dstar + delta₀ - t + p₀ ∧ dstar + delta₀ - t + p₀ ≤ mX - 1
        · exact Or.inr (Or.inl (Or.inl ⟨t, hXL, by omega, hB.1, hB.2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨t, hXL, by omega, hB, h7a, h7b, h7c⟩))
  · have ht1' := hXR.1; have htR := hXR.2.1
    have hXat := onXR_at hn hXR
    have hslot := rect_caseA1a_reach2 hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
      (.inl ⟨dstar + delta₀ + t, by omega⟩) (hn.hreach _ (hmemX _ hXat))
    dsimp [A1aSlot] at hslot
    rcases hslot with h1 | h2 | h3 | ⟨h4a, h4b⟩ | ⟨h5a, h5b⟩ | ⟨h6a, h6b⟩ | ⟨h7a, h7b, h7c⟩
    · omega
    · exact Or.inr (Or.inl (Or.inr ⟨t, Or.inl hXR, h2, by omega⟩))
    · omega
    · by_cases hB : mX - 1 - dstar ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t < mX
      · exact Or.inr (Or.inl (Or.inr ⟨t, Or.inl hXR, hB.1, hB.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inr ⟨hXR, hB⟩, by omega, by omega⟩))
    · by_cases hB : mX - 1 - dstar ≤ dstar + delta₀ + t
      · exact Or.inr (Or.inl (Or.inr ⟨t, Or.inl hXR, hB, by omega⟩))
      · exact Or.inl (Or.inr ⟨t, Or.inl hXR, by omega, h5a, h5b⟩)
    · omega
    · omega
  · have ht1' := hYR.1; have htR := hYR.2.1
    have hYat := onYR_at hn hYR
    have hslot := rect_caseA1a_reach2 hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
      (.inr ⟨dstar + t, by omega⟩) (hn.hreach _ (hmemY _ hYat))
    dsimp [A1aSlot] at hslot
    by_cases hfull : t + dstar ≤ mY - 1 - dstar
    · rcases hslot with h1 | h2 | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩ | ⟨h5a, h5b, h5c⟩
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inl hYR, h2, by omega⟩))
      · by_cases hB : mX - 1 - dstar ≤ delta₀ + (dstar + t)
        · exact Or.inr (Or.inl (Or.inr ⟨t, Or.inr ⟨hYR, hfull⟩, by omega, by omega⟩))
        · exact Or.inl (Or.inr ⟨t, Or.inr ⟨hYR, hfull⟩, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨t, Or.inr ⟨hYR, hfull⟩, by omega, by omega⟩))
      · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inl hYR, by omega, by omega⟩))

private theorem rect_caseA1a_noshort_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoS : ∀ c, c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃ →
      ∀ t₀, 1 ≤ t₀ → t₀ ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t₀) : False := by
  have hB0 := classify_a1a_long hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
    (Or.inl rfl) hn.hb0 (hnoS c₀ (Or.inl rfl))
  have hB1 := classify_a1a_long hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
    (Or.inr (Or.inl rfl)) hn.hb1 (hnoS c₁ (Or.inr (Or.inl rfl)))
  have hB2 := classify_a1a_long hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
    (Or.inr (Or.inr (Or.inl rfl))) hn.hb2 (hnoS c₂ (Or.inr (Or.inr (Or.inl rfl))))
  have hB3 := classify_a1a_long hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2
    (Or.inr (Or.inr (Or.inr rfl))) hn.hb3 (hnoS c₃ (Or.inr (Or.inr (Or.inr rfl))))
  have h01 := hn.h01; have h02 := hn.h02; have h03 := hn.h03
  have h12 := hn.h12; have h13 := hn.h13; have h23 := hn.h23
  have hfourBC : ∀ {w x y z : Fin q},
      w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      (A1aBucketB X Y dstar delta₀ p₀ w ∨ A1aBucketC X Y dstar delta₀ p₀ w) →
      (A1aBucketB X Y dstar delta₀ p₀ x ∨ A1aBucketC X Y dstar delta₀ p₀ x) →
      (A1aBucketB X Y dstar delta₀ p₀ y ∨ A1aBucketC X Y dstar delta₀ p₀ y) →
      (A1aBucketB X Y dstar delta₀ p₀ z ∨ A1aBucketC X Y dstar delta₀ p₀ z) → False := by
    intro w x y z hwx hwy hwz hxy hxz hyz hw hx hy hz
    rcases hw with hwB | hwC <;> rcases hx with hxB | hxC <;>
    rcases hy with hyB | hyC <;> rcases hz with hzB | hzC
    · exact noshort_bbb_false hn hp0_pos hp0_lt hfm0 hwx hwy hxy hwB hxB hyB
    · exact noshort_bbb_false hn hp0_pos hp0_lt hfm0 hwx hwy hxy hwB hxB hyB
    · exact noshort_bbb_false hn hp0_pos hp0_lt hfm0 hwx hwz hxz hwB hxB hzB
    · exact noshort_bbcc_false hn hp0_pos hp0_lt hfm0 hwx hyz hwy hwz hxy hxz hwB hxB hyC hzC
    · exact noshort_bbb_false hn hp0_pos hp0_lt hfm0 hwy hwz hyz hwB hyB hzB
    · exact noshort_bbcc_false hn hp0_pos hp0_lt hfm0 hwy hxz hwx hwz hxy.symm hyz hwB hyB hxC hzC
    · exact noshort_bbcc_false hn hp0_pos hp0_lt hfm0 hwz hxy hwx hwy hxz.symm hyz.symm hwB hzB hxC hyC
    · exact noshort_ccc_false hn hp0_pos hp0_lt hfm0 hxy hxz hyz hxC hyC hzC
    · exact noshort_bbb_false hn hp0_pos hp0_lt hfm0 hxy hxz hyz hxB hyB hzB
    · exact noshort_bbcc_false hn hp0_pos hp0_lt hfm0 hxy hwz hwx.symm hxz hwy.symm hyz hxB hyB hwC hzC
    · exact noshort_bbcc_false hn hp0_pos hp0_lt hfm0 hxz hwy hwx.symm hxy hwz.symm hyz.symm hxB hzB hwC hyC
    · exact noshort_ccc_false hn hp0_pos hp0_lt hfm0 hwy hwz hyz hwC hyC hzC
    · exact noshort_bbcc_false hn hp0_pos hp0_lt hfm0 hyz hwx hwy.symm hxy.symm hwz.symm hxz.symm hyB hzB hwC hxC
    · exact noshort_ccc_false hn hp0_pos hp0_lt hfm0 hwx hwz hxz hwC hxC hzC
    · exact noshort_ccc_false hn hp0_pos hp0_lt hfm0 hwx hwy hxy hwC hxC hyC
    · exact noshort_ccc_false hn hp0_pos hp0_lt hfm0 hwx hwy hxy hwC hxC hyC
  have honeA : ∀ {a x y z : Fin q},
      (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) →
      (y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) →
      (z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) →
      a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y ≠ z →
      A1aBucketA X Y dstar delta₀ p₀ a →
      (A1aBucketB X Y dstar delta₀ p₀ x ∨ A1aBucketC X Y dstar delta₀ p₀ x) →
      (A1aBucketB X Y dstar delta₀ p₀ y ∨ A1aBucketC X Y dstar delta₀ p₀ y) →
      (A1aBucketB X Y dstar delta₀ p₀ z ∨ A1aBucketC X Y dstar delta₀ p₀ z) → False := by
    intro a x y z hx_m hy_m hz_m hax hay haz hxy hxz hyz ha hx hy hz
    rcases hx with hxB | hxC <;> rcases hy with hyB | hyC <;> rcases hz with hzB | hzC
    · exact noshort_bbb_false hn hp0_pos hp0_lt hfm0 hxy hxz hyz hxB hyB hzB
    · exact noshort_abbc_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_m hy_m hxy hax hay ha hxB hyB hzC
    · exact noshort_abbc_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_m hz_m hxz hax haz ha hxB hzB hyC
    · exact noshort_cca_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_m hz_m hyz hay haz hyC hzC ha
    · exact noshort_abbc_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hy_m hz_m hyz hay haz ha hyB hzB hxC
    · exact noshort_cca_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_m hz_m hxz hax haz hxC hzC ha
    · exact noshort_cca_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hx_m hy_m hxy hax hay hxC hyC ha
    · exact noshort_ccc_false hn hp0_pos hp0_lt hfm0 hxy hxz hyz hxC hyC hzC
  have htwoA : ∀ {a₁ a₂ x y : Fin q},
      (a₁ = c₀ ∨ a₁ = c₁ ∨ a₁ = c₂ ∨ a₁ = c₃) →
      (a₂ = c₀ ∨ a₂ = c₁ ∨ a₂ = c₂ ∨ a₂ = c₃) →
      a₁ ≠ a₂ → a₁ ≠ x → a₁ ≠ y → a₂ ≠ x → a₂ ≠ y → x ≠ y →
      A1aBucketA X Y dstar delta₀ p₀ a₁ → A1aBucketA X Y dstar delta₀ p₀ a₂ →
      (A1aBucketB X Y dstar delta₀ p₀ x ∨ A1aBucketC X Y dstar delta₀ p₀ x) →
      (A1aBucketB X Y dstar delta₀ p₀ y ∨ A1aBucketC X Y dstar delta₀ p₀ y) → False := by
    intro a₁ a₂ x y ha1_m ha2_m ha h1x h1y h2x h2y hxy ha1 ha2 hx hy
    rcases hx with hxB | hxC <;> rcases hy with hyB | hyC
    · exact noshort_aabb_false hn hp0_pos hp0_lt hfm0 ha hxy h1x h1y h2x h2y ha1 ha2 hxB hyB
    · exact noshort_aac_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 ha1_m ha2_m ha ha1 ha2 hyC
    · exact noshort_aac_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 ha1_m ha2_m ha ha1 ha2 hxC
    · exact noshort_aacc_false hn hp0_pos hp0_lt hfm0 ha hxy h1x h1y h2x h2y ha1 ha2 hxC hyC
  have hm0 : c₀ = c₀ ∨ c₀ = c₁ ∨ c₀ = c₂ ∨ c₀ = c₃ := Or.inl rfl
  have hm1 : c₁ = c₀ ∨ c₁ = c₁ ∨ c₁ = c₂ ∨ c₁ = c₃ := Or.inr (Or.inl rfl)
  have hm2 : c₂ = c₀ ∨ c₂ = c₁ ∨ c₂ = c₂ ∨ c₂ = c₃ := Or.inr (Or.inr (Or.inl rfl))
  have hm3 : c₃ = c₀ ∨ c₃ = c₁ ∨ c₃ = c₂ ∨ c₃ = c₃ := Or.inr (Or.inr (Or.inr rfl))
  have hS0 : A1aBucketA X Y dstar delta₀ p₀ c₀ ∨ (A1aBucketB X Y dstar delta₀ p₀ c₀ ∨ A1aBucketC X Y dstar delta₀ p₀ c₀) :=
    hB0.elim Or.inl (fun h => Or.inr h)
  have hS1 : A1aBucketA X Y dstar delta₀ p₀ c₁ ∨ (A1aBucketB X Y dstar delta₀ p₀ c₁ ∨ A1aBucketC X Y dstar delta₀ p₀ c₁) :=
    hB1.elim Or.inl (fun h => Or.inr h)
  have hS2 : A1aBucketA X Y dstar delta₀ p₀ c₂ ∨ (A1aBucketB X Y dstar delta₀ p₀ c₂ ∨ A1aBucketC X Y dstar delta₀ p₀ c₂) :=
    hB2.elim Or.inl (fun h => Or.inr h)
  have hS3 : A1aBucketA X Y dstar delta₀ p₀ c₃ ∨ (A1aBucketB X Y dstar delta₀ p₀ c₃ ∨ A1aBucketC X Y dstar delta₀ p₀ c₃) :=
    hB3.elim Or.inl (fun h => Or.inr h)
  rcases hS0 with hA0 | hBC0 <;> rcases hS1 with hA1 | hBC1 <;>
  rcases hS2 with hA2 | hBC2 <;> rcases hS3 with hA3 | hBC3
  · exact noshort_aaa_false hn hp0_pos hp0_lt hfm0 h01 h02 h12 hA0 hA1 hA2
  · exact noshort_aaa_false hn hp0_pos hp0_lt hfm0 h01 h02 h12 hA0 hA1 hA2
  · exact noshort_aaa_false hn hp0_pos hp0_lt hfm0 h01 h03 h13 hA0 hA1 hA3
  · exact htwoA hm0 hm1 h01 h02 h03 h12 h13 h23 hA0 hA1 hBC2 hBC3
  · exact noshort_aaa_false hn hp0_pos hp0_lt hfm0 h02 h03 h23 hA0 hA2 hA3
  · exact htwoA hm0 hm2 h02 h01 h03 h12.symm h23 h13 hA0 hA2 hBC1 hBC3
  · exact htwoA hm0 hm3 h03 h01 h02 h13.symm h23.symm h12 hA0 hA3 hBC1 hBC2
  · exact honeA hm1 hm2 hm3 h01 h02 h03 h12 h13 h23 hA0 hBC1 hBC2 hBC3
  · exact noshort_aaa_false hn hp0_pos hp0_lt hfm0 h12 h13 h23 hA1 hA2 hA3
  · exact htwoA hm1 hm2 h12 h01.symm h13 h02.symm h23 h03 hA1 hA2 hBC0 hBC3
  · exact htwoA hm1 hm3 h13 h01.symm h12 h03.symm h23.symm h02 hA1 hA3 hBC0 hBC2
  · exact honeA hm0 hm2 hm3 h01.symm h12 h13 h02 h03 h23 hA1 hBC0 hBC2 hBC3
  · exact htwoA hm2 hm3 h23 h02.symm h12.symm h03.symm h13.symm h01 hA2 hA3 hBC0 hBC1
  · exact honeA hm0 hm1 hm3 h02.symm h12.symm h23 h01 h03 h13 hA2 hBC0 hBC1 hBC3
  · exact honeA hm0 hm1 hm2 h03.symm h13.symm h23.symm h01 h02 h12 hA3 hBC0 hBC1 hBC2
  · exact hfourBC h01 h02 h03 h12 h13 h23 hBC0 hBC1 hBC2 hBC3

private theorem rect_caseA1a_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoP1 : ∀ p, p₀ < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int))) : False := by
  by_cases hs : ∃ c, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) ∧
      ∃ t₀, 1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ c t₀
  · rcases hs with ⟨c, hc_mem, t₀, ht01, ht0d, hdisp⟩
    exact rect_caseA1a_short_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 hc_mem ht01 ht0d hdisp
  · refine rect_caseA1a_noshort_false hn hp0_pos hp0_lt hfm0 hp0_min hnoP1 hnoA2 ?_
    intro c hc_mem t₀ ht01 ht0d hdisp
    exact hs ⟨c, hc_mem, t₀, ht01, ht0d, hdisp⟩

/-! ### Part 7: Shell Helper & `CaseA2a` (`r₀ < mY - 1 - dstar`, No `r₁ > r₀`) -/

private theorem fullMatchEdge_pairAt_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (hedge : FullMatchEdge X Y u v) :
    pairAt X Y u = pairAt X Y v := by
  rcases hedge with ⟨i₁, i₂, p, _, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, _, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h := hfm i₁.val (by omega)
    have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
    rw [hidx] at h; exact h
  · have h := hfm i₁.val (by omega)
    have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
    rw [hidx] at h; exact h.symm
  · have h := hfm j₁.val (by omega)
    have hidx : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂ := Fin.ext (by dsimp; omega)
    rw [hidx] at h; exact h
  · have h := hfm j₁.val (by omega)
    have hidx : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂ := Fin.ext (by dsimp; omega)
    rw [hidx] at h; exact h.symm
  · exact hfc.2 i.val i.isLt j.val j.isLt hrel
  · exact (hfc.2 i.val i.isLt j.val j.isLt hrel).symm

private theorem reach2_to_shell {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u : VSlot mX mY} (hr : Reach2 X Y dstar u) :
    ∃ w : VSlot mX mY, vslotDist2 mX mY w ≤ dstar ∧ pairAt X Y w = pairAt X Y u := by
  induction hr with
  | shell u _ hd => exact ⟨u, hd, rfl⟩
  | step _ v _ hedge _ ih =>
    rcases ih with ⟨w, hw_d, hw_eq⟩
    exact ⟨w, hw_d, hw_eq.trans (fullMatchEdge_pairAt_eq hedge)⟩

private theorem norm_col_in_shell {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    {u : VSlot mX mY} (hu : pairAt X Y u = .col c) :
    ∃ w : VSlot mX mY, vslotDist2 mX mY w ≤ dstar ∧ pairAt X Y w = .col c := by
  have hreach : Reach2 X Y dstar u := hn.hreach u (by
    rcases hc_mem with rfl | rfl | rfl | rfl
    · exact Or.inl hu
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr (Or.inl hu))
    · exact Or.inr (Or.inr (Or.inr hu)))
  rcases reach2_to_shell hreach with ⟨w, hw_d, hw_eq⟩
  exact ⟨w, hw_d, hw_eq.trans hu⟩

private def A2aSlot (mX mY dstar delta₀ r₀ : Nat) : VSlot mX mY → Prop
  | .inl i =>
      i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val ∨
      (delta₀ ≤ i.val ∧ i.val ≤ delta₀ + dstar) ∨
      (delta₀ + mY - 1 - dstar ≤ i.val ∧ i.val ≤ delta₀ + mY - 1) ∨
      (delta₀ + r₀ ≤ i.val ∧ i.val ≤ delta₀ + r₀ + dstar) ∨
      (mY - 1 - dstar - r₀ ≤ i.val ∧ i.val ≤ mY - 1 - r₀) ∨
      (mX - 1 - dstar - delta₀ - r₀ ≤ i.val ∧ i.val ≤ mX - 1 - delta₀ - r₀ ∧
        i.val + r₀ < mY ∧ delta₀ + i.val + r₀ < mX)
  | .inr j =>
      j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val ∨
      (r₀ ≤ j.val ∧ j.val ≤ r₀ + dstar) ∨
      (mX - 1 - dstar - delta₀ ≤ j.val ∧ j.val ≤ mX - 1 - delta₀ ∧ delta₀ + j.val < mX)

private theorem rect_caseA2a_reach2 {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u → A2aSlot mX mY dstar delta₀ r₀ u := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [A2aSlot]
      by_cases hi : i.val ≤ dstar
      · exact Or.inl hi
      · exact Or.inr (Or.inl (by omega))
    | inr j =>
      dsimp [vslotDist2, slotDist] at hd
      dsimp [A2aSlot]
      by_cases hj : j.val ≤ dstar
      · exact Or.inl hj
      · exact Or.inr (Or.inl (by omega))
  | step u v _ hedge _ ih =>
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · subst hu hv
      have hge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt =>
        hnoA1 p hp0 (by omega) hfmX
      dsimp [A2aSlot]; exact Or.inr (Or.inl (by omega))
    · subst hu hv
      have hge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt =>
        hnoA1 p hp0 (by omega) hfmX
      have hi2_lt := i₂.isLt
      dsimp [A2aSlot]; exact Or.inl (by omega)
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      dsimp [A2aSlot]; exact Or.inr (Or.inl (by omega))
    · subst hu hv
      have hge := rect_no_wide_yy hn hp0 hfmY
      have hj2_lt := j₂.isLt
      dsimp [A2aSlot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        by_cases hlt_r : r < mY - 1 - dstar
        · have hr0_le := hr0_min r hr_pos hlt_r hfmC
          have hr_eq0 : r = r₀ := by
            apply Classical.byContradiction
            intro hne
            exact hnoR1 r (by omega) hlt_r hfmC
          rw [hr_eq0] at hrel
          have hij : j.val = i.val + r₀ := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [A2aSlot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exfalso; omega
          · exact Or.inr (Or.inl (by omega))
          · exfalso; omega
          · exfalso; omega
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
        · have hbd := rect_yx_bounds hn hr_pos hfmC
          have hj_lt := j.isLt
          dsimp [A2aSlot]; exact Or.inr (Or.inl (by omega))
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [A2aSlot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hi_lt := i.isLt
          dsimp [A2aSlot]; exact Or.inl (by omega)
    · subst hu hv
      by_cases hlt : delta < (delta₀ : Int)
      · have hneg : delta < 0 := by
          apply Classical.byContradiction
          intro hge0
          have hd_nat : delta.toNat < delta₀ := by omega
          have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
          have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
          dsimp at hst; omega
        let r := (-delta).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : delta = -(r : Int) := by omega
        rw [hr_eq] at hfmC hrel
        by_cases hlt_r : r < mY - 1 - dstar
        · have hr0_le := hr0_min r hr_pos hlt_r hfmC
          have hr_eq0 : r = r₀ := by
            apply Classical.byContradiction
            intro hne
            exact hnoR1 r (by omega) hlt_r hfmC
          rw [hr_eq0] at hrel
          have hij : j.val = i.val + r₀ := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [A2aSlot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4
          · exfalso; omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)))))
        · have hbd := rect_yx_bounds hn hr_pos hfmC
          have hj_lt := j.isLt
          dsimp [A2aSlot]; exact Or.inl (by omega)
      · by_cases heq : delta = (delta₀ : Int)
        · have hij : i.val = delta₀ + j.val := by omega
          have hi_lt := i.isLt; have hj_lt := j.isLt
          dsimp [A2aSlot] at ih ⊢
          rcases ih with h1 | h2 | h3 | h4
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          · exact Or.inr (Or.inl (by omega))
        · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
          have hi_lt := i.isLt
          dsimp [A2aSlot]; exact Or.inr (Or.inl (by omega))

private def OnR' {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (t : Nat) : Prop :=
  OnYR X Y dstar delta₀ c t ∨
  (OnXR X Y dstar delta₀ c t ∧ ¬ (mX - 1 - dstar ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t < mX))

private theorem onR'_to_onR {mX mY q dstar delta₀ t : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (h : OnR' X Y dstar delta₀ c t) : OnR X Y dstar delta₀ c t := by
  rcases h with hYR | ⟨hXR, _⟩
  · exact Or.inr hYR
  · exact Or.inl hXR

private theorem onR'_shift_pos_Y {mX mY q dstar delta₀ t j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h : OnR' X Y dstar delta₀ c t)
    (hj1 : 1 ≤ j) (hjd : j ≤ dstar)
    (hYbd : dstar + t + j < mY) :
    Y ⟨dstar + t + j, hYbd⟩ = Y ⟨dstar + j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases h with hYR | ⟨hXR, hnotB⟩
  · rcases hYR with ⟨ht1, _htY, hbY | hbCm⟩
    · have hEq := (hbY.2.2.1 (dstar + j) (by omega)).2.2
      rcases hEq with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
      · have hidx1 : (⟨dstar + j + t, by omega⟩ : Fin mY) = ⟨dstar + t + j, hYbd⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hEq
        exact hEq.symm
      · exact absurd ((hn.hstarY ⟨dstar + j, by omega⟩).mp h1) (by dsimp; omega)
      · exact absurd ((hn.hstarY ⟨dstar + j + t, by omega⟩).mp h2) (by dsimp; omega)
    · have hEq := (hbCm.1 (dstar + delta₀ + j) (by omega) (dstar + t + j) hYbd (by omega)).2.2
      rcases hEq with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
      · have hC := hn.hfc0.2 (dstar + delta₀ + j) (by omega) (dstar + j) (by omega) (by omega)
        exact hEq.symm.trans hC
      · exact absurd ((hn.hstarX ⟨dstar + delta₀ + j, by omega⟩).mp h1) (by dsimp; omega)
      · exact absurd ((hn.hstarY ⟨dstar + t + j, hYbd⟩).mp h2) (by dsimp; omega)
  · have htR := hXR.2.1
    have hXbd : dstar + delta₀ + t + j < mX := by omega
    have hXsh := onR_shift_pos_X_of_bd hn (Or.inl hXR) hj1 hjd hXbd (Or.inl hXR)
    have hC := hn.hfc0.2 (dstar + delta₀ + t + j) hXbd (dstar + t + j) hYbd (by omega)
    exact hC.symm.trans hXsh

private def A2aBucketA {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧ dstar + delta₀ - t ≤ dstar) ∨
  (∃ t, OnR' X Y dstar delta₀ c t ∧ r₀ ≤ dstar + t ∧ dstar + t ≤ r₀ + dstar)

private def A2aBucketB {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧
    dstar < dstar + delta₀ - t ∧
    mX - 1 - dstar - delta₀ - r₀ ≤ dstar + delta₀ - t ∧
    dstar + delta₀ - t ≤ mX - 1 - delta₀ - r₀ ∧
    dstar + delta₀ - t + r₀ < mY ∧ dstar + delta₀ - t + delta₀ + r₀ < mX) ∨
  (∃ t, OnR X Y dstar delta₀ c t ∧ mX - 1 - dstar ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t < mX)

private def A2aBucketC {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧
    dstar < dstar + delta₀ - t ∧
    mY - 1 - dstar - r₀ ≤ dstar + delta₀ - t ∧ dstar + delta₀ - t ≤ mY - 1 - r₀) ∨
  (∃ t, OnR' X Y dstar delta₀ c t ∧ mY - 1 - dstar ≤ dstar + t ∧ dstar + t < mY)

private theorem classify_a2a_long {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hnoshort : ∀ t₀, 1 ≤ t₀ → t₀ ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t₀) :
    A2aBucketA X Y dstar delta₀ r₀ c ∨
    A2aBucketB X Y dstar delta₀ r₀ c ∨
    A2aBucketC X Y dstar delta₀ r₀ c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  have hbc : Blocks2 X Y c := by
    rcases hc_mem with rfl | rfl | rfl | rfl
    · exact hn.hb0
    · exact hn.hb1
    · exact hn.hb2
    · exact hn.hb3
  rcases rect_blocks2_to_disp hn hbc with ⟨t, ht1, _ht_bd, hdisp⟩
  have ht_long : dstar + 1 ≤ t := by
    by_cases hle : t ≤ dstar
    · exact absurd hdisp (hnoshort t ht1 hle)
    · omega
  have hreach := rect_caseA2a_reach2 hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1
  rcases rect_disp_long_to_side hn ht_long hdisp with hXL | hXR | hYR
  · have ht1' := hXL.1; have htL := hXL.2.1
    have hXat := onXL_at hn hXL
    have hslot := hreach (.inl ⟨dstar + delta₀ - t, by omega⟩) (hn.hreach _ (by
      rcases hc_mem with rfl | rfl | rfl | rfl
      · exact Or.inl hXat
      · exact Or.inr (Or.inl hXat)
      · exact Or.inr (Or.inr (Or.inl hXat))
      · exact Or.inr (Or.inr (Or.inr hXat))))
    dsimp [A2aSlot] at hslot
    rcases hslot with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl (Or.inl ⟨t, hXL, h1⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · by_cases hi : dstar + delta₀ - t ≤ dstar
      · exact Or.inl (Or.inl ⟨t, hXL, hi⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, hXL, by omega, h6.1, h6.2⟩))
    · by_cases hi : dstar + delta₀ - t ≤ dstar
      · exact Or.inl (Or.inl ⟨t, hXL, hi⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨t, hXL, by omega, by omega, by omega, by omega, by omega⟩))
  · have ht1' := hXR.1; have htR := hXR.2.1
    by_cases hB : mX - 1 - dstar ≤ dstar + delta₀ + t ∧ dstar + delta₀ + t < mX
    · exact Or.inr (Or.inl (Or.inr ⟨t, Or.inl hXR, hB.1, hB.2⟩))
    · have hXat := onXR_at hn hXR
      have hslot := hreach (.inl ⟨dstar + delta₀ + t, by omega⟩) (hn.hreach _ (by
        rcases hc_mem with rfl | rfl | rfl | rfl
        · exact Or.inl hXat
        · exact Or.inr (Or.inl hXat)
        · exact Or.inr (Or.inr (Or.inl hXat))
        · exact Or.inr (Or.inr (Or.inr hXat))))
      dsimp [A2aSlot] at hslot
      rcases hslot with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso; omega
      · exfalso; exact hB ⟨h2, by omega⟩
      · exfalso; omega
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inr ⟨hXR, hB⟩, by omega, by omega⟩))
      · exact Or.inl (Or.inr ⟨t, Or.inr ⟨hXR, hB⟩, by omega, by omega⟩)
      · exfalso; omega
      · exfalso; omega
  · have ht1' := hYR.1; have htR := hYR.2.1
    have hYat := onYR_at hn hYR
    have hslot := hreach (.inr ⟨dstar + t, by omega⟩) (hn.hreach _ (by
      rcases hc_mem with rfl | rfl | rfl | rfl
      · exact Or.inl hYat
      · exact Or.inr (Or.inl hYat)
      · exact Or.inr (Or.inr (Or.inl hYat))
      · exact Or.inr (Or.inr (Or.inr hYat))))
    dsimp [A2aSlot] at hslot
    rcases hslot with h1 | h2 | h3 | h4
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inl hYR, h2, by omega⟩))
    · exact Or.inl (Or.inr ⟨t, Or.inl hYR, h3⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨t, Or.inr hYR, by omega, by omega⟩))

private theorem short_to_blocks1Y_of_le {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hle : delta₀ + mY ≤ mX) :
    Blocks1 Y s₀ t₀ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  refine ⟨ht01, by omega, ?_, ⟨dstar - t₀, by omega, by
    refine Or.inr ⟨?_, (hn.hstarY ⟨dstar - t₀ + t₀, by omega⟩).mpr (by dsimp; omega)⟩
    exact vcore_at_minus_of_short hn ht01 ht0d hs0⟩⟩
  intro j hj
  by_cases hj_d : j = dstar
  · have hYp := vcore_at_plus_of_short hn ht01 ht0d hs0
    have hidx : (⟨j + t₀, hj⟩ : Fin mY) = ⟨dstar + t₀, by omega⟩ := Fin.ext (by dsimp; omega)
    refine ⟨?_, ?_, Or.inr (Or.inl ⟨(hn.hstarY ⟨j, by omega⟩).mpr hj_d, ?_⟩)⟩
    · intro hq; rw [(hn.hstarY ⟨j, by omega⟩).mpr hj_d] at hq; cases hq
    · intro hq; rw [hidx, hYp] at hq; cases hq
    · rw [hidx]; exact hYp
  · by_cases hjt_d : j + t₀ = dstar
    · have hYm := vcore_at_minus_of_short hn ht01 ht0d hs0
      have hidx : (⟨j, by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨?_, ?_, Or.inr (Or.inr ⟨?_, (hn.hstarY ⟨j + t₀, hj⟩).mpr hjt_d⟩)⟩
      · intro hq; rw [hidx, hYm] at hq; cases hq
      · intro hq; rw [(hn.hstarY ⟨j + t₀, hj⟩).mpr hjt_d] at hq; cases hq
      · rw [hidx]; exact hYm
    · have hC1 := hn.hfc0.2 (delta₀ + j) (by omega) j (by omega) (by omega)
      have hC2 := hn.hfc0.2 (delta₀ + j + t₀) (by omega) (j + t₀) hj (by omega)
      rcases hs0 with hbX | hbY | hbCp | hbCm
      · have hX := hbX.2.2.1 (delta₀ + j) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [← hC1]; exact hX.1
        · rw [← hC2]; exact hX.2.1
        · rcases hX.2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
          · exact Or.inl (hC1.symm.trans (hEq.trans hC2))
          · exact absurd ((hn.hstarX ⟨delta₀ + j, by omega⟩).mp hS) (by dsimp; omega)
          · exact absurd ((hn.hstarX ⟨delta₀ + j + t₀, by omega⟩).mp hS) (by dsimp; omega)
      · exact hbY.2.2.1 j hj
      · have hCp := hbCp.1 (delta₀ + j + t₀) (by omega) j (by omega) (by omega)
        refine ⟨hCp.2.1, ?_, ?_⟩
        · rw [← hC2]; exact hCp.1
        · rcases hCp.2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
          · exact Or.inl (hEq.symm.trans hC2)
          · exact absurd ((hn.hstarX ⟨delta₀ + j + t₀, by omega⟩).mp hS) (by dsimp; omega)
          · exact absurd ((hn.hstarY ⟨j, by omega⟩).mp hS) (by dsimp; omega)
      · have hCm := hbCm.1 (delta₀ + j) (by omega) (j + t₀) hj (by omega)
        refine ⟨?_, hCm.2.1, ?_⟩
        · rw [← hC1]; exact hCm.1
        · rcases hCm.2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
          · exact Or.inl (hC1.symm.trans hEq)
          · exact absurd ((hn.hstarX ⟨delta₀ + j, by omega⟩).mp hS) (by dsimp; omega)
          · exact absurd ((hn.hstarY ⟨j + t₀, hj⟩).mp hS) (by dsimp; omega)

private theorem short_blocks1Y_onXL_r0_false {mX mY q dstar delta₀ r₀ t₀ ta : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hBY : Blocks1 Y s₀ t₀)
    (hne : a ≠ s₀)
    (hXL : OnXL X Y dstar delta₀ a ta)
    (hle : dstar + delta₀ - ta ≤ dstar)
    (hm_le : delta₀ + mY ≤ mX) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have _hb1 := (rect_caseA2_bounds hn hr0_pos hr0_lt hfm0).1
  have ht1 := hXL.1; have htL := hXL.2.1
  let i := dstar + delta₀ - ta
  have hi_def : i = dstar + delta₀ - ta := rfl
  have hi_le : i ≤ dstar := hle
  have hXi : X ⟨i, by omega⟩ = .col a := onXL_at hn hXL
  have hYir : Y ⟨i + r₀, by omega⟩ = .col a := by
    have hm := hfm0.2 i (by omega) (i + r₀) (by omega) (by omega)
    exact hm.symm.trans hXi
  have hshift_eq : ∀ (k : Nat) (hk : k ≤ dstar), k ≠ i →
      Y ⟨k + dstar - i, by omega⟩ = Y ⟨k + r₀, by omega⟩ := by
    intro k hk hne_k
    have hm1 := hfm0.2 k (by omega) (k + r₀) (by omega) (by omega)
    have hm2 := hn.hfc0.2 (k + ta) (by omega) (k + dstar - i) (by omega) (by omega)
    have hXeq : X ⟨k, by omega⟩ = X ⟨k + ta, by omega⟩ := by
      rcases hXL.2.2 with hbX | hbCm
      · have hX := (hbX.2.2.1 k (by omega)).2.2
        rcases hX with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
        · exact hEq
        · exact absurd ((hn.hstarX ⟨k, by omega⟩).mp hS) (by dsimp; omega)
        · exact absurd ((hn.hstarX ⟨k + ta, by omega⟩).mp hS) (by dsimp; omega)
      · have hC := (hbCm.1 k (by omega) (k + dstar - i) (by omega) (by omega)).2.2
        rcases hC with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
        · exact hEq.trans hm2.symm
        · exact absurd ((hn.hstarX ⟨k, by omega⟩).mp hS) (by dsimp; omega)
        · exact absurd ((hn.hstarY ⟨k + dstar - i, by omega⟩).mp hS) (by dsimp; omega)
    exact hm2.symm.trans (hXeq.symm.trans hm1)
  have hstepY : ∀ (y : Nat) (hy : y + t₀ < mY), y ≠ dstar → y + t₀ ≠ dstar →
      Y ⟨y, by omega⟩ = Y ⟨y + t₀, hy⟩ := by
    intro y hy hy1 hy2
    rcases (hBY.2.2.1 y hy).2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
    · exact hEq
    · exact absurd ((hn.hstarY ⟨y, by omega⟩).mp hS) (by dsimp; exact hy1)
    · exact absurd ((hn.hstarY ⟨y + t₀, hy⟩).mp hS) (by dsimp; exact hy2)
  have hup : ∀ (q y : Nat) (hyq : y + q * t₀ < mY), y % t₀ ≠ dstar % t₀ →
      Y ⟨y, by omega⟩ = Y ⟨y + q * t₀, hyq⟩ := by
    intro q
    induction q with
    | zero =>
      intro y hyq _
      exact congrArg Y (Fin.ext (by dsimp; omega))
    | succ q ih =>
      intro y hyq hmod
      have hmul : (q + 1) * t₀ = q * t₀ + t₀ := Nat.succ_mul q t₀
      have h1 : Y ⟨y, by omega⟩ = Y ⟨y + q * t₀, by omega⟩ := ih y (by omega) hmod
      have hm1 : (y + q * t₀) % t₀ = y % t₀ := Nat.add_mul_mod_self_right y q t₀
      have hm2 : (y + q * t₀ + t₀) % t₀ = y % t₀ := by
        have h := Nat.add_mul_mod_self_right y (q + 1) t₀
        rw [hmul, ← Nat.add_assoc] at h
        exact h
      have h2 := hstepY (y + q * t₀) (by rw [hmul, ← Nat.add_assoc] at hyq; exact hyq)
        (fun heq => hmod (by rw [← hm1, heq])) (fun heq => hmod (by rw [← hm2, heq]))
      have hidx : (⟨y + q * t₀ + t₀, by rw [hmul, ← Nat.add_assoc] at hyq; exact hyq⟩ : Fin mY) =
          ⟨y + (q + 1) * t₀, hyq⟩ := Fin.ext (by dsimp; rw [hmul, Nat.add_assoc])
      exact h1.trans (h2.trans (congrArg Y hidx))
  have h_down_star : ∀ (q y : Nat) (hy : y < mY), 1 ≤ q → y + q * t₀ = dstar → Y ⟨y, hy⟩ = .col s₀ := by
    intro q
    induction q with
    | zero => intro _ _ _ h0; omega
    | succ q ih =>
      intro y hy _ hyq
      have hmul : (q + 1) * t₀ = q * t₀ + t₀ := Nat.succ_mul q t₀
      rcases q with _ | q'
      · have hby := (hBY.2.2.1 (dstar - t₀) (by omega)).2.2
        have hidx : (⟨y, hy⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        rcases hby with hEq | ⟨hS, _⟩ | ⟨hC, _⟩
        · have hst : Y ⟨dstar - t₀ + t₀, by omega⟩ = .star := (hn.hstarY _).mpr (by dsimp; omega)
          rw [hst] at hEq; exact absurd ((hn.hstarY ⟨dstar - t₀, by omega⟩).mp hEq) (by dsimp; omega)
        · exact absurd ((hn.hstarY ⟨dstar - t₀, by omega⟩).mp hS) (by dsimp; omega)
        · exact hC
      · have hge : t₀ ≤ (q' + 1) * t₀ := Nat.le_mul_of_pos_left t₀ (Nat.succ_pos q')
        have h1 := hstepY y (by omega) (by rw [hmul] at hyq; omega) (by rw [hmul] at hyq; omega)
        have h2 := ih (y + t₀) (by omega) (by omega) (by rw [hmul] at hyq; omega)
        exact h1.trans h2
  have h_up_star : ∀ (q y : Nat) (hy : y < mY), 1 ≤ q → dstar + q * t₀ = y → Y ⟨y, hy⟩ = .col s₀ := by
    intro q
    induction q with
    | zero => intro _ _ h0; omega
    | succ q ih =>
      intro y hy _ hqy
      have hmul : (q + 1) * t₀ = q * t₀ + t₀ := Nat.succ_mul q t₀
      rcases q with _ | q'
      · have hby := (hBY.2.2.1 dstar (by omega)).2.2
        have hidx : (⟨y, hy⟩ : Fin mY) = ⟨dstar + t₀, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        rcases hby with hEq | ⟨_, hC⟩ | ⟨_, hS⟩
        · have hst : Y ⟨dstar, by omega⟩ = .star := (hn.hstarY _).mpr rfl
          rw [hst] at hEq; exact absurd ((hn.hstarY ⟨dstar + t₀, by omega⟩).mp hEq.symm) (by dsimp; omega)
        · exact hC
        · exact absurd ((hn.hstarY ⟨dstar + t₀, by omega⟩).mp hS) (by dsimp; omega)
      · have hge : t₀ ≤ (q' + 1) * t₀ := Nat.le_mul_of_pos_left t₀ (Nat.succ_pos q')
        have h1 := hstepY (dstar + (q' + 1) * t₀) (by rw [hmul] at hqy; omega)
          (by omega) (by rw [hmul] at hqy; omega)
        have h2 := ih (dstar + (q' + 1) * t₀) (by rw [hmul] at hqy; omega)
          (by omega) rfl
        have hidx : (⟨dstar + (q' + 1) * t₀ + t₀, by rw [hmul] at hqy; omega⟩ : Fin mY) =
            ⟨y, hy⟩ := Fin.ext (by dsimp; rw [hmul] at hqy; omega)
        rw [hidx] at h1
        exact h1.symm.trans h2
  have h_hit : ∀ (y : Nat) (hy : y < mY), y ≠ dstar → y % t₀ = dstar % t₀ → Y ⟨y, hy⟩ = .col s₀ := by
    intro y hy hyne hmod
    have hdm := Nat.div_add_mod dstar t₀
    have hym := Nat.div_add_mod y t₀
    by_cases hlt : y < dstar
    · have hq : y / t₀ < dstar / t₀ := by
        apply Classical.byContradiction
        intro hge
        have : dstar / t₀ ≤ y / t₀ := by omega
        have : t₀ * (dstar / t₀) ≤ t₀ * (y / t₀) := Nat.mul_le_mul_left t₀ this
        omega
      let k := dstar / t₀ - y / t₀
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hkx : y + k * t₀ = dstar := by
        have hmul : k * t₀ + (y / t₀) * t₀ = (dstar / t₀) * t₀ := by
          rw [← Nat.add_mul]; congr 1; dsimp [k]; omega
        rw [Nat.mul_comm t₀] at hdm hym
        omega
      exact h_down_star k y (by omega) hk1 hkx
    · have hgt : dstar < y := by omega
      have hq : dstar / t₀ < y / t₀ := by
        apply Classical.byContradiction
        intro hge
        have : y / t₀ ≤ dstar / t₀ := by omega
        have : t₀ * (y / t₀) ≤ t₀ * (dstar / t₀) := Nat.mul_le_mul_left t₀ this
        omega
      let k := y / t₀ - dstar / t₀
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hkx : dstar + k * t₀ = y := by
        have hmul : k * t₀ + (dstar / t₀) * t₀ = (y / t₀) * t₀ := by
          rw [← Nat.add_mul]; congr 1; dsimp [k]; omega
        rw [Nat.mul_comm t₀] at hdm hym
        omega
      exact h_up_star k y hy hk1 hkx
  have hcls : ∀ (y : Nat) (hy : y < mY), y % t₀ ≠ dstar % t₀ →
      Y ⟨y, hy⟩ = Y ⟨y % t₀, by have := Nat.mod_lt y ht01; omega⟩ := by
    intro y hy hmod
    have hym := Nat.div_add_mod y t₀
    have hlt := Nat.mod_lt y ht01
    have hup_y := hup (y / t₀) (y % t₀) (by rw [Nat.mul_comm t₀, Nat.add_comm] at hym; omega)
      (by rw [Nat.mod_mod]; exact hmod)
    have hidx : (⟨y % t₀ + (y / t₀) * t₀, by rw [Nat.mul_comm t₀, Nat.add_comm] at hym; omega⟩ : Fin mY) =
        ⟨y, hy⟩ := Fin.ext (by dsimp; rw [Nat.mul_comm] at hym; omega)
    rw [hidx] at hup_y
    exact hup_y.symm
  let δ := r₀ - (dstar - i)
  have hδ1 : 1 ≤ δ := by dsimp [δ, i]; omega
  have hloop : ∀ m : Nat,
      (i + r₀ + m * δ) % t₀ ≠ dstar % t₀ ∧
      Y ⟨(i + r₀ + m * δ) % t₀, by have := Nat.mod_lt (i + r₀ + m * δ) ht01; omega⟩ = .col a := by
    intro m
    induction m with
    | zero =>
      have hm_ne : (i + r₀ + 0 * δ) % t₀ ≠ dstar % t₀ := by
        intro hmod
        rw [Nat.zero_mul, Nat.add_zero] at hmod
        have hs := h_hit (i + r₀) (by omega) (by omega) hmod
        rw [hYir] at hs
        exact hne (sym_col_inj_r hs)
      refine ⟨hm_ne, ?_⟩
      have h1 := hcls (i + r₀) (by omega) (by rw [Nat.zero_mul, Nat.add_zero] at hm_ne; exact hm_ne)
      have hidx : (⟨(i + r₀ + 0 * δ) % t₀, by have := Nat.mod_lt (i + r₀ + 0 * δ) ht01; omega⟩ : Fin mY) =
          ⟨(i + r₀) % t₀, by have := Nat.mod_lt (i + r₀) ht01; omega⟩ := Fin.ext (by dsimp; simp)
      rw [hidx, ← h1, hYir]
    | succ m ih =>
      rcases ih with ⟨hz_ne, hz_eq⟩
      let z := (i + r₀ + m * δ) % t₀
      have hz_def : (i + r₀ + m * δ) % t₀ = z := rfl
      have hz_lt : z < t₀ := Nat.mod_lt _ ht01
      let k := (z + t₀ - (dstar - i) % t₀) % t₀
      have hk_lt : k < t₀ := Nat.mod_lt _ ht01
      have hk_le : k ≤ dstar := by omega
      have hmod_k : (k + dstar - i) % t₀ = z := by
        have h2 : (dstar - i) % t₀ < t₀ := Nat.mod_lt _ ht01
        have h3 : z + t₀ - (dstar - i) % t₀ + (dstar - i) % t₀ = z + t₀ := by omega
        have h4 : (k + (dstar - i)) % t₀ = z := by
          dsimp [k]
          rw [Nat.mod_add_mod, Nat.add_mod _ (dstar - i) t₀, Nat.mod_add_mod, h3,
            Nat.add_mod_right, Nat.mod_eq_of_lt hz_lt]
        have heq_sub : k + dstar - i = k + (dstar - i) := by omega
        rw [heq_sub]; exact h4
      have hk_ne_i : k ≠ i := by
        intro heq
        apply hz_ne
        rw [hz_def, ← hmod_k, heq]
        have : i + dstar - i = dstar := by omega
        rw [this]
      have hsh := hshift_eq k hk_le hk_ne_i
      have hcls_k : Y ⟨k + dstar - i, by omega⟩ = .col a := by
        have hc := hcls (k + dstar - i) (by omega) (by rw [hmod_k]; exact hz_ne)
        have hidx : (⟨(k + dstar - i) % t₀, by have := Nat.mod_lt (k + dstar - i) ht01; omega⟩ : Fin mY) =
            ⟨z, by omega⟩ := Fin.ext (by dsimp; exact hmod_k)
        rw [hidx, hz_eq] at hc
        exact hc
      have hYkr : Y ⟨k + r₀, by omega⟩ = .col a := hsh.symm.trans hcls_k
      have hmod_next : (k + r₀) % t₀ = (i + r₀ + (m + 1) * δ) % t₀ := by
        have hr_eq : k + r₀ = (k + dstar - i) + δ := by dsimp [δ]; omega
        rw [hr_eq, Nat.add_mod, hmod_k, ← Nat.add_mod]
        have hassoc : i + r₀ + (m + 1) * δ = i + r₀ + m * δ + δ := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hassoc, Nat.add_mod (i + r₀ + m * δ) δ t₀, hz_def, ← Nat.add_mod]
      have hnext_ne : (i + r₀ + (m + 1) * δ) % t₀ ≠ dstar % t₀ := by
        intro hmod
        rw [← hmod_next] at hmod
        have hs := h_hit (k + r₀) (by omega) (by omega) hmod
        rw [hYkr] at hs
        exact hne (sym_col_inj_r hs)
      refine ⟨hnext_ne, ?_⟩
      have h1 := hcls (k + r₀) (by omega) (by rw [hmod_next]; exact hnext_ne)
      have hidx : (⟨(k + r₀) % t₀, by have := Nat.mod_lt (k + r₀) ht01; omega⟩ : Fin mY) =
          ⟨(i + r₀ + (m + 1) * δ) % t₀, by have := Nat.mod_lt (i + r₀ + (m + 1) * δ) ht01; omega⟩ :=
        Fin.ext (by dsimp; exact hmod_next)
      rw [hidx] at h1
      exact h1.symm.trans hYkr
  have hfin := (hloop (t₀ - 1)).1
  apply hfin
  have hmul : (t₀ - 1) * δ + δ = t₀ * δ := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hEq : i + r₀ + (t₀ - 1) * δ = dstar + t₀ * δ := by
    have h1 : i + r₀ = dstar + δ := by dsimp [δ]; omega
    omega
  rw [hEq, Nat.mul_comm t₀ δ, Nat.add_mul_mod_self_right]

private theorem vcore_short_diff_contra {mX mY q dstar delta₀ t₀ d : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u v : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hd1 : 1 ≤ d) (hdd : d ≤ dstar)
    (hL : Y ⟨dstar - d, by have := hn.hmY; omega⟩ = .col u)
    (hR : Y ⟨dstar + d, by have := hn.hmY; omega⟩ = .col v)
    (hmir : ∀ (j : Nat) (_hj1 : 1 ≤ j) (_hjd : j < d),
      Y ⟨dstar + j, by have := hn.hmY; omega⟩ = Y ⟨dstar - (d - j), by have := hn.hmY; omega⟩)
    (hstep : d < t₀ → ∀ r : Nat, 1 ≤ r → r < t₀ → r ≠ t₀ - d →
      (∀ (_hr : r < t₀ - d),
        Y ⟨dstar + r, by have := hn.hmY; omega⟩ = Y ⟨dstar + (r + d), by have := hn.hmY; omega⟩) ∧
      (∀ (_hr1 : t₀ - d < r) (_hr2 : r < t₀),
        Y ⟨dstar + r, by have := hn.hmY; omega⟩ = Y ⟨dstar + (r + d - t₀), by have := hn.hmY; omega⟩))
    (huv : u ≠ v) (hus : u ≠ s₀) (hvs : v ≠ s₀) : False := by
  have hmY := hn.hmY
  by_cases hlt : d < t₀
  · exact vcore_cycle_short_contra hn hs0 ht01 ht0d hd1 hlt hL hR (hstep hlt) huv
  · by_cases heq : d = t₀
    · subst heq
      have hYs0 := vcore_at_minus_of_short hn ht01 ht0d hs0
      rw [hYs0] at hL
      exact hus (sym_col_inj_r hL).symm
    · have hgt : t₀ < d := by omega
      have hm := hmir (d - t₀) (by omega) (by omega)
      have hidxL : (⟨dstar - (d - (d - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidxL, vcore_at_minus_of_short hn ht01 ht0d hs0] at hm
      have hstepR := rect_short_vcore_step hn ht01 ht0d hs0
        (i := dstar + (d - t₀)) (by omega) (by omega) (by omega)
      have hidxR : (⟨dstar + (d - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hm, hidxR, hR] at hstepR
      exact hvs (sym_col_inj_r hstepR).symm

private theorem short_a2a_xlB_false {mX mY q dstar delta₀ r₀ t₀ tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hne : b ≠ s₀)
    (hXL : OnXL X Y dstar delta₀ b tb)
    (hgt : dstar < dstar + delta₀ - tb)
    (hb3 : dstar + delta₀ - tb + r₀ < mY)
    (hb4 : dstar + delta₀ - tb + delta₀ + r₀ < mX) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have _hb1 := (rect_caseA2_bounds hn hr0_pos hr0_lt hfm0).1
  have ht1 := hXL.1; have htL := hXL.2.1
  let i := dstar + delta₀ - tb
  have hXi : X ⟨i, by omega⟩ = .col b := onXL_at hn hXL
  have hYir : Y ⟨i + r₀, hb3⟩ = .col b :=
    (hfm0.2 i (by omega) (i + r₀) hb3 (by dsimp [i]; omega)).symm.trans hXi
  have hXidr : X ⟨i + delta₀ + r₀, hb4⟩ = .col b :=
    (hn.hfc0.2 (i + delta₀ + r₀) hb4 (i + r₀) hb3 (by omega)).trans hYir
  have hYs0 := vcore_at_minus_of_short hn ht01 ht0d hs0
  have hXsh := onXL_shift_neg hn hXL ht01 ht0d (by omega)
  have hXmt : X ⟨i - t₀, by omega⟩ = .col s₀ := by
    rw [hXsh, hYs0]
  have hYmt : Y ⟨i - t₀ + r₀, by omega⟩ = .col s₀ :=
    (hfm0.2 (i - t₀) (by omega) (i - t₀ + r₀) (by omega) (by omega)).symm.trans hXmt
  have hXmt_dr : X ⟨i - t₀ + delta₀ + r₀, by omega⟩ = .col s₀ :=
    (hn.hfc0.2 (i - t₀ + delta₀ + r₀) (by omega) (i - t₀ + r₀) (by omega) (by omega)).trans hYmt
  rcases hs0 with hbX | hbY | hbCp | hbCm
  · rcases (hbX.2.2.1 (i - t₀ + delta₀ + r₀) (by omega)).2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
    · have hidx : (⟨i - t₀ + delta₀ + r₀ + t₀, by omega⟩ : Fin mX) = ⟨i + delta₀ + r₀, hb4⟩ :=
        Fin.ext (by dsimp [i]; omega)
      rw [hidx, hXmt_dr, hXidr] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨i - t₀ + delta₀ + r₀, by omega⟩).mp hS) (by dsimp; omega)
    · exact absurd ((hn.hstarX ⟨i - t₀ + delta₀ + r₀ + t₀, by omega⟩).mp hS) (by dsimp; omega)
  · rcases (hbY.2.2.1 (i - t₀ + r₀) (by omega)).2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
    · have hidx : (⟨i - t₀ + r₀ + t₀, by omega⟩ : Fin mY) = ⟨i + r₀, hb3⟩ :=
        Fin.ext (by dsimp [i]; omega)
      rw [hidx, hYmt, hYir] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarY ⟨i - t₀ + r₀, by omega⟩).mp hS) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨i - t₀ + r₀ + t₀, by omega⟩).mp hS) (by dsimp; omega)
  · rcases (hbCp.1 (i + delta₀ + r₀) hb4 (i - t₀ + r₀) (by omega) (by omega)).2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
    · rw [hXidr, hYmt] at hEq
      exact hne (sym_col_inj_r hEq)
    · exact absurd ((hn.hstarX ⟨i + delta₀ + r₀, hb4⟩).mp hS) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨i - t₀ + r₀, by omega⟩).mp hS) (by dsimp; omega)
  · rcases (hbCm.1 (i - t₀ + delta₀ + r₀) (by omega) (i + r₀) hb3 (by omega)).2.2 with hEq | ⟨hS, _⟩ | ⟨_, hS⟩
    · rw [hXmt_dr, hYir] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨i - t₀ + delta₀ + r₀, by omega⟩).mp hS) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨i + r₀, hb3⟩).mp hS) (by dsimp; omega)

private theorem a2a_short_xl_onR'_close_false {mX mY q dstar delta₀ r₀ t₀ tu₁ tu₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u₁ u₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hu1s : u₁ ≠ s₀) (hu2s : u₂ ≠ s₀) (hu12 : u₁ ≠ u₂)
    (hXL : OnXL X Y dstar delta₀ u₁ tu₁)
    (hR : OnR' X Y dstar delta₀ u₂ tu₂)
    (hj_ge : r₀ ≤ dstar + tu₂) (hj_lt : dstar + tu₂ < mY)
    (hclose : dstar + tu₂ - r₀ - (dstar + delta₀ - tu₁) ≤ dstar ∧
      (dstar + delta₀ - tu₁) - (dstar + tu₂ - r₀) ≤ dstar)
    (hi_r0 : dstar + delta₀ - tu₁ + r₀ < mY)
    (hA_or_C : (dstar + delta₀ - tu₁ ≤ dstar ∧ dstar + tu₂ ≤ r₀ + dstar) ∨
      dstar < dstar + delta₀ - tu₁) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have _hb1 := (rect_caseA2_bounds hn hr0_pos hr0_lt hfm0).1
  have ht1 := hXL.1; have htL := hXL.2.1
  let i := dstar + delta₀ - tu₁
  have hi_def : i = dstar + delta₀ - tu₁ := rfl
  let j := dstar + tu₂
  have hj_def : j = dstar + tu₂ := rfl
  let v := j - r₀
  have hv_def : v = j - r₀ := rfl
  have hXi : X ⟨i, by omega⟩ = .col u₁ := onXL_at hn hXL
  have hYj : Y ⟨j, hj_lt⟩ = .col u₂ := onR_at_Y hn (onR'_to_onR hR) (by omega)
  have hXv : X ⟨v, by omega⟩ = .col u₂ :=
    (hfm0.2 v (by omega) j hj_lt (by omega)).trans hYj
  have hiv_ne : i ≠ v := by
    intro heq
    have hidx : (⟨i, by omega⟩ : Fin mX) = ⟨v, by omega⟩ := Fin.ext heq
    rw [hidx, hXv] at hXi
    exact hu12 (sym_col_inj_r hXi.symm)
  by_cases hlt : i < v
  · let d := v - i
    have hd_def : d = v - i := rfl
    have hd1 : 1 ≤ d := by omega
    have hdd : d ≤ dstar := by omega
    have hYir : Y ⟨i + r₀, hi_r0⟩ = .col u₁ :=
      (hfm0.2 i (by omega) (i + r₀) hi_r0 (by omega)).symm.trans hXi
    have hYmu : Y ⟨dstar - d, by omega⟩ = .col u₁ := by
      have hsh := onR_shift_neg_Y hn (onR'_to_onR hR) (by omega) (j := d) hd1 hdd
      have hidx : (⟨dstar + tu₂ - d, by omega⟩ : Fin mY) = ⟨i + r₀, hi_r0⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hYir] at hsh
      exact hsh.symm
    have hYpu : Y ⟨dstar + d, by omega⟩ = .col u₂ := by
      have hsh := onXL_shift_pos hn hXL (j := d) hd1 hdd
      have hidx : (⟨dstar + delta₀ - tu₁ + d, by omega⟩ : Fin mX) = ⟨v, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hXv] at hsh
      exact hsh.symm
    refine vcore_short_diff_contra hn hs0 ht01 ht0d hd1 hdd hYmu hYpu ?_ ?_ hu12 hu1s hu2s
    · intro q hq1 hqd
      have hsh := onXL_shift_pos hn hXL (j := q) hq1 (by omega)
      have hfm := hfm0.2 (i + q) (by omega) (i + q + r₀) (by omega) (by omega)
      have hsh2 := onR_shift_neg_Y hn (onR'_to_onR hR) (by omega) (j := d - q) (by omega) (by omega)
      have hidx1 : (⟨dstar + delta₀ - tu₁ + q, by omega⟩ : Fin mX) = ⟨i + q, by omega⟩ := rfl
      have hidx2 : (⟨i + q + r₀, by omega⟩ : Fin mY) =
          ⟨dstar + tu₂ - (d - q), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hsh; rw [hidx2] at hfm
      exact hsh.symm.trans (hfm.trans hsh2)
    · intro hdt r hr1 hrt hrne
      refine ⟨?_, ?_⟩
      · intro hrlt
        let k := t₀ - d - r
        have hk_def : k = t₀ - d - r := rfl
        have hk1 : 1 ≤ k := by omega
        have hkd : k ≤ dstar := by omega
        by_cases hki : k ≤ i
        · have hX1 := onXL_shift_neg hn hXL (j := k) hk1 hkd (by omega)
          have hfm := hfm0.2 (i - k) (by omega) (i - k + r₀) (by omega) (by omega)
          have hR2 := onR_shift_neg_Y hn (onR'_to_onR hR) (by omega) (j := t₀ - r) (by omega) (by omega)
          have hidx1 : (⟨dstar + delta₀ - tu₁ - k, by omega⟩ : Fin mX) = ⟨i - k, by omega⟩ := rfl
          have hidx2 : (⟨i - k + r₀, by omega⟩ : Fin mY) =
              ⟨dstar + tu₂ - (t₀ - r), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at hX1; rw [hidx2] at hfm
          have hV1 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
          have hV2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - k) (by omega) (by omega) (by omega)
          have hi1 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hi2 : (⟨dstar - k + t₀, by omega⟩ : Fin mY) = ⟨dstar + (r + d), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi1] at hV1; rw [hi2] at hV2
          exact hV1.symm.trans (hR2.symm.trans (hfm.symm.trans (hX1.trans hV2)))
        · have hir_lt : dstar + tu₂ + r < mY := by
            rcases hA_or_C with ⟨_, htu_le⟩ | hCi
            · omega
            · exfalso; omega
          have hR2 := onR'_shift_pos_Y hn hR (j := r) hr1 (by omega) hir_lt
          have hfm := hfm0.2 (v + r) (by omega) (dstar + tu₂ + r) hir_lt (by omega)
          have hX1 := onXL_shift_pos hn hXL (j := r + d) (by omega) (by omega)
          have hidx : (⟨dstar + delta₀ - tu₁ + (r + d), by omega⟩ : Fin mX) =
              ⟨v + r, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hX1
          exact hR2.symm.trans (hfm.symm.trans hX1)
      · intro hgt_r _
        let q := r + d - t₀
        have hq_def : q = r + d - t₀ := rfl
        have hq1 : 1 ≤ q := by omega
        have hqd : q < d := by omega
        have hsh := onXL_shift_pos hn hXL (j := q) hq1 (by omega)
        have hfm := hfm0.2 (i + q) (by omega) (i + q + r₀) (by omega) (by omega)
        have hsh2 := onR_shift_neg_Y hn (onR'_to_onR hR) (by omega) (j := d - q) (by omega) (by omega)
        have hidx1 : (⟨dstar + delta₀ - tu₁ + q, by omega⟩ : Fin mX) = ⟨i + q, by omega⟩ := rfl
        have hidx2 : (⟨i + q + r₀, by omega⟩ : Fin mY) =
            ⟨dstar + tu₂ - (d - q), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hsh; rw [hidx2] at hfm
        have hmir_q := hsh.symm.trans (hfm.trans hsh2)
        have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
        have hidx3 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx4 : (⟨dstar - (d - q), by omega⟩ : Fin mY) = ⟨dstar - (t₀ - r), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx3] at hV; rw [hidx4] at hmir_q
        exact hV.symm.trans hmir_q.symm
  · let d := i - v
    have hd_def : d = i - v := rfl
    have hd1 : 1 ≤ d := by omega
    have hdd : d ≤ dstar := by omega
    have hYir : Y ⟨i + r₀, hi_r0⟩ = .col u₁ :=
      (hfm0.2 i (by omega) (i + r₀) hi_r0 (by omega)).symm.trans hXi
    have hYmu : Y ⟨dstar - d, by omega⟩ = .col u₂ := by
      have hsh := onXL_shift_neg hn hXL (j := d) hd1 hdd (by omega)
      have hidx : (⟨dstar + delta₀ - tu₁ - d, by omega⟩ : Fin mX) = ⟨v, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hXv] at hsh
      exact hsh.symm
    have hYpu : Y ⟨dstar + d, by omega⟩ = .col u₁ := by
      have hsh := onR'_shift_pos_Y hn hR (j := d) hd1 hdd (by omega)
      have hidx : (⟨dstar + tu₂ + d, by omega⟩ : Fin mY) = ⟨i + r₀, hi_r0⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hYir] at hsh
      exact hsh.symm
    refine vcore_short_diff_contra hn hs0 ht01 ht0d hd1 hdd hYmu hYpu ?_ ?_ hu12.symm hu2s hu1s
    · intro q hq1 hqd
      have hsh1 := onXL_shift_neg hn hXL (j := d - q) (by omega) (by omega) (by omega)
      have hfm := hfm0.2 (v + q) (by omega) (dstar + tu₂ + q) (by omega) (by omega)
      have hsh2 := onR'_shift_pos_Y hn hR (j := q) hq1 (by omega) (by omega)
      have hidx1 : (⟨dstar + delta₀ - tu₁ - (d - q), by omega⟩ : Fin mX) = ⟨v + q, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1] at hsh1
      exact hsh2.symm.trans (hfm.symm.trans hsh1)
    · intro hdt r hr1 hrt hrne
      refine ⟨?_, ?_⟩
      · intro hrlt
        let k := t₀ - d - r
        have hk_def : k = t₀ - d - r := rfl
        have hk1 : 1 ≤ k := by omega
        have hkd : k ≤ dstar := by omega
        by_cases hku : k ≤ v
        · have hR2 := onR_shift_neg_Y hn (onR'_to_onR hR) (by omega) (j := k) hk1 hkd
          have hfm := hfm0.2 (v - k) (by omega) (dstar + tu₂ - k) (by omega) (by omega)
          have hX1 := onXL_shift_neg hn hXL (j := t₀ - r) (by omega) (by omega) (by omega)
          have hidx1 : (⟨dstar + delta₀ - tu₁ - (t₀ - r), by omega⟩ : Fin mX) = ⟨v - k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1] at hX1
          have hV1 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
          have hV2 := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - k) (by omega) (by omega) (by omega)
          have hi1 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hi2 : (⟨dstar - k + t₀, by omega⟩ : Fin mY) = ⟨dstar + (r + d), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi1] at hV1; rw [hi2] at hV2
          exact hV1.symm.trans (hX1.symm.trans (hfm.trans (hR2.trans hV2)))
        · have hjrd : dstar + tu₂ + (r + d) < mY := by
            rcases hA_or_C with ⟨_, htu_le⟩ | hCi
            · omega
            · exfalso; omega
          have hX1 := onXL_shift_pos hn hXL (j := r) hr1 (by omega)
          have hfm := hfm0.2 (i + r) (by omega) (dstar + tu₂ + (r + d)) hjrd (by omega)
          have hR2 := onR'_shift_pos_Y hn hR (j := r + d) (by omega) (by omega) hjrd
          have hidx1 : (⟨dstar + delta₀ - tu₁ + r, by omega⟩ : Fin mX) = ⟨i + r, by omega⟩ := rfl
          rw [hidx1] at hX1
          exact hX1.symm.trans (hfm.trans hR2)
      · intro hgt_r _
        let q := r + d - t₀
        have hq_def : q = r + d - t₀ := rfl
        have hq1 : 1 ≤ q := by omega
        have hqd : q < d := by omega
        have hsh1 := onXL_shift_neg hn hXL (j := d - q) (by omega) (by omega) (by omega)
        have hfm := hfm0.2 (v + q) (by omega) (dstar + tu₂ + q) (by omega) (by omega)
        have hsh2 := onR'_shift_pos_Y hn hR (j := q) hq1 (by omega) (by omega)
        have hidx1 : (⟨dstar + delta₀ - tu₁ - (d - q), by omega⟩ : Fin mX) = ⟨v + q, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hsh1
        have hmir_q := hsh2.symm.trans (hfm.symm.trans hsh1)
        have hV := rect_short_vcore_step hn ht01 ht0d hs0 (i := dstar - (t₀ - r)) (by omega) (by omega) (by omega)
        have hidx3 : (⟨dstar - (t₀ - r) + t₀, by omega⟩ : Fin mY) = ⟨dstar + r, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx4 : (⟨dstar - (d - q), by omega⟩ : Fin mY) = ⟨dstar - (t₀ - r), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx3] at hV; rw [hidx4] at hmir_q
        exact hV.symm.trans hmir_q.symm

private theorem a2a_short_2A_false {mX mY q dstar delta₀ r₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a₁ a₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (h1s : a₁ ≠ s₀) (h2s : a₂ ≠ s₀) (h12 : a₁ ≠ a₂)
    (ha₁ : A2aBucketA X Y dstar delta₀ r₀ a₁)
    (ha₂ : A2aBucketA X Y dstar delta₀ r₀ a₂) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have _hb1 := (rect_caseA2_bounds hn hr0_pos hr0_lt hfm0).1
  rcases ha₁ with ⟨t₁, hXL1, hle1⟩ | ⟨t₁, hR1, hr11, hr12⟩ <;>
    rcases ha₂ with ⟨t₂, hXL2, hle2⟩ | ⟨t₂, hR2, hr21, hr22⟩
  · have ht1 := hXL1.1; have htL1 := hXL1.2.1; have ht2 := hXL2.1; have htL2 := hXL2.2.1
    by_cases heq : t₁ = t₂
    · subst heq
      have hEq := (onXL_at hn hXL1).symm.trans (onXL_at hn hXL2)
      exact h12 (sym_col_inj_r hEq)
    · by_cases hlt : t₁ < t₂
      · have hvc := onXL_two_close hn hXL1 hXL2 hlt (by omega)
        exact vcore_left_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h1s.symm h2s.symm
      · have hvc := onXL_two_close hn hXL2 hXL1 (by omega) (by omega)
        exact vcore_left_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h2s.symm h1s.symm
  · have ht1 := hXL1.1; have htL1 := hXL1.2.1; have ht2 := onR_pos (onR'_to_onR hR2)
    exact a2a_short_xl_onR'_close_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 h1s h2s h12
      hXL1 hR2 hr21 (by omega) ⟨by omega, by omega⟩ (by omega) (Or.inl ⟨hle1, hr22⟩)
  · have ht2 := hXL2.1; have htL2 := hXL2.2.1; have ht1 := onR_pos (onR'_to_onR hR1)
    exact a2a_short_xl_onR'_close_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 h2s h1s h12.symm
      hXL2 hR1 hr11 (by omega) ⟨by omega, by omega⟩ (by omega) (Or.inl ⟨hle2, hr12⟩)
  · have ht1 := onR_pos (onR'_to_onR hR1); have ht2 := onR_pos (onR'_to_onR hR2)
    by_cases heq : t₁ = t₂
    · subst heq
      exact h12 (onR_at_eq hn (onR'_to_onR hR1) (onR'_to_onR hR2))
    · by_cases hlt : t₁ < t₂
      · have hvc := cp_r_two_close hn hR1 hR2 (by omega) (by omega) hlt (by omega)
        exact vcore_right_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h1s.symm h2s.symm
      · have hvc := cp_r_two_close hn hR2 hR1 (by omega) (by omega) (by omega) (by omega)
        exact vcore_right_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h2s.symm h1s.symm

private theorem a2a_short_2B_false {mX mY q dstar delta₀ r₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ b₁ b₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (h1s : b₁ ≠ s₀) (h2s : b₂ ≠ s₀) (h12 : b₁ ≠ b₂)
    (hb₁ : A2aBucketB X Y dstar delta₀ r₀ b₁)
    (hb₂ : A2aBucketB X Y dstar delta₀ r₀ b₂) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases hb₁ with ⟨t₁, hXL1, hgt1, _, _, hb31, hb41⟩ | ⟨t₁, hR1, h11, h12b⟩
  · exact short_a2a_xlB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 h1s hXL1 hgt1 hb31 hb41
  · rcases hb₂ with ⟨t₂, hXL2, hgt2, _, _, hb32, hb42⟩ | ⟨t₂, hR2, h21, h22b⟩
    · exact short_a2a_xlB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 h2s hXL2 hgt2 hb32 hb42
    · rcases hR1 with hXR1 | hYR1
      · rcases hR2 with hXR2 | hYR2
        · by_cases heq : t₁ = t₂
          · subst heq
            exact h12 (onR_at_eq hn (Or.inl hXR1) (Or.inl hXR2))
          · exact rect_short_forbids_2XR hn ht01 ht0d hs0 hXR1 hXR2 h1s h2s h12 ⟨by omega, by omega⟩
        · exact short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYR2 h2s (by omega)
      · exact short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYR1 h1s (by omega)

private theorem a2a_short_2C_false {mX mY q dstar delta₀ r₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a₁ a₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (h1s : a₁ ≠ s₀) (h2s : a₂ ≠ s₀) (h12 : a₁ ≠ a₂)
    (hc₁ : A2aBucketC X Y dstar delta₀ r₀ a₁)
    (hc₂ : A2aBucketC X Y dstar delta₀ r₀ a₂) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have _hb1 := (rect_caseA2_bounds hn hr0_pos hr0_lt hfm0).1
  rcases hc₁ with ⟨t₁, hXL1, hgt1, hlo1, hhi1⟩ | ⟨t₁, hR1, hlo1, hhi1⟩ <;>
    rcases hc₂ with ⟨t₂, hXL2, hgt2, hlo2, hhi2⟩ | ⟨t₂, hR2, hlo2, hhi2⟩
  · have ht1 := hXL1.1; have ht2 := hXL2.1
    by_cases heq : t₁ = t₂
    · subst heq
      have hEq := (onXL_at hn hXL1).symm.trans (onXL_at hn hXL2)
      exact h12 (sym_col_inj_r hEq)
    · by_cases hlt : t₁ < t₂
      · have hvc := onXL_two_close hn hXL1 hXL2 hlt (by omega)
        exact vcore_left_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h1s.symm h2s.symm
      · have hvc := onXL_two_close hn hXL2 hXL1 (by omega) (by omega)
        exact vcore_left_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h2s.symm h1s.symm
  · have ht1 := hXL1.1; have htL1 := hXL1.2.1; have ht2 := onR_pos (onR'_to_onR hR2)
    exact a2a_short_xl_onR'_close_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 h1s h2s h12
      hXL1 hR2 (by omega) hhi2 ⟨by omega, by omega⟩ (by omega) (Or.inr hgt1)
  · have ht2 := hXL2.1; have htL2 := hXL2.2.1; have ht1 := onR_pos (onR'_to_onR hR1)
    exact a2a_short_xl_onR'_close_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 h2s h1s h12.symm
      hXL2 hR1 (by omega) hhi1 ⟨by omega, by omega⟩ (by omega) (Or.inr hgt2)
  · have ht1 := onR_pos (onR'_to_onR hR1); have ht2 := onR_pos (onR'_to_onR hR2)
    by_cases heq : t₁ = t₂
    · subst heq
      exact h12 (onR_at_eq hn (onR'_to_onR hR1) (onR'_to_onR hR2))
    · by_cases hlt : t₁ < t₂
      · have hvc := cp_r_two_close hn hR1 hR2 (by omega) (by omega) hlt (by omega)
        exact vcore_right_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h1s.symm h2s.symm
      · have hvc := cp_r_two_close hn hR2 hR1 (by omega) (by omega) (by omega) (by omega)
        exact vcore_right_forbids_short hvc hn.hstarY ht01 ht0d (rect_disp_to_vcore hn ht01 ht0d hs0) h2s.symm h1s.symm

private theorem a2a_short_AB_false {mX mY q dstar delta₀ r₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (has : a ≠ s₀) (hbs : b ≠ s₀)
    (ha : A2aBucketA X Y dstar delta₀ r₀ a)
    (hb : A2aBucketB X Y dstar delta₀ r₀ b) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases hb with ⟨tb, hXLb, hgtb, _, _, hb3b, hb4b⟩ | ⟨tb, hRb, h1b, h2b⟩
  · exact short_a2a_xlB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hbs hXLb hgtb hb3b hb4b
  · rcases hRb with hXRb | hYRb
    · by_cases hle : tb ≤ mY - 1 - dstar
      · exact short_forbids_onXR_le_mY hn ht01 ht0d hs0 hXRb hbs hle
      · have hmd : delta₀ + mY ≤ mX := by omega
        rcases ha with ⟨ta, hXLa, hlea⟩ | ⟨ta, hRa, _hr1, hr2⟩
        · have hBY := short_to_blocks1Y_of_le hn ht01 ht0d hs0 hmd
          exact short_blocks1Y_onXL_r0_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hBY has hXLa hlea hmd
        · rcases hRa with hYRa | ⟨hXRa, _⟩
          · exact short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYRa has (by omega)
          · exact short_forbids_onXR_le_mY hn ht01 ht0d hs0 hXRa has (by omega)
    · exact short_forbids_onYR_le_mX hn ht01 ht0d hs0 hYRb hbs (by omega)

private theorem rect_caseA2a_short_false {mX mY q dstar delta₀ r₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (has : a ≠ s₀) (hbs : b ≠ s₀) (hcs : c ≠ s₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hno_a : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ a t := fun t ht1 htd hd =>
    has (rect_short_disp_at_most_one hn ht1 htd ht01 ht0d hd hs0)
  have hno_b : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ b t := fun t ht1 htd hd =>
    hbs (rect_short_disp_at_most_one hn ht1 htd ht01 ht0d hd hs0)
  have hno_c : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t := fun t ht1 htd hd =>
    hcs (rect_short_disp_at_most_one hn ht1 htd ht01 ht0d hd hs0)
  have ha := classify_a2a_long hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ha_mem hno_a
  have hb := classify_a2a_long hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hb_mem hno_b
  have hc := classify_a2a_long hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hc_mem hno_c
  rcases ha with haA | haB | haC
  · rcases hb with hbA | hbB | hbC
    · exact a2a_short_2A_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hbs hab haA hbA
    · exact a2a_short_AB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hbs haA hbB
    · rcases hc with hcA | hcB | hcC
      · exact a2a_short_2A_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hcs hac haA hcA
      · exact a2a_short_AB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hcs haA hcB
      · exact a2a_short_2C_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hbs hcs hbc hbC hcC
  · rcases hb with hbA | hbB | hbC
    · exact a2a_short_AB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hbs has hbA haB
    · exact a2a_short_2B_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hbs hab haB hbB
    · rcases hc with hcA | hcB | hcC
      · exact a2a_short_AB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hcs has hcA haB
      · exact a2a_short_2B_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hcs hac haB hcB
      · exact a2a_short_2C_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hbs hcs hbc hbC hcC
  · rcases hb with hbA | hbB | hbC
    · rcases hc with hcA | hcB | hcC
      · exact a2a_short_2A_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hbs hcs hbc hbA hcA
      · exact a2a_short_AB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hbs hcs hbA hcB
      · exact a2a_short_2C_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hcs hac haC hcC
    · rcases hc with hcA | hcB | hcC
      · exact a2a_short_AB_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hcs hbs hcA hbB
      · exact a2a_short_2B_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 hbs hcs hbc hbB hcB
      · exact a2a_short_2C_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hcs hac haC hcC
    · exact a2a_short_2C_false hn hr0_pos hr0_lt hfm0 ht01 ht0d hs0 has hbs hab haC hbC

private def VcoreTwoClose {mY q : Nat} (Y : PWord mY q) (dstar : Nat)
    (a b : Fin q) (d : Nat) : Prop :=
  VcoreLeftTwoClose Y dstar a b d ∨ VcoreLeftTwoClose Y dstar b a d ∨
  VcoreRightTwoClose Y dstar a b d ∨ VcoreRightTwoClose Y dstar b a d

private theorem vcore_two_close_symm {mY q dstar d : Nat} {Y : PWord mY q} {a b : Fin q}
    (h : VcoreTwoClose Y dstar a b d) : VcoreTwoClose Y dstar b a d := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

private theorem vcore_two_close_to_any {mY q dstar d : Nat} {Y : PWord mY q} {a b : Fin q}
    (h : VcoreTwoClose Y dstar a b d) :
    VcoreLeftTwoClose Y dstar a b d ∨ VcoreRightTwoClose Y dstar a b d ∨
    VcoreLeftTwoClose Y dstar b a d ∨ VcoreRightTwoClose Y dstar b a d := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inr h4))

private theorem vcore_two_close_ends {mY q dstar d : Nat} {Y : PWord mY q} {a b : Fin q}
    (h : VcoreTwoClose Y dstar a b d) :
    ∃ hmY : 2 * dstar + 1 ≤ mY, ∃ hd1 : 1 ≤ d, ∃ hdd : d ≤ dstar,
      (Y ⟨dstar - d, by omega⟩ = .col a ∧ Y ⟨dstar + d, by omega⟩ = .col b) ∨
      (Y ⟨dstar - d, by omega⟩ = .col b ∧ Y ⟨dstar + d, by omega⟩ = .col a) := by
  rcases h with h1 | h2 | h3 | h4
  · exact ⟨h1.hmY, h1.hd_pos, h1.hd_le, Or.inr ⟨h1.hb, h1.ha⟩⟩
  · exact ⟨h2.hmY, h2.hd_pos, h2.hd_le, Or.inl ⟨h2.hb, h2.ha⟩⟩
  · exact ⟨h3.hmY, h3.hd_pos, h3.hd_le, Or.inl ⟨h3.ha, h3.hb⟩⟩
  · exact ⟨h4.hmY, h4.hd_pos, h4.hd_le, Or.inr ⟨h4.ha, h4.hb⟩⟩

private theorem vcore_ordered_3_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a b c : Fin q}
    (hab : VcoreTwoClose Y dstar a b d₁)
    (hbc : VcoreTwoClose Y dstar b c d₂)
    (hac : VcoreTwoClose Y dstar a c (d₁ + d₂))
    (hne_ab : a ≠ b) (hne_ac : a ≠ c) (hne_bc : b ≠ c) : False := by
  rcases vcore_two_close_ends hab with ⟨hmY, hd1p, _, hab_e⟩
  rcases vcore_two_close_ends hbc with ⟨_, hd2p, _, hbc_e⟩
  have hd12_le : d₁ + d₂ ≤ dstar := by
    rcases hac with h | h | h | h <;> exact h.hd_le
  have hmir_ac : ∀ (j : Nat) (_ : 1 ≤ j) (hjlt : j < d₁ + d₂),
      Y ⟨dstar + j, by omega⟩ = Y ⟨dstar - (d₁ + d₂ - j), by omega⟩ := by
    intro j hj1 hjlt
    rcases hac with h | h | h | h <;> exact h.hmir j hj1 hjlt
  have hm1 := hmir_ac d₁ hd1p (by omega)
  have hm2 := hmir_ac d₂ hd2p (by omega)
  have hidx1b : (⟨dstar - (d₁ + d₂ - d₁), by omega⟩ : Fin mY) =
      ⟨dstar - d₂, by omega⟩ := Fin.ext (by dsimp; omega)
  have hidx2b : (⟨dstar - (d₁ + d₂ - d₂), by omega⟩ : Fin mY) =
      ⟨dstar - d₁, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx1b] at hm1
  rw [hidx2b] at hm2
  rcases hab_e with ⟨h1L, h1R⟩ | ⟨h1L, h1R⟩ <;> rcases hbc_e with ⟨h2L, h2R⟩ | ⟨h2L, h2R⟩
  · rw [h1R, h2L] at hm1; rw [h2R, h1L] at hm2
    exact hne_ac (sym_col_inj_r (hm2.symm))
  · rw [h1R, h2L] at hm1
    exact hne_bc (sym_col_inj_r hm1)
  · rw [h1R, h2L] at hm1
    exact hne_ab (sym_col_inj_r hm1)
  · rw [h1R, h2L] at hm1
    exact hne_ac (sym_col_inj_r hm1)

private def A2aBucketA_lo {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧ dstar + delta₀ - t ≤ dstar) ∨
  (∃ t, OnR' X Y dstar delta₀ c t ∧ r₀ ≤ dstar + t ∧ dstar + t ≤ r₀ + dstar ∧ dstar + t + dstar < mY)

private theorem a2a_bucketA_split {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_lt : r₀ < mY - 1 - dstar)
    (hcA : A2aBucketA X Y dstar delta₀ r₀ c) :
    A2aBucketA_lo X Y dstar delta₀ r₀ c ∨ A2aBucketC X Y dstar delta₀ r₀ c := by
  have hmY := hn.hmY
  rcases hcA with ⟨t, hXL, hle⟩ | ⟨t, hR', hlo, hhi⟩
  · exact Or.inl (Or.inl ⟨t, hXL, hle⟩)
  · by_cases hlt : dstar + t + dstar < mY
    · exact Or.inl (Or.inr ⟨t, hR', hlo, hhi, hlt⟩)
    · exact Or.inr (Or.inr ⟨t, hR', by omega, by omega⟩)

private def A2aBucketB_lo {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧
    dstar < dstar + delta₀ - t ∧
    mX - 1 - dstar - delta₀ - r₀ ≤ dstar + delta₀ - t ∧
    dstar + delta₀ - t ≤ mX - 1 - delta₀ - r₀ ∧
    dstar + delta₀ - t + r₀ < mY ∧ dstar + delta₀ - t + delta₀ + r₀ < mX) ∨
  (∃ t, OnR X Y dstar delta₀ c t ∧ mX - 1 - dstar ≤ dstar + delta₀ + t ∧
    dstar + delta₀ + t < mX ∧ dstar + t < mY)

private def A2aBucketB_hi {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) : Prop :=
  ∃ t, OnXR X Y dstar delta₀ c t ∧ mX - 1 - dstar ≤ dstar + delta₀ + t ∧
    dstar + delta₀ + t < mX ∧ mY ≤ dstar + t

private theorem a2a_bucketB_split {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q} {c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hcB : A2aBucketB X Y dstar delta₀ r₀ c) :
    A2aBucketB_lo X Y dstar delta₀ r₀ c ∨ A2aBucketB_hi X Y dstar delta₀ c := by
  have hmY := hn.hmY
  rcases hcB with hXL | ⟨t, hR, hlo, hhi⟩
  · exact Or.inl (Or.inl hXL)
  · by_cases hm : dstar + t < mY
    · exact Or.inl (Or.inr ⟨t, hR, hlo, hhi, hm⟩)
    · rcases hR with hXR | hYR
      · exact Or.inr ⟨t, hXR, hlo, hhi, by omega⟩
      · exfalso; have := hYR.2.1; omega

private theorem a2a_xl_onR_vcore_of_lt {mX mY q dstar delta₀ r₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ha : OnXL X Y dstar delta₀ a ta)
    (ha_gt : dstar < dstar + delta₀ - ta)
    (ha_Ybd : dstar + delta₀ - ta + r₀ < mY)
    (hb : OnR X Y dstar delta₀ b tb)
    (hb_Ybd : dstar + tb < mY)
    (hR_pos : ∀ (j : Nat), 1 ≤ j → j ≤ dstar → (hYbd : dstar + tb + j < mY) →
      dstar + tb + j ≤ dstar + delta₀ - ta + r₀ →
      Y ⟨dstar + j, by have := hn.hmY; omega⟩ = Y ⟨dstar + tb + j, hYbd⟩)
    (hne : dstar + delta₀ - ta + r₀ ≠ dstar + tb)
    (hclose : (dstar + delta₀ - ta + r₀ < dstar + tb → dstar + tb - (dstar + delta₀ - ta + r₀) ≤ dstar) ∧
      (dstar + tb < dstar + delta₀ - ta + r₀ → dstar + delta₀ - ta + r₀ - (dstar + tb) ≤ dstar)) :
    (dstar + delta₀ - ta + r₀ < dstar + tb →
      VcoreRightTwoClose Y dstar a b (dstar + tb - (dstar + delta₀ - ta + r₀))) ∧
    (dstar + tb < dstar + delta₀ - ta + r₀ →
      VcoreRightTwoClose Y dstar b a (dstar + delta₀ - ta + r₀ - (dstar + tb))) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hta1 := ha.1; have hta2 := ha.2.1
  have hta_lt : ta < delta₀ := by omega
  have htb1 := onR_pos hb
  have htbY : tb ≤ mY - 1 - dstar := by omega
  have hXi1 : X ⟨dstar + delta₀ - ta, by omega⟩ = .col a := onXL_at hn ha
  have hYi1 : Y ⟨dstar + delta₀ - ta + r₀, ha_Ybd⟩ = .col a := by
    have h := hfm0.2 (dstar + delta₀ - ta) (by omega) (dstar + delta₀ - ta + r₀) ha_Ybd (by omega)
    rw [hXi1] at h; exact h.symm
  have hYj2 : Y ⟨dstar + tb, hb_Ybd⟩ = .col b := onR_at_Y hn hb htbY
  have hXL_shift : ∀ (k : Nat) (_ : k < dstar),
      X ⟨k + delta₀ - ta, by omega⟩ = Y ⟨k, by omega⟩ := by
    intro k hk
    rcases ha with ⟨_, _, hbX | hbCm⟩
    · have h1 := hbX.2.2.1 (k + delta₀ - ta) (by omega)
      have hidx : (⟨k + delta₀ - ta + ta, by omega⟩ : Fin mX) = ⟨k + delta₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hC := hn.hfc0.2 (k + delta₀) (by omega) k (by omega) (by omega)
      rw [hidx, hC] at h1
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact heq
      · exfalso; have hd := (hn.hstarX ⟨k + delta₀ - ta, by omega⟩).mp hs; dsimp at hd; omega
      · exfalso; have hd := (hn.hstarY ⟨k, by omega⟩).mp hs; dsimp at hd; omega
    · have h1 := hbCm.1 (k + delta₀ - ta) (by omega) k (by omega) (by omega)
      rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
      · exact heq
      · exfalso; have hd := (hn.hstarX ⟨k + delta₀ - ta, by omega⟩).mp hs; dsimp at hd; omega
      · exfalso; have hd := (hn.hstarY ⟨k, by omega⟩).mp hs; dsimp at hd; omega
  constructor
  · intro hlt
    let d := dstar + tb - (dstar + delta₀ - ta + r₀)
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hdd : d ≤ dstar := hclose.1 hlt
    refine ⟨hmY, hd1, hdd, ?_, ?_, ?_, ?_⟩
    · intro k hkd
      have h1 := onR_shift_neg_Y hn hb htbY (j := dstar - k) (by omega) (by omega)
      have hidx_k : (⟨dstar - (dstar - k), by omega⟩ : Fin mY) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx_k] at h1
      have h2 := hfm0.2 (k + d + delta₀ - ta) (by omega) (dstar + tb - (dstar - k)) (by omega) (by omega)
      rw [hXL_shift (k + d) (by omega)] at h2
      exact h1.symm.trans h2.symm
    · have h1 := onR_shift_neg_Y hn hb htbY (j := d) hd1 hdd
      have hidx : (⟨dstar + tb - d, by omega⟩ : Fin mY) = ⟨dstar + delta₀ - ta + r₀, ha_Ybd⟩ :=
        Fin.ext (by dsimp [d]; omega)
      rw [hidx, hYi1] at h1; exact h1.symm
    · have h1 := onXL_shift_pos hn ha hd1 hdd
      have h2 := hfm0.2 (dstar + delta₀ - ta + d) (by omega) (dstar + tb) hb_Ybd (by omega)
      rw [h1, hYj2] at h2; exact h2
    · intro j hj1 hjd
      have h1 := onXL_shift_pos hn ha hj1 (by omega)
      have h2 := hfm0.2 (dstar + delta₀ - ta + j) (by omega) (dstar + tb - (d - j)) (by omega) (by omega)
      have h3 := onR_shift_neg_Y hn hb htbY (j := d - j) (by omega) (by omega)
      exact h1.symm.trans (h2.trans h3)
  · intro hlt
    let d := dstar + delta₀ - ta + r₀ - (dstar + tb)
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hdd : d ≤ dstar := hclose.2 hlt
    refine ⟨hmY, hd1, hdd, ?_, ?_, ?_, ?_⟩
    · intro k hkd
      have h1 := hXL_shift k (by omega)
      have h2 := hfm0.2 (k + delta₀ - ta) (by omega) (dstar + tb - (dstar - (k + d))) (by omega) (by omega)
      have h3 := onR_shift_neg_Y hn hb htbY (j := dstar - (k + d)) (by omega) (by omega)
      have hidx_kd : (⟨dstar - (dstar - (k + d)), by omega⟩ : Fin mY) = ⟨k + d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx_kd] at h3
      exact h1.symm.trans (h2.trans h3)
    · have h1 := hXL_shift (dstar - d) (by omega)
      have h2 := hfm0.2 (dstar - d + delta₀ - ta) (by omega) (dstar + tb) hb_Ybd (by omega)
      rw [← h1, h2, hYj2]
    · have h1 := hR_pos d hd1 hdd (by omega) (by dsimp [d]; omega)
      have hidx : (⟨dstar + tb + d, by omega⟩ : Fin mY) = ⟨dstar + delta₀ - ta + r₀, ha_Ybd⟩ :=
        Fin.ext (by dsimp [d]; omega)
      rw [hidx, hYi1] at h1; exact h1
    · intro j hj1 hjd
      have h1 := hR_pos j hj1 (by omega) (by omega) (by omega)
      have h2 := hfm0.2 (dstar + delta₀ - ta - (d - j)) (by omega) (dstar + tb + j) (by omega) (by omega)
      have h3 := hXL_shift (dstar - (d - j)) (by omega)
      have hidx : (⟨dstar + delta₀ - ta - (d - j), by omega⟩ : Fin mX) =
          ⟨dstar - (d - j) + delta₀ - ta, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, h3] at h2
      exact h1.trans h2.symm

private def A2aCAt {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) (p : Nat) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧ dstar < dstar + delta₀ - t ∧
    mY - 1 - dstar - r₀ ≤ dstar + delta₀ - t ∧ dstar + delta₀ - t ≤ mY - 1 - r₀ ∧
    p = dstar + delta₀ - t + r₀) ∨
  (∃ t, OnR' X Y dstar delta₀ c t ∧ mY - 1 - dstar ≤ dstar + t ∧ dstar + t < mY ∧ p = dstar + t)

private theorem a2a_bucketC_to_at {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hcC : A2aBucketC X Y dstar delta₀ r₀ c) :
    ∃ p, A2aCAt X Y dstar delta₀ r₀ c p := by
  rcases hcC with ⟨t, hXL, h1, h2, h3⟩ | ⟨t, hR', h1, h2⟩
  · exact ⟨dstar + delta₀ - t + r₀, Or.inl ⟨t, hXL, h1, h2, h3, rfl⟩⟩
  · exact ⟨dstar + t, Or.inr ⟨t, hR', h1, h2, rfl⟩⟩

private theorem a2aC_at_Y {mX mY q dstar delta₀ r₀ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hc : A2aCAt X Y dstar delta₀ r₀ c p) :
    mY - 1 - dstar ≤ p ∧ p < mY ∧ ∀ hp : p < mY, Y ⟨p, hp⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  rcases hc with ⟨t, hXL, _, hlo, hhi, rfl⟩ | ⟨t, hR', hlo, hhi, rfl⟩
  · have := hXL.1; have := hXL.2.1; have := hn.hdelta_le
    refine ⟨by omega, by omega, fun hp => ?_⟩
    have h := hfm0.2 (dstar + delta₀ - t) (by omega) (dstar + delta₀ - t + r₀) hp (by omega)
    rw [onXL_at hn hXL] at h
    exact h.symm
  · refine ⟨hlo, hhi, fun hp => ?_⟩
    exact onR_at_Y hn (onR'_to_onR hR') (by omega)

private theorem a2aC_pair_vcore {mX mY q dstar delta₀ r₀ pa pb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ha : A2aCAt X Y dstar delta₀ r₀ a pa) (hb : A2aCAt X Y dstar delta₀ r₀ b pb)
    (hlt : pa < pb) :
    VcoreTwoClose Y dstar a b (pb - pa) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  rcases a2aC_at_Y hn hr0_pos hr0_lt hfm0 ha with ⟨hpa_lo, hpa_hi, _⟩
  rcases a2aC_at_Y hn hr0_pos hr0_lt hfm0 hb with ⟨hpb_lo, hpb_hi, _⟩
  rcases ha with ⟨ta, hXLa, hta_gt, hta_lo, hta_hi, rfl⟩ | ⟨ta, hR'a, hta_lo, hta_hi, rfl⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_gt, htb_lo, htb_hi, rfl⟩ | ⟨tb, hR'b, htb_lo, htb_hi, rfl⟩
  · have hta1 := hXLa.1; have htb1 := hXLb.1
    have hlt_t : tb < ta := by omega
    have hvc := onXL_two_close hn hXLb hXLa hlt_t (by omega)
    have hdeq : ta - tb = dstar + delta₀ - tb + r₀ - (dstar + delta₀ - ta + r₀) := by omega
    rw [← hdeq]; exact Or.inr (Or.inl hvc)
  · have hRb := onR'_to_onR hR'b
    have hta1 := hXLa.1; have hta2 := hXLa.2.1; have htb1 := onR_pos hRb
    have hvc := a2a_xl_onR_vcore_of_lt hn hfm0 hXLa hta_gt (by omega) hRb (by omega)
      (fun j hj1 hjd hYbd _ => (onR'_shift_pos_Y hn hR'b hj1 hjd hYbd).symm)
      (by omega) ⟨by omega, by omega⟩
    exact Or.inr (Or.inr (Or.inl (hvc.1 hlt)))
  · have hRa := onR'_to_onR hR'a
    have htb1 := hXLb.1; have htb2 := hXLb.2.1; have hta1 := onR_pos hRa
    have hvc := a2a_xl_onR_vcore_of_lt hn hfm0 hXLb htb_gt (by omega) hRa (by omega)
      (fun j hj1 hjd hYbd _ => (onR'_shift_pos_Y hn hR'a hj1 hjd hYbd).symm)
      (by omega) ⟨by omega, by omega⟩
    exact Or.inr (Or.inr (Or.inl (hvc.2 hlt)))
  · have hvc := cp_r_two_close hn hR'a hR'b (by omega) (by omega) (by omega) (by omega)
    have hdeq : tb - ta = dstar + tb - (dstar + ta) := by omega
    rw [← hdeq]; exact Or.inr (Or.inr (Or.inl hvc))

private theorem a2a_bucketC_vcore {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hab : a ≠ b)
    (haC : A2aBucketC X Y dstar delta₀ r₀ a) (hbC : A2aBucketC X Y dstar delta₀ r₀ b) :
    ∃ d, 1 ≤ d ∧ d ≤ dstar ∧
      (VcoreLeftTwoClose Y dstar a b d ∨ VcoreRightTwoClose Y dstar a b d ∨
       VcoreLeftTwoClose Y dstar b a d ∨ VcoreRightTwoClose Y dstar b a d) := by
  rcases a2a_bucketC_to_at haC with ⟨pa, hpa⟩
  rcases a2a_bucketC_to_at hbC with ⟨pb, hpb⟩
  rcases a2aC_at_Y hn hr0_pos hr0_lt hfm0 hpa with ⟨hpa1, hpa2, hYa⟩
  rcases a2aC_at_Y hn hr0_pos hr0_lt hfm0 hpb with ⟨hpb1, hpb2, hYb⟩
  have hne : pa ≠ pb := fun heq => by
    have hYa' := hYa (by have := hn.hmY; omega)
    have hYb' := hYb (by have := hn.hmY; omega)
    have hidx : (⟨pa, by have := hn.hmY; omega⟩ : Fin mY) = ⟨pb, by have := hn.hmY; omega⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [hidx, hYb'] at hYa'; exact hab (sym_col_inj_r hYa'.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨pb - pa, by omega, by omega, vcore_two_close_to_any (a2aC_pair_vcore hn hr0_pos hr0_lt hfm0 hpa hpb hlt)⟩
  · exact ⟨pa - pb, by omega, by omega,
      vcore_two_close_to_any (vcore_two_close_symm (a2aC_pair_vcore hn hr0_pos hr0_lt hfm0 hpb hpa hgt))⟩

private theorem vcore_3_sort_contra {mY q dstar : Nat} {Y : PWord mY q}
    {P : Fin q → Nat → Prop}
    (hp : ∀ {x y : Fin q} {px py : Nat}, P x px → P y py → px < py → VcoreTwoClose Y dstar x y (py - px))
    {a b c : Fin q} {pa pb pc : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hne_ab : pa ≠ pb) (hne_ac : pa ≠ pc) (hne_bc : pb ≠ pc)
    (hpa : P a pa) (hpb : P b pb) (hpc : P c pc) : False := by
  have ord : ∀ {x y z : Fin q} {px py pz : Nat}, x ≠ y → x ≠ z → y ≠ z →
      P x px → P y py → P z pz → px < py → py < pz → False := by
    intro x y z px py pz hxy hxz hyz hx hy hz h1 h2
    have h12 := hp hx hy h1
    have h23 := hp hy hz h2
    have h13 := hp hx hz (Nat.lt_trans h1 h2)
    have hsum : pz - px = (py - px) + (pz - py) := by omega
    rw [hsum] at h13
    exact vcore_ordered_3_contra h12 h23 h13 hxy hxz hyz
  rcases Nat.lt_or_gt_of_ne hne_ab with hab_lt | hba_lt <;>
  rcases Nat.lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
  · exact ord hab hac hbc hpa hpb hpc hab_lt hbc_lt
  · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
    · exact ord hac hab hbc.symm hpa hpc hpb hac_lt hcb_lt
    · exact ord hac.symm hbc.symm hab hpc hpa hpb hca_lt hab_lt
  · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
    · exact ord hab.symm hbc hac hpb hpa hpc hba_lt hac_lt
    · exact ord hbc hab.symm hac.symm hpb hpc hpa hbc_lt hca_lt
  · exact ord hbc.symm hac.symm hab.symm hpc hpb hpa hcb_lt hba_lt

private theorem a2a_ccc_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haC : A2aBucketC X Y dstar delta₀ r₀ a)
    (hbC : A2aBucketC X Y dstar delta₀ r₀ b)
    (hcC : A2aBucketC X Y dstar delta₀ r₀ c) : False := by
  have hmY := hn.hmY
  rcases a2a_bucketC_to_at haC with ⟨pa, hpa⟩
  rcases a2a_bucketC_to_at hbC with ⟨pb, hpb⟩
  rcases a2a_bucketC_to_at hcC with ⟨pc, hpc⟩
  rcases a2aC_at_Y hn hr0_pos hr0_lt hfm0 hpa with ⟨_, hpa2, hYa⟩
  rcases a2aC_at_Y hn hr0_pos hr0_lt hfm0 hpb with ⟨_, hpb2, hYb⟩
  rcases a2aC_at_Y hn hr0_pos hr0_lt hfm0 hpc with ⟨_, hpc2, hYc⟩
  exact vcore_3_sort_contra (a2aC_pair_vcore hn hr0_pos hr0_lt hfm0) hab hac hbc
    (fun heq => hab (sym_col_inj_r (by
      have hYa' := hYa hpa2; have hYb' := hYb hpb2
      have hidx : (⟨pa, by omega⟩ : Fin mY) = ⟨pb, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hYb'] at hYa'; exact hYa'.symm)))
    (fun heq => hac (sym_col_inj_r (by
      have hYa' := hYa hpa2; have hYc' := hYc hpc2
      have hidx : (⟨pa, by omega⟩ : Fin mY) = ⟨pc, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hYc'] at hYa'; exact hYa'.symm)))
    (fun heq => hbc (sym_col_inj_r (by
      have hYb' := hYb hpb2; have hYc' := hYc hpc2
      have hidx : (⟨pb, by omega⟩ : Fin mY) = ⟨pc, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hYc'] at hYb'; exact hYb'.symm)))
    hpa hpb hpc

private def A2aAAt {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) (p : Nat) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧ dstar + delta₀ - t ≤ dstar ∧ p = dstar + delta₀ - t) ∨
  (∃ t, OnR' X Y dstar delta₀ c t ∧ r₀ ≤ dstar + t ∧ dstar + t ≤ r₀ + dstar ∧
    dstar + t + dstar < mY ∧ p = dstar + t - r₀)

private theorem a2a_bucketA_lo_to_at {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hcA : A2aBucketA_lo X Y dstar delta₀ r₀ c) :
    ∃ p, A2aAAt X Y dstar delta₀ r₀ c p := by
  rcases hcA with ⟨t, hXL, hle⟩ | ⟨t, hR', hlo, hhi, hbd⟩
  · exact ⟨dstar + delta₀ - t, Or.inl ⟨t, hXL, hle, rfl⟩⟩
  · exact ⟨dstar + t - r₀, Or.inr ⟨t, hR', hlo, hhi, hbd, rfl⟩⟩

private theorem a2aA_at_X {mX mY q dstar delta₀ r₀ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hc : A2aAAt X Y dstar delta₀ r₀ c p) :
    p ≤ dstar ∧ ∀ hp : p < mX, X ⟨p, hp⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  rcases hc with ⟨t, hXL, hle, rfl⟩ | ⟨t, hR', hlo, hhi, hbd, rfl⟩
  · exact ⟨hle, fun _ => onXL_at hn hXL⟩
  · refine ⟨by omega, fun hp => ?_⟩
    have := onR_at_Y hn (onR'_to_onR hR') (by omega)
    have h := hfm0.2 (dstar + t - r₀) hp (dstar + t) (by omega) (by omega)
    rw [this] at h
    exact h

private theorem a2a_xlA_rA_vcore {mX mY q dstar delta₀ r₀ ta tb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ha : OnXL X Y dstar delta₀ a ta) (ha_le : dstar + delta₀ - ta ≤ dstar)
    (hb : OnR' X Y dstar delta₀ b tb) (hb_lo : r₀ ≤ dstar + tb) (hb_hi : dstar + tb ≤ r₀ + dstar)
    (hb_bd : dstar + tb + dstar < mY)
    (hne : dstar + delta₀ - ta ≠ dstar + tb - r₀) :
    (dstar + delta₀ - ta < dstar + tb - r₀ →
      VcoreLeftTwoClose Y dstar b a (dstar + tb - r₀ - (dstar + delta₀ - ta))) ∧
    (dstar + tb - r₀ < dstar + delta₀ - ta →
      VcoreLeftTwoClose Y dstar a b (dstar + delta₀ - ta - (dstar + tb - r₀))) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  have hta1 := ha.1; have hta2 := ha.2.1
  have hRb := onR'_to_onR hb
  have htb1 := onR_pos hRb
  have hXa : X ⟨dstar + delta₀ - ta, by omega⟩ = .col a := onXL_at hn ha
  have hYb : Y ⟨dstar + tb, by omega⟩ = .col b := onR_at_Y hn hRb (by omega)
  have hXb : X ⟨dstar + tb - r₀, by omega⟩ = .col b := by
    have h := hfm0.2 (dstar + tb - r₀) (by omega) (dstar + tb) (by omega) (by omega)
    rw [hYb] at h; exact h
  constructor
  · intro hlt
    let d := dstar + tb - r₀ - (dstar + delta₀ - ta)
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hdd : d ≤ dstar := by dsimp [d]; omega
    refine ⟨hmY, hd1, hdd, ?_, ?_, ?_, ?_⟩
    · have h1 := onR_shift_neg_Y hn hRb (by omega) hd1 hdd
      have h2 := hfm0.2 (dstar + delta₀ - ta) (by omega) (dstar + tb - d) (by omega) (by omega)
      rw [hXa] at h2; exact h1.symm.trans h2.symm
    · have h1 := onXL_shift_pos hn ha hd1 hdd
      have hidx : (⟨dstar + delta₀ - ta + d, by omega⟩ : Fin mX) = ⟨dstar + tb - r₀, by omega⟩ :=
        Fin.ext (by dsimp [d]; omega)
      rw [hidx, hXb] at h1; exact h1.symm
    · intro j hj1 hjd
      have h1 := onXL_shift_pos hn ha hj1 (by omega)
      have h2 := hfm0.2 (dstar + delta₀ - ta + j) (by omega) (dstar + tb - (d - j)) (by omega) (by omega)
      have h3 := onR_shift_neg_Y hn hRb (by omega) (j := d - j) (by omega) (by omega)
      exact h1.symm.trans (h2.trans h3)
    · intro j hdj hjd
      have h1 := onXL_shift_pos hn ha (by omega) hjd
      have h2 := hfm0.2 (dstar + delta₀ - ta + j) (by omega) (dstar + tb + (j - d)) (by omega) (by omega)
      have h3 := onR'_shift_pos_Y hn hb (j := j - d) (by omega) (by omega) (by omega)
      have hidx_r : (⟨dstar + (j - d), by omega⟩ : Fin mY) = ⟨dstar + j - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hidx_r]; exact h1.symm.trans (h2.trans h3)
  · intro hlt
    let d := dstar + delta₀ - ta - (dstar + tb - r₀)
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hdd : d ≤ dstar := by dsimp [d]; omega
    refine ⟨hmY, hd1, hdd, ?_, ?_, ?_, ?_⟩
    · have h1 := onXL_shift_neg hn ha hd1 hdd (by omega)
      have hidx : (⟨dstar + delta₀ - ta - d, by omega⟩ : Fin mX) = ⟨dstar + tb - r₀, by omega⟩ :=
        Fin.ext (by dsimp [d]; omega)
      rw [hidx, hXb] at h1; exact h1.symm
    · have h1 := onR'_shift_pos_Y hn hb hd1 hdd (by omega)
      have h2 := hfm0.2 (dstar + delta₀ - ta) (by omega) (dstar + tb + d) (by omega) (by omega)
      rw [hXa] at h2; exact h1.symm.trans h2.symm
    · intro j hj1 hjd
      have h1 := onR'_shift_pos_Y hn hb hj1 (by omega) (by omega)
      have h2 := hfm0.2 (dstar + delta₀ - ta - (d - j)) (by omega) (dstar + tb + j) (by omega) (by omega)
      have h3 := onXL_shift_neg hn ha (j := d - j) (by omega) (by omega) (by omega)
      exact h1.symm.trans (h2.symm.trans h3)
    · intro j hdj hjd
      have h1 := onR'_shift_pos_Y hn hb (by omega) hjd (by omega)
      have h2 := hfm0.2 (dstar + delta₀ - ta + (j - d)) (by omega) (dstar + tb + j) (by omega) (by omega)
      have h3 := onXL_shift_pos hn ha (j := j - d) (by omega) (by omega)
      have hidx_r : (⟨dstar + (j - d), by omega⟩ : Fin mY) = ⟨dstar + j - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hidx_r]; exact h1.symm.trans (h2.symm.trans h3)

private theorem a2aA_pair_vcore {mX mY q dstar delta₀ r₀ pa pb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ha : A2aAAt X Y dstar delta₀ r₀ a pa) (hb : A2aAAt X Y dstar delta₀ r₀ b pb)
    (hlt : pa < pb) :
    VcoreTwoClose Y dstar a b (pb - pa) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  rcases ha with ⟨ta, hXLa, hta_le, rfl⟩ | ⟨ta, hR'a, hta_lo, hta_hi, hta_bd, rfl⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_le, rfl⟩ | ⟨tb, hR'b, htb_lo, htb_hi, htb_bd, rfl⟩
  · have hta1 := hXLa.1; have htb1 := hXLb.1
    have hta2 := hXLa.2.1; have htb2 := hXLb.2.1
    have hvc := onXL_two_close hn hXLb hXLa (by omega) (by omega)
    have hdeq : ta - tb = dstar + delta₀ - tb - (dstar + delta₀ - ta) := by omega
    rw [← hdeq]; exact Or.inr (Or.inl hvc)
  · have hvc := a2a_xlA_rA_vcore hn hr0_pos hr0_lt hfm0 hXLa hta_le hR'b htb_lo htb_hi htb_bd (by omega)
    exact Or.inr (Or.inl (hvc.1 hlt))
  · have hvc := a2a_xlA_rA_vcore hn hr0_pos hr0_lt hfm0 hXLb htb_le hR'a hta_lo hta_hi hta_bd (by omega)
    exact Or.inr (Or.inl (hvc.2 hlt))
  · have hRa := onR'_to_onR hR'a; have hRb := onR'_to_onR hR'b
    have hta1 := onR_pos hRa; have htb1 := onR_pos hRb
    have hvc := cp_r_two_close hn hR'a hR'b (by omega) (by omega) (by omega) (by omega)
    have hdeq : tb - ta = dstar + tb - r₀ - (dstar + ta - r₀) := by omega
    rw [← hdeq]; exact Or.inr (Or.inr (Or.inl hvc))

private theorem a2a_bucketA_lo_vcore {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hab : a ≠ b)
    (haA : A2aBucketA_lo X Y dstar delta₀ r₀ a) (hbA : A2aBucketA_lo X Y dstar delta₀ r₀ b) :
    ∃ d, 1 ≤ d ∧ d ≤ dstar ∧
      (VcoreLeftTwoClose Y dstar a b d ∨ VcoreRightTwoClose Y dstar a b d ∨
       VcoreLeftTwoClose Y dstar b a d ∨ VcoreRightTwoClose Y dstar b a d) := by
  have hmX := hn.hmX
  rcases a2a_bucketA_lo_to_at haA with ⟨pa, hpa⟩
  rcases a2a_bucketA_lo_to_at hbA with ⟨pb, hpb⟩
  rcases a2aA_at_X hn hr0_pos hr0_lt hfm0 hpa with ⟨hpa1, hXa⟩
  rcases a2aA_at_X hn hr0_pos hr0_lt hfm0 hpb with ⟨hpb1, hXb⟩
  have hne : pa ≠ pb := fun heq => hab (sym_col_inj_r (by
    have hXa' := hXa (by omega); have hXb' := hXb (by omega)
    have hidx : (⟨pa, by omega⟩ : Fin mX) = ⟨pb, by omega⟩ := Fin.ext (by dsimp; exact heq)
    rw [hidx, hXb'] at hXa'; exact hXa'.symm))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨pb - pa, by omega, by omega, vcore_two_close_to_any (a2aA_pair_vcore hn hr0_pos hr0_lt hfm0 hpa hpb hlt)⟩
  · exact ⟨pa - pb, by omega, by omega,
      vcore_two_close_to_any (vcore_two_close_symm (a2aA_pair_vcore hn hr0_pos hr0_lt hfm0 hpb hpa hgt))⟩

private theorem a2a_aaa_lo_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haA : A2aBucketA_lo X Y dstar delta₀ r₀ a)
    (hbA : A2aBucketA_lo X Y dstar delta₀ r₀ b)
    (hcA : A2aBucketA_lo X Y dstar delta₀ r₀ c) : False := by
  have hmX := hn.hmX
  rcases a2a_bucketA_lo_to_at haA with ⟨pa, hpa⟩
  rcases a2a_bucketA_lo_to_at hbA with ⟨pb, hpb⟩
  rcases a2a_bucketA_lo_to_at hcA with ⟨pc, hpc⟩
  rcases a2aA_at_X hn hr0_pos hr0_lt hfm0 hpa with ⟨hpa1, hXa⟩
  rcases a2aA_at_X hn hr0_pos hr0_lt hfm0 hpb with ⟨hpb1, hXb⟩
  rcases a2aA_at_X hn hr0_pos hr0_lt hfm0 hpc with ⟨hpc1, hXc⟩
  exact vcore_3_sort_contra (a2aA_pair_vcore hn hr0_pos hr0_lt hfm0) hab hac hbc
    (fun heq => hab (sym_col_inj_r (by
      have hXa' := hXa (by omega); have hXb' := hXb (by omega)
      have hidx : (⟨pa, by omega⟩ : Fin mX) = ⟨pb, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hXb'] at hXa'; exact hXa'.symm)))
    (fun heq => hac (sym_col_inj_r (by
      have hXa' := hXa (by omega); have hXc' := hXc (by omega)
      have hidx : (⟨pa, by omega⟩ : Fin mX) = ⟨pc, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hXc'] at hXa'; exact hXa'.symm)))
    (fun heq => hbc (sym_col_inj_r (by
      have hXb' := hXb (by omega); have hXc' := hXc (by omega)
      have hidx : (⟨pb, by omega⟩ : Fin mX) = ⟨pc, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hXc'] at hXb'; exact hXb'.symm)))
    hpa hpb hpc

private def A2aBAt {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ r₀ : Nat) (c : Fin q) (p : Nat) : Prop :=
  (∃ t, OnXL X Y dstar delta₀ c t ∧ dstar < dstar + delta₀ - t ∧
    mX - 1 - dstar - delta₀ - r₀ ≤ dstar + delta₀ - t ∧
    dstar + delta₀ - t ≤ mX - 1 - delta₀ - r₀ ∧
    dstar + delta₀ - t + r₀ < mY ∧ dstar + delta₀ - t + delta₀ + r₀ < mX ∧
    p = dstar + delta₀ - t + delta₀ + r₀) ∨
  (∃ t, OnR X Y dstar delta₀ c t ∧ mX - 1 - dstar ≤ dstar + delta₀ + t ∧
    dstar + delta₀ + t < mX ∧ dstar + t < mY ∧ p = dstar + delta₀ + t)

private theorem a2a_bucketB_lo_to_at {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hcB : A2aBucketB_lo X Y dstar delta₀ r₀ c) :
    ∃ p, A2aBAt X Y dstar delta₀ r₀ c p := by
  rcases hcB with ⟨t, hXL, h1, h2, h3, h4, h5⟩ | ⟨t, hR, hlo, hhi, hm⟩
  · exact ⟨dstar + delta₀ - t + delta₀ + r₀, Or.inl ⟨t, hXL, h1, h2, h3, h4, h5, rfl⟩⟩
  · exact ⟨dstar + delta₀ + t, Or.inr ⟨t, hR, hlo, hhi, hm, rfl⟩⟩

private theorem a2aB_at_X {mX mY q dstar delta₀ r₀ p : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hc : A2aBAt X Y dstar delta₀ r₀ c p) :
    mX - 1 - dstar ≤ p ∧ p < mX ∧ ∀ hp : p < mX, X ⟨p, hp⟩ = .col c := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases hc with ⟨t, hXL, h1, h2, h3, h4, h5, rfl⟩ | ⟨t, hR, hlo, hhi, hm, rfl⟩
  · have := hXL.1; have := hXL.2.1
    refine ⟨by omega, h5, fun hp => ?_⟩
    have h0 := hfm0.2 (dstar + delta₀ - t) (by omega) (dstar + delta₀ - t + r₀) h4 (by omega)
    have hC := hn.hfc0.2 (dstar + delta₀ - t + delta₀ + r₀) hp (dstar + delta₀ - t + r₀) h4 (by omega)
    rw [onXL_at hn hXL] at h0
    exact hC.trans h0.symm
  · refine ⟨hlo, hhi, fun _ => onR_at_X hn hR (by omega)⟩

private theorem a2aB_lo_pair_vcore {mX mY q dstar delta₀ r₀ pa pb : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ha : A2aBAt X Y dstar delta₀ r₀ a pa) (hb : A2aBAt X Y dstar delta₀ r₀ b pb)
    (hlt : pa < pb) :
    VcoreTwoClose Y dstar a b (pb - pa) := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  rcases a2aB_at_X hn hfm0 ha with ⟨hpa_lo, hpa_hi, _⟩
  rcases a2aB_at_X hn hfm0 hb with ⟨hpb_lo, hpb_hi, _⟩
  have hR_pos_of_bd : ∀ {c' : Fin q} {t' lim : Nat}, OnR X Y dstar delta₀ c' t' →
      delta₀ + lim < mX →
      ∀ (j : Nat), 1 ≤ j → j ≤ dstar → (hYbd : dstar + t' + j < mY) →
      dstar + t' + j ≤ lim →
      Y ⟨dstar + j, by omega⟩ = Y ⟨dstar + t' + j, hYbd⟩ := by
    intro c' t' lim hR' hlim j hj1 hjd hYbd hle
    rcases hR' with hXR' | hYR'
    · have hXsh := onXR_shift_pos_Y hn hXR' hj1 hjd (by omega)
      have hC := hn.hfc0.2 (dstar + delta₀ + t' + j) (by omega) (dstar + t' + j) hYbd (by omega)
      exact hXsh.symm.trans hC
    · exact (onR'_shift_pos_Y hn (Or.inl hYR') hj1 hjd hYbd).symm
  rcases ha with ⟨ta, hXLa, hta_gt, hta1, hta2, htaY, htaX, rfl⟩ | ⟨ta, hRa, hta_lo, hta_hi, hta_hm, rfl⟩ <;>
  rcases hb with ⟨tb, hXLb, htb_gt, htb1, htb2, htbY, htbX, rfl⟩ | ⟨tb, hRb, htb_lo, htb_hi, htb_hm, rfl⟩
  · have hta1' := hXLa.1; have htb1' := hXLb.1
    have hvc := onXL_two_close hn hXLb hXLa (by omega) (by omega)
    have hdeq : ta - tb = dstar + delta₀ - tb + delta₀ + r₀ - (dstar + delta₀ - ta + delta₀ + r₀) := by omega
    rw [← hdeq]; exact Or.inr (Or.inl hvc)
  · have hta1' := hXLa.1; have hta2' := hXLa.2.1; have htb1' := onR_pos hRb
    have hvc := a2a_xl_onR_vcore_of_lt hn hfm0 hXLa hta_gt htaY hRb htb_hm
      (hR_pos_of_bd hRb (by omega)) (by omega) ⟨by omega, by omega⟩
    have hlt' : dstar + delta₀ - ta + r₀ < dstar + tb := by omega
    have hdeq : dstar + tb - (dstar + delta₀ - ta + r₀) =
        dstar + delta₀ + tb - (dstar + delta₀ - ta + delta₀ + r₀) := by omega
    rw [← hdeq]; exact Or.inr (Or.inr (Or.inl (hvc.1 hlt')))
  · have htb1' := hXLb.1; have htb2' := hXLb.2.1; have hta1' := onR_pos hRa
    have hvc := a2a_xl_onR_vcore_of_lt hn hfm0 hXLb htb_gt htbY hRa hta_hm
      (hR_pos_of_bd hRa (by omega)) (by omega) ⟨by omega, by omega⟩
    have hlt' : dstar + ta < dstar + delta₀ - tb + r₀ := by omega
    have hdeq : dstar + delta₀ - tb + r₀ - (dstar + ta) =
        dstar + delta₀ - tb + delta₀ + r₀ - (dstar + delta₀ + ta) := by omega
    rw [← hdeq]; exact Or.inr (Or.inr (Or.inl (hvc.2 hlt')))
  · have hta1' := onR_pos hRa; have htb1' := onR_pos hRb
    have hvc := onR_two_close_low hn hRa hRb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hdeq : tb - ta = dstar + delta₀ + tb - (dstar + delta₀ + ta) := by omega
    rw [← hdeq]; exact Or.inr (Or.inr (Or.inl hvc))

private theorem a2a_bucketB_lo_vcore {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hab : a ≠ b)
    (haB : A2aBucketB_lo X Y dstar delta₀ r₀ a) (hbB : A2aBucketB_lo X Y dstar delta₀ r₀ b) :
    ∃ d, 1 ≤ d ∧ d ≤ dstar ∧
      (VcoreLeftTwoClose Y dstar a b d ∨ VcoreRightTwoClose Y dstar a b d ∨
       VcoreLeftTwoClose Y dstar b a d ∨ VcoreRightTwoClose Y dstar b a d) := by
  have hmX := hn.hmX
  rcases a2a_bucketB_lo_to_at haB with ⟨pa, hpa⟩
  rcases a2a_bucketB_lo_to_at hbB with ⟨pb, hpb⟩
  rcases a2aB_at_X hn hfm0 hpa with ⟨_, hpa2, hXa⟩
  rcases a2aB_at_X hn hfm0 hpb with ⟨_, hpb2, hXb⟩
  have hne : pa ≠ pb := fun heq => hab (sym_col_inj_r (by
    have hXa' := hXa hpa2; have hXb' := hXb hpb2
    have hidx : (⟨pa, by omega⟩ : Fin mX) = ⟨pb, by omega⟩ := Fin.ext (by dsimp; exact heq)
    rw [hidx, hXb'] at hXa'; exact hXa'.symm))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨pb - pa, by omega, by omega, vcore_two_close_to_any (a2aB_lo_pair_vcore hn hr0_pos hr0_lt hfm0 hpa hpb hlt)⟩
  · exact ⟨pa - pb, by omega, by omega,
      vcore_two_close_to_any (vcore_two_close_symm (a2aB_lo_pair_vcore hn hr0_pos hr0_lt hfm0 hpb hpa hgt))⟩

private theorem a2a_bbb_lo_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haB : A2aBucketB_lo X Y dstar delta₀ r₀ a)
    (hbB : A2aBucketB_lo X Y dstar delta₀ r₀ b)
    (hcB : A2aBucketB_lo X Y dstar delta₀ r₀ c) : False := by
  have hmX := hn.hmX
  rcases a2a_bucketB_lo_to_at haB with ⟨pa, hpa⟩
  rcases a2a_bucketB_lo_to_at hbB with ⟨pb, hpb⟩
  rcases a2a_bucketB_lo_to_at hcB with ⟨pc, hpc⟩
  rcases a2aB_at_X hn hfm0 hpa with ⟨_, hpa2, hXa⟩
  rcases a2aB_at_X hn hfm0 hpb with ⟨_, hpb2, hXb⟩
  rcases a2aB_at_X hn hfm0 hpc with ⟨_, hpc2, hXc⟩
  exact vcore_3_sort_contra (a2aB_lo_pair_vcore hn hr0_pos hr0_lt hfm0) hab hac hbc
    (fun heq => hab (sym_col_inj_r (by
      have hXa' := hXa hpa2; have hXb' := hXb hpb2
      have hidx : (⟨pa, by omega⟩ : Fin mX) = ⟨pb, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hXb'] at hXa'; exact hXa'.symm)))
    (fun heq => hac (sym_col_inj_r (by
      have hXa' := hXa hpa2; have hXc' := hXc hpc2
      have hidx : (⟨pa, by omega⟩ : Fin mX) = ⟨pc, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hXc'] at hXa'; exact hXa'.symm)))
    (fun heq => hbc (sym_col_inj_r (by
      have hXb' := hXb hpb2; have hXc' := hXc hpc2
      have hidx : (⟨pb, by omega⟩ : Fin mX) = ⟨pc, by omega⟩ := Fin.ext (by dsimp; exact heq)
      rw [hidx, hXc'] at hXb'; exact hXb'.symm)))
    hpa hpb hpc

private theorem a2a_bucketB_hi_lo_to_C {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {b₁ b₂ : Fin q}
    (hb1 : A2aBucketB_lo X Y dstar delta₀ r₀ b₁)
    (hb2 : A2aBucketB_hi X Y dstar delta₀ b₂) :
    (∃ t₁ t₂, OnXR X Y dstar delta₀ b₁ t₁ ∧ OnXR X Y dstar delta₀ b₂ t₂ ∧
      mX - 1 - dstar ≤ dstar + delta₀ + t₁ ∧ dstar + delta₀ + t₁ < mX ∧
      mX - 1 - dstar ≤ dstar + delta₀ + t₂ ∧ dstar + delta₀ + t₂ < mX) ∨
    A2aBucketC X Y dstar delta₀ r₀ b₁ := by
  rcases hb2 with ⟨t₂, hXR2, hlo2, hhi2, hm2⟩
  rcases hb1 with ⟨t₁, hXL1, hgt1, h1a, h1b, hY1, hX1⟩ | ⟨t₁, hXR1 | hYR1, hlo1, hhi1, hm1⟩
  · exact Or.inr (Or.inl ⟨t₁, hXL1, hgt1, by omega, by omega⟩)
  · exact Or.inl ⟨t₁, t₂, hXR1, hXR2, hlo1, hhi1, hlo2, hhi2⟩
  · exact Or.inr (Or.inr ⟨t₁, Or.inl hYR1, by omega, hm1⟩)

private theorem a2a_bucketB_pair_vcore_or_C {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ b₁ b₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hne : b₁ ≠ b₂)
    (hb1 : A2aBucketB X Y dstar delta₀ r₀ b₁) (hb2 : A2aBucketB X Y dstar delta₀ r₀ b₂) :
    (∃ d, 1 ≤ d ∧ d ≤ dstar ∧
      (VcoreLeftTwoClose Y dstar b₁ b₂ d ∨ VcoreRightTwoClose Y dstar b₁ b₂ d ∨
       VcoreLeftTwoClose Y dstar b₂ b₁ d ∨ VcoreRightTwoClose Y dstar b₂ b₁ d)) ∨
    A2aBucketC X Y dstar delta₀ r₀ b₁ ∨ A2aBucketC X Y dstar delta₀ r₀ b₂ := by
  have hXR_pair : ∀ {x y : Fin q} {tx ty : Nat}, x ≠ y →
      OnXR X Y dstar delta₀ x tx → OnXR X Y dstar delta₀ y ty →
      mX - 1 - dstar ≤ dstar + delta₀ + tx → dstar + delta₀ + tx < mX →
      mX - 1 - dstar ≤ dstar + delta₀ + ty → dstar + delta₀ + ty < mX →
      ∃ d, 1 ≤ d ∧ d ≤ dstar ∧
        (VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d ∨
         VcoreLeftTwoClose Y dstar y x d ∨ VcoreRightTwoClose Y dstar y x d) := by
    intro x y tx ty hxy hXx hXy hxlo hxhi hylo hyhi
    have hne_t : tx ≠ ty := fun heq => by
      subst heq
      exact hxy (sym_col_inj_r ((onXR_at hn hXx).symm.trans (onXR_at hn hXy)))
    rcases Nat.lt_or_gt_of_ne hne_t with hlt | hgt
    · exact ⟨ty - tx, by omega, by omega, Or.inr (Or.inl (onXR_two_close hn hXx hXy hlt (by omega)))⟩
    · exact ⟨tx - ty, by omega, by omega, Or.inr (Or.inr (Or.inr (onXR_two_close hn hXy hXx hgt (by omega))))⟩
  rcases a2a_bucketB_split hn hb1 with h1lo | h1hi <;> rcases a2a_bucketB_split hn hb2 with h2lo | h2hi
  · exact Or.inl (a2a_bucketB_lo_vcore hn hr0_pos hr0_lt hfm0 hne h1lo h2lo)
  · rcases a2a_bucketB_hi_lo_to_C h1lo h2hi with ⟨t₁, t₂, hX1, hX2, h1a, h1b, h2a, h2b⟩ | hC1
    · exact Or.inl (hXR_pair hne hX1 hX2 h1a h1b h2a h2b)
    · exact Or.inr (Or.inl hC1)
  · rcases a2a_bucketB_hi_lo_to_C h2lo h1hi with ⟨t₂, t₁, hX2, hX1, h2a, h2b, h1a, h1b⟩ | hC2
    · exact Or.inl (hXR_pair hne hX1 hX2 h1a h1b h2a h2b)
    · exact Or.inr (Or.inr hC2)
  · rcases h1hi with ⟨t₁, hX1, h1a, h1b, _⟩
    rcases h2hi with ⟨t₂, hX2, h2a, h2b, _⟩
    exact Or.inl (hXR_pair hne hX1 hX2 h1a h1b h2a h2b)

private theorem vcore_44_any_contra {mY q dstar d₁ d₂ : Nat}
    {Y : PWord mY q} {a₁ b₁ a₂ b₂ : Fin q}
    (h1 : VcoreLeftTwoClose Y dstar a₁ b₁ d₁ ∨ VcoreRightTwoClose Y dstar a₁ b₁ d₁ ∨
          VcoreLeftTwoClose Y dstar b₁ a₁ d₁ ∨ VcoreRightTwoClose Y dstar b₁ a₁ d₁)
    (h2 : VcoreLeftTwoClose Y dstar a₂ b₂ d₂ ∨ VcoreRightTwoClose Y dstar a₂ b₂ d₂ ∨
          VcoreLeftTwoClose Y dstar b₂ a₂ d₂ ∨ VcoreRightTwoClose Y dstar b₂ a₂ d₂)
    (h11 : a₁ ≠ a₂) (h12 : a₁ ≠ b₂) (h21 : b₁ ≠ a₂) (h22 : b₁ ≠ b₂) : False := by
  have split1 : (VcoreLeftTwoClose Y dstar a₁ b₁ d₁ ∨ VcoreRightTwoClose Y dstar a₁ b₁ d₁) ∨
      (VcoreLeftTwoClose Y dstar b₁ a₁ d₁ ∨ VcoreRightTwoClose Y dstar b₁ a₁ d₁) := by
    rcases h1 with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have split2 : (VcoreLeftTwoClose Y dstar a₂ b₂ d₂ ∨ VcoreRightTwoClose Y dstar a₂ b₂ d₂) ∨
      (VcoreLeftTwoClose Y dstar b₂ a₂ d₂ ∨ VcoreRightTwoClose Y dstar b₂ a₂ d₂) := by
    rcases h2 with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases split1 with h1' | h1' <;> rcases split2 with h2' | h2'
  · exact vcore_22_any_contra h1' h2' h11 h12 h21 h22
  · exact vcore_22_any_contra h1' h2' h12 h11 h22 h21
  · exact vcore_22_any_contra h1' h2' h21 h22 h11 h12
  · exact vcore_22_any_contra h1' h2' h22 h21 h12 h11

private theorem a2a_aacc_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ c₁' c₂' : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (ha : a₁ ≠ a₂) (hc : c₁' ≠ c₂')
    (ha1c1 : a₁ ≠ c₁') (ha1c2 : a₁ ≠ c₂') (ha2c1 : a₂ ≠ c₁') (ha2c2 : a₂ ≠ c₂')
    (h1 : A2aBucketA_lo X Y dstar delta₀ r₀ a₁) (h2 : A2aBucketA_lo X Y dstar delta₀ r₀ a₂)
    (h3 : A2aBucketC X Y dstar delta₀ r₀ c₁') (h4 : A2aBucketC X Y dstar delta₀ r₀ c₂') : False := by
  rcases a2a_bucketA_lo_vcore hn hr0_pos hr0_lt hfm0 ha h1 h2 with ⟨d₁, _, _, hvc1⟩
  rcases a2a_bucketC_vcore hn hr0_pos hr0_lt hfm0 hc h3 h4 with ⟨d₂, _, _, hvc2⟩
  exact vcore_44_any_contra hvc1 hvc2 ha1c1 ha1c2 ha2c1 ha2c2

private theorem a2a_bbcc_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ b₁ b₂ c₁' c₂' : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hb : b₁ ≠ b₂) (hc : c₁' ≠ c₂')
    (hb1c1 : b₁ ≠ c₁') (hb1c2 : b₁ ≠ c₂') (hb2c1 : b₂ ≠ c₁') (hb2c2 : b₂ ≠ c₂')
    (h1 : A2aBucketB X Y dstar delta₀ r₀ b₁) (h2 : A2aBucketB X Y dstar delta₀ r₀ b₂)
    (h3 : A2aBucketC X Y dstar delta₀ r₀ c₁') (h4 : A2aBucketC X Y dstar delta₀ r₀ c₂') : False := by
  rcases a2a_bucketB_pair_vcore_or_C hn hr0_pos hr0_lt hfm0 hb h1 h2 with ⟨d₁, _, _, hvc1⟩ | hC1 | hC2
  · rcases a2a_bucketC_vcore hn hr0_pos hr0_lt hfm0 hc h3 h4 with ⟨d₂, _, _, hvc2⟩
    exact vcore_44_any_contra hvc1 hvc2 hb1c1 hb1c2 hb2c1 hb2c2
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 hb1c1 hb1c2 hc hC1 h3 h4
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 hb2c1 hb2c2 hc hC2 h3 h4

private theorem a2aB_shift_neg_X {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hb : A2aBucketB X Y dstar delta₀ r₀ b) :
    ∃ p, mX - 1 - dstar ≤ p ∧ ∃ hp_lt : p < mX, X ⟨p, hp_lt⟩ = .col b ∧
      ∀ (j : Nat) (_ : 1 ≤ j) (_ : j ≤ dstar) (hXbd : j ≤ p),
        X ⟨p - j, by omega⟩ = Y ⟨dstar - j, by have := hn.hmY; omega⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases hb with ⟨t, hXL, hgt, h1, h2, hYbd, hXbd⟩ | ⟨t, hR, hlo, hhi⟩
  · have ht1 := hXL.1; have ht2 := hXL.2.1
    refine ⟨dstar + delta₀ - t + delta₀ + r₀, by omega, hXbd, ?_, fun j hj1 hjd _ => ?_⟩
    · have h0 := hfm0.2 (dstar + delta₀ - t) (by omega) (dstar + delta₀ - t + r₀) hYbd (by omega)
      have hC := hn.hfc0.2 (dstar + delta₀ - t + delta₀ + r₀) hXbd (dstar + delta₀ - t + r₀) hYbd (by omega)
      rw [onXL_at hn hXL] at h0
      exact hC.trans h0.symm
    · have hXsh := onXL_shift_neg hn hXL hj1 hjd (by omega)
      have h0 := hfm0.2 (dstar + delta₀ - t - j) (by omega) (dstar + delta₀ - t + r₀ - j) (by omega) (by omega)
      have hC := hn.hfc0.2 (dstar + delta₀ - t + delta₀ + r₀ - j) (by omega)
        (dstar + delta₀ - t + r₀ - j) (by omega) (by omega)
      exact hC.trans (h0.symm.trans hXsh)
  · refine ⟨dstar + delta₀ + t, hlo, hhi, onR_at_X hn hR (by omega), fun j hj1 hjd _ => ?_⟩
    exact onR_shift_neg_X hn hR (by omega) hj1 hjd

private theorem a2a_1d_3pt_eq {mX q : Nat} {X : PWord mX q} {p₁ p₂ p₃ : Nat}
    (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hp3 : p₃ < mX)
    (h12 : ∀ (j : Nat), 1 ≤ j → j ≤ p₃ - p₁ →
      X ⟨p₁ - j, by omega⟩ = X ⟨p₂ - j, by omega⟩)
    (h23 : ∀ (j : Nat), 1 ≤ j → j ≤ p₃ - p₁ →
      X ⟨p₂ - j, by omega⟩ = X ⟨p₃ - j, by omega⟩)
    (hp1_bd : p₃ - p₁ ≤ p₁) :
    X ⟨p₁, by omega⟩ = X ⟨p₂, by omega⟩ := by
  let d₁ := p₂ - p₁
  let d₂ := p₃ - p₂
  have e1 := h23 d₂ (by dsimp [d₂]; omega) (by dsimp [d₂]; omega)
  have e2 := h12 d₂ (by dsimp [d₂]; omega) (by dsimp [d₂]; omega)
  have e3 := h23 (d₁ + d₂) (by dsimp [d₁, d₂]; omega) (by dsimp [d₁, d₂]; omega)
  have i1a : (⟨p₃ - d₂, by omega⟩ : Fin mX) = ⟨p₂, by omega⟩ := Fin.ext (by dsimp [d₂]; omega)
  have i3a : (⟨p₃ - (d₁ + d₂), by omega⟩ : Fin mX) = ⟨p₁, by omega⟩ := Fin.ext (by dsimp [d₁, d₂]; omega)
  have i3b : (⟨p₂ - (d₁ + d₂), by omega⟩ : Fin mX) = ⟨p₁ - d₂, by omega⟩ := Fin.ext (by dsimp [d₁, d₂]; omega)
  rw [i1a] at e1
  rw [i3a, i3b] at e3
  exact e3.symm.trans (e2.trans e1)

private theorem a2a_bbb_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haB : A2aBucketB X Y dstar delta₀ r₀ a)
    (hbB : A2aBucketB X Y dstar delta₀ r₀ b)
    (hcB : A2aBucketB X Y dstar delta₀ r₀ c) : False := by
  have hmX := hn.hmX; have hd1 := hn.hd1
  rcases a2aB_shift_neg_X hn hfm0 haB with ⟨pa, hpa1, hpa2, hXa, hsh_a⟩
  rcases a2aB_shift_neg_X hn hfm0 hbB with ⟨pb, hpb1, hpb2, hXb, hsh_b⟩
  rcases a2aB_shift_neg_X hn hfm0 hcB with ⟨pc, hpc1, hpc2, hXc, hsh_c⟩
  have hne_ab : pa ≠ pb := fun heq => hab (sym_col_inj_r (by
    have hidx : (⟨pa, hpa2⟩ : Fin mX) = ⟨pb, hpb2⟩ := Fin.ext heq
    have ha' := hXa; rw [hidx, hXb] at ha'; exact ha'.symm))
  have hne_ac : pa ≠ pc := fun heq => hac (sym_col_inj_r (by
    have hidx : (⟨pa, hpa2⟩ : Fin mX) = ⟨pc, hpc2⟩ := Fin.ext heq
    have ha' := hXa; rw [hidx, hXc] at ha'; exact ha'.symm))
  have hne_bc : pb ≠ pc := fun heq => hbc (sym_col_inj_r (by
    have hidx : (⟨pb, hpb2⟩ : Fin mX) = ⟨pc, hpc2⟩ := Fin.ext heq
    have hb' := hXb; rw [hidx, hXc] at hb'; exact hb'.symm))
  have kill_ord : ∀ {x y : Fin q} {p₁ p₂ p₃ : Nat}, x ≠ y →
      mX - 1 - dstar ≤ p₁ → ∀ (h1b : p₁ < mX), X ⟨p₁, h1b⟩ = .col x →
      (∀ (j : Nat), 1 ≤ j → j ≤ dstar → j ≤ p₁ → X ⟨p₁ - j, by omega⟩ = Y ⟨dstar - j, by have := hn.hmY; omega⟩) →
      mX - 1 - dstar ≤ p₂ → ∀ (h2b : p₂ < mX), X ⟨p₂, h2b⟩ = .col y →
      (∀ (j : Nat), 1 ≤ j → j ≤ dstar → j ≤ p₂ → X ⟨p₂ - j, by omega⟩ = Y ⟨dstar - j, by have := hn.hmY; omega⟩) →
      mX - 1 - dstar ≤ p₃ → ∀ (h3b : p₃ < mX),
      (∀ (j : Nat), 1 ≤ j → j ≤ dstar → j ≤ p₃ → X ⟨p₃ - j, by omega⟩ = Y ⟨dstar - j, by have := hn.hmY; omega⟩) →
      p₁ < p₂ → p₂ < p₃ → False := by
    intro x y p₁ p₂ p₃ hxy h1a h1b hX1 hs1 h2a h2b hX2 hs2 h3a h3b hs3 h12 h23
    have heq := a2a_1d_3pt_eq h12 h23 h3b
      (fun j hj1 hjd => (hs1 j hj1 (by omega) (by omega)).trans (hs2 j hj1 (by omega) (by omega)).symm)
      (fun j hj1 hjd => (hs2 j hj1 (by omega) (by omega)).trans (hs3 j hj1 (by omega) (by omega)).symm)
      (by omega)
    rw [hX1, hX2] at heq
    exact hxy (sym_col_inj_r heq)
  rcases Nat.lt_or_gt_of_ne hne_ab with hab_lt | hba_lt <;>
  rcases Nat.lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
  · exact kill_ord hab hpa1 hpa2 hXa hsh_a hpb1 hpb2 hXb hsh_b hpc1 hpc2 hsh_c hab_lt hbc_lt
  · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
    · exact kill_ord hac hpa1 hpa2 hXa hsh_a hpc1 hpc2 hXc hsh_c hpb1 hpb2 hsh_b hac_lt hcb_lt
    · exact kill_ord hac.symm hpc1 hpc2 hXc hsh_c hpa1 hpa2 hXa hsh_a hpb1 hpb2 hsh_b hca_lt hab_lt
  · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
    · exact kill_ord hab.symm hpb1 hpb2 hXb hsh_b hpa1 hpa2 hXa hsh_a hpc1 hpc2 hsh_c hba_lt hac_lt
    · exact kill_ord hbc hpb1 hpb2 hXb hsh_b hpc1 hpc2 hXc hsh_c hpa1 hpa2 hsh_a hbc_lt hca_lt
  · exact kill_ord hbc.symm hpc1 hpc2 hXc hsh_c hpb1 hpb2 hXb hsh_b hpa1 hpa2 hsh_a hcb_lt hba_lt

private structure AnchorY {mY q : Nat} (Y : PWord mY q) (dstar K : Nat)
    (w : Fin q) (ka : Nat) : Prop where
  hmY : 2 * dstar + 1 ≤ mY
  hc_pos : 1 ≤ K + ka
  hK_le : K ≤ dstar
  hka_le : ka ≤ dstar
  hbd : dstar + K + ka < mY
  hw : Y ⟨dstar + K + ka, hbd⟩ = .col w
  hneg : ∀ (u : Nat) (_hu1 : 1 ≤ u) (_huka : u ≤ ka),
    Y ⟨dstar + K + ka - u, by omega⟩ = Y ⟨dstar - u, by omega⟩
  hpos : ∀ (j : Nat) (_hj1 : 1 ≤ j) (_hjk : K + ka + j ≤ dstar),
    Y ⟨dstar + K + ka + j, by omega⟩ = Y ⟨dstar + j, by omega⟩

private theorem anchorY_of_bucketA {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ w : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hK_le : r₀ - dstar ≤ dstar)
    (hwA : A2aBucketA X Y dstar delta₀ r₀ w) :
    ∃ ka, AnchorY Y dstar (r₀ - dstar) w ka := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  rcases hwA with ⟨t, hXL, hle⟩ | ⟨t, hR', hlo, hhi⟩
  · have ht1 := hXL.1; have ht2 := hXL.2.1
    let ka := dstar + delta₀ - t
    refine ⟨ka, hmY, by dsimp [ka]; omega, hK_le, by dsimp [ka]; omega, by dsimp [ka]; omega, ?_, ?_, ?_⟩
    · have h0 := hfm0.2 ka (by dsimp [ka]; omega) (dstar + (r₀ - dstar) + ka) (by dsimp [ka]; omega)
        (by dsimp [ka]; omega)
      rw [onXL_at hn hXL] at h0; exact h0.symm
    · intro u hu1 huka
      have hXsh := onXL_shift_neg hn hXL hu1 (by dsimp [ka] at huka; omega) (by dsimp [ka] at huka; omega)
      have h0 := hfm0.2 (ka - u) (by dsimp [ka] at huka ⊢; omega) (dstar + (r₀ - dstar) + ka - u)
        (by dsimp [ka] at huka ⊢; omega) (by dsimp [ka] at huka ⊢; omega)
      exact h0.symm.trans hXsh
    · intro j hj1 hjk
      have hXsh := onXL_shift_pos hn hXL hj1 (by dsimp [ka] at hjk ⊢; omega)
      have h0 := hfm0.2 (ka + j) (by dsimp [ka] at hjk ⊢; omega) (dstar + (r₀ - dstar) + ka + j)
        (by dsimp [ka] at hjk ⊢; omega) (by dsimp [ka] at hjk ⊢; omega)
      exact h0.symm.trans hXsh
  · have hR := onR'_to_onR hR'; have ht1 := onR_pos hR
    let ka := dstar + t - r₀
    refine ⟨ka, hmY, by dsimp [ka]; omega, hK_le, by dsimp [ka]; omega, by dsimp [ka]; omega, ?_, ?_, ?_⟩
    · have hYat := onR_at_Y hn hR (by omega)
      have hidx : (⟨dstar + (r₀ - dstar) + ka, by dsimp [ka]; omega⟩ : Fin mY) =
          ⟨dstar + t, by omega⟩ := Fin.ext (by dsimp [ka]; omega)
      rw [hidx]; exact hYat
    · intro u hu1 huka
      have hYsh := onR_shift_neg_Y hn hR (by omega) hu1 (by dsimp [ka] at huka ⊢; omega)
      have hidx : (⟨dstar + (r₀ - dstar) + ka - u, by dsimp [ka] at huka ⊢; omega⟩ : Fin mY) =
          ⟨dstar + t - u, by dsimp [ka] at huka ⊢; omega⟩ := Fin.ext (by dsimp [ka]; omega)
      rw [hidx]; exact hYsh
    · intro j hj1 hjk
      have hYsh := onR'_shift_pos_Y hn hR' hj1 (by dsimp [ka] at hjk ⊢; omega)
        (by dsimp [ka] at hjk ⊢; omega)
      have hidx : (⟨dstar + (r₀ - dstar) + ka + j, by dsimp [ka] at hjk ⊢; omega⟩ : Fin mY) =
          ⟨dstar + t + j, by dsimp [ka] at hjk ⊢; omega⟩ := Fin.ext (by dsimp [ka]; omega)
      rw [hidx]; exact hYsh

private theorem anchorY_of_bucketB_lo {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ w : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hcase2 : ¬ r₀ ≤ mX - 1 - dstar - delta₀)
    (hK_le : mX - 1 - dstar - (dstar + delta₀) ≤ dstar)
    (hwB : A2aBucketB_lo X Y dstar delta₀ r₀ w) :
    ∃ kb, AnchorY Y dstar (mX - 1 - dstar - (dstar + delta₀)) w kb := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  let K := mX - 1 - dstar - (dstar + delta₀)
  rcases hwB with ⟨t, hXL, hgt, h1, h2, hYbd, hXbd⟩ | ⟨t, hR, hlo, hhi, hm⟩
  · have ht1 := hXL.1; have ht2 := hXL.2.1
    let kb := dstar + delta₀ - t + r₀ - (dstar + K)
    refine ⟨kb, hmY, by dsimp [kb, K]; omega, hK_le, by dsimp [kb, K]; omega, by dsimp [kb, K]; omega, ?_, ?_, ?_⟩
    · have h0 := hfm0.2 (dstar + delta₀ - t) (by omega) (dstar + K + kb) (by dsimp [kb, K]; omega)
        (by dsimp [kb, K]; omega)
      rw [onXL_at hn hXL] at h0; exact h0.symm
    · intro u hu1 hukb
      have hXsh := onXL_shift_neg hn hXL hu1 (by dsimp [kb, K] at hukb; omega) (by omega)
      have h0 := hfm0.2 (dstar + delta₀ - t - u) (by omega) (dstar + K + kb - u)
        (by dsimp [kb, K] at hukb ⊢; omega) (by dsimp [kb, K] at hukb ⊢; omega)
      exact h0.symm.trans hXsh
    · intro j hj1 hjk
      have hXsh := onXL_shift_pos hn hXL hj1 (by dsimp [kb, K] at hjk ⊢; omega)
      have h0 := hfm0.2 (dstar + delta₀ - t + j) (by omega) (dstar + K + kb + j)
        (by dsimp [kb, K] at hjk ⊢; omega) (by dsimp [kb, K] at hjk ⊢; omega)
      exact h0.symm.trans hXsh
  · have ht1 := onR_pos hR
    let kb := t - K
    refine ⟨kb, hmY, by dsimp [kb, K]; omega, hK_le, by dsimp [kb, K]; omega, by dsimp [kb, K]; omega, ?_, ?_, ?_⟩
    · have hYat := onR_at_Y hn hR (by omega)
      have hidx : (⟨dstar + K + kb, by dsimp [kb, K]; omega⟩ : Fin mY) = ⟨dstar + t, hm⟩ :=
        Fin.ext (by dsimp [kb, K]; omega)
      rw [hidx]; exact hYat
    · intro u hu1 hukb
      have hYsh := onR_shift_neg_Y hn hR (by omega) hu1 (by dsimp [kb, K] at hukb ⊢; omega)
      have hidx : (⟨dstar + K + kb - u, by dsimp [kb, K] at hukb ⊢; omega⟩ : Fin mY) =
          ⟨dstar + t - u, by dsimp [kb, K] at hukb ⊢; omega⟩ := Fin.ext (by dsimp [kb, K]; omega)
      rw [hidx]; exact hYsh
    · intro j hj1 hjk
      have hidx : (⟨dstar + K + kb + j, by dsimp [kb, K] at hjk ⊢; omega⟩ : Fin mY) =
          ⟨dstar + t + j, by dsimp [kb, K] at hjk ⊢; omega⟩ := Fin.ext (by dsimp [kb, K]; omega)
      rw [hidx]
      rcases hR with hXR | hYR
      · have hXsh := onXR_shift_pos_Y hn hXR hj1 (by dsimp [kb, K] at hjk ⊢; omega)
          (by dsimp [kb, K] at hjk ⊢; omega)
        have hC := hn.hfc0.2 (dstar + delta₀ + t + j) (by dsimp [kb, K] at hjk ⊢; omega)
          (dstar + t + j) (by dsimp [kb, K] at hjk ⊢; omega) (by omega)
        exact hC.symm.trans hXsh
      · exact onR'_shift_pos_Y hn (Or.inl hYR) hj1 (by dsimp [kb, K] at hjk ⊢; omega)
          (by dsimp [kb, K] at hjk ⊢; omega)

private theorem a2a_K_bounds {mX mY q dstar delta₀ r₀ d : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hvc : VcoreTwoClose Y dstar x y d) :
    let K := if r₀ ≤ mX - 1 - dstar - delta₀ then r₀ - dstar else mX - 1 - dstar - (dstar + delta₀)
    K ≤ d ∧
    ∀ (z : Fin q), (z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) →
      ∀ (r : Nat) (_ : 1 ≤ r) (hrK : r < K),
        Y ⟨dstar + r, by
          have := hn.hmY; have := hn.hmX; have := hn.hdelta_le
          by_cases hif : r₀ ≤ mX - 1 - dstar - delta₀ <;>
            simp only [K, hif, ↓reduceIte] at hrK <;> omega⟩ ≠ .col z := by
  intro K
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  have hReach := rect_caseA2a_reach2 hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1
  rcases vcore_two_close_ends hvc with ⟨_, hd1, hdd, hends⟩
  have hYd : Y ⟨dstar + d, by omega⟩ = .col y ∨ Y ⟨dstar + d, by omega⟩ = .col x := by
    rcases hends with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hslot_d : A2aSlot mX mY dstar delta₀ r₀ (.inr ⟨dstar + d, by omega⟩) := by
    apply hReach (.inr ⟨dstar + d, by omega⟩)
    apply hn.hreach (.inr ⟨dstar + d, by omega⟩)
    dsimp [pairAt]
    rcases hYd with h | h
    · rw [h]
      rcases hy_mem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h]
      rcases hx_mem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hKd : K ≤ d := by
    dsimp [A2aSlot] at hslot_d
    dsimp [K]
    by_cases hif : r₀ ≤ mX - 1 - dstar - delta₀ <;> simp only [hif, ↓reduceIte] <;>
    · rcases hslot_d with h | h | h | h <;> omega
  refine ⟨hKd, fun z hz r hr1 hrK heq => ?_⟩
  have hbd_r : dstar + r < mY := by
    by_cases hif : r₀ ≤ mX - 1 - dstar - delta₀ <;>
      simp only [K, hif, ↓reduceIte] at hrK <;> omega
  have hslot_r := hReach (.inr ⟨dstar + r, hbd_r⟩) (hn.hreach (.inr ⟨dstar + r, hbd_r⟩) (by
    dsimp [pairAt]; rw [heq]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))))
  dsimp [A2aSlot] at hslot_r
  dsimp [K] at hrK
  by_cases hif : r₀ ≤ mX - 1 - dstar - delta₀ <;> simp only [hif, ↓reduceIte] at hrK <;>
  · rcases hslot_r with h | h | h | h <;> omega

private theorem a2a_mod_add_mod_eq_d {a b d : Nat}
    (ha : a < d) (hb : b < d) (ha0 : a ≠ 0) (hm : (a + b) % d = 0) : a + b = d := by
  have hd1 : 1 ≤ d := by omega
  have hdiv := Nat.div_add_mod (a + b) d
  rw [hm, Nat.add_zero] at hdiv
  rcases Nat.lt_trichotomy ((a + b) / d) 1 with h0 | h1 | h2
  · have hz : (a + b) / d = 0 := Nat.lt_one_iff.mp h0
    rw [hz, Nat.mul_zero] at hdiv; omega
  · rw [h1, Nat.mul_one] at hdiv; exact hdiv.symm
  · have : d * ((a + b) / d) ≥ d * 2 := Nat.mul_le_mul_left d h2
    omega

private theorem a2a_neg_mul_mod {c d : Nat} (hd1 : 1 ≤ d) (hcd : c % d ≠ 0) :
    d - ((d - 1) * c) % d = c % d := by
  have hmul : (d - 1) * c + c = d * c := by
    calc (d - 1) * c + c = (d - 1) * c + 1 * c := by rw [Nat.one_mul]
    _ = (d - 1 + 1) * c := (Nat.add_mul (d - 1) 1 c).symm
    _ = d * c := congrArg (· * c) (Nat.sub_add_cancel hd1)
  have hm1 : ((d - 1) * c % d + c % d) % d = 0 := by
    rw [← Nat.add_mod, hmul, Nat.mul_mod_right]
  have hl1 := Nat.mod_lt ((d - 1) * c) hd1
  have hl2 := Nat.mod_lt c hd1
  have hne0 : (d - 1) * c % d ≠ 0 := by
    intro hz; rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hl2] at hm1; exact hcd hm1
  have hsum := a2a_mod_add_mod_eq_d hl1 hl2 hne0 hm1
  omega

private theorem vcore_r_hper_mod {mY q dstar d : Nat} {Y : PWord mY q} {x y : Fin q}
    (hvc : VcoreRightTwoClose Y dstar x y d) :
    ∀ (u : Nat) (_ : 1 ≤ u) (_ : u ≤ dstar),
      (u % d = 0 → Y ⟨dstar - u, by have := hvc.hmY; omega⟩ = Y ⟨dstar - d, by have := hvc.hmY; have := hvc.hd_le; omega⟩) ∧
      (u % d ≠ 0 → Y ⟨dstar - u, by have := hvc.hmY; omega⟩ = Y ⟨dstar - (u % d), by have := hvc.hmY; have := hvc.hd_pos; omega⟩) := by
  have hmY := hvc.hmY; have hd1 := hvc.hd_pos; have hdd := hvc.hd_le
  intro u
  refine Nat.strongRecOn (motive := fun u =>
      ∀ (_ : 1 ≤ u) (_ : u ≤ dstar),
        (u % d = 0 → Y ⟨dstar - u, by omega⟩ = Y ⟨dstar - d, by omega⟩) ∧
        (u % d ≠ 0 → Y ⟨dstar - u, by omega⟩ = Y ⟨dstar - (u % d), by omega⟩))
    u (fun u ih hu1 hud => ?_)
  by_cases hle : u ≤ d
  · by_cases heq : u = d
    · subst heq
      refine ⟨fun _ => rfl, fun hne => absurd (@Nat.mod_self u) hne⟩
    · have hlt : u < d := by omega
      refine ⟨fun hz => by rw [Nat.mod_eq_of_lt hlt] at hz; omega, fun _ => ?_⟩
      have hidx : (⟨dstar - u % d, by omega⟩ : Fin mY) = ⟨dstar - u, by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt])
      rw [hidx]
  · have hgt : d < u := by omega
    have hstep := hvc.hper (dstar - u) (by omega)
    have hidx : (⟨dstar - u + d, by omega⟩ : Fin mY) = ⟨dstar - (u - d), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hstep
    have ih' := ih (u - d) (by omega) (by omega) (by omega)
    have hmod : (u - d) % d = u % d := by
      have := Nat.add_mod_right (u - d) d
      have hu_eq : u - d + d = u := by omega
      rw [hu_eq] at this
      exact this.symm
    refine ⟨fun hz => ?_, fun hne => ?_⟩
    · rw [← hmod] at hz
      exact hstep.trans (ih'.1 hz)
    · rw [← hmod] at hne
      have h1 := ih'.2 hne
      have hidx2 : (⟨dstar - (u - d) % d, by omega⟩ : Fin mY) = ⟨dstar - u % d, by omega⟩ :=
        Fin.ext (by dsimp; rw [hmod])
      rw [hidx2] at h1
      exact hstep.trans h1

private theorem vcore_r_anchorY_contra {mY q dstar d K ka : Nat} {Y : PWord mY q} {x y w : Fin q}
    (hvc : VcoreRightTwoClose Y dstar x y d)
    (hanc : AnchorY Y dstar K w ka)
    (hxy : x ≠ y) (hwy : w ≠ y) (hKd : K ≤ d)
    (hno_y : ∀ (r : Nat) (_ : 1 ≤ r) (_ : r < K),
      Y ⟨dstar + r, by have := hvc.hmY; have := hanc.hbd; omega⟩ ≠ .col y) : False := by
  have hmY := hvc.hmY; have hd1 := hvc.hd_pos; have hdd := hvc.hd_le
  have hc1 := hanc.hc_pos; have hka := hanc.hka_le; have hbd := hanc.hbd
  let c := K + ka
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  let s : Nat → Nat := fun t => d - ((t * c) % d)
  have hs_bounds : ∀ t, 1 ≤ s t ∧ s t ≤ d := fun t => by
    have := Nat.mod_lt (t * c) hd1
    dsimp [s]; omega
  have hs_inv : ∀ t, Y ⟨dstar + s t, by have := (hs_bounds t).2; omega⟩ = .col y := by
    intro t
    induction t with
    | zero =>
      have hidx : (⟨dstar + s 0, by have := (hs_bounds 0).2; omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
        Fin.ext (by dsimp [s]; simp)
      rw [hidx]; exact hvc.hb
    | succ t ih =>
      have hsb := hs_bounds t
      by_cases hltK : s t < K
      · exact absurd ih (hno_y (s t) hsb.1 hltK)
      · have hgeK : K ≤ s t := by omega
        by_cases heqc : s t = c
        · exfalso
          have hidx : (⟨dstar + s t, by omega⟩ : Fin mY) = ⟨dstar + K + ka, hbd⟩ :=
            Fin.ext (by dsimp [c] at heqc ⊢; omega)
          rw [hidx, hanc.hw] at ih
          exact hwy (sym_col_inj_r ih)
        · by_cases hltc : c < s t
          · have hpos := hanc.hpos (s t - c) (by omega) (by dsimp [c] at hltc ⊢; omega)
            have hidx1 : (⟨dstar + K + ka + (s t - c), by omega⟩ : Fin mY) = ⟨dstar + s t, by omega⟩ :=
              Fin.ext (by dsimp [c]; omega)
            have ht_eq : s (t + 1) = s t - c := by
              dsimp [s]
              have hltm : (t * c) % d + c < d := by dsimp [s] at hltc; have := Nat.mod_lt (t * c) hd1; omega
              have hmul : (t + 1) * c = t * c + c := by rw [Nat.add_mul, Nat.one_mul]
              rw [hmul, Nat.add_mod, Nat.mod_eq_of_lt (by omega : c < d), Nat.mod_eq_of_lt hltm]
              omega
            have hidx2 : (⟨dstar + (s t - c), by omega⟩ : Fin mY) =
                ⟨dstar + s (t + 1), by have := (hs_bounds (t + 1)).2; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx1, hidx2] at hpos
            exact hpos.symm.trans ih
          · have hgt : s t < c := by omega
            let u := c - s t
            have hu1 : 1 ≤ u := by dsimp [u]; omega
            have huka : u ≤ ka := by dsimp [u, c]; omega
            have hneg := hanc.hneg u hu1 huka
            have hidx1 : (⟨dstar + K + ka - u, by omega⟩ : Fin mY) = ⟨dstar + s t, by omega⟩ :=
              Fin.ext (by dsimp [u, c]; omega)
            rw [hidx1] at hneg
            have hmod := vcore_r_hper_mod hvc u hu1 (by omega)
            by_cases hum : u % d = 0
            · exfalso
              have hEq := hneg.trans (hmod.1 hum)
              rw [ih, hvc.ha] at hEq
              exact hxy (sym_col_inj_r hEq.symm)
            · have hEq := hneg.trans (hmod.2 hum)
              have hmir := hvc.hmir (d - u % d) (by have := Nat.mod_lt u hd1; omega)
                (by have := Nat.mod_lt u hd1; omega)
              have hidxm : (⟨dstar - (d - (d - u % d)), by omega⟩ : Fin mY) =
                  ⟨dstar - u % d, by omega⟩ :=
                Fin.ext (by dsimp; have := Nat.mod_lt u hd1; omega)
              rw [hidxm] at hmir
              have hum_eq : ((t + 1) * c) % d = u % d := by
                have hs_mod : (t * c + s t) % d = 0 := by
                  dsimp [s]
                  have hml := Nat.mod_lt (t * c) hd1
                  have : (t * c + (d - t * c % d)) = (t * c / d) * d + d := by
                    have hda := Nat.div_add_mod (t * c) d
                    rw [Nat.mul_comm d (t * c / d)] at hda
                    omega
                  rw [this, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_self]
                have hmul : (t + 1) * c = (t * c + s t) + u := by
                  dsimp [u]; rw [Nat.add_mul, Nat.one_mul]; omega
                rw [hmul, Nat.add_mod, hs_mod, Nat.zero_add, Nat.mod_mod]
              have hs_next : s (t + 1) = d - u % d := by
                dsimp [s]; rw [hum_eq]
              have hidx2 : (⟨dstar + (d - u % d), by omega⟩ : Fin mY) =
                  ⟨dstar + s (t + 1), by have := (hs_bounds (t + 1)).2; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx2] at hmir
              exact hmir.trans (hEq.symm.trans ih)
  by_cases hcd : c % d = 0
  · by_cases hc_eq : c = d
    · have hidx : (⟨dstar + d, by omega⟩ : Fin mY) = ⟨dstar + K + ka, hbd⟩ :=
        Fin.ext (by dsimp only; dsimp [c] at hc_eq; omega)
      have := hvc.hb
      rw [hidx, hanc.hw] at this
      exact hwy (sym_col_inj_r this)
    · have hc_gt : d < c := by
        rcases Nat.lt_trichotomy c d with hlt | heq | hgt
        · rw [Nat.mod_eq_of_lt hlt] at hcd; omega
        · exact absurd heq hc_eq
        · exact hgt
      let u := c - d
      have hu1 : 1 ≤ u := by dsimp [u]; omega
      have huka : u ≤ ka := by dsimp [u, c]; omega
      have hneg := hanc.hneg u hu1 huka
      have hidx1 : (⟨dstar + K + ka - u, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
        Fin.ext (by dsimp [u, c]; omega)
      rw [hidx1, hvc.hb] at hneg
      have hum : u % d = 0 := by
        have := Nat.add_mod_right u d
        have hueq : u + d = c := by dsimp [u]; omega
        rw [hueq, hcd] at this; exact this.symm
      have hmod := (vcore_r_hper_mod hvc u hu1 (by omega)).1 hum
      rw [← hneg, hvc.ha] at hmod
      exact hxy (sym_col_inj_r hmod.symm)
  · have ih_last := hs_inv (d - 1)
    have hsd : s (d - 1) = c % d := by
      dsimp [s]
      exact a2a_neg_mul_mod hd1 hcd
    have hsb := hs_bounds (d - 1)
    by_cases hltK : s (d - 1) < K
    · exact absurd ih_last (hno_y (s (d - 1)) hsb.1 hltK)
    · have hgeK : K ≤ s (d - 1) := by omega
      by_cases hc_lt : c < d
      · have hidx : (⟨dstar + s (d - 1), by omega⟩ : Fin mY) = ⟨dstar + K + ka, hbd⟩ :=
          Fin.ext (by dsimp [c] at *; rw [hsd, Nat.mod_eq_of_lt hc_lt]; omega)
        rw [hidx, hanc.hw] at ih_last
        exact hwy (sym_col_inj_r ih_last)
      · have hc_gt : d < c := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc_lt) with hlt | heq
          · exact hlt
          · rw [heq, Nat.mod_self] at hcd; exact absurd rfl hcd
        let u := c - s (d - 1)
        have hu1 : 1 ≤ u := by
          dsimp [u]; rw [hsd]; have := Nat.mod_lt c hd1; omega
        have huka : u ≤ ka := by dsimp [u, c]; omega
        have hneg := hanc.hneg u hu1 huka
        have hidx1 : (⟨dstar + K + ka - u, by omega⟩ : Fin mY) = ⟨dstar + s (d - 1), by omega⟩ :=
          Fin.ext (by dsimp [u, c]; omega)
        rw [hidx1, ih_last] at hneg
        have hum : u % d = 0 := by
          dsimp [u]; rw [hsd]
          have hda := Nat.div_add_mod c d
          have hsub : c - c % d = d * (c / d) := by omega
          rw [hsub, Nat.mul_mod_right]
        have hmod := (vcore_r_hper_mod hvc u hu1 (by omega)).1 hum
        rw [← hneg, hvc.ha] at hmod
        exact hxy (sym_col_inj_r hmod.symm)

private theorem vcore_l_hstep_down {mY q dstar d : Nat} {Y : PWord mY q} {x y : Fin q}
    (hvc : VcoreLeftTwoClose Y dstar x y d) :
    ∀ (j : Nat) (_ : 1 ≤ j) (_ : j ≤ dstar),
      Y ⟨dstar + j, by have := hvc.hmY; omega⟩ =
      Y ⟨dstar + ((j - 1) % d + 1), by
        have := hvc.hmY; have := hvc.hd_pos; have := hvc.hd_le
        have := Nat.mod_lt (j - 1) hvc.hd_pos; omega⟩ := by
  have hmY := hvc.hmY; have hd1 := hvc.hd_pos; have hdd := hvc.hd_le
  intro j
  refine Nat.strongRecOn (motive := fun j =>
      ∀ (_ : 1 ≤ j) (_ : j ≤ dstar),
        Y ⟨dstar + j, by omega⟩ =
        Y ⟨dstar + ((j - 1) % d + 1), by have := Nat.mod_lt (j - 1) hd1; omega⟩)
    j (fun j ih hj1 hjd => ?_)
  by_cases hle : j ≤ d
  · have hmod : (j - 1) % d + 1 = j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hidx : (⟨dstar + ((j - 1) % d + 1), by have := Nat.mod_lt (j - 1) hd1; omega⟩ : Fin mY) =
        ⟨dstar + j, by omega⟩ := Fin.ext (by dsimp; rw [hmod])
    rw [hidx]
  · have hgt : d < j := by omega
    have hstep := hvc.hstep j hgt hjd
    have ih' := ih (j - d) (by omega) (by omega) (by omega)
    have hmod : (j - d - 1) % d = (j - 1) % d := by
      have := Nat.add_mod_right (j - d - 1) d
      have heq : j - d - 1 + d = j - 1 := by omega
      rw [heq] at this; exact this.symm
    have hidx : (⟨dstar + ((j - d - 1) % d + 1), by have := Nat.mod_lt (j - d - 1) hd1; omega⟩ : Fin mY) =
        ⟨dstar + ((j - 1) % d + 1), by have := Nat.mod_lt (j - 1) hd1; omega⟩ :=
      Fin.ext (by dsimp; rw [hmod])
    rw [hidx] at ih'
    have hidx0 : (⟨dstar + j - d, by omega⟩ : Fin mY) = ⟨dstar + (j - d), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx0] at hstep
    exact hstep.trans ih'

private theorem vcore_l_hstep_up {mY q dstar d : Nat} {Y : PWord mY q} {x y : Fin q}
    (hvc : VcoreLeftTwoClose Y dstar x y d)
    {s k : Nat} (hs1 : 1 ≤ s) (hsd : s ≤ d) (hbd : s + k * d ≤ dstar) :
    Y ⟨dstar + (s + k * d), by have := hvc.hmY; omega⟩ =
      Y ⟨dstar + s, by have := hvc.hmY; have := hvc.hd_le; omega⟩ := by
  have hmY := hvc.hmY; have hd1 := hvc.hd_pos; have hdd := hvc.hd_le
  have hd_eq := vcore_l_hstep_down hvc (s + k * d) (by omega) hbd
  have hmod : (s + k * d - 1) % d + 1 = s := by
    have heq : s + k * d - 1 = (s - 1) + d * k := by rw [Nat.mul_comm k d]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hidx : (⟨dstar + ((s + k * d - 1) % d + 1), by omega⟩ : Fin mY) = ⟨dstar + s, by omega⟩ :=
    Fin.ext (by dsimp; rw [hmod])
  rw [hidx] at hd_eq; exact hd_eq

private theorem vcore_l_anchorY_contra {mY q dstar d K ka : Nat} {Y : PWord mY q} {x y w : Fin q}
    (hvc : VcoreLeftTwoClose Y dstar x y d)
    (hanc : AnchorY Y dstar K w ka)
    (hxy : x ≠ y) (hwx : w ≠ x) (hKd : K ≤ d)
    (hno_x : ∀ (r : Nat) (_ : 1 ≤ r) (_ : r < K),
      Y ⟨dstar + r, by have := hvc.hmY; have := hanc.hbd; omega⟩ ≠ .col x)
    (hno_y : ∀ (r : Nat) (_ : 1 ≤ r) (_ : r < K),
      Y ⟨dstar + r, by have := hvc.hmY; have := hanc.hbd; omega⟩ ≠ .col y) : False := by
  have hmY := hvc.hmY; have hd1 := hvc.hd_pos; have hdd := hvc.hd_le
  have hc1 := hanc.hc_pos; have hka := hanc.hka_le; have hbd := hanc.hbd
  let c := K + ka
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  let sm : Nat → Nat := fun t => d - ((t * c) % d)
  let sp : Nat → Nat := fun t => (((t + 1) * c - 1) % d) + 1
  have hsm_bounds : ∀ t, 1 ≤ sm t ∧ sm t ≤ d := fun t => by
    have := Nat.mod_lt (t * c) hd1; dsimp [sm]; omega
  have hsp_bounds : ∀ t, 1 ≤ sp t ∧ sp t ≤ d := fun t => by
    have hmul : 1 ≤ (t + 1) * c := Nat.mul_pos (Nat.succ_pos t) hc1
    have := Nat.mod_lt ((t + 1) * c - 1) hd1; dsimp [sp]; omega
  let smax : Nat → Nat := fun s => s + ((dstar - s) / d) * d
  have hsmax_bounds : ∀ {s}, 1 ≤ s → s ≤ d → dstar - d < smax s ∧ smax s ≤ dstar := by
    intro s hs1 hsd
    dsimp [smax]
    have hda := Nat.div_add_mod (dstar - s) d
    have hml := Nat.mod_lt (dstar - s) hd1
    have hmc : (dstar - s) / d * d = dstar - s - (dstar - s) % d := by
      rw [Nat.mul_comm] at hda; omega
    omega
  have hstep_m : ∀ {t : Nat},
      Y ⟨dstar + sm t, by have := (hsm_bounds t).2; omega⟩ = .col x →
      c - d ≤ smax (sm t) →
      (c ≤ dstar → smax (sm t) ≠ c) →
      Y ⟨dstar + sm (t + 1), by have := (hsm_bounds (t + 1)).2; omega⟩ = .col x := by
    intro t ih hn_st hne_c
    have hsb := hsm_bounds t
    have hsm_bds := hsmax_bounds hsb.1 hsb.2
    have hx_eq : Y ⟨dstar + smax (sm t), by omega⟩ = .col x := by
      have hup := vcore_l_hstep_up hvc hsb.1 hsb.2 hsm_bds.2
      exact hup.trans ih
    by_cases hltK : sm t < K
    · exact absurd ih (hno_x (sm t) hsb.1 hltK)
    · have hgeK : K ≤ sm t := by omega
      have hsm_le_max : sm t ≤ smax (sm t) := by dsimp [smax]; omega
      by_cases hltc : c < smax (sm t)
      · have hpos := hanc.hpos (smax (sm t) - c) (by omega) (by dsimp [c] at hltc ⊢; omega)
        have hdn := vcore_l_hstep_down hvc (smax (sm t) - c) (by omega) (by omega)
        have hidx1 : (⟨dstar + K + ka + (smax (sm t) - c), by dsimp [c] at hltc ⊢; omega⟩ : Fin mY) =
            ⟨dstar + smax (sm t), by omega⟩ :=
          Fin.ext (by dsimp [c] at hltc ⊢; omega)
        rw [hidx1] at hpos
        have hmod_next : ((smax (sm t) - c - 1) % d) + 1 = sm (t + 1) := by
          have hda := Nat.div_add_mod (t * c) d
          have hmod_sm : (smax (sm t) + t * c) % d = 0 := by
            have heq : smax (sm t) + t * c = ((dstar - sm t) / d + t * c / d + 1) * d := by
              dsimp [smax, sm]
              have := Nat.mod_lt (t * c) hd1
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
              rw [Nat.mul_comm d (t * c / d)] at hda
              omega
            rw [heq, Nat.mul_mod_left]
          have hs_eq : (smax (sm t) - c) + (t + 1) * c = smax (sm t) + t * c := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hmod0 : ((smax (sm t) - c) + (t + 1) * c) % d = 0 := by
            rw [hs_eq]; exact hmod_sm
          have hmul_c : ((smax (sm t) - c) % d + ((t + 1) * c) % d) % d = 0 := by
            rw [← Nat.add_mod]; exact hmod0
          have hml1 := Nat.mod_lt (smax (sm t) - c) hd1
          have hml2 := Nat.mod_lt ((t + 1) * c) hd1
          by_cases hrem : (smax (sm t) - c) % d = 0
          · have htc0 : ((t + 1) * c) % d = 0 := by
              rw [hrem, Nat.zero_add, Nat.mod_eq_of_lt hml2] at hmul_c; exact hmul_c
            have hrem1 : (smax (sm t) - c - 1) % d = d - 1 := by
              have hdiv := Nat.div_add_mod (smax (sm t) - c) d
              rw [hrem, Nat.add_zero] at hdiv
              have hpos' : 1 ≤ smax (sm t) - c := by omega
              have hq1 : 1 ≤ (smax (sm t) - c) / d := by
                rcases Nat.eq_zero_or_pos ((smax (sm t) - c) / d) with hz | hp
                · rw [hz, Nat.mul_zero] at hdiv; omega
                · exact hp
              have heq2 : smax (sm t) - c - 1 = d * ((smax (sm t) - c) / d - 1) + (d - 1) := by
                have hsub := Nat.mul_sub_left_distrib d ((smax (sm t) - c) / d) 1
                rw [Nat.mul_one] at hsub
                have hge : d ≤ d * ((smax (sm t) - c) / d) := by
                  have := Nat.mul_le_mul_left d hq1; rw [Nat.mul_one] at this; exact this
                omega
              rw [heq2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            dsimp [sm]; rw [htc0, hrem1]; omega
          · have htc_nz : ((t + 1) * c) % d ≠ 0 := by
              intro hz; rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hml1] at hmul_c; exact hrem hmul_c
            have hsum_d := a2a_mod_add_mod_eq_d hml1 hml2 hrem hmul_c
            have hrem1 : (smax (sm t) - c - 1) % d + 1 = (smax (sm t) - c) % d := by
              have hdiv := Nat.div_add_mod (smax (sm t) - c) d
              have hsub : smax (sm t) - c - 1 = d * ((smax (sm t) - c) / d) + ((smax (sm t) - c) % d - 1) := by
                omega
              rw [hsub, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
            rw [hrem1]; dsimp [sm] at hsum_d ⊢; omega
        have hidx2 : (⟨dstar + ((smax (sm t) - c - 1) % d + 1), by
            have := Nat.mod_lt (smax (sm t) - c - 1) hd1; omega⟩ : Fin mY) =
            ⟨dstar + sm (t + 1), by have := (hsm_bounds (t + 1)).2; omega⟩ :=
          Fin.ext (by dsimp; rw [hmod_next])
        rw [hidx2] at hdn
        exact hdn.symm.trans (hpos.symm.trans hx_eq)
      · have hle_c : smax (sm t) ≤ c := by omega
        have hne_c' : smax (sm t) ≠ c := by
          intro heqc
          have hc_le : c ≤ dstar := by rw [← heqc]; exact hsm_bds.2
          exact hne_c hc_le heqc
        have hlt_c : smax (sm t) < c := by omega
        by_cases heq_d : c - smax (sm t) = d
        · exfalso
          have hneg := hanc.hneg d hd1 (by dsimp [c] at hgeK hle_c heq_d ⊢; omega)
          have hidx1 : (⟨dstar + K + ka - d, by omega⟩ : Fin mY) =
              ⟨dstar + smax (sm t), by omega⟩ :=
            Fin.ext (by dsimp [c] at heq_d ⊢; omega)
          rw [hidx1, hx_eq, hvc.hb] at hneg
          exact hxy (sym_col_inj_r hneg)
        · have hu_lt : c - smax (sm t) < d := by omega
          have hu1 : 1 ≤ c - smax (sm t) := by omega
          have huka : c - smax (sm t) ≤ ka := by dsimp [c] at hgeK hlt_c ⊢; omega
          have hneg := hanc.hneg (c - smax (sm t)) hu1 huka
          have hidx1 : (⟨dstar + K + ka - (c - smax (sm t)), by omega⟩ : Fin mY) =
              ⟨dstar + smax (sm t), by omega⟩ :=
            Fin.ext (by dsimp [c]; omega)
          rw [hidx1, hx_eq] at hneg
          have hmir := hvc.hmir (d - (c - smax (sm t))) (by omega) (by omega)
          have hidxm : (⟨dstar - (d - (d - (c - smax (sm t)))), by omega⟩ : Fin mY) =
              ⟨dstar - (c - smax (sm t)), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidxm] at hmir
          have hnext : d - (c - smax (sm t)) = sm (t + 1) := by
            have hda := Nat.div_add_mod (t * c) d
            have hmod_sm : (smax (sm t) + t * c) % d = 0 := by
              have heq : smax (sm t) + t * c = ((dstar - sm t) / d + t * c / d + 1) * d := by
                dsimp [smax, sm]
                have := Nat.mod_lt (t * c) hd1
                rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
                rw [Nat.mul_comm d (t * c / d)] at hda
                omega
              rw [heq, Nat.mul_mod_left]
            have hmul : (t + 1) * c = (smax (sm t) + t * c) + (c - smax (sm t)) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hmod_eq : ((t + 1) * c) % d = c - smax (sm t) := by
              rw [hmul, Nat.add_mod, hmod_sm, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu_lt]
            dsimp [sm]; rw [hmod_eq]
          have hidx2 : (⟨dstar + (d - (c - smax (sm t))), by omega⟩ : Fin mY) =
              ⟨dstar + sm (t + 1), by have := (hsm_bounds (t + 1)).2; omega⟩ :=
            Fin.ext (by dsimp; rw [hnext])
          rw [hidx2] at hmir
          exact hmir.trans hneg.symm
  have hsm0 : sm 0 = d := by dsimp [sm]; simp
  have hbase_m : Y ⟨dstar + sm 0, by have := (hsm_bounds 0).2; omega⟩ = .col x := by
    have hidx : (⟨dstar + sm 0, by have := (hsm_bounds 0).2; omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
      Fin.ext (by dsimp; rw [hsm0])
    rw [hidx]; exact hvc.ha
  by_cases hc_le : c ≤ dstar
  · have hno_stuck : ∀ t, c - d ≤ smax (sm t) := fun t => by
      have := (hsmax_bounds (hsm_bounds t).1 (hsm_bounds t).2).1
      omega
    have hrun : ∀ t, Y ⟨dstar + sm t, by have := (hsm_bounds t).2; omega⟩ = .col x := by
      intro t
      induction t with
      | zero => exact hbase_m
      | succ t ih =>
        apply hstep_m ih (hno_stuck t)
        intro _ heqc
        have hsb := hsm_bounds t
        have hup := vcore_l_hstep_up hvc hsb.1 hsb.2 (hsmax_bounds hsb.1 hsb.2).2
        have hidx1 : (⟨dstar + smax (sm t), by have := (hsmax_bounds hsb.1 hsb.2).2; omega⟩ : Fin mY) =
            ⟨dstar + K + ka, hbd⟩ := Fin.ext (by dsimp only; dsimp [c] at heqc; omega)
        rw [hidx1, hanc.hw, ih] at hup
        exact hwx (sym_col_inj_r hup)
    by_cases hcd : c % d = 0
    · have hc_k : c = d + (c / d - 1) * d := by
        have hda := Nat.div_add_mod c d
        rw [hcd, Nat.add_zero, Nat.mul_comm] at hda
        have hq1 : 1 ≤ c / d := by
          rcases Nat.eq_zero_or_pos (c / d) with hz | hp
          · rw [hz, Nat.zero_mul] at hda; omega
          · exact hp
        have hsub := Nat.mul_sub_right_distrib (c / d) 1 d
        rw [Nat.one_mul] at hsub
        have hge : d ≤ c / d * d := by
          have := Nat.mul_le_mul_right d hq1; rw [Nat.one_mul] at this; exact this
        omega
      have hup := vcore_l_hstep_up hvc (s := sm 0) (k := c / d - 1) (hsm_bounds 0).1 (hsm_bounds 0).2
        (by rw [hsm0, ← hc_k]; exact hc_le)
      have hidx1 : (⟨dstar + (sm 0 + (c / d - 1) * d), by omega⟩ : Fin mY) = ⟨dstar + K + ka, hbd⟩ :=
        Fin.ext (by dsimp [c]; rw [hsm0, ← hc_k]; omega)
      rw [hidx1, hanc.hw, hbase_m] at hup
      exact hwx (sym_col_inj_r hup)
    · have hsd : sm (d - 1) = c % d := by
        dsimp [sm]
        exact a2a_neg_mul_mod hd1 hcd
      have hc_k : c = sm (d - 1) + (c / d) * d := by
        have hda := Nat.div_add_mod c d
        rw [← hsd, Nat.mul_comm d (c / d)] at hda; omega
      have hup := vcore_l_hstep_up hvc (s := sm (d - 1)) (k := c / d)
        (hsm_bounds (d - 1)).1 (hsm_bounds (d - 1)).2 (by rw [← hc_k]; exact hc_le)
      have hidx1 : (⟨dstar + (sm (d - 1) + c / d * d), by omega⟩ : Fin mY) = ⟨dstar + K + ka, hbd⟩ :=
        Fin.ext (by dsimp [c]; rw [← hc_k]; omega)
      rw [hidx1, hanc.hw, hrun (d - 1)] at hup
      exact hwx (sym_col_inj_r hup)
  · have hc_gt : dstar < c := by omega
    by_cases hex : ∃ t : Nat, t ≤ d - 1 ∧ smax (sm t) < c - d
    · have hmin_t : ∃ t₁ : Nat, (t₁ ≤ d - 1 ∧ smax (sm t₁) < c - d) ∧
          ∀ t', t' ≤ d - 1 → smax (sm t') < c - d → t₁ ≤ t' := by
        have : ∀ n, (∃ t, t ≤ n ∧ t ≤ d - 1 ∧ smax (sm t) < c - d) →
            ∃ t₁, (t₁ ≤ d - 1 ∧ smax (sm t₁) < c - d) ∧
              ∀ t', t' ≤ d - 1 → smax (sm t') < c - d → t₁ ≤ t' := by
          intro n
          induction n with
          | zero =>
            rintro ⟨t, ht0, htd, hst⟩
            have hz : t = 0 := by omega
            subst hz
            exact ⟨0, ⟨htd, hst⟩, fun _ _ _ => Nat.zero_le _⟩
          | succ n ih =>
            rintro ⟨t, htn, htd, hst⟩
            by_cases hexn : ∃ t', t' ≤ n ∧ t' ≤ d - 1 ∧ smax (sm t') < c - d
            · exact ih hexn
            · have hteq : t = n + 1 := by
                rcases Nat.lt_or_eq_of_le htn with hlt | heq
                · exfalso; exact hexn ⟨t, by omega, htd, hst⟩
                · exact heq
              subst hteq
              refine ⟨n + 1, ⟨htd, hst⟩, fun t' ht'd ht'st => ?_⟩
              by_cases hlt' : t' ≤ n
              · exfalso; exact hexn ⟨t', hlt', ht'd, ht'st⟩
              · omega
        rcases hex with ⟨t, htd, hst⟩
        exact this (d - 1) ⟨t, htd, htd, hst⟩
      rcases hmin_t with ⟨t₁, ⟨ht1_le, hst1⟩, ht1_min⟩
      have hm_le : ∀ t, t ≤ t₁ → Y ⟨dstar + sm t, by have := (hsm_bounds t).2; omega⟩ = .col x := by
        intro t
        induction t with
        | zero => intro _; exact hbase_m
        | succ t ih =>
          intro htle
          have hn_st : c - d ≤ smax (sm t) :=
            Classical.byContradiction fun hlt' => by
              have := ht1_min t (by omega) (by omega)
              omega
          exact hstep_m (ih (by omega)) hn_st (fun h => absurd h (by omega))
      have hcd_bd : K ≤ c - d ∧ c - d ≤ ka := by
        have h1 := (hsmax_bounds (hsm_bounds t₁).1 (hsm_bounds t₁).2).1
        have hmt1 := hm_le t₁ (Nat.le_refl t₁)
        by_cases hltK : sm t₁ < K
        · exact absurd hmt1 (hno_x (sm t₁) (hsm_bounds t₁).1 hltK)
        · have : sm t₁ ≤ smax (sm t₁) := by dsimp [smax]; omega
          dsimp [c] at hst1 ⊢; omega
      have hbase_p : Y ⟨dstar + sp 0, by have := (hsp_bounds 0).2; omega⟩ = .col y := by
        have hneg := hanc.hneg d hd1 (by omega)
        have hdn := vcore_l_hstep_down hvc (c - d) (by omega) (by dsimp [c] at hcd_bd ⊢; omega)
        have hidx1 : (⟨dstar + K + ka - d, by omega⟩ : Fin mY) = ⟨dstar + (c - d), by omega⟩ :=
          Fin.ext (by dsimp [c]; omega)
        have hmod0 : ((c - d - 1) % d) + 1 = sp 0 := by
          dsimp [sp]
          have hsub : 1 * c - 1 = (c - d - 1) + d := by rw [Nat.one_mul]; omega
          rw [hsub, Nat.add_mod_right]
        have hidx2 : (⟨dstar + ((c - d - 1) % d + 1), by have := Nat.mod_lt (c - d - 1) hd1; omega⟩ : Fin mY) =
            ⟨dstar + sp 0, by have := (hsp_bounds 0).2; omega⟩ := Fin.ext (by dsimp; rw [hmod0])
        rw [hidx1, hvc.hb] at hneg
        rw [hidx2] at hdn
        exact hdn.symm.trans hneg
      have hp_le : ∀ t, t ≤ t₁ → Y ⟨dstar + sp t, by have := (hsp_bounds t).2; omega⟩ = .col y := by
        intro t
        induction t with
        | zero => intro _; exact hbase_p
        | succ t ih =>
          intro htle
          have iht := ih (by omega)
          have hspb := hsp_bounds t
          by_cases heqd : sp t = d
          · exfalso
            have hidx : (⟨dstar + sp t, by omega⟩ : Fin mY) = ⟨dstar + d, by omega⟩ :=
              Fin.ext (by dsimp; rw [heqd])
            rw [hidx, hvc.ha] at iht
            exact hxy (sym_col_inj_r iht)
          · have hlt_d : sp t < d := by omega
            by_cases hstuck_p : dstar < c - (d - sp t)
            · exfalso
              have hltK : d - sp t < K := by dsimp [c] at hstuck_p; omega
              have hsm_next : sm (t + 1) = d - sp t := by
                dsimp [sp] at heqd hspb
                have hl1 := Nat.mod_lt ((t + 1) * c - 1) hd1
                have hmul : 1 ≤ (t + 1) * c := Nat.mul_pos (Nat.succ_pos t) hc1
                have hnz : ((t + 1) * c) % d ≠ 0 := by
                  intro hz
                  have hrem : ((t + 1) * c - 1) % d = d - 1 := by
                    have hdiv := Nat.div_add_mod ((t + 1) * c) d
                    rw [hz, Nat.add_zero] at hdiv
                    have hq1 : 1 ≤ ((t + 1) * c) / d := by
                      rcases Nat.eq_zero_or_pos (((t + 1) * c) / d) with h0 | hp
                      · rw [h0, Nat.mul_zero] at hdiv; omega
                      · exact hp
                    have heq : (t + 1) * c - 1 = d * (((t + 1) * c) / d - 1) + (d - 1) := by
                      have hsub := Nat.mul_sub_left_distrib d (((t + 1) * c) / d) 1
                      rw [Nat.mul_one] at hsub
                      have hge : d ≤ d * (((t + 1) * c) / d) := by
                        have := Nat.mul_le_mul_left d hq1; rw [Nat.mul_one] at this; exact this
                      omega
                    rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                  have : sp t = d := by dsimp [sp]; rw [hrem]; omega
                  exact heqd this
                have hpos_mod : 1 ≤ ((t + 1) * c) % d := Nat.pos_of_ne_zero hnz
                have hml_mod := Nat.mod_lt ((t + 1) * c) hd1
                have hsp_eq : sp t = ((t + 1) * c) % d := by
                  have hdiv := Nat.div_add_mod ((t + 1) * c) d
                  have heq : (t + 1) * c - 1 = d * (((t + 1) * c) / d) + (((t + 1) * c) % d - 1) := by omega
                  dsimp [sp]; rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
                dsimp [sm]; rw [hsp_eq]
              have hm_eq := hm_le (t + 1) (by omega)
              have hsb' := hsm_bounds (t + 1)
              have hltK' : sm (t + 1) < K := by omega
              exact hno_x (sm (t + 1)) hsb'.1 hltK' hm_eq
            · have hle_ds : c - (d - sp t) ≤ dstar := by omega
              have hmir := hvc.hmir (sp t) hspb.1 hlt_d
              have hneg := hanc.hneg (d - sp t) (by omega) (by dsimp [c] at hcd_bd ⊢; omega)
              have hdn := vcore_l_hstep_down hvc (c - (d - sp t)) (by dsimp [c] at hcd_bd ⊢; omega) hle_ds
              have hidx1 : (⟨dstar + K + ka - (d - sp t), by omega⟩ : Fin mY) =
                  ⟨dstar + (c - (d - sp t)), by omega⟩ := Fin.ext (by dsimp [c]; omega)
              rw [hidx1] at hneg
              have hmod_next : ((c - (d - sp t) - 1) % d) + 1 = sp (t + 1) := by
                have hmul : 1 ≤ (t + 1) * c := Nat.mul_pos (Nat.succ_pos t) hc1
                have hmod_p : ((t + 1) * c) % d = sp t := by
                  have hdiv := Nat.div_add_mod ((t + 1) * c) d
                  by_cases hz : ((t + 1) * c) % d = 0
                  · have hq1 : 1 ≤ ((t + 1) * c) / d := by
                      rw [hz, Nat.add_zero] at hdiv
                      rcases Nat.eq_zero_or_pos (((t + 1) * c) / d) with h0 | hp
                      · rw [h0, Nat.mul_zero] at hdiv; omega
                      · exact hp
                    have heq2 : (t + 1) * c - 1 = d * (((t + 1) * c) / d - 1) + (d - 1) := by
                      have hsub := Nat.mul_sub_left_distrib d (((t + 1) * c) / d) 1
                      rw [Nat.mul_one] at hsub
                      have hge : d ≤ d * (((t + 1) * c) / d) := by
                        have := Nat.mul_le_mul_left d hq1; rw [Nat.mul_one] at this; exact this
                      omega
                    dsimp [sp] at hlt_d
                    rw [heq2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hlt_d
                    omega
                  · have hpos_mod : 1 ≤ ((t + 1) * c) % d := Nat.pos_of_ne_zero hz
                    have hml_mod := Nat.mod_lt ((t + 1) * c) hd1
                    have hlt_sub : ((t + 1) * c) % d - 1 < d := by omega
                    have heq : (t + 1) * c - 1 = d * (((t + 1) * c) / d) + (((t + 1) * c) % d - 1) := by omega
                    dsimp [sp]; rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt_sub]; omega
                have hdiv := Nat.div_add_mod ((t + 1) * c) d
                have heq1 : c - (d - sp t) - 1 + ((t + 1) * c / d + 1) * d = (t + 2) * c - 1 := by
                  have h1 := Nat.add_mul ((t + 1) * c / d) 1 d
                  have h2 := Nat.add_mul (t + 1) 1 c
                  have ht2 : t + 1 + 1 = t + 2 := rfl
                  rw [ht2] at h2
                  rw [Nat.one_mul] at h1 h2
                  rw [Nat.mul_comm d ((t + 1) * c / d)] at hdiv
                  dsimp [c] at hcd_bd hdiv hmod_p h1 h2 ⊢
                  omega
                have := Nat.add_mul_mod_self_right (c - (d - sp t) - 1) ((t + 1) * c / d + 1) d
                rw [heq1] at this
                dsimp [sp]; rw [← this]
              have hidx2 : (⟨dstar + ((c - (d - sp t) - 1) % d + 1), by
                  have := Nat.mod_lt (c - (d - sp t) - 1) hd1; omega⟩ : Fin mY) =
                  ⟨dstar + sp (t + 1), by have := (hsp_bounds (t + 1)).2; omega⟩ :=
                Fin.ext (by dsimp; rw [hmod_next])
              rw [hidx2] at hdn
              exact hdn.symm.trans (hneg.trans (hmir.symm.trans iht))
      have hp_t1 := hp_le t₁ (Nat.le_refl t₁)
      have hdiff_bd : 1 ≤ c - smax (sm t₁) - d ∧ c - smax (sm t₁) - d < K := by
        have := (hsmax_bounds (hsm_bounds t₁).1 (hsm_bounds t₁).2).1
        dsimp [c] at hst1 ⊢; omega
      have hsp_t1 : sp t₁ = c - smax (sm t₁) - d := by
        have hda := Nat.div_add_mod (t₁ * c) d
        have hmod_sm : (smax (sm t₁) + t₁ * c) % d = 0 := by
          have heq : smax (sm t₁) + t₁ * c = ((dstar - sm t₁) / d + t₁ * c / d + 1) * d := by
            dsimp [smax, sm]; have := Nat.mod_lt (t₁ * c) hd1
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            rw [Nat.mul_comm d (t₁ * c / d)] at hda; omega
          rw [heq, Nat.mul_mod_left]
        have heq1 : (t₁ + 1) * c - 1 = (smax (sm t₁) + t₁ * c + d) + (c - smax (sm t₁) - d - 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hmod_d0 : (smax (sm t₁) + t₁ * c + d) % d = 0 := by
          rw [Nat.add_mod, hmod_sm, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
        have hdiv_d := Nat.div_add_mod (smax (sm t₁) + t₁ * c + d) d
        rw [hmod_d0, Nat.add_zero] at hdiv_d
        have hmul_eq : (t₁ + 1) * c - 1 = (c - smax (sm t₁) - d - 1) + d * ((smax (sm t₁) + t₁ * c + d) / d) := by
          omega
        dsimp [sp]; rw [hmul_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
      exact hno_y (sp t₁) (hsp_bounds t₁).1 (by omega) hp_t1
    · have hno_stuck : ∀ t, t ≤ d - 1 → c - d ≤ smax (sm t) := fun t htd =>
        Classical.byContradiction fun hlt => hex ⟨t, htd, by omega⟩
      have hrun : ∀ t, t ≤ d - 1 → Y ⟨dstar + sm t, by have := (hsm_bounds t).2; omega⟩ = .col x := by
        intro t
        induction t with
        | zero => intro _; exact hbase_m
        | succ t ih =>
          intro htd
          exact hstep_m (ih (by omega)) (hno_stuck t (by omega)) (fun h => absurd h (by omega))
      by_cases hcd : c % d = 0
      · have h0 := hno_stuck 0 (Nat.zero_le _)
        have hsb := hsm_bounds 0
        have hsmax0 : smax (sm 0) ≤ dstar := (hsmax_bounds hsb.1 hsb.2).2
        have hdiv_sm : (smax (sm 0)) % d = 0 := by
          have hmul_eq : smax (sm 0) = ((dstar - d) / d + 1) * d := by
            dsimp [smax]; rw [hsm0, Nat.add_mul, Nat.one_mul]; omega
          rw [hmul_eq]; exact Nat.mul_mod_left _ d
        have hrem_eq : (c - smax (sm 0)) % d = 0 := by
          have hda1 := Nat.div_add_mod c d; rw [hcd, Nat.add_zero] at hda1
          have hda2 := Nat.div_add_mod (smax (sm 0)) d; rw [hdiv_sm, Nat.add_zero] at hda2
          have := Nat.mul_sub_left_distrib d (c / d) (smax (sm 0) / d)
          have hsub : c - smax (sm 0) = d * (c / d - smax (sm 0) / d) := by omega
          rw [hsub, Nat.mul_mod_right]
        have heq_d : c - smax (sm 0) = d := by
          have hgt0 : 0 < c - smax (sm 0) := by omega
          have hda := Nat.div_add_mod (c - smax (sm 0)) d
          rw [hrem_eq, Nat.add_zero] at hda
          have hq1 : 1 ≤ (c - smax (sm 0)) / d := by
            rcases Nat.eq_zero_or_pos ((c - smax (sm 0)) / d) with hz | hp
            · rw [hz, Nat.mul_zero] at hda; omega
            · exact hp
          have hle_d : c - smax (sm 0) ≤ d := by omega
          have : d * ((c - smax (sm 0)) / d) ≥ d * 1 := Nat.mul_le_mul_left d hq1
          omega
        have hx_smax := (vcore_l_hstep_up hvc hsb.1 hsb.2 hsmax0).trans hbase_m
        have hneg := hanc.hneg d hd1 (by
          by_cases hltK : sm 0 < K
          · exact absurd hbase_m (hno_x (sm 0) hsb.1 hltK)
          · have : sm 0 ≤ smax (sm 0) := by dsimp [smax]; omega
            dsimp [c] at heq_d ⊢; omega)
        have hidx1 : (⟨dstar + K + ka - d, by omega⟩ : Fin mY) =
            ⟨dstar + smax (sm 0), by omega⟩ := Fin.ext (by dsimp [c] at heq_d ⊢; omega)
        rw [hidx1, hx_smax, hvc.hb] at hneg
        exact hxy (sym_col_inj_r hneg)
      · have hsd : sm (d - 1) = c % d := by
          dsimp [sm]
          exact a2a_neg_mul_mod hd1 hcd
        have hst_last := hno_stuck (d - 1) (Nat.le_refl _)
        have hsb := hsm_bounds (d - 1)
        have hsmax_l := (hsmax_bounds hsb.1 hsb.2).2
        have hdiv_sm : (smax (sm (d - 1))) % d = c % d := by
          dsimp [smax]; rw [hsd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt c hd1)]
        have hrem_eq : (c - smax (sm (d - 1))) % d = 0 := by
          have hda1 := Nat.div_add_mod c d
          have hda2 := Nat.div_add_mod (smax (sm (d - 1))) d
          rw [hdiv_sm] at hda2
          have := Nat.mul_sub_left_distrib d (c / d) (smax (sm (d - 1)) / d)
          have hsub : c - smax (sm (d - 1)) = d * (c / d - smax (sm (d - 1)) / d) := by omega
          rw [hsub, Nat.mul_mod_right]
        have heq_d : c - smax (sm (d - 1)) = d := by
          have hgt0 : 0 < c - smax (sm (d - 1)) := by omega
          have hda := Nat.div_add_mod (c - smax (sm (d - 1))) d
          rw [hrem_eq, Nat.add_zero] at hda
          have hq1 : 1 ≤ (c - smax (sm (d - 1))) / d := by
            rcases Nat.eq_zero_or_pos ((c - smax (sm (d - 1))) / d) with hz | hp
            · rw [hz, Nat.mul_zero] at hda; omega
            · exact hp
          have : d * ((c - smax (sm (d - 1))) / d) ≥ d * 1 := Nat.mul_le_mul_left d hq1
          omega
        have hl_eq := hrun (d - 1) (Nat.le_refl _)
        have hx_smax := (vcore_l_hstep_up hvc hsb.1 hsb.2 hsmax_l).trans hl_eq
        have hneg := hanc.hneg d hd1 (by
          by_cases hltK : sm (d - 1) < K
          · exact absurd hl_eq (hno_x (sm (d - 1)) hsb.1 hltK)
          · have : sm (d - 1) ≤ smax (sm (d - 1)) := by dsimp [smax]; omega
            dsimp [c] at heq_d ⊢; omega)
        have hidx1 : (⟨dstar + K + ka - d, by omega⟩ : Fin mY) =
            ⟨dstar + smax (sm (d - 1)), by omega⟩ := Fin.ext (by dsimp [c] at heq_d ⊢; omega)
        rw [hidx1, hx_smax, hvc.hb] at hneg
        exact hxy (sym_col_inj_r hneg)

private theorem a2a_vcore_anchorY_false {mX mY q dstar delta₀ r₀ d K ka : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y w : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hx_mem : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃)
    (hy_mem : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y)
    (hvc : VcoreTwoClose Y dstar x y d)
    (hKe : K = if r₀ ≤ mX - 1 - dstar - delta₀ then r₀ - dstar else mX - 1 - dstar - (dstar + delta₀))
    (hanc : AnchorY Y dstar K w ka)
    (hwx : w ≠ x) (hwy : w ≠ y) : False := by
  subst hKe
  have ⟨hKd, hno⟩ := a2a_K_bounds hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hx_mem hy_mem hvc
  rcases hvc with hL | hL | hR | hR
  · exact vcore_l_anchorY_contra hL hanc hxy hwx hKd (hno x hx_mem) (hno y hy_mem)
  · exact vcore_l_anchorY_contra hL hanc hxy.symm hwy hKd (hno y hy_mem) (hno x hx_mem)
  · exact vcore_r_anchorY_contra hR hanc hxy hwy hKd (hno y hy_mem)
  · exact vcore_r_anchorY_contra hR hanc hxy.symm hwx hKd (hno x hx_mem)

private theorem a2a_aa_lo_case1_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hcase1 : r₀ ≤ mX - 1 - dstar - delta₀)
    (ha1_mem : a₁ = c₀ ∨ a₁ = c₁ ∨ a₁ = c₂ ∨ a₁ = c₃)
    (ha2_mem : a₂ = c₀ ∨ a₂ = c₁ ∨ a₂ = c₂ ∨ a₂ = c₃)
    (hne : a₁ ≠ a₂)
    (h1 : A2aBucketA_lo X Y dstar delta₀ r₀ a₁) (h2 : A2aBucketA_lo X Y dstar delta₀ r₀ a₂) : False := by
  have hmX := hn.hmX
  have ha1A : A2aBucketA X Y dstar delta₀ r₀ a₁ := by
    rcases h1 with ⟨t, hXL, hle⟩ | ⟨t, hR', hlo, hhi, _⟩
    · exact Or.inl ⟨t, hXL, hle⟩
    · exact Or.inr ⟨t, hR', hlo, hhi⟩
  have ha2A : A2aBucketA X Y dstar delta₀ r₀ a₂ := by
    rcases h2 with ⟨t, hXL, hle⟩ | ⟨t, hR', hlo, hhi, _⟩
    · exact Or.inl ⟨t, hXL, hle⟩
    · exact Or.inr ⟨t, hR', hlo, hhi⟩
  rcases a2a_bucketA_lo_vcore hn hr0_pos hr0_lt hfm0 hne h1 h2 with ⟨d, _, _, hvc_any⟩
  have hvc : VcoreTwoClose Y dstar a₁ a₂ d := by
    rcases hvc_any with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have ⟨hKd, hno⟩ := a2a_K_bounds hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ha1_mem ha2_mem hvc
  simp only [hcase1, ↓reduceIte] at hKd hno
  have hdd : d ≤ dstar := by rcases hvc with h | h | h | h <;> exact h.hd_le
  have hK_le : r₀ - dstar ≤ dstar := by omega
  rcases anchorY_of_bucketA hn hr0_pos hr0_lt hfm0 hK_le ha1A with ⟨ka1, hanc1⟩
  rcases anchorY_of_bucketA hn hr0_pos hr0_lt hfm0 hK_le ha2A with ⟨ka2, hanc2⟩
  rcases hvc with hL | hL | hR | hR
  · exact vcore_l_anchorY_contra hL hanc2 hne hne.symm hKd (hno a₁ ha1_mem) (hno a₂ ha2_mem)
  · exact vcore_l_anchorY_contra hL hanc1 hne.symm hne hKd (hno a₂ ha2_mem) (hno a₁ ha1_mem)
  · exact vcore_r_anchorY_contra hR hanc1 hne hne hKd (hno a₂ ha2_mem)
  · exact vcore_r_anchorY_contra hR hanc2 hne.symm hne.symm hKd (hno a₁ ha1_mem)

private theorem a2a_bb_lo_case2_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ b₁ b₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hcase2 : ¬ r₀ ≤ mX - 1 - dstar - delta₀)
    (hb1_mem : b₁ = c₀ ∨ b₁ = c₁ ∨ b₁ = c₂ ∨ b₁ = c₃)
    (hb2_mem : b₂ = c₀ ∨ b₂ = c₁ ∨ b₂ = c₂ ∨ b₂ = c₃)
    (hne : b₁ ≠ b₂)
    (h1 : A2aBucketB X Y dstar delta₀ r₀ b₁) (h2 : A2aBucketB X Y dstar delta₀ r₀ b₂) : False := by
  have hmY := hn.hmY
  have hno_hi : ∀ {c : Fin q}, ¬ A2aBucketB_hi X Y dstar delta₀ c := by
    intro c ⟨t, hXR, hlo, hhi, hm⟩
    have := hXR.2.1
    omega
  have h1lo : A2aBucketB_lo X Y dstar delta₀ r₀ b₁ := by
    rcases a2a_bucketB_split hn h1 with hlo | hhi
    · exact hlo
    · exact absurd hhi hno_hi
  have h2lo : A2aBucketB_lo X Y dstar delta₀ r₀ b₂ := by
    rcases a2a_bucketB_split hn h2 with hlo | hhi
    · exact hlo
    · exact absurd hhi hno_hi
  rcases a2a_bucketB_lo_vcore hn hr0_pos hr0_lt hfm0 hne h1lo h2lo with ⟨d, _, _, hvc_any⟩
  have hvc : VcoreTwoClose Y dstar b₁ b₂ d := by
    rcases hvc_any with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have ⟨hKd, hno⟩ := a2a_K_bounds hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hb1_mem hb2_mem hvc
  simp only [hcase2, ↓reduceIte] at hKd hno
  have hdd : d ≤ dstar := by rcases hvc with h | h | h | h <;> exact h.hd_le
  have hK_le : mX - 1 - dstar - (dstar + delta₀) ≤ dstar := by omega
  rcases anchorY_of_bucketB_lo hn hr0_pos hr0_lt hfm0 hcase2 hK_le h1lo with ⟨kb1, hanc1⟩
  rcases anchorY_of_bucketB_lo hn hr0_pos hr0_lt hfm0 hcase2 hK_le h2lo with ⟨kb2, hanc2⟩
  rcases hvc with hL | hL | hR | hR
  · exact vcore_l_anchorY_contra hL hanc2 hne hne.symm hKd (hno b₁ hb1_mem) (hno b₂ hb2_mem)
  · exact vcore_l_anchorY_contra hL hanc1 hne.symm hne hKd (hno b₂ hb2_mem) (hno b₁ hb1_mem)
  · exact vcore_r_anchorY_contra hR hanc1 hne hne hKd (hno b₂ hb2_mem)
  · exact vcore_r_anchorY_contra hR hanc2 hne.symm hne.symm hKd (hno b₁ hb1_mem)

private theorem a2a_kill_vcore_with_A {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y a : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hx : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) (hy : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hcase1 : r₀ ≤ mX - 1 - dstar - delta₀)
    (hvc_ex : ∃ d, 1 ≤ d ∧ d ≤ dstar ∧ (VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d ∨
      VcoreLeftTwoClose Y dstar y x d ∨ VcoreRightTwoClose Y dstar y x d))
    (hAa : A2aBucketA_lo X Y dstar delta₀ r₀ a) : False := by
  rcases hvc_ex with ⟨d, _, _, hvc_any⟩
  have hvc : VcoreTwoClose Y dstar x y d := by
    rcases hvc_any with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have ⟨hKd, _⟩ := a2a_K_bounds hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hx hy hvc
  simp only [hcase1, ↓reduceIte] at hKd
  have hdd : d ≤ dstar := by rcases hvc with h | h | h | h <;> exact h.hd_le
  have haA : A2aBucketA X Y dstar delta₀ r₀ a := by
    rcases hAa with ⟨t, hXL, hle⟩ | ⟨t, hR', hlo, hhi, _⟩
    · exact Or.inl ⟨t, hXL, hle⟩
    · exact Or.inr ⟨t, hR', hlo, hhi⟩
  rcases anchorY_of_bucketA hn hr0_pos hr0_lt hfm0 (by omega) haA with ⟨ka, hanc⟩
  exact a2a_vcore_anchorY_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hx hy hxy hvc
    (by simp only [hcase1, ↓reduceIte]) hanc hax hay

private theorem a2a_kill_vcore_with_B {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x y b : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hx : x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃) (hy : y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃)
    (hxy : x ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hcase2 : ¬ r₀ ≤ mX - 1 - dstar - delta₀)
    (hvc_ex : ∃ d, 1 ≤ d ∧ d ≤ dstar ∧ (VcoreLeftTwoClose Y dstar x y d ∨ VcoreRightTwoClose Y dstar x y d ∨
      VcoreLeftTwoClose Y dstar y x d ∨ VcoreRightTwoClose Y dstar y x d))
    (hBb : A2aBucketB X Y dstar delta₀ r₀ b) : False := by
  have hmY := hn.hmY
  rcases hvc_ex with ⟨d, _, _, hvc_any⟩
  have hvc : VcoreTwoClose Y dstar x y d := by
    rcases hvc_any with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have hno_hi : ¬ A2aBucketB_hi X Y dstar delta₀ b := by
    intro ⟨t, hXR, hlo, hhi, hm⟩
    have := hXR.2.1; omega
  have hBlo : A2aBucketB_lo X Y dstar delta₀ r₀ b := by
    rcases a2a_bucketB_split hn hBb with hlo | hhi
    · exact hlo
    · exact absurd hhi hno_hi
  have ⟨hKd, _⟩ := a2a_K_bounds hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hx hy hvc
  simp only [hcase2, ↓reduceIte] at hKd
  have hdd : d ≤ dstar := by rcases hvc with h | h | h | h <;> exact h.hd_le
  rcases anchorY_of_bucketB_lo hn hr0_pos hr0_lt hfm0 hcase2 (by omega) hBlo with ⟨kb, hanc⟩
  exact a2a_vcore_anchorY_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hx hy hxy hvc
    (by simp only [hcase2, ↓reduceIte]) hanc hbx hby

private theorem a2a_kill_AABC {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (ha1m : a₁ = c₀ ∨ a₁ = c₁ ∨ a₁ = c₂ ∨ a₁ = c₃) (ha2m : a₂ = c₀ ∨ a₂ = c₁ ∨ a₂ = c₂ ∨ a₂ = c₃)
    (ha12 : a₁ ≠ a₂) (hba1 : b ≠ a₁) (hba2 : b ≠ a₂)
    (hA1 : A2aBucketA_lo X Y dstar delta₀ r₀ a₁) (hA2 : A2aBucketA_lo X Y dstar delta₀ r₀ a₂)
    (hB : A2aBucketB X Y dstar delta₀ r₀ b) (_hC : A2aBucketC X Y dstar delta₀ r₀ c) : False := by
  by_cases hcase1 : r₀ ≤ mX - 1 - dstar - delta₀
  · exact a2a_aa_lo_case1_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hcase1 ha1m ha2m ha12 hA1 hA2
  · exact a2a_kill_vcore_with_B hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ha1m ha2m ha12 hba1 hba2 hcase1
      (a2a_bucketA_lo_vcore hn hr0_pos hr0_lt hfm0 ha12 hA1 hA2) hB

private theorem a2a_kill_AABB {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ b₁ b₂ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (ha1m : a₁ = c₀ ∨ a₁ = c₁ ∨ a₁ = c₂ ∨ a₁ = c₃) (ha2m : a₂ = c₀ ∨ a₂ = c₁ ∨ a₂ = c₂ ∨ a₂ = c₃)
    (hb1m : b₁ = c₀ ∨ b₁ = c₁ ∨ b₁ = c₂ ∨ b₁ = c₃) (hb2m : b₂ = c₀ ∨ b₂ = c₁ ∨ b₂ = c₂ ∨ b₂ = c₃)
    (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
    (hA1 : A2aBucketA_lo X Y dstar delta₀ r₀ a₁) (hA2 : A2aBucketA_lo X Y dstar delta₀ r₀ a₂)
    (hB1 : A2aBucketB X Y dstar delta₀ r₀ b₁) (hB2 : A2aBucketB X Y dstar delta₀ r₀ b₂) : False := by
  by_cases hcase1 : r₀ ≤ mX - 1 - dstar - delta₀
  · exact a2a_aa_lo_case1_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hcase1 ha1m ha2m ha12 hA1 hA2
  · exact a2a_bb_lo_case2_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hcase1 hb1m hb2m hb12 hB1 hB2

private theorem a2a_kill_ABCC {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b c₁' c₂' : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hc1m : c₁' = c₀ ∨ c₁' = c₁ ∨ c₁' = c₂ ∨ c₁' = c₃) (hc2m : c₂' = c₀ ∨ c₂' = c₁ ∨ c₂' = c₂ ∨ c₂' = c₃)
    (hc12 : c₁' ≠ c₂') (hac1 : a ≠ c₁') (hac2 : a ≠ c₂') (hbc1 : b ≠ c₁') (hbc2 : b ≠ c₂')
    (hA : A2aBucketA_lo X Y dstar delta₀ r₀ a) (hB : A2aBucketB X Y dstar delta₀ r₀ b)
    (hC1 : A2aBucketC X Y dstar delta₀ r₀ c₁') (hC2 : A2aBucketC X Y dstar delta₀ r₀ c₂') : False := by
  by_cases hcase1 : r₀ ≤ mX - 1 - dstar - delta₀
  · exact a2a_kill_vcore_with_A hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hc1m hc2m hc12 hac1 hac2 hcase1
      (a2a_bucketC_vcore hn hr0_pos hr0_lt hfm0 hc12 hC1 hC2) hA
  · exact a2a_kill_vcore_with_B hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hc1m hc2m hc12 hbc1 hbc2 hcase1
      (a2a_bucketC_vcore hn hr0_pos hr0_lt hfm0 hc12 hC1 hC2) hB

private theorem a2a_kill_ABBC {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a b₁ b₂ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hb1m : b₁ = c₀ ∨ b₁ = c₁ ∨ b₁ = c₂ ∨ b₁ = c₃) (hb2m : b₂ = c₀ ∨ b₂ = c₁ ∨ b₂ = c₂ ∨ b₂ = c₃)
    (hcm : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb12 : b₁ ≠ b₂) (hab1 : a ≠ b₁) (hab2 : a ≠ b₂) (hac : a ≠ c) (hb1c : b₁ ≠ c) (hb2c : b₂ ≠ c)
    (hA : A2aBucketA_lo X Y dstar delta₀ r₀ a) (hB1 : A2aBucketB X Y dstar delta₀ r₀ b₁)
    (hB2 : A2aBucketB X Y dstar delta₀ r₀ b₂) (hC : A2aBucketC X Y dstar delta₀ r₀ c) : False := by
  by_cases hcase1 : r₀ ≤ mX - 1 - dstar - delta₀
  · rcases a2a_bucketB_pair_vcore_or_C hn hr0_pos hr0_lt hfm0 hb12 hB1 hB2 with hvc | hC1 | hC2
    · exact a2a_kill_vcore_with_A hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hb1m hb2m hb12 hab1 hab2 hcase1 hvc hA
    · exact a2a_kill_vcore_with_A hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hb1m hcm hb1c hab1 hac hcase1
        (a2a_bucketC_vcore hn hr0_pos hr0_lt hfm0 hb1c hC1 hC) hA
    · exact a2a_kill_vcore_with_A hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hb2m hcm hb2c hab2 hac hcase1
        (a2a_bucketC_vcore hn hr0_pos hr0_lt hfm0 hb2c hC2 hC) hA
  · exact a2a_bb_lo_case2_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hcase1 hb1m hb2m hb12 hB1 hB2

private theorem a2a_kill_2A_2BC {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a₁ a₂ u v : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (ha1m : a₁ = c₀ ∨ a₁ = c₁ ∨ a₁ = c₂ ∨ a₁ = c₃) (ha2m : a₂ = c₀ ∨ a₂ = c₁ ∨ a₂ = c₂ ∨ a₂ = c₃)
    (hum : u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃) (hvm : v = c₀ ∨ v = c₁ ∨ v = c₂ ∨ v = c₃)
    (ha12 : a₁ ≠ a₂) (huv : u ≠ v) (ha1u : a₁ ≠ u) (ha1v : a₁ ≠ v) (ha2u : a₂ ≠ u) (ha2v : a₂ ≠ v)
    (hA1 : A2aBucketA_lo X Y dstar delta₀ r₀ a₁) (hA2 : A2aBucketA_lo X Y dstar delta₀ r₀ a₂)
    (hU : A2aBucketB X Y dstar delta₀ r₀ u ∨ A2aBucketC X Y dstar delta₀ r₀ u)
    (hV : A2aBucketB X Y dstar delta₀ r₀ v ∨ A2aBucketC X Y dstar delta₀ r₀ v) : False := by
  rcases hU with hBu | hCu <;> rcases hV with hBv | hCv
  · exact a2a_kill_AABB hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ha1m ha2m hum hvm ha12 huv hA1 hA2 hBu hBv
  · exact a2a_kill_AABC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ha1m ha2m ha12 ha1u.symm ha2u.symm hA1 hA2 hBu hCv
  · exact a2a_kill_AABC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ha1m ha2m ha12 ha1v.symm ha2v.symm hA1 hA2 hBv hCu
  · exact a2a_aacc_false hn hr0_pos hr0_lt hfm0 ha12 huv ha1u ha1v ha2u ha2v hA1 hA2 hCu hCv

private theorem a2a_kill_1A_3BC {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ a u v w : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hum : u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃) (hvm : v = c₀ ∨ v = c₁ ∨ v = c₂ ∨ v = c₃)
    (hwm : w = c₀ ∨ w = c₁ ∨ w = c₂ ∨ w = c₃)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hau : a ≠ u) (hav : a ≠ v) (haw : a ≠ w)
    (hA : A2aBucketA_lo X Y dstar delta₀ r₀ a)
    (hU : A2aBucketB X Y dstar delta₀ r₀ u ∨ A2aBucketC X Y dstar delta₀ r₀ u)
    (hV : A2aBucketB X Y dstar delta₀ r₀ v ∨ A2aBucketC X Y dstar delta₀ r₀ v)
    (hW : A2aBucketB X Y dstar delta₀ r₀ w ∨ A2aBucketC X Y dstar delta₀ r₀ w) : False := by
  rcases hU with hBu | hCu <;> rcases hV with hBv | hCv <;> rcases hW with hBw | hCw
  · exact a2a_bbb_false hn hfm0 huv huw hvw hBu hBv hBw
  · exact a2a_kill_ABBC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hum hvm hwm huv hau hav haw huw hvw hA hBu hBv hCw
  · exact a2a_kill_ABBC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hum hwm hvm huw hau haw hav huv hvw.symm hA hBu hBw hCv
  · exact a2a_kill_ABCC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hvm hwm hvw hav haw huv huw hA hBu hCv hCw
  · exact a2a_kill_ABBC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hvm hwm hum hvw hav haw hau huv.symm huw.symm hA hBv hBw hCu
  · exact a2a_kill_ABCC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hum hwm huw hau haw huv.symm hvw hA hBv hCu hCw
  · exact a2a_kill_ABCC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hum hvm huv hau hav huw.symm hvw.symm hA hBw hCu hCv
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 huv huw hvw hCu hCv hCw

private theorem a2a_kill_4BC {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (h0 : A2aBucketB X Y dstar delta₀ r₀ c₀ ∨ A2aBucketC X Y dstar delta₀ r₀ c₀)
    (h1 : A2aBucketB X Y dstar delta₀ r₀ c₁ ∨ A2aBucketC X Y dstar delta₀ r₀ c₁)
    (h2 : A2aBucketB X Y dstar delta₀ r₀ c₂ ∨ A2aBucketC X Y dstar delta₀ r₀ c₂)
    (h3 : A2aBucketB X Y dstar delta₀ r₀ c₃ ∨ A2aBucketC X Y dstar delta₀ r₀ c₃) : False := by
  have h01 := hn.h01; have h02 := hn.h02; have h03 := hn.h03
  have h12 := hn.h12; have h13 := hn.h13; have h23 := hn.h23
  rcases h0 with hB0 | hC0 <;> rcases h1 with hB1 | hC1 <;>
  rcases h2 with hB2 | hC2 <;> rcases h3 with hB3 | hC3
  · exact a2a_bbb_false hn hfm0 h01 h02 h12 hB0 hB1 hB2
  · exact a2a_bbb_false hn hfm0 h01 h02 h12 hB0 hB1 hB2
  · exact a2a_bbb_false hn hfm0 h01 h03 h13 hB0 hB1 hB3
  · exact a2a_bbcc_false hn hr0_pos hr0_lt hfm0 h01 h23 h02 h03 h12 h13 hB0 hB1 hC2 hC3
  · exact a2a_bbb_false hn hfm0 h02 h03 h23 hB0 hB2 hB3
  · exact a2a_bbcc_false hn hr0_pos hr0_lt hfm0 h02 h13 h01 h03 h12.symm h23 hB0 hB2 hC1 hC3
  · exact a2a_bbcc_false hn hr0_pos hr0_lt hfm0 h03 h12 h01 h02 h13.symm h23.symm hB0 hB3 hC1 hC2
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 h12 h13 h23 hC1 hC2 hC3
  · exact a2a_bbb_false hn hfm0 h12 h13 h23 hB1 hB2 hB3
  · exact a2a_bbcc_false hn hr0_pos hr0_lt hfm0 h12 h03 h01.symm h13 h02.symm h23 hB1 hB2 hC0 hC3
  · exact a2a_bbcc_false hn hr0_pos hr0_lt hfm0 h13 h02 h01.symm h12 h03.symm h23.symm hB1 hB3 hC0 hC2
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 h02 h03 h23 hC0 hC2 hC3
  · exact a2a_bbcc_false hn hr0_pos hr0_lt hfm0 h23 h01 h02.symm h12.symm h03.symm h13.symm hB2 hB3 hC0 hC1
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 h01 h03 h13 hC0 hC1 hC3
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 h01 h02 h12 hC0 hC1 hC2
  · exact a2a_ccc_false hn hr0_pos hr0_lt hfm0 h01 h02 h12 hC0 hC1 hC2

private theorem rect_caseA2a_noshort_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoshort : ∀ (c : Fin q), (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) : False := by
  have cls : ∀ (c : Fin q), (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      A2aBucketA_lo X Y dstar delta₀ r₀ c ∨
      A2aBucketB X Y dstar delta₀ r₀ c ∨
      A2aBucketC X Y dstar delta₀ r₀ c := fun c hc => by
    rcases classify_a2a_long hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 hc (hnoshort c hc) with
      hA | hB | hC
    · rcases a2a_bucketA_split hn hr0_lt hA with hAlo | hC'
      · exact Or.inl hAlo
      · exact Or.inr (Or.inr hC')
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr hC)
  have m0 : c₀ = c₀ ∨ c₀ = c₁ ∨ c₀ = c₂ ∨ c₀ = c₃ := Or.inl rfl
  have m1 : c₁ = c₀ ∨ c₁ = c₁ ∨ c₁ = c₂ ∨ c₁ = c₃ := Or.inr (Or.inl rfl)
  have m2 : c₂ = c₀ ∨ c₂ = c₁ ∨ c₂ = c₂ ∨ c₂ = c₃ := Or.inr (Or.inr (Or.inl rfl))
  have m3 : c₃ = c₀ ∨ c₃ = c₁ ∨ c₃ = c₂ ∨ c₃ = c₃ := Or.inr (Or.inr (Or.inr rfl))
  have h01 := hn.h01; have h02 := hn.h02; have h03 := hn.h03
  have h12 := hn.h12; have h13 := hn.h13; have h23 := hn.h23
  rcases cls c₀ m0 with hA0 | hBC0
  · rcases cls c₁ m1 with hA1 | hBC1
    · rcases cls c₂ m2 with hA2 | hBC2
      · exact a2a_aaa_lo_false hn hr0_pos hr0_lt hfm0 h01 h02 h12 hA0 hA1 hA2
      · rcases cls c₃ m3 with hA3 | hBC3
        · exact a2a_aaa_lo_false hn hr0_pos hr0_lt hfm0 h01 h03 h13 hA0 hA1 hA3
        · exact a2a_kill_2A_2BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m0 m1 m2 m3 h01 h23 h02 h03 h12 h13 hA0 hA1 hBC2 hBC3
    · rcases cls c₂ m2 with hA2 | hBC2
      · rcases cls c₃ m3 with hA3 | hBC3
        · exact a2a_aaa_lo_false hn hr0_pos hr0_lt hfm0 h02 h03 h23 hA0 hA2 hA3
        · exact a2a_kill_2A_2BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m0 m2 m1 m3 h02 h13 h01 h03 h12.symm h23 hA0 hA2 hBC1 hBC3
      · rcases cls c₃ m3 with hA3 | hBC3
        · exact a2a_kill_2A_2BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m0 m3 m1 m2 h03 h12 h01 h02 h13.symm h23.symm hA0 hA3 hBC1 hBC2
        · exact a2a_kill_1A_3BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m1 m2 m3 h12 h13 h23 h01 h02 h03 hA0 hBC1 hBC2 hBC3
  · rcases cls c₁ m1 with hA1 | hBC1
    · rcases cls c₂ m2 with hA2 | hBC2
      · rcases cls c₃ m3 with hA3 | hBC3
        · exact a2a_aaa_lo_false hn hr0_pos hr0_lt hfm0 h12 h13 h23 hA1 hA2 hA3
        · exact a2a_kill_2A_2BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m1 m2 m0 m3 h12 h03 h01.symm h13 h02.symm h23 hA1 hA2 hBC0 hBC3
      · rcases cls c₃ m3 with hA3 | hBC3
        · exact a2a_kill_2A_2BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m1 m3 m0 m2 h13 h02 h01.symm h12 h03.symm h23.symm hA1 hA3 hBC0 hBC2
        · exact a2a_kill_1A_3BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m0 m2 m3 h02 h03 h23 h01.symm h12 h13 hA1 hBC0 hBC2 hBC3
    · rcases cls c₂ m2 with hA2 | hBC2
      · rcases cls c₃ m3 with hA3 | hBC3
        · exact a2a_kill_2A_2BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m2 m3 m0 m1 h23 h01 h02.symm h12.symm h03.symm h13.symm hA2 hA3 hBC0 hBC1
        · exact a2a_kill_1A_3BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m0 m1 m3 h01 h03 h13 h02.symm h12.symm h23 hA2 hBC0 hBC1 hBC3
      · rcases cls c₃ m3 with hA3 | hBC3
        · exact a2a_kill_1A_3BC hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 m0 m1 m2 h01 h02 h12 h03.symm h13.symm h23.symm hA3 hBC0 hBC1 hBC2
        · exact a2a_kill_4BC hn hr0_pos hr0_lt hfm0 hBC0 hBC1 hBC2 hBC3

private theorem rect_caseA2a_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoR1 : ∀ r, r₀ < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p) : False := by
  by_cases hshort : ∃ s₀ t₀, (s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃) ∧
      1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ s₀ t₀
  · rcases hshort with ⟨s₀, t₀, hs_mem, ht01, ht0d, hs0⟩
    rcases hs_mem with rfl | rfl | rfl | rfl
    · exact rect_caseA2a_short_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ht01 ht0d hs0
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        hn.h01.symm hn.h02.symm hn.h03.symm hn.h12 hn.h13 hn.h23
    · exact rect_caseA2a_short_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ht01 ht0d hs0
        (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        hn.h01 hn.h12.symm hn.h13.symm hn.h02 hn.h03 hn.h23
    · exact rect_caseA2a_short_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ht01 ht0d hs0
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
        hn.h02 hn.h12 hn.h23.symm hn.h01 hn.h03 hn.h13
    · exact rect_caseA2a_short_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 ht01 ht0d hs0
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        hn.h03 hn.h13 hn.h23 hn.h01 hn.h02 hn.h12
  · exact rect_caseA2a_noshort_false hn hr0_pos hr0_lt hfm0 hr0_min hnoR1 hnoA1 (fun c hc t ht1 htd hd =>
      hshort ⟨c, t, hc, ht1, htd, hd⟩)

/-! ### Part 8: Case A2b (`r₀ < r₁ < mY - 1 - dstar`) and `rect_caseA2_false` -/

private theorem zmod_step_reach {α : Type} {M r : Nat} (f : Nat → α)
    (hr1 : 1 ≤ r) (hrM : r < M)
    (hstep : ∀ x : Nat, x < M - 1 → f x = f ((x + r) % M)) :
    f (r - 1) = f (M - 1) := by
  have hwalk : ∀ n : Nat, (∀ t : Nat, t < n → ((t + 1) * r - 1) % M ≠ M - 1) →
      f (r - 1) = f (((n + 1) * r - 1) % M) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 : (1 * r - 1) % M = r - 1 := by rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
    | succ k ih =>
      intro hne
      have hk := ih (fun t ht => hne t (by omega))
      let x := ((k + 1) * r - 1) % M
      have hx_ne : x ≠ M - 1 := hne k (Nat.lt_succ_self k)
      have hx_lt : x < M := Nat.mod_lt _ (by omega)
      have hx_lt1 : x < M - 1 := by omega
      have hst := hstep x hx_lt1
      have hadd : (x + r) % M = ((k + 2) * r - 1) % M := by
        have hpos : 1 ≤ (k + 1) * r := by
          have : 1 ≤ k + 1 := by omega
          exact Nat.mul_pos this hr1
        have hmul : (k + 1) * r - 1 + r = (k + 2) * r - 1 := by
          have hmul2 : (k + 2) * r = (k + 1) * r + r := by
            calc (k + 2) * r = ((k + 1) + 1) * r := by rw [Nat.add_assoc]
              _ = (k + 1) * r + r := by rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [show x = ((k + 1) * r - 1) % M from rfl]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmul]
      rw [hk, hst, hadd]
  -- Find minimal n ≥ 1 with ((n * r - 1) % M = M - 1)
  have hex : ∃ n : Nat, 1 ≤ n ∧ n ≤ M ∧ ((n * r - 1) % M = M - 1) := by
    refine ⟨M, by omega, Nat.le_refl M, ?_⟩
    have hpos : 1 ≤ M * r := Nat.mul_pos (by omega) hr1
    have heq : M * r - 1 = (r - 1) * M + (M - 1) := by
      have h1 : r * M = (r - 1) * M + M := by
        calc r * M = ((r - 1) + 1) * M := by rw [Nat.sub_add_cancel hr1]
          _ = (r - 1) * M + M := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm M r, h1]
      omega
    rw [heq, Nat.mul_comm (r - 1) M, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  -- Strong induction to get minimal witness
  have hmin_ex : ∀ bound : Nat, (∃ n : Nat, 1 ≤ n ∧ n ≤ bound ∧ ((n * r - 1) % M = M - 1)) →
      ∃ n₀ : Nat, 1 ≤ n₀ ∧ ((n₀ * r - 1) % M = M - 1) ∧
        ∀ m : Nat, 1 ≤ m → m < n₀ → ((m * r - 1) % M ≠ M - 1) := by
    intro bound
    induction bound with
    | zero =>
      rintro ⟨n, hn1, hn0, _⟩
      omega
    | succ b ih =>
      intro h
      by_cases hb : ∃ n : Nat, 1 ≤ n ∧ n ≤ b ∧ ((n * r - 1) % M = M - 1)
      · exact ih hb
      · rcases h with ⟨n, hn1, hnb, hPn⟩
        have hneq : n = b + 1 := by
          apply Classical.byContradiction
          intro hne
          exact hb ⟨n, hn1, by omega, hPn⟩
        subst hneq
        refine ⟨b + 1, hn1, hPn, fun m hm1 hm_lt => ?_⟩
        intro hPm
        exact hb ⟨m, hm1, by omega, hPm⟩
  rcases hmin_ex M hex with ⟨n₀, hn0_1, hn0_eq, hn0_min⟩
  have hw := hwalk (n₀ - 1) fun t ht => hn0_min (t + 1) (by omega) (by omega)
  have hsub : n₀ - 1 + 1 = n₀ := by omega
  rw [hsub, hn0_eq] at hw
  exact hw

private theorem fine_wilf_step_period {m q p₁ p₂ : Nat} (W : PWord m q)
    (hp1 : 1 ≤ p₁) (_hp2 : 1 ≤ p₂) (hp12 : p₁ < p₂) (hbound : p₁ + p₂ ≤ m)
    (h1 : ∀ (i : Nat) (hi : i + p₁ < m), W ⟨i, by omega⟩ = W ⟨i + p₁, hi⟩)
    (h2 : ∀ (i : Nat) (hi : i + p₂ < m), W ⟨i, by omega⟩ = W ⟨i + p₂, hi⟩) :
    ∀ (i : Nat) (hi : i + (p₂ - p₁) < m), W ⟨i, by omega⟩ = W ⟨i + (p₂ - p₁), hi⟩ := by
  intro i hi
  by_cases hi1 : i + p₂ < m
  · have ha := h2 i hi1
    have hb := h1 (i + (p₂ - p₁)) (by omega)
    have hidx : (⟨i + (p₂ - p₁) + p₁, by omega⟩ : Fin m) = ⟨i + p₂, hi1⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hb
    exact ha.trans hb.symm
  · have hi_ge : p₁ ≤ i := by omega
    have ha := h1 (i - p₁) (by omega)
    have hb := h2 (i - p₁) (by omega)
    have hidx1 : (⟨i - p₁ + p₁, by omega⟩ : Fin m) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨i - p₁ + p₂, by omega⟩ : Fin m) = ⟨i + (p₂ - p₁), hi⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at ha
    rw [hidx2] at hb
    exact ha.symm.trans hb

private theorem fine_wilf_gcd_all {m q : Nat} (W : PWord m q) :
    ∀ S p₁ p₂ : Nat, p₁ + p₂ ≤ S →
      1 ≤ p₁ → 1 ≤ p₂ → p₁ + p₂ ≤ m →
      (∀ (i : Nat) (hi : i + p₁ < m), W ⟨i, by omega⟩ = W ⟨i + p₁, hi⟩) →
      (∀ (i : Nat) (hi : i + p₂ < m), W ⟨i, by omega⟩ = W ⟨i + p₂, hi⟩) →
      ∀ (i j : Nat) (hi : i < m) (hj : j < m), i % Nat.gcd p₁ p₂ = j % Nat.gcd p₁ p₂ →
        W ⟨i, hi⟩ = W ⟨j, hj⟩ := by
  intro S
  induction S with
  | zero => intro p₁ p₂ hS hp1; omega
  | succ S ih =>
    intro p₁ p₂ hS hp1 hp2 hbd h1 h2 i j hi hj hmod
    by_cases heq : p₁ = p₂
    · subst heq
      rw [Nat.gcd_self] at hmod
      have hper_mod : ∀ (x : Nat) (hx : x < m), W ⟨x, hx⟩ = W ⟨x % p₁, by
          have := Nat.mod_lt x hp1; omega⟩ := by
        intro x
        induction x using Nat.strongRecOn with
        | ind x ihx =>
          intro hx
          by_cases hxlt : x < p₁
          · have hme : x % p₁ = x := Nat.mod_eq_of_lt hxlt
            exact congrArg W (Fin.ext (by dsimp; exact hme.symm))
          · have hxp := h1 (x - p₁) (by omega)
            have hidx : (⟨x - p₁ + p₁, by omega⟩ : Fin m) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at hxp
            have ih1 := ihx (x - p₁) (by omega) (by omega)
            have hmod_eq : (x - p₁) % p₁ = x % p₁ := by
              calc (x - p₁) % p₁ = ((x - p₁) + p₁) % p₁ := (Nat.add_mod_right (x - p₁) p₁).symm
                _ = x % p₁ := by rw [show (x - p₁) + p₁ = x by omega]
            have hfin : (⟨(x - p₁) % p₁, by have := Nat.mod_lt (x - p₁) hp1; omega⟩ : Fin m) =
                ⟨x % p₁, by have := Nat.mod_lt x hp1; omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
            rw [hfin] at ih1
            exact hxp.symm.trans ih1
      have hfin : (⟨i % p₁, by have := Nat.mod_lt i hp1; omega⟩ : Fin m) =
          ⟨j % p₁, by have := Nat.mod_lt j hp1; omega⟩ := Fin.ext (by dsimp; exact hmod)
      exact (hper_mod i hi).trans (by rw [hfin]; exact (hper_mod j hj).symm)
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · have hdiff := fine_wilf_step_period W hp1 hp2 hlt hbd h1 h2
        have hgcd : Nat.gcd p₁ p₂ = Nat.gcd p₁ (p₂ - p₁) := by
          have hp_eq : p₂ = (p₂ - p₁) + p₁ := by omega
          calc Nat.gcd p₁ p₂ = Nat.gcd p₁ ((p₂ - p₁) + p₁) := by rw [← hp_eq]
            _ = Nat.gcd p₁ (p₂ - p₁) := Nat.gcd_add_self_right _ _
        rw [hgcd] at hmod
        exact ih p₁ (p₂ - p₁) (by omega) hp1 (by omega) (by omega) h1 hdiff i j hi hj hmod
      · have hdiff := fine_wilf_step_period W hp2 hp1 hgt (by omega) h2 h1
        have hgcd : Nat.gcd p₁ p₂ = Nat.gcd (p₁ - p₂) p₂ := by
          have hp_eq : p₁ = (p₁ - p₂) + p₂ := by omega
          calc Nat.gcd p₁ p₂ = Nat.gcd ((p₁ - p₂) + p₂) p₂ := by rw [← hp_eq]
            _ = Nat.gcd (p₁ - p₂) p₂ := Nat.gcd_add_self_left _ _
        rw [hgcd] at hmod
        exact ih (p₁ - p₂) p₂ (by omega) (by omega) hp2 (by omega) hdiff h2 i j hi hj hmod

private theorem rect_caseA2_onXL_lt {mX mY q dstar delta₀ r₀ x : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hx_del : x < delta₀) (hxm : x < mX) (hXc : X ⟨x, hxm⟩ = .col c)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) :
    x < mY - r₀ := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  apply Classical.byContradiction
  intro hnot
  have hge : mY - r₀ ≤ x := by omega
  let Bad : VSlot mX mY → Prop := fun u => match u with
    | .inl i => i.val < delta₀ ∧ mY - r₀ ≤ i.val
    | .inr _ => False
  have hnot_bad : ∀ u : VSlot mX mY, Reach2 X Y dstar u → ¬ Bad u := by
    intro u hreach
    induction hreach with
    | shell u _ hd =>
      cases u with
      | inl i =>
        dsimp [Bad, vslotDist2, slotDist] at hd ⊢
        rintro ⟨hi1, hi2⟩; omega
      | inr _ => exact fun h => h
    | step u v _ hedge _ ih =>
      intro hBv
      cases v with
      | inr _ => exact hBv
      | inl i₂ =>
        dsimp [Bad] at hBv
        rcases hBv with ⟨hi2_del, hi2_ge⟩
        rcases hedge with ⟨p1, p2, p, hp0, hfmX, hp_eq, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
            ⟨j1, j2, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
            ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · have hp_ge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt => hnoA1 p hp0 (by omega) hfmX
          cases hv; omega
        · have hp_ge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt => hnoA1 p hp0 (by omega) hfmX
          cases hv; have := p2.isLt; omega
        · cases hv
        · cases hv
        · cases hv
        · cases hv
          by_cases hlt0 : delta < 0
          · let r := (-delta).toNat
            have hr_pos : 0 < r := by omega
            have hr_eq : delta = -(r : Int) := by omega
            rw [hr_eq] at hfmC hrel
            by_cases hlt_r : r < mY - 1 - dstar
            · have hr0_le := hr0_min r hr_pos hlt_r hfmC
              have := j.isLt; omega
            · have := j.isLt; omega
          · have hge0 : 0 ≤ delta := by omega
            by_cases hlt_d : delta < (delta₀ : Int)
            · have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
              rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
              have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
              dsimp at hst; omega
            · by_cases heq : delta = (delta₀ : Int)
              · omega
              · have hge_wide := rect_no_wide_xy_pos hn (by omega) hfmC
                omega
  let u₀ : VSlot mX mY := .inl ⟨x, hxm⟩
  have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
      pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
    dsimp [u₀, pairAt]; rw [hXc]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
  exact hnot_bad u₀ (hn.hreach u₀ hmem) ⟨hx_del, hge⟩

private theorem rect_caseA2_y_reach {mX mY q dstar delta₀ r₀ j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hj_gt : dstar < j) (hj_lt : j < mY - 1 - dstar) (hjm : j < mY) (hYc : Y ⟨j, hjm⟩ = .col c)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) :
    r₀ ≤ j ∨ (∃ _ : delta₀ + j < mX, mX - 1 - dstar ≤ delta₀ + j) := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  apply Classical.byContradiction
  intro hnot
  have hj_lt_r0 : j < r₀ := Classical.byContradiction fun h => hnot (Or.inl (by omega))
  have hno_X : ¬ (delta₀ + j < mX ∧ mX - 1 - dstar ≤ delta₀ + j) := fun h => hnot (Or.inr ⟨h.1, h.2⟩)
  let Bad : VSlot mX mY → Prop := fun u => match u with
    | .inl i => i.val = delta₀ + j
    | .inr j' => j'.val = j
  have hnot_bad : ∀ u : VSlot mX mY, Reach2 X Y dstar u → ¬ Bad u := by
    intro u hreach
    induction hreach with
    | shell u _ hd =>
      cases u with
      | inl i =>
        dsimp [Bad, vslotDist2, slotDist] at hd ⊢
        intro hi; omega
      | inr j' =>
        dsimp [Bad, vslotDist2, slotDist] at hd ⊢
        intro hj'; omega
    | step u v _ hedge _ ih =>
      intro hBv
      rcases hedge with ⟨p1, p2, p, hp0, hfmX, hp_eq, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨j1, j2, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨i, j', delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have hp_ge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt => hnoA1 p hp0 (by omega) hfmX
        subst hv
        dsimp [Bad] at hBv
        have := p2.isLt; omega
      · have hp_ge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt => hnoA1 p hp0 (by omega) hfmX
        subst hv
        dsimp [Bad] at hBv
        have := p2.isLt; omega
      · have hp_ge : mY - dstar ≤ p := by
          apply Classical.byContradiction
          intro hlt
          have hst := hfmY dstar (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
          have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
          dsimp at h2; omega
        subst hv
        dsimp [Bad] at hBv
        have := j2.isLt; omega
      · have hp_ge : mY - dstar ≤ p := by
          apply Classical.byContradiction
          intro hlt
          have hst := hfmY dstar (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
          have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
          dsimp at h2; omega
        subst hv
        dsimp [Bad] at hBv
        have := j2.isLt; omega
      · subst hu hv
        dsimp [Bad] at hBv ih
        by_cases hlt0 : delta < 0
        · let r := (-delta).toNat
          have hr_pos : 0 < r := by omega
          have hr_eq : delta = -(r : Int) := by omega
          rw [hr_eq] at hfmC hrel
          by_cases hlt_r : r < mY - 1 - dstar
          · have hr0_le := hr0_min r hr_pos hlt_r hfmC
            omega
          · omega
        · have hge0 : 0 ≤ delta := by omega
          by_cases hlt_d : delta < (delta₀ : Int)
          · have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
            have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
            dsimp at hst; omega
          · by_cases heq : delta = (delta₀ : Int)
            · apply ih; exact (by omega : i.val = delta₀ + j)
            · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
              have := i.isLt; omega
      · subst hu hv
        dsimp [Bad] at hBv ih
        by_cases hlt0 : delta < 0
        · let r := (-delta).toNat
          have hr_pos : 0 < r := by omega
          have hr_eq : delta = -(r : Int) := by omega
          rw [hr_eq] at hfmC hrel
          by_cases hlt_r : r < mY - 1 - dstar
          · have hr0_le := hr0_min r hr_pos hlt_r hfmC
            have := j'.isLt; omega
          · have := j'.isLt; omega
        · have hge0 : 0 ≤ delta := by omega
          by_cases hlt_d : delta < (delta₀ : Int)
          · have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
            have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
            dsimp at hst; omega
          · by_cases heq : delta = (delta₀ : Int)
            · apply ih; exact (by omega : j'.val = j)
            · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
              omega
  let u₀ : VSlot mX mY := .inr ⟨j, hjm⟩
  have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
      pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
    dsimp [u₀, pairAt]; rw [hYc]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
  exact hnot_bad u₀ (hn.hreach u₀ hmem) rfl

private def A2SlotA {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar : Nat) (c : Fin q) (i : Nat) : Prop :=
  i ≤ dstar ∧ ∃ hi : i < mX, X ⟨i, hi⟩ = .col c ∧
    (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hki : k ≤ i) (hkY : dstar - k < mY),
      X ⟨i - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
    (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (hkY : dstar + k < mY),
      ∃ hik : i + k < mX, X ⟨i + k, hik⟩ = Y ⟨dstar + k, hkY⟩)

private def A2SlotB {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c : Fin q) (i : Nat) : Prop :=
  mX - 1 - dstar ≤ i ∧ dstar + delta₀ + dstar + 1 ≤ i ∧ ∃ hi : i < mX, X ⟨i, hi⟩ = .col c ∧
    (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i) (hkY : dstar - k < mY),
      X ⟨i - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
    (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hik : i + k < mX) (hkY : dstar + k < mY),
      X ⟨i + k, by omega⟩ = Y ⟨dstar + k, hkY⟩)

private def A2SlotC {mY q : Nat} (Y : PWord mY q)
    (dstar : Nat) (c : Fin q) (j : Nat) : Prop :=
  mY - 1 - dstar ≤ j ∧ ∃ hj : j < mY, Y ⟨j, hj⟩ = .col c ∧
    (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hkj : k ≤ j) (hkY : dstar - k < mY),
      Y ⟨j - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
    (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hjk : j + k < mY) (hkY : dstar + k < mY),
      Y ⟨j + k, by omega⟩ = Y ⟨dstar + k, hkY⟩)

private theorem a2_slotA_vcore {mX mY q dstar i₁ i₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {a₁ a₂ : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY)
    (hlt : i₁ < i₂)
    (h1 : A2SlotA X Y dstar a₁ i₁) (h2 : A2SlotA X Y dstar a₂ i₂) :
    VcoreLeftTwoClose Y dstar a₂ a₁ (i₂ - i₁) := by
  rcases h1 with ⟨hi1_d, hi1_m, ha1, hL1, hR1⟩
  rcases h2 with ⟨hi2_d, hi2_m, ha2, hL2, hR2⟩
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hEq := hL2 (i₂ - i₁) (by omega) (by omega) (by omega)
    have hidx : (⟨i₂ - (i₂ - i₁), by omega⟩ : Fin mX) = ⟨i₁, hi1_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, ha1] at hEq
    exact hEq.symm
  · rcases hR1 (i₂ - i₁) (by omega) (by omega) (by omega) with ⟨hik, hEq⟩
    have hidx : (⟨i₁ + (i₂ - i₁), hik⟩ : Fin mX) = ⟨i₂, hi2_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, ha2] at hEq
    exact hEq.symm
  · intro j hj1 hjd
    rcases hR1 j hj1 (by omega) (by omega) with ⟨hik, hEq1⟩
    have hEq2 := hL2 (i₂ - i₁ - j) (by omega) (by omega) (by omega)
    have hidx : (⟨i₂ - (i₂ - i₁ - j), by omega⟩ : Fin mX) = ⟨i₁ + j, hik⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1] at hEq2
    exact hEq2
  · intro j hdj hjd'
    rcases hR1 j (by omega) hjd' (by omega) with ⟨hik1, hEq1⟩
    rcases hR2 (j - (i₂ - i₁)) (by omega) (by omega) (by omega) with ⟨hik2, hEq2⟩
    have hidx : (⟨i₂ + (j - (i₂ - i₁)), hik2⟩ : Fin mX) = ⟨i₁ + j, hik1⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1] at hEq2
    have hfin : (⟨dstar + (j - (i₂ - i₁)), by omega⟩ : Fin mY) = ⟨dstar + j - (i₂ - i₁), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hEq2
    exact hEq2

private theorem a2_slotB_vcore {mX mY q dstar delta₀ i₁ i₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {b₁ b₂ : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY)
    (hlt : i₁ < i₂)
    (h1 : A2SlotB X Y dstar delta₀ b₁ i₁) (h2 : A2SlotB X Y dstar delta₀ b₂ i₂) :
    VcoreRightTwoClose Y dstar b₁ b₂ (i₂ - i₁) := by
  rcases h1 with ⟨hlo1, hB1, hi1_m, hb1, hL1, hR1⟩
  rcases h2 with ⟨hlo2, hB2, hi2_m, hb2, hL2, hR2⟩
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hEq1 := hL1 (dstar - (i + (i₂ - i₁))) (by omega) (by omega) (by omega) (by omega)
    have hEq2 := hL2 (dstar - i) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨i₂ - (dstar - i), by omega⟩ : Fin mX) =
        ⟨i₁ - (dstar - (i + (i₂ - i₁))), by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin1 : (⟨dstar - (dstar - (i + (i₂ - i₁))), by omega⟩ : Fin mY) =
        ⟨i + (i₂ - i₁), by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin2 : (⟨dstar - (dstar - i), by omega⟩ : Fin mY) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1, hfin1] at hEq2
    rw [hfin2] at hEq2
    exact hEq2.symm
  · have hEq := hL2 (i₂ - i₁) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨i₂ - (i₂ - i₁), by omega⟩ : Fin mX) = ⟨i₁, hi1_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hb1] at hEq
    exact hEq.symm
  · have hEq := hR1 (i₂ - i₁) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin mX) = ⟨i₂, hi2_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hb2] at hEq
    exact hEq.symm
  · intro j hj1 hjd
    have hEq1 := hR1 j hj1 (by omega) (by omega) (by omega)
    have hEq2 := hL2 (i₂ - i₁ - j) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨i₂ - (i₂ - i₁ - j), by omega⟩ : Fin mX) = ⟨i₁ + j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1] at hEq2
    exact hEq2

private theorem a2_slotC_vcore {mY q dstar j₁ j₂ : Nat}
    {Y : PWord mY q} {c₁ c₂ : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY)
    (hlt : j₁ < j₂)
    (h1 : A2SlotC Y dstar c₁ j₁) (h2 : A2SlotC Y dstar c₂ j₂) :
    VcoreRightTwoClose Y dstar c₁ c₂ (j₂ - j₁) := by
  rcases h1 with ⟨hlo1, hj1_m, hc1, hL1, hR1⟩
  rcases h2 with ⟨hlo2, hj2_m, hc2, hL2, hR2⟩
  refine ⟨hmY, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hEq1 := hL1 (dstar - (i + (j₂ - j₁))) (by omega) (by omega) (by omega) (by omega)
    have hEq2 := hL2 (dstar - i) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨j₂ - (dstar - i), by omega⟩ : Fin mY) =
        ⟨j₁ - (dstar - (i + (j₂ - j₁))), by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin1 : (⟨dstar - (dstar - (i + (j₂ - j₁))), by omega⟩ : Fin mY) =
        ⟨i + (j₂ - j₁), by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin2 : (⟨dstar - (dstar - i), by omega⟩ : Fin mY) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1, hfin1] at hEq2
    rw [hfin2] at hEq2
    exact hEq2.symm
  · have hEq := hL2 (j₂ - j₁) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨j₂ - (j₂ - j₁), by omega⟩ : Fin mY) = ⟨j₁, hj1_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hc1] at hEq
    exact hEq.symm
  · have hEq := hR1 (j₂ - j₁) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨j₁ + (j₂ - j₁), by omega⟩ : Fin mY) = ⟨j₂, hj2_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hc2] at hEq
    exact hEq.symm
  · intro j hj1 hjd
    have hEq1 := hR1 j hj1 (by omega) (by omega) (by omega)
    have hEq2 := hL2 (j₂ - j₁ - j) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨j₂ - (j₂ - j₁ - j), by omega⟩ : Fin mY) = ⟨j₁ + j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1] at hEq2
    exact hEq2

private theorem a2_kill_B_short_lt {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hmX_lt : mX < delta₀ + mY)
    {i : Nat} (hus : u ≠ s₀) (hB : A2SlotB X Y dstar delta₀ u i) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases hB with ⟨_hlo, hB1, hi_m, hXu, hL, _⟩
  have hj_bd : i - delta₀ < mY := by omega
  have hYs0 := vcore_at_minus_of_short hn ht01 ht0d hs0
  have hXsh : X ⟨i - t₀, by omega⟩ = .col s₀ := (hL t₀ ht01 ht0d (by omega) (by omega)).trans hYs0
  have hC1 := hn.hfc0.2 i hi_m (i - delta₀) hj_bd (by omega)
  have hC2 := hn.hfc0.2 (i - t₀) (by omega) (i - delta₀ - t₀) (by omega) (by omega)
  rcases hs0 with hbX | hbY | hbCp | hbCm
  · rcases (hbX.2.2.1 (i - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨i - t₀ + t₀, by omega⟩ : Fin mX) = ⟨i, hi_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXu, hXsh] at hEq
      exact hus (sym_col_inj_r hEq.symm)
    · exact absurd ((hn.hstarX ⟨i - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarX ⟨i - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbY.2.2.1 (i - delta₀ - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨i - delta₀ - t₀ + t₀, by omega⟩ : Fin mY) = ⟨i - delta₀, hj_bd⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, ← hC1, hXu, ← hC2, hXsh] at hEq
      exact hus (sym_col_inj_r hEq.symm)
    · exact absurd ((hn.hstarY ⟨i - delta₀ - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨i - delta₀ - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCp.1 i hi_m (i - delta₀ - t₀) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXu, ← hC2, hXsh] at hEq
      exact hus (sym_col_inj_r hEq)
    · exact absurd ((hn.hstarX ⟨i, hi_m⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨i - delta₀ - t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCm.1 (i - t₀) (by omega) (i - delta₀) hj_bd (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXsh, ← hC1, hXu] at hEq
      exact hus (sym_col_inj_r hEq.symm)
    · exact absurd ((hn.hstarX ⟨i - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨i - delta₀, hj_bd⟩).mp h2) (by dsimp; omega)

private theorem a2_long_slotABC {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb_c : Blocks2 X Y c)
    (hlong : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) :
    (∃ i, A2SlotA X Y dstar c i) ∨
    (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
    (∃ j, A2SlotC Y dstar c j) := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  apply Classical.byContradiction
  intro hnone
  have hnoA : ∀ i, ¬ A2SlotA X Y dstar c i := fun i h => hnone (Or.inl ⟨i, h⟩)
  have hnoB : ∀ i, ¬ A2SlotB X Y dstar delta₀ c i := fun i h => hnone (Or.inr (Or.inl ⟨i, h⟩))
  have hnoC : ∀ j, ¬ A2SlotC Y dstar c j := fun j h => hnone (Or.inr (Or.inr ⟨j, h⟩))
  let Win : VSlot mX mY → Prop := fun u => match u with
    | .inl i =>
        (i.val < delta₀ ∧ X i = .col c ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i.val) (hkY : dstar - k < mY),
            X ⟨i.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (hkY : dstar + k < mY),
            ∃ hik : i.val + k < mX, X ⟨i.val + k, hik⟩ = Y ⟨dstar + k, hkY⟩)) ∨
        (dstar + delta₀ + dstar + 1 ≤ i.val ∧ X i = .col c ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i.val) (hkY : dstar - k < mY),
            X ⟨i.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hik : i.val + k < mX) (hkY : dstar + k < mY),
            X ⟨i.val + k, by omega⟩ = Y ⟨dstar + k, hkY⟩))
    | .inr j =>
        (2 * dstar + 1 ≤ j.val ∨ r₀ ≤ j.val) ∧ Y j = .col c ∧
        (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hkj : k ≤ j.val) (hkY : dstar - k < mY),
          Y ⟨j.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
        (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hjk : j.val + k < mY) (hkY : dstar + k < mY),
          Y ⟨j.val + k, by omega⟩ = Y ⟨dstar + k, hkY⟩)
  have hnot_win : ∀ u : VSlot mX mY, Reach2 X Y dstar u → ¬ Win u := by
    intro u hreach
    induction hreach with
    | shell u _ hd =>
      cases u with
      | inl i =>
        dsimp [Win, vslotDist2, slotDist] at hd ⊢
        rintro (⟨hi_lt, hXc, hL, hR⟩ | ⟨hi_B1, hXc, hL, hR⟩)
        · have hi_d : i.val ≤ dstar := by omega
          exact hnoA i.val ⟨hi_d, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
        · have hi_shell : mX - 1 - dstar ≤ i.val := by omega
          exact hnoB i.val ⟨hi_shell, hi_B1, i.isLt, hXc, hL, hR⟩
      | inr j =>
        dsimp [Win, vslotDist2, slotDist] at hd ⊢
        rintro ⟨hj_bd, hYc, hL, hR⟩
        have hj_shell : mY - 1 - dstar ≤ j.val := by omega
        exact hnoC j.val ⟨hj_shell, j.isLt, hYc, hL, hR⟩
    | step u v _ hedge _ ih =>
      intro hWv
      have htransfer : ∀ {a b : VSlot mX mY},
          ((∃ i₁ i₂ p, 0 < p ∧ FullMatch1 X p ∧ i₂.val = i₁.val + p ∧
              ((a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))) ∨
           (∃ j₁ j₂ p, 0 < p ∧ FullMatch1 Y p ∧ j₂.val = j₁.val + p ∧
              ((a = .inr j₁ ∧ b = .inr j₂) ∨ (a = .inr j₂ ∧ b = .inr j₁))) ∨
           (∃ i j delta, FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
              ((a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i)))) →
          Win b → Win a := by
        intro a b hed hWb
        rcases hed with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨i, j, delta, hfmC, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hp_ge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt => hnoA1 p hp0 (by omega) hfmX
          have hi1_d : i₁.val ≤ dstar := by have := i₂.isLt; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨hlt, _, _, _⟩ | ⟨hi2_B1, hXc, hL, hR⟩
          · omega
          · exact absurd ⟨by have := i₂.isLt; omega, hi2_B1, i₂.isLt, hXc, hL, hR⟩ (hnoB i₂.val)
        · have hp_ge : mX - 1 - dstar ≤ p := Classical.byContradiction fun hlt => hnoA1 p hp0 (by omega) hfmX
          have hi1_d : i₁.val ≤ dstar := by have := i₂.isLt; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨_hlt, hXc, hL, hR⟩ | ⟨hi1_B1, _, _, _⟩
          · exact absurd ⟨hi1_d, i₁.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩ (hnoA i₁.val)
          · omega
        · have hp_ge : mY - dstar ≤ p := by
            apply Classical.byContradiction
            intro hlt
            have hst := hfmY dstar (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
            have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
            dsimp at h2; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨_, hYc, hL, hR⟩
          exact absurd ⟨by have := j₂.isLt; omega, j₂.isLt, hYc, hL, hR⟩ (hnoC j₂.val)
        · have hp_ge : mY - dstar ≤ p := by
            apply Classical.byContradiction
            intro hlt
            have hst := hfmY dstar (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
            have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
            dsimp at h2; omega
          have hj1_d : j₁.val ≤ dstar := by have := j₂.isLt; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨hj1_bd, _, _, _⟩
          omega
        · dsimp [Win] at hWb ⊢
          rcases hWb with ⟨hj_bd, hYc, hL, hR⟩
          by_cases hlt0 : delta < 0
          · let r := (-delta).toNat
            have hr_pos : 0 < r := by omega
            have hr_eq : delta = -(r : Int) := by omega
            rw [hr_eq] at hfmC hrel
            by_cases hlt_r : r < mY - 1 - dstar
            · have hr0_le := hr0_min r hr_pos hlt_r hfmC
              by_cases hi_del : i.val < delta₀
              · have hXeq : X i = .col c := (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).trans hYc
                refine Or.inl ⟨hi_del, hXeq, ?_, ?_⟩
                · intro k hk1 hkd hki hkY
                  exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                    (hL k hk1 hkd (by omega) hkY)
                · intro k hk1 hkd hkY
                  by_cases hjk : j.val + k < mY
                  · refine ⟨by omega, ?_⟩
                    exact (hfmC.2 (i.val + k) (by omega) (j.val + k) hjk (by omega)).trans
                      (hR k hk1 hkd hjk hkY)
                  · exfalso
                    exact hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩
              · exfalso
                have hj_C : mY - 1 - dstar ≤ j.val := by omega
                exact hnoC j.val ⟨hj_C, j.isLt, hYc, hL, hR⟩
            · exfalso
              have hj_C : mY - 1 - dstar ≤ j.val := by have := j.isLt; omega
              exact hnoC j.val ⟨hj_C, j.isLt, hYc, hL, hR⟩
          · have hge0 : 0 ≤ delta := by omega
            by_cases hlt_d : delta < (delta₀ : Int)
            · exfalso
              have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
              rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
              have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
              dsimp at hst; omega
            · by_cases heq : delta = (delta₀ : Int)
              · have hij : i.val = delta₀ + j.val := by omega
                by_cases hj_lo : 2 * dstar + 1 ≤ j.val
                · refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
                  · exact (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).trans hYc
                  · intro k hk1 hkd hki hkY
                    exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                      (hL k hk1 hkd (by omega) hkY)
                  · intro k hk1 hkd hik hkY
                    by_cases hjk : j.val + k < mY
                    · exact (hfmC.2 (i.val + k) hik (j.val + k) hjk (by omega)).trans
                        (hR k hk1 hkd hjk hkY)
                    · exfalso
                      exact hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩
                · exfalso
                  have hj_r0 : r₀ ≤ j.val := by rcases hj_bd with h | h <;> omega
                  have hj_d : j.val - r₀ ≤ dstar := by omega
                  have hXeq : X ⟨j.val - r₀, by omega⟩ = .col c :=
                    (hfm0.2 (j.val - r₀) (by omega) j.val j.isLt (by omega)).trans hYc
                  exact hnoA (j.val - r₀) ⟨hj_d, by omega, hXeq,
                    fun k hk1 hki hkY =>
                      (hfm0.2 (j.val - r₀ - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                        (hL k hk1 (by omega) (by omega) hkY),
                    fun k hk1 hkd hkY =>
                      if hjk : j.val + k < mY then
                        ⟨by omega, (hfm0.2 (j.val - r₀ + k) (by omega) (j.val + k) hjk (by omega)).trans
                          (hR k hk1 hkd hjk hkY)⟩
                      else False.elim (hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩)⟩
              · exfalso
                have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                have := i.isLt; omega
        · dsimp [Win] at hWb ⊢
          rcases hWb with ⟨hi_del, hXc, hL, hR⟩ | ⟨hi_B1, hXc, hL, hR⟩
          · by_cases hlt0 : delta < 0
            · let r := (-delta).toNat
              have hr_pos : 0 < r := by omega
              have hr_eq : delta = -(r : Int) := by omega
              rw [hr_eq] at hfmC hrel
              by_cases hlt_r : r < mY - 1 - dstar
              · have hr0_le := hr0_min r hr_pos hlt_r hfmC
                have hYeq : Y j = .col c := (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).symm.trans hXc
                refine ⟨Or.inr (by omega), hYeq, ?_, ?_⟩
                · intro k hk1 hkd hkj hkY
                  by_cases hki : k ≤ i.val
                  · exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).symm.trans
                      (hL k hk1 hkd hki hkY)
                  · exfalso
                    exact hnoA i.val ⟨by omega, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
                · intro k hk1 hkd hjk hkY
                  have hXY := hfmC.2 (i.val + k) (by omega) (j.val + k) hjk (by omega)
                  rcases hR k hk1 hkd hkY with ⟨hik, hEq⟩
                  exact hXY.symm.trans hEq
              · exfalso
                have hi_d : i.val ≤ dstar := by have := j.isLt; omega
                exact hnoA i.val ⟨hi_d, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
            · have hge0 : 0 ≤ delta := by omega
              by_cases hlt_d : delta < (delta₀ : Int)
              · exfalso
                have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
                rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
                have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
                dsimp at hst; omega
              · by_cases heq : delta = (delta₀ : Int)
                · omega
                · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                  omega
          · by_cases hlt0 : delta < 0
            · let r := (-delta).toNat
              have hr_pos : 0 < r := by omega
              have hr_eq : delta = -(r : Int) := by omega
              rw [hr_eq] at hfmC hrel
              by_cases hlt_r : r < mY - 1 - dstar
              · have hr0_le := hr0_min r hr_pos hlt_r hfmC
                have := j.isLt; exfalso; omega
              · have := j.isLt; exfalso; omega
            · have hge0 : 0 ≤ delta := by omega
              by_cases hlt_d : delta < (delta₀ : Int)
              · exfalso
                have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
                rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
                have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
                dsimp at hst; omega
              · by_cases heq : delta = (delta₀ : Int)
                · have hij : i.val = delta₀ + j.val := by omega
                  have hYeq : Y j = .col c := (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).symm.trans hXc
                  refine ⟨Or.inl (by omega), hYeq, ?_, ?_⟩
                  · intro k hk1 hkd hkj hkY
                    exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).symm.trans
                      (hL k hk1 hkd (by omega) hkY)
                  · intro k hk1 hkd hjk hkY
                    by_cases hik : i.val + k < mX
                    · exact (hfmC.2 (i.val + k) hik (j.val + k) hjk (by omega)).symm.trans
                        (hR k hk1 hkd hik hkY)
                    · exfalso
                      exact hnoB i.val ⟨by omega, hi_B1, i.isLt, hXc, hL, hR⟩
                · exfalso
                  have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                  exact hnoB i.val ⟨by omega, hi_B1, i.isLt, hXc, hL, hR⟩
      rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ih (htransfer (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inl ⟨hu, hv⟩⟩) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inr ⟨hu, hv⟩⟩) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inl ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inr ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inl ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inr ⟨hu, hv⟩⟩)) hWv)
  rcases rect_blocks2_to_disp hn hb_c with ⟨t, ht1, _htmax, hdisp⟩
  clear _htmax
  have htd : dstar + 1 ≤ t := Classical.byContradiction fun hle => hlong t ht1 (by omega) hdisp
  rcases rect_disp_long_to_side hn htd hdisp with hXL | hXR | hYR
  · have hxt := hXL.2.1
    have hx_del : dstar + delta₀ - t < delta₀ := by omega
    have hxm : dstar + delta₀ - t < mX := by omega
    let u₀ : VSlot mX mY := .inl ⟨dstar + delta₀ - t, hxm⟩
    have hpat : pairAt X Y u₀ = .col c := by
      dsimp [u₀, pairAt]; exact onXL_at hn hXL
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) (Or.inl ⟨hx_del, onXL_at hn hXL, ?_, ?_⟩)
    · intro k hk1 hkd hki hkY
      dsimp [u₀] at hki ⊢
      exact onXL_shift_neg hn hXL hk1 hkd (by omega)
    · intro k hk1 hkd hkY
      dsimp [u₀]
      refine ⟨by omega, ?_⟩
      exact onXL_shift_pos hn hXL hk1 hkd
  · have hxt := hXR.2.1
    let x := dstar + delta₀ + t
    have hx_eq : x = dstar + delta₀ + t := rfl
    have hx_B1 : dstar + delta₀ + dstar + 1 ≤ x := by rw [hx_eq]; omega
    have hxm : x < mX := by omega
    let u₀ : VSlot mX mY := .inl ⟨x, hxm⟩
    have hpat : pairAt X Y u₀ = .col c := by
      dsimp [u₀, pairAt]; exact onXR_at hn hXR
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) (Or.inr ⟨hx_B1, onXR_at hn hXR, ?_, ?_⟩)
    · intro k hk1 hkd hki hkY
      have hsh := onXR_shift_neg hn hXR hk1 hkd
      have hidx : (⟨x - k, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t - k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
    · intro k hk1 hkd hik hkY
      have hsh := onXR_shift_pos_Y hn hXR hk1 hkd (by omega)
      have hidx : (⟨x + k, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t + k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
  · have hyt := hYR.2.1
    let y := dstar + t
    have hy_eq : y = dstar + t := rfl
    have hy_bd : 2 * dstar + 1 ≤ y := by rw [hy_eq]; omega
    have hym : y < mY := by omega
    let u₀ : VSlot mX mY := .inr ⟨y, hym⟩
    have hpat : pairAt X Y u₀ = .col c := by
      dsimp [u₀, pairAt]; exact onYR_at hn hYR
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) ⟨Or.inl hy_bd, onYR_at hn hYR, ?_, ?_⟩
    · intro k hk1 hkd hkj hkY
      have hsh := onYR_shift_neg hn hYR hk1 hkd
      have hidx : (⟨y - k, by omega⟩ : Fin mY) = ⟨dstar + t - k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
    · intro k hk1 hkd hjk hkY
      have hsh := onYR_shift_pos hn hYR hk1 hkd (by omega)
      have hidx : (⟨y + k, by omega⟩ : Fin mY) = ⟨dstar + t + k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh

private theorem a2_kill_A_short_le {mX mY q dstar delta₀ r₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_2d : r₀ + 2 * dstar < mY)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hBY : Blocks1 Y s₀ t₀)
    {i : Nat} (hus : u ≠ s₀) (hA : A2SlotA X Y dstar u i) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hb1 := (rect_caseA2_bounds hn hr0_pos hr0_lt hfm0).1
  rcases hA with ⟨hi_d, hi_m, hXu, hL, hR⟩
  have hYs0 := vcore_at_minus_of_short hn ht01 ht0d hs0
  have hYs0p := vcore_at_plus_of_short hn ht01 ht0d hs0
  by_cases hti : t₀ ≤ i
  · have hEq := (hBY.2.2.1 (r₀ + i - t₀) (by omega)).2.2
    rcases hEq with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨r₀ + i - t₀ + t₀, by omega⟩ : Fin mY) = ⟨r₀ + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hEq
      have hY1 := hfm0.2 (i - t₀) (by omega) (r₀ + i - t₀) (by omega) (by omega)
      have hY2 := hfm0.2 i hi_m (r₀ + i) (by omega) (by omega)
      rw [← hY1, ← hY2, hXu, hL t₀ ht01 hti (by omega), hYs0] at hEq
      exact hus (sym_col_inj_r hEq.symm)
    · exact absurd ((hn.hstarY ⟨r₀ + i - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨r₀ + i - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · have hEq := (hBY.2.2.1 (r₀ + i) (by omega)).2.2
    rcases hEq with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rcases hR t₀ ht01 ht0d (by omega) with ⟨hit, hXt⟩
      have hY1 := hfm0.2 i hi_m (r₀ + i) (by omega) (by omega)
      have hY2 := hfm0.2 (i + t₀) hit (r₀ + i + t₀) (by omega) (by omega)
      rw [← hY1, ← hY2, hXu, hXt, hYs0p] at hEq
      exact hus (sym_col_inj_r hEq)
    · exact absurd ((hn.hstarY ⟨r₀ + i, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨r₀ + i + t₀, by omega⟩).mp h2) (by dsimp; omega)

private theorem a2_kill_C_short_le {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hBY : Blocks1 Y s₀ t₀)
    {j : Nat} (hus : u ≠ s₀) (hC : A2SlotC Y dstar u j) : False := by
  have hmY := hn.hmY
  rcases hC with ⟨hj_lo, hj_m, hYu, hL, _⟩
  have hYs0 := vcore_at_minus_of_short hn ht01 ht0d hs0
  have hEq := (hBY.2.2.1 (j - t₀) (by omega)).2.2
  rcases hEq with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
  · have hidx : (⟨j - t₀ + t₀, by omega⟩ : Fin mY) = ⟨j, hj_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hYu, hL t₀ ht01 ht0d (by omega) (by omega), hYs0] at hEq
    exact hus (sym_col_inj_r hEq.symm)
  · rw [hL t₀ ht01 ht0d (by omega) (by omega), hYs0] at h1
    exact absurd h1 (by intro h; injection h)
  · have hidx : (⟨j - t₀ + t₀, by omega⟩ : Fin mY) = ⟨j, hj_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hYu] at h2
    exact absurd h2 (by intro h; injection h)

private theorem rect_caseA2b_short_false {mX mY q dstar delta₀ r₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hr0_2d : r₀ + 2 * dstar < mY)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hba : Blocks2 X Y a) (hbb : Blocks2 X Y b) (hbc : Blocks2 X Y c)
    (has : a ≠ s₀) (hbs : b ≠ s₀) (hcs : c ≠ s₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc_ne : b ≠ c) : False := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  have hno : ∀ u : Fin q, u ≠ s₀ →
      ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ u t := fun u hu t ht1 htd hd =>
    hu (rect_short_disp_at_most_one hn ht1 htd ht01 ht0d hd hs0)
  have hcls : ∀ (u : Fin q), (u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃) → Blocks2 X Y u → u ≠ s₀ →
      (∃ i, A2SlotA X Y dstar u i) ∨
      (∃ i, A2SlotB X Y dstar delta₀ u i) ∨
      (∃ j, A2SlotC Y dstar u j) := fun u hu_mem hbu hus =>
    a2_long_slotABC hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1 hu_mem hbu (hno u hus)
  have ha := hcls a ha_mem hba has
  have hb := hcls b hb_mem hbb hbs
  have hc := hcls c hc_mem hbc hcs
  have kill_2A : ∀ {u v : Fin q} {i₁ i₂ : Nat}, u ≠ v → u ≠ s₀ → v ≠ s₀ →
      A2SlotA X Y dstar u i₁ → A2SlotA X Y dstar v i₂ → False := by
    intro u v i₁ i₂ huv hus hvs h1 h2
    by_cases heq : i₁ = i₂
    · subst heq
      exact huv (sym_col_inj_r (h1.2.2.1.symm.trans h2.2.2.1))
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · exact vcore_left_forbids_short (a2_slotA_vcore hmY hlt h1 h2) hn.hstarY ht01 ht0d
          (rect_disp_to_vcore hn ht01 ht0d hs0) hvs.symm hus.symm
      · exact vcore_left_forbids_short (a2_slotA_vcore hmY hgt h2 h1) hn.hstarY ht01 ht0d
          (rect_disp_to_vcore hn ht01 ht0d hs0) hus.symm hvs.symm
  have kill_2B : ∀ {u v : Fin q} {i₁ i₂ : Nat}, u ≠ v → u ≠ s₀ → v ≠ s₀ →
      A2SlotB X Y dstar delta₀ u i₁ → A2SlotB X Y dstar delta₀ v i₂ → False := by
    intro u v i₁ i₂ huv hus hvs h1 h2
    by_cases heq : i₁ = i₂
    · subst heq
      exact huv (sym_col_inj_r (h1.2.2.2.1.symm.trans h2.2.2.2.1))
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · exact vcore_right_forbids_short (a2_slotB_vcore hmY hlt h1 h2) hn.hstarY ht01 ht0d
          (rect_disp_to_vcore hn ht01 ht0d hs0) hus.symm hvs.symm
      · exact vcore_right_forbids_short (a2_slotB_vcore hmY hgt h2 h1) hn.hstarY ht01 ht0d
          (rect_disp_to_vcore hn ht01 ht0d hs0) hvs.symm hus.symm
  have kill_2C : ∀ {u v : Fin q} {j₁ j₂ : Nat}, u ≠ v → u ≠ s₀ → v ≠ s₀ →
      A2SlotC Y dstar u j₁ → A2SlotC Y dstar v j₂ → False := by
    intro u v j₁ j₂ huv hus hvs h1 h2
    by_cases heq : j₁ = j₂
    · subst heq
      exact huv (sym_col_inj_r (h1.2.2.1.symm.trans h2.2.2.1))
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · exact vcore_right_forbids_short (a2_slotC_vcore hmY hlt h1 h2) hn.hstarY ht01 ht0d
          (rect_disp_to_vcore hn ht01 ht0d hs0) hus.symm hvs.symm
      · exact vcore_right_forbids_short (a2_slotC_vcore hmY hgt h2 h1) hn.hstarY ht01 ht0d
          (rect_disp_to_vcore hn ht01 ht0d hs0) hvs.symm hus.symm
  by_cases hmd : delta₀ + mY ≤ mX
  · have hBY := short_to_blocks1Y_of_le hn ht01 ht0d hs0 hmd
    rcases ha with ⟨i₁, haA⟩ | ⟨i₁, haB⟩ | ⟨j₁, haC⟩
    · exact a2_kill_A_short_le hn hr0_pos hr0_lt hfm0 hr0_2d ht01 ht0d hs0 hBY has haA
    · rcases hb with ⟨i₂, hbA⟩ | ⟨i₂, hbB⟩ | ⟨j₂, hbC⟩
      · exact a2_kill_A_short_le hn hr0_pos hr0_lt hfm0 hr0_2d ht01 ht0d hs0 hBY hbs hbA
      · exact kill_2B hab has hbs haB hbB
      · exact a2_kill_C_short_le hn ht01 ht0d hs0 hBY hbs hbC
    · exact a2_kill_C_short_le hn ht01 ht0d hs0 hBY has haC
  · have hmX_lt : mX < delta₀ + mY := by omega
    have kill_B_lt : ∀ {u : Fin q} {i : Nat}, u ≠ s₀ → A2SlotB X Y dstar delta₀ u i → False :=
      fun hus hB => a2_kill_B_short_lt hn ht01 ht0d hs0 hmX_lt hus hB
    rcases ha with ⟨i₁, haA⟩ | ⟨i₁, haB⟩ | ⟨j₁, haC⟩
    · rcases hb with ⟨i₂, hbA⟩ | ⟨i₂, hbB⟩ | ⟨j₂, hbC⟩
      · exact kill_2A hab has hbs haA hbA
      · exact kill_B_lt hbs hbB
      · rcases hc with ⟨i₃, hcA⟩ | ⟨i₃, hcB⟩ | ⟨j₃, hcC⟩
        · exact kill_2A hac has hcs haA hcA
        · exact kill_B_lt hcs hcB
        · exact kill_2C hbc_ne hbs hcs hbC hcC
    · exact kill_B_lt has haB
    · rcases hb with ⟨i₂, hbA⟩ | ⟨i₂, hbB⟩ | ⟨j₂, hbC⟩
      · rcases hc with ⟨i₃, hcA⟩ | ⟨i₃, hcB⟩ | ⟨j₃, hcC⟩
        · exact kill_2A hbc_ne hbs hcs hbA hcA
        · exact kill_B_lt hcs hcB
        · exact kill_2C hac has hcs haC hcC
      · exact kill_B_lt hbs hbB
      · exact kill_2C hab has hbs haC hbC

private theorem a2b_slotA_eq_plus {mX mY q dstar r₀ r₁ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {u : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY)
    (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr1_gt : r₀ < r₁) (hr1_lt : r₁ < mY - 1 - dstar) (hfm1 : FullMatchCross X Y (-(r₁ : Int)))
    (hd_le : r₁ - r₀ ≤ dstar)
    {i : Nat} (hA : A2SlotA X Y dstar u i) :
    Y ⟨dstar + (r₁ - r₀), by omega⟩ = .col u := by
  rcases hA with ⟨hi_d, hi_m, hXu, _hL, hR⟩
  have hr1i_lt : r₁ + i < mY := by omega
  rcases hR (r₁ - r₀) (by omega) hd_le (by omega) with ⟨hid_m, hX_dk⟩
  have hfx0 := hfm0.2 (i + (r₁ - r₀)) hid_m (r₁ + i) hr1i_lt (by omega)
  have hfx1 := hfm1.2 i hi_m (r₁ + i) hr1i_lt (by omega)
  exact hX_dk.symm.trans (hfx0.trans (hfx1.symm.trans hXu))

private theorem a2b_d_le_short_long_in {mX mY q dstar delta₀ r₀ r₁ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hr1_gt : r₀ < r₁) (hr1_lt : r₁ < mY - 1 - dstar) (hfm1 : FullMatchCross X Y (-(r₁ : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hd_le : r₁ - r₀ ≤ dstar)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar) (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hmX_lt : mX < delta₀ + mY)
    (hu_mem : u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃) (hb_u : Blocks2 X Y u) (hus : u ≠ s₀) :
    Y ⟨dstar - (r₁ - r₀), by have := hn.hmY; omega⟩ = .col u ∨
    Y ⟨dstar + (r₁ - r₀), by have := hn.hmY; omega⟩ = .col u := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  have hlong : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ u t := fun t ht1 htd hdisp =>
    hus (rect_short_disp_at_most_one hn ht1 htd ht01 ht0d hdisp hs0)
  rcases a2_long_slotABC hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1 hu_mem hb_u hlong with
      ⟨i, hA⟩ | ⟨i, hB⟩ | ⟨j, hC⟩
  · exact Or.inr (a2b_slotA_eq_plus hmY hr0_lt hfm0 hr1_gt hr1_lt hfm1 hd_le hA)
  · exact absurd hB (fun hB => a2_kill_B_short_lt hn ht01 ht0d hs0 hmX_lt hus hB)
  · rcases hC with ⟨hj_lo, hj_m, hYu, hL, hR⟩
    let d := r₁ - r₀
    have hd_sub : r₀ + d = r₁ := Nat.add_sub_of_le (Nat.le_of_lt hr1_gt)
    by_cases hyd : j + d < mY
    · right
      have hfx0 := hfm0.2 (j - r₀) (by omega) j hj_m (by omega)
      have hfx1 := hfm1.2 (j - r₀) (by omega) (j + d) hyd (by omega)
      have hYsh := hR d (by omega) hd_le hyd (by omega)
      exact hYsh.symm.trans (hfx1.symm.trans (hfx0.trans hYu))
    · left
      have hfx0 := hfm0.2 (j - r₁) (by omega) (j - d) (by omega) (by omega)
      have hfx1 := hfm1.2 (j - r₁) (by omega) j hj_m (by omega)
      have hYsh := hL d (by omega) hd_le (by omega) (by omega)
      exact hYsh.symm.trans (hfx0.symm.trans (hfx1.trans hYu))

private theorem rect_caseA2b_d_le_short_false {mX mY q dstar delta₀ r₀ r₁ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ a b c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hr1_gt : r₀ < r₁) (hr1_lt : r₁ < mY - 1 - dstar) (hfm1 : FullMatchCross X Y (-(r₁ : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hd_le : r₁ - r₀ ≤ dstar)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (ha_mem : a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃)
    (hb_mem : b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hba : Blocks2 X Y a) (hbb : Blocks2 X Y b) (hbc : Blocks2 X Y c)
    (has : a ≠ s₀) (hbs : b ≠ s₀) (hcs : c ≠ s₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc_ne : b ≠ c) : False := by
  have hmY := hn.hmY
  by_cases hmd : delta₀ + mY ≤ mX
  · have hBY := short_to_blocks1Y_of_le hn ht01 ht0d hs0 hmd
    have hno : ∀ u : Fin q, u ≠ s₀ →
        ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ u t := fun u hu t ht1 htd hd =>
      hu (rect_short_disp_at_most_one hn ht1 htd ht01 ht0d hd hs0)
    have hcls : ∀ (u : Fin q), (u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃) → Blocks2 X Y u → u ≠ s₀ →
        (∃ i, A2SlotA X Y dstar u i) ∨
        (∃ i, A2SlotB X Y dstar delta₀ u i) ∨
        (∃ j, A2SlotC Y dstar u j) := fun u hu_mem hbu hus =>
      a2_long_slotABC hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1 hu_mem hbu (hno u hus)
    have ha := hcls a ha_mem hba has
    have hb := hcls b hb_mem hbb hbs
    have hc := hcls c hc_mem hbc hcs
    have kill_2A : ∀ {u v : Fin q} {i₁ i₂ : Nat}, u ≠ v →
        A2SlotA X Y dstar u i₁ → A2SlotA X Y dstar v i₂ → False := fun huv h1 h2 =>
      huv (sym_col_inj_r ((a2b_slotA_eq_plus hmY hr0_lt hfm0 hr1_gt hr1_lt hfm1 hd_le h1).symm.trans
        (a2b_slotA_eq_plus hmY hr0_lt hfm0 hr1_gt hr1_lt hfm1 hd_le h2)))
    have kill_2B : ∀ {u v : Fin q} {i₁ i₂ : Nat}, u ≠ v → u ≠ s₀ → v ≠ s₀ →
        A2SlotB X Y dstar delta₀ u i₁ → A2SlotB X Y dstar delta₀ v i₂ → False := by
      intro u v i₁ i₂ huv hus hvs h1 h2
      by_cases heq : i₁ = i₂
      · subst heq
        exact huv (sym_col_inj_r (h1.2.2.2.1.symm.trans h2.2.2.2.1))
      · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · exact vcore_right_forbids_short (a2_slotB_vcore hmY hlt h1 h2) hn.hstarY ht01 ht0d
            (rect_disp_to_vcore hn ht01 ht0d hs0) hus.symm hvs.symm
        · exact vcore_right_forbids_short (a2_slotB_vcore hmY hgt h2 h1) hn.hstarY ht01 ht0d
            (rect_disp_to_vcore hn ht01 ht0d hs0) hvs.symm hus.symm
    rcases ha with ⟨i₁, haA⟩ | ⟨i₁, haB⟩ | ⟨j₁, haC⟩
    · rcases hb with ⟨i₂, hbA⟩ | ⟨i₂, hbB⟩ | ⟨j₂, hbC⟩
      · exact kill_2A hab haA hbA
      · rcases hc with ⟨i₃, hcA⟩ | ⟨i₃, hcB⟩ | ⟨j₃, hcC⟩
        · exact kill_2A hac haA hcA
        · exact kill_2B hbc_ne hbs hcs hbB hcB
        · exact a2_kill_C_short_le hn ht01 ht0d hs0 hBY hcs hcC
      · exact a2_kill_C_short_le hn ht01 ht0d hs0 hBY hbs hbC
    · rcases hb with ⟨i₂, hbA⟩ | ⟨i₂, hbB⟩ | ⟨j₂, hbC⟩
      · rcases hc with ⟨i₃, hcA⟩ | ⟨i₃, hcB⟩ | ⟨j₃, hcC⟩
        · exact kill_2A hbc_ne hbA hcA
        · exact kill_2B hac has hcs haB hcB
        · exact a2_kill_C_short_le hn ht01 ht0d hs0 hBY hcs hcC
      · exact kill_2B hab has hbs haB hbB
      · exact a2_kill_C_short_le hn ht01 ht0d hs0 hBY hbs hbC
    · exact a2_kill_C_short_le hn ht01 ht0d hs0 hBY has haC
  · have hmX_lt : mX < delta₀ + mY := by omega
    have ha' := a2b_d_le_short_long_in hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1
      hd_le ht01 ht0d hs0 hmX_lt ha_mem hba has
    have hb' := a2b_d_le_short_long_in hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1
      hd_le ht01 ht0d hs0 hmX_lt hb_mem hbb hbs
    have hc' := a2b_d_le_short_long_in hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1
      hd_le ht01 ht0d hs0 hmX_lt hc_mem hbc hcs
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rcases hc' with hc' | hc'
    · exact hab (sym_col_inj_r (ha'.symm.trans hb'))
    · exact hab (sym_col_inj_r (ha'.symm.trans hb'))
    · exact hac (sym_col_inj_r (ha'.symm.trans hc'))
    · exact hbc_ne (sym_col_inj_r (hb'.symm.trans hc'))
    · exact hbc_ne (sym_col_inj_r (hb'.symm.trans hc'))
    · exact hac (sym_col_inj_r (ha'.symm.trans hc'))
    · exact hab (sym_col_inj_r (ha'.symm.trans hb'))
    · exact hab (sym_col_inj_r (ha'.symm.trans hb'))

private theorem a2b_zmod_right_wrap_contra {mY q dstar k : Nat}
    {Y : PWord mY q} {u v : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY) (huv : u ≠ v)
    (hk1 : 1 ≤ k) (hkd : k ≤ dstar)
    (hper : ∀ (i : Nat) (hi : i + k < dstar), Y ⟨i, by omega⟩ = Y ⟨i + k, by omega⟩)
    (hwrap : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmk : m < k), Y ⟨dstar - (k - m), by omega⟩ = Y ⟨m - 1, by omega⟩)
    (hu : Y ⟨dstar - k, by omega⟩ = .col u)
    (hv : Y ⟨k - 1, by omega⟩ = .col v) : False := by
  by_cases hkd_eq : k = 1
  · subst hkd_eq
    have hconst : ∀ (i : Nat) (hi : i < dstar), Y ⟨i, by omega⟩ = Y ⟨0, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        exact (hper t (by omega)).symm.trans (iht (by omega))
    have h0 := hconst (dstar - 1) (by omega)
    rw [hu, hv] at h0
    exact huv (sym_col_inj_r h0)
  · have hk2 : 2 ≤ k := by omega
    have hper_mod : ∀ (x : Nat) (hx : x < dstar), Y ⟨x, by omega⟩ = Y ⟨x % k, by
        have := Nat.mod_lt x (by omega : 0 < k); omega⟩ := by
      intro x
      induction x using Nat.strongRecOn with
      | ind x ihx =>
        intro hx
        by_cases hxlt : x < k
        · exact congrArg Y (Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt hxlt).symm))
        · have hp := hper (x - k) (by omega)
          have hidx : (⟨x - k + k, by omega⟩ : Fin mY) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hp
          have ih1 := ihx (x - k) (by omega) (by omega)
          have hmod : (x - k) % k = x % k := by
            calc (x - k) % k = ((x - k) + k) % k := (Nat.add_mod_right (x - k) k).symm
              _ = x % k := by rw [show (x - k) + k = x by omega]
          have hfin : (⟨(x - k) % k, by have := Nat.mod_lt (x - k) (by omega : 0 < k); omega⟩ : Fin mY) =
              ⟨x % k, by have := Nat.mod_lt x (by omega : 0 < k); omega⟩ := Fin.ext (by dsimp; exact hmod)
          rw [hfin] at ih1
          exact hp.symm.trans ih1
    let r := (dstar + 1) % k
    by_cases hr0 : r = 0
    · have hmod : (dstar - k) % k = k - 1 := by
        have h1 : dstar + 1 = k * ((dstar + 1) / k) := by
          have := Nat.div_add_mod (dstar + 1) k; omega
        have h2 : dstar - k = k * (((dstar + 1) / k) - 2) + (k - 1) := by
          have hq : 2 ≤ (dstar + 1) / k := by
            apply Classical.byContradiction
            intro hlt
            have hq1 : (dstar + 1) / k ≤ 1 := by omega
            have : dstar + 1 ≤ k := by
              rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_left k hq1) (by omega)
            omega
          have hdiv : k * ((dstar + 1) / k) = k * (((dstar + 1) / k) - 2) + 2 * k := by
            have hsub := Nat.sub_add_cancel hq
            calc k * ((dstar + 1) / k) = k * (((dstar + 1) / k - 2) + 2) := by rw [hsub]
              _ = k * (((dstar + 1) / k) - 2) + k * 2 := Nat.mul_add _ _ _
              _ = k * (((dstar + 1) / k) - 2) + 2 * k := by rw [Nat.mul_comm k 2]
          omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have heq := (hper_mod (dstar - k) (by omega)).trans (by
        have hfin : (⟨(dstar - k) % k, by have := Nat.mod_lt (dstar - k) (by omega : 0 < k); omega⟩ : Fin mY) =
            ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hfin])
      rw [hu, hv] at heq
      exact huv (sym_col_inj_r heq)
    · have hr1 : 1 ≤ r := by omega
      have hrk : r < k := Nat.mod_lt _ (by omega)
      let f : Nat → Sym q := fun x => Y ⟨x % k, by have := Nat.mod_lt x (by omega : 0 < k); omega⟩
      have hstep : ∀ (x : Nat) (hx : x < k - 1), f x = f ((x + r) % k) := by
        intro x hx
        have h1 := hwrap (x + 1) (by omega) (by omega)
        have hidx1 : (⟨x + 1 - 1, by omega⟩ : Fin mY) = ⟨x, by omega⟩ := Fin.ext (by dsimp)
        rw [hidx1] at h1
        have h2 := hper_mod (dstar - (k - (x + 1))) (by omega)
        have hmod_eq : (dstar - (k - (x + 1))) % k = (x + r) % k := by
          have hdk : dstar - (k - (x + 1)) + k = dstar + 1 + x := by omega
          calc (dstar - (k - (x + 1))) % k = ((dstar - (k - (x + 1))) + k) % k := (Nat.add_mod_right _ k).symm
            _ = (x + (dstar + 1)) % k := by rw [hdk, Nat.add_comm (dstar + 1) x]
            _ = (x % k + (dstar + 1) % k) % k := Nat.add_mod _ _ _
            _ = (x % k + r % k) % k := by rw [show (dstar + 1) % k = r from rfl, Nat.mod_eq_of_lt hrk]
            _ = (x + r) % k := (Nat.add_mod _ _ _).symm
        have hf1 : f x = Y ⟨x, by omega⟩ := by
          dsimp [f]; exact congrArg Y (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
        have hf2 : f ((x + r) % k) = Y ⟨(x + r) % k, by
            have := Nat.mod_lt (x + r) (by omega : 0 < k); omega⟩ := by
          dsimp [f]; exact congrArg Y (Fin.ext (by dsimp; exact Nat.mod_mod _ _))
        have hfin : (⟨(dstar - (k - (x + 1))) % k, by
            have := Nat.mod_lt (dstar - (k - (x + 1))) (by omega : 0 < k); omega⟩ : Fin mY) =
            ⟨(x + r) % k, by have := Nat.mod_lt (x + r) (by omega : 0 < k); omega⟩ :=
          Fin.ext (by dsimp; exact hmod_eq)
        rw [hf1, ← h1, h2, hfin, ← hf2]
      have hreach := zmod_step_reach f hr1 hrk hstep
      have hf_r : f (r - 1) = .col u := by
        dsimp [f]
        have hmod_r : (r - 1) % k = (dstar - k) % k := by
          rw [Nat.mod_eq_of_lt (by omega)]
          have h1 : dstar + 1 = k * ((dstar + 1) / k) + r := (Nat.div_add_mod (dstar + 1) k).symm
          have hq : 1 ≤ (dstar + 1) / k := Nat.div_pos (by omega) (by omega)
          have h2 : dstar - k = k * (((dstar + 1) / k) - 1) + (r - 1) := by
            have hdiv : k * ((dstar + 1) / k) = k * (((dstar + 1) / k) - 1) + k := by
              have hsub := Nat.sub_add_cancel hq
              calc k * ((dstar + 1) / k) = k * (((dstar + 1) / k - 1) + 1) := by rw [hsub]
                _ = k * (((dstar + 1) / k) - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
            omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hfin : (⟨(r - 1) % k, by have := Nat.mod_lt (r - 1) (by omega : 0 < k); omega⟩ : Fin mY) =
            ⟨(dstar - k) % k, by have := Nat.mod_lt (dstar - k) (by omega : 0 < k); omega⟩ :=
          Fin.ext (by dsimp; exact hmod_r)
        rw [hfin, ← hper_mod (dstar - k) (by omega), hu]
      have hf_k : f (k - 1) = .col v := by
        dsimp [f]
        have hfin : (⟨(k - 1) % k, by have := Nat.mod_lt (k - 1) (by omega : 0 < k); omega⟩ : Fin mY) =
            ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
        rw [hfin, hv]
      rw [hf_r, hf_k] at hreach
      exact huv (sym_col_inj_r hreach)

private theorem zmod_first_hit (k : Nat) (hk : 0 < k) (P : Nat → Prop)
    (f : Nat → Nat) (hf : f k = 0) (hP0 : P 0) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ P (f t) ∧ ∀ s : Nat, 1 ≤ s → s < t → ¬ P (f s) := by
  have aux : ∀ (d s : Nat), 1 ≤ s → s + d = k →
      (∀ j : Nat, 1 ≤ j → j < s → ¬ P (f j)) →
      ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ P (f t) ∧ ∀ j : Nat, 1 ≤ j → j < t → ¬ P (f j) := by
    intro d
    induction d with
    | zero =>
      intro s hs hsk hprev
      have hs_eq : s = k := by omega
      rw [hs_eq] at hprev
      exact ⟨k, by omega, Nat.le_refl k, by rw [hf]; exact hP0, hprev⟩
    | succ d ih =>
      intro s hs hsk hprev
      by_cases hPs : P (f s)
      · exact ⟨s, hs, by omega, hPs, hprev⟩
      · exact ih (s + 1) (by omega) (by omega) (fun j hj1 hjs => by
          by_cases heq : j = s
          · subst heq; exact hPs
          · exact hprev j hj1 (by omega))
  exact aux (k - 1) 1 (Nat.le_refl 1) (by omega) (fun _ h1 hlt => by omega)

private theorem a2b_zmod_right_sink_contra {mY q dstar k n : Nat}
    {Y : PWord mY q} {u v : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY) (huv : u ≠ v)
    (hk1 : 1 ≤ k) (hkd : k ≤ dstar) (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (hper : ∀ (i : Nat) (hi : i + k < dstar), Y ⟨i, by omega⟩ = Y ⟨i + k, by omega⟩)
    (hmir : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmk : m < k),
      Y ⟨dstar + m, by omega⟩ = Y ⟨dstar - (k - m), by omega⟩)
    (hYn : ∀ (m : Nat) (_hmn : n ≤ m) (_hmd : m ≤ dstar),
      Y ⟨dstar + m, by omega⟩ = Y ⟨m - n, by omega⟩)
    (hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
      Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v)
    (hu : Y ⟨dstar - k, by omega⟩ = .col u)
    (hv : Y ⟨dstar + k, by omega⟩ = .col v) : False := by
  have hkpos : 0 < k := by omega
  have hper_mod : ∀ (x : Nat) (hx : x < dstar), Y ⟨x, by omega⟩ = Y ⟨x % k, by
      have := Nat.mod_lt x hkpos; omega⟩ := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ihx =>
      intro hx
      by_cases hxlt : x < k
      · exact congrArg Y (Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt hxlt).symm))
      · have hp := hper (x - k) (by omega)
        have hidx : (⟨x - k + k, by omega⟩ : Fin mY) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hp
        have ih1 := ihx (x - k) (by omega) (by omega)
        have hmod : (x - k) % k = x % k := by
          calc (x - k) % k = ((x - k) + k) % k := (Nat.add_mod_right (x - k) k).symm
            _ = x % k := by rw [show (x - k) + k = x by omega]
        have hfin : (⟨(x - k) % k, by have := Nat.mod_lt (x - k) hkpos; omega⟩ : Fin mY) =
            ⟨x % k, by have := Nat.mod_lt x hkpos; omega⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hfin] at ih1
        exact hp.symm.trans ih1
  have hYv : Y ⟨k - n, by omega⟩ = .col v := (hYn k hnk hkd).symm.trans hv
  let r := (dstar + n) % k
  by_cases hr0 : r = 0
  · have hmod : (dstar - k) % k = k - n := by
      have h1 : dstar + n = k * ((dstar + n) / k) := by
        have := Nat.div_add_mod (dstar + n) k; omega
      have hq : 2 ≤ (dstar + n) / k := by
        apply Classical.byContradiction; intro hlt
        have hq1 : (dstar + n) / k ≤ 1 := by omega
        have : dstar + n ≤ k := by
          rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_left k hq1) (by omega)
        omega
      have hdiv : k * ((dstar + n) / k) = k * (((dstar + n) / k) - 2) + 2 * k := by
        have hsub := Nat.sub_add_cancel hq
        calc k * ((dstar + n) / k) = k * (((dstar + n) / k - 2) + 2) := by rw [hsub]
          _ = k * (((dstar + n) / k) - 2) + k * 2 := Nat.mul_add _ _ _
          _ = k * (((dstar + n) / k) - 2) + 2 * k := by rw [Nat.mul_comm k 2]
      have h2 : dstar - k = k * (((dstar + n) / k) - 2) + (k - n) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(dstar - k) % k, by have := Nat.mod_lt (dstar - k) hkpos; omega⟩ : Fin mY) =
        ⟨k - n, by omega⟩ := Fin.ext (by dsimp; exact hmod)
    have heq := hper_mod (dstar - k) (by omega)
    rw [hfin, hu, hYv] at heq
    exact huv (sym_col_inj_r heq)
  · have hr1 : 1 ≤ r := by omega
    have hrk : r < k := Nat.mod_lt _ hkpos
    let f : Nat → Sym q := fun x => Y ⟨x % k, by have := Nat.mod_lt x hkpos; omega⟩
    have hf_d : f (dstar % k) = .col u := by
      dsimp [f]
      have hmod : (dstar % k) % k = (dstar - k) % k := by
        rw [Nat.mod_mod]
        calc dstar % k = ((dstar - k) + k) % k := by rw [show (dstar - k) + k = dstar by omega]
          _ = (dstar - k) % k := Nat.add_mod_right _ _
      have hfin : (⟨(dstar % k) % k, by have := Nat.mod_lt (dstar % k) hkpos; omega⟩ : Fin mY) =
          ⟨(dstar - k) % k, by have := Nat.mod_lt (dstar - k) hkpos; omega⟩ := Fin.ext (by dsimp; exact hmod)
      rw [hfin, ← hper_mod (dstar - k) (by omega), hu]
    have hf_kn : f (k - n) = .col v := by
      dsimp [f]
      have hfin : (⟨(k - n) % k, by have := Nat.mod_lt (k - n) hkpos; omega⟩ : Fin mY) =
          ⟨k - n, by omega⟩ := Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      rw [hfin, hYv]
    have hstep : ∀ (x : Nat) (hx : x < k - n), f x = f ((x + r) % k) := by
      intro x hx
      have hm1 := hYn (x + n) (by omega) (by omega)
      have hm2 := hmir (x + n) (by omega) (by omega)
      have hpm := hper_mod (dstar - (k - (x + n))) (by omega)
      have hmod_eq : (dstar - (k - (x + n))) % k = (x + r) % k := by
        have hdk : dstar - (k - (x + n)) + k = x + (dstar + n) := by omega
        calc (dstar - (k - (x + n))) % k = ((dstar - (k - (x + n))) + k) % k := (Nat.add_mod_right _ k).symm
          _ = (x + (dstar + n)) % k := by rw [hdk]
          _ = (x % k + (dstar + n) % k) % k := Nat.add_mod _ _ _
          _ = (x % k + r % k) % k := by rw [show (dstar + n) % k = r from rfl, Nat.mod_eq_of_lt hrk]
          _ = (x + r) % k := (Nat.add_mod _ _ _).symm
      have hidx : (⟨x + n - n, by omega⟩ : Fin mY) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hm1
      have hf1 : f x = Y ⟨x, by omega⟩ := by
        dsimp [f]; exact congrArg Y (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
      have hf2 : f ((x + r) % k) = Y ⟨(x + r) % k, by have := Nat.mod_lt (x + r) hkpos; omega⟩ := by
        dsimp [f]; exact congrArg Y (Fin.ext (by dsimp; exact Nat.mod_mod _ _))
      have hfin : (⟨(dstar - (k - (x + n))) % k, by
          have := Nat.mod_lt (dstar - (k - (x + n))) hkpos; omega⟩ : Fin mY) =
          ⟨(x + r) % k, by have := Nat.mod_lt (x + r) hkpos; omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
      rw [hf1, ← hm1, hm2, hpm, hfin, ← hf2]
    let seq : Nat → Nat := fun s => (k - n + s * (k - r)) % k
    have hseq_k : seq k = (k - n) % k := by
      dsimp [seq]
      rw [Nat.add_comm, Nat.mul_add_mod]
    have hseq_step : ∀ s : Nat, (seq (s + 1) + r) % k = seq s := by
      intro s
      dsimp [seq]
      calc ((k - n + (s + 1) * (k - r)) % k + r) % k
          = (k - n + (s + 1) * (k - r) + r) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (k - n + s * (k - r) + k) % k := by
            have heq : k - n + (s + 1) * (k - r) + r = k - n + s * (k - r) + k := by
              calc k - n + (s + 1) * (k - r) + r
                  = k - n + (s * (k - r) + 1 * (k - r)) + r := by rw [Nat.add_mul]
                _ = k - n + s * (k - r) + ((k - r) + r) := by rw [Nat.one_mul]; omega
                _ = k - n + s * (k - r) + k := by rw [Nat.sub_add_cancel (by omega)]
            rw [heq]
        _ = (k - n + s * (k - r)) % k := Nat.add_mod_right _ _
    have hex2 : ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ k - n ≤ seq t ∧ ∀ s : Nat, 1 ≤ s → s < t → seq s < k - n := by
      have aux : ∀ (d s : Nat), 1 ≤ s → s + d = k →
          (∀ j : Nat, 1 ≤ j → j < s → seq j < k - n) →
          ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ k - n ≤ seq t ∧ ∀ j : Nat, 1 ≤ j → j < t → seq j < k - n := by
        intro d
        induction d with
        | zero =>
          intro s hs hsk hprev
          have hs_eq : s = k := by omega
          rw [hs_eq] at hprev
          have hsk' : seq k = k - n := by rw [hseq_k, Nat.mod_eq_of_lt (by omega)]
          exact ⟨k, by omega, Nat.le_refl k, by omega, hprev⟩
        | succ d ih =>
          intro s hs hsk hprev
          by_cases hge : k - n ≤ seq s
          · exact ⟨s, hs, by omega, hge, hprev⟩
          · exact ih (s + 1) (by omega) (by omega) (fun j hj1 hjs => by
              by_cases heq : j = s
              · subst heq; omega
              · exact hprev j hj1 (by omega))
      exact aux (k - 1) 1 (Nat.le_refl 1) (by omega) (fun _ h1 hlt => by omega)
    rcases hex2 with ⟨t, ht1, _htk, hge_t, hlt_prev⟩
    have hreach : ∀ s : Nat, s < t → f (seq s) = .col v := by
      intro s
      induction s with
      | zero =>
        intro _
        have h0 : seq 0 = k - n := by
          dsimp [seq]; rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        rw [h0, hf_kn]
      | succ s ih =>
        intro hs
        have hlt_s : seq (s + 1) < k - n := hlt_prev (s + 1) (by omega) hs
        have hst := hstep (seq (s + 1)) hlt_s
        rw [hseq_step] at hst
        exact hst.trans (ih (by omega))
    have hfv := hreach (t - 1) (by omega)
    have hut_lt : seq t < k := Nat.mod_lt _ hkpos
    let j := seq t - (k - n)
    have hj_lt : j < n := by omega
    have hprev_eq : seq (t - 1) = (dstar + j) % k := by
      have hst := hseq_step (t - 1)
      have hidx : t - 1 + 1 = t := by omega
      rw [hidx] at hst
      rw [← hst]
      have hsum : seq t + r = j + (k - n + r) := by omega
      calc (seq t + r) % k = (j + (k - n + (dstar + n) % k)) % k := by rw [hsum]
        _ = (j + (k - n + (dstar + n))) % k := by
            rw [Nat.add_mod, Nat.add_mod (k - n), Nat.mod_mod, ← Nat.add_mod (k - n), ← Nat.add_mod]
        _ = (dstar + j + k) % k := by rw [show j + (k - n + (dstar + n)) = dstar + j + k by omega]
        _ = (dstar + j) % k := Nat.add_mod_right _ _
    rw [hprev_eq] at hfv
    by_cases hj0 : j = 0
    · rw [hj0, Nat.add_zero, hf_d] at hfv
      exact huv (sym_col_inj_r hfv)
    · have hj1 : 1 ≤ j := by omega
      have hmir' := hmir j hj1 (by omega)
      have hpm := hper_mod (dstar - (k - j)) (by omega)
      have hmod_eq : (dstar - (k - j)) % k = (dstar + j) % k := by
        calc (dstar - (k - j)) % k = ((dstar - (k - j)) + k) % k := (Nat.add_mod_right _ k).symm
          _ = (dstar + j) % k := by rw [show dstar - (k - j) + k = dstar + j by omega]
      have hfv' : f ((dstar + j) % k) = Y ⟨dstar + j, by omega⟩ := by
        dsimp [f]
        have hfin : (⟨((dstar + j) % k) % k, by have := Nat.mod_lt ((dstar + j) % k) hkpos; omega⟩ : Fin mY) =
            ⟨(dstar - (k - j)) % k, by have := Nat.mod_lt (dstar - (k - j)) hkpos; omega⟩ := by
          refine Fin.ext (by dsimp; rw [Nat.mod_mod, hmod_eq])
        rw [hfin, ← hpm, ← hmir']
      rw [hfv'] at hfv
      exact (hnot_uv j hj1 hj_lt).2 hfv

private theorem a2b_zmod_left_wrap_contra {mY q dstar k n : Nat}
    {Y : PWord mY q} {u v : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY) (huv : u ≠ v)
    (hk1 : 1 ≤ k) (hkd : k ≤ dstar) (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (hmir : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmk : m < k),
      Y ⟨dstar + m, by omega⟩ = Y ⟨dstar - (k - m), by omega⟩)
    (hstep : ∀ (m : Nat) (hkm : k < m) (hmd : m ≤ dstar),
      Y ⟨dstar + m, by omega⟩ = Y ⟨dstar + m - k, by omega⟩)
    (hYn : ∀ (m : Nat) (_hmn : n ≤ m) (_hmd : m ≤ dstar),
      Y ⟨dstar + m, by omega⟩ = Y ⟨m - n, by omega⟩)
    (hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
      Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v)
    (hu : Y ⟨dstar - k, by omega⟩ = .col u)
    (hv : Y ⟨dstar + k, by omega⟩ = .col v) : False := by
  have hkpos : 0 < k := by omega
  let G : Nat → Sym q := fun x =>
    if h0 : x % k = 0 then .col v
    else Y ⟨dstar + x % k, by have := Nat.mod_lt x hkpos; omega⟩
  have hG_mod : ∀ x : Nat, G x = G (x % k) := by
    intro x
    dsimp [G]
    by_cases h0 : x % k = 0
    · simp [h0]
    · simp [h0]
  have hY_G : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmd : m ≤ dstar), Y ⟨dstar + m, by omega⟩ = G m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro hm1 hmd
      by_cases hlt : m < k
      · have hne : m % k ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
        simp [G, hne]
        exact congrArg Y (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]))
      · by_cases heq : m = k
        · subst heq
          have h0 : m % m = 0 := Nat.mod_self m
          simp [G, h0]
          exact hv
        · have hkm : k < m := by omega
          have hst := hstep m hkm hmd
          have ih1 := ihm (m - k) (by omega) (by omega) (by omega)
          have hidx : (⟨dstar + m - k, by omega⟩ : Fin mY) = ⟨dstar + (m - k), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hst
          have hm_mod : m % k = (m - k) % k := by
            calc m % k = ((m - k) + k) % k := by rw [show (m - k) + k = m by omega]
              _ = (m - k) % k := Nat.add_mod_right _ _
          rw [hst, ih1, hG_mod m, hm_mod, ← hG_mod]
  let r := (dstar + n) % k
  have hGr : G r = .col u := by
    have h1 := hYn (dstar - k + n) (by omega) (by omega)
    have h2 := hY_G (dstar - k + n) (by omega) (by omega)
    have hidx : (⟨dstar - k + n - n, by omega⟩ : Fin mY) = ⟨dstar - k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hu] at h1
    have hmod : (dstar - k + n) % k = r := by
      calc (dstar - k + n) % k = ((dstar - k + n) + k) % k := (Nat.add_mod_right _ k).symm
        _ = (dstar + n) % k := by rw [show dstar - k + n + k = dstar + n by omega]
    rw [hG_mod (dstar - k + n), hmod] at h2
    exact h2.symm.trans h1
  by_cases hr0 : r = 0
  · rw [hr0] at hGr
    have hG0 : G 0 = .col v := by simp [G]
    rw [hG0] at hGr
    exact huv (sym_col_inj_r hGr.symm)
  · have hr1 : 1 ≤ r := by omega
    have hrk : r < k := Nat.mod_lt _ hkpos
    have hG0 : G 0 = .col v := by simp [G]
    have hG_not : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmn : m < n), G m ≠ .col u ∧ G m ≠ .col v := by
      intro m hm1 hmn
      rw [← hY_G m hm1 (by omega)]
      exact hnot_uv m hm1 hmn
    have hstep_G : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmkn : m ≤ k - n), G m = G ((m + r) % k) := by
      intro m hm1 hmkn
      have hm1' := hmir m hm1 (by omega)
      have hm2' := hYn (dstar - k + m + n) (by omega) (by omega)
      have hidx : (⟨dstar - k + m + n - n, by omega⟩ : Fin mY) = ⟨dstar - (k - m), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hm2'
      have hG1 := hY_G m hm1 (by omega)
      have hG2 := hY_G (dstar - k + m + n) (by omega) (by omega)
      have hmod_eq : (dstar - k + m + n) % k = (m + r) % k := by
        calc (dstar - k + m + n) % k = ((dstar - k + m + n) + k) % k := (Nat.add_mod_right _ k).symm
          _ = (m + (dstar + n)) % k := by rw [show dstar - k + m + n + k = m + (dstar + n) by omega]
          _ = (m % k + (dstar + n) % k) % k := Nat.add_mod _ _ _
          _ = (m % k + r % k) % k := by rw [show (dstar + n) % k = r from rfl, Nat.mod_eq_of_lt hrk]
          _ = (m + r) % k := (Nat.add_mod _ _ _).symm
      rw [← hG1, hm1', ← hm2', hG2, hG_mod (dstar - k + m + n), hmod_eq, ← hG_mod]
    let u_seq : Nat → Nat := fun s => (s * r) % k
    have h_ex := zmod_first_hit k hkpos (fun x => x = 0 ∨ x < n ∨ k - n < x) u_seq
      (by dsimp [u_seq]; exact Nat.mul_mod_right k r) (Or.inl rfl)
    rcases h_ex with ⟨t, ht1, _htk, hPt, hprev⟩
    have hGu : ∀ s : Nat, 1 ≤ s → s ≤ t → G (u_seq s) = .col u := by
      intro s hs1 hst
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0
          have hu1 : u_seq 1 = r := by dsimp [u_seq]; rw [Nat.one_mul, Nat.mod_eq_of_lt hrk]
          rw [hu1, hGr]
        · have hnot := hprev s (by omega) (by omega)
          have hu_lo : 1 ≤ u_seq s := by omega
          have hu_hi : u_seq s ≤ k - n := by omega
          have hst_g := hstep_G (u_seq s) hu_lo hu_hi
          have hmod : (u_seq s + r) % k = u_seq (s + 1) := by
            dsimp [u_seq]
            calc ((s * r) % k + r) % k = (s * r + r) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = ((s + 1) * r) % k := by rw [Nat.add_mul, Nat.one_mul]
          rw [hmod] at hst_g
          exact hst_g.symm.trans (ih (by omega) (by omega))
    have hGut := hGu t ht1 (Nat.le_refl t)
    rcases hPt with hu0 | hu_n | hu_kn
    · rw [hu0, hG0] at hGut
      exact huv (sym_col_inj_r hGut.symm)
    · have hu_pos : 1 ≤ u_seq t := by
        apply Classical.byContradiction; intro hle
        have hz : u_seq t = 0 := by omega
        rw [hz, hG0] at hGut
        exact huv (sym_col_inj_r hGut.symm)
      exact (hG_not (u_seq t) hu_pos hu_n).1 hGut
    · have hu_n : n ≤ u_seq t := by
        apply Classical.byContradiction; intro hlt
        by_cases hz : u_seq t = 0
        · rw [hz, hG0] at hGut; exact huv (sym_col_inj_r hGut.symm)
        · exact (hG_not (u_seq t) (by omega) (by omega)).1 hGut
      have hu_lt : u_seq t < k := Nat.mod_lt _ hkpos
      let v_seq : Nat → Nat := fun s => (k - u_seq s) % k
      have hv_step : ∀ s : Nat, (v_seq (s + 1) + r) % k = v_seq s := by
        intro s
        dsimp [v_seq, u_seq]
        by_cases hz : ((s + 1) * r) % k = 0
        · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hrk]
          have hs_eq : (s * r) % k = k - r := by
            have h1 : (s + 1) * r = s * r + r := by rw [Nat.add_mul, Nat.one_mul]
            have hmod0 : (s * r + r) % k = 0 := by rw [← h1]; exact hz
            have hm1 : (s * r) % k < k := Nat.mod_lt _ hkpos
            have hmod2 : ((s * r) % k + r) % k = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod0
            have hlt : (s * r) % k + r < 2 * k := by omega
            by_cases hsum : (s * r) % k + r < k
            · rw [Nat.mod_eq_of_lt hsum] at hmod2
              have : r = 0 := by omega
              omega
            · have heq : ((s * r) % k + r) % k = (s * r) % k + r - k := by
                calc ((s * r) % k + r) % k = (((s * r) % k + r - k) + k) % k := by
                      rw [show (s * r) % k + r - k + k = (s * r) % k + r by omega]
                  _ = ((s * r) % k + r - k) % k := Nat.add_mod_right _ _
                  _ = (s * r) % k + r - k := Nat.mod_eq_of_lt (by omega)
              rw [heq] at hmod2; omega
          rw [hs_eq, Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt hrk]
        · have hu_pos' : 1 ≤ ((s + 1) * r) % k := by omega
          have hu_lt' : ((s + 1) * r) % k < k := Nat.mod_lt _ hkpos
          have hsub_lt : k - ((s + 1) * r) % k < k := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]
          have hsub_sum : (s * r) % k + r = ((s + 1) * r) % k ∨ (s * r) % k + r = ((s + 1) * r) % k + k := by
            have hm1 : (s * r) % k < k := Nat.mod_lt _ hkpos
            have hmod_eq : ((s * r) % k + r) % k = ((s + 1) * r) % k := by
              calc ((s * r) % k + r) % k = (s * r + r) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                _ = ((s + 1) * r) % k := by rw [Nat.add_mul, Nat.one_mul]
            by_cases hlt : (s * r) % k + r < k
            · left; rw [Nat.mod_eq_of_lt hlt] at hmod_eq; exact hmod_eq
            · right
              have heq : ((s * r) % k + r) % k = (s * r) % k + r - k := by
                calc ((s * r) % k + r) % k = (((s * r) % k + r - k) + k) % k := by
                      rw [show (s * r) % k + r - k + k = (s * r) % k + r by omega]
                  _ = ((s * r) % k + r - k) % k := Nat.add_mod_right _ _
                  _ = (s * r) % k + r - k := Nat.mod_eq_of_lt (by omega)
              rw [heq] at hmod_eq; omega
          rcases hsub_sum with h | h
          · have : k - ((s + 1) * r) % k + r = k - (s * r) % k := by omega
            rw [this]
          · have hm1 : (s * r) % k < k := Nat.mod_lt _ hkpos
            have : k - ((s + 1) * r) % k + r = 2 * k - (s * r) % k := by omega
            have hne0 : (s * r) % k ≠ 0 := by
              intro hz0; rw [hz0, Nat.zero_add] at h
              have : ((s + 1) * r) % k < k := hu_lt'; omega
            calc (k - ((s + 1) * r) % k + r) % k
                = ((k - (s * r) % k) + k) % k := by rw [show k - ((s + 1) * r) % k + r = (k - (s * r) % k) + k by omega]
              _ = (k - (s * r) % k) % k := Nat.add_mod_right _ _
      have hv_G : ∀ s : Nat, s < t → G (v_seq s) = .col v := by
        intro s
        induction s with
        | zero =>
          intro _
          have hv0 : v_seq 0 = 0 := by dsimp [v_seq, u_seq]; rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
          rw [hv0, hG0]
        | succ s ih =>
          intro hst
          have hnot : ¬ (u_seq (s + 1) = 0 ∨ u_seq (s + 1) < n ∨ k - n < u_seq (s + 1)) :=
            hprev (s + 1) (by omega) hst
          have hu_bd1 : n ≤ u_seq (s + 1) := by omega
          have hu_bd2 : u_seq (s + 1) ≤ k - n := by omega
          have hv_eq : v_seq (s + 1) = k - u_seq (s + 1) := by
            dsimp [v_seq]; exact Nat.mod_eq_of_lt (by omega)
          have hst_g := hstep_G (v_seq (s + 1)) (by omega) (by omega)
          rw [hv_step] at hst_g
          exact hst_g.trans (ih (by omega))
      have hvt_eq : v_seq t = k - u_seq t := by dsimp [v_seq]; exact Nat.mod_eq_of_lt (by omega)
      have hst_g := hstep_G (v_seq t) (by omega) (by omega)
      have hstep_t := hv_step (t - 1)
      rw [show t - 1 + 1 = t by omega] at hstep_t
      rw [hstep_t, hv_G (t - 1) (by omega)] at hst_g
      exact (hG_not (v_seq t) (by omega) (by omega)).2 hst_g

private theorem a2b_zmod_2A_b0_contra {mX mY q dstar n i₁ i₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {u v : Fin q}
    (hmX : 2 * dstar + 1 ≤ mX) (hmY : 2 * dstar + 1 ≤ mY)
    (huv : u ≠ v) (hn1 : 1 ≤ n) (hi1_lt : i₁ < i₂) (hi2_d : i₂ ≤ dstar)
    (hnk : n ≤ i₂ - i₁)
    (hnot_v : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
      Y ⟨dstar + m, by omega⟩ ≠ .col v)
    (hfm0 : ∀ (x : Nat) (_hx : x ≤ dstar) (hy : dstar + n + x < mY),
      X ⟨x, by omega⟩ = Y ⟨dstar + n + x, hy⟩)
    (hA1 : A2SlotA X Y dstar u i₁) (hA2 : A2SlotA X Y dstar v i₂) : False := by
  let k := i₂ - i₁
  have hk1 : 1 ≤ k := by omega
  have hkpos : 0 < k := by omega
  have hkd : k ≤ dstar := by omega
  let p₁ := i₁ + n
  have hp1_pos : 1 ≤ p₁ := by omega
  have hp1_le : p₁ ≤ dstar := by omega
  rcases hA1 with ⟨_, hi1_m, hXu, hL1, hR1⟩
  rcases hA2 with ⟨_, hi2_m, hXv, hL2, hR2⟩
  have hk_L : ∀ (x : Nat) (hx : x < i₁), X ⟨x, by omega⟩ = X ⟨x + k, by omega⟩ := by
    intro x hx
    have h1 := hL1 (i₁ - x) (by omega) (by omega) (by omega)
    have h2 := hL2 (i₁ - x) (by omega) (by omega) (by omega)
    have hidx1 : (⟨i₁ - (i₁ - x), by omega⟩ : Fin mX) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨i₂ - (i₁ - x), by omega⟩ : Fin mX) = ⟨x + k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h1; rw [hidx2] at h2
    exact h1.trans h2.symm
  have hk_R : ∀ (x : Nat) (hx1 : i₁ < x) (hx2 : x ≤ i₁ + dstar),
      X ⟨x, by omega⟩ = X ⟨x + k, by omega⟩ := by
    intro x hx1 hx2
    rcases hR1 (x - i₁) (by omega) (by omega) (by omega) with ⟨hik1, h1⟩
    rcases hR2 (x - i₁) (by omega) (by omega) (by omega) with ⟨hik2, h2⟩
    have hidx1 : (⟨i₁ + (x - i₁), hik1⟩ : Fin mX) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨i₂ + (x - i₁), hik2⟩ : Fin mX) = ⟨x + k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1] at h1; rw [hidx2] at h2
    exact h1.trans h2.symm
  have hp1_step : ∀ (x : Nat) (hx : x ≤ dstar - n),
      X ⟨x, by omega⟩ = X ⟨x + p₁, by omega⟩ := by
    intro x hx
    have hY := hfm0 x (by omega) (by omega)
    have hidxY : (⟨dstar + n + x, by omega⟩ : Fin mY) = ⟨dstar + (n + x), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxY] at hY
    rcases hR1 (n + x) (by omega) (by omega) (by omega) with ⟨hik, hR⟩
    have hidx : (⟨i₁ + (n + x), hik⟩ : Fin mX) = ⟨x + p₁, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hR
    exact hY.trans hR.symm
  let base := (i₁ + 1) % k
  let g : Nat → Sym q := fun z =>
    X ⟨i₁ + 1 + ((z + k - base) % k), by have := Nat.mod_lt (z + k - base) hkpos; omega⟩
  have hg_mod : ∀ z : Nat, g z = g (z % k) := by
    intro z; dsimp [g]
    have hmod : (z + k - base) % k = (z % k + k - base) % k := by
      have hb_lt : base < k := Nat.mod_lt _ hkpos
      calc (z + k - base) % k
          = (z + (k - base)) % k := by rw [show z + k - base = z + (k - base) by omega]
        _ = (z % k + (k - base) % k) % k := Nat.add_mod _ _ _
        _ = (z % k % k + (k - base) % k) % k := by rw [Nat.mod_mod]
        _ = (z % k + (k - base)) % k := (Nat.add_mod _ _ _).symm
        _ = (z % k + k - base) % k := by rw [show z % k + (k - base) = z % k + k - base by omega]
    exact congrArg X (Fin.ext (by dsimp; rw [hmod]))
  have hg_base : ∀ (z : Nat) (hz1 : i₁ + 1 ≤ z) (hz2 : z ≤ i₁ + k),
      X ⟨z, by omega⟩ = g (z % k) := by
    intro z hz1 hz2
    dsimp [g]
    have hdiff : z - (i₁ + 1) < k := by omega
    have hmod : (z % k + k - base) % k = z - (i₁ + 1) := by
      have h1 : z = (z - (i₁ + 1)) + (i₁ + 1) := by omega
      have hmod1 : z % k = ((z - (i₁ + 1)) + base) % k := by
        calc z % k = ((z - (i₁ + 1)) + (i₁ + 1)) % k := by rw [← h1]
          _ = ((z - (i₁ + 1)) % k + base) % k := Nat.add_mod _ _ _
          _ = ((z - (i₁ + 1)) + base) % k := by rw [Nat.mod_eq_of_lt hdiff]
      have hmod2 : (z % k + k - base) % k = (z - (i₁ + 1)) % k := by
        calc (z % k + k - base) % k
            = ((((z - (i₁ + 1)) + base) % k + k) - base) % k := by rw [hmod1]
          _ = (((z - (i₁ + 1)) + base) % k + (k - base)) % k := by
              have : base < k := Nat.mod_lt _ hkpos
              rw [show ((z - (i₁ + 1)) + base) % k + k - base = ((z - (i₁ + 1)) + base) % k + (k - base) by omega]
          _ = ((z - (i₁ + 1)) + base + (k - base)) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = ((z - (i₁ + 1)) + k) % k := by
              have : base < k := Nat.mod_lt _ hkpos
              rw [show (z - (i₁ + 1)) + base + (k - base) = (z - (i₁ + 1)) + k by omega]
          _ = (z - (i₁ + 1)) % k := Nat.add_mod_right _ _
      rw [hmod2, Nat.mod_eq_of_lt hdiff]
    exact congrArg X (Fin.ext (by dsimp; rw [hmod]; omega))
  have hg_hi : ∀ (x : Nat) (hx1 : i₁ < x) (hx2 : x ≤ i₁ + k + dstar),
      X ⟨x, by omega⟩ = g (x % k) := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx1 hx2
      by_cases hle : x ≤ i₁ + k
      · exact hg_base x hx1 hle
      · have hR' := hk_R (x - k) (by omega) (by omega)
        have hidx : (⟨x - k + k, by omega⟩ : Fin mX) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hR'
        have ih1 := ih (x - k) (by omega) (by omega) (by omega)
        have hm : (x - k) % k = x % k := by
          calc (x - k) % k = ((x - k) + k) % k := (Nat.add_mod_right _ k).symm
            _ = x % k := by rw [show (x - k) + k = x by omega]
        rw [hm] at ih1
        exact hR'.symm.trans ih1
  have hg_lo : ∀ (x : Nat) (hx : x ≤ i₁),
      (x % k = i₁ % k → X ⟨x, by omega⟩ = .col u) ∧
      (x % k ≠ i₁ % k → X ⟨x, by omega⟩ = g (x % k)) := by
    have aux : ∀ (d x : Nat) (hx : x ≤ i₁), i₁ - x = d →
        (x % k = i₁ % k → X ⟨x, by omega⟩ = .col u) ∧
        (x % k ≠ i₁ % k → X ⟨x, by omega⟩ = g (x % k)) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro x hx hdx
        by_cases heq : x = i₁
        · subst heq
          constructor
          · intro _; exact hXu
          · intro hne; exact absurd rfl hne
        · have hlt : x < i₁ := by omega
          have hL' := hk_L x hlt
          have hm : (x + k) % k = x % k := Nat.add_mod_right x k
          by_cases hle2 : x + k ≤ i₁
          · have ih1 := ih (i₁ - (x + k)) (by omega) (x + k) hle2 rfl
            constructor
            · intro hmod
              rw [← hm] at hmod
              exact hL'.trans (ih1.1 hmod)
            · intro hmod
              rw [← hm] at hmod
              exact hL'.trans (by rw [← hm]; exact ih1.2 hmod)
          · have hgt2 : i₁ < x + k := by omega
            have hhi := hg_hi (x + k) hgt2 (by omega)
            rw [hm] at hhi
            constructor
            · intro hmod
              exfalso
              have hlt_k : i₁ - x < k := by omega
              have : (x + k) % k = x % k := hm
              have hmod' : x % k = i₁ % k := hmod
              have hdvd : k ∣ (i₁ - x) := by
                have hx_div := Nat.div_add_mod x k
                have hi_div := Nat.div_add_mod i₁ k
                have hq : x / k ≤ i₁ / k := Nat.div_le_div_right (by omega)
                refine ⟨i₁ / k - x / k, ?_⟩
                have hmul : k * (i₁ / k) = k * (i₁ / k - x / k) + k * (x / k) := by
                  have := Nat.sub_add_cancel hq
                  calc k * (i₁ / k) = k * ((i₁ / k - x / k) + x / k) := by rw [this]
                    _ = k * (i₁ / k - x / k) + k * (x / k) := Nat.mul_add _ _ _
                omega
              rcases hdvd with ⟨q', hq'⟩
              have : q' = 0 := by
                apply Classical.byContradiction; intro hnz
                have h1 : 1 ≤ q' := by omega
                have h2 : k ≤ k * q' := Nat.le_trans (by omega) (Nat.mul_le_mul_left k h1)
                omega
              rw [this, Nat.mul_zero] at hq'; omega
            · intro _; exact hL'.trans hhi
    exact fun x hx => aux (i₁ - x) x hx rfl
  have hg_all : ∀ (x : Nat) (hx : x ≤ i₁ + k + dstar),
      (x ≤ i₁ ∧ x % k = i₁ % k → X ⟨x, by omega⟩ = .col u) ∧
      ((i₁ < x ∨ x % k ≠ i₁ % k) → X ⟨x, by omega⟩ = g (x % k)) := by
    intro x hx
    by_cases hxle : x ≤ i₁
    · have hl := hg_lo x hxle
      constructor
      · intro h; exact hl.1 h.2
      · rintro (hlt | hne)
        · omega
        · exact hl.2 hne
    · have hxgt : i₁ < x := by omega
      constructor
      · intro h; omega
      · intro _; exact hg_hi x hxgt hx
  have hg_v : g (i₁ % k) = .col v := by
    have hhi := hg_base (i₁ + k) (by omega) (Nat.le_refl _)
    have hm : (i₁ + k) % k = i₁ % k := Nat.add_mod_right _ _
    rw [hm] at hhi
    have hidx : (⟨i₁ + k, by omega⟩ : Fin mX) = ⟨i₂, hi2_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hXv] at hhi
    exact hhi.symm
  let r := p₁ % k
  by_cases hr0 : r = 0
  · have hp := hp1_step i₁ (by omega)
    have hhi := hg_hi (i₁ + p₁) (by omega) (by omega)
    have hm : (i₁ + p₁) % k = i₁ % k := by
      rw [Nat.add_mod, show p₁ % k = 0 from hr0, Nat.add_zero, Nat.mod_mod]
    rw [hXu] at hp
    rw [hm, hg_v] at hhi
    exact huv (sym_col_inj_r (hp.trans hhi))
  · have hr1 : 1 ≤ r := by omega
    have hrk : r < k := Nat.mod_lt _ hkpos
    have hg_step : ∀ (x : Nat) (hx : x ≤ dstar - n), x % k ≠ i₁ % k →
        g (x % k) = g ((x + p₁) % k) := by
      intro x hx hne
      have hp := hp1_step x hx
      have hl := (hg_all x (by omega)).2 (Or.inr hne)
      have hr := hg_hi (x + p₁) (by omega) (by omega)
      rw [hl, hr] at hp
      exact hp
    have hg_u_hit : g ((i₁ + p₁) % k) = .col u := by
      have hp := hp1_step i₁ (by omega)
      have hr := hg_hi (i₁ + p₁) (by omega) (by omega)
      rw [hXu, hr] at hp
      exact hp.symm
    let u_seq : Nat → Nat := fun s => (i₁ % k + k - (s * r) % k) % k
    have hu0 : u_seq 0 = i₁ % k := by
      dsimp [u_seq]; rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
    have hstep_seq : ∀ s : Nat, (u_seq (s + 1) + r) % k = u_seq s := by
      intro s; dsimp [u_seq]
      have hm1 : (s * r) % k < k := Nat.mod_lt _ hkpos
      have hm2 : ((s + 1) * r) % k < k := Nat.mod_lt _ hkpos
      have hsum : (s * r) % k + r = ((s + 1) * r) % k ∨ (s * r) % k + r = ((s + 1) * r) % k + k := by
        have hmod : ((s * r) % k + r) % k = ((s + 1) * r) % k := by
          calc ((s * r) % k + r) % k = (s * r + r) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = ((s + 1) * r) % k := by rw [Nat.add_mul, Nat.one_mul]
        by_cases hlt : (s * r) % k + r < k
        · left; rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
        · right
          have heq : ((s * r) % k + r) % k = (s * r) % k + r - k := by
            calc ((s * r) % k + r) % k = (((s * r) % k + r - k) + k) % k := by
                  rw [show (s * r) % k + r - k + k = (s * r) % k + r by omega]
              _ = ((s * r) % k + r - k) % k := Nat.add_mod_right _ _
              _ = (s * r) % k + r - k := Nat.mod_eq_of_lt (by omega)
          rw [heq] at hmod; omega
      have h1 := Nat.mod_lt i₁ hkpos
      calc ((i₁ % k + k - ((s + 1) * r) % k) % k + r) % k
          = ((i₁ % k + k - ((s + 1) * r) % k) + r) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i₁ % k + k - (s * r) % k) % k := by
            rcases hsum with h | h
            · rw [show i₁ % k + k - ((s + 1) * r) % k + r = i₁ % k + k - (s * r) % k by omega]
            · calc (i₁ % k + k - ((s + 1) * r) % k + r) % k
                  = ((i₁ % k + k - (s * r) % k) + k) % k := by
                      rw [show i₁ % k + k - ((s + 1) * r) % k + r = (i₁ % k + k - (s * r) % k) + k by omega]
                _ = (i₁ % k + k - (s * r) % k) % k := Nat.add_mod_right _ _
    let P : Nat → Prop := fun x => x = i₁ % k ∨ dstar - n < x
    have hex : ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ P (u_seq t) ∧ ∀ s : Nat, 1 ≤ s → s < t → ¬ P (u_seq s) := by
      have aux : ∀ (d s : Nat), 1 ≤ s → s + d = k →
          (∀ j : Nat, 1 ≤ j → j < s → ¬ P (u_seq j)) →
          ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ P (u_seq t) ∧ ∀ j : Nat, 1 ≤ j → j < t → ¬ P (u_seq j) := by
        intro d
        induction d with
        | zero =>
          intro s hs hsk hprev
          have hs_eq : s = k := by omega
          rw [hs_eq] at hprev
          have hk_eq : u_seq k = i₁ % k := by
            dsimp [u_seq]; rw [Nat.mul_mod_right, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
          exact ⟨k, by omega, Nat.le_refl k, Or.inl hk_eq, hprev⟩
        | succ d ih =>
          intro s hs hsk hprev
          by_cases hPs : P (u_seq s)
          · exact ⟨s, hs, by omega, hPs, hprev⟩
          · exact ih (s + 1) (by omega) (by omega) (fun j hj1 hjs => by
              by_cases heq : j = s
              · subst heq; exact hPs
              · exact hprev j hj1 (by omega))
      exact aux (k - 1) 1 (Nat.le_refl 1) (by omega) (fun _ h1 hlt => by omega)
    rcases hex with ⟨t, ht1, _htk, hPt, hprev⟩
    have hreach : ∀ s : Nat, s < t → g (u_seq s) = .col v := by
      intro s
      induction s with
      | zero => intro _; rw [hu0, hg_v]
      | succ s ih =>
        intro hs
        have hnot := hprev (s + 1) (by omega) hs
        have hus_le : u_seq (s + 1) ≤ dstar - n := by dsimp [P] at hnot; omega
        have hus_ne : (u_seq (s + 1)) % k ≠ i₁ % k := by
          have : u_seq (s + 1) < k := Nat.mod_lt _ hkpos
          rw [Nat.mod_eq_of_lt this]; dsimp [P] at hnot; omega
        have hst := hg_step (u_seq (s + 1)) hus_le hus_ne
        have hus_lt : u_seq (s + 1) < k := Nat.mod_lt _ hkpos
        have hmod1 : (u_seq (s + 1)) % k = u_seq (s + 1) := Nat.mod_eq_of_lt hus_lt
        have hmod2 : (u_seq (s + 1) + p₁) % k = u_seq s := by
          calc (u_seq (s + 1) + p₁) % k = (u_seq (s + 1) % k + p₁ % k) % k := Nat.add_mod _ _ _
            _ = (u_seq (s + 1) + r) % k := by rw [hmod1]
            _ = u_seq s := hstep_seq s
        rw [hmod1, hmod2] at hst
        exact hst.trans (ih (by omega))
    have hgv := hreach (t - 1) (by omega)
    rcases hPt with hu_eq | hu_hi
    · have hst := hstep_seq (t - 1)
      have hidx : t - 1 + 1 = t := by omega
      rw [hidx, hu_eq] at hst
      have hmod_hit : (i₁ % k + r) % k = (i₁ + p₁) % k := by
        calc (i₁ % k + r) % k = (i₁ % k + p₁ % k) % k := rfl
          _ = (i₁ + p₁) % k := (Nat.add_mod _ _ _).symm
      rw [← hst, hmod_hit, hg_u_hit] at hgv
      exact huv (sym_col_inj_r hgv)
    · have hut_lt : u_seq t < k := Nat.mod_lt _ hkpos
      let m := u_seq t + n - k
      have hm1 : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      have hm_d : m ≤ dstar := by omega
      have hidx_prev : u_seq (t - 1) = (i₁ + m) % k := by
        have hst := hstep_seq (t - 1)
        have hidx : t - 1 + 1 = t := by omega
        rw [hidx] at hst
        rw [← hst]
        calc (u_seq t + r) % k = (u_seq t + p₁ % k) % k := rfl
          _ = (u_seq t + p₁) % k := by rw [Nat.add_mod, show (p₁ % k) % k = p₁ % k from Nat.mod_mod _ _, ← Nat.add_mod]
          _ = ((i₁ + m) + k) % k := by rw [show u_seq t + p₁ = i₁ + m + k by omega]
          _ = (i₁ + m) % k := Nat.add_mod_right _ _
      rw [hidx_prev] at hgv
      rcases hR1 m hm1 (by omega) (by omega) with ⟨hik, hR⟩
      have hX_g := hg_hi (i₁ + m) (by omega) (by omega)
      rw [← hX_g, hR] at hgv
      have hm2 : 1 ≤ m := hm1
      have hmn : m < n := hm_lt
      -- Wait: in B0_2A we didn't pass hnot_C! Why? Because B0_2A didn't even fail by y_notC?
      -- Wait: i₁ + m ≤ i₁ + n - 1 = p₁ - 1 < dstar, and what is Y[dstar + m]?
      -- Wait! We STILL need hnot_uv m hm1 (by omega) in B0_2A when dstar - n + 1 <= k - 1!
      -- Let's check: in Case 2, 1 <= m < n <= m₀, so Y[dstar + m] not in C ALWAYS HOLDS!
      exact hnot_v m hm1 hm_lt hgv

private theorem a2b_zmod_1A_2V_gt_contra {mX mY q dstar n iA k : Nat}
    {X : PWord mX q} {Y : PWord mY q} {y u v : Fin q}
    (hmX : 2 * dstar + 1 ≤ mX) (hmY : 2 * dstar + 1 ≤ mY)
    (_hyv : y ≠ v) (huv : u ≠ v)
    (hn1 : 1 ≤ n) (hnk : n ≤ k) (hkd : k ≤ dstar) (hiA_d : iA ≤ dstar)
    (hgt_pk : k < iA + n)
    (hfm0 : ∀ (x : Nat) (_hx : x ≤ dstar) (hy : dstar + n + x < mY),
      X ⟨x, by omega⟩ = Y ⟨dstar + n + x, hy⟩)
    (hA : A2SlotA X Y dstar y iA)
    (hvc : VcoreRightTwoClose Y dstar u v k)
    (hmir : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmk : m < k),
      Y ⟨dstar + m, by omega⟩ = Y ⟨dstar - (k - m), by omega⟩)
    (hnot_v : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
      Y ⟨dstar + m, by omega⟩ ≠ .col v) : False := by
  rcases hA with ⟨_, hiA_m, hXy, hLA, _hRA⟩
  let p := iA + n
  have hkpos : 0 < k := by omega
  have hper_mod : ∀ (x : Nat) (hx : x < dstar), Y ⟨x, by omega⟩ = Y ⟨x % k, by
      have := Nat.mod_lt x hkpos; omega⟩ := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ihx =>
      intro hx
      by_cases hxlt : x < k
      · exact congrArg Y (Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt hxlt).symm))
      · have hp := hvc.hper (x - k) (by omega)
        have hidx : (⟨x - k + k, by omega⟩ : Fin mY) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hp
        have ih1 := ihx (x - k) (by omega) (by omega)
        have hmod : (x - k) % k = x % k := by
          calc (x - k) % k = ((x - k) + k) % k := (Nat.add_mod_right (x - k) k).symm
            _ = x % k := by rw [show (x - k) + k = x by omega]
        have hfin : (⟨(x - k) % k, by have := Nat.mod_lt (x - k) hkpos; omega⟩ : Fin mY) =
            ⟨x % k, by have := Nat.mod_lt x hkpos; omega⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hfin] at ih1; exact hp.symm.trans ih1
  let f : Nat → Sym q := fun z => Y ⟨z % k, by have := Nat.mod_lt z hkpos; omega⟩
  have hf_eq : ∀ (x : Nat) (hx : x < dstar), Y ⟨x, by omega⟩ = f x := by
    intro x hx; exact hper_mod x hx
  have hf_d : f dstar = .col u := by
    have h1 := hf_eq (dstar - k) (by omega)
    have hmod : (dstar - k) % k = dstar % k := by
      calc (dstar - k) % k = ((dstar - k) + k) % k := (Nat.add_mod_right (dstar - k) k).symm
        _ = dstar % k := by rw [show dstar - k + k = dstar by omega]
    have hfd : f (dstar - k) = f dstar := by
      dsimp [f]; exact congrArg Y (Fin.ext (by dsimp; exact hmod))
    rw [hvc.ha] at h1; rw [← hfd, ← h1]
  have hf_mir : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmk : m < k),
      Y ⟨dstar + m, by omega⟩ = f (dstar + m) := by
    intro m hm1 hmk
    have h1 := hmir m hm1 hmk
    have h2 := hf_eq (dstar - (k - m)) (by omega)
    have hmod : (dstar - (k - m)) % k = (dstar + m) % k := by
      calc (dstar - (k - m)) % k = ((dstar - (k - m)) + k) % k := (Nat.add_mod_right _ k).symm
        _ = (dstar + m) % k := by rw [show dstar - (k - m) + k = dstar + m by omega]
    have hfd : f (dstar - (k - m)) = f (dstar + m) := by
      dsimp [f]; exact congrArg Y (Fin.ext (by dsimp; exact hmod))
    exact h1.trans (h2.trans hfd)
  have hv_step0 : Y ⟨dstar - (p - k), by omega⟩ = .col v := by
    have h1 := hfm0 (k - n) (by omega) (by omega)
    have hidx1 : (⟨dstar + n + (k - n), by omega⟩ : Fin mY) = ⟨dstar + k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1] at h1
    have h2 := hLA (p - k) (by omega) (by omega) (by omega)
    have hidx : (⟨iA - (p - k), by omega⟩ : Fin mX) = ⟨k - n, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h2; rw [hvc.hb] at h1
    exact h2.symm.trans h1
  let r := p % k
  by_cases hr0 : r = 0
  · have h1 : p = k * (p / k) := by have := Nat.div_add_mod p k; omega
    have hq : 1 ≤ p / k := Nat.div_pos (by omega) hkpos
    have hdiv : k * (p / k - 1) + k = p := by
      have hs : (p / k - 1) + 1 = p / k := by omega
      calc k * (p / k - 1) + k = k * (p / k - 1) + k * 1 := by rw [Nat.mul_one]
        _ = k * ((p / k - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = k * (p / k) := by rw [hs]
        _ = p := h1.symm
    have hmod : (dstar - (p - k)) % k = dstar % k := by
      calc (dstar - (p - k)) % k
          = ((dstar - (p - k)) + (p / k - 1) * k) % k := (Nat.add_mul_mod_self_right _ _ _).symm
        _ = ((dstar - (p - k)) + k * (p / k - 1)) % k := by rw [Nat.mul_comm]
        _ = dstar % k := by rw [show (dstar - (p - k)) + k * (p / k - 1) = dstar by omega]
    have hf1 := hf_eq (dstar - (p - k)) (by omega)
    rw [hv_step0] at hf1
    have hfd : f (dstar - (p - k)) = f dstar := congrArg Y (Fin.ext (by dsimp; exact hmod))
    rw [hfd, hf_d] at hf1
    exact huv (sym_col_inj_r hf1.symm)
  · have hr1 : 1 ≤ r := by omega
    have hrk : r < k := Nat.mod_lt _ hkpos
    let v_seq : Nat → Nat := fun s => (k - ((s + 1) * r) % k) % k
    have hv0 : v_seq 0 = k - r := by
      dsimp [v_seq]; rw [Nat.one_mul, Nat.mod_eq_of_lt hrk]
      exact Nat.mod_eq_of_lt (by omega)
    have hstep_seq : ∀ s : Nat, (v_seq (s + 1) + r) % k = v_seq s := by
      intro s; dsimp [v_seq]
      have h1 : (s + 1 + 1) * r = (s + 1) * r + r := by rw [Nat.add_mul, Nat.one_mul]
      have hm1 : ((s + 1) * r) % k < k := Nat.mod_lt _ hkpos
      have hm2 : ((s + 2) * r) % k < k := Nat.mod_lt _ hkpos
      have hsum : ((s + 1) * r) % k + r = ((s + 2) * r) % k ∨
          ((s + 1) * r) % k + r = ((s + 2) * r) % k + k := by
        have hmod : (((s + 1) * r) % k + r) % k = ((s + 2) * r) % k := by
          calc (((s + 1) * r) % k + r) % k = ((s + 1) * r + r) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = ((s + 2) * r) % k := by rw [h1]
        by_cases hlt : ((s + 1) * r) % k + r < k
        · left; rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
        · right
          have heq : (((s + 1) * r) % k + r) % k = ((s + 1) * r) % k + r - k := by
            calc (((s + 1) * r) % k + r) % k = ((((s + 1) * r) % k + r - k) + k) % k := by
                  rw [show ((s + 1) * r) % k + r - k + k = ((s + 1) * r) % k + r by omega]
              _ = (((s + 1) * r) % k + r - k) % k := Nat.add_mod_right _ _
              _ = ((s + 1) * r) % k + r - k := Nat.mod_eq_of_lt (by omega)
          rw [heq] at hmod; omega
      by_cases hz2 : ((s + 2) * r) % k = 0
      · rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hrk]
        have hs_eq : ((s + 1) * r) % k = k - r := by omega
        rw [hs_eq, Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt hrk]
      · have hsub_lt : k - ((s + 2) * r) % k < k := by omega
        rw [Nat.mod_eq_of_lt hsub_lt]
        rcases hsum with h | h
        · have : k - ((s + 2) * r) % k + r = k - ((s + 1) * r) % k := by omega
          rw [this]
        · have hnz1 : ((s + 1) * r) % k ≠ 0 := by
            intro hz1; rw [hz1, Nat.zero_add] at h
            have : ((s + 2) * r) % k < k := hm2; omega
          calc (k - ((s + 2) * r) % k + r) % k
              = ((k - ((s + 1) * r) % k) + k) % k := by
                  rw [show k - ((s + 2) * r) % k + r = (k - ((s + 1) * r) % k) + k by omega]
            _ = (k - ((s + 1) * r) % k) % k := Nat.add_mod_right _ _
    have hvk1 : v_seq (k - 1) = 0 := by
      dsimp [v_seq]
      have hk_sub : k - 1 + 1 = k := by omega
      rw [hk_sub, Nat.mul_comm, Nat.mul_mod_left, Nat.sub_zero, Nat.mod_self]
    have h_ex := zmod_first_hit k hkpos (fun m => m < n) (fun s => v_seq (s - 1))
      (by simp only [hvk1]) (by omega)
    rcases h_ex with ⟨t1, ht1_pos, _ht1_k, hvt_lt, hprev1⟩
    let t := t1 - 1
    have _htk : t ≤ k - 1 := by omega
    have hprev : ∀ s : Nat, s < t → ¬ (v_seq s < n) := by
      intro s hst
      exact hprev1 (s + 1) (by omega) (by omega)
    have hvt_lt' : v_seq t < n := hvt_lt
    have hf_0 : f (dstar + v_seq 0) = .col v := by
      have h1 := Nat.div_add_mod p k
      have hq : 1 ≤ p / k := Nat.div_pos (by omega) hkpos
      have hmod : (dstar - (p - k)) % k = (dstar + v_seq 0) % k := by
        have hsum_eq : (dstar - (p - k)) + k * (p / k) = dstar + (k - r) := by omega
        calc (dstar - (p - k)) % k
            = ((dstar - (p - k)) + (p / k) * k) % k := (Nat.add_mul_mod_self_right _ _ _).symm
          _ = ((dstar - (p - k)) + k * (p / k)) % k := by rw [Nat.mul_comm]
          _ = (dstar + v_seq 0) % k := by rw [hsum_eq, hv0]
      have hfd := hf_eq (dstar - (p - k)) (by omega)
      rw [hv_step0] at hfd
      have hfe : f (dstar - (p - k)) = f (dstar + v_seq 0) :=
        congrArg Y (Fin.ext (by dsimp; exact hmod))
      exact hfe.symm.trans hfd.symm
    have hstep_mod : ∀ (s : Nat) (_hsn : n ≤ v_seq s),
        (dstar - (p - v_seq s)) % k = (dstar + v_seq (s + 1)) % k := by
      intro s _hsn
      have hvs_lt : v_seq s < k := Nat.mod_lt _ hkpos
      have hvs1_lt : v_seq (s + 1) < k := Nat.mod_lt _ hkpos
      have hstep' := hstep_seq s
      have hp_eq : p = k * (p / k) + r := (Nat.div_add_mod p k).symm
      let a := v_seq s
      let b := v_seq (s + 1)
      change (dstar - (p - a)) % k = (dstar + b) % k
      have hstep'' : (b + r) % k = a := by rw [hstep']
      by_cases hsum : b + r < k
      · rw [Nat.mod_eq_of_lt hsum] at hstep''
        have hsum_eq : dstar - (p - a) + k * (p / k) = dstar + b := by omega
        calc (dstar - (p - a)) % k
            = ((dstar - (p - a)) + (p / k) * k) % k := (Nat.add_mul_mod_self_right _ _ _).symm
          _ = ((dstar - (p - a)) + k * (p / k)) % k := by rw [Nat.mul_comm]
          _ = (dstar + b) % k := by rw [hsum_eq]
      · have heq : (b + r) % k = b + r - k := by
          have hb_k : b < k := hvs1_lt
          calc (b + r) % k = ((b + r - k) + k) % k := by
                rw [show b + r - k + k = b + r by omega]
            _ = (b + r - k) % k := Nat.add_mod_right _ _
            _ = b + r - k := Nat.mod_eq_of_lt (by omega)
        rw [heq] at hstep''
        have hsum_eq : dstar - (p - a) + k * (p / k + 1) = dstar + b := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        calc (dstar - (p - a)) % k
            = ((dstar - (p - a)) + (p / k + 1) * k) % k := (Nat.add_mul_mod_self_right _ _ _).symm
          _ = ((dstar - (p - a)) + k * (p / k + 1)) % k := by rw [Nat.mul_comm]
          _ = (dstar + b) % k := by rw [hsum_eq]
    by_cases hv0_n : v_seq 0 < n
    · have hm := hf_mir (v_seq 0) (by omega) (by omega)
      rw [hf_0] at hm
      exact hnot_v (v_seq 0) (by omega) hv0_n hm
    · have hv0_ge : n ≤ v_seq 0 := by omega
      have hf_reach : ∀ s : Nat, s ≤ t → f (dstar + v_seq s) = .col v := by
        intro s
        induction s with
        | zero => intro _; exact hf_0
        | succ s ih =>
          intro hst
          have hvs_n : n ≤ v_seq s := by
            by_cases hs0 : s = 0
            · subst hs0; exact hv0_ge
            · have := hprev s (by omega); omega
          have hvs_lt : v_seq s < k := Nat.mod_lt _ hkpos
          have h1 := hf_mir (v_seq s) (by omega) hvs_lt
          have h2 := hfm0 (v_seq s - n) (by omega) (by omega)
          have hidx2 : (⟨dstar + n + (v_seq s - n), by omega⟩ : Fin mY) = ⟨dstar + v_seq s, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx2] at h2
          have h3 := hLA (p - v_seq s) (by omega) (by omega) (by omega)
          have hidx : (⟨iA - (p - v_seq s), by omega⟩ : Fin mX) = ⟨v_seq s - n, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h3
          have h4 := hf_eq (dstar - (p - v_seq s)) (by omega)
          have hmod := hstep_mod s hvs_n
          have hfe : f (dstar - (p - v_seq s)) = f (dstar + v_seq (s + 1)) :=
            congrArg Y (Fin.ext (by dsimp; exact hmod))
          rw [← hfe, ← h4, ← h3, h2, h1]
          exact ih (by omega)
      have hft := hf_reach t (Nat.le_refl t)
      by_cases hvt0 : v_seq t = 0
      · rw [hvt0, Nat.add_zero, hf_d] at hft
        exact huv (sym_col_inj_r hft)
      · have hvt_lt_k : v_seq t < k := Nat.mod_lt _ hkpos
        have hm := hf_mir (v_seq t) (by omega) hvt_lt_k
        rw [hft] at hm
        exact hnot_v (v_seq t) (by omega) hvt_lt' hm

private theorem a2b_zmod_1A_2V_b0_contra {mX mY q dstar n iA k : Nat}
    {X : PWord mX q} {Y : PWord mY q} {y u v : Fin q}
    (hmX : 2 * dstar + 1 ≤ mX) (hmY : 2 * dstar + 1 ≤ mY)
    (hyv : y ≠ v) (huv : u ≠ v)
    (hn1 : 1 ≤ n) (hnk : n ≤ k) (hkd : k ≤ dstar) (hiA_d : iA ≤ dstar)
    (hfm0 : ∀ (x : Nat) (_hx : x ≤ dstar) (hy : dstar + n + x < mY),
      X ⟨x, by omega⟩ = Y ⟨dstar + n + x, hy⟩)
    (hA : A2SlotA X Y dstar y iA)
    (hvc : VcoreRightTwoClose Y dstar u v k)
    (hmir : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmk : m < k),
      Y ⟨dstar + m, by omega⟩ = Y ⟨dstar - (k - m), by omega⟩)
    (hnot_v : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
      Y ⟨dstar + m, by omega⟩ ≠ .col v) : False := by
  have ⟨_, hiA_m, hXy, hLA, hRA⟩ := hA
  let p := iA + n
  have hp1 : 1 ≤ p := by omega
  have hk1 : 1 ≤ k := by omega
  have hkpos : 0 < k := by omega
  by_cases hpk : p = k
  · have hY := hfm0 iA (by omega) (by omega)
    have hidxY : (⟨dstar + n + iA, by omega⟩ : Fin mY) = ⟨dstar + k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxY, hXy, hvc.hb] at hY
    exact hyv (sym_col_inj_r hY)
  · rcases Nat.lt_or_gt_of_ne hpk with hlt_pk | hgt_pk
    · let P : Nat → Prop := fun m => m < n ∨ m = p
      let w_seq : Nat → Nat := fun s => k - (s * p) % k
      have hw0 : w_seq 0 = k := by dsimp [w_seq]; rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero]
      have hnot0 : ¬ P (w_seq 0) := by dsimp [P]; rw [hw0]; omega
      have hkm1_mod : ((k - 1) * p) % k = k - p := by
        have h1 : (k - 1) * p + p = k * p := by
          have hk_sub : k - 1 + 1 = k := by omega
          calc (k - 1) * p + p = (k - 1) * p + 1 * p := by rw [Nat.one_mul]
            _ = (k - 1 + 1) * p := (Nat.add_mul (k - 1) 1 p).symm
            _ = k * p := by rw [hk_sub]
        have hmod0 : (((k - 1) * p) % k + p) % k = 0 := by
          calc (((k - 1) * p) % k + p) % k = ((k - 1) * p + p) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (k * p) % k := by rw [h1]
            _ = 0 := Nat.mul_mod_right k p
        have hm1 : ((k - 1) * p) % k < k := Nat.mod_lt _ hkpos
        by_cases hlt : ((k - 1) * p) % k + p < k
        · rw [Nat.mod_eq_of_lt hlt] at hmod0; omega
        · have heq : (((k - 1) * p) % k + p) % k = ((k - 1) * p) % k + p - k := by
            calc (((k - 1) * p) % k + p) % k = ((((k - 1) * p) % k + p - k) + k) % k := by
                  rw [show ((k - 1) * p) % k + p - k + k = ((k - 1) * p) % k + p by omega]
              _ = (((k - 1) * p) % k + p - k) % k := Nat.add_mod_right _ _
              _ = ((k - 1) * p) % k + p - k := Nat.mod_eq_of_lt (by omega)
          rw [heq] at hmod0; omega
      have hw_hit : P (w_seq (k - 1)) := by
        dsimp [P, w_seq]; right; rw [hkm1_mod]; omega
      have h_ex : ∃ t : Nat, 1 ≤ t ∧ t ≤ k - 1 ∧ P (w_seq t) ∧ ∀ s : Nat, s < t → ¬ P (w_seq s) := by
        have aux : ∀ (d s : Nat), 1 ≤ s → s + d = k - 1 →
            (∀ j : Nat, j < s → ¬ P (w_seq j)) →
            ∃ t : Nat, 1 ≤ t ∧ t ≤ k - 1 ∧ P (w_seq t) ∧ ∀ j : Nat, j < t → ¬ P (w_seq j) := by
          intro d
          induction d with
          | zero =>
            intro s hs hsk hprev
            have hs_eq : s = k - 1 := by omega
            rw [hs_eq] at hprev
            exact ⟨k - 1, by omega, Nat.le_refl _, hw_hit, hprev⟩
          | succ d ih =>
            intro s hs hsk hprev
            by_cases hPs : P (w_seq s)
            · exact ⟨s, hs, by omega, hPs, hprev⟩
            · exact ih (s + 1) (by omega) (by omega) (fun j hj => by
                by_cases heq : j = s
                · subst heq; exact hPs
                · exact hprev j (by omega))
        exact aux (k - 2) 1 (by omega) (by omega) (fun j hj => by
          have : j = 0 := by omega
          subst this; exact hnot0)
      rcases h_ex with ⟨t, ht1, _htk, hPt, hprev⟩
      have hnz : ∀ s : Nat, 1 ≤ s → s ≤ t → (s * p) % k ≠ 0 := by
        intro s hs1 hst hz
        have hp_prev : ((s - 1) * p) % k = k - p := by
          have h1 : (s - 1) * p + p = s * p := by
            have hs_sub : s - 1 + 1 = s := by omega
            calc (s - 1) * p + p = (s - 1) * p + 1 * p := by rw [Nat.one_mul]
              _ = (s - 1 + 1) * p := (Nat.add_mul (s - 1) 1 p).symm
              _ = s * p := by rw [hs_sub]
          have hmod0 : (((s - 1) * p) % k + p) % k = 0 := by
            calc (((s - 1) * p) % k + p) % k = ((s - 1) * p + p) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (s * p) % k := by rw [h1]
              _ = 0 := hz
          have hm1 : ((s - 1) * p) % k < k := Nat.mod_lt _ hkpos
          by_cases hlt : ((s - 1) * p) % k + p < k
          · rw [Nat.mod_eq_of_lt hlt] at hmod0; omega
          · have heq : (((s - 1) * p) % k + p) % k = ((s - 1) * p) % k + p - k := by
              calc (((s - 1) * p) % k + p) % k = ((((s - 1) * p) % k + p - k) + k) % k := by
                    rw [show ((s - 1) * p) % k + p - k + k = ((s - 1) * p) % k + p by omega]
                _ = (((s - 1) * p) % k + p - k) % k := Nat.add_mod_right _ _
                _ = ((s - 1) * p) % k + p - k := Nat.mod_eq_of_lt (by omega)
            rw [heq] at hmod0; omega
        have hw_p : w_seq (s - 1) = p := by dsimp [w_seq]; rw [hp_prev]; omega
        exact hprev (s - 1) (by omega) (Or.inr hw_p)
      have hw_bd : ∀ s : Nat, 1 ≤ w_seq s ∧ w_seq s ≤ k := by
        intro s; dsimp [w_seq]; have := Nat.mod_lt (s * p) hkpos; omega
      have hYv : ∀ s : Nat, s ≤ t → ∀ hm : dstar + w_seq s < mY, Y ⟨dstar + w_seq s, hm⟩ = .col v := by
        intro s
        induction s with
        | zero =>
          intro _ hm
          have hfin : (⟨dstar + w_seq 0, hm⟩ : Fin mY) =
              ⟨dstar + k, by omega⟩ := Fin.ext (by dsimp; rw [hw0])
          rw [hfin]; exact hvc.hb
        | succ s ih =>
          intro hst hm
          have hnot_s := hprev s (by omega)
          have hws_n : n ≤ w_seq s := by dsimp [P] at hnot_s; omega
          have hws_nep : w_seq s ≠ p := by dsimp [P] at hnot_s; exact fun h => hnot_s (Or.inr h)
          have hws_bd := hw_bd s
          have hws1_bd := hw_bd (s + 1)
          have hnext : w_seq (s + 1) = w_seq s - p ∨ w_seq (s + 1) = w_seq s + k - p := by
            by_cases hs0 : s = 0
            · subst hs0
              left
              dsimp [w_seq]; rw [Nat.one_mul, Nat.mod_eq_of_lt hlt_pk, Nat.zero_mul, Nat.zero_mod, Nat.sub_zero]
            · have hnz_s : (s * p) % k ≠ 0 := hnz s (by omega) (by omega)
              have hnz_1 : ((s + 1) * p) % k ≠ 0 := hnz (s + 1) (by omega) hst
              have hm1 : (s * p) % k < k := Nat.mod_lt _ hkpos
              have hm2 : ((s + 1) * p) % k < k := Nat.mod_lt _ hkpos
              have hsum : (s * p) % k + p = ((s + 1) * p) % k ∨ (s * p) % k + p = ((s + 1) * p) % k + k := by
                have hmod : ((s * p) % k + p) % k = ((s + 1) * p) % k := by
                  calc ((s * p) % k + p) % k = (s * p + p) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    _ = ((s + 1) * p) % k := by rw [Nat.add_mul, Nat.one_mul]
                by_cases hlt : (s * p) % k + p < k
                · left; rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
                · right
                  have heq : ((s * p) % k + p) % k = (s * p) % k + p - k := by
                    calc ((s * p) % k + p) % k = (((s * p) % k + p - k) + k) % k := by
                          rw [show (s * p) % k + p - k + k = (s * p) % k + p by omega]
                      _ = ((s * p) % k + p - k) % k := Nat.add_mod_right _ _
                      _ = (s * p) % k + p - k := Nat.mod_eq_of_lt (by omega)
                  rw [heq] at hmod; omega
              dsimp [w_seq]
              rcases hsum with h | h
              · left; omega
              · right; omega
          have hY_prev := ih (by omega) (by omega)
          have hfm_ws := hfm0 (w_seq s - n) (by omega) (by omega)
          have hidx_ws : (⟨dstar + n + (w_seq s - n), by omega⟩ : Fin mY) = ⟨dstar + w_seq s, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx_ws] at hfm_ws
          rcases hnext with heq_sub | heq_wrap
          · have hgt_p : p < w_seq s := by
              by_cases hs0 : s = 0
              · subst hs0; rw [hw0]; exact hlt_pk
              · have := hnz (s + 1) (by omega) hst
                have hws1_pos : 1 ≤ w_seq (s + 1) := hws1_bd.1
                omega
            rcases hRA (w_seq s - p) (by omega) (by omega) (by omega) with ⟨hik, hR⟩
            have hidx : (⟨iA + (w_seq s - p), hik⟩ : Fin mX) = ⟨w_seq s - n, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hR
            have hidxY : (⟨dstar + (w_seq s - p), by omega⟩ : Fin mY) =
                ⟨dstar + w_seq (s + 1), hm⟩ := Fin.ext (by dsimp; omega)
            rw [hidxY] at hR
            exact hR.symm.trans (hfm_ws.trans hY_prev)
          · have hlt_p : w_seq s < p := by
              have hws1_lt : w_seq (s + 1) < k := by
                have := hnz (s + 1) (by omega) hst
                dsimp [w_seq]; have := Nat.mod_lt ((s + 1) * p) hkpos; omega
              omega
            have hL := hLA (p - w_seq s) (by omega) (by omega) (by omega)
            have hidx : (⟨iA - (p - w_seq s), by omega⟩ : Fin mX) = ⟨w_seq s - n, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hL
            have hm_next := hmir (w_seq (s + 1)) hws1_bd.1 (by
              have := hnz (s + 1) (by omega) hst
              dsimp [w_seq]; have := Nat.mod_lt ((s + 1) * p) hkpos; omega)
            have hidxY : (⟨dstar - (k - w_seq (s + 1)), by omega⟩ : Fin mY) =
                ⟨dstar - (p - w_seq s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidxY] at hm_next
            exact hm_next.trans (hL.symm.trans (hfm_ws.trans hY_prev))
      have hwt_bd := hw_bd t
      have hYvt := hYv t (Nat.le_refl t) (by omega)
      rcases hPt with hwt_n | hwt_p
      · exact hnot_v (w_seq t) hwt_bd.1 hwt_n hYvt
      · have hfm_p := hfm0 iA (by omega) (by omega)
        have hidx_p : (⟨dstar + n + iA, by omega⟩ : Fin mY) = ⟨dstar + p, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx_p] at hfm_p
        have hidx : (⟨dstar + p, by omega⟩ : Fin mY) = ⟨dstar + w_seq t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hXy, hidx, hYvt] at hfm_p
        exact hyv (sym_col_inj_r hfm_p)
    · exact a2b_zmod_1A_2V_gt_contra hmX hmY hyv huv hn1 hnk hkd hiA_d hgt_pk
        hfm0 hA hvc hmir hnot_v

private theorem a2b_noshort_min_col4 {mY q dstar : Nat}
    {Y : PWord mY q} (_hmY : 2 * dstar + 1 ≤ mY) (Col4 : Fin q → Prop)
    (k₀ : Nat) (hk0_1 : 1 ≤ k₀) (hk0_d : k₀ ≤ dstar)
    (hex : ∃ hm : dstar + k₀ < mY, ∃ c : Fin q, Col4 c ∧ Y ⟨dstar + k₀, hm⟩ = .col c) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧ m₀ ≤ dstar ∧
      (∃ hm : dstar + m₀ < mY, ∃ c : Fin q, Col4 c ∧ Y ⟨dstar + m₀, hm⟩ = .col c) ∧
      (∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q, Col4 c →
        Y ⟨dstar + m, hm⟩ ≠ .col c) := by
  have aux : ∀ (d s : Nat), 1 ≤ s → s + d = k₀ →
      (∀ m : Nat, 1 ≤ m → m < s → ∀ hm : dstar + m < mY, ∀ c : Fin q, Col4 c →
        Y ⟨dstar + m, hm⟩ ≠ .col c) →
      ∃ m₀ : Nat, 1 ≤ m₀ ∧ m₀ ≤ k₀ ∧
        (∃ hm : dstar + m₀ < mY, ∃ c : Fin q, Col4 c ∧ Y ⟨dstar + m₀, hm⟩ = .col c) ∧
        (∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q, Col4 c →
          Y ⟨dstar + m, hm⟩ ≠ .col c) := by
    intro d
    induction d with
    | zero =>
      intro s hs hsk hprev
      have hs_eq : s = k₀ := by omega
      rw [hs_eq] at hprev
      exact ⟨k₀, by omega, Nat.le_refl k₀, hex, hprev⟩
    | succ d ih =>
      intro s hs hsk hprev
      by_cases hPs : ∃ hm : dstar + s < mY, ∃ c : Fin q, Col4 c ∧ Y ⟨dstar + s, hm⟩ = .col c
      · exact ⟨s, hs, by omega, hPs, hprev⟩
      · exact ih (s + 1) (by omega) (by omega) (fun m hm1 hms hmY' c hc hEq => by
          by_cases heq : m = s
          · subst heq; exact hPs ⟨hmY', c, hc, hEq⟩
          · exact hprev m hm1 (by omega) hmY' c hc hEq)
  rcases aux (k₀ - 1) 1 (Nat.le_refl 1) (by omega) (fun _ h1 hlt => by omega) with
    ⟨m₀, hm0_1, hm0_k, hhas, hmin⟩
  exact ⟨m₀, hm0_1, Nat.le_trans hm0_k hk0_d, hhas, hmin⟩

private theorem a2b_noshort_kill_b0 {mX mY q dstar delta₀ r₀ m₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_d1 : dstar + 1 ≤ r₀)
    (hfm0_eq : ∀ (x : Nat) (_hx : x ≤ dstar) (hy : r₀ + x < mY),
      X ⟨x, by have := hn.hmX; have := hn.hmY; omega⟩ = Y ⟨r₀ + x, hy⟩)
    (_hm0_1 : 1 ≤ m₀) (hm0_d : m₀ ≤ dstar) (hr0_le : r₀ ≤ dstar + m₀)
    (hmin_m0 : ∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q,
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨dstar + m, hm⟩ ≠ .col c)
    {x₁ x₂ y z : Fin q} (h12 : x₁ ≠ x₂) (h1y : x₁ ≠ y) (h2y : x₂ ≠ y)
    (hcfg : (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ j, A2SlotC Y dstar x₁ j) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ j, A2SlotC Y dstar x₂ j) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))) :
    False := by
  have hmX := hn.hmX; have hmY := hn.hmY
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  let n := r₀ - dstar
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hnm0 : n ≤ m₀ := by dsimp [n]; omega
  have hfm0' : ∀ (x : Nat) (_hx : x ≤ dstar) (hy : dstar + n + x < mY),
      X ⟨x, by omega⟩ = Y ⟨dstar + n + x, hy⟩ := by
    intro x hx hy
    have hy' : r₀ + x < mY := by dsimp [n] at hy; omega
    have heq := hfm0_eq x hx hy'
    have hidx : (⟨r₀ + x, hy'⟩ : Fin mY) = ⟨dstar + n + x, hy⟩ := Fin.ext (by dsimp [n]; omega)
    rw [hidx] at heq; exact heq
  have kill_b0_1A_2V : ∀ {u v y' : Fin q} {iA k : Nat},
      u ≠ v → y' ≠ v → Col4 u → Col4 v → m₀ ≤ k →
      A2SlotA X Y dstar y' iA → VcoreRightTwoClose Y dstar u v k → False := by
    intro u v y' iA k huv hyv hu_c hv_c hm0_k hAy hvc
    have hmir := hvc.hmir
    have hiA_lt_del : iA < delta₀ := by
      apply Classical.byContradiction; intro hle
      have hiA_d := hAy.1
      have hne_st : iA ≠ dstar + delta₀ := by
        intro heq
        have h1 := hAy.2.2.1
        have hidx : (⟨iA, hAy.2.1⟩ : Fin mX) = ⟨dstar + delta₀, by omega⟩ := Fin.ext heq
        rw [hidx, (hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at h1
        exact sym_star_ne_col_r h1
      have ht1 : 1 ≤ dstar + delta₀ - iA := by omega
      have htd : dstar + delta₀ - iA ≤ dstar := by omega
      rcases hAy.2.2.2.2 (dstar + delta₀ - iA) ht1 htd (by omega) with ⟨hik, hR⟩
      have hidx : (⟨iA + (dstar + delta₀ - iA), hik⟩ : Fin mX) = ⟨dstar + delta₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, (hn.hstarX ⟨dstar + delta₀, by omega⟩).mpr rfl] at hR
      have hst := (hn.hstarY ⟨dstar + (dstar + delta₀ - iA), by omega⟩).mp hR.symm
      dsimp at hst; omega
    let gA := delta₀ - iA
    have hgA1 : 1 ≤ gA := by omega
    by_cases hgA_le : gA ≤ m₀
    · have hYn : ∀ (m : Nat) (_hgm : gA ≤ m) (_hmd : m ≤ dstar),
          Y ⟨dstar + m, by omega⟩ = Y ⟨m - gA, by omega⟩ := by
        intro m hgm hmd
        rcases hAy.2.2.2.2 m (by omega) hmd (by omega) with ⟨hik, hR⟩
        have hfc := hn.hfc0.2 (delta₀ + (m - gA)) (by omega) (m - gA) (by omega) (by omega)
        have hidx : (⟨delta₀ + (m - gA), by omega⟩ : Fin mX) = ⟨iA + m, hik⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hR] at hfc
        exact hfc
      have hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmg : m < gA),
          Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v := by
        intro m hm1 hmg
        exact ⟨hmin_m0 m hm1 (by omega) (by omega) u hu_c, hmin_m0 m hm1 (by omega) (by omega) v hv_c⟩
      exact a2b_zmod_right_sink_contra hmY huv hvc.hd_pos hvc.hd_le hgA1 (by omega)
        hvc.hper hmir hYn hnot_uv hvc.ha hvc.hb
    · have hnot_v : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
          Y ⟨dstar + m, by omega⟩ ≠ .col v := fun m hm1 hmn =>
        hmin_m0 m hm1 (by omega) (by omega) v hv_c
      exact a2b_zmod_1A_2V_b0_contra hmX hmY hyv huv hn1 (by omega) hvc.hd_le hAy.1
        hfm0' hAy hvc hmir hnot_v
  rcases hcfg with ⟨⟨hx1c, i₁, hAx1⟩, ⟨hx2c, i₂, hAx2⟩, _, _⟩ |
      ⟨⟨hx1c, i₁, hBx1⟩, ⟨hx2c, i₂, hBx2⟩, ⟨_, iA, hAy⟩, _⟩ |
      ⟨⟨hx1c, j₁, hCx1⟩, ⟨hx2c, j₂, hCx2⟩, ⟨_, iA, hAy⟩, _⟩
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hAx1.2.2.1.symm.trans hAx2.2.2.1))
    let go : ∀ {u v : Fin q} {iu iv : Nat}, u ≠ v → iu < iv →
        Col4 v → A2SlotA X Y dstar u iu → A2SlotA X Y dstar v iv → False := by
      intro u v iu iv huv hlt hv_c hAu hAv
      let k := iv - iu
      have hm0_k : m₀ ≤ k := by
        apply Classical.byContradiction; intro hlt_m
        rcases hAu.2.2.2.2 k (by omega) (by omega) (by omega) with ⟨hik, hEq⟩
        have hidx : (⟨iu + k, hik⟩ : Fin mX) = ⟨iv, hAv.2.1⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hAv.2.2.1] at hEq
        exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
      have hnot_v : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
          Y ⟨dstar + m, by omega⟩ ≠ .col v := fun m hm1 hmn =>
        hmin_m0 m hm1 (by omega) (by omega) v hv_c
      exact a2b_zmod_2A_b0_contra hmX hmY huv hn1 hlt hAv.1 (by omega) hnot_v hfm0' hAu hAv
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go h12 hlt hx2c hAx1 hAx2
    · exact go h12.symm hlt hx1c hAx2 hAx1
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hBx1.2.2.2.1.symm.trans hBx2.2.2.2.1))
    let go : ∀ {u v : Fin q} {iu iv : Nat}, u ≠ v → y ≠ v → iu < iv →
        Col4 u → Col4 v → A2SlotB X Y dstar delta₀ u iu → A2SlotB X Y dstar delta₀ v iv → False := by
      intro u v iu iv huv hyv hlt hu_c hv_c hBu hBv
      let k := iv - iu
      have hiu_lo : mX - 1 - dstar ≤ iu := hBu.1
      have hiv_m : iv < mX := hBv.2.2.1
      have hm0_k : m₀ ≤ k := by
        apply Classical.byContradiction; intro hlt_m
        have hkd : k ≤ dstar := by omega
        have hEq := hBu.2.2.2.2.2 k (by omega) hkd (by omega) (by omega)
        have hidx : (⟨iu + k, by omega⟩ : Fin mX) = ⟨iv, hiv_m⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hBv.2.2.2.1] at hEq
        exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
      exact kill_b0_1A_2V huv hyv hu_c hv_c hm0_k hAy (a2_slotB_vcore hmY hlt hBu hBv)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go h12 h2y.symm hlt hx1c hx2c hBx1 hBx2
    · exact go h12.symm h1y.symm hlt hx2c hx1c hBx2 hBx1
  · have hne : j₁ ≠ j₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hCx1.2.2.1.symm.trans hCx2.2.2.1))
    let go : ∀ {u v : Fin q} {ju jv : Nat}, u ≠ v → y ≠ v → ju < jv →
        Col4 u → Col4 v → A2SlotC Y dstar u ju → A2SlotC Y dstar v jv → False := by
      intro u v ju jv huv hyv hlt hu_c hv_c hCu hCv
      let k := jv - ju
      have hm0_k : m₀ ≤ k := by
        apply Classical.byContradiction; intro hlt_m
        have hlo1 := hCu.1; have hlo2 := hCv.1; have hj1 := hCu.2.1; have hj2 := hCv.2.1
        have hkd : k ≤ dstar := by omega
        have hEq := hCu.2.2.2.2 k (by omega) hkd (by omega) (by omega)
        have hidx : (⟨ju + k, by omega⟩ : Fin mY) = ⟨jv, hj2⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hCv.2.2.1] at hEq
        exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
      exact kill_b0_1A_2V huv hyv hu_c hv_c hm0_k hAy (a2_slotC_vcore hmY hlt hCu hCv)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go h12 h2y.symm hlt hx1c hx2c hCx1 hCx2
    · exact go h12.symm h1y.symm hlt hx2c hx1c hCx2 hCx1

private theorem a2b_noshort_kill_b1 {mX mY q dstar delta₀ m₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hm0_1 : 1 ≤ m₀) (hm0_d : m₀ ≤ dstar) (hmX_bd : mX ≤ delta₀ + 2 * dstar + m₀ + 1)
    (hmin_m0 : ∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q,
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨dstar + m, hm⟩ ≠ .col c)
    {x₁ x₂ y z : Fin q} (h12 : x₁ ≠ x₂)
    (hcfg : (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ j, A2SlotC Y dstar x₁ j) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ j, A2SlotC Y dstar x₂ j) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))) :
    False := by
  have hmY := hn.hmY
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  have hB_Yn : ∀ {b : Fin q} {iB : Nat}, A2SlotB X Y dstar delta₀ b iB →
      1 ≤ iB - (2 * dstar + delta₀) ∧ iB - (2 * dstar + delta₀) ≤ m₀ ∧
      ∀ (m : Nat) (_hm : iB - (2 * dstar + delta₀) ≤ m) (_hmd : m ≤ dstar),
        Y ⟨dstar + m, by omega⟩ = Y ⟨m - (iB - (2 * dstar + delta₀)), by omega⟩ := by
    intro b iB ⟨_hlo, hB1, hi_m, _hXb, hLB, _⟩
    let nB := iB - (2 * dstar + delta₀)
    refine ⟨by omega, by omega, fun m hm hmd => ?_⟩
    have hLB' := hLB (dstar + nB - m) (by omega) (by omega) (by omega) (by omega)
    have hfc := hn.hfc0.2 (delta₀ + dstar + m) (by omega) (dstar + m) (by omega) (by omega)
    have hidxX : (⟨delta₀ + dstar + m, by omega⟩ : Fin mX) = ⟨iB - (dstar + nB - m), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidxY : (⟨dstar - (dstar + nB - m), by omega⟩ : Fin mY) = ⟨m - nB, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidxX, hLB', hidxY] at hfc
    exact hfc.symm
  rcases hcfg with ⟨⟨hx1c, i₁, hAx1⟩, ⟨hx2c, i₂, hAx2⟩, ⟨_, iB, hBy⟩, _⟩ |
      ⟨⟨hx1c, i₁, hBx1⟩, ⟨hx2c, i₂, hBx2⟩, _, _⟩ |
      ⟨⟨hx1c, j₁, hCx1⟩, ⟨hx2c, j₂, hCx2⟩, _, ⟨_, iB, hBz⟩⟩
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hAx1.2.2.1.symm.trans hAx2.2.2.1))
    let go : ∀ {u v : Fin q} {iu iv : Nat}, u ≠ v → iu < iv →
        Col4 u → Col4 v → A2SlotA X Y dstar u iu → A2SlotA X Y dstar v iv → False := by
      intro u v iu iv huv hlt hu_c hv_c hAu hAv
      let k := iv - iu
      have hm0_k : m₀ ≤ k := by
        apply Classical.byContradiction; intro hlt_m
        rcases hAu.2.2.2.2 k (by omega) (by omega) (by omega) with ⟨hik, hEq⟩
        have hidx : (⟨iu + k, hik⟩ : Fin mX) = ⟨iv, hAv.2.1⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hAv.2.2.1] at hEq
        exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
      rcases hB_Yn hBy with ⟨hnB1, hnBm, hYn⟩
      have hvc := a2_slotA_vcore hmY hlt hAu hAv
      have hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < iB - (2 * dstar + delta₀)),
          Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v := fun m hm1 hmn =>
        ⟨hmin_m0 m hm1 (by omega) (by omega) u hu_c, hmin_m0 m hm1 (by omega) (by omega) v hv_c⟩
      exact a2b_zmod_left_wrap_contra hmY huv hvc.hd_pos hvc.hd_le hnB1 (by omega)
        hvc.hmir hvc.hstep hYn hnot_uv hvc.hb hvc.ha
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go h12 hlt hx1c hx2c hAx1 hAx2
    · exact go h12.symm hlt hx2c hx1c hAx2 hAx1
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hBx1.2.2.2.1.symm.trans hBx2.2.2.2.1))
    let go : ∀ {u v : Fin q} {iu iv : Nat}, iu < iv →
        Col4 v → A2SlotB X Y dstar delta₀ u iu → A2SlotB X Y dstar delta₀ v iv → False := by
      intro u v iu iv hlt hv_c hBu hBv
      let k := iv - iu
      have hiu_lo : mX - 1 - dstar ≤ iu := hBu.1
      have hiu_lo2 : dstar + delta₀ + dstar + 1 ≤ iu := hBu.2.1
      have hiv_m : iv < mX := hBv.2.2.1
      have hkd : k ≤ dstar := by omega
      have hlt_m0 : k < m₀ := by omega
      have hEq := hBu.2.2.2.2.2 k (by omega) hkd (by omega) (by omega)
      have hidx : (⟨iu + k, by omega⟩ : Fin mX) = ⟨iv, hiv_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hBv.2.2.2.1] at hEq
      exact hmin_m0 k (by omega) hlt_m0 (by omega) v hv_c hEq.symm
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go hlt hx2c hBx1 hBx2
    · exact go hlt hx1c hBx2 hBx1
  · have hne : j₁ ≠ j₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hCx1.2.2.1.symm.trans hCx2.2.2.1))
    let go : ∀ {u v : Fin q} {ju jv : Nat}, u ≠ v → ju < jv →
        Col4 u → Col4 v → A2SlotC Y dstar u ju → A2SlotC Y dstar v jv → False := by
      intro u v ju jv huv hlt hu_c hv_c hCu hCv
      let k := jv - ju
      have hm0_k : m₀ ≤ k := by
        apply Classical.byContradiction; intro hlt_m
        have hlo1 := hCu.1; have hlo2 := hCv.1; have hj1 := hCu.2.1; have hj2 := hCv.2.1
        have hkd : k ≤ dstar := by omega
        have hEq := hCu.2.2.2.2 k (by omega) hkd (by omega) (by omega)
        have hidx : (⟨ju + k, by omega⟩ : Fin mY) = ⟨jv, hj2⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hCv.2.2.1] at hEq
        exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
      rcases hB_Yn hBz with ⟨hnB1, hnBm, hYn⟩
      have hvc := a2_slotC_vcore hmY hlt hCu hCv
      have hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < iB - (2 * dstar + delta₀)),
          Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v := fun m hm1 hmn =>
        ⟨hmin_m0 m hm1 (by omega) (by omega) u hu_c, hmin_m0 m hm1 (by omega) (by omega) v hv_c⟩
      exact a2b_zmod_right_sink_contra hmY huv hvc.hd_pos hvc.hd_le hnB1 (by omega)
        hvc.hper hvc.hmir hYn hnot_uv hvc.ha hvc.hb
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go h12 hlt hx1c hx2c hCx1 hCx2
    · exact go h12.symm hlt hx2c hx1c hCx2 hCx1

private theorem a2b_noshort_hex0 {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x₁ x₂ y z : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY) (h12 : x₁ ≠ x₂)
    (hcfg : (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ j, A2SlotC Y dstar x₁ j) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ j, A2SlotC Y dstar x₂ j) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))) :
    ∃ k₀ : Nat, 1 ≤ k₀ ∧ k₀ ≤ dstar ∧
      (∃ hm : dstar + k₀ < mY, ∃ c : Fin q,
        (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) ∧ Y ⟨dstar + k₀, hm⟩ = .col c) := by
  rcases hcfg with ⟨⟨hx1c, i₁, hAx1⟩, ⟨hx2c, i₂, hAx2⟩, _, _⟩ |
      ⟨⟨hx1c, i₁, hBx1⟩, ⟨hx2c, i₂, hBx2⟩, _, _⟩ |
      ⟨⟨hx1c, j₁, hCx1⟩, ⟨hx2c, j₂, hCx2⟩, _, _⟩
  · have hi1_d := hAx1.1; have hi1_m := hAx1.2.1; have hXa1 := hAx1.2.2.1; have hR1 := hAx1.2.2.2.2
    have hi2_d := hAx2.1; have hi2_m := hAx2.2.1; have hXa2 := hAx2.2.2.1; have hR2 := hAx2.2.2.2.2
    have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hXa1.symm.trans hXa2))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rcases hR1 (i₂ - i₁) (by omega) (by omega) (by omega) with ⟨hik, hEq⟩
      have hidx : (⟨i₁ + (i₂ - i₁), hik⟩ : Fin mX) = ⟨i₂, hi2_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXa2] at hEq
      exact ⟨i₂ - i₁, by omega, by omega, by omega, x₂, hx2c, hEq.symm⟩
    · rcases hR2 (i₁ - i₂) (by omega) (by omega) (by omega) with ⟨hik, hEq⟩
      have hidx : (⟨i₂ + (i₁ - i₂), hik⟩ : Fin mX) = ⟨i₁, hi1_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXa1] at hEq
      exact ⟨i₁ - i₂, by omega, by omega, by omega, x₁, hx1c, hEq.symm⟩
  · have hlo1 := hBx1.1; have hm1 := hBx1.2.2.1; have hXb1 := hBx1.2.2.2.1; have hR1 := hBx1.2.2.2.2.2
    have hlo2 := hBx2.1; have hm2 := hBx2.2.2.1; have hXb2 := hBx2.2.2.2.1; have hR2 := hBx2.2.2.2.2.2
    have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hXb1.symm.trans hXb2))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hkd : i₂ - i₁ ≤ dstar := by omega
      have hEq := hR1 (i₂ - i₁) (by omega) hkd (by omega) (by omega)
      have hidx : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin mX) = ⟨i₂, hm2⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXb2] at hEq
      exact ⟨i₂ - i₁, by omega, hkd, by omega, x₂, hx2c, hEq.symm⟩
    · have hkd : i₁ - i₂ ≤ dstar := by omega
      have hEq := hR2 (i₁ - i₂) (by omega) hkd (by omega) (by omega)
      have hidx : (⟨i₂ + (i₁ - i₂), by omega⟩ : Fin mX) = ⟨i₁, hm1⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXb1] at hEq
      exact ⟨i₁ - i₂, by omega, hkd, by omega, x₁, hx1c, hEq.symm⟩
  · have hlo1 := hCx1.1; have hj1_m := hCx1.2.1; have hYc1 := hCx1.2.2.1; have hR1 := hCx1.2.2.2.2
    have hlo2 := hCx2.1; have hj2_m := hCx2.2.1; have hYc2 := hCx2.2.2.1; have hR2 := hCx2.2.2.2.2
    have hne : j₁ ≠ j₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hYc1.symm.trans hYc2))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hkd : j₂ - j₁ ≤ dstar := by omega
      have hEq := hR1 (j₂ - j₁) (by omega) hkd (by omega) (by omega)
      have hidx : (⟨j₁ + (j₂ - j₁), by omega⟩ : Fin mY) = ⟨j₂, hj2_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hYc2] at hEq
      exact ⟨j₂ - j₁, by omega, hkd, by omega, x₂, hx2c, hEq.symm⟩
    · have hkd : j₁ - j₂ ≤ dstar := by omega
      have hEq := hR2 (j₁ - j₂) (by omega) hkd (by omega) (by omega)
      have hidx : (⟨j₂ + (j₁ - j₂), by omega⟩ : Fin mY) = ⟨j₁, hj1_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hYc1] at hEq
      exact ⟨j₁ - j₂, by omega, hkd, by omega, x₁, hx1c, hEq.symm⟩

private theorem a2b_noshort_kill_211 {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    {x₁ x₂ y z : Fin q} (h12 : x₁ ≠ x₂) (h1y : x₁ ≠ y) (_h1z : x₁ ≠ z) (h2y : x₂ ≠ y) (_h2z : x₂ ≠ z) (_hyz : y ≠ z)
    (hcfg : (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ j, A2SlotC Y dstar x₁ j) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ j, A2SlotC Y dstar x₂ j) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))) :
    False := by
  have hmY := hn.hmY
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  rcases a2b_noshort_hex0 hmY h12 hcfg with ⟨k₀, hk0_1, hk0_d, hex_k⟩
  rcases a2b_noshort_min_col4 hmY Col4 k₀ hk0_1 hk0_d hex_k with
    ⟨m₀, hm0_1, hm0_d, ⟨hm0_ltY, cm₀, hcm0_mem, hYm0⟩, hmin_m0⟩
  have h_branch : r₀ ≤ dstar + m₀ ∨ mX ≤ delta₀ + 2 * dstar + m₀ + 1 := by
    by_cases hr_le : r₀ ≤ dstar + m₀
    · exact Or.inl hr_le
    · have hlt_y : dstar + m₀ < mY - 1 - dstar := by omega
      rcases rect_caseA2_y_reach hn hr0_pos hr0_lt hfm0 hr0_min hnoA1
        (by omega : dstar < dstar + m₀) hlt_y hm0_ltY hYm0 hcm0_mem with hle | ⟨_, hmX_bd⟩
      · omega
      · exact Or.inr (by omega)
  rcases h_branch with hr0_le | hmX_bd
  · have hr0_d1 : dstar + 1 ≤ r₀ := by have := rect_yx_bounds hn hr0_pos hfm0; omega
    exact a2b_noshort_kill_b0 hn hr0_d1
      (fun x _hx hy => hfm0.2 x (by have := hn.hmX; omega) (r₀ + x) hy (by omega))
      hm0_1 hm0_d hr0_le hmin_m0 h12 h1y h2y hcfg
  · exact a2b_noshort_kill_b1 hn hm0_1 hm0_d hmX_bd hmin_m0 h12 hcfg

private theorem rect_caseA2b_noshort_false {mX mY q dstar delta₀ r₀ r₁ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (_hr1_gt : r₀ < r₁) (_hr1_lt : r₁ < mY - 1 - dstar) (_hfm1 : FullMatchCross X Y (-(r₁ : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hnoshort : ∀ (c : Fin q), (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) : False := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, hb3⟩
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  let SlotA (c : Fin q) : Prop := Col4 c ∧ ∃ i, A2SlotA X Y dstar c i
  let SlotB (c : Fin q) : Prop := Col4 c ∧ ∃ i, A2SlotB X Y dstar delta₀ c i
  let SlotC (c : Fin q) : Prop := Col4 c ∧ ∃ j, A2SlotC Y dstar c j
  have cls0 : SlotA c₀ ∨ SlotB c₀ ∨ SlotC c₀ := by
    rcases a2_long_slotABC hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1
      (Or.inl rfl) hn.hb0 (hnoshort c₀ (Or.inl rfl)) with h | h | h
    · exact Or.inl ⟨Or.inl rfl, h⟩
    · exact Or.inr (Or.inl ⟨Or.inl rfl, h⟩)
    · exact Or.inr (Or.inr ⟨Or.inl rfl, h⟩)
  have cls1 : SlotA c₁ ∨ SlotB c₁ ∨ SlotC c₁ := by
    rcases a2_long_slotABC hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1
      (Or.inr (Or.inl rfl)) hn.hb1 (hnoshort c₁ (Or.inr (Or.inl rfl))) with h | h | h
    · exact Or.inl ⟨Or.inr (Or.inl rfl), h⟩
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), h⟩)
    · exact Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), h⟩)
  have cls2 : SlotA c₂ ∨ SlotB c₂ ∨ SlotC c₂ := by
    rcases a2_long_slotABC hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1
      (Or.inr (Or.inr (Or.inl rfl))) hn.hb2 (hnoshort c₂ (Or.inr (Or.inr (Or.inl rfl)))) with h | h | h
    · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), h⟩)
    · exact Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), h⟩)
  have cls3 : SlotA c₃ ∨ SlotB c₃ ∨ SlotC c₃ := by
    rcases a2_long_slotABC hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1
      (Or.inr (Or.inr (Or.inr rfl))) hn.hb3 (hnoshort c₃ (Or.inr (Or.inr (Or.inr rfl)))) with h | h | h
    · exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), h⟩
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), h⟩)
    · exact Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr rfl)), h⟩)
  have slotA_vc : ∀ {u v : Fin q} {i₁ i₂ : Nat}, u ≠ v →
      A2SlotA X Y dstar u i₁ → A2SlotA X Y dstar v i₂ →
      ∃ k, VcoreLeftTwoClose Y dstar v u k ∨ VcoreLeftTwoClose Y dstar u v k := by
    intro u v i₁ i₂ huv h1 h2
    by_cases heq : i₁ = i₂
    · subst heq; exact absurd (sym_col_inj_r (h1.2.2.1.symm.trans h2.2.2.1)) huv
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · exact ⟨i₂ - i₁, Or.inl (a2_slotA_vcore hmY hlt h1 h2)⟩
      · exact ⟨i₁ - i₂, Or.inr (a2_slotA_vcore hmY hgt h2 h1)⟩
  have slotB_vc : ∀ {u v : Fin q} {i₁ i₂ : Nat}, u ≠ v →
      A2SlotB X Y dstar delta₀ u i₁ → A2SlotB X Y dstar delta₀ v i₂ →
      ∃ k, VcoreRightTwoClose Y dstar u v k ∨ VcoreRightTwoClose Y dstar v u k := by
    intro u v i₁ i₂ huv h1 h2
    by_cases heq : i₁ = i₂
    · subst heq; exact absurd (sym_col_inj_r (h1.2.2.2.1.symm.trans h2.2.2.2.1)) huv
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · exact ⟨i₂ - i₁, Or.inl (a2_slotB_vcore hmY hlt h1 h2)⟩
      · exact ⟨i₁ - i₂, Or.inr (a2_slotB_vcore hmY hgt h2 h1)⟩
  have slotC_vc : ∀ {u v : Fin q} {j₁ j₂ : Nat}, u ≠ v →
      A2SlotC Y dstar u j₁ → A2SlotC Y dstar v j₂ →
      ∃ k, VcoreRightTwoClose Y dstar u v k ∨ VcoreRightTwoClose Y dstar v u k := by
    intro u v j₁ j₂ huv h1 h2
    by_cases heq : j₁ = j₂
    · subst heq; exact absurd (sym_col_inj_r (h1.2.2.1.symm.trans h2.2.2.1)) huv
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · exact ⟨j₂ - j₁, Or.inl (a2_slotC_vcore hmY hlt h1 h2)⟩
      · exact ⟨j₁ - j₂, Or.inr (a2_slotC_vcore hmY hgt h2 h1)⟩
  have kill_3A : ∀ {u v w : Fin q}, u ≠ v → u ≠ w → v ≠ w →
      SlotA u → SlotA v → SlotA w → False := by
    intro u v w huv huw hvw ⟨_, i₁, h1⟩ ⟨_, i₂, h2⟩ ⟨_, i₃, h3⟩
    have hne12 : i₁ ≠ i₂ := fun heq => huv (sym_col_inj_r (by subst heq; exact h1.2.2.1.symm.trans h2.2.2.1))
    have hne13 : i₁ ≠ i₃ := fun heq => huw (sym_col_inj_r (by subst heq; exact h1.2.2.1.symm.trans h3.2.2.1))
    have hne23 : i₂ ≠ i₃ := fun heq => hvw (sym_col_inj_r (by subst heq; exact h2.2.2.1.symm.trans h3.2.2.1))
    let order3 : ∀ {x y z : Fin q} {ix iy iz : Nat}, x ≠ y → x ≠ z → y ≠ z →
        ix < iy → iy < iz →
        A2SlotA X Y dstar x ix → A2SlotA X Y dstar y iy → A2SlotA X Y dstar z iz → False := by
      intro x y z ix iy iz hxy hxz hyz h12 h23 hx hy hz
      exact vcore_ordered_3_contra
        (Or.inr (Or.inl (a2_slotA_vcore hmY h12 hx hy)))
        (Or.inr (Or.inl (a2_slotA_vcore hmY h23 hy hz)))
        (by
          have hidx : iy - ix + (iz - iy) = iz - ix := by omega
          rw [hidx]
          exact Or.inr (Or.inl (a2_slotA_vcore hmY (by omega) hx hz)))
        hxy hxz hyz
    rcases Nat.lt_or_gt_of_ne hne12 with h12 | h21
    · rcases Nat.lt_or_gt_of_ne hne23 with h23 | h32
      · exact order3 huv huw hvw h12 h23 h1 h2 h3
      · rcases Nat.lt_or_gt_of_ne hne13 with h13 | h31
        · exact order3 huw huv hvw.symm h13 h32 h1 h3 h2
        · exact order3 huw.symm hvw.symm huv h31 h12 h3 h1 h2
    · rcases Nat.lt_or_gt_of_ne hne13 with h13 | h31
      · exact order3 huv.symm hvw huw h21 h13 h2 h1 h3
      · rcases Nat.lt_or_gt_of_ne hne23 with h23 | h32
        · exact order3 hvw huv.symm huw.symm h23 h31 h2 h3 h1
        · exact order3 hvw.symm huw.symm huv.symm h32 h21 h3 h2 h1
  have kill_3B : ∀ {u v w : Fin q}, u ≠ v → u ≠ w → v ≠ w →
      SlotB u → SlotB v → SlotB w → False := by
    intro u v w huv huw hvw ⟨_, i₁, h1⟩ ⟨_, i₂, h2⟩ ⟨_, i₃, h3⟩
    have hne12 : i₁ ≠ i₂ := fun heq => huv (sym_col_inj_r (by subst heq; exact h1.2.2.2.1.symm.trans h2.2.2.2.1))
    have hne13 : i₁ ≠ i₃ := fun heq => huw (sym_col_inj_r (by subst heq; exact h1.2.2.2.1.symm.trans h3.2.2.2.1))
    have hne23 : i₂ ≠ i₃ := fun heq => hvw (sym_col_inj_r (by subst heq; exact h2.2.2.2.1.symm.trans h3.2.2.2.1))
    let order3 : ∀ {x y z : Fin q} {ix iy iz : Nat}, x ≠ y → x ≠ z → y ≠ z →
        ix < iy → iy < iz →
        A2SlotB X Y dstar delta₀ x ix → A2SlotB X Y dstar delta₀ y iy → A2SlotB X Y dstar delta₀ z iz → False := by
      intro x y z ix iy iz hxy hxz hyz h12 h23 hx hy hz
      exact vcore_ordered_3_contra
        (Or.inr (Or.inr (Or.inl (a2_slotB_vcore hmY h12 hx hy))))
        (Or.inr (Or.inr (Or.inl (a2_slotB_vcore hmY h23 hy hz))))
        (by
          have hidx : iy - ix + (iz - iy) = iz - ix := by omega
          rw [hidx]
          exact Or.inr (Or.inr (Or.inl (a2_slotB_vcore hmY (by omega) hx hz))))
        hxy hxz hyz
    rcases Nat.lt_or_gt_of_ne hne12 with h12 | h21
    · rcases Nat.lt_or_gt_of_ne hne23 with h23 | h32
      · exact order3 huv huw hvw h12 h23 h1 h2 h3
      · rcases Nat.lt_or_gt_of_ne hne13 with h13 | h31
        · exact order3 huw huv hvw.symm h13 h32 h1 h3 h2
        · exact order3 huw.symm hvw.symm huv h31 h12 h3 h1 h2
    · rcases Nat.lt_or_gt_of_ne hne13 with h13 | h31
      · exact order3 huv.symm hvw huw h21 h13 h2 h1 h3
      · rcases Nat.lt_or_gt_of_ne hne23 with h23 | h32
        · exact order3 hvw huv.symm huw.symm h23 h31 h2 h3 h1
        · exact order3 hvw.symm huw.symm huv.symm h32 h21 h3 h2 h1
  have kill_3C : ∀ {u v w : Fin q}, u ≠ v → u ≠ w → v ≠ w →
      SlotC u → SlotC v → SlotC w → False := by
    intro u v w huv huw hvw ⟨_, j₁, h1⟩ ⟨_, j₂, h2⟩ ⟨_, j₃, h3⟩
    have hne12 : j₁ ≠ j₂ := fun heq => huv (sym_col_inj_r (by subst heq; exact h1.2.2.1.symm.trans h2.2.2.1))
    have hne13 : j₁ ≠ j₃ := fun heq => huw (sym_col_inj_r (by subst heq; exact h1.2.2.1.symm.trans h3.2.2.1))
    have hne23 : j₂ ≠ j₃ := fun heq => hvw (sym_col_inj_r (by subst heq; exact h2.2.2.1.symm.trans h3.2.2.1))
    let order3 : ∀ {x y z : Fin q} {jx jy jz : Nat}, x ≠ y → x ≠ z → y ≠ z →
        jx < jy → jy < jz →
        A2SlotC Y dstar x jx → A2SlotC Y dstar y jy → A2SlotC Y dstar z jz → False := by
      intro x y z jx jy jz hxy hxz hyz h12 h23 hx hy hz
      exact vcore_ordered_3_contra
        (Or.inr (Or.inr (Or.inl (a2_slotC_vcore hmY h12 hx hy))))
        (Or.inr (Or.inr (Or.inl (a2_slotC_vcore hmY h23 hy hz))))
        (by
          have hidx : jy - jx + (jz - jy) = jz - jx := by omega
          rw [hidx]
          exact Or.inr (Or.inr (Or.inl (a2_slotC_vcore hmY (by omega) hx hz))))
        hxy hxz hyz
    rcases Nat.lt_or_gt_of_ne hne12 with h12 | h21
    · rcases Nat.lt_or_gt_of_ne hne23 with h23 | h32
      · exact order3 huv huw hvw h12 h23 h1 h2 h3
      · rcases Nat.lt_or_gt_of_ne hne13 with h13 | h31
        · exact order3 huw huv hvw.symm h13 h32 h1 h3 h2
        · exact order3 huw.symm hvw.symm huv h31 h12 h3 h1 h2
    · rcases Nat.lt_or_gt_of_ne hne13 with h13 | h31
      · exact order3 huv.symm hvw huw h21 h13 h2 h1 h3
      · rcases Nat.lt_or_gt_of_ne hne23 with h23 | h32
        · exact order3 hvw huv.symm huw.symm h23 h31 h2 h3 h1
        · exact order3 hvw.symm huw.symm huv.symm h32 h21 h3 h2 h1
  have kill_2A_2B : ∀ {a₁ a₂ b₁ b₂ : Fin q}, a₁ ≠ a₂ → b₁ ≠ b₂ →
      a₁ ≠ b₁ → a₁ ≠ b₂ → a₂ ≠ b₁ → a₂ ≠ b₂ →
      SlotA a₁ → SlotA a₂ → SlotB b₁ → SlotB b₂ → False := by
    intro a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22 ⟨_, i₁, ha1⟩ ⟨_, i₂, ha2⟩ ⟨_, j₁, hb1⟩ ⟨_, j₂, hb2⟩
    rcases slotA_vc ha ha1 ha2 with ⟨k1, hvc1 | hvc1⟩ <;> rcases slotB_vc hb hb1 hb2 with ⟨k2, hvc2 | hvc2⟩
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h21 h22 h11 h12
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h22 h21 h12 h11
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h11 h12 h21 h22
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h12 h11 h22 h21
  have kill_2A_2C : ∀ {a₁ a₂ c₁ c₂ : Fin q}, a₁ ≠ a₂ → c₁ ≠ c₂ →
      a₁ ≠ c₁ → a₁ ≠ c₂ → a₂ ≠ c₁ → a₂ ≠ c₂ →
      SlotA a₁ → SlotA a₂ → SlotC c₁ → SlotC c₂ → False := by
    intro a₁ a₂ c₁ c₂ ha hc h11 h12 h21 h22 ⟨_, i₁, ha1⟩ ⟨_, i₂, ha2⟩ ⟨_, j₁, hc1⟩ ⟨_, j₂, hc2⟩
    rcases slotA_vc ha ha1 ha2 with ⟨k1, hvc1 | hvc1⟩ <;> rcases slotC_vc hc hc1 hc2 with ⟨k2, hvc2 | hvc2⟩
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h21 h22 h11 h12
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h22 h21 h12 h11
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h11 h12 h21 h22
    · exact vcore_44_any_contra (Or.inl hvc1) (Or.inr (Or.inl hvc2)) h12 h11 h22 h21
  have kill_2B_2C : ∀ {b₁ b₂ c₁ c₂ : Fin q}, b₁ ≠ b₂ → c₁ ≠ c₂ →
      b₁ ≠ c₁ → b₁ ≠ c₂ → b₂ ≠ c₁ → b₂ ≠ c₂ →
      SlotB b₁ → SlotB b₂ → SlotC c₁ → SlotC c₂ → False := by
    intro b₁ b₂ c₁ c₂ hb hc h11 h12 h21 h22 ⟨_, i₁, hb1⟩ ⟨_, i₂, hb2⟩ ⟨_, j₁, hc1⟩ ⟨_, j₂, hc2⟩
    rcases slotB_vc hb hb1 hb2 with ⟨k1, hvc1 | hvc1⟩ <;> rcases slotC_vc hc hc1 hc2 with ⟨k2, hvc2 | hvc2⟩
    · exact vcore_44_any_contra (Or.inr (Or.inl hvc1)) (Or.inr (Or.inl hvc2)) h11 h12 h21 h22
    · exact vcore_44_any_contra (Or.inr (Or.inl hvc1)) (Or.inr (Or.inl hvc2)) h12 h11 h22 h21
    · exact vcore_44_any_contra (Or.inr (Or.inl hvc1)) (Or.inr (Or.inl hvc2)) h21 h22 h11 h12
    · exact vcore_44_any_contra (Or.inr (Or.inl hvc1)) (Or.inr (Or.inl hvc2)) h22 h21 h12 h11
  let kill_211 : ∀ {x₁ x₂ y z : Fin q}, x₁ ≠ x₂ → x₁ ≠ y → x₁ ≠ z → x₂ ≠ y → x₂ ≠ z → y ≠ z →
      ((SlotA x₁ ∧ SlotA x₂ ∧ SlotB y ∧ SlotC z) ∨
       (SlotB x₁ ∧ SlotB x₂ ∧ SlotA y ∧ SlotC z) ∨
       (SlotC x₁ ∧ SlotC x₂ ∧ SlotA y ∧ SlotB z)) → False :=
    fun h12 h1y h1z h2y h2z hyz hcfg =>
      a2b_noshort_kill_211 hn hr0_pos hr0_lt hfm0 hr0_min hnoA1 h12 h1y h1z h2y h2z hyz hcfg



  have kill_2A_2BC : ∀ {a₁ a₂ x y : Fin q},
      a₁ ≠ a₂ → a₁ ≠ x → a₁ ≠ y → a₂ ≠ x → a₂ ≠ y → x ≠ y →
      SlotA a₁ → SlotA a₂ → (SlotB x ∨ SlotC x) → (SlotB y ∨ SlotC y) → False := by
    intro a₁ a₂ x y ha h1x h1y h2x h2y hxy ha1 ha2 hx hy
    rcases hx with hxB | hxC <;> rcases hy with hyB | hyC
    · exact kill_2A_2B ha hxy h1x h1y h2x h2y ha1 ha2 hxB hyB
    · exact kill_211 ha h1x h1y h2x h2y hxy (Or.inl ⟨ha1, ha2, hxB, hyC⟩)
    · exact kill_211 ha h1y h1x h2y h2x hxy.symm (Or.inl ⟨ha1, ha2, hyB, hxC⟩)
    · exact kill_2A_2C ha hxy h1x h1y h2x h2y ha1 ha2 hxC hyC
  have kill_1A_3BC : ∀ {a x y z : Fin q},
      a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y ≠ z →
      SlotA a → (SlotB x ∨ SlotC x) → (SlotB y ∨ SlotC y) → (SlotB z ∨ SlotC z) → False := by
    intro a x y z hax hay haz hxy hxz hyz ha hx hy hz
    rcases hx with hxB | hxC <;> rcases hy with hyB | hyC <;> rcases hz with hzB | hzC
    · exact kill_3B hxy hxz hyz hxB hyB hzB
    · exact kill_211 hxy hax.symm hxz hay.symm hyz haz (Or.inr (Or.inl ⟨hxB, hyB, ha, hzC⟩))
    · exact kill_211 hxz hax.symm hxy haz.symm hyz.symm hay (Or.inr (Or.inl ⟨hxB, hzB, ha, hyC⟩))
    · exact kill_211 hyz hay.symm hxy.symm haz.symm hxz.symm hax (Or.inr (Or.inr ⟨hyC, hzC, ha, hxB⟩))
    · exact kill_211 hyz hay.symm hxy.symm haz.symm hxz.symm hax (Or.inr (Or.inl ⟨hyB, hzB, ha, hxC⟩))
    · exact kill_211 hxz hax.symm hxy haz.symm hyz.symm hay (Or.inr (Or.inr ⟨hxC, hzC, ha, hyB⟩))
    · exact kill_211 hxy hax.symm hxz hay.symm hyz haz (Or.inr (Or.inr ⟨hxC, hyC, ha, hzB⟩))
    · exact kill_3C hxy hxz hyz hxC hyC hzC
  have kill_4BC : ∀ {w x y z : Fin q},
      w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      (SlotB w ∨ SlotC w) → (SlotB x ∨ SlotC x) → (SlotB y ∨ SlotC y) → (SlotB z ∨ SlotC z) → False := by
    intro w x y z hwx hwy hwz hxy hxz hyz hw hx hy hz
    rcases hw with hwB | hwC <;> rcases hx with hxB | hxC <;> rcases hy with hyB | hyC <;> rcases hz with hzB | hzC
    · exact kill_3B hwx hwy hxy hwB hxB hyB
    · exact kill_3B hwx hwy hxy hwB hxB hyB
    · exact kill_3B hwx hwz hxz hwB hxB hzB
    · exact kill_2B_2C hwx hyz hwy hwz hxy hxz hwB hxB hyC hzC
    · exact kill_3B hwy hwz hyz hwB hyB hzB
    · exact kill_2B_2C hwy hxz hwx hwz hxy.symm hyz hwB hyB hxC hzC
    · exact kill_2B_2C hwz hxy hwx hwy hxz.symm hyz.symm hwB hzB hxC hyC
    · exact kill_3C hxy hxz hyz hxC hyC hzC
    · exact kill_3B hxy hxz hyz hxB hyB hzB
    · exact kill_2B_2C hxy hwz hwx.symm hxz hwy.symm hyz hxB hyB hwC hzC
    · exact kill_2B_2C hxz hwy hwx.symm hxy hwz.symm hyz.symm hxB hzB hwC hyC
    · exact kill_3C hwy hwz hyz hwC hyC hzC
    · exact kill_2B_2C hyz hwx hwy.symm hxy.symm hwz.symm hxz.symm hyB hzB hwC hxC
    · exact kill_3C hwx hwz hxz hwC hxC hzC
    · exact kill_3C hwx hwy hxy hwC hxC hyC
    · exact kill_3C hwx hwy hxy hwC hxC hyC
  have s0 : SlotA c₀ ∨ (SlotB c₀ ∨ SlotC c₀) := cls0
  have s1 : SlotA c₁ ∨ (SlotB c₁ ∨ SlotC c₁) := cls1
  have s2 : SlotA c₂ ∨ (SlotB c₂ ∨ SlotC c₂) := cls2
  have s3 : SlotA c₃ ∨ (SlotB c₃ ∨ SlotC c₃) := cls3
  rcases s0 with hA0 | hBC0 <;> rcases s1 with hA1 | hBC1 <;>
    rcases s2 with hA2 | hBC2 <;> rcases s3 with hA3 | hBC3
  · exact kill_3A hn.h01 hn.h02 hn.h12 hA0 hA1 hA2
  · exact kill_3A hn.h01 hn.h02 hn.h12 hA0 hA1 hA2
  · exact kill_3A hn.h01 hn.h03 hn.h13 hA0 hA1 hA3
  · exact kill_2A_2BC hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23 hA0 hA1 hBC2 hBC3
  · exact kill_3A hn.h02 hn.h03 hn.h23 hA0 hA2 hA3
  · exact kill_2A_2BC hn.h02 hn.h01 hn.h03 hn.h12.symm hn.h23 hn.h13 hA0 hA2 hBC1 hBC3
  · exact kill_2A_2BC hn.h03 hn.h01 hn.h02 hn.h13.symm hn.h23.symm hn.h12 hA0 hA3 hBC1 hBC2
  · exact kill_1A_3BC hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23 hA0 hBC1 hBC2 hBC3
  · exact kill_3A hn.h12 hn.h13 hn.h23 hA1 hA2 hA3
  · exact kill_2A_2BC hn.h12 hn.h01.symm hn.h13 hn.h02.symm hn.h23 hn.h03 hA1 hA2 hBC0 hBC3
  · exact kill_2A_2BC hn.h13 hn.h01.symm hn.h12 hn.h03.symm hn.h23.symm hn.h02 hA1 hA3 hBC0 hBC2
  · exact kill_1A_3BC hn.h01.symm hn.h12 hn.h13 hn.h02 hn.h03 hn.h23 hA1 hBC0 hBC2 hBC3
  · exact kill_2A_2BC hn.h23 hn.h02.symm hn.h12.symm hn.h03.symm hn.h13.symm hn.h01 hA2 hA3 hBC0 hBC1
  · exact kill_1A_3BC hn.h02.symm hn.h12.symm hn.h23 hn.h01 hn.h03 hn.h13 hA2 hBC0 hBC1 hBC3
  · exact kill_1A_3BC hn.h03.symm hn.h13.symm hn.h23.symm hn.h01 hn.h02 hn.h12 hA3 hBC0 hBC1 hBC2
  · exact kill_4BC hn.h01 hn.h02 hn.h03 hn.h12 hn.h13 hn.h23 hBC0 hBC1 hBC2 hBC3

private theorem rect_caseA2b_d_le_false {mX mY q dstar delta₀ r₀ r₁ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hr1_gt : r₀ < r₁) (hr1_lt : r₁ < mY - 1 - dstar) (hfm1 : FullMatchCross X Y (-(r₁ : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p)
    (hd_le : r₁ - r₀ ≤ dstar) : False := by
  by_cases hshort : ∃ s₀ t₀, (s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃) ∧
      1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ s₀ t₀
  · rcases hshort with ⟨s₀, t₀, hs_mem, ht01, ht0d, hs0⟩
    rcases hs_mem with rfl | rfl | rfl | rfl
    · exact rect_caseA2b_d_le_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1 hd_le
        ht01 ht0d hs0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        hn.hb1 hn.hb2 hn.hb3 hn.h01.symm hn.h02.symm hn.h03.symm hn.h12 hn.h13 hn.h23
    · exact rect_caseA2b_d_le_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1 hd_le
        ht01 ht0d hs0 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        hn.hb0 hn.hb2 hn.hb3 hn.h01 hn.h12.symm hn.h13.symm hn.h02 hn.h03 hn.h23
    · exact rect_caseA2b_d_le_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1 hd_le
        ht01 ht0d hs0 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
        hn.hb0 hn.hb1 hn.hb3 hn.h02 hn.h12 hn.h23.symm hn.h01 hn.h03 hn.h13
    · exact rect_caseA2b_d_le_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1 hd_le
        ht01 ht0d hs0 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        hn.hb0 hn.hb1 hn.hb2 hn.h03 hn.h13 hn.h23 hn.h01 hn.h02 hn.h12
  · exact rect_caseA2b_noshort_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1
      (fun c hc t ht1 htd hd => hshort ⟨c, t, hc, ht1, htd, hd⟩)

private theorem rect_caseA2b_false {mX mY q dstar delta₀ r₀ r₁ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hr1_gt : r₀ < r₁) (hr1_lt : r₁ < mY - 1 - dstar) (hfm1 : FullMatchCross X Y (-(r₁ : Int)))
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p) : False := by
  by_cases hd_le : r₁ - r₀ ≤ dstar
  · exact rect_caseA2b_d_le_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1 hd_le
  · have hd_gt : dstar < r₁ - r₀ := by omega
    have hr0_2d : r₀ + 2 * dstar < mY := by omega
    by_cases hshort : ∃ s₀ t₀, (s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃) ∧
        1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ s₀ t₀
    · rcases hshort with ⟨s₀, t₀, hs_mem, ht01, ht0d, hs0⟩
      rcases hs_mem with rfl | rfl | rfl | rfl
      · exact rect_caseA2b_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1 hr0_2d ht01 ht0d hs0
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
          hn.hb1 hn.hb2 hn.hb3 hn.h01.symm hn.h02.symm hn.h03.symm hn.h12 hn.h13 hn.h23
      · exact rect_caseA2b_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1 hr0_2d ht01 ht0d hs0
          (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
          hn.hb0 hn.hb2 hn.hb3 hn.h01 hn.h12.symm hn.h13.symm hn.h02 hn.h03 hn.h23
      · exact rect_caseA2b_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1 hr0_2d ht01 ht0d hs0
          (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
          hn.hb0 hn.hb1 hn.hb3 hn.h02 hn.h12 hn.h23.symm hn.h01 hn.h03 hn.h13
      · exact rect_caseA2b_short_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hnoA1 hr0_2d ht01 ht0d hs0
          (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
          hn.hb0 hn.hb1 hn.hb2 hn.h03 hn.h13 hn.h23 hn.h01 hn.h02 hn.h12
    · exact rect_caseA2b_noshort_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1
        (fun c hc t ht1 htd hd => hshort ⟨c, t, hc, ht1, htd, hd⟩)

private theorem rect_caseA2_false {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hd0 : 1 ≤ delta₀)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0 : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hnoA1 : ∀ p, 0 < p → p < mX - 1 - dstar → ¬ FullMatch1 X p) : False := by
  by_cases hr1 : ∃ r₁, r₀ < r₁ ∧ r₁ < mY - 1 - dstar ∧ FullMatchCross X Y (-(r₁ : Int))
  · rcases hr1 with ⟨r₁, hr1_gt, hr1_lt, hfm1⟩
    exact rect_caseA2b_false hn hd0 hr0_pos hr0_lt hfm0 hr0_min hr1_gt hr1_lt hfm1 hnoA1
  · exact rect_caseA2a_false hn hr0_pos hr0_lt hfm0 hr0_min (fun r hr_gt hr_lt hfm =>
      hr1 ⟨r, hr_gt, hr_lt, hfm⟩) hnoA1

/-! ### Part 9: Case A1b (`p₀ < p₁ < mX - 1 - dstar`) and `rect_caseA1_false` -/

private theorem a1b_noshort_kill_mY {mX mY q dstar delta₀ m₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hm0_1 : 1 ≤ m₀) (hm0_d : m₀ ≤ dstar) (hmY_bd : mY ≤ 2 * dstar + m₀ + 1)
    (hmin_m0 : ∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q,
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨dstar + m, hm⟩ ≠ .col c)
    {x₁ x₂ y z : Fin q} (h12 : x₁ ≠ x₂)
    (hcfg : (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ j, A2SlotC Y dstar x₁ j) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ j, A2SlotC Y dstar x₂ j) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))) :
    False := by
  have hmY := hn.hmY
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  have hC_ge : ∀ {c : Fin q} {jC : Nat}, A2SlotC Y dstar c jC → 2 * dstar + 1 ≤ jC := by
    intro c jC ⟨hlo, hj_m, hYc, hLC, _⟩
    apply Classical.byContradiction
    intro hlt
    have hne : jC ≠ dstar := by
      intro heq
      have hst : Y ⟨jC, hj_m⟩ = .star := (hn.hstarY ⟨jC, hj_m⟩).mpr heq
      rw [hYc] at hst
      exact sym_star_ne_col_r hst.symm
    have hgt : dstar < jC := by omega
    have heq := hLC (jC - dstar) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨jC - (jC - dstar), by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, (hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at heq
    have hst := (hn.hstarY ⟨dstar - (jC - dstar), by omega⟩).mp heq.symm
    dsimp at hst; omega
  have hC_Yn : ∀ {c : Fin q} {jC : Nat}, A2SlotC Y dstar c jC →
      1 ≤ jC - 2 * dstar ∧ jC - 2 * dstar ≤ m₀ ∧
      ∀ (m : Nat) (_hm : jC - 2 * dstar ≤ m) (_hmd : m ≤ dstar),
        Y ⟨dstar + m, by omega⟩ = Y ⟨m - (jC - 2 * dstar), by omega⟩ := by
    intro c jC hC
    have hj_ge := hC_ge hC
    rcases hC with ⟨_hlo, hj_m, _hYc, hLC, _⟩
    let nC := jC - 2 * dstar
    refine ⟨by omega, by omega, fun m hm hmd => ?_⟩
    have hLC' := hLC (dstar + nC - m) (by omega) (by omega) (by omega) (by omega)
    have hidx1 : (⟨jC - (dstar + nC - m), by omega⟩ : Fin mY) = ⟨dstar + m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar - (dstar + nC - m), by omega⟩ : Fin mY) = ⟨m - nC, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hLC'
    exact hLC'
  rcases hcfg with ⟨⟨hx1c, i₁, hAx1⟩, ⟨hx2c, i₂, hAx2⟩, _, ⟨_, jC, hCz⟩⟩ |
      ⟨⟨hx1c, i₁, hBx1⟩, ⟨hx2c, i₂, hBx2⟩, _, ⟨_, jC, hCz⟩⟩ |
      ⟨⟨hx1c, j₁, hCx1⟩, ⟨hx2c, j₂, hCx2⟩, _, _⟩
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hAx1.2.2.1.symm.trans hAx2.2.2.1))
    let go : ∀ {u v : Fin q} {iu iv : Nat}, u ≠ v → iu < iv →
        Col4 u → Col4 v → A2SlotA X Y dstar u iu → A2SlotA X Y dstar v iv → False := by
      intro u v iu iv huv hlt hu_c hv_c hAu hAv
      let k := iv - iu
      have hm0_k : m₀ ≤ k := by
        apply Classical.byContradiction; intro hlt_m
        rcases hAu.2.2.2.2 k (by omega) (by omega) (by omega) with ⟨hik, hEq⟩
        have hidx : (⟨iu + k, hik⟩ : Fin mX) = ⟨iv, hAv.2.1⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hAv.2.2.1] at hEq
        exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
      rcases hC_Yn hCz with ⟨hnC1, hnCm, hYn⟩
      have hvc := a2_slotA_vcore hmY hlt hAu hAv
      have hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < jC - 2 * dstar),
          Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v := fun m hm1 hmn =>
        ⟨hmin_m0 m hm1 (by omega) (by omega) u hu_c, hmin_m0 m hm1 (by omega) (by omega) v hv_c⟩
      exact a2b_zmod_left_wrap_contra hmY huv hvc.hd_pos hvc.hd_le hnC1 (by omega)
        hvc.hmir hvc.hstep hYn hnot_uv hvc.hb hvc.ha
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go h12 hlt hx1c hx2c hAx1 hAx2
    · exact go h12.symm hlt hx2c hx1c hAx2 hAx1
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hBx1.2.2.2.1.symm.trans hBx2.2.2.2.1))
    let go : ∀ {u v : Fin q} {iu iv : Nat}, u ≠ v → iu < iv →
        Col4 u → Col4 v → A2SlotB X Y dstar delta₀ u iu → A2SlotB X Y dstar delta₀ v iv → False := by
      intro u v iu iv huv hlt hu_c hv_c hBu hBv
      let k := iv - iu
      have hiv_m : iv < mX := hBv.2.2.1
      have hiu_lo : mX - 1 - dstar ≤ iu := hBu.1
      by_cases hm0_k : k < m₀
      · have hEq := hBu.2.2.2.2.2 k (by omega) (by omega) (by omega) (by omega)
        have hidx : (⟨iu + k, by omega⟩ : Fin mX) = ⟨iv, hiv_m⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hBv.2.2.2.1] at hEq
        exact hmin_m0 k (by omega) hm0_k (by omega) v hv_c hEq.symm
      · rcases hC_Yn hCz with ⟨hnC1, hnCm, hYn⟩
        have hvc := a2_slotB_vcore hmY hlt hBu hBv
        have hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < jC - 2 * dstar),
            Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v := fun m hm1 hmn =>
          ⟨hmin_m0 m hm1 (by omega) (by omega) u hu_c, hmin_m0 m hm1 (by omega) (by omega) v hv_c⟩
        exact a2b_zmod_right_sink_contra hmY huv hvc.hd_pos hvc.hd_le hnC1 (by omega)
          hvc.hper hvc.hmir hYn hnot_uv hvc.ha hvc.hb
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go h12 hlt hx1c hx2c hBx1 hBx2
    · exact go h12.symm hlt hx2c hx1c hBx2 hBx1
  · have hne : j₁ ≠ j₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hCx1.2.2.1.symm.trans hCx2.2.2.1))
    let go : ∀ {ju jv : Nat} {v : Fin q}, ju < jv → Col4 v →
        A2SlotC Y dstar x₁ ju → A2SlotC Y dstar v jv → False := by
      intro ju jv v hlt hv_c hCu hCv
      have hju_ge := hC_ge hCu
      have hjv_m := hCv.2.1
      let k := jv - ju
      have hkd : k ≤ dstar := by have := hCu.1; omega
      have hkm0 : k < m₀ := by omega
      have hEq := hCu.2.2.2.2 k (by omega) hkd (by omega) (by omega)
      have hidx : (⟨ju + k, by omega⟩ : Fin mY) = ⟨jv, hjv_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hCv.2.2.1] at hEq
      exact hmin_m0 k (by omega) hkm0 (by omega) v hv_c hEq.symm
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact go hlt hx2c hCx1 hCx2
    · have hj2_ge := hC_ge hCx2
      have hj1_m := hCx1.2.1
      let k := j₁ - j₂
      have hkd : k ≤ dstar := by have := hCx2.1; omega
      have hkm0 : k < m₀ := by omega
      have hEq := hCx2.2.2.2.2 k (by omega) hkd (by omega) (by omega)
      have hidx : (⟨j₂ + k, by omega⟩ : Fin mY) = ⟨j₁, hj1_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hCx1.2.2.1] at hEq
      exact hmin_m0 k (by omega) hkm0 (by omega) x₁ hx1c hEq.symm

private theorem a1_long_slotABC {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int)))
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb_c : Blocks2 X Y c)
    (hlong : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) :
    (∃ i, A2SlotA X Y dstar c i) ∨
    (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
    (∃ j, A2SlotC Y dstar c j) := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hb1, hb2, hb3, hb4⟩
  apply Classical.byContradiction
  intro hnone
  have hnoA : ∀ i, ¬ A2SlotA X Y dstar c i := fun i h => hnone (Or.inl ⟨i, h⟩)
  have hnoB : ∀ i, ¬ A2SlotB X Y dstar delta₀ c i := fun i h => hnone (Or.inr (Or.inl ⟨i, h⟩))
  have hnoC : ∀ j, ¬ A2SlotC Y dstar c j := fun j h => hnone (Or.inr (Or.inr ⟨j, h⟩))
  let Win : VSlot mX mY → Prop := fun u => match u with
    | .inl i =>
        (i.val < delta₀ ∧ X i = .col c ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i.val) (hkY : dstar - k < mY),
            X ⟨i.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (hkY : dstar + k < mY),
            ∃ hik : i.val + k < mX, X ⟨i.val + k, hik⟩ = Y ⟨dstar + k, hkY⟩)) ∨
        (dstar + delta₀ + dstar + 1 ≤ i.val ∧ X i = .col c ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i.val) (hkY : dstar - k < mY),
            X ⟨i.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hik : i.val + k < mX) (hkY : dstar + k < mY),
            X ⟨i.val + k, by omega⟩ = Y ⟨dstar + k, hkY⟩))
    | .inr j =>
        (2 * dstar + 1 ≤ j.val ∧ Y j = .col c ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hkj : k ≤ j.val) (hkY : dstar - k < mY),
            Y ⟨j.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hjk : j.val + k < mY) (hkY : dstar + k < mY),
            Y ⟨j.val + k, by omega⟩ = Y ⟨dstar + k, hkY⟩))
  have hnot_win : ∀ u : VSlot mX mY, Reach2 X Y dstar u → ¬ Win u := by
    intro u hreach
    induction hreach with
    | shell u _ hd =>
      cases u with
      | inl i =>
        dsimp [Win, vslotDist2, slotDist] at hd ⊢
        rintro (⟨hi_lt, hXc, hL, hR⟩ | ⟨hi_B1, hXc, hL, hR⟩)
        · have hi_d : i.val ≤ dstar := by omega
          exact hnoA i.val ⟨hi_d, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
        · have hi_shell : mX - 1 - dstar ≤ i.val := by omega
          exact hnoB i.val ⟨hi_shell, hi_B1, i.isLt, hXc, hL, hR⟩
      | inr j =>
        dsimp [Win, vslotDist2, slotDist] at hd ⊢
        rintro ⟨hj_bd, hYc, hL, hR⟩
        have hj_shell : mY - 1 - dstar ≤ j.val := by omega
        exact hnoC j.val ⟨hj_shell, j.isLt, hYc, hL, hR⟩
    | step u v _ hedge _ ih =>
      intro hWv
      have htransfer : ∀ {a b : VSlot mX mY},
          ((∃ i₁ i₂ p, 0 < p ∧ FullMatch1 X p ∧ i₂.val = i₁.val + p ∧
              ((a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))) ∨
           (∃ j₁ j₂ p, 0 < p ∧ FullMatch1 Y p ∧ j₂.val = j₁.val + p ∧
              ((a = .inr j₁ ∧ b = .inr j₂) ∨ (a = .inr j₂ ∧ b = .inr j₁))) ∨
           (∃ i j delta, FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
              ((a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i)))) →
          Win b → Win a := by
        intro a b hed hWb
        rcases hed with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨i, j, delta, hfmC, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hp_ge : p₀ ≤ p :=
            if hlt : p < mX - 1 - dstar then hp0_min p hp0 hlt hfmX else by omega
          dsimp [Win] at hWb ⊢
          rcases hWb with ⟨_, _, _, _⟩ | ⟨hi2_B1, hXc, hL, hR⟩
          · have := i₂.isLt; omega
          · by_cases hi2_sh : mX - 1 - dstar ≤ i₂.val
            · exact absurd ⟨hi2_sh, hi2_B1, i₂.isLt, hXc, hL, hR⟩ (hnoB i₂.val)
            · have hi1_del : i₁.val < delta₀ := by have := i₂.isLt; omega
              refine Or.inl ⟨hi1_del, ?_, ?_, ?_⟩
              · have hfx := hfmX i₁.val (by omega)
                have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
                rw [hidx, hXc] at hfx; exact hfx
              · intro k hk1 hkd hki hkY
                have hfx := hfmX (i₁.val - k) (by omega)
                have hidx : (⟨i₁.val - k + p, by omega⟩ : Fin mX) = ⟨i₂.val - k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hfx
                exact hfx.trans (hL k hk1 hkd (by omega) hkY)
              · intro k hk1 hkd hkY
                have hik1 : i₁.val + k < mX := by omega
                refine ⟨hik1, ?_⟩
                have hfx := hfmX (i₁.val + k) (by omega)
                have hidx : (⟨i₁.val + k + p, by omega⟩ : Fin mX) = ⟨i₂.val + k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hfx
                exact hfx.trans (hR k hk1 hkd (by omega) hkY)
        · have hp_ge : p₀ ≤ p :=
            if hlt : p < mX - 1 - dstar then hp0_min p hp0 hlt hfmX else by omega
          dsimp [Win] at hWb ⊢
          rcases hWb with ⟨_hlt, hXc, hL, hR⟩ | ⟨hi1_B1, _, _, _⟩
          · by_cases hi1_d : i₁.val ≤ dstar
            · exact absurd ⟨hi1_d, i₁.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
                (hnoA i₁.val)
            · refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
              · have hfx := hfmX i₁.val (by omega)
                have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
                rw [hidx] at hfx; exact hfx.symm.trans hXc
              · intro k hk1 hkd _hki hkY
                have hfx := hfmX (i₁.val - k) (by omega)
                have hidx : (⟨i₁.val - k + p, by omega⟩ : Fin mX) = ⟨i₂.val - k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hfx
                exact hfx.symm.trans (hL k hk1 hkd (by omega) hkY)
              · intro k hk1 hkd hik hkY
                rcases hR k hk1 hkd hkY with ⟨hik1, hEq⟩
                have hfx := hfmX (i₁.val + k) (by omega)
                have hidx1 : (⟨i₁.val + k, by omega⟩ : Fin mX) = ⟨i₁.val + k, hik1⟩ := Fin.ext rfl
                have hidx2 : (⟨i₁.val + k + p, by omega⟩ : Fin mX) = ⟨i₂.val + k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx1, hidx2] at hfx
                exact hfx.symm.trans hEq
          · have := i₂.isLt; omega
        · have hp_ge : mY - dstar ≤ p := by
            apply Classical.byContradiction; intro hlt
            have hst := hfmY dstar (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
            have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
            dsimp at h2; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨_, hYc, hL, hR⟩
          exact absurd ⟨by have := j₂.isLt; omega, j₂.isLt, hYc, hL, hR⟩ (hnoC j₂.val)
        · have hp_ge : mY - dstar ≤ p := by
            apply Classical.byContradiction; intro hlt
            have hst := hfmY dstar (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
            have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
            dsimp at h2; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨hj1_bd, _, _, _⟩
          have := j₂.isLt; omega
        · dsimp [Win] at hWb ⊢
          rcases hWb with ⟨hj_bd, hYc, hL, hR⟩
          by_cases hlt0 : delta < 0
          · let r := (-delta).toNat
            have hr_pos : 0 < r := by omega
            have hr_eq : delta = -(r : Int) := by omega
            rw [hr_eq] at hfmC hrel
            have hr_ge : mY - 1 - dstar ≤ r :=
              Classical.byContradiction fun hlt => hnoA2 r hr_pos (by omega) hfmC
            exact absurd ⟨by omega, j.isLt, hYc, hL, hR⟩ (hnoC j.val)
          · have hge0 : 0 ≤ delta := by omega
            by_cases hlt_d : delta < (delta₀ : Int)
            · exfalso
              have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
              rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
              have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
              dsimp at hst; omega
            · by_cases heq : delta = (delta₀ : Int)
              · have hij : i.val = delta₀ + j.val := by omega
                refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
                · exact (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).trans hYc
                · intro k hk1 hkd hki hkY
                  exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                    (hL k hk1 hkd (by omega) hkY)
                · intro k hk1 hkd hik hkY
                  by_cases hjk : j.val + k < mY
                  · exact (hfmC.2 (i.val + k) hik (j.val + k) hjk (by omega)).trans
                      (hR k hk1 hkd hjk hkY)
                  · exfalso
                    exact hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩
              · exfalso
                have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                have := i.isLt; omega
        · dsimp [Win] at hWb ⊢
          rcases hWb with ⟨hi_del, hXc, hL, hR⟩ | ⟨hi_B1, hXc, hL, hR⟩
          · by_cases hlt0 : delta < 0
            · let r := (-delta).toNat
              have hr_pos : 0 < r := by omega
              have hr_eq : delta = -(r : Int) := by omega
              rw [hr_eq] at hfmC hrel
              have hr_ge : mY - 1 - dstar ≤ r :=
                Classical.byContradiction fun hlt => hnoA2 r hr_pos (by omega) hfmC
              have hi_d : i.val ≤ dstar := by have := j.isLt; omega
              exact absurd ⟨hi_d, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
                (hnoA i.val)
            · have hge0 : 0 ≤ delta := by omega
              by_cases hlt_d : delta < (delta₀ : Int)
              · exfalso
                have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
                rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
                have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
                dsimp at hst; omega
              · by_cases heq : delta = (delta₀ : Int)
                · omega
                · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                  omega
          · by_cases hlt0 : delta < 0
            · let r := (-delta).toNat
              have hr_pos : 0 < r := by omega
              have hr_eq : delta = -(r : Int) := by omega
              rw [hr_eq] at hfmC hrel
              have hr_ge : mY - 1 - dstar ≤ r :=
                Classical.byContradiction fun hlt => hnoA2 r hr_pos (by omega) hfmC
              have := j.isLt; exfalso; omega
            · have hge0 : 0 ≤ delta := by omega
              by_cases hlt_d : delta < (delta₀ : Int)
              · exfalso
                have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
                rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
                have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
                dsimp at hst; omega
              · by_cases heq : delta = (delta₀ : Int)
                · have hij : i.val = delta₀ + j.val := by omega
                  have hYeq : Y j = .col c := (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).symm.trans hXc
                  refine ⟨by omega, hYeq, ?_, ?_⟩
                  · intro k hk1 hkd hkj hkY
                    exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).symm.trans
                      (hL k hk1 hkd (by omega) hkY)
                  · intro k hk1 hkd hjk hkY
                    by_cases hik : i.val + k < mX
                    · exact (hfmC.2 (i.val + k) hik (j.val + k) hjk (by omega)).symm.trans
                        (hR k hk1 hkd hik hkY)
                    · exfalso
                      exact hnoB i.val ⟨by omega, hi_B1, i.isLt, hXc, hL, hR⟩
                · exfalso
                  have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                  exact hnoB i.val ⟨by omega, hi_B1, i.isLt, hXc, hL, hR⟩
      rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ih (htransfer (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inl ⟨hu, hv⟩⟩) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inr ⟨hu, hv⟩⟩) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inl ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inr ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inl ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inr ⟨hu, hv⟩⟩)) hWv)
  rcases rect_blocks2_to_disp hn hb_c with ⟨t, ht1, _htmax, hdisp⟩
  clear _htmax
  have htd : dstar + 1 ≤ t := Classical.byContradiction fun hle => hlong t ht1 (by omega) hdisp
  rcases rect_disp_long_to_side hn htd hdisp with hXL | hXR | hYR
  · have hxt := hXL.2.1
    have hx_del : dstar + delta₀ - t < delta₀ := by omega
    have hxm : dstar + delta₀ - t < mX := by omega
    let u₀ : VSlot mX mY := .inl ⟨dstar + delta₀ - t, hxm⟩
    have hpat : pairAt X Y u₀ = .col c := by dsimp [u₀, pairAt]; exact onXL_at hn hXL
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) (Or.inl ⟨hx_del, onXL_at hn hXL, ?_, ?_⟩)
    · intro k hk1 hkd hki hkY
      dsimp [u₀] at hki ⊢
      exact onXL_shift_neg hn hXL hk1 hkd (by omega)
    · intro k hk1 hkd hkY
      dsimp [u₀]
      refine ⟨by omega, ?_⟩
      exact onXL_shift_pos hn hXL hk1 hkd
  · have hxt := hXR.2.1
    let x := dstar + delta₀ + t
    have hx_B1 : dstar + delta₀ + dstar + 1 ≤ x := by dsimp [x]; omega
    have hxm : x < mX := by omega
    let u₀ : VSlot mX mY := .inl ⟨x, hxm⟩
    have hpat : pairAt X Y u₀ = .col c := by dsimp [u₀, pairAt]; exact onXR_at hn hXR
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) (Or.inr ⟨hx_B1, onXR_at hn hXR, ?_, ?_⟩)
    · intro k hk1 hkd hki hkY
      have hsh := onXR_shift_neg hn hXR hk1 hkd
      have hidx : (⟨x - k, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t - k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
    · intro k hk1 hkd hik hkY
      have hsh := onXR_shift_pos_Y hn hXR hk1 hkd (by omega)
      have hidx : (⟨x + k, hik⟩ : Fin mX) = ⟨dstar + delta₀ + t + k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
  · have hyt := hYR.2.1
    let j := dstar + t
    have hjm : j < mY := by dsimp [j]; omega
    let u₀ : VSlot mX mY := .inr ⟨j, hjm⟩
    have hpat : pairAt X Y u₀ = .col c := by dsimp [u₀, pairAt]; exact onYR_at hn hYR
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) ⟨by dsimp [j]; omega, onYR_at hn hYR, ?_, ?_⟩
    · intro k hk1 hkd hkj hkY
      have hsh := onYR_shift_neg hn hYR hk1 hkd
      have hidx : (⟨j - k, by omega⟩ : Fin mY) = ⟨dstar + t - k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
    · intro k hk1 hkd hjk hkY
      have hsh := onYR_shift_pos hn hYR hk1 hkd (by omega)
      have hidx : (⟨j + k, hjk⟩ : Fin mY) = ⟨dstar + t + k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh

private theorem rect_abc_short_false {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs_mem : s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hslotABC : ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c →
      (∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) →
      (∃ i, A2SlotA X Y dstar c i) ∨
      (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
      (∃ j, A2SlotC Y dstar c j)) : False := by
  have hmY := hn.hmY
  have hkill_3 : ∀ {a b c : Fin q},
      (a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = c₃) →
      (b = c₀ ∨ b = c₁ ∨ b = c₂ ∨ b = c₃) →
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y a → Blocks2 X Y b → Blocks2 X Y c →
      a ≠ s₀ → b ≠ s₀ → c ≠ s₀ → a ≠ b → a ≠ c → b ≠ c → False := by
    intro a b c ha_mem hb_mem hc_mem hba hbb hbc has hbs hcs hab hac hbc_ne
    have hlong : ∀ {u : Fin q}, u ≠ s₀ → ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ u t :=
      fun hus t ht1 htd hd => hus (rect_short_disp_at_most_one hn ht1 htd ht01 ht0d hd hs0)
    have ha_abc := hslotABC a ha_mem hba (hlong has)
    have hb_abc := hslotABC b hb_mem hbb (hlong hbs)
    have hc_abc := hslotABC c hc_mem hbc (hlong hcs)
    have hv_s0 := rect_disp_to_vcore hn ht01 ht0d hs0
    have kill_2A : ∀ {u v : Fin q} {iu iv : Nat}, u ≠ v → u ≠ s₀ → v ≠ s₀ →
        A2SlotA X Y dstar u iu → A2SlotA X Y dstar v iv → False := by
      intro u v iu iv huv hus hvs hAu hAv
      have hne : iu ≠ iv := fun heq => huv (sym_col_inj_r (by subst heq; exact hAu.2.2.1.symm.trans hAv.2.2.1))
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact vcore_left_forbids_short (a2_slotA_vcore hmY hlt hAu hAv) hn.hstarY ht01 ht0d hv_s0 hvs.symm hus.symm
      · exact vcore_left_forbids_short (a2_slotA_vcore hmY hlt hAv hAu) hn.hstarY ht01 ht0d hv_s0 hus.symm hvs.symm
    have kill_2B : ∀ {u v : Fin q} {iu iv : Nat}, u ≠ v → u ≠ s₀ → v ≠ s₀ →
        A2SlotB X Y dstar delta₀ u iu → A2SlotB X Y dstar delta₀ v iv → False := by
      intro u v iu iv huv hus hvs hBu hBv
      have hne : iu ≠ iv := fun heq => huv (sym_col_inj_r (by subst heq; exact hBu.2.2.2.1.symm.trans hBv.2.2.2.1))
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact vcore_right_forbids_short (a2_slotB_vcore hmY hlt hBu hBv) hn.hstarY ht01 ht0d hv_s0 hus.symm hvs.symm
      · exact vcore_right_forbids_short (a2_slotB_vcore hmY hlt hBv hBu) hn.hstarY ht01 ht0d hv_s0 hvs.symm hus.symm
    have kill_2C : ∀ {u v : Fin q} {ju jv : Nat}, u ≠ v → u ≠ s₀ → v ≠ s₀ →
        A2SlotC Y dstar u ju → A2SlotC Y dstar v jv → False := by
      intro u v ju jv huv hus hvs hCu hCv
      have hne : ju ≠ jv := fun heq => huv (sym_col_inj_r (by subst heq; exact hCu.2.2.1.symm.trans hCv.2.2.1))
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact vcore_right_forbids_short (a2_slotC_vcore hmY hlt hCu hCv) hn.hstarY ht01 ht0d hv_s0 hus.symm hvs.symm
      · exact vcore_right_forbids_short (a2_slotC_vcore hmY hlt hCv hCu) hn.hstarY ht01 ht0d hv_s0 hvs.symm hus.symm
    by_cases hlt_mX : mX < delta₀ + mY
    · have ha_ac : (∃ i, A2SlotA X Y dstar a i) ∨ (∃ j, A2SlotC Y dstar a j) := by
        rcases ha_abc with h | ⟨i, hB⟩ | h
        · exact Or.inl h
        · exact False.elim (a2_kill_B_short_lt hn ht01 ht0d hs0 hlt_mX has hB)
        · exact Or.inr h
      have hb_ac : (∃ i, A2SlotA X Y dstar b i) ∨ (∃ j, A2SlotC Y dstar b j) := by
        rcases hb_abc with h | ⟨i, hB⟩ | h
        · exact Or.inl h
        · exact False.elim (a2_kill_B_short_lt hn ht01 ht0d hs0 hlt_mX hbs hB)
        · exact Or.inr h
      have hc_ac : (∃ i, A2SlotA X Y dstar c i) ∨ (∃ j, A2SlotC Y dstar c j) := by
        rcases hc_abc with h | ⟨i, hB⟩ | h
        · exact Or.inl h
        · exact False.elim (a2_kill_B_short_lt hn ht01 ht0d hs0 hlt_mX hcs hB)
        · exact Or.inr h
      rcases ha_ac with ⟨ia, hAa⟩ | ⟨ja, hCa⟩ <;>
        rcases hb_ac with ⟨ib, hAb⟩ | ⟨jb, hCb⟩ <;>
        rcases hc_ac with ⟨ic, hAc⟩ | ⟨jc, hCc⟩
      · exact kill_2A hab has hbs hAa hAb
      · exact kill_2A hab has hbs hAa hAb
      · exact kill_2A hac has hcs hAa hAc
      · exact kill_2C hbc_ne hbs hcs hCb hCc
      · exact kill_2A hbc_ne hbs hcs hAb hAc
      · exact kill_2C hac has hcs hCa hCc
      · exact kill_2C hab has hbs hCa hCb
      · exact kill_2C hab has hbs hCa hCb
    · have hle_mX : delta₀ + mY ≤ mX := by omega
      have hBY : Blocks1 Y s₀ t₀ := short_to_blocks1Y_of_le hn ht01 ht0d hs0 hle_mX
      have ha_ab : (∃ i, A2SlotA X Y dstar a i) ∨ (∃ i, A2SlotB X Y dstar delta₀ a i) := by
        rcases ha_abc with h | h | ⟨j, hC⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (a2_kill_C_short_le hn ht01 ht0d hs0 hBY has hC)
      have hb_ab : (∃ i, A2SlotA X Y dstar b i) ∨ (∃ i, A2SlotB X Y dstar delta₀ b i) := by
        rcases hb_abc with h | h | ⟨j, hC⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (a2_kill_C_short_le hn ht01 ht0d hs0 hBY hbs hC)
      have hc_ab : (∃ i, A2SlotA X Y dstar c i) ∨ (∃ i, A2SlotB X Y dstar delta₀ c i) := by
        rcases hc_abc with h | h | ⟨j, hC⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (a2_kill_C_short_le hn ht01 ht0d hs0 hBY hcs hC)
      rcases ha_ab with ⟨ia, hAa⟩ | ⟨ia, hBa⟩ <;>
        rcases hb_ab with ⟨ib, hAb⟩ | ⟨ib, hBb⟩ <;>
        rcases hc_ab with ⟨ic, hAc⟩ | ⟨ic, hBc⟩
      · exact kill_2A hab has hbs hAa hAb
      · exact kill_2A hab has hbs hAa hAb
      · exact kill_2A hac has hcs hAa hAc
      · exact kill_2B hbc_ne hbs hcs hBb hBc
      · exact kill_2A hbc_ne hbs hcs hAb hAc
      · exact kill_2B hac has hcs hBa hBc
      · exact kill_2B hab has hbs hBa hBb
      · exact kill_2B hab has hbs hBa hBb
  rcases hs_mem with rfl | rfl | rfl | rfl
  · exact hkill_3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      hn.hb1 hn.hb2 hn.hb3 hn.h01.symm hn.h02.symm hn.h03.symm hn.h12 hn.h13 hn.h23
  · exact hkill_3 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      hn.hb0 hn.hb2 hn.hb3 hn.h01 hn.h12.symm hn.h13.symm hn.h02 hn.h03 hn.h23
  · exact hkill_3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
      hn.hb0 hn.hb1 hn.hb3 hn.h02 hn.h12 hn.h23.symm hn.h01 hn.h03 hn.h13
  · exact hkill_3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
      hn.hb0 hn.hb1 hn.hb2 hn.h03 hn.h13 hn.h23 hn.h01 hn.h02 hn.h12

private theorem vcore_3_bucket_contra {mY q dstar : Nat} {Y : PWord mY q}
    (P : Fin q → Nat → Prop)
    (hinj : ∀ {u v : Fin q} {p : Nat}, P u p → P v p → u = v)
    (hvc : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → P u pu → P v pv → VcoreTwoClose Y dstar u v (pv - pu))
    {a b c : Fin q} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {pa pb pc : Nat} (ha : P a pa) (hb : P b pb) (hc : P c pc) : False := by
  have go : ∀ {x y z : Fin q} {px py pz : Nat},
      x ≠ y → x ≠ z → y ≠ z → px < py → py < pz → P x px → P y py → P z pz → False := by
    intro x y z px py pz hxy_ne hxz_ne hyz_ne hxy hyz hx hy hz
    have h1 := hvc hxy hx hy
    have h2 := hvc hyz hy hz
    have h3 : VcoreTwoClose Y dstar x z ((py - px) + (pz - py)) := by
      rw [show (py - px) + (pz - py) = pz - px by omega]
      exact hvc (by omega) hx hz
    exact vcore_ordered_3_contra h1 h2 h3 hxy_ne hxz_ne hyz_ne
  have hne_ab : pa ≠ pb := fun heq => hab (hinj ha (by rw [heq]; exact hb))
  have hne_ac : pa ≠ pc := fun heq => hac (hinj ha (by rw [heq]; exact hc))
  have hne_bc : pb ≠ pc := fun heq => hbc (hinj hb (by rw [heq]; exact hc))
  rcases Nat.lt_or_gt_of_ne hne_ab with hab_lt | hba_lt
  · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
    · rcases Nat.lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
      · exact go hab hac hbc hab_lt hbc_lt ha hb hc
      · exact go hac hab hbc.symm hac_lt hcb_lt ha hc hb
    · exact go hac.symm hbc.symm hab hca_lt hab_lt hc ha hb
  · rcases Nat.lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
    · rcases Nat.lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
      · exact go hab.symm hbc hac hba_lt hac_lt hb ha hc
      · exact go hbc hab.symm hac.symm hbc_lt hca_lt hb hc ha
    · exact go hbc.symm hac.symm hab.symm hcb_lt hba_lt hc hb ha

private theorem vcore_2_bucket_pair {mY q dstar : Nat} {Y : PWord mY q}
    (P : Fin q → Nat → Prop)
    (hinj : ∀ {u v : Fin q} {p : Nat}, P u p → P v p → u = v)
    (hvc : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → P u pu → P v pv → VcoreTwoClose Y dstar u v (pv - pu))
    {a b : Fin q} (hab : a ≠ b) (ha : ∃ p, P a p) (hb : ∃ p, P b p) :
    ∃ d, VcoreLeftTwoClose Y dstar a b d ∨ VcoreRightTwoClose Y dstar a b d ∨
         VcoreLeftTwoClose Y dstar b a d ∨ VcoreRightTwoClose Y dstar b a d := by
  rcases ha with ⟨pa, hPa⟩
  rcases hb with ⟨pb, hPb⟩
  have hne : pa ≠ pb := fun heq => hab (hinj hPa (by rw [heq]; exact hPb))
  have hvc2 : ∃ d, VcoreTwoClose Y dstar a b d := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨pb - pa, hvc hlt hPa hPb⟩
    · exact ⟨pa - pb, vcore_two_close_symm (hvc hlt hPb hPa)⟩
  rcases hvc2 with ⟨d, h1 | h2 | h3 | h4⟩
  · exact ⟨d, Or.inl h1⟩
  · exact ⟨d, Or.inr (Or.inr (Or.inl h2))⟩
  · exact ⟨d, Or.inr (Or.inl h3)⟩
  · exact ⟨d, Or.inr (Or.inr (Or.inr h4))⟩

private theorem abc_list_split3 {q : Nat} {P₁ P₂ P₃ : Fin q → Prop}
    (l : List (Fin q)) (hmem : ∀ c ∈ l, P₁ c ∨ P₂ c ∨ P₃ c) (hpw : l.Pairwise (· ≠ ·)) :
    ∃ l₁ l₂ l₃ : List (Fin q),
      l₁.length + l₂.length + l₃.length = l.length ∧
      (∀ c ∈ l₁, P₁ c) ∧ (∀ c ∈ l₂, P₂ c) ∧ (∀ c ∈ l₃, P₃ c) ∧
      l₁.Pairwise (· ≠ ·) ∧ l₂.Pairwise (· ≠ ·) ∧ l₃.Pairwise (· ≠ ·) ∧
      (∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) ∧ (∀ a ∈ l₁, ∀ c ∈ l₃, a ≠ c) ∧
      (∀ b ∈ l₂, ∀ c ∈ l₃, b ≠ c) ∧ (∀ a, a ∈ l₁ ∨ a ∈ l₂ ∨ a ∈ l₃ → a ∈ l) := by
  induction l with
  | nil =>
    exact ⟨[], [], [], rfl, by simp, by simp, by simp,
      List.Pairwise.nil, List.Pairwise.nil, List.Pairwise.nil,
      by simp, by simp, by simp, by simp⟩
  | cons x xs ih =>
    have hpw_x := List.pairwise_cons.mp hpw
    rcases ih (fun c hc => hmem c (List.mem_cons_of_mem x hc)) hpw_x.2 with
      ⟨l₁, l₂, l₃, hlen, hp1, hp2, hp3, hw1, hw2, hw3, h12, h13, h23, hsub⟩
    have hx_ne : ∀ b, b ∈ l₁ ∨ b ∈ l₂ ∨ b ∈ l₃ → x ≠ b := fun b hb =>
      hpw_x.1 b (hsub b hb)
    rcases hmem x List.mem_cons_self with hP1 | hP2 | hP3
    · refine ⟨x :: l₁, l₂, l₃, by dsimp; omega, ?_, hp2, hp3,
        List.pairwise_cons.mpr ⟨fun b hb => hx_ne b (Or.inl hb), hw1⟩, hw2, hw3, ?_, ?_, h23, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hP1
        · exact hp1 c hc'
      · intro a ha b hb; rcases List.mem_cons.mp ha with rfl | ha'
        · exact hx_ne b (Or.inr (Or.inl hb))
        · exact h12 a ha' b hb
      · intro a ha c hc; rcases List.mem_cons.mp ha with rfl | ha'
        · exact hx_ne c (Or.inr (Or.inr hc))
        · exact h13 a ha' c hc
      · intro a ha; rcases ha with ha1 | ha2 | ha3
        · rcases List.mem_cons.mp ha1 with rfl | ha1'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub a (Or.inl ha1'))
        · exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inl ha2)))
        · exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inr ha3)))
    · refine ⟨l₁, x :: l₂, l₃, by dsimp; omega, hp1, ?_, hp3,
        hw1, List.pairwise_cons.mpr ⟨fun b hb => hx_ne b (Or.inr (Or.inl hb)), hw2⟩, hw3,
        ?_, h13, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hP2
        · exact hp2 c hc'
      · intro a ha b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact (hx_ne a (Or.inl ha)).symm
        · exact h12 a ha b hb'
      · intro b hb c hc; rcases List.mem_cons.mp hb with rfl | hb'
        · exact hx_ne c (Or.inr (Or.inr hc))
        · exact h23 b hb' c hc
      · intro a ha; rcases ha with ha1 | ha2 | ha3
        · exact List.mem_cons_of_mem _ (hsub a (Or.inl ha1))
        · rcases List.mem_cons.mp ha2 with rfl | ha2'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inl ha2')))
        · exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inr ha3)))
    · refine ⟨l₁, l₂, x :: l₃, by dsimp; omega, hp1, hp2, ?_,
        hw1, hw2, List.pairwise_cons.mpr ⟨fun b hb => hx_ne b (Or.inr (Or.inr hb)), hw3⟩,
        h12, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hP3
        · exact hp3 c hc'
      · intro a ha c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact (hx_ne a (Or.inl ha)).symm
        · exact h13 a ha c hc'
      · intro b hb c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact (hx_ne b (Or.inr (Or.inl hb))).symm
        · exact h23 b hb c hc'
      · intro a ha; rcases ha with ha1 | ha2 | ha3
        · exact List.mem_cons_of_mem _ (hsub a (Or.inl ha1))
        · exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inl ha2)))
        · rcases List.mem_cons.mp ha3 with rfl | ha3'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inr ha3')))

private theorem rect_abc_noshort_false {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hslotABC : ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      (∃ i, A2SlotA X Y dstar c i) ∨
      (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
      (∃ j, A2SlotC Y dstar c j))
    (hkill_211 : ∀ {x₁ x₂ y z : Fin q}, x₁ ≠ x₂ → x₁ ≠ y → x₁ ≠ z → x₂ ≠ y → x₂ ≠ z → y ≠ z →
      ((((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ j, A2SlotC Y dstar x₁ j) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ j, A2SlotC Y dstar x₂ j) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))) → False) :
    False := by
  have hmY := hn.hmY
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  let SlotA (c : Fin q) : Prop := Col4 c ∧ ∃ i, A2SlotA X Y dstar c i
  let SlotB (c : Fin q) : Prop := Col4 c ∧ ∃ i, A2SlotB X Y dstar delta₀ c i
  let SlotC (c : Fin q) : Prop := Col4 c ∧ ∃ j, A2SlotC Y dstar c j
  have hmem : ∀ c ∈ ([c₀, c₁, c₂, c₃] : List (Fin q)), SlotA c ∨ SlotB c ∨ SlotC c := by
    intro c hc
    have h4 : Col4 c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      exact hc
    rcases hslotABC c h4 with h | h | h
    · exact Or.inl ⟨h4, h⟩
    · exact Or.inr (Or.inl ⟨h4, h⟩)
    · exact Or.inr (Or.inr ⟨h4, h⟩)
  have hpw : ([c₀, c₁, c₂, c₃] : List (Fin q)).Pairwise (· ≠ ·) := by
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_,
      List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun _ hb => ?_, List.Pairwise.nil⟩⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact hn.h01
      · exact hn.h02
      · exact hn.h03
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hn.h12
      · exact hn.h13
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rw [hb]; exact hn.h23
    · simp at hb
  rcases abc_list_split3 [c₀, c₁, c₂, c₃] hmem hpw with
    ⟨l₁, l₂, l₃, hlen, hp1, hp2, hp3, hw1, hw2, hw3, h12, h13, h23, _⟩
  dsimp [List.length] at hlen
  have hinjA : ∀ {u v : Fin q} {p : Nat}, A2SlotA X Y dstar u p → A2SlotA X Y dstar v p → u = v :=
    fun hu hv => sym_col_inj_r (hu.2.2.1.symm.trans hv.2.2.1)
  have hvcA : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → A2SlotA X Y dstar u pu → A2SlotA X Y dstar v pv →
      VcoreTwoClose Y dstar u v (pv - pu) := fun hlt hu hv =>
    vcore_two_close_symm (Or.inl (a2_slotA_vcore hmY hlt hu hv))
  have hinjB : ∀ {u v : Fin q} {p : Nat}, A2SlotB X Y dstar delta₀ u p → A2SlotB X Y dstar delta₀ v p → u = v :=
    fun hu hv => sym_col_inj_r (hu.2.2.2.1.symm.trans hv.2.2.2.1)
  have hvcB : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → A2SlotB X Y dstar delta₀ u pu →
      A2SlotB X Y dstar delta₀ v pv → VcoreTwoClose Y dstar u v (pv - pu) := fun hlt hu hv =>
    Or.inr (Or.inr (Or.inl (a2_slotB_vcore hmY hlt hu hv)))
  have hinjC : ∀ {u v : Fin q} {p : Nat}, A2SlotC Y dstar u p → A2SlotC Y dstar v p → u = v :=
    fun hu hv => sym_col_inj_r (hu.2.2.1.symm.trans hv.2.2.1)
  have hvcC : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → A2SlotC Y dstar u pu → A2SlotC Y dstar v pv →
      VcoreTwoClose Y dstar u v (pv - pu) := fun hlt hu hv =>
    Or.inr (Or.inr (Or.inl (a2_slotC_vcore hmY hlt hu hv)))
  have kill3_of : ∀ (P : Fin q → Nat → Prop)
      (hinj : ∀ {u v : Fin q} {p : Nat}, P u p → P v p → u = v)
      (hvc : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → P u pu → P v pv → VcoreTwoClose Y dstar u v (pv - pu))
      (l : List (Fin q)) (hlp : ∀ c ∈ l, Col4 c ∧ ∃ p, P c p) (hlw : l.Pairwise (· ≠ ·))
      (hl3 : 3 ≤ l.length), False := by
    intro P hinj hvc l hlp hlw hl3
    match l with
    | a :: b :: c :: _ =>
      have ha_p := (hlp a List.mem_cons_self).2
      have hb_p := (hlp b (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have hc_p := (hlp c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
      have hw_a := List.pairwise_cons.mp hlw
      have hw_b := List.pairwise_cons.mp hw_a.2
      rcases ha_p with ⟨pa, hPa⟩; rcases hb_p with ⟨pb, hPb⟩; rcases hc_p with ⟨pc, hPc⟩
      exact vcore_3_bucket_contra P hinj hvc
        (hw_a.1 b List.mem_cons_self)
        (hw_a.1 c (List.mem_cons_of_mem _ List.mem_cons_self))
        (hw_b.1 c List.mem_cons_self) hPa hPb hPc
    | [] | [_] | [_, _] => dsimp [List.length] at hl3; omega
  by_cases hlen1 : 3 ≤ l₁.length
  · exact kill3_of (A2SlotA X Y dstar) hinjA hvcA l₁ hp1 hw1 hlen1
  by_cases hlen2 : 3 ≤ l₂.length
  · exact kill3_of (A2SlotB X Y dstar delta₀) hinjB hvcB l₂ hp2 hw2 hlen2
  by_cases hlen3 : 3 ≤ l₃.length
  · exact kill3_of (A2SlotC Y dstar) hinjC hvcC l₃ hp3 hw3 hlen3
  match l₁, l₂, l₃ with
  | [a₁, a₂], [b₁, b₂], _ =>
    have hw1' := (List.pairwise_cons.mp hw1).1 a₂ List.mem_cons_self
    have hw2' := (List.pairwise_cons.mp hw2).1 b₂ List.mem_cons_self
    rcases vcore_2_bucket_pair (A2SlotA X Y dstar) hinjA hvcA hw1'
      (hp1 a₁ List.mem_cons_self).2 (hp1 a₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2 with ⟨d₁, hd1⟩
    rcases vcore_2_bucket_pair (A2SlotB X Y dstar delta₀) hinjB hvcB hw2'
      (hp2 b₁ List.mem_cons_self).2 (hp2 b₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2 with ⟨d₂, hd2⟩
    exact vcore_44_any_contra hd1 hd2
      (h12 a₁ List.mem_cons_self b₁ List.mem_cons_self)
      (h12 a₁ List.mem_cons_self b₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      (h12 a₂ (List.mem_cons_of_mem _ List.mem_cons_self) b₁ List.mem_cons_self)
      (h12 a₂ (List.mem_cons_of_mem _ List.mem_cons_self) b₂ (List.mem_cons_of_mem _ List.mem_cons_self))
  | [a₁, a₂], _, [c₁, c₂] =>
    have hw1' := (List.pairwise_cons.mp hw1).1 a₂ List.mem_cons_self
    have hw3' := (List.pairwise_cons.mp hw3).1 c₂ List.mem_cons_self
    rcases vcore_2_bucket_pair (A2SlotA X Y dstar) hinjA hvcA hw1'
      (hp1 a₁ List.mem_cons_self).2 (hp1 a₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2 with ⟨d₁, hd1⟩
    rcases vcore_2_bucket_pair (A2SlotC Y dstar) hinjC hvcC hw3'
      (hp3 c₁ List.mem_cons_self).2 (hp3 c₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2 with ⟨d₂, hd2⟩
    exact vcore_44_any_contra hd1 hd2
      (h13 a₁ List.mem_cons_self c₁ List.mem_cons_self)
      (h13 a₁ List.mem_cons_self c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      (h13 a₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₁ List.mem_cons_self)
      (h13 a₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
  | _, [b₁, b₂], [c₁, c₂] =>
    have hw2' := (List.pairwise_cons.mp hw2).1 b₂ List.mem_cons_self
    have hw3' := (List.pairwise_cons.mp hw3).1 c₂ List.mem_cons_self
    rcases vcore_2_bucket_pair (A2SlotB X Y dstar delta₀) hinjB hvcB hw2'
      (hp2 b₁ List.mem_cons_self).2 (hp2 b₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2 with ⟨d₁, hd1⟩
    rcases vcore_2_bucket_pair (A2SlotC Y dstar) hinjC hvcC hw3'
      (hp3 c₁ List.mem_cons_self).2 (hp3 c₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2 with ⟨d₂, hd2⟩
    exact vcore_44_any_contra hd1 hd2
      (h23 b₁ List.mem_cons_self c₁ List.mem_cons_self)
      (h23 b₁ List.mem_cons_self c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      (h23 b₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₁ List.mem_cons_self)
      (h23 b₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
  | [a₁, a₂], [b], [c] =>
    have hw1' := (List.pairwise_cons.mp hw1).1 a₂ List.mem_cons_self
    exact hkill_211 hw1'
      (h12 a₁ List.mem_cons_self b List.mem_cons_self)
      (h13 a₁ List.mem_cons_self c List.mem_cons_self)
      (h12 a₂ (List.mem_cons_of_mem _ List.mem_cons_self) b List.mem_cons_self)
      (h13 a₂ (List.mem_cons_of_mem _ List.mem_cons_self) c List.mem_cons_self)
      (h23 b List.mem_cons_self c List.mem_cons_self)
      (Or.inl ⟨hp1 a₁ List.mem_cons_self, hp1 a₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        hp2 b List.mem_cons_self, hp3 c List.mem_cons_self⟩)
  | [a], [b₁, b₂], [c] =>
    have hw2' := (List.pairwise_cons.mp hw2).1 b₂ List.mem_cons_self
    exact hkill_211 hw2'
      (h12 a List.mem_cons_self b₁ List.mem_cons_self).symm
      (h23 b₁ List.mem_cons_self c List.mem_cons_self)
      (h12 a List.mem_cons_self b₂ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
      (h23 b₂ (List.mem_cons_of_mem _ List.mem_cons_self) c List.mem_cons_self)
      (h13 a List.mem_cons_self c List.mem_cons_self)
      (Or.inr (Or.inl ⟨hp2 b₁ List.mem_cons_self, hp2 b₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        hp1 a List.mem_cons_self, hp3 c List.mem_cons_self⟩))
  | [a], [b], [c₁, c₂] =>
    have hw3' := (List.pairwise_cons.mp hw3).1 c₂ List.mem_cons_self
    exact hkill_211 hw3'
      (h13 a List.mem_cons_self c₁ List.mem_cons_self).symm
      (h23 b List.mem_cons_self c₁ List.mem_cons_self).symm
      (h13 a List.mem_cons_self c₂ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
      (h23 b List.mem_cons_self c₂ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
      (h12 a List.mem_cons_self b List.mem_cons_self)
      (Or.inr (Or.inr ⟨hp3 c₁ List.mem_cons_self, hp3 c₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        hp1 a List.mem_cons_self, hp2 b List.mem_cons_self⟩))
  | [], [], _ | [], [_], [] | [], [_], [_] | [], [_, _], [] | [], [_, _], [_]
  | [_], [], [] | [_], [], [_] | [_], [_], [] | [_], [_], [_]
  | [_, _], [], [] | [_, _], [], [_] | [_, _], [_], []
  | _ :: _ :: _ :: _, _, _ | _, _ :: _ :: _ :: _, _ | _, _, _ :: _ :: _ :: _ =>
    exact False.elim (by dsimp [List.length] at hlen hlen1 hlen2 hlen3; omega)

private theorem a1b_p0_shift_match {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_lt : p₀ < mX - 1 - dstar) (hdelta_p0 : delta₀ ≤ p₀) (hfm0 : FullMatch1 X p₀) :
    ∀ (x : Nat) (_hx : x ≤ dstar) (hy : (p₀ - delta₀) + x < mY),
      X ⟨x, by have := hn.hmX; have := hn.hmY; omega⟩ = Y ⟨(p₀ - delta₀) + x, hy⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY
  intro x _hx hy
  have hfx := hfm0 x (by omega)
  have hfc := hn.hfc0.2 (x + p₀) (by omega) ((p₀ - delta₀) + x) hy (by omega)
  exact hfx.trans hfc

private theorem a12_r0_shift_match {mX mY q dstar delta₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hfm0_r : FullMatchCross X Y (-(r₀ : Int))) :
    ∀ (x : Nat) (_hx : x ≤ dstar) (hy : r₀ + x < mY),
      X ⟨x, by have := hn.hmX; have := hn.hmY; omega⟩ = Y ⟨r₀ + x, hy⟩ := by
  have hmX := hn.hmX; have hmY := hn.hmY
  intro x _hx hy
  exact hfm0_r.2 x (by omega) (r₀ + x) hy (by omega)

private theorem rect_caseA1b_false {mX mY q dstar delta₀ p₀ p₁ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (_hp1_gt : p₀ < p₁) (_hp1_lt : p₁ < mX - 1 - dstar) (_hfm1 : FullMatch1 X p₁)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int))) :
    False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hb1, hb2, hb3, hb4⟩
  by_cases hshort : ∃ s₀ t₀, (s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃) ∧
      1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ s₀ t₀
  · rcases hshort with ⟨s₀, t₀, hs_mem, ht01, ht0d, hs0⟩
    exact rect_abc_short_false hn ht01 ht0d hs_mem hs0
      (fun c => a1_long_slotABC hn hp0_pos hp0_lt hfm0 hp0_min hnoA2 (c := c))
  · have hnoshort : ∀ (c : Fin q), (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
        ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t := fun c hc t ht1 htd hd =>
      hshort ⟨c, t, hc, ht1, htd, hd⟩
    have hmem_blocks : ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c := by
      intro c hc; rcases hc with rfl | rfl | rfl | rfl
      · exact hn.hb0
      · exact hn.hb1
      · exact hn.hb2
      · exact hn.hb3
    refine rect_abc_noshort_false hn (fun c hc =>
      a1_long_slotABC hn hp0_pos hp0_lt hfm0 hp0_min hnoA2 hc (hmem_blocks c hc) (hnoshort c hc)) ?_
    intro x₁ x₂ y z h12 h1y _h1z h2y _h2z _hyz hcfg
    let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
    rcases a2b_noshort_hex0 hmY h12 hcfg with ⟨k₀, hk0_1, hk0_d, hex_k⟩
    rcases a2b_noshort_min_col4 hmY Col4 k₀ hk0_1 hk0_d hex_k with
      ⟨m₀, hm0_1, hm0_d, ⟨hm0_ltY, cm₀, hcm0_mem, hYm0⟩, hmin_m0⟩
    have hreach_m0 : Reach2 X Y dstar (.inr ⟨dstar + m₀, hm0_ltY⟩) :=
      hn.hreach (.inr ⟨dstar + m₀, hm0_ltY⟩) (by
        dsimp [pairAt]; rw [hYm0]; rcases hcm0_mem with rfl | rfl | rfl | rfl <;> simp)
    have hslot_m0 := rect_caseA1_reach2 hn hp0_pos hp0_lt hfm0 hp0_min hnoA2
      (.inr ⟨dstar + m₀, hm0_ltY⟩) hreach_m0
    have hbranch : mY - 1 - dstar ≤ dstar + m₀ ∨ p₀ - delta₀ ≤ dstar + m₀ := by
      clear hcfg
      dsimp [CaseA1Slot] at hslot_m0
      rcases hslot_m0 with h | h | h | h
      · exact False.elim (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact False.elim (by omega)
    rcases hbranch with hmY_le | hp_le
    · have hmY_bd : mY ≤ 2 * dstar + m₀ + 1 := by clear hcfg; omega
      exact a1b_noshort_kill_mY hn hm0_1 hm0_d hmY_bd hmin_m0 h12 hcfg
    · have hp_d1 : dstar + 1 ≤ p₀ - delta₀ := by clear hcfg; omega
      exact a2b_noshort_kill_b0 hn hp_d1 (a1b_p0_shift_match hn hp0_lt (by omega) hfm0)
        hm0_1 hm0_d hp_le hmin_m0 h12 h1y h2y hcfg

private theorem rect_caseA1_false {mX mY q dstar delta₀ p₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0 : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hnoA2 : ∀ r, 0 < r → r < mY - 1 - dstar → ¬ FullMatchCross X Y (-(r : Int))) :
    False := by
  by_cases hp1 : ∃ p₁, p₀ < p₁ ∧ p₁ < mX - 1 - dstar ∧ FullMatch1 X p₁
  · rcases hp1 with ⟨p₁, hp1_gt, hp1_lt, hfm1⟩
    exact rect_caseA1b_false hn hp0_pos hp0_lt hfm0 hp0_min hp1_gt hp1_lt hfm1 hnoA2
  · exact rect_caseA1a_false hn hp0_pos hp0_lt hfm0 hp0_min
      (fun p hp_gt hp_lt hfm => hp1 ⟨p, hp_gt, hp_lt, hfm⟩) hnoA2

/-! ### Part 10: Case A12 and `rect_two_sided_11_false` -/

private def CaseA12Slot (mX mY dstar delta₀ p₀ r₀ : Nat) : VSlot mX mY → Prop
  | .inl i =>
      i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val ∨
      (delta₀ ≤ i.val ∧ i.val ≤ delta₀ + dstar) ∨
      (delta₀ + mY - 1 - dstar ≤ i.val ∧ i.val ≤ delta₀ + mY - 1) ∨
      p₀ ≤ i.val ∨ i.val < mX - p₀ ∨
      delta₀ + r₀ ≤ i.val ∨ i.val < mY - r₀
  | .inr j =>
      j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val ∨
      p₀ ≤ delta₀ + j.val ∨ delta₀ + j.val < mX - p₀ ∨
      r₀ ≤ j.val

private theorem rect_caseA12_reach2 {mX mY q dstar delta₀ p₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0_p : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0_r : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u → CaseA12Slot mX mY dstar delta₀ p₀ r₀ u := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0_p with ⟨hb1_p, hb2_p, hb3_p, hb4_p⟩
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0_r with ⟨hb1_r, hb2_r, hb3_r⟩
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i =>
      dsimp [CaseA12Slot, vslotDist2, slotDist] at hd ⊢; omega
    | inr j =>
      dsimp [CaseA12Slot, vslotDist2, slotDist] at hd ⊢; omega
  | step u v hru hedge _ ih =>
    have hstep_edge : ∀ {a b : VSlot mX mY},
        ((∃ i₁ i₂ p, 0 < p ∧ FullMatch1 X p ∧ i₂.val = i₁.val + p ∧
            ((a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))) ∨
         (∃ j₁ j₂ p, 0 < p ∧ FullMatch1 Y p ∧ j₂.val = j₁.val + p ∧
            ((a = .inr j₁ ∧ b = .inr j₂) ∨ (a = .inr j₂ ∧ b = .inr j₁))) ∨
         (∃ i j delta, FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
            ((a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i)))) →
        CaseA12Slot mX mY dstar delta₀ p₀ r₀ a →
        CaseA12Slot mX mY dstar delta₀ p₀ r₀ b := by
      intro a b hed hSa
      rcases hed with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨i, j, delta, hfmC, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hp_ge : p₀ ≤ p :=
          if hlt : p < mX - 1 - dstar then hp0_min p hp0 hlt hfmX else by omega
        dsimp [CaseA12Slot]; omega
      · have hp_ge : p₀ ≤ p :=
          if hlt : p < mX - 1 - dstar then hp0_min p hp0 hlt hfmX else by omega
        have := i₂.isLt
        dsimp [CaseA12Slot]; omega
      · have hp_ge : mY - dstar ≤ p := by
          apply Classical.byContradiction; intro hlt
          have hst := hfmY dstar (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
          have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
          dsimp at h2; omega
        dsimp [CaseA12Slot]; omega
      · have hp_ge : mY - dstar ≤ p := by
          apply Classical.byContradiction; intro hlt
          have hst := hfmY dstar (by omega)
          rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
          have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
          dsimp at h2; omega
        have := j₂.isLt
        dsimp [CaseA12Slot]; omega
      · by_cases hlt0 : delta < 0
        · let r := (-delta).toNat
          have hr_pos : 0 < r := by omega
          have hr_eq : delta = -(r : Int) := by omega
          rw [hr_eq] at hfmC hrel
          by_cases hlt_r : r < mY - 1 - dstar
          · have hr0_le := hr0_min r hr_pos hlt_r hfmC
            dsimp [CaseA12Slot]; omega
          · dsimp [CaseA12Slot]; omega
        · have hge0 : 0 ≤ delta := by omega
          by_cases hlt_d : delta < (delta₀ : Int)
          · exfalso
            have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
            have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
            dsimp at hst; omega
          · by_cases heq : delta = (delta₀ : Int)
            · dsimp [CaseA12Slot] at hSa ⊢
              rcases hSa with h | h | h | h | h | h | h | h <;> omega
            · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
              have := i.isLt
              dsimp [CaseA12Slot]; omega
      · by_cases hlt0 : delta < 0
        · let r := (-delta).toNat
          have hr_pos : 0 < r := by omega
          have hr_eq : delta = -(r : Int) := by omega
          rw [hr_eq] at hfmC hrel
          by_cases hlt_r : r < mY - 1 - dstar
          · have hr0_le := hr0_min r hr_pos hlt_r hfmC
            have := j.isLt
            dsimp [CaseA12Slot]; omega
          · have := j.isLt
            dsimp [CaseA12Slot]; omega
        · have hge0 : 0 ≤ delta := by omega
          by_cases hlt_d : delta < (delta₀ : Int)
          · exfalso
            have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
            have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
            dsimp at hst; omega
          · by_cases heq : delta = (delta₀ : Int)
            · dsimp [CaseA12Slot] at hSa ⊢
              rcases hSa with h | h | h | h | h
              · exact Or.inr (Or.inr (Or.inl (by omega)))
              · have := j.isLt
                exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
            · have hge := rect_no_wide_xy_pos hn (by omega) hfmC
              have := i.isLt
              dsimp [CaseA12Slot]; omega
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact hstep_edge (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inl ⟨hu, hv⟩⟩) ih
    · exact hstep_edge (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inr ⟨hu, hv⟩⟩) ih
    · exact hstep_edge (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inl ⟨hu, hv⟩⟩)) ih
    · exact hstep_edge (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inr ⟨hu, hv⟩⟩)) ih
    · exact hstep_edge (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inl ⟨hu, hv⟩⟩)) ih
    · exact hstep_edge (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inr ⟨hu, hv⟩⟩)) ih

private theorem a12_long_slotABC {mX mY q dstar delta₀ p₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0_p : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0_r : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb_c : Blocks2 X Y c)
    (hlong : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) :
    (∃ i, A2SlotA X Y dstar c i) ∨
    (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
    (∃ j, A2SlotC Y dstar c j) := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0_p with ⟨hb1_p, hb2_p, hb3_p, hb4_p⟩
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0_r with ⟨hb1_r, hb2_r, hb3_r⟩
  apply Classical.byContradiction
  intro hnone
  have hnoA : ∀ i, ¬ A2SlotA X Y dstar c i := fun i h => hnone (Or.inl ⟨i, h⟩)
  have hnoB : ∀ i, ¬ A2SlotB X Y dstar delta₀ c i := fun i h => hnone (Or.inr (Or.inl ⟨i, h⟩))
  have hnoC : ∀ j, ¬ A2SlotC Y dstar c j := fun j h => hnone (Or.inr (Or.inr ⟨j, h⟩))
  let Win : VSlot mX mY → Prop := fun u => match u with
    | .inl i =>
        (i.val < delta₀ ∧ X i = .col c ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i.val) (hkY : dstar - k < mY),
            X ⟨i.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (hkY : dstar + k < mY),
            ∃ hik : i.val + k < mX, X ⟨i.val + k, hik⟩ = Y ⟨dstar + k, hkY⟩)) ∨
        (dstar + delta₀ + dstar + 1 ≤ i.val ∧ X i = .col c ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i.val) (hkY : dstar - k < mY),
            X ⟨i.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
          (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hik : i.val + k < mX) (hkY : dstar + k < mY),
            X ⟨i.val + k, by omega⟩ = Y ⟨dstar + k, hkY⟩))
    | .inr j =>
        (2 * dstar + 1 ≤ j.val ∨ r₀ ≤ j.val) ∧ Y j = .col c ∧
        (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hkj : k ≤ j.val) (hkY : dstar - k < mY),
          Y ⟨j.val - k, by omega⟩ = Y ⟨dstar - k, hkY⟩) ∧
        (∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hjk : j.val + k < mY) (hkY : dstar + k < mY),
          Y ⟨j.val + k, by omega⟩ = Y ⟨dstar + k, hkY⟩)
  have hnot_win : ∀ u : VSlot mX mY, Reach2 X Y dstar u → ¬ Win u := by
    intro u hreach
    induction hreach with
    | shell u _ hd =>
      cases u with
      | inl i =>
        dsimp [Win, vslotDist2, slotDist] at hd ⊢
        rintro (⟨hi_lt, hXc, hL, hR⟩ | ⟨hi_B1, hXc, hL, hR⟩)
        · have hi_d : i.val ≤ dstar := by omega
          exact hnoA i.val ⟨hi_d, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
        · have hi_shell : mX - 1 - dstar ≤ i.val := by omega
          exact hnoB i.val ⟨hi_shell, hi_B1, i.isLt, hXc, hL, hR⟩
      | inr j =>
        dsimp [Win, vslotDist2, slotDist] at hd ⊢
        rintro ⟨hj_bd, hYc, hL, hR⟩
        have hj_shell : mY - 1 - dstar ≤ j.val := by omega
        exact hnoC j.val ⟨hj_shell, j.isLt, hYc, hL, hR⟩
    | step u v _ hedge _ ih =>
      intro hWv
      have htransfer : ∀ {a b : VSlot mX mY},
          ((∃ i₁ i₂ p, 0 < p ∧ FullMatch1 X p ∧ i₂.val = i₁.val + p ∧
              ((a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))) ∨
           (∃ j₁ j₂ p, 0 < p ∧ FullMatch1 Y p ∧ j₂.val = j₁.val + p ∧
              ((a = .inr j₁ ∧ b = .inr j₂) ∨ (a = .inr j₂ ∧ b = .inr j₁))) ∨
           (∃ i j delta, FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
              ((a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i)))) →
          Win b → Win a := by
        intro a b hed hWb
        rcases hed with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨i, j, delta, hfmC, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hp_ge : p₀ ≤ p :=
            if hlt : p < mX - 1 - dstar then hp0_min p hp0 hlt hfmX else by omega
          dsimp [Win] at hWb ⊢
          rcases hWb with ⟨_, _, _, _⟩ | ⟨hi2_B1, hXc, hL, hR⟩
          · have := i₂.isLt; omega
          · by_cases hi2_sh : mX - 1 - dstar ≤ i₂.val
            · exact absurd ⟨hi2_sh, hi2_B1, i₂.isLt, hXc, hL, hR⟩ (hnoB i₂.val)
            · have hi1_del : i₁.val < delta₀ := by have := i₂.isLt; omega
              refine Or.inl ⟨hi1_del, ?_, ?_, ?_⟩
              · have hfx := hfmX i₁.val (by omega)
                have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
                rw [hidx, hXc] at hfx; exact hfx
              · intro k hk1 hkd hki hkY
                have hfx := hfmX (i₁.val - k) (by omega)
                have hidx : (⟨i₁.val - k + p, by omega⟩ : Fin mX) = ⟨i₂.val - k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hfx
                exact hfx.trans (hL k hk1 hkd (by omega) hkY)
              · intro k hk1 hkd hkY
                have hik1 : i₁.val + k < mX := by omega
                refine ⟨hik1, ?_⟩
                have hfx := hfmX (i₁.val + k) (by omega)
                have hidx : (⟨i₁.val + k + p, by omega⟩ : Fin mX) = ⟨i₂.val + k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hfx
                exact hfx.trans (hR k hk1 hkd (by omega) hkY)
        · have hp_ge : p₀ ≤ p :=
            if hlt : p < mX - 1 - dstar then hp0_min p hp0 hlt hfmX else by omega
          dsimp [Win] at hWb ⊢
          rcases hWb with ⟨_hlt, hXc, hL, hR⟩ | ⟨hi1_B1, _, _, _⟩
          · by_cases hi1_d : i₁.val ≤ dstar
            · exact absurd ⟨hi1_d, i₁.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
                (hnoA i₁.val)
            · refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
              · have hfx := hfmX i₁.val (by omega)
                have hidx : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
                rw [hidx] at hfx; exact hfx.symm.trans hXc
              · intro k hk1 hkd _hki hkY
                have hfx := hfmX (i₁.val - k) (by omega)
                have hidx : (⟨i₁.val - k + p, by omega⟩ : Fin mX) = ⟨i₂.val - k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hfx
                exact hfx.symm.trans (hL k hk1 hkd (by omega) hkY)
              · intro k hk1 hkd hik hkY
                rcases hR k hk1 hkd hkY with ⟨hik1, hEq⟩
                have hfx := hfmX (i₁.val + k) (by omega)
                have hidx1 : (⟨i₁.val + k, by omega⟩ : Fin mX) = ⟨i₁.val + k, hik1⟩ := Fin.ext rfl
                have hidx2 : (⟨i₁.val + k + p, by omega⟩ : Fin mX) = ⟨i₂.val + k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx1, hidx2] at hfx
                exact hfx.symm.trans hEq
          · have := i₂.isLt; omega
        · have hp_ge : mY - dstar ≤ p := by
            apply Classical.byContradiction; intro hlt
            have hst := hfmY dstar (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
            have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
            dsimp at h2; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨_, hYc, hL, hR⟩
          exact absurd ⟨by have := j₂.isLt; omega, j₂.isLt, hYc, hL, hR⟩ (hnoC j₂.val)
        · have hp_ge : mY - dstar ≤ p := by
            apply Classical.byContradiction; intro hlt
            have hst := hfmY dstar (by omega)
            rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at hst
            have h2 := (hn.hstarY ⟨dstar + p, by omega⟩).mp hst.symm
            dsimp at h2; omega
          dsimp [Win] at hWb
          rcases hWb with ⟨hj1_bd, _, _, _⟩
          have := j₂.isLt; omega
        · dsimp [Win] at hWb ⊢
          rcases hWb with ⟨hj_bd, hYc, hL, hR⟩
          by_cases hlt0 : delta < 0
          · let r := (-delta).toNat
            have hr_pos : 0 < r := by omega
            have hr_eq : delta = -(r : Int) := by omega
            rw [hr_eq] at hfmC hrel
            by_cases hlt_r : r < mY - 1 - dstar
            · have hr0_le := hr0_min r hr_pos hlt_r hfmC
              by_cases hi_del : i.val < delta₀
              · have hXeq : X i = .col c := (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).trans hYc
                refine Or.inl ⟨hi_del, hXeq, ?_, ?_⟩
                · intro k hk1 hkd hki hkY
                  exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                    (hL k hk1 hkd (by omega) hkY)
                · intro k hk1 hkd hkY
                  by_cases hjk : j.val + k < mY
                  · refine ⟨by omega, ?_⟩
                    exact (hfmC.2 (i.val + k) (by omega) (j.val + k) hjk (by omega)).trans
                      (hR k hk1 hkd hjk hkY)
                  · exfalso; exact hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩
              · exfalso
                have hj_C : mY - 1 - dstar ≤ j.val := by omega
                exact hnoC j.val ⟨hj_C, j.isLt, hYc, hL, hR⟩
            · exfalso
              have hj_C : mY - 1 - dstar ≤ j.val := by have := j.isLt; omega
              exact hnoC j.val ⟨hj_C, j.isLt, hYc, hL, hR⟩
          · have hge0 : 0 ≤ delta := by omega
            by_cases hlt_d : delta < (delta₀ : Int)
            · exfalso
              have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
              rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
              have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
              dsimp at hst; omega
            · by_cases heq : delta = (delta₀ : Int)
              · have hij : i.val = delta₀ + j.val := by omega
                by_cases hj_lo : 2 * dstar + 1 ≤ j.val
                · refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
                  · exact (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).trans hYc
                  · intro k hk1 hkd hki hkY
                    exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                      (hL k hk1 hkd (by omega) hkY)
                  · intro k hk1 hkd hik hkY
                    by_cases hjk : j.val + k < mY
                    · exact (hfmC.2 (i.val + k) hik (j.val + k) hjk (by omega)).trans
                        (hR k hk1 hkd hjk hkY)
                    · exfalso; exact hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩
                · exfalso
                  have hj_r0 : r₀ ≤ j.val := by rcases hj_bd with h | h <;> omega
                  have hj_d : j.val - r₀ ≤ dstar := by omega
                  have hXeq : X ⟨j.val - r₀, by omega⟩ = .col c :=
                    (hfm0_r.2 (j.val - r₀) (by omega) j.val j.isLt (by omega)).trans hYc
                  exact hnoA (j.val - r₀) ⟨hj_d, by omega, hXeq,
                    fun k hk1 hki hkY =>
                      (hfm0_r.2 (j.val - r₀ - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                        (hL k hk1 (by omega) (by omega) hkY),
                    fun k hk1 hkd hkY =>
                      if hjk : j.val + k < mY then
                        ⟨by omega, (hfm0_r.2 (j.val - r₀ + k) (by omega) (j.val + k) hjk (by omega)).trans
                          (hR k hk1 hkd hjk hkY)⟩
                      else False.elim (hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩)⟩
              · exfalso
                have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                have := i.isLt; omega
        · dsimp [Win] at hWb ⊢
          rcases hWb with ⟨hi_del, hXc, hL, hR⟩ | ⟨hi_B1, hXc, hL, hR⟩
          · by_cases hlt0 : delta < 0
            · let r := (-delta).toNat
              have hr_pos : 0 < r := by omega
              have hr_eq : delta = -(r : Int) := by omega
              rw [hr_eq] at hfmC hrel
              by_cases hlt_r : r < mY - 1 - dstar
              · have hr0_le := hr0_min r hr_pos hlt_r hfmC
                have hYeq : Y j = .col c := (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).symm.trans hXc
                refine ⟨Or.inr (by omega), hYeq, ?_, ?_⟩
                · intro k hk1 hkd hkj hkY
                  by_cases hki : k ≤ i.val
                  · exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).symm.trans
                      (hL k hk1 hkd hki hkY)
                  · exfalso
                    exact hnoA i.val ⟨by omega, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
                · intro k hk1 hkd hjk hkY
                  have hXY := hfmC.2 (i.val + k) (by omega) (j.val + k) hjk (by omega)
                  rcases hR k hk1 hkd hkY with ⟨_hik, hEq⟩
                  exact hXY.symm.trans hEq
              · exfalso
                have hi_d : i.val ≤ dstar := by have := j.isLt; omega
                exact hnoA i.val ⟨hi_d, i.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
            · have hge0 : 0 ≤ delta := by omega
              by_cases hlt_d : delta < (delta₀ : Int)
              · exfalso
                have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
                rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
                have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
                dsimp at hst; omega
              · by_cases heq : delta = (delta₀ : Int)
                · omega
                · have hge := rect_no_wide_xy_pos hn (by omega) hfmC; omega
          · by_cases hlt0 : delta < 0
            · let r := (-delta).toNat
              have hr_pos : 0 < r := by omega
              have hr_eq : delta = -(r : Int) := by omega
              rw [hr_eq] at hfmC hrel
              by_cases hlt_r : r < mY - 1 - dstar
              · have hr0_le := hr0_min r hr_pos hlt_r hfmC
                have := j.isLt; exfalso; omega
              · have := j.isLt; exfalso; omega
            · have hge0 : 0 ≤ delta := by omega
              by_cases hlt_d : delta < (delta₀ : Int)
              · exfalso
                have h0 := hfmC.2 (dstar + delta.toNat) (by omega) dstar (by omega) (by omega)
                rw [(hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at h0
                have hst := (hn.hstarX ⟨dstar + delta.toNat, by omega⟩).mp h0
                dsimp at hst; omega
              · by_cases heq : delta = (delta₀ : Int)
                · have hij : i.val = delta₀ + j.val := by omega
                  have hYeq : Y j = .col c := (hfmC.2 i.val i.isLt j.val j.isLt (by omega)).symm.trans hXc
                  refine ⟨Or.inl (by omega), hYeq, ?_, ?_⟩
                  · intro k hk1 hkd hkj hkY
                    exact (hfmC.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).symm.trans
                      (hL k hk1 hkd (by omega) hkY)
                  · intro k hk1 hkd hjk hkY
                    by_cases hik : i.val + k < mX
                    · exact (hfmC.2 (i.val + k) hik (j.val + k) hjk (by omega)).symm.trans
                        (hR k hk1 hkd hik hkY)
                    · exfalso; exact hnoB i.val ⟨by omega, hi_B1, i.isLt, hXc, hL, hR⟩
                · exfalso
                  have hge := rect_no_wide_xy_pos hn (by omega) hfmC
                  exact hnoB i.val ⟨by omega, hi_B1, i.isLt, hXc, hL, hR⟩
      rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
          ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ih (htransfer (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inl ⟨hu, hv⟩⟩) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inr ⟨hu, hv⟩⟩) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inl ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inr ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inl ⟨hu, hv⟩⟩)) hWv)
      · exact ih (htransfer (a := u) (b := v) (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inr ⟨hu, hv⟩⟩)) hWv)
  rcases rect_blocks2_to_disp hn hb_c with ⟨t, ht1, _htmax, hdisp⟩
  clear _htmax
  have htd : dstar + 1 ≤ t := Classical.byContradiction fun hle => hlong t ht1 (by omega) hdisp
  rcases rect_disp_long_to_side hn htd hdisp with hXL | hXR | hYR
  · have hxt := hXL.2.1
    have hx_del : dstar + delta₀ - t < delta₀ := by omega
    have hxm : dstar + delta₀ - t < mX := by omega
    let u₀ : VSlot mX mY := .inl ⟨dstar + delta₀ - t, hxm⟩
    have hpat : pairAt X Y u₀ = .col c := by dsimp [u₀, pairAt]; exact onXL_at hn hXL
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) (Or.inl ⟨hx_del, onXL_at hn hXL, ?_, ?_⟩)
    · intro k hk1 hkd hki hkY
      dsimp [u₀] at hki ⊢
      exact onXL_shift_neg hn hXL hk1 hkd (by omega)
    · intro k hk1 hkd hkY
      dsimp [u₀]
      refine ⟨by omega, ?_⟩
      exact onXL_shift_pos hn hXL hk1 hkd
  · have hxt := hXR.2.1
    let x := dstar + delta₀ + t
    have hx_B1 : dstar + delta₀ + dstar + 1 ≤ x := by dsimp [x]; omega
    have hxm : x < mX := by omega
    let u₀ : VSlot mX mY := .inl ⟨x, hxm⟩
    have hpat : pairAt X Y u₀ = .col c := by dsimp [u₀, pairAt]; exact onXR_at hn hXR
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) (Or.inr ⟨hx_B1, onXR_at hn hXR, ?_, ?_⟩)
    · intro k hk1 hkd hki hkY
      have hsh := onXR_shift_neg hn hXR hk1 hkd
      have hidx : (⟨x - k, by omega⟩ : Fin mX) = ⟨dstar + delta₀ + t - k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
    · intro k hk1 hkd hik hkY
      have hsh := onXR_shift_pos_Y hn hXR hk1 hkd (by omega)
      have hidx : (⟨x + k, hik⟩ : Fin mX) = ⟨dstar + delta₀ + t + k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
  · have hyt := hYR.2.1
    let j := dstar + t
    have hjm : j < mY := by dsimp [j]; omega
    let u₀ : VSlot mX mY := .inr ⟨j, hjm⟩
    have hpat : pairAt X Y u₀ = .col c := by dsimp [u₀, pairAt]; exact onYR_at hn hYR
    have hmem : pairAt X Y u₀ = .col c₀ ∨ pairAt X Y u₀ = .col c₁ ∨
        pairAt X Y u₀ = .col c₂ ∨ pairAt X Y u₀ = .col c₃ := by
      rw [hpat]; rcases hc_mem with rfl | rfl | rfl | rfl <;> simp
    refine hnot_win u₀ (hn.hreach u₀ hmem) ⟨Or.inl (by dsimp [j]; omega), onYR_at hn hYR, ?_, ?_⟩
    · intro k hk1 hkd hkj hkY
      have hsh := onYR_shift_neg hn hYR hk1 hkd
      have hidx : (⟨j - k, by omega⟩ : Fin mY) = ⟨dstar + t - k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh
    · intro k hk1 hkd hjk hkY
      have hsh := onYR_shift_pos hn hYR hk1 hkd (by omega)
      have hidx : (⟨j + k, hjk⟩ : Fin mY) = ⟨dstar + t + k, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; exact hsh

private theorem rect_caseA12_kill_211 {mX mY q dstar delta₀ p₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0_p : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0_r : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r)
    {x₁ x₂ y z : Fin q} (h12 : x₁ ≠ x₂) (h1y : x₁ ≠ y) (_h1z : x₁ ≠ z)
    (h2y : x₂ ≠ y) (_h2z : x₂ ≠ z) (_hyz : y ≠ z)
    (hcfg : (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₁ i) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ x₂ i) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ j, A2SlotC Y dstar z j)) ∨
       (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ j, A2SlotC Y dstar x₁ j) ∧
        ((x₂ = c₀ ∨ x₂ = c₁ ∨ x₂ = c₂ ∨ x₂ = c₃) ∧ ∃ j, A2SlotC Y dstar x₂ j) ∧
        ((y = c₀ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃) ∧ ∃ i, A2SlotA X Y dstar y i) ∧
        ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))) :
    False := by
  have hmY := hn.hmY
  rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0_p with ⟨hb1_p, _hb2_p, _hb3_p, _hb4_p⟩
  rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0_r with ⟨hb1_r, _hb2_r, _hb3_r⟩
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  rcases a2b_noshort_hex0 hmY h12 hcfg with ⟨k₀, hk0_1, hk0_d, hex_k⟩
  rcases a2b_noshort_min_col4 hmY Col4 k₀ hk0_1 hk0_d hex_k with
    ⟨m₀, hm0_1, hm0_d, ⟨hm0_ltY, cm₀, hcm0_mem, hYm0⟩, hmin_m0⟩
  have hreach_m0 : Reach2 X Y dstar (.inr ⟨dstar + m₀, hm0_ltY⟩) :=
    hn.hreach (.inr ⟨dstar + m₀, hm0_ltY⟩) (by
      dsimp [pairAt]; rw [hYm0]; rcases hcm0_mem with rfl | rfl | rfl | rfl <;> simp)
  have hslot_m0 := rect_caseA12_reach2 hn hp0_pos hp0_lt hfm0_p hp0_min
    hr0_pos hr0_lt hfm0_r hr0_min (.inr ⟨dstar + m₀, hm0_ltY⟩) hreach_m0
  have hbranch : mY - 1 - dstar ≤ dstar + m₀ ∨ p₀ - delta₀ ≤ dstar + m₀ ∨ r₀ ≤ dstar + m₀ := by
    clear hcfg
    dsimp [CaseA12Slot] at hslot_m0
    rcases hslot_m0 with h | h | h | h | h
    · exact False.elim (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact False.elim (by omega)
    · exact Or.inr (Or.inr (by omega))
  rcases hbranch with hmY_le | hp_le | hr_le
  · have hmY_bd : mY ≤ 2 * dstar + m₀ + 1 := by clear hcfg; omega
    exact a1b_noshort_kill_mY hn hm0_1 hm0_d hmY_bd hmin_m0 h12 hcfg
  · have hp_d1 : dstar + 1 ≤ p₀ - delta₀ := by clear hcfg; omega
    exact a2b_noshort_kill_b0 hn hp_d1 (a1b_p0_shift_match hn hp0_lt (by omega) hfm0_p)
      hm0_1 hm0_d hp_le hmin_m0 h12 h1y h2y hcfg
  · exact a2b_noshort_kill_b0 hn hb1_r (a12_r0_shift_match hn hfm0_r)
      hm0_1 hm0_d hr_le hmin_m0 h12 h1y h2y hcfg

private theorem rect_caseA12_false {mX mY q dstar delta₀ p₀ r₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp0_pos : 0 < p₀) (hp0_lt : p₀ < mX - 1 - dstar) (hfm0_p : FullMatch1 X p₀)
    (hp0_min : ∀ p, 0 < p → p < mX - 1 - dstar → FullMatch1 X p → p₀ ≤ p)
    (hr0_pos : 0 < r₀) (hr0_lt : r₀ < mY - 1 - dstar) (hfm0_r : FullMatchCross X Y (-(r₀ : Int)))
    (hr0_min : ∀ r, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → r₀ ≤ r) :
    False := by
  by_cases hshort : ∃ s₀ t₀, (s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃) ∧
      1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ s₀ t₀
  · rcases hshort with ⟨s₀, t₀, hs_mem, ht01, ht0d, hs0⟩
    exact rect_abc_short_false hn ht01 ht0d hs_mem hs0
      (fun c => a12_long_slotABC hn hp0_pos hp0_lt hfm0_p hp0_min hr0_pos hr0_lt hfm0_r hr0_min (c := c))
  · have hnoshort : ∀ (c : Fin q), (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
        ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t := fun c hc t ht1 htd hd =>
      hshort ⟨c, t, hc, ht1, htd, hd⟩
    have hmem_blocks : ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c := by
      intro c hc; rcases hc with rfl | rfl | rfl | rfl
      · exact hn.hb0
      · exact hn.hb1
      · exact hn.hb2
      · exact hn.hb3
    exact rect_abc_noshort_false hn (fun c hc =>
      a12_long_slotABC hn hp0_pos hp0_lt hfm0_p hp0_min hr0_pos hr0_lt hfm0_r hr0_min
        hc (hmem_blocks c hc) (hnoshort c hc))
      (rect_caseA12_kill_211 hn hp0_pos hp0_lt hfm0_p hp0_min hr0_pos hr0_lt hfm0_r hr0_min)

/-- Main Phase 2 theorem: no rectangular `1+1` pair satisfies `RectTwoSidedInv`
with four distinct blocking colors. -/
theorem rect_two_sided_11_false {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (huniqX : ∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → i₁ = i₂)
    (huniqY : ∀ j₁ j₂ : Fin mY, Y j₁ = .star → Y j₂ = .star → j₁ = j₂) :
    False := by
  refine norm_rect_11 hinv huniqX huniqY fun {mX' mY' delta₀} {X' Y'} hn => ?_
  by_cases hd0 : delta₀ = 0
  · subst hd0; exact rect_case0_false hn
  · have hd0' : 1 ≤ delta₀ := by omega
    by_cases hA1 : ∃ p, 0 < p ∧ p < mX' - 1 - dstar ∧ FullMatch1 X' p
    · rcases exists_min_nat hA1 with ⟨p₀, ⟨hp0_pos, hp0_lt, hfm0_p⟩, hp0_min_all⟩
      have hp0_min : ∀ p, 0 < p → p < mX' - 1 - dstar → FullMatch1 X' p → p₀ ≤ p :=
        fun p h1 h2 h3 => hp0_min_all p ⟨h1, h2, h3⟩
      by_cases hA2 : ∃ r, 0 < r ∧ r < mY' - 1 - dstar ∧ FullMatchCross X' Y' (-(r : Int))
      · rcases exists_min_nat hA2 with ⟨r₀, ⟨hr0_pos, hr0_lt, hfm0_r⟩, hr0_min_all⟩
        have hr0_min : ∀ r, 0 < r → r < mY' - 1 - dstar → FullMatchCross X' Y' (-(r : Int)) → r₀ ≤ r :=
          fun r h1 h2 h3 => hr0_min_all r ⟨h1, h2, h3⟩
        exact rect_caseA12_false hn hp0_pos hp0_lt hfm0_p hp0_min hr0_pos hr0_lt hfm0_r hr0_min
      · exact rect_caseA1_false hn hp0_pos hp0_lt hfm0_p hp0_min
          (fun r hr1 hr2 hfm => hA2 ⟨r, hr1, hr2, hfm⟩)
    · have hnoA1 : ∀ p, 0 < p → p < mX' - 1 - dstar → ¬ FullMatch1 X' p :=
        fun p hp1 hp2 hfm => hA1 ⟨p, hp1, hp2, hfm⟩
      by_cases hA2 : ∃ r, 0 < r ∧ r < mY' - 1 - dstar ∧ FullMatchCross X' Y' (-(r : Int))
      · rcases exists_min_nat hA2 with ⟨r₀, ⟨hr0_pos, hr0_lt, hfm0_r⟩, hr0_min_all⟩
        have hr0_min : ∀ r, 0 < r → r < mY' - 1 - dstar → FullMatchCross X' Y' (-(r : Int)) → r₀ ≤ r :=
          fun r h1 h2 h3 => hr0_min_all r ⟨h1, h2, h3⟩
        exact rect_caseA2_false hn hd0' hr0_pos hr0_lt hfm0_r hr0_min hnoA1
      · exact rect_caseB_false hn hd0' hnoA1 (fun r hr1 hr2 hfm => hA2 ⟨r, hr1, hr2, hfm⟩)

end WordOverlapProofs.Pair















