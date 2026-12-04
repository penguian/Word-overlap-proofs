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








