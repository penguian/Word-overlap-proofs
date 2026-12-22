/-
  Rectangular Two-Sided `1+1` (`|S_X| = 1`, `|S_Y| = 1`, arbitrary `mX, mY`) Impossibility Theorem.

  Proves `rect_two_sided_11_false` in Lean 4.36.0 core with zero external dependencies,
  zero `sorry`, zero `axiom`, and zero `maxHeartbeats` overrides.
-/
import WordOverlapProofs.Pair.TwoSidedMultiDefs
import WordOverlapProofs.Pair.SingleStarClose
import WordOverlapProofs.Pair.VisibilityBridge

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

private theorem rect_cross_lt_delta0_neg {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    {delta : Int} (hfm : FullMatchCross X Y delta) (hlt : delta < (delta₀ : Int)) :
    delta < 0 :=
  Classical.byContradiction fun hge => rect_no_small_xy hn (by omega) hlt hfm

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

private theorem vcore_short_lr_step {mY q dstar t₀ : Nat} {Y : PWord mY q} {c₀ : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY) (hstarY : ∀ j : Fin mY, Y j = .star ↔ j.val = dstar)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : Blocks1 (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by omega⟩) c₀ t₀) :
    Y ⟨dstar - t₀, by omega⟩ = .col c₀ ∧
    Y ⟨dstar + t₀, by omega⟩ = .col c₀ ∧
    ∀ (i : Nat) (hi : i + t₀ < 2 * dstar + 1), i ≠ dstar → i + t₀ ≠ dstar →
      Y ⟨i, by omega⟩ = Y ⟨i + t₀, by omega⟩ := by
  have hstar : Y ⟨dstar, by omega⟩ = .star := (hstarY _).mpr rfl
  refine ⟨?_, ?_, fun i hi h1 h2 => ?_⟩
  · have h := hb0.2.2.1 (dstar - t₀) (by omega); dsimp at h
    rw [show (⟨(⟨dstar - t₀ + t₀, by omega⟩ : Fin (2 * dstar + 1)).val, by omega⟩ : Fin mY) =
        ⟨dstar, by omega⟩ from Fin.ext (by dsimp; omega), hstar] at h
    rcases h.2.2 with heq | ⟨_, h2⟩ | ⟨hc, _⟩
    · exfalso; have := (hstarY ⟨dstar - t₀, by omega⟩).mp heq; dsimp at this; omega
    · exact absurd h2 sym_star_ne_col_r
    · exact hc
  · have h := hb0.2.2.1 dstar (by omega); dsimp at h; rw [hstar] at h
    rcases h.2.2 with heq | ⟨_, hc⟩ | ⟨h2, _⟩
    · exfalso; have := (hstarY ⟨dstar + t₀, by omega⟩).mp heq.symm; dsimp at this; omega
    · exact hc
    · exact absurd h2 sym_star_ne_col_r
  · have h := hb0.2.2.1 i hi; dsimp at h
    rcases h.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
    · exact heq
    · exfalso; have := (hstarY ⟨i, by omega⟩).mp hs; dsimp at this; omega
    · exfalso; have := (hstarY ⟨i + t₀, by omega⟩).mp hs; dsimp at this; omega

private theorem vcore_right_forbids_short {mY q dstar t₀ delta : Nat}
    {Y : PWord mY q} {a b c₀ : Fin q}
    (hr : VcoreRightTwoClose Y dstar a b delta)
    (hstarY : ∀ j : Fin mY, Y j = .star ↔ j.val = dstar)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : Blocks1 (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by have := hr.hmY; omega⟩) c₀ t₀)
    (_hne_a : c₀ ≠ a) (hne_b : c₀ ≠ b) : False := by
  have hmY := hr.hmY; have hd1 := hr.hd_pos; have hdd := hr.hd_le
  rcases vcore_short_lr_step hmY hstarY ht01 ht0d hb0 with ⟨hL, hR, hstep⟩
  by_cases heq : t₀ = delta
  · subst heq; rw [hr.hb] at hR; exact hne_b (sym_col_inj_r hR).symm
  · by_cases hlt : t₀ < delta
    · have h1 := hr.hmir (delta - t₀) (by omega) (by omega)
      rw [show (⟨dstar - (delta - (delta - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ from
          Fin.ext (by dsimp; omega), hL] at h1
      have h2 := hstep (dstar + (delta - t₀)) (by omega) (by omega) (by omega)
      rw [h1, show (⟨dstar + (delta - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + delta, by omega⟩ from
          Fin.ext (by dsimp; omega), hr.hb] at h2
      exact hne_b (sym_col_inj_r h2)
    · have h1 := hr.hper (dstar - t₀) (by omega)
      have h2 := hstep (dstar - t₀ + delta) (by omega) (by omega) (by omega)
      rw [hL, h2, show (⟨dstar - t₀ + delta + t₀, by omega⟩ : Fin mY) = ⟨dstar + delta, by omega⟩ from
          Fin.ext (by dsimp; omega), hr.hb] at h1
      exact hne_b (sym_col_inj_r h1)

private theorem vcore_left_forbids_short {mY q dstar t₀ delta : Nat}
    {Y : PWord mY q} {a b c₀ : Fin q}
    (hl : VcoreLeftTwoClose Y dstar a b delta)
    (hstarY : ∀ j : Fin mY, Y j = .star ↔ j.val = dstar)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hb0 : Blocks1 (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by have := hl.hmY; omega⟩) c₀ t₀)
    (hne_a : c₀ ≠ a) (hne_b : c₀ ≠ b) : False := by
  have hmY := hl.hmY; have hd1 := hl.hd_pos; have hdd := hl.hd_le
  rcases vcore_short_lr_step hmY hstarY ht01 ht0d hb0 with ⟨hL, hR, hstep⟩
  by_cases heq : t₀ = delta
  · subst heq; rw [hl.ha] at hR; exact hne_a (sym_col_inj_r hR).symm
  · by_cases hlt : t₀ < delta
    · have h1 := hl.hmir (delta - t₀) (by omega) (by omega)
      rw [show (⟨dstar - (delta - (delta - t₀)), by omega⟩ : Fin mY) = ⟨dstar - t₀, by omega⟩ from
          Fin.ext (by dsimp; omega), hL] at h1
      have h2 := hstep (dstar + (delta - t₀)) (by omega) (by omega) (by omega)
      rw [h1, show (⟨dstar + (delta - t₀) + t₀, by omega⟩ : Fin mY) = ⟨dstar + delta, by omega⟩ from
          Fin.ext (by dsimp; omega), hl.ha] at h2
      exact hne_a (sym_col_inj_r h2)
    · have h1 := hl.hstep t₀ (by omega) ht0d
      have h2 := hstep (dstar - delta) (by omega) (by omega) (by omega)
      rw [show (⟨dstar - delta + t₀, by omega⟩ : Fin mY) = ⟨dstar + t₀ - delta, by omega⟩ from
          Fin.ext (by dsimp; omega), hl.hb] at h2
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

/-! ## Part 6: Rectangular `1 + 1` Case A (`1 ≤ delta₀` and `¬ Case B`) -/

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

private theorem rect_short_forbids_aligned_pair {mX mY q dstar delta₀ t₀ i j : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hi_m : i < mX) (hj_m : j < mY) (hij : i = delta₀ + j)
    (ht0_j : t₀ ≤ j) (hj_gt : dstar < j - t₀)
    (hXat : X ⟨i, hi_m⟩ = .col c)
    (hXsh : X ⟨i - t₀, by omega⟩ = .col s₀)
    (hne : c ≠ s₀) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  have hC1 := hn.hfc0.2 i hi_m j hj_m (by omega)
  have hC2 := hn.hfc0.2 (i - t₀) (by omega) (j - t₀) (by omega) (by omega)
  rcases hs0 with hbX | hbY | hbCp | hbCm
  · rcases (hbX.2.2.1 (i - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨i - t₀ + t₀, by omega⟩ : Fin mX) = ⟨i, hi_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hXat, hXsh] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨i - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarX ⟨i - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbY.2.2.1 (j - t₀) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · have hidx : (⟨j - t₀ + t₀, by omega⟩ : Fin mY) = ⟨j, hj_m⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, ← hC1, hXat, ← hC2, hXsh] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarY ⟨j - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨j - t₀ + t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCp.1 i hi_m (j - t₀) (by omega) (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXat, ← hC2, hXsh] at hEq
      exact hne (sym_col_inj_r hEq)
    · exact absurd ((hn.hstarX ⟨i, hi_m⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨j - t₀, by omega⟩).mp h2) (by dsimp; omega)
  · rcases (hbCm.1 (i - t₀) (by omega) j hj_m (by omega)).2.2 with hEq | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hXsh, ← hC1, hXat] at hEq
      exact hne (sym_col_inj_r hEq).symm
    · exact absurd ((hn.hstarX ⟨i - t₀, by omega⟩).mp h1) (by dsimp; omega)
    · exact absurd ((hn.hstarY ⟨j, hj_m⟩).mp h2) (by dsimp; omega)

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

private abbrev Slot211 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q)
    (dstar delta₀ : Nat) (c₀ c₁ c₂ c₃ x₁ x₂ y z : Fin q) : Prop :=
  (((x₁ = c₀ ∨ x₁ = c₁ ∨ x₁ = c₂ ∨ x₁ = c₃) ∧ ∃ i, A2SlotA X Y dstar x₁ i) ∧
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
   ((z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = c₃) ∧ ∃ i, A2SlotB X Y dstar delta₀ z i))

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

private theorem vcore_right_two_close_of_window {m mY q dstar i₁ i₂ : Nat}
    {W : PWord m q} {Y : PWord mY q} {u₁ u₂ : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY)
    (hlt : i₁ < i₂) (hd_le : i₂ - i₁ ≤ dstar)
    (hi1_lo : dstar ≤ i₁) (hi1_m : i₁ < m) (hi2_m : i₂ < m)
    (hu1 : W ⟨i₁, hi1_m⟩ = .col u₁) (hu2 : W ⟨i₂, hi2_m⟩ = .col u₂)
    (hL1 : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i₁) (hkY : dstar - k < mY),
      W ⟨i₁ - k, by omega⟩ = Y ⟨dstar - k, hkY⟩)
    (hR1 : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hik : i₁ + k < m) (hkY : dstar + k < mY),
      W ⟨i₁ + k, by omega⟩ = Y ⟨dstar + k, hkY⟩)
    (hL2 : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hki : k ≤ i₂) (hkY : dstar - k < mY),
      W ⟨i₂ - k, by omega⟩ = Y ⟨dstar - k, hkY⟩)
    (_hR2 : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkd : k ≤ dstar) (_hik : i₂ + k < m) (hkY : dstar + k < mY),
      W ⟨i₂ + k, by omega⟩ = Y ⟨dstar + k, hkY⟩) :
    VcoreRightTwoClose Y dstar u₁ u₂ (i₂ - i₁) := by
  refine ⟨hmY, by omega, hd_le, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hEq1 := hL1 (dstar - (i + (i₂ - i₁))) (by omega) (by omega) (by omega) (by omega)
    have hEq2 := hL2 (dstar - i) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨i₂ - (dstar - i), by omega⟩ : Fin m) =
        ⟨i₁ - (dstar - (i + (i₂ - i₁))), by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin1 : (⟨dstar - (dstar - (i + (i₂ - i₁))), by omega⟩ : Fin mY) =
        ⟨i + (i₂ - i₁), by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin2 : (⟨dstar - (dstar - i), by omega⟩ : Fin mY) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1, hfin1] at hEq2
    rw [hfin2] at hEq2
    exact hEq2.symm
  · have hEq := hL2 (i₂ - i₁) (by omega) hd_le (by omega) (by omega)
    have hidx : (⟨i₂ - (i₂ - i₁), by omega⟩ : Fin m) = ⟨i₁, hi1_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hu1] at hEq
    exact hEq.symm
  · have hEq := hR1 (i₂ - i₁) (by omega) hd_le (by omega) (by omega)
    have hidx : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin m) = ⟨i₂, hi2_m⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hu2] at hEq
    exact hEq.symm
  · intro j hj1 hjd
    have hEq1 := hR1 j hj1 (by omega) (by omega) (by omega)
    have hEq2 := hL2 (i₂ - i₁ - j) (by omega) (by omega) (by omega) (by omega)
    have hidx : (⟨i₂ - (i₂ - i₁ - j), by omega⟩ : Fin m) = ⟨i₁ + j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hEq1] at hEq2
    exact hEq2

private theorem a2_slotB_vcore {mX mY q dstar delta₀ i₁ i₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {b₁ b₂ : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY)
    (hlt : i₁ < i₂)
    (h1 : A2SlotB X Y dstar delta₀ b₁ i₁) (h2 : A2SlotB X Y dstar delta₀ b₂ i₂) :
    VcoreRightTwoClose Y dstar b₁ b₂ (i₂ - i₁) := by
  rcases h1 with ⟨hlo1, hB1, hi1_m, hb1, hL1, hR1⟩
  rcases h2 with ⟨_hlo2, _hB2, hi2_m, hb2, hL2, hR2⟩
  exact vcore_right_two_close_of_window hmY hlt (by omega) (by omega) hi1_m hi2_m hb1 hb2 hL1 hR1 hL2 hR2

private theorem a2_slotC_vcore {mY q dstar j₁ j₂ : Nat}
    {Y : PWord mY q} {c₁ c₂ : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY)
    (hlt : j₁ < j₂)
    (h1 : A2SlotC Y dstar c₁ j₁) (h2 : A2SlotC Y dstar c₂ j₂) :
    VcoreRightTwoClose Y dstar c₁ c₂ (j₂ - j₁) := by
  rcases h1 with ⟨hlo1, hj1_m, hc1, hL1, hR1⟩
  rcases h2 with ⟨_hlo2, hj2_m, hc2, hL2, hR2⟩
  exact vcore_right_two_close_of_window hmY hlt (by omega) (by omega) hj1_m hj2_m hc1 hc2 hL1 hR1 hL2 hR2

private theorem a2_kill_B_short_lt {mX mY q dstar delta₀ t₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ s₀ u : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (ht01 : 1 ≤ t₀) (ht0d : t₀ ≤ dstar)
    (hs0 : RectBlocksDisp11 X Y delta₀ s₀ t₀)
    (hmX_lt : mX < delta₀ + mY)
    {i : Nat} (hus : u ≠ s₀) (hB : A2SlotB X Y dstar delta₀ u i) : False := by
  have hmY := hn.hmY
  rcases hB with ⟨_hlo, hB1, hi_m, hXu, hL, _⟩
  have hXsh : X ⟨i - t₀, by omega⟩ = .col s₀ :=
    (hL t₀ ht01 ht0d (by omega) (by omega)).trans (vcore_at_minus_of_short hn ht01 ht0d hs0)
  exact rect_short_forbids_aligned_pair hn ht01 ht0d hs0
    (i := i) (j := i - delta₀) hi_m (by omega) (by omega) (by omega) (by omega) hXu hXsh hus

private theorem rect_long_slotABC_core {mX mY q dstar delta₀ pMin jLo : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp_delta : delta₀ ≤ pMin)
    (hp_mb : mX - (dstar + delta₀) ≤ pMin)
    (hp_lb : ∀ i₁ i₂ p, pMin ≤ p → i₂ = i₁ + p → i₂ < mX → dstar < i₁ →
      dstar + delta₀ + dstar + 1 ≤ i₂)
    (hp_min : ∀ p, 0 < p → FullMatch1 X p → pMin ≤ p)
    (hj_r0 : ∀ {r : Nat}, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → jLo ≤ r)
    (hj_c : jLo < mY → mY - (dstar + delta₀) ≤ jLo ∧ dstar + 1 ≤ jLo ∧
      jLo < mY - 1 - dstar ∧ FullMatchCross X Y (-(jLo : Int)))
    (hc_mem : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hb_c : Blocks2 X Y c)
    (hlong : ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) :
    (∃ i, A2SlotA X Y dstar c i) ∨
    (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
    (∃ j, A2SlotC Y dstar c j) := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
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
        (2 * dstar + 1 ≤ j.val ∨ jLo ≤ j.val) ∧ Y j = .col c ∧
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
        rintro ⟨_hj_bd, hYc, hL, hR⟩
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
        · have hp_ge : pMin ≤ p := hp_min p hp0 hfmX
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
        · have hp_ge : pMin ≤ p := hp_min p hp0 hfmX
          dsimp [Win] at hWb ⊢
          rcases hWb with ⟨_hlt, hXc, hL, hR⟩ | ⟨hi1_B1, _, _, _⟩
          · by_cases hi1_d : i₁.val ≤ dstar
            · exact absurd ⟨hi1_d, i₁.isLt, hXc, fun k hk1 hki hkY => hL k hk1 (by omega) hki hkY, hR⟩
                (hnoA i₁.val)
            · have hi2_B1 := hp_lb i₁.val i₂.val p hp_ge hi2 i₂.isLt (by omega)
              refine Or.inr ⟨hi2_B1, ?_, ?_, ?_⟩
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
        · have hp_ge : mY - dstar ≤ p := rect_no_wide_yy hn hp0 hfmY
          dsimp [Win] at hWb
          rcases hWb with ⟨_, hYc, hL, hR⟩
          exact absurd ⟨by have := j₂.isLt; omega, j₂.isLt, hYc, hL, hR⟩ (hnoC j₂.val)
        · have hp_ge : mY - dstar ≤ p := rect_no_wide_yy hn hp0 hfmY
          dsimp [Win] at hWb
          rcases hWb with ⟨_hj1_bd, _, _, _⟩
          have := j₂.isLt; omega
        · dsimp [Win] at hWb ⊢
          rcases hWb with ⟨hj_bd, hYc, hL, hR⟩
          by_cases hlt0 : delta < 0
          · let r := (-delta).toNat
            have hr_pos : 0 < r := by omega
            have hr_eq : delta = -(r : Int) := by omega
            rw [hr_eq] at hfmC hrel
            by_cases hlt_r : r < mY - 1 - dstar
            · have hr0_le := hj_r0 hr_pos hlt_r hfmC
              have ⟨hj_mb, _, _, _⟩ := hj_c (by have := j.isLt; omega)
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
                exact hnoC j.val ⟨by omega, j.isLt, hYc, hL, hR⟩
            · exfalso
              exact hnoC j.val ⟨by have := j.isLt; omega, j.isLt, hYc, hL, hR⟩
          · by_cases hlt_d : delta < (delta₀ : Int)
            · exact absurd (rect_cross_lt_delta0_neg hn hfmC hlt_d) hlt0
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
                  have hj_jlo : jLo ≤ j.val := by rcases hj_bd with h | h <;> omega
                  have ⟨_, hj_d1, _, hfm_jlo⟩ := hj_c (by have := j.isLt; omega)
                  have hj_d : j.val - jLo ≤ dstar := by omega
                  have hXeq : X ⟨j.val - jLo, by omega⟩ = .col c :=
                    (hfm_jlo.2 (j.val - jLo) (by omega) j.val j.isLt (by omega)).trans hYc
                  exact hnoA (j.val - jLo) ⟨hj_d, by omega, hXeq,
                    fun k hk1 hki hkY =>
                      (hfm_jlo.2 (j.val - jLo - k) (by omega) (j.val - k) (by omega) (by omega)).trans
                        (hL k hk1 (by omega) (by omega) hkY),
                    fun k hk1 hkd hkY =>
                      if hjk : j.val + k < mY then
                        ⟨by omega, (hfm_jlo.2 (j.val - jLo + k) (by omega) (j.val + k) hjk (by omega)).trans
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
              · have hr0_le := hj_r0 hr_pos hlt_r hfmC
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
            · by_cases hlt_d : delta < (delta₀ : Int)
              · exact absurd (rect_cross_lt_delta0_neg hn hfmC hlt_d) hlt0
              · by_cases heq : delta = (delta₀ : Int)
                · omega
                · have hge := rect_no_wide_xy_pos hn (by omega) hfmC; omega
          · by_cases hlt0 : delta < 0
            · let r := (-delta).toNat
              have hr_pos : 0 < r := by omega
              have hr_eq : delta = -(r : Int) := by omega
              rw [hr_eq] at hfmC hrel
              by_cases hlt_r : r < mY - 1 - dstar
              · have hr0_le := hj_r0 hr_pos hlt_r hfmC
                have ⟨hj_mb, _, _, _⟩ := hj_c (by have := j.isLt; omega)
                have := j.isLt; exfalso; omega
              · have := j.isLt; exfalso; omega
            · by_cases hlt_d : delta < (delta₀ : Int)
              · exact absurd (rect_cross_lt_delta0_neg hn hfmC hlt_d) hlt0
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

private theorem zmod_first_hit_on (lo hi : Nat) (hle : lo ≤ hi) (P : Nat → Prop)
    (f : Nat → Nat) (hhi : P (f hi)) :
    ∃ t : Nat, lo ≤ t ∧ t ≤ hi ∧ P (f t) ∧ ∀ s : Nat, lo ≤ s → s < t → ¬ P (f s) := by
  have aux : ∀ d s, lo ≤ s → s + d = hi → (∀ j, lo ≤ j → j < s → ¬ P (f j)) →
      ∃ t, lo ≤ t ∧ t ≤ hi ∧ P (f t) ∧ ∀ j, lo ≤ j → j < t → ¬ P (f j) := by
    intro d
    induction d with
    | zero =>
      intro s hs hsh hp
      exact ⟨s, hs, by omega, by rwa [show s = hi by omega], hp⟩
    | succ d ih =>
      intro s hs hsh hp
      by_cases hPs : P (f s)
      · exact ⟨s, hs, by omega, hPs, hp⟩
      · exact ih (s + 1) (by omega) (by omega) fun j hj1 hj2 =>
          if heq : j = s then heq ▸ hPs else hp j hj1 (by omega)
  exact aux (hi - lo) lo (Nat.le_refl _) (by omega) fun _ h1 h2 => by omega

private theorem zmod_back_step {k r a s : Nat} (hr : r ≤ k) :
    ((a + (s + 1) * (k - r)) % k + r) % k = (a + s * (k - r)) % k := by
  calc ((a + (s + 1) * (k - r)) % k + r) % k
      = (a + (s + 1) * (k - r) + r) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = ((a + s * (k - r)) + k) % k := by
        rw [Nat.add_mul, Nat.one_mul]; congr 1; omega
    _ = (a + s * (k - r)) % k := Nat.add_mod_right _ _

private theorem vcore_r_per_mod {mY q dstar k : Nat} {Y : PWord mY q}
    (hmY : 2 * dstar + 1 ≤ mY) (hkpos : 0 < k) (hkd : k ≤ dstar)
    (hper : ∀ (i : Nat) (hi : i + k < dstar), Y ⟨i, by omega⟩ = Y ⟨i + k, by omega⟩) :
    ∀ (x : Nat) (hx : x < dstar), Y ⟨x, by omega⟩ = Y ⟨x % k, by have := Nat.mod_lt x hkpos; omega⟩ := by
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
      exact hp.symm.trans (ih1.trans (congrArg Y (Fin.ext (by dsimp; exact hmod))))

private theorem vcore_r_mir_mod {mY q dstar k : Nat} {Y : PWord mY q}
    (hmY : 2 * dstar + 1 ≤ mY) (hkpos : 0 < k) (hkd : k ≤ dstar)
    (hper : ∀ (i : Nat) (hi : i + k < dstar), Y ⟨i, by omega⟩ = Y ⟨i + k, by omega⟩)
    (hmir : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmk : m < k),
      Y ⟨dstar + m, by omega⟩ = Y ⟨dstar - (k - m), by omega⟩)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) :
    Y ⟨dstar + m, by omega⟩ = Y ⟨(dstar + m) % k, by have := Nat.mod_lt (dstar + m) hkpos; omega⟩ := by
  have hmod : (dstar - (k - m)) % k = (dstar + m) % k := by
    calc (dstar - (k - m)) % k = ((dstar - (k - m)) + k) % k := (Nat.add_mod_right _ k).symm
      _ = (dstar + m) % k := by rw [show dstar - (k - m) + k = dstar + m by omega]
  exact (hmir m hm1 hmk).trans ((vcore_r_per_mod hmY hkpos hkd hper (dstar - (k - m)) (by omega)).trans
    (congrArg Y (Fin.ext (by dsimp; exact hmod))))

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
  have hper_mod := vcore_r_per_mod hmY hkpos hkd hper
  let f : Nat → Sym q := fun x => Y ⟨x % k, by have := Nat.mod_lt x hkpos; omega⟩
  have hf_d : f dstar = .col u := by
    have hmod : (dstar - k) % k = dstar % k := by
      calc (dstar - k) % k = ((dstar - k) + k) % k := (Nat.add_mod_right _ k).symm
        _ = dstar % k := by rw [show dstar - k + k = dstar by omega]
    exact (congrArg Y (Fin.ext (by dsimp; exact hmod.symm))).trans ((hper_mod (dstar - k) (by omega)).symm.trans hu)
  have hf_kn : f (k - n) = .col v :=
    (congrArg Y (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega)))).trans ((hYn k hnk hkd).symm.trans hv)
  let r := (dstar + n) % k
  by_cases hr0 : r = 0
  · have hmod : (k - n) % k = dstar % k := by
      have h1 : dstar + n = k * ((dstar + n) / k) := by have := Nat.div_add_mod (dstar + n) k; omega
      have hq : 1 ≤ (dstar + n) / k := Nat.div_pos (by omega) hkpos
      have h2 : dstar = (k - n) + ((dstar + n) / k - 1) * k := by
        have hmul : ((dstar + n) / k - 1) * k + k = (dstar + n) / k * k := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
        rw [Nat.mul_comm ((dstar + n) / k) k] at hmul; omega
      rw [h2]; exact (Nat.add_mul_mod_self_right (k - n) ((dstar + n) / k - 1) k).symm
    have hfe : f (k - n) = f dstar := congrArg Y (Fin.ext (by dsimp; exact hmod))
    rw [hf_kn, hf_d] at hfe
    exact huv (sym_col_inj_r hfe.symm)
  · have hrk : r < k := Nat.mod_lt _ hkpos
    have hstep : ∀ x, x < k - n → f x = f (x + r) := by
      intro x hx
      have hm1 := hYn (x + n) (by omega) (by omega)
      have hidx : (⟨x + n - n, by omega⟩ : Fin mY) = ⟨x, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hm1
      have hmr := vcore_r_mir_mod hmY hkpos hkd hper hmir (m := x + n) (by omega) (by omega)
      have hmod : (dstar + (x + n)) % k = (x + r) % k := by
        calc (dstar + (x + n)) % k = (x + (dstar + n)) % k := by congr 1; omega
          _ = (x % k + (dstar + n) % k) % k := Nat.add_mod _ _ _
          _ = (x % k + r % k) % k := by rw [show (dstar + n) % k = r from rfl, Nat.mod_eq_of_lt hrk]
          _ = (x + r) % k := (Nat.add_mod _ _ _).symm
      exact (congrArg Y (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega)))).trans
        (hm1.symm.trans (hmr.trans (congrArg Y (Fin.ext (by dsimp; exact hmod)))))
    let seq : Nat → Nat := fun s => (k - n + s * (k - r)) % k
    have hseq_step : ∀ s, (seq (s + 1) + r) % k = seq s := fun s => zmod_back_step (Nat.le_of_lt hrk)
    have hseq_k : k - n ≤ seq k := by
      dsimp [seq]; rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _
    rcases zmod_first_hit_on 1 k (by omega) (fun x => k - n ≤ x) seq hseq_k with
      ⟨t, ht1, _htk, hge_t, hlt_prev⟩
    have hreach : ∀ s, s < t → f (seq s) = .col v := by
      intro s
      induction s with
      | zero =>
        intro _
        have h0 : seq 0 = k - n := by dsimp [seq]; rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        rw [h0, hf_kn]
      | succ s ih =>
        intro hs
        have hlt_s : seq (s + 1) < k - n := by have := hlt_prev (s + 1) (by omega) hs; omega
        have hfe : f (seq (s + 1) + r) = f (seq s) :=
          congrArg Y (Fin.ext (by dsimp; rw [hseq_step s, Nat.mod_eq_of_lt (Nat.mod_lt _ hkpos)]))
        exact (hstep (seq (s + 1)) hlt_s).trans (hfe.trans (ih (by omega)))
    have hfv := hreach (t - 1) (by omega)
    have hut_lt : seq t < k := Nat.mod_lt _ hkpos
    let j := seq t - (k - n)
    have hprev_eq : seq (t - 1) = (dstar + j) % k := by
      have hst := hseq_step (t - 1)
      rw [show t - 1 + 1 = t by omega] at hst
      rw [← hst]
      calc (seq t + r) % k = (j + (k - n + (dstar + n) % k)) % k := by congr 1; omega
        _ = (j + (k - n + (dstar + n))) % k := by
            rw [Nat.add_mod, Nat.add_mod (k - n), Nat.mod_mod, ← Nat.add_mod (k - n), ← Nat.add_mod]
        _ = (dstar + j + k) % k := by congr 1; omega
        _ = (dstar + j) % k := Nat.add_mod_right _ _
    have hfe : f (seq (t - 1)) = f (dstar + j) :=
      congrArg Y (Fin.ext (by dsimp; rw [hprev_eq, Nat.mod_mod]))
    rw [hfe] at hfv
    by_cases hj0 : j = 0
    · rw [hj0, Nat.add_zero, hf_d] at hfv
      exact huv (sym_col_inj_r hfv)
    · have hmir_j := vcore_r_mir_mod hmY hkpos hkd hper hmir (m := j) (by omega) (by omega)
      exact (hnot_uv j (by omega) (by omega)).2 (hmir_j.trans hfv)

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
    if _ : x % k = 0 then .col v
    else Y ⟨dstar + x % k, by have := Nat.mod_lt x hkpos; omega⟩
  have hG_mod : ∀ x, G x = G (x % k) := fun x => by dsimp [G]; simp
  have hG0 : G 0 = .col v := by simp [G]
  have hY_G : ∀ (m : Nat) (_hm1 : 1 ≤ m) (hmd : m ≤ dstar), Y ⟨dstar + m, by omega⟩ = G m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro hm1 hmd
      by_cases hlt : m < k
      · have hne : m % k ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
        simp [G, hne]; exact congrArg Y (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]))
      · by_cases heq : m = k
        · subst heq; simp [G, Nat.mod_self]; exact hv
        · have hst := hstep m (by omega) hmd
          have hidx : (⟨dstar + m - k, by omega⟩ : Fin mY) = ⟨dstar + (m - k), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hst
          have hm_mod : m % k = (m - k) % k := by
            calc m % k = ((m - k) + k) % k := by rw [show (m - k) + k = m by omega]
              _ = (m - k) % k := Nat.add_mod_right _ _
          rw [hst, ihm (m - k) (by omega) (by omega) (by omega), hG_mod m, hm_mod, ← hG_mod]
  let r := (dstar + n) % k
  have hGr : G r = .col u := by
    have h1 := hYn (dstar - k + n) (by omega) (by omega)
    have hidx : (⟨dstar - k + n - n, by omega⟩ : Fin mY) = ⟨dstar - k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hu] at h1
    have h2 := hY_G (dstar - k + n) (by omega) (by omega)
    have hmod : (dstar - k + n) % k = r := by
      calc (dstar - k + n) % k = ((dstar - k + n) + k) % k := (Nat.add_mod_right _ k).symm
        _ = (dstar + n) % k := by rw [show dstar - k + n + k = dstar + n by omega]
    rw [hG_mod (dstar - k + n), hmod] at h2
    exact h2.symm.trans h1
  by_cases hr0 : r = 0
  · rw [hr0, hG0] at hGr; exact huv (sym_col_inj_r hGr.symm)
  · have hrk : r < k := Nat.mod_lt _ hkpos
    have hG_not : ∀ m, 1 ≤ m → m < n → G m ≠ .col u ∧ G m ≠ .col v := fun m hm1 hmn => by
      rw [← hY_G m hm1 (by omega)]; exact hnot_uv m hm1 hmn
    have hstep_G : ∀ m, 1 ≤ m → m ≤ k - n → G m = G ((m + r) % k) := by
      intro m hm1 hmkn
      have hm2 := hYn (dstar - k + m + n) (by omega) (by omega)
      have hidx : (⟨dstar - k + m + n - n, by omega⟩ : Fin mY) = ⟨dstar - (k - m), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hm2
      have hmod : (dstar - k + m + n) % k = (m + r) % k := by
        calc (dstar - k + m + n) % k = ((dstar - k + m + n) + k) % k := (Nat.add_mod_right _ k).symm
          _ = (m + (dstar + n)) % k := by congr 1; omega
          _ = (m % k + (dstar + n) % k) % k := Nat.add_mod _ _ _
          _ = (m % k + r % k) % k := by rw [show (dstar + n) % k = r from rfl, Nat.mod_eq_of_lt hrk]
          _ = (m + r) % k := (Nat.add_mod _ _ _).symm
      rw [← hY_G m hm1 (by omega), hmir m hm1 (by omega), ← hm2,
          hY_G (dstar - k + m + n) (by omega) (by omega), hG_mod (dstar - k + m + n), hmod, ← hG_mod]
    let u_seq : Nat → Nat := fun s => (s * r) % k
    rcases zmod_first_hit_on 1 k (by omega) (fun x => x = 0 ∨ x < n ∨ k - n < x) u_seq
      (by dsimp [u_seq]; exact Or.inl (Nat.mul_mod_right k r)) with ⟨t, ht1, _htk, hPt, hprev⟩
    have hGu : ∀ s, 1 ≤ s → s ≤ t → G (u_seq s) = .col u := by
      intro s hs1 hst
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0; dsimp [u_seq]; rw [Nat.one_mul, Nat.mod_eq_of_lt hrk, hGr]
        · have hnot := hprev s (by omega) (by omega)
          have hst_g := hstep_G (u_seq s) (by omega) (by omega)
          have hmod : (u_seq s + r) % k = u_seq (s + 1) := by
            dsimp [u_seq]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; rw [Nat.add_mul, Nat.one_mul]
          rw [hmod] at hst_g
          exact hst_g.symm.trans (ih (by omega) (by omega))
    have hGut := hGu t ht1 (Nat.le_refl t)
    rcases hPt with hu0 | hu_n | hu_kn
    · rw [hu0, hG0] at hGut; exact huv (sym_col_inj_r hGut.symm)
    · by_cases hz : u_seq t = 0
      · rw [hz, hG0] at hGut; exact huv (sym_col_inj_r hGut.symm)
      · exact (hG_not (u_seq t) (by omega) hu_n).1 hGut
    · by_cases hz : u_seq t = 0
      · rw [hz, hG0] at hGut; exact huv (sym_col_inj_r hGut.symm)
      · have hu_n : n ≤ u_seq t := Classical.byContradiction fun hlt =>
          (hG_not (u_seq t) (by omega) (by omega)).1 hGut
        let v_seq : Nat → Nat := fun s => (s * (k - r)) % k
        have hv_step : ∀ s, (v_seq (s + 1) + r) % k = v_seq s := fun s => by
          have := zmod_back_step (k := k) (r := r) (a := 0) (s := s) (Nat.le_of_lt hrk)
          simp only [Nat.zero_add] at this; exact this
        have hvu_sum : ∀ s, (v_seq s + u_seq s) % k = 0 := fun s => by
          dsimp [v_seq, u_seq]
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add,
              Nat.sub_add_cancel (Nat.le_of_lt hrk), Nat.mul_mod_left]
        have hv_eq_ksub : ∀ s, u_seq s ≠ 0 → v_seq s = k - u_seq s := fun s hne => by
          have hs := hvu_sum s
          have hvlt : v_seq s < k := Nat.mod_lt _ hkpos
          have hult : u_seq s < k := Nat.mod_lt _ hkpos
          by_cases hlt : v_seq s + u_seq s < k
          · rw [Nat.mod_eq_of_lt hlt] at hs; omega
          · have heq : (v_seq s + u_seq s) % k = v_seq s + u_seq s - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [heq] at hs; omega
        have hv_G : ∀ s, s < t → G (v_seq s) = .col v := by
          intro s
          induction s with
          | zero => intro _; dsimp [v_seq]; rw [Nat.zero_mul, Nat.zero_mod, hG0]
          | succ s ih =>
            intro hst
            have hnot := hprev (s + 1) (by omega) hst
            have hveq := hv_eq_ksub (s + 1) (by omega)
            have hst_g := hstep_G (v_seq (s + 1)) (by omega) (by omega)
            rw [hv_step] at hst_g
            exact hst_g.trans (ih (by omega))
        have hvteq := hv_eq_ksub t hz
        have hult_t : u_seq t < k := Nat.mod_lt _ hkpos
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
  have hkpos : 0 < k := by omega
  let p₁ := i₁ + n
  rcases hA1 with ⟨hi1_d, hi1_m, hXu, hL1, hR1⟩
  rcases hA2 with ⟨_, hi2_m, hXv, hL2, hR2⟩
  have hk_L : ∀ (x : Nat) (_hx : x < i₁), X ⟨x, by omega⟩ = X ⟨x + k, by omega⟩ := fun x hx => by
    have h1 := hL1 (i₁ - x) (by omega) (by omega) (by omega)
    have h2 := hL2 (i₁ - x) (by omega) (by omega) (by omega)
    rw [show (⟨i₁ - (i₁ - x), by omega⟩ : Fin mX) = ⟨x, by omega⟩ from Fin.ext (by dsimp; omega)] at h1
    rw [show (⟨i₂ - (i₁ - x), by omega⟩ : Fin mX) = ⟨x + k, by omega⟩ from Fin.ext (by dsimp; omega)] at h2
    exact h1.trans h2.symm
  have hk_R : ∀ (x : Nat) (_hx1 : i₁ < x) (_hx2 : x ≤ i₁ + dstar), X ⟨x, by omega⟩ = X ⟨x + k, by omega⟩ := fun x hx1 hx2 => by
    rcases hR1 (x - i₁) (by omega) (by omega) (by omega) with ⟨hik1, h1⟩
    rcases hR2 (x - i₁) (by omega) (by omega) (by omega) with ⟨hik2, h2⟩
    rw [show (⟨i₁ + (x - i₁), hik1⟩ : Fin mX) = ⟨x, by omega⟩ from Fin.ext (by dsimp; omega)] at h1
    rw [show (⟨i₂ + (x - i₁), hik2⟩ : Fin mX) = ⟨x + k, by omega⟩ from Fin.ext (by dsimp; omega)] at h2
    exact h1.trans h2.symm
  have hp1_step : ∀ (x : Nat) (_hx : x ≤ dstar - n), X ⟨x, by omega⟩ = X ⟨x + p₁, by omega⟩ := fun x hx => by
    have hY := hfm0 x (by omega) (by omega)
    rw [show (⟨dstar + n + x, by omega⟩ : Fin mY) = ⟨dstar + (n + x), by omega⟩ from Fin.ext (by dsimp; omega)] at hY
    rcases hR1 (n + x) (by omega) (by omega) (by omega) with ⟨hik, hR⟩
    rw [show (⟨i₁ + (n + x), hik⟩ : Fin mX) = ⟨x + p₁, by omega⟩ from Fin.ext (by dsimp; omega)] at hR
    exact hY.trans hR.symm
  let base := (i₁ + 1) % k
  let g : Nat → Sym q := fun z =>
    X ⟨i₁ + 1 + ((z + k - base) % k), by have := Nat.mod_lt (z + k - base) hkpos; omega⟩
  have hg_base : ∀ (z : Nat) (_hz1 : i₁ + 1 ≤ z) (_hz2 : z ≤ i₁ + k), X ⟨z, by omega⟩ = g (z % k) := fun z hz1 hz2 => by
    dsimp [g]
    have hb_lt : base < k := Nat.mod_lt _ hkpos
    have hmod : (z % k + k - base) % k = z - (i₁ + 1) := by
      have hdiff : z - (i₁ + 1) < k := by omega
      have h1 : z % k = ((z - (i₁ + 1)) + base) % k := by
        calc z % k = ((z - (i₁ + 1)) + (i₁ + 1)) % k := congrArg (· % k) (by omega)
          _ = ((z - (i₁ + 1)) % k + base) % k := Nat.add_mod _ _ _
          _ = ((z - (i₁ + 1)) + base) % k := by rw [Nat.mod_eq_of_lt hdiff]
      rw [h1, show (((z - (i₁ + 1)) + base) % k + k) - base = ((z - (i₁ + 1)) + base) % k + (k - base) by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (z - (i₁ + 1)) + base + (k - base) = (z - (i₁ + 1)) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hdiff]
    exact congrArg X (Fin.ext (by dsimp; rw [hmod]; omega))
  have hg_hi : ∀ (x : Nat) (_hx1 : i₁ < x) (_hx2 : x ≤ i₁ + k + dstar), X ⟨x, by omega⟩ = g (x % k) := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx1 hx2
      by_cases hle : x ≤ i₁ + k
      · exact hg_base x hx1 hle
      · have hR' := hk_R (x - k) (by omega) (by omega)
        rw [show (⟨x - k + k, by omega⟩ : Fin mX) = ⟨x, by omega⟩ from Fin.ext (by dsimp; omega)] at hR'
        have hm : (x - k) % k = x % k := by
          calc (x - k) % k = ((x - k) + k) % k := (Nat.add_mod_right _ k).symm
            _ = x % k := by rw [show (x - k) + k = x by omega]
        exact hR'.symm.trans ((ih (x - k) (by omega) (by omega) (by omega)).trans (by rw [hm]))
  have hg_lo : ∀ (x : Nat) (_hx : x < i₁), x % k ≠ i₁ % k → X ⟨x, by omega⟩ = g (x % k) := by
    have aux : ∀ d (x : Nat) (_hlt : x < i₁), i₁ - x = d → x % k ≠ i₁ % k → X ⟨x, by omega⟩ = g (x % k) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro x hlt hdx hne
        have hL' := hk_L x hlt
        have hm : (x + k) % k = x % k := Nat.add_mod_right x k
        by_cases hlt2 : x + k < i₁
        · exact hL'.trans (by rw [← hm]; exact ih (i₁ - (x + k)) (by omega) (x + k) hlt2 rfl (by rwa [hm]))
        · by_cases heq : x + k = i₁
          · exfalso; exact hne (by rw [← hm, heq])
          · exact hL'.trans (by rw [← hm]; exact hg_hi (x + k) (by omega) (by omega))
    exact fun x hlt hne => aux (i₁ - x) x hlt rfl hne
  have hg_v : g (i₁ % k) = .col v := by
    have hhi := hg_base (i₁ + k) (by omega) (Nat.le_refl _)
    rw [Nat.add_mod_right, show (⟨i₁ + k, by omega⟩ : Fin mX) = ⟨i₂, hi2_m⟩ from Fin.ext (by dsimp; omega), hXv] at hhi
    exact hhi.symm
  let r := p₁ % k
  by_cases hr0 : r = 0
  · have hp := hp1_step i₁ (by omega)
    have hhi := hg_hi (i₁ + p₁) (by omega) (by omega)
    have hm : (i₁ + p₁) % k = i₁ % k := by rw [Nat.add_mod, show p₁ % k = 0 from hr0, Nat.add_zero, Nat.mod_mod]
    rw [hXu] at hp; rw [hm, hg_v] at hhi
    exact huv (sym_col_inj_r (hp.trans hhi))
  · have hrk : r < k := Nat.mod_lt _ hkpos
    have hg_step : ∀ x, x ≤ dstar - n → x % k ≠ i₁ % k → g (x % k) = g ((x + p₁) % k) := fun x hx hne => by
      have hp := hp1_step x hx
      have hl : X ⟨x, by omega⟩ = g (x % k) :=
        if hlt : x < i₁ then hg_lo x hlt hne
        else if heq : x = i₁ then False.elim (hne (by rw [heq]))
        else hg_hi x (by omega) (by omega)
      rw [hl, hg_hi (x + p₁) (by omega) (by omega)] at hp; exact hp
    have hg_u_hit : g ((i₁ + p₁) % k) = .col u := by
      have hp := hp1_step i₁ (by omega)
      rw [hXu, hg_hi (i₁ + p₁) (by omega) (by omega)] at hp; exact hp.symm
    let u_seq : Nat → Nat := fun s => (i₁ % k + s * (k - r)) % k
    have hstep_seq : ∀ s, (u_seq (s + 1) + r) % k = u_seq s := fun s => zmod_back_step (Nat.le_of_lt hrk)
    have hu_k : u_seq k = i₁ % k := by
      dsimp [u_seq]; rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_mod]
    rcases zmod_first_hit_on 1 k (by omega) (fun x => x = i₁ % k ∨ dstar - n < x) u_seq (Or.inl hu_k) with
      ⟨t, ht1, _htk, hPt, hprev⟩
    have hreach : ∀ s, s < t → g (u_seq s) = .col v := by
      intro s
      induction s with
      | zero =>
        intro _; dsimp [u_seq]; rw [Nat.zero_mul, Nat.add_zero, Nat.mod_mod, hg_v]
      | succ s ih =>
        intro hs
        have hnot := hprev (s + 1) (by omega) hs
        have hus_lt : u_seq (s + 1) < k := Nat.mod_lt _ hkpos
        have hmod1 : u_seq (s + 1) % k = u_seq (s + 1) := Nat.mod_eq_of_lt hus_lt
        have hst := hg_step (u_seq (s + 1)) (by omega) (by rw [hmod1]; exact fun h => hnot (Or.inl h))
        have hmod2 : (u_seq (s + 1) + p₁) % k = u_seq s := by
          calc (u_seq (s + 1) + p₁) % k = (u_seq (s + 1) % k + p₁ % k) % k := Nat.add_mod _ _ _
            _ = (u_seq (s + 1) + r) % k := by rw [hmod1]
            _ = u_seq s := hstep_seq s
        rw [hmod1, hmod2] at hst
        exact hst.trans (ih (by omega))
    have hgv := hreach (t - 1) (by omega)
    rcases hPt with hu_eq | hu_hi
    · have hst := hstep_seq (t - 1)
      rw [show t - 1 + 1 = t by omega, hu_eq] at hst
      have hmod_hit : (i₁ % k + r) % k = (i₁ + p₁) % k := (Nat.add_mod _ _ _).symm
      rw [← hst, hmod_hit, hg_u_hit] at hgv
      exact huv (sym_col_inj_r hgv)
    · have hut_lt : u_seq t < k := Nat.mod_lt _ hkpos
      let m := u_seq t + n - k
      have hidx_prev : u_seq (t - 1) = (i₁ + m) % k := by
        have hst := hstep_seq (t - 1)
        rw [show t - 1 + 1 = t by omega] at hst
        rw [← hst]
        calc (u_seq t + r) % k = (u_seq t + p₁) % k := by
              rw [Nat.add_mod, show r % k = p₁ % k from Nat.mod_mod _ _, ← Nat.add_mod]
          _ = ((i₁ + m) + k) % k := by congr 1; omega
          _ = (i₁ + m) % k := Nat.add_mod_right _ _
      rw [hidx_prev] at hgv
      rcases hR1 m (by omega) (by omega) (by omega) with ⟨hik, hR⟩
      rw [← hg_hi (i₁ + m) (by omega) (by omega), hR] at hgv
      exact hnot_v m (by omega) (by omega) hgv

private theorem a2b_zmod_1A_2V_contra {mX mY q dstar n iA k : Nat}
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
  rcases hA with ⟨_, hiA_m, hXy, hLA, hRA⟩
  let p := iA + n
  have hkpos : 0 < k := by omega
  have hper_mod := vcore_r_per_mod hmY hkpos hkd hvc.hper
  let f : Nat → Sym q := fun z => Y ⟨z % k, by have := Nat.mod_lt z hkpos; omega⟩
  have hf_eq : ∀ (x : Nat) (_hx : x < dstar), Y ⟨x, by omega⟩ = f x := fun x hx => hper_mod x hx
  have hf_d : f dstar = .col u := by
    have hmod : (dstar - k) % k = dstar % k := by
      calc (dstar - k) % k = ((dstar - k) + k) % k := (Nat.add_mod_right _ k).symm
        _ = dstar % k := by rw [show dstar - k + k = dstar by omega]
    exact (congrArg Y (Fin.ext (by dsimp; exact hmod.symm))).trans ((hf_eq (dstar - k) (by omega)).symm.trans hvc.ha)
  have hf_mir : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmk : m < k), Y ⟨dstar + m, by omega⟩ = f (dstar + m) := fun m hm1 hmk =>
    vcore_r_mir_mod hmY hkpos hkd hvc.hper hmir hm1 hmk
  have hfm_k : X ⟨k - n, by omega⟩ = .col v := by
    have h1 := hfm0 (k - n) (by omega) (by omega)
    rw [show (⟨dstar + n + (k - n), by omega⟩ : Fin mY) = ⟨dstar + k, by omega⟩ from Fin.ext (by dsimp; omega),
        hvc.hb] at h1
    exact h1
  let r := p % k
  by_cases hr0 : r = 0
  · by_cases hpk : p = k
    · have hY := hfm0 iA (by omega) (by omega)
      rw [show (⟨dstar + n + iA, by omega⟩ : Fin mY) = ⟨dstar + k, by omega⟩ from Fin.ext (by dsimp; omega),
          hXy, hvc.hb] at hY
      exact hyv (sym_col_inj_r hY)
    · have hgt : k < p := by
        apply Classical.byContradiction; intro hle
        have : p % k = 0 := hr0
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      have h2 := hLA (p - k) (by omega) (by omega) (by omega)
      rw [show (⟨iA - (p - k), by omega⟩ : Fin mX) = ⟨k - n, by omega⟩ from Fin.ext (by dsimp; omega), hfm_k] at h2
      have h1 : p = k * (p / k) := by have := Nat.div_add_mod p k; omega
      have hq : 1 ≤ p / k := Nat.div_pos (by omega) hkpos
      have hsum : (dstar - (p - k)) + (p / k - 1) * k = dstar := by
        have hmul : (p / k - 1) * k + k = p := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hq, Nat.mul_comm, ← h1]
        omega
      have hmod : (dstar - (p - k)) % k = dstar % k := by
        calc (dstar - (p - k)) % k
            = ((dstar - (p - k)) + (p / k - 1) * k) % k := (Nat.add_mul_mod_self_right _ _ _).symm
          _ = dstar % k := by rw [hsum]
      have hf1 := hf_eq (dstar - (p - k)) (by omega)
      rw [h2.symm] at hf1
      have hfe : f (dstar - (p - k)) = f dstar := congrArg Y (Fin.ext (by dsimp; exact hmod))
      rw [hfe, hf_d] at hf1
      exact huv (sym_col_inj_r hf1.symm)
  · have hrk : r < k := Nat.mod_lt _ hkpos
    let v_seq : Nat → Nat := fun s => (s * (k - r)) % k
    have hv1 : v_seq 1 = k - r := by dsimp [v_seq]; rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    have hstep_seq : ∀ s, (v_seq (s + 1) + r) % k = v_seq s := fun s => by
      have := zmod_back_step (k := k) (r := r) (a := 0) (s := s) (Nat.le_of_lt hrk)
      simp only [Nat.zero_add] at this; exact this
    have hf_1 : f (dstar + v_seq 1) = .col v := by
      rw [hv1]
      by_cases hlt_pk : p < k
      · have hrp : r = p := Nat.mod_eq_of_lt hlt_pk
        rcases hRA (k - p) (by omega) (by omega) (by omega) with ⟨hik, hR⟩
        rw [show (⟨iA + (k - p), hik⟩ : Fin mX) = ⟨k - n, by omega⟩ from Fin.ext (by dsimp; omega), hfm_k] at hR
        rw [hrp]; exact (hf_mir (k - p) (by omega) (by omega)).symm.trans hR.symm
      · have hgt_pk : k < p := by
          apply Classical.byContradiction; intro hle
          have : p = k := by omega
          subst this; exact hr0 (Nat.mod_self _)
        have h2 := hLA (p - k) (by omega) (by omega) (by omega)
        rw [show (⟨iA - (p - k), by omega⟩ : Fin mX) = ⟨k - n, by omega⟩ from Fin.ext (by dsimp; omega), hfm_k] at h2
        have hp_eq := Nat.div_add_mod p k
        have hsum : (dstar - (p - k)) + (p / k) * k = dstar + (k - r) := by
          rw [Nat.mul_comm]; omega
        have hmod : (dstar - (p - k)) % k = (dstar + (k - r)) % k := by
          rw [← hsum]; exact (Nat.add_mul_mod_self_right _ _ _).symm
        exact (congrArg Y (Fin.ext (by dsimp; exact hmod.symm))).trans
          ((hf_eq (dstar - (p - k)) (by omega)).symm.trans h2.symm)
    rcases zmod_first_hit_on 1 k (by omega) (fun m => m < n ∨ (p < k ∧ m = p)) v_seq
      (Or.inl (by dsimp [v_seq]; rw [Nat.mul_mod_right]; omega)) with ⟨t, ht1, _htk, hPt, hprev⟩
    have hf_reach : ∀ s, 1 ≤ s → s ≤ t → f (dstar + v_seq s) = .col v := by
      intro s hs1 hst
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0; exact hf_1
        · have hnot := hprev s (by omega) (by omega)
          have hvs_lt : v_seq s < k := Nat.mod_lt _ hkpos
          have hvs_n : n ≤ v_seq s := by omega
          have hvs_ne : v_seq s ≠ 0 := by omega
          have hYm : Y ⟨dstar + v_seq s, by omega⟩ = .col v :=
            (hf_mir (v_seq s) (by omega) hvs_lt).trans (ih (by omega) (by omega))
          have hXm : X ⟨v_seq s - n, by omega⟩ = .col v := by
            have h1 := hfm0 (v_seq s - n) (by omega) (by omega)
            rw [show (⟨dstar + n + (v_seq s - n), by omega⟩ : Fin mY) = ⟨dstar + v_seq s, by omega⟩ from
                Fin.ext (by dsimp; omega), hYm] at h1
            exact h1
          by_cases hlt_mp : v_seq s < p
          · have hL := hLA (p - v_seq s) (by omega) (by omega) (by omega)
            rw [show (⟨iA - (p - v_seq s), by omega⟩ : Fin mX) = ⟨v_seq s - n, by omega⟩ from
                Fin.ext (by dsimp; omega), hXm] at hL
            have hstep' := hstep_seq s
            have hvs1_lt : v_seq (s + 1) < k := Nat.mod_lt _ hkpos
            have hbr : v_seq (s + 1) + r = v_seq s ∨ v_seq (s + 1) + r = v_seq s + k := by
              by_cases hsum : v_seq (s + 1) + r < k
              · left; rwa [Nat.mod_eq_of_lt hsum] at hstep'
              · right
                have heq : (v_seq (s + 1) + r) % k = v_seq (s + 1) + r - k := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [heq] at hstep'; omega
            have hp_eq := Nat.div_add_mod p k
            have hmod : (dstar - (p - v_seq s)) % k = (dstar + v_seq (s + 1)) % k := by
              rcases hbr with h | h
              · have hsum : (dstar - (p - v_seq s)) + (p / k) * k = dstar + v_seq (s + 1) := by
                  rw [Nat.mul_comm]; omega
                rw [← hsum]; exact (Nat.add_mul_mod_self_right _ _ _).symm
              · have hsum : (dstar - (p - v_seq s)) + (p / k + 1) * k = dstar + v_seq (s + 1) := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
                rw [← hsum]; exact (Nat.add_mul_mod_self_right _ _ _).symm
            exact (congrArg Y (Fin.ext (by dsimp; exact hmod.symm))).trans
              ((hf_eq (dstar - (p - v_seq s)) (by omega)).symm.trans hL.symm)
          · have hlt_pk : p < k := by omega
            have hne_mp : v_seq s ≠ p := fun h => hnot (Or.inr ⟨hlt_pk, h⟩)
            have hrp : r = p := Nat.mod_eq_of_lt hlt_pk
            rcases hRA (v_seq s - p) (by omega) (by omega) (by omega) with ⟨hik, hR⟩
            rw [show (⟨iA + (v_seq s - p), hik⟩ : Fin mX) = ⟨v_seq s - n, by omega⟩ from
                Fin.ext (by dsimp; omega), hXm] at hR
            have hv1_eq : v_seq (s + 1) = v_seq s - p := by
              have hstep' := hstep_seq s
              rw [hrp] at hstep'
              have hvs1_lt : v_seq (s + 1) < k := Nat.mod_lt _ hkpos
              by_cases hsum : v_seq (s + 1) + p < k
              · rw [Nat.mod_eq_of_lt hsum] at hstep'; omega
              · have heq : (v_seq (s + 1) + p) % k = v_seq (s + 1) + p - k := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [heq] at hstep'; omega
            rw [hv1_eq]; exact (hf_mir (v_seq s - p) (by omega) (by omega)).symm.trans hR.symm
    have hft := hf_reach t ht1 (Nat.le_refl t)
    rcases hPt with hvt_n | ⟨hlt_pk, hvt_p⟩
    · by_cases hvt0 : v_seq t = 0
      · rw [hvt0, Nat.add_zero, hf_d] at hft; exact huv (sym_col_inj_r hft)
      · exact hnot_v (v_seq t) (by omega) hvt_n ((hf_mir (v_seq t) (by omega) (Nat.mod_lt _ hkpos)).trans hft)
    · rw [hvt_p] at hft
      have hYp := (hf_mir p (by omega) hlt_pk).trans hft
      have hfm_p := hfm0 iA (by omega) (by omega)
      rw [show (⟨dstar + n + iA, by omega⟩ : Fin mY) = ⟨dstar + p, by omega⟩ from Fin.ext (by dsimp; omega),
          hXy, hYp] at hfm_p
      exact hyv (sym_col_inj_r hfm_p)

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
    (hcfg : Slot211 X Y dstar delta₀ c₀ c₁ c₂ c₃ x₁ x₂ y z) :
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
      exact a2b_zmod_1A_2V_contra hmX hmY hyv huv hn1 (by omega) hvc.hd_le hAy.1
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

private theorem rect_noshort_kill_Yn {mX mY q dstar delta₀ m₀ n : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hm0_d : m₀ ≤ dstar) (hn1 : 1 ≤ n) (hnm : n ≤ m₀)
    (hmin_m0 : ∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q,
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨dstar + m, hm⟩ ≠ .col c)
    (hYn : ∀ (m : Nat) (_hm : n ≤ m) (_hmd : m ≤ dstar),
      Y ⟨dstar + m, by have := hn.hmY; omega⟩ = Y ⟨m - n, by have := hn.hmY; omega⟩)
    {u v : Fin q} (huv : u ≠ v)
    (hu_c : u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃) (hv_c : v = c₀ ∨ v = c₁ ∨ v = c₂ ∨ v = c₃)
    (hpair : ((∃ iu iv, iu < iv ∧ A2SlotA X Y dstar u iu ∧ A2SlotA X Y dstar v iv) ∨
              (∃ iu iv, iu < iv ∧ A2SlotB X Y dstar delta₀ u iu ∧ A2SlotB X Y dstar delta₀ v iv) ∨
              (∃ ju jv, ju < jv ∧ A2SlotC Y dstar u ju ∧ A2SlotC Y dstar v jv))) : False := by
  have hmY := hn.hmY
  have hnot_uv : ∀ (m : Nat) (_hm1 : 1 ≤ m) (_hmn : m < n),
      Y ⟨dstar + m, by omega⟩ ≠ .col u ∧ Y ⟨dstar + m, by omega⟩ ≠ .col v := fun m hm1 hmn =>
    ⟨hmin_m0 m hm1 (by omega) (by omega) u hu_c, hmin_m0 m hm1 (by omega) (by omega) v hv_c⟩
  rcases hpair with ⟨iu, iv, hlt, hAu, hAv⟩ | ⟨iu, iv, hlt, hBu, hBv⟩ | ⟨ju, jv, hlt, hCu, hCv⟩
  · let k := iv - iu
    have hm0_k : m₀ ≤ k := Classical.byContradiction fun hlt_m => by
      rcases hAu.2.2.2.2 k (by omega) (by omega) (by omega) with ⟨hik, hEq⟩
      rw [show (⟨iu + k, hik⟩ : Fin mX) = ⟨iv, hAv.2.1⟩ from Fin.ext (by dsimp; omega), hAv.2.2.1] at hEq
      exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
    have hvc := a2_slotA_vcore hmY hlt hAu hAv
    exact a2b_zmod_left_wrap_contra hmY huv hvc.hd_pos hvc.hd_le hn1 (by omega)
      hvc.hmir hvc.hstep hYn hnot_uv hvc.hb hvc.ha
  · let k := iv - iu
    have hiu_lo := hBu.1; have hiu_lo2 := hBu.2.1; have hiv_m := hBv.2.2.1
    have hm0_k : m₀ ≤ k := Classical.byContradiction fun hlt_m => by
      have hEq := hBu.2.2.2.2.2 k (by omega) (by omega) (by omega) (by omega)
      rw [show (⟨iu + k, by omega⟩ : Fin mX) = ⟨iv, hiv_m⟩ from Fin.ext (by dsimp; omega), hBv.2.2.2.1] at hEq
      exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
    have hvc := a2_slotB_vcore hmY hlt hBu hBv
    exact a2b_zmod_right_sink_contra hmY huv hvc.hd_pos hvc.hd_le hn1 (by omega)
      hvc.hper hvc.hmir hYn hnot_uv hvc.ha hvc.hb
  · let k := jv - ju
    have hlo1 := hCu.1; have hlo2 := hCv.1; have hj1 := hCu.2.1; have hj2 := hCv.2.1
    have hm0_k : m₀ ≤ k := Classical.byContradiction fun hlt_m => by
      have hEq := hCu.2.2.2.2 k (by omega) (by omega) (by omega) (by omega)
      rw [show (⟨ju + k, by omega⟩ : Fin mY) = ⟨jv, hj2⟩ from Fin.ext (by dsimp; omega), hCv.2.2.1] at hEq
      exact hmin_m0 k (by omega) (by omega) (by omega) v hv_c hEq.symm
    have hvc := a2_slotC_vcore hmY hlt hCu hCv
    exact a2b_zmod_right_sink_contra hmY huv hvc.hd_pos hvc.hd_le hn1 (by omega)
      hvc.hper hvc.hmir hYn hnot_uv hvc.ha hvc.hb

private theorem a2b_noshort_kill_b1 {mX mY q dstar delta₀ m₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hm0_1 : 1 ≤ m₀) (hm0_d : m₀ ≤ dstar) (hmX_bd : mX ≤ delta₀ + 2 * dstar + m₀ + 1)
    (hmin_m0 : ∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q,
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨dstar + m, hm⟩ ≠ .col c)
    {x₁ x₂ y z : Fin q} (h12 : x₁ ≠ x₂)
    (hcfg : Slot211 X Y dstar delta₀ c₀ c₁ c₂ c₃ x₁ x₂ y z) : False := by
  have hmY := hn.hmY
  have hB_Yn : ∀ {b : Fin q} {iB : Nat}, A2SlotB X Y dstar delta₀ b iB →
      1 ≤ iB - (2 * dstar + delta₀) ∧ iB - (2 * dstar + delta₀) ≤ m₀ ∧
      ∀ (m : Nat) (_hm : iB - (2 * dstar + delta₀) ≤ m) (_hmd : m ≤ dstar),
        Y ⟨dstar + m, by omega⟩ = Y ⟨m - (iB - (2 * dstar + delta₀)), by omega⟩ := by
    intro b iB ⟨_hlo, hB1, hi_m, _hXb, hLB, _⟩
    let nB := iB - (2 * dstar + delta₀)
    refine ⟨by omega, by omega, fun m hm hmd => ?_⟩
    have hLB' := hLB (dstar + nB - m) (by omega) (by omega) (by omega) (by omega)
    have hfc := hn.hfc0.2 (delta₀ + dstar + m) (by omega) (dstar + m) (by omega) (by omega)
    rw [show (⟨delta₀ + dstar + m, by omega⟩ : Fin mX) = ⟨iB - (dstar + nB - m), by omega⟩ from
          Fin.ext (by dsimp; omega), hLB',
        show (⟨dstar - (dstar + nB - m), by omega⟩ : Fin mY) = ⟨m - nB, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hfc
    exact hfc.symm
  rcases hcfg with ⟨⟨hx1c, i₁, hAx1⟩, ⟨hx2c, i₂, hAx2⟩, ⟨_, iB, hBy⟩, _⟩ |
      ⟨⟨hx1c, i₁, hBx1⟩, ⟨hx2c, i₂, hBx2⟩, _, _⟩ |
      ⟨⟨hx1c, j₁, hCx1⟩, ⟨hx2c, j₂, hCx2⟩, _, ⟨_, iB, hBz⟩⟩
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hAx1.2.2.1.symm.trans hAx2.2.2.1))
    rcases hB_Yn hBy with ⟨hnB1, hnBm, hYn⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact rect_noshort_kill_Yn hn hm0_d hnB1 hnBm hmin_m0 hYn h12 hx1c hx2c (Or.inl ⟨i₁, i₂, hlt, hAx1, hAx2⟩)
    · exact rect_noshort_kill_Yn hn hm0_d hnB1 hnBm hmin_m0 hYn h12.symm hx2c hx1c (Or.inl ⟨i₂, i₁, hlt, hAx2, hAx1⟩)
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hBx1.2.2.2.1.symm.trans hBx2.2.2.2.1))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hBx1.1; have := hBx1.2.1; have := hBx2.2.2.1
      have hEq := hBx1.2.2.2.2.2 (i₂ - i₁) (by omega) (by omega) (by omega) (by omega)
      rw [show (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin mX) = ⟨i₂, hBx2.2.2.1⟩ from Fin.ext (by dsimp; omega),
          hBx2.2.2.2.1] at hEq
      exact hmin_m0 (i₂ - i₁) (by omega) (by omega) (by omega) x₂ hx2c hEq.symm
    · have := hBx2.1; have := hBx2.2.1; have := hBx1.2.2.1
      have hEq := hBx2.2.2.2.2.2 (i₁ - i₂) (by omega) (by omega) (by omega) (by omega)
      rw [show (⟨i₂ + (i₁ - i₂), by omega⟩ : Fin mX) = ⟨i₁, hBx1.2.2.1⟩ from Fin.ext (by dsimp; omega),
          hBx1.2.2.2.1] at hEq
      exact hmin_m0 (i₁ - i₂) (by omega) (by omega) (by omega) x₁ hx1c hEq.symm
  · have hne : j₁ ≠ j₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hCx1.2.2.1.symm.trans hCx2.2.2.1))
    rcases hB_Yn hBz with ⟨hnB1, hnBm, hYn⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact rect_noshort_kill_Yn hn hm0_d hnB1 hnBm hmin_m0 hYn h12 hx1c hx2c (Or.inr (Or.inr ⟨j₁, j₂, hlt, hCx1, hCx2⟩))
    · exact rect_noshort_kill_Yn hn hm0_d hnB1 hnBm hmin_m0 hYn h12.symm hx2c hx1c (Or.inr (Or.inr ⟨j₂, j₁, hlt, hCx2, hCx1⟩))

private theorem a2b_noshort_hex0 {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x₁ x₂ y z : Fin q}
    (hmY : 2 * dstar + 1 ≤ mY) (h12 : x₁ ≠ x₂)
    (hcfg : Slot211 X Y dstar delta₀ c₀ c₁ c₂ c₃ x₁ x₂ y z) :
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

/-! ### Part 9: Case A1b (`p₀ < p₁ < mX - 1 - dstar`) and `rect_caseA1_false` -/

private theorem a1b_noshort_kill_mY {mX mY q dstar delta₀ m₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hm0_1 : 1 ≤ m₀) (hm0_d : m₀ ≤ dstar) (hmY_bd : mY ≤ 2 * dstar + m₀ + 1)
    (hmin_m0 : ∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q,
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨dstar + m, hm⟩ ≠ .col c)
    {x₁ x₂ y z : Fin q} (h12 : x₁ ≠ x₂)
    (hcfg : Slot211 X Y dstar delta₀ c₀ c₁ c₂ c₃ x₁ x₂ y z) : False := by
  have hmY := hn.hmY
  have hC_ge : ∀ {c : Fin q} {jC : Nat}, A2SlotC Y dstar c jC → 2 * dstar + 1 ≤ jC := by
    intro c jC ⟨hlo, hj_m, hYc, hLC, _⟩
    apply Classical.byContradiction; intro hlt
    have hne : jC ≠ dstar := fun heq => sym_star_ne_col_r (hYc ▸ (hn.hstarY ⟨jC, hj_m⟩).mpr heq).symm
    have heq := hLC (jC - dstar) (by omega) (by omega) (by omega) (by omega)
    rw [show (⟨jC - (jC - dstar), by omega⟩ : Fin mY) = ⟨dstar, by omega⟩ from Fin.ext (by dsimp; omega),
        (hn.hstarY ⟨dstar, by omega⟩).mpr rfl] at heq
    have := (hn.hstarY ⟨dstar - (jC - dstar), by omega⟩).mp heq.symm; dsimp at this; omega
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
    rw [show (⟨jC - (dstar + nC - m), by omega⟩ : Fin mY) = ⟨dstar + m, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨dstar - (dstar + nC - m), by omega⟩ : Fin mY) = ⟨m - nC, by omega⟩ from Fin.ext (by dsimp; omega)] at hLC'
    exact hLC'
  rcases hcfg with ⟨⟨hx1c, i₁, hAx1⟩, ⟨hx2c, i₂, hAx2⟩, _, ⟨_, jC, hCz⟩⟩ |
      ⟨⟨hx1c, i₁, hBx1⟩, ⟨hx2c, i₂, hBx2⟩, _, ⟨_, jC, hCz⟩⟩ |
      ⟨⟨hx1c, j₁, hCx1⟩, ⟨hx2c, j₂, hCx2⟩, _, _⟩
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hAx1.2.2.1.symm.trans hAx2.2.2.1))
    rcases hC_Yn hCz with ⟨hnC1, hnCm, hYn⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact rect_noshort_kill_Yn hn hm0_d hnC1 hnCm hmin_m0 hYn h12 hx1c hx2c (Or.inl ⟨i₁, i₂, hlt, hAx1, hAx2⟩)
    · exact rect_noshort_kill_Yn hn hm0_d hnC1 hnCm hmin_m0 hYn h12.symm hx2c hx1c (Or.inl ⟨i₂, i₁, hlt, hAx2, hAx1⟩)
  · have hne : i₁ ≠ i₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hBx1.2.2.2.1.symm.trans hBx2.2.2.2.1))
    rcases hC_Yn hCz with ⟨hnC1, hnCm, hYn⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact rect_noshort_kill_Yn hn hm0_d hnC1 hnCm hmin_m0 hYn h12 hx1c hx2c (Or.inr (Or.inl ⟨i₁, i₂, hlt, hBx1, hBx2⟩))
    · exact rect_noshort_kill_Yn hn hm0_d hnC1 hnCm hmin_m0 hYn h12.symm hx2c hx1c (Or.inr (Or.inl ⟨i₂, i₁, hlt, hBx2, hBx1⟩))
  · have hne : j₁ ≠ j₂ := fun heq => h12 (sym_col_inj_r (by subst heq; exact hCx1.2.2.1.symm.trans hCx2.2.2.1))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hC_ge hCx1; have := hCx1.1; have := hCx2.2.1
      have hEq := hCx1.2.2.2.2 (j₂ - j₁) (by omega) (by omega) (by omega) (by omega)
      rw [show (⟨j₁ + (j₂ - j₁), by omega⟩ : Fin mY) = ⟨j₂, hCx2.2.1⟩ from Fin.ext (by dsimp; omega), hCx2.2.2.1] at hEq
      exact hmin_m0 (j₂ - j₁) (by omega) (by omega) (by omega) x₂ hx2c hEq.symm
    · have := hC_ge hCx2; have := hCx2.1; have := hCx1.2.1
      have hEq := hCx2.2.2.2.2 (j₁ - j₂) (by omega) (by omega) (by omega) (by omega)
      rw [show (⟨j₂ + (j₁ - j₂), by omega⟩ : Fin mY) = ⟨j₁, hCx1.2.1⟩ from Fin.ext (by dsimp; omega), hCx1.2.2.1] at hEq
      exact hmin_m0 (j₁ - j₂) (by omega) (by omega) (by omega) x₁ hx1c hEq.symm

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
  | nil => exact ⟨[], [], [], rfl, by simp, by simp, by simp, .nil, .nil, .nil, by simp, by simp, by simp, by simp⟩
  | cons x xs ih =>
    have hpw_x := List.pairwise_cons.mp hpw
    rcases ih (fun c hc => hmem c (List.mem_cons_of_mem x hc)) hpw_x.2 with
      ⟨l₁, l₂, l₃, hlen, hp1, hp2, hp3, hw1, hw2, hw3, h12, h13, h23, hsub⟩
    have hx_ne : ∀ b, b ∈ l₁ ∨ b ∈ l₂ ∨ b ∈ l₃ → x ≠ b := fun b hb => hpw_x.1 b (hsub b hb)
    rcases hmem x List.mem_cons_self with hP1 | hP2 | hP3
    · refine ⟨x :: l₁, l₂, l₃, by dsimp; omega,
        fun c hc => by rcases List.mem_cons.mp hc with rfl | h; exact hP1; exact hp1 c h, hp2, hp3,
        List.pairwise_cons.mpr ⟨fun b hb => hx_ne b (Or.inl hb), hw1⟩, hw2, hw3,
        fun a ha b hb => by rcases List.mem_cons.mp ha with rfl | h; exact hx_ne b (Or.inr (Or.inl hb)); exact h12 a h b hb,
        fun a ha c hc => by rcases List.mem_cons.mp ha with rfl | h; exact hx_ne c (Or.inr (Or.inr hc)); exact h13 a h c hc,
        h23, fun a ha => by rcases ha with h | h | h; rcases List.mem_cons.mp h with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub a (Or.inl h)); exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inl h))); exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inr h)))⟩
    · refine ⟨l₁, x :: l₂, l₃, by dsimp; omega, hp1,
        fun c hc => by rcases List.mem_cons.mp hc with rfl | h; exact hP2; exact hp2 c h, hp3,
        hw1, List.pairwise_cons.mpr ⟨fun b hb => hx_ne b (Or.inr (Or.inl hb)), hw2⟩, hw3,
        fun a ha b hb => by rcases List.mem_cons.mp hb with rfl | h; exact (hx_ne a (Or.inl ha)).symm; exact h12 a ha b h,
        h13,
        fun b hb c hc => by rcases List.mem_cons.mp hb with rfl | h; exact hx_ne c (Or.inr (Or.inr hc)); exact h23 b h c hc,
        fun a ha => by rcases ha with h | h | h; exact List.mem_cons_of_mem _ (hsub a (Or.inl h)); rcases List.mem_cons.mp h with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inl h))); exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inr h)))⟩
    · refine ⟨l₁, l₂, x :: l₃, by dsimp; omega, hp1, hp2,
        fun c hc => by rcases List.mem_cons.mp hc with rfl | h; exact hP3; exact hp3 c h,
        hw1, hw2, List.pairwise_cons.mpr ⟨fun b hb => hx_ne b (Or.inr (Or.inr hb)), hw3⟩,
        h12,
        fun a ha c hc => by rcases List.mem_cons.mp hc with rfl | h; exact (hx_ne a (Or.inl ha)).symm; exact h13 a ha c h,
        fun b hb c hc => by rcases List.mem_cons.mp hc with rfl | h; exact (hx_ne b (Or.inr (Or.inl hb))).symm; exact h23 b hb c h,
        fun a ha => by rcases ha with h | h | h; exact List.mem_cons_of_mem _ (hsub a (Or.inl h)); exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inl h))); rcases List.mem_cons.mp h with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub a (Or.inr (Or.inr h)))⟩

private theorem rect_abc_noshort_false {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hslotABC : ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      (∃ i, A2SlotA X Y dstar c i) ∨
      (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
      (∃ j, A2SlotC Y dstar c j))
    (hkill_211 : ∀ {x₁ x₂ y z : Fin q}, x₁ ≠ x₂ → x₁ ≠ y → x₁ ≠ z → x₂ ≠ y → x₂ ≠ z → y ≠ z →
      Slot211 X Y dstar delta₀ c₀ c₁ c₂ c₃ x₁ x₂ y z → False) :
    False := by
  have hmY := hn.hmY
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  have hmem : ∀ c ∈ ([c₀, c₁, c₂, c₃] : List (Fin q)),
      (Col4 c ∧ ∃ i, A2SlotA X Y dstar c i) ∨
      (Col4 c ∧ ∃ i, A2SlotB X Y dstar delta₀ c i) ∨
      (Col4 c ∧ ∃ j, A2SlotC Y dstar c j) := fun c hc => by
    have h4 : Col4 c := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hc
    rcases hslotABC c h4 with h | h | h
    · exact Or.inl ⟨h4, h⟩
    · exact Or.inr (Or.inl ⟨h4, h⟩)
    · exact Or.inr (Or.inr ⟨h4, h⟩)
  have hpw : ([c₀, c₁, c₂, c₃] : List (Fin q)).Pairwise (· ≠ ·) := by
    simp [hn.h01, hn.h02, hn.h03, hn.h12, hn.h13, hn.h23]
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

private theorem rect_case0_false {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar 0 c₀ c₁ c₂ c₃) : False := by
  have hmX := hn.hmX; have hmY := hn.hmY
  have hmY_lt : mY < mX := hn.hdelta0_lt rfl
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  have hmem_pair : ∀ {c : Fin q}, Col4 c → ∀ {u : VSlot mX mY}, pairAt X Y u = .col c →
      Reach2 X Y dstar u := fun hc u hu =>
    hn.hreach u (by rw [hu]; rcases hc with rfl | rfl | rfl | rfl <;> simp)
  have xr_to_B : ∀ {c : Fin q} {t : Nat},
      OnXR X Y dstar 0 c t → mY - 1 - dstar < t → mX - 1 - 2 * dstar ≤ t →
      A2SlotB X Y dstar 0 c (dstar + t) := by
    intro c t hXR hgt hge
    have ht1 := hXR.1; have htR := hXR.2.1
    refine ⟨by omega, by omega, by omega, onXR_at hn hXR,
      fun k hk1 hkd _ hkY => ?_, fun k hk1 hkd hik hkY => ?_⟩
    · have hEq := onXR_shift_neg hn hXR hk1 hkd
      have hidx : (⟨dstar + t - k, by omega⟩ : Fin mX) = ⟨dstar + 0 + t - k, by omega⟩ :=
        Fin.ext (by dsimp)
      rw [hidx]; exact hEq
    · rcases hXR.2.2 with hbX | hbCp
      · have h1 := hbX.2.2.1 (dstar + k) (by omega)
        have hidx : (⟨dstar + k + t, by omega⟩ : Fin mX) = ⟨dstar + t + k, hik⟩ :=
          Fin.ext (by dsimp; omega)
        have hXeq : X ⟨dstar + k, by omega⟩ = Y ⟨dstar + k, hkY⟩ := by
          have := rectVcore_eq_X hn (dstar + k) (by omega)
          have hidx0 : (⟨0 + (dstar + k), by omega⟩ : Fin mX) = ⟨dstar + k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx0] at this; exact this.symm
        rw [hidx, hXeq] at h1
        rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq.symm
        · exfalso; have hd := (hn.hstarY ⟨dstar + k, hkY⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarX ⟨dstar + t + k, hik⟩).mp hs; dsimp at hd; omega
      · have h1 := hbCp.1 (dstar + t + k) hik (dstar + k) hkY (by omega)
        rcases h1.2.2 with heq | ⟨hs, _⟩ | ⟨_, hs⟩
        · exact heq
        · exfalso; have hd := (hn.hstarX ⟨dstar + t + k, hik⟩).mp hs; dsimp at hd; omega
        · exfalso; have hd := (hn.hstarY ⟨dstar + k, hkY⟩).mp hs; dsimp at hd; omega
  have yr_to_C : ∀ {c : Fin q} {t : Nat},
      OnYR X Y dstar 0 c t → mY - 1 - 2 * dstar ≤ t → A2SlotC Y dstar c (dstar + t) := by
    intro c t hYR hge
    have htR := hYR.2.1
    exact ⟨by omega, by omega, onYR_at hn hYR,
      fun k hk1 hkd _ hkY => onYR_shift_neg hn hYR hk1 hkd,
      fun k hk1 hkd hjk hkY => onYR_shift_pos hn hYR hk1 hkd hjk⟩
  have hlong_BC : ∀ c : Fin q, Col4 c → Blocks2 X Y c →
      (∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y 0 c t) →
      (∃ i, A2SlotB X Y dstar 0 c i) ∨ (∃ j, A2SlotC Y dstar c j) := by
    intro c hc hbc hlong
    rcases rect_blocks2_to_disp hn hbc with ⟨t, ht1, _, hdisp⟩
    have ht_long : dstar + 1 ≤ t := Classical.byContradiction fun hle => hlong t ht1 (by omega) hdisp
    rcases rect_disp_long_to_side hn ht_long hdisp with hXL | hXR | hYR
    · have := hXL.1; have := hXL.2.1; omega
    · by_cases hle : t ≤ mY - 1 - dstar
      · have hYR := onXR_to_onYR_delta0 hn hXR hle
        have hr := rect_case0_reach2 hn (.inr ⟨dstar + t, by omega⟩)
          (hmem_pair hc (by dsimp [pairAt]; exact onYR_at hn hYR))
        dsimp at hr
        exact Or.inr ⟨dstar + t, yr_to_C hYR (by rcases hr with h | h <;> omega)⟩
      · have htR := hXR.2.1
        have hr := rect_case0_reach2 hn (.inl ⟨dstar + t, by omega⟩)
          (hmem_pair hc (by dsimp [pairAt]; exact onXR_at hn hXR))
        dsimp at hr
        exact Or.inl ⟨dstar + t, xr_to_B hXR (by omega) (by rcases hr with h | h | ⟨_, h⟩ <;> omega)⟩
    · have htR := hYR.2.1
      have hr := rect_case0_reach2 hn (.inr ⟨dstar + t, by omega⟩)
        (hmem_pair hc (by dsimp [pairAt]; exact onYR_at hn hYR))
      dsimp at hr
      exact Or.inr ⟨dstar + t, yr_to_C hYR (by rcases hr with h | h <;> omega)⟩
  by_cases hshort : ∃ s₀ t₀, Col4 s₀ ∧ 1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y 0 s₀ t₀
  · rcases hshort with ⟨s₀, t₀, hs_mem, ht01, ht0d, hs0⟩
    exact rect_abc_short_false hn ht01 ht0d hs_mem hs0 (fun c hc hb hl => Or.inr (hlong_BC c hc hb hl))
  · have hmem_b : ∀ c : Fin q, Col4 c → Blocks2 X Y c := by
      intro c hc; rcases hc with rfl | rfl | rfl | rfl
      · exact hn.hb0
      · exact hn.hb1
      · exact hn.hb2
      · exact hn.hb3
    have hBC : ∀ c ∈ ([c₀, c₁, c₂, c₃] : List (Fin q)),
        False ∨ (∃ i, A2SlotB X Y dstar 0 c i) ∨ (∃ j, A2SlotC Y dstar c j) := by
      intro c hc
      have h4 : Col4 c := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; exact hc
      exact Or.inr (hlong_BC c h4 (hmem_b c h4) (fun t ht1 htd hd => hshort ⟨c, t, h4, ht1, htd, hd⟩))
    have hpw : ([c₀, c₁, c₂, c₃] : List (Fin q)).Pairwise (· ≠ ·) := by
      simp [hn.h01, hn.h02, hn.h03, hn.h12, hn.h13, hn.h23]
    rcases abc_list_split3 [c₀, c₁, c₂, c₃] hBC hpw with
      ⟨l₁, l₂, l₃, hlen, hp1, hp2, hp3, hw1, hw2, hw3, _, _, h23, _⟩
    have hl1_nil : l₁ = [] := match l₁ with
      | [] => rfl
      | x :: _ => False.elim (hp1 x List.mem_cons_self)
    subst hl1_nil
    dsimp [List.length] at hlen
    have hinjB : ∀ {u v : Fin q} {p : Nat}, A2SlotB X Y dstar 0 u p → A2SlotB X Y dstar 0 v p → u = v :=
      fun hu hv => sym_col_inj_r (hu.2.2.2.1.symm.trans hv.2.2.2.1)
    have hvcB : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → A2SlotB X Y dstar 0 u pu →
        A2SlotB X Y dstar 0 v pv → VcoreTwoClose Y dstar u v (pv - pu) := fun hlt hu hv =>
      Or.inr (Or.inr (Or.inl (a2_slotB_vcore hmY hlt hu hv)))
    have hinjC : ∀ {u v : Fin q} {p : Nat}, A2SlotC Y dstar u p → A2SlotC Y dstar v p → u = v :=
      fun hu hv => sym_col_inj_r (hu.2.2.1.symm.trans hv.2.2.1)
    have hvcC : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → A2SlotC Y dstar u pu → A2SlotC Y dstar v pv →
        VcoreTwoClose Y dstar u v (pv - pu) := fun hlt hu hv =>
      Or.inr (Or.inr (Or.inl (a2_slotC_vcore hmY hlt hu hv)))
    have kill3 : ∀ (P : Fin q → Nat → Prop)
        (hinj : ∀ {u v : Fin q} {p : Nat}, P u p → P v p → u = v)
        (hvc : ∀ {u v : Fin q} {pu pv : Nat}, pu < pv → P u pu → P v pv → VcoreTwoClose Y dstar u v (pv - pu))
        (l : List (Fin q)) (hlp : ∀ c ∈ l, ∃ p, P c p) (hlw : l.Pairwise (· ≠ ·))
        (hl3 : 3 ≤ l.length), False := by
      intro P hinj hvc l hlp hlw hl3
      match l with
      | a :: b :: c :: _ =>
        rcases hlp a List.mem_cons_self with ⟨pa, hPa⟩
        rcases hlp b (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨pb, hPb⟩
        rcases hlp c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with ⟨pc, hPc⟩
        have hwa := List.pairwise_cons.mp hlw
        have hwb := List.pairwise_cons.mp hwa.2
        exact vcore_3_bucket_contra P hinj hvc
          (hwa.1 b List.mem_cons_self)
          (hwa.1 c (List.mem_cons_of_mem _ List.mem_cons_self))
          (hwb.1 c List.mem_cons_self) hPa hPb hPc
      | [] | [_] | [_, _] => dsimp [List.length] at hl3; omega
    by_cases h2 : 3 ≤ l₂.length
    · exact kill3 (A2SlotB X Y dstar 0) hinjB hvcB l₂ hp2 hw2 h2
    by_cases h3 : 3 ≤ l₃.length
    · exact kill3 (A2SlotC Y dstar) hinjC hvcC l₃ hp3 hw3 h3
    match l₂, l₃ with
    | [b₁, b₂], [c₁, c₂] =>
      rcases vcore_2_bucket_pair (A2SlotB X Y dstar 0) hinjB hvcB
        ((List.pairwise_cons.mp hw2).1 b₂ List.mem_cons_self)
        (hp2 b₁ List.mem_cons_self) (hp2 b₂ (List.mem_cons_of_mem _ List.mem_cons_self)) with ⟨d₁, hd1⟩
      rcases vcore_2_bucket_pair (A2SlotC Y dstar) hinjC hvcC
        ((List.pairwise_cons.mp hw3).1 c₂ List.mem_cons_self)
        (hp3 c₁ List.mem_cons_self) (hp3 c₂ (List.mem_cons_of_mem _ List.mem_cons_self)) with ⟨d₂, hd2⟩
      exact vcore_44_any_contra hd1 hd2
        (h23 b₁ List.mem_cons_self c₁ List.mem_cons_self)
        (h23 b₁ List.mem_cons_self c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
        (h23 b₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₁ List.mem_cons_self)
        (h23 b₂ (List.mem_cons_of_mem _ List.mem_cons_self) c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
    | [], _ | [_], _ | [_, _], [] | [_, _], [_]
    | _ :: _ :: _ :: _, _ | _, _ :: _ :: _ :: _ =>
      exact False.elim (by dsimp [List.length] at hlen h2 h3; omega)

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

private theorem rect_abc_dispatch_false {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hlong_slot : ∀ (c : Fin q),
      (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y c →
      (∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t) →
      (∃ i, A2SlotA X Y dstar c i) ∨
      (∃ i, A2SlotB X Y dstar delta₀ c i) ∨
      (∃ j, A2SlotC Y dstar c j))
    (hkill211 : ∀ {x₁ x₂ y z : Fin q},
      x₁ ≠ x₂ → x₁ ≠ y → x₁ ≠ z → x₂ ≠ y → x₂ ≠ z → y ≠ z →
      Slot211 X Y dstar delta₀ c₀ c₁ c₂ c₃ x₁ x₂ y z → False) : False := by
  by_cases hshort : ∃ s₀ t₀, (s₀ = c₀ ∨ s₀ = c₁ ∨ s₀ = c₂ ∨ s₀ = c₃) ∧
      1 ≤ t₀ ∧ t₀ ≤ dstar ∧ RectBlocksDisp11 X Y delta₀ s₀ t₀
  · rcases hshort with ⟨s₀, t₀, hs_mem, ht01, ht0d, hs0⟩
    exact rect_abc_short_false hn ht01 ht0d hs_mem hs0 hlong_slot
  · have hnoshort : ∀ (c : Fin q), (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
        ∀ t, 1 ≤ t → t ≤ dstar → ¬ RectBlocksDisp11 X Y delta₀ c t := fun c hc t ht1 htd hd =>
      hshort ⟨c, t, hc, ht1, htd, hd⟩
    have hmem_blocks : ∀ c : Fin q, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Blocks2 X Y c := by
      intro c hc; rcases hc with rfl | rfl | rfl | rfl
      · exact hn.hb0
      · exact hn.hb1
      · exact hn.hb2
      · exact hn.hb3
    exact rect_abc_noshort_false hn
      (fun c hc => hlong_slot c hc (hmem_blocks c hc) (hnoshort c hc)) hkill211

private theorem rect_abc_min_col4_reach {mX mY q dstar delta₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ x₁ x₂ y z : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (h12 : x₁ ≠ x₂) (hcfg : Slot211 X Y dstar delta₀ c₀ c₁ c₂ c₃ x₁ x₂ y z) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧ m₀ ≤ dstar ∧ ∃ hm0_ltY : dstar + m₀ < mY,
      (∀ m : Nat, 1 ≤ m → m < m₀ → ∀ hm : dstar + m < mY, ∀ c : Fin q,
        (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) → Y ⟨dstar + m, hm⟩ ≠ .col c) ∧
      Reach2 X Y dstar (.inr ⟨dstar + m₀, hm0_ltY⟩) := by
  have hmY := hn.hmY
  let Col4 (c : Fin q) : Prop := c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃
  rcases a2b_noshort_hex0 hmY h12 hcfg with ⟨k₀, hk0_1, hk0_d, hex_k⟩
  rcases a2b_noshort_min_col4 hmY Col4 k₀ hk0_1 hk0_d hex_k with
    ⟨m₀, hm0_1, hm0_d, ⟨hm0_ltY, cm₀, hcm0_mem, hYm0⟩, hmin_m0⟩
  have hreach_m0 : Reach2 X Y dstar (.inr ⟨dstar + m₀, hm0_ltY⟩) :=
    hn.hreach (.inr ⟨dstar + m₀, hm0_ltY⟩) (by
      dsimp [pairAt]; rw [hYm0]; rcases hcm0_mem with rfl | rfl | rfl | rfl <;> simp)
  exact ⟨m₀, hm0_1, hm0_d, hm0_ltY, hmin_m0, hreach_m0⟩

private def RectReachSlot (mX mY dstar delta₀ pMin jLo : Nat) : VSlot mX mY → Prop
  | .inl i =>
      i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val ∨
      (delta₀ ≤ i.val ∧ i.val ≤ delta₀ + dstar) ∨
      (delta₀ + mY - 1 - dstar ≤ i.val ∧ i.val ≤ delta₀ + mY - 1) ∨
      pMin ≤ i.val ∨ i.val < mX - pMin ∨
      delta₀ + jLo ≤ i.val ∨ i.val < mY - jLo
  | .inr j =>
      j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val ∨
      pMin ≤ delta₀ + j.val ∨ delta₀ + j.val < mX - pMin ∨
      jLo ≤ j.val

private theorem rect_reach2_core {mX mY q dstar delta₀ pMin jLo : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp_le : pMin ≤ mX - 1 - dstar)
    (hp_min : ∀ p, 0 < p → FullMatch1 X p → pMin ≤ p)
    (hj_b2 : mY - (dstar + delta₀) ≤ jLo)
    (hj_r0 : ∀ {r : Nat}, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → jLo ≤ r) :
    ∀ u : VSlot mX mY, Reach2 X Y dstar u → RectReachSlot mX mY dstar delta₀ pMin jLo u := by
  have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  intro u hreach
  induction hreach with
  | shell u _ hd =>
    cases u with
    | inl i => dsimp [RectReachSlot, vslotDist2, slotDist] at hd ⊢; omega
    | inr j => dsimp [RectReachSlot, vslotDist2, slotDist] at hd ⊢; omega
  | step u v _ hedge _ ih =>
    have hstep : ∀ {a b : VSlot mX mY},
        ((∃ i₁ i₂ p, 0 < p ∧ FullMatch1 X p ∧ i₂.val = i₁.val + p ∧
            ((a = .inl i₁ ∧ b = .inl i₂) ∨ (a = .inl i₂ ∧ b = .inl i₁))) ∨
         (∃ j₁ j₂ p, 0 < p ∧ FullMatch1 Y p ∧ j₂.val = j₁.val + p ∧
            ((a = .inr j₁ ∧ b = .inr j₂) ∨ (a = .inr j₂ ∧ b = .inr j₁))) ∨
         (∃ i j delta, FullMatchCross X Y delta ∧ (i.val : Int) - delta = (j.val : Int) ∧
            ((a = .inl i ∧ b = .inr j) ∨ (a = .inr j ∧ b = .inl i)))) →
        RectReachSlot mX mY dstar delta₀ pMin jLo a →
        RectReachSlot mX mY dstar delta₀ pMin jLo b := by
      intro a b hed hSa
      rcases hed with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨i, j, delta, hfmC, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have := hp_min p hp0 hfmX; dsimp [RectReachSlot]; omega
      · have := hp_min p hp0 hfmX; have := i₂.isLt; dsimp [RectReachSlot]; omega
      · have := rect_no_wide_yy hn hp0 hfmY; dsimp [RectReachSlot]; omega
      · have := rect_no_wide_yy hn hp0 hfmY; have := j₂.isLt; dsimp [RectReachSlot]; omega
      · by_cases hlt0 : delta < 0
        · let r := (-delta).toNat
          have hr_pos : 0 < r := by omega
          have hr_eq : delta = -(r : Int) := by omega
          rw [hr_eq] at hfmC hrel
          by_cases hlt_r : r < mY - 1 - dstar
          · have := hj_r0 hr_pos hlt_r hfmC; dsimp [RectReachSlot]; omega
          · dsimp [RectReachSlot]; omega
        · by_cases hlt_d : delta < (delta₀ : Int)
          · exact absurd (rect_cross_lt_delta0_neg hn hfmC hlt_d) hlt0
          · by_cases heq : delta = (delta₀ : Int)
            · dsimp [RectReachSlot] at hSa ⊢
              rcases hSa with h | h | h | h | h | h | h | h <;> omega
            · have := rect_no_wide_xy_pos hn (by omega) hfmC
              have := i.isLt; dsimp [RectReachSlot]; omega
      · by_cases hlt0 : delta < 0
        · let r := (-delta).toNat
          have hr_pos : 0 < r := by omega
          have hr_eq : delta = -(r : Int) := by omega
          rw [hr_eq] at hfmC hrel
          by_cases hlt_r : r < mY - 1 - dstar
          · have := hj_r0 hr_pos hlt_r hfmC; have := j.isLt; dsimp [RectReachSlot]; omega
          · have := j.isLt; dsimp [RectReachSlot]; omega
        · by_cases hlt_d : delta < (delta₀ : Int)
          · exact absurd (rect_cross_lt_delta0_neg hn hfmC hlt_d) hlt0
          · by_cases heq : delta = (delta₀ : Int)
            · dsimp [RectReachSlot] at hSa ⊢
              rcases hSa with h | h | h | h | h <;> (have := j.isLt; omega)
            · have := rect_no_wide_xy_pos hn (by omega) hfmC
              have := i.isLt; dsimp [RectReachSlot]; omega
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
        ⟨i, j, delta, hfmC, hrel, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact hstep (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inl ⟨hu, hv⟩⟩) ih
    · exact hstep (Or.inl ⟨i₁, i₂, p, hp0, hfmX, hi2, Or.inr ⟨hu, hv⟩⟩) ih
    · exact hstep (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inl ⟨hu, hv⟩⟩)) ih
    · exact hstep (Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfmY, hj2, Or.inr ⟨hu, hv⟩⟩)) ih
    · exact hstep (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inl ⟨hu, hv⟩⟩)) ih
    · exact hstep (Or.inr (Or.inr ⟨i, j, delta, hfmC, hrel, Or.inr ⟨hu, hv⟩⟩)) ih

private theorem rect_delta_pos_false {mX mY q dstar delta₀ pMin jLo : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hn : Rect11Norm X Y dstar delta₀ c₀ c₁ c₂ c₃)
    (hp_delta : delta₀ ≤ pMin) (hp_b2 : mX - (dstar + delta₀) ≤ pMin)
    (hp_le : pMin ≤ mX - 1 - dstar)
    (hp_min : ∀ p, 0 < p → FullMatch1 X p → pMin ≤ p)
    (hp_match : pMin < mX - 1 - dstar → FullMatch1 X pMin)
    (hj_b2 : mY - (dstar + delta₀) ≤ jLo)
    (hj_r0 : ∀ {r : Nat}, 0 < r → r < mY - 1 - dstar → FullMatchCross X Y (-(r : Int)) → jLo ≤ r)
    (hj_c : jLo < mY → mY - (dstar + delta₀) ≤ jLo ∧ dstar + 1 ≤ jLo ∧
      jLo < mY - 1 - dstar ∧ FullMatchCross X Y (-(jLo : Int))) :
    False := by
  have hd1 := hn.hd1; have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
  refine rect_abc_dispatch_false hn
    (fun c hc hb hlong => rect_long_slotABC_core hn (pMin := pMin) (jLo := jLo)
      hp_delta hp_b2 (fun _ _ _ _ _ _ _ => by
        by_cases hlt : pMin < mX - 1 - dstar
        · have := (rect_caseA1_bounds hn (by omega) hlt (hp_match hlt)).1; omega
        · omega) hp_min hj_r0 hj_c hc hb hlong) ?_
  intro x₁ x₂ y z h12 h1y _h1z h2y _h2z _hyz hcfg
  rcases rect_abc_min_col4_reach hn h12 hcfg with ⟨m₀, hm0_1, hm0_d, hm0_ltY, hmin_m0, hreach_m0⟩
  have hslot_m0 := rect_reach2_core hn hp_le hp_min hj_b2 hj_r0
    (.inr ⟨dstar + m₀, hm0_ltY⟩) hreach_m0
  have hbranch : mY - 1 - dstar ≤ dstar + m₀ ∨ pMin ≤ delta₀ + (dstar + m₀) ∨ jLo ≤ dstar + m₀ := by
    clear hcfg
    dsimp [RectReachSlot] at hslot_m0
    rcases hslot_m0 with h | h | h | h | h
    · exact False.elim (by omega)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (by omega)
    · exact Or.inr (Or.inr h)
  rcases hbranch with hmY_le | hp_le_m | hj_le_m
  · have hmY_bd : mY ≤ 2 * dstar + m₀ + 1 := by clear hcfg; omega
    exact a1b_noshort_kill_mY hn hm0_1 hm0_d hmY_bd hmin_m0 h12 hcfg
  · by_cases hp_lt : pMin < mX - 1 - dstar
    · have hfm_p := hp_match hp_lt
      have hb1_p := (rect_caseA1_bounds hn (by clear hcfg; omega) hp_lt hfm_p).1
      have hp_d1 : dstar + 1 ≤ pMin - delta₀ := by clear hcfg; omega
      exact a2b_noshort_kill_b0 hn hp_d1 (a1b_p0_shift_match hn hp_lt (by clear hcfg; omega) hfm_p)
        hm0_1 hm0_d (by clear hcfg; omega) hmin_m0 h12 h1y h2y hcfg
    · have hmX_bd : mX ≤ delta₀ + 2 * dstar + m₀ + 1 := by clear hcfg; omega
      exact a2b_noshort_kill_b1 hn hm0_1 hm0_d hmX_bd hmin_m0 h12 hcfg
  · rcases hj_c (by clear hcfg; omega) with ⟨_, hb1_r, _, hfm_r⟩
    exact a2b_noshort_kill_b0 hn hb1_r (a12_r0_shift_match hn hfm_r)
      hm0_1 hm0_d hj_le_m hmin_m0 h12 h1y h2y hcfg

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
    have hmX := hn.hmX; have hmY := hn.hmY; have hdelta_le := hn.hdelta_le
    have hA1_ex : ∃ pMin, delta₀ ≤ pMin ∧ mX' - (dstar + delta₀) ≤ pMin ∧
        pMin ≤ mX' - 1 - dstar ∧ (∀ p, 0 < p → FullMatch1 X' p → pMin ≤ p) ∧
        (pMin < mX' - 1 - dstar → FullMatch1 X' pMin) := by
      by_cases hA1 : ∃ p, 0 < p ∧ p < mX' - 1 - dstar ∧ FullMatch1 X' p
      · rcases exists_min_nat hA1 with ⟨p₀, ⟨hp0_pos, hp0_lt, hfm0⟩, hmin⟩
        rcases rect_caseA1_bounds hn hp0_pos hp0_lt hfm0 with ⟨hb1, hb2, _, _⟩
        exact ⟨p₀, by omega, hb2, by omega,
          fun p hp0 hfm => if hlt : p < mX' - 1 - dstar then hmin p ⟨hp0, hlt, hfm⟩ else by omega,
          fun _ => hfm0⟩
      · exact ⟨mX' - 1 - dstar, by omega, by omega, Nat.le_refl _,
          fun p hp0 hfm => Classical.byContradiction fun hlt => hA1 ⟨p, hp0, by omega, hfm⟩,
          fun h => absurd h (Nat.lt_irrefl _)⟩
    have hA2_ex : ∃ jLo, mY' - (dstar + delta₀) ≤ jLo ∧
        (∀ {r : Nat}, 0 < r → r < mY' - 1 - dstar → FullMatchCross X' Y' (-(r : Int)) → jLo ≤ r) ∧
        (jLo < mY' → mY' - (dstar + delta₀) ≤ jLo ∧ dstar + 1 ≤ jLo ∧
          jLo < mY' - 1 - dstar ∧ FullMatchCross X' Y' (-(jLo : Int))) := by
      by_cases hA2 : ∃ r, 0 < r ∧ r < mY' - 1 - dstar ∧ FullMatchCross X' Y' (-(r : Int))
      · rcases exists_min_nat hA2 with ⟨r₀, ⟨hr0_pos, hr0_lt, hfm0⟩, hmin⟩
        rcases rect_caseA2_bounds hn hr0_pos hr0_lt hfm0 with ⟨hb1, hb2, _⟩
        exact ⟨r₀, hb2, fun hr0 hlt hfm => hmin _ ⟨hr0, hlt, hfm⟩,
          fun _ => ⟨hb2, hb1, hr0_lt, hfm0⟩⟩
      · exact ⟨mY', by omega, fun hr0 hlt hfm => False.elim (hA2 ⟨_, hr0, hlt, hfm⟩),
          fun h => absurd h (Nat.lt_irrefl _)⟩
    rcases hA1_ex with ⟨pMin, hp_d, hp_b2, hp_le, hp_min, hp_match⟩
    rcases hA2_ex with ⟨jLo, hj_b2, hj_r0, hj_c⟩
    exact rect_delta_pos_false hn hp_d hp_b2 hp_le hp_min hp_match hj_b2 hj_r0 hj_c

end WordOverlapProofs.Pair
