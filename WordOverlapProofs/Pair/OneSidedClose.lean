/-
  Closure of ALL One-Sided (`S ⊆ X ∨ S ⊆ Y`, `?`-free) Configurations in Square Regime 2
  (`1 ≤ d*`, `2*d* + 3 ≤ m`):

    1. `CloseXPair`, `PseudoXYPos`, short-period bucket collapse (`single_star_short_pV_blocks1_eq`),
       and pairwise exclusion (`two_closeXPair_contra`, `short_pV_blk0_closeXPair_contra`,
       `pseudoXYPos_closeXPair_contra`, `pseudoXYPos_eq_short_pV_blocks1`).
    2. State 2 closure (`rect_shortY_at_most_three`): `RectSingleStarInv` with `L ≤ mY < mX`
       and `∀ p, 0 < p → p ≤ mY - L → ¬ FullMatch1 Y p`.
    3. State 3 closure (`two_prefix_at_most_three` & `rect_longY_sub2_at_most_three`):
       `RectSingleStarInv` with `mX < mY` and `pY ∈ (mY - L, mY - d* - 2]`.
    4. Master theorem `one_sided_at_most_three`: no `?`-free one-sided counterexample to
       `SquareRegime2BoundAt m dstar` exists.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.OneSidedReduce

namespace WordOverlapProofs.Pair

private abbrev pairRel {q : Nat} (c : Fin q) (a b : Sym q) : Prop :=
  a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star))

private theorem sym_col_inj_oc {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h; rfl

private theorem sym_star_ne_col_oc {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_oc {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

private theorem fullMatchEdge_symm_oc {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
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

private theorem pred_mod_gcd_eq {a g : Nat} (ha1 : 1 ≤ a) (hg0 : 0 < g) (hdvd : g ∣ a) :
    (a - 1) % g = g - 1 := by
  rcases hdvd with ⟨t, ht⟩
  have ht1 : 1 ≤ t := by cases t with | zero => simp at ht; omega | succ _ => omega
  have hsub : (t - 1) * g + g = t * g := by
    have hsuc : Nat.succ (t - 1) = t := by omega
    rw [← Nat.succ_mul, hsuc]
  have hmul : g * t = t * g := Nat.mul_comm g t
  have hadd : a - 1 = (g - 1) + (t - 1) * g := by omega
  rw [hadd, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem add_mod_mod_r_oc {a b n : Nat} : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### Part 1: `CloseXPair`, `PseudoXYPos`, and Short-Period Collapse -/

/-- Shared suffix `V = X[d* + 1 .. mX - 1]` of length `L = mX - d* - 1`. -/
def rectV {mX q : Nat} (X : PWord mX q) (dstar : Nat) (hm : dstar + 1 ≤ mX) :
    PWord (mX - dstar - 1) q :=
  fun k => X ⟨dstar + 1 + k.val, by omega⟩

def prefX {mX q : Nat} (X : PWord mX q) (dstar L : Nat) (hL : dstar + 1 + L ≤ mX) :
    PWord (dstar + 1 + L) q :=
  fun k => X ⟨k.val, by omega⟩

theorem prefX_star {mX q dstar L : Nat} {X : PWord mX q} (hL : dstar + 1 + L ≤ mX)
    (hstar : ∀ i : Fin mX, X i = .star ↔ i.val = dstar) :
    ∀ i : Fin (dstar + 1 + L), prefX X dstar L hL i = .star ↔ i.val = dstar := fun i => by
  dsimp [prefX]
  exact hstar ⟨i.val, by omega⟩

theorem rect_no_yy {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmX : dstar < mX)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hmX⟩)
    {c : Fin q} {s : Nat} : ¬ Blocks1 Y c s := by
  intro hbY
  rcases blocks1_exists_star hbY with ⟨j, hjst⟩
  have := (hstar (.inr j)).mp hjst
  cases this

theorem rect_blocks1_info {mX q dstar s : Nat} {X : PWord mX q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    {c : Fin q} (hb : Blocks1 X c s) :
    s ≤ mX - 1 - dstar ∧
    FullMatch1 (rectV X dstar (by omega)) s ∧
    ∃ hds : dstar + s < mX, X ⟨dstar + s, hds⟩ = .col c := by
  have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => by
    have h := (hstar_X i).mp hi
    unfold slotDist
    omega
  have hs_le : s ≤ mX - 1 - dstar := blocks1_le_sub_dstar hb hminX
  have hds : dstar + s < mX := by omega
  have hV : FullMatch1 (rectV X dstar (by omega)) s := by
    intro k hk
    dsimp [rectV]
    have hrel := hb.2.2.1 (dstar + 1 + k) (by omega)
    have hidx : (⟨dstar + 1 + (k + s), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    rcases hrel.2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact heq
    · have := (hstar_X _).mp hst; dsimp at this; omega
    · have := (hstar_X _).mp hst; dsimp at this; omega
  have hXcol : X ⟨dstar + s, hds⟩ = .col c := by
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · have hjd : j = dstar := (hstar_X ⟨j, by omega⟩).mp hst
      have hidx : (⟨dstar + s, hds⟩ : Fin mX) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hcol
    · have hjs : j + s = dstar := (hstar_X ⟨j + s, hj⟩).mp hst
      have hrel := (hb.2.2.1 dstar hds).2.2
      have hdst : X ⟨dstar, by omega⟩ = .star := (hstar_X ⟨dstar, by omega⟩).mpr rfl
      rw [hdst] at hrel
      rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
      · have hst := (hstar_X ⟨dstar + s, hds⟩).mp heq.symm
        dsimp at hst
        have hs0 := hb.1
        omega
      · exact hc
      · exact absurd hc sym_star_ne_col_oc
  exact ⟨hs_le, hV, hds, hXcol⟩

theorem rect_cross_range {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmX : dstar < mX) (hmY : dstar < mY)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hmX⟩)
    {c : Fin q} {delta : Int} (hbC : BlocksCross X Y c delta) :
    -((mY - 1 - dstar : Nat) : Int) ≤ delta ∧ delta ≤ (dstar : Int) := by
  rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · have hxd : x = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hx⟩)).mp hst))
    have hx_le : y ≤ mY - 1 := by omega
    omega
  · cases (hstar (.inr ⟨y, hy⟩)).mp hst

theorem rect_cross_nonpos_info {mX mY q dstar r : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {c : Fin q} (hr_le : r ≤ mY - 1 - dstar)
    (hbC : BlocksCross X Y c (-(r : Int))) :
    dstar + r < mY ∧
    Y ⟨dstar + r, by omega⟩ = .col c ∧
    (∀ (k : Nat) (hk1 : k + (dstar + 1 + r) < mY), k + (dstar + 1) < mX →
      Y ⟨k, by omega⟩ = Y ⟨k + (dstar + 1 + r), hk1⟩) := by
  have hdr : dstar + r < mY := by omega
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := by
    intro x hx hxm hst
    have := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst))
    dsimp at this; exact hx this
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .star := fun y hy hst => by
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  have hYc : Y ⟨dstar + r, hdr⟩ = .col c := by
    have hrel := (hbC.1 dstar (by omega) (dstar + r) hdr (by omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd heq.symm (hY_ns _ hdr)
    · exact hc
    · exact absurd hc sym_star_ne_col_oc
  have hfm : ∀ (k : Nat) (hk1 : k + (dstar + 1 + r) < mY) (_hk2 : k + (dstar + 1) < mX),
      Y ⟨k, by omega⟩ = Y ⟨k + (dstar + 1 + r), hk1⟩ := by
    intro k hky hkx
    have heq1 := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have hrel := (hbC.1 (dstar + 1 + k) (by omega) (k + (dstar + 1 + r)) hky (by omega)).2.2
    have heq2 : X ⟨dstar + 1 + k, by omega⟩ = Y ⟨k + (dstar + 1 + r), hky⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hky) hrel
    exact heq1.symm.trans heq2
  exact ⟨hdr, hYc, hfm⟩

theorem blocks1_X_of_cross_nonpos_lt_L {mX mY q dstar r : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    {c : Fin q} (hr_lt : dstar + 1 + r ≤ mX - dstar - 1)
    (hbC : BlocksCross X Y c (-(r : Int))) :
    Blocks1 X c (dstar + 1 + r) := by
  let s := dstar + 1 + r
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hs_lt : s < mX := by dsimp [s]; omega
  have hinfo := rect_cross_nonpos_info hmX hmY hstar huvz (by omega) hbC
  have hX_end : X ⟨dstar + s, by dsimp [s]; omega⟩ = .col c := by
    have heq := huvz.2 (dstar + s) (by omega) (dstar + r) (by omega) (by dsimp [s]; omega)
    exact heq.trans hinfo.2.1
  refine ⟨hs_pos, hs_lt, ?_, ⟨dstar, by omega,
    Or.inl ⟨(hstar (.inl ⟨dstar, by omega⟩)).mpr rfl, hX_end⟩⟩⟩
  intro j hj
  have hjs_y : j + r < mY := by omega
  have hj_nq : X ⟨j, by omega⟩ ≠ .qmark := (hbC.1 j (by omega) (j + r) hjs_y (by omega)).1
  have hjs_nq : X ⟨j + s, hj⟩ ≠ .qmark := by
    have heq := huvz.2 (j + s) hj (j + r) hjs_y (by dsimp [s]; omega)
    rw [heq]; exact (hbC.1 j (by omega) (j + r) hjs_y (by omega)).2.1
  refine ⟨hj_nq, hjs_nq, ?_⟩
  have heq := huvz.2 (j + s) hj (j + r) hjs_y (by dsimp [s]; omega)
  rw [heq]
  exact (hbC.1 j (by omega) (j + r) hjs_y (by omega)).2.2

/-- A close `X`-pair extracted purely from `X = U · * · V`. -/
structure CloseXPair {mX q : Nat} (X : PWord mX q) (dstar p : Nat)
    (ca cb : Fin q) : Prop where
  hp1 : 1 ≤ p
  hpd : p ≤ dstar
  hm : 2 * dstar + 2 ≤ mX
  hU : ∀ (x : Nat) (hx : x + p < dstar), X ⟨x, by omega⟩ = X ⟨x + p, by omega⟩
  hca : X ⟨dstar - p, by omega⟩ = .col ca
  hUV : ∀ (k : Nat) (hk : k + 1 < p), X ⟨dstar + 1 - p + k, by omega⟩ = X ⟨dstar + 1 + k, by omega⟩
  hcb : X ⟨dstar + p, by omega⟩ = .col cb

theorem closeXPair_of_blocks1 {mX q dstar s₁ s₂ : Nat} {X : PWord mX q}
    {ca cb : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hs1_ge : dstar + 1 ≤ s₁) (hs12 : s₁ < s₂) (_hs2_le : s₂ ≤ mX - 1 - dstar)
    (hdiff : s₂ - s₁ ≤ dstar)
    (hb1 : Blocks1 X ca s₁) (hb2 : Blocks1 X cb s₂) :
    CloseXPair X dstar (s₂ - s₁) ca cb := by
  rcases rect_blocks1_info hm hstar_X hb1 with ⟨_, _, hds1, hXc1⟩
  rcases rect_blocks1_info hm hstar_X hb2 with ⟨_, _, hds2, hXc2⟩
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := by
    intro x hx hxm hst
    exact hx ((hstar_X ⟨x, hxm⟩).mp hst)
  refine ⟨by omega, hdiff, hm, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_s2 : x + s₂ < mX := by omega
    have hrel2 := (hb2.2.2.1 x hx_s2).2.2
    have hX1 : X ⟨x, by omega⟩ = X ⟨x + s₂, hx_s2⟩ :=
      pairRel_eq_of_nonstar (hX_ns x (by omega) _) (hX_ns _ (by omega) hx_s2) hrel2
    have hrel1 := (hb1.2.2.1 (x + (s₂ - s₁)) (by omega)).2.2
    have hX2 : X ⟨x + (s₂ - s₁), by omega⟩ = X ⟨x + (s₂ - s₁) + s₁, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) _) hrel1
    have hidx : (⟨x + (s₂ - s₁) + s₁, by omega⟩ : Fin mX) = ⟨x + s₂, hx_s2⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hX2
    exact hX1.trans hX2.symm
  · have hds2' : dstar - (s₂ - s₁) + s₂ < mX := by omega
    have hrel2 := (hb2.2.2.1 (dstar - (s₂ - s₁)) hds2').2.2
    have hX1 : X ⟨dstar - (s₂ - s₁), by omega⟩ = X ⟨dstar - (s₂ - s₁) + s₂, hds2'⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) hds2') hrel2
    have hidx : (⟨dstar - (s₂ - s₁) + s₂, hds2'⟩ : Fin mX) = ⟨dstar + s₁, hds1⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hX1
    exact hX1.trans hXc1
  · intro k hk
    have hks2 : dstar + 1 - (s₂ - s₁) + k + s₂ < mX := by omega
    have hrel2 := (hb2.2.2.1 (dstar + 1 - (s₂ - s₁) + k) hks2).2.2
    have hX1 : X ⟨dstar + 1 - (s₂ - s₁) + k, by omega⟩ =
        X ⟨dstar + 1 - (s₂ - s₁) + k + s₂, hks2⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) hks2) hrel2
    have hks1 : dstar + 1 + k + s₁ < mX := by omega
    have hrel1 := (hb1.2.2.1 (dstar + 1 + k) hks1).2.2
    have hX2 : X ⟨dstar + 1 + k, by omega⟩ = X ⟨dstar + 1 + k + s₁, hks1⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) hks1) hrel1
    have hidx : (⟨dstar + 1 + k + s₁, hks1⟩ : Fin mX) = ⟨dstar + 1 - (s₂ - s₁) + k + s₂, hks2⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hX2
    exact hX1.trans hX2.symm
  · have hdp_s1 : dstar + (s₂ - s₁) + s₁ < mX := by omega
    have hrel1 := (hb1.2.2.1 (dstar + (s₂ - s₁)) hdp_s1).2.2
    have hX1 : X ⟨dstar + (s₂ - s₁), by omega⟩ = X ⟨dstar + (s₂ - s₁) + s₁, hdp_s1⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) hdp_s1) hrel1
    have hidx : (⟨dstar + (s₂ - s₁) + s₁, hdp_s1⟩ : Fin mX) = ⟨dstar + s₂, hds2⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hX1
    exact hX1.trans hXc2

theorem closeXPair_of_cross_XY {mX mY q dstar r₁ r₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {ca cb : Fin q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hr12 : r₁ < r₂) (hr2_le : r₂ ≤ mY - 1 - dstar) (hdiff : r₂ - r₁ ≤ dstar)
    (hb1 : BlocksCross X Y ca (-(r₁ : Int))) (hb2 : BlocksCross X Y cb (-(r₂ : Int))) :
    CloseXPair X dstar (r₂ - r₁) ca cb := by
  have hi1 := rect_cross_nonpos_info hmX hmY hstar huvz (by omega) hb1
  have hi2 := rect_cross_nonpos_info hmX hmY hstar huvz hr2_le hb2
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := by
    intro x hx hxm hst
    have := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst))
    dsimp at this; exact hx this
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .star := fun y hy hst => by
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  refine ⟨by omega, hdiff, hmX, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxr2 : x + r₂ < mY := by omega
    have hX1 : X ⟨x, by omega⟩ = Y ⟨x + r₂, hxr2⟩ :=
      pairRel_eq_of_nonstar (hX_ns x (by omega) _) (hY_ns _ hxr2)
        (hb2.1 x (by omega) (x + r₂) hxr2 (by omega)).2.2
    have hX2 : X ⟨x + (r₂ - r₁), by omega⟩ = Y ⟨x + r₂, hxr2⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hxr2)
        (hb1.1 (x + (r₂ - r₁)) (by omega) (x + r₂) hxr2 (by omega)).2.2
    exact hX1.trans hX2.symm
  · have hX1 : X ⟨dstar - (r₂ - r₁), by omega⟩ = Y ⟨dstar + r₁, hi1.1⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hi1.1)
        (hb2.1 (dstar - (r₂ - r₁)) (by omega) (dstar + r₁) hi1.1 (by omega)).2.2
    exact hX1.trans hi1.2.1
  · intro k hk
    have hyr1 : dstar + 1 + k + r₁ < mY := by omega
    have hX1 : X ⟨dstar + 1 - (r₂ - r₁) + k, by omega⟩ = Y ⟨dstar + 1 + k + r₁, hyr1⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hyr1)
        (hb2.1 (dstar + 1 - (r₂ - r₁) + k) (by omega) (dstar + 1 + k + r₁) hyr1 (by omega)).2.2
    have hX2 : X ⟨dstar + 1 + k, by omega⟩ = Y ⟨dstar + 1 + k + r₁, hyr1⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hyr1)
        (hb1.1 (dstar + 1 + k) (by omega) (dstar + 1 + k + r₁) hyr1 (by omega)).2.2
    exact hX1.trans hX2.symm
  · have hX1 : X ⟨dstar + (r₂ - r₁), by omega⟩ = Y ⟨dstar + r₂, hi2.1⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hi2.1)
        (hb1.1 (dstar + (r₂ - r₁)) (by omega) (dstar + r₂) hi2.1 (by omega)).2.2
    exact hX1.trans hi2.2.1

theorem closeXPair_pref {mX q dstar L p : Nat} {X : PWord mX q}
    {ca cb : Fin q} (hL : dstar + 1 + L ≤ mX) (hd1 : 2 * dstar + 2 ≤ dstar + 1 + L)
    (hp : CloseXPair (prefX X dstar L hL) dstar p ca cb) :
    CloseXPair X dstar p ca cb :=
  ⟨hp.hp1, hp.hpd, by omega,
   fun x hx => hp.hU x hx, hp.hca, fun k hk => hp.hUV k hk, hp.hcb⟩

theorem two_closeXPair_contra {mX q dstar p t : Nat} {X : PWord mX q}
    {c₁ c₂ c₃ c₄ : Fin q}
    (hp : CloseXPair X dstar p c₁ c₂)
    (ht : CloseXPair X dstar t c₃ c₄) :
    c₁ = c₃ ∨ c₂ = c₃ ∨ c₁ = c₄ := by
  have hp1 := hp.hp1; have hpd := hp.hpd; have hm := hp.hm
  have ht1 := ht.hp1; have htd := ht.hpd
  by_cases hpt : p = t
  · subst t; exact Or.inl (sym_col_inj_oc (hp.hca.symm.trans ht.hca))
  · by_cases hlt : p < t
    · have h1 := ht.hca
      have h2 := hp.hU (dstar - t) (by omega)
      have h3 := ht.hUV (p - 1) (by omega)
      have hidx : (⟨dstar - t + p, by omega⟩ : Fin mX) =
          ⟨dstar + 1 - t + (p - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (p - 1), by omega⟩ : Fin mX) = ⟨dstar + p, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h3, hidx2, hp.hcb] at h2
      exact Or.inr (Or.inl (sym_col_inj_oc (h2.symm.trans h1)))
    · have htl : t < p := by omega
      have h1 := hp.hca
      have h2 := ht.hU (dstar - p) (by omega)
      have h3 := hp.hUV (t - 1) (by omega)
      have hidx : (⟨dstar - p + t, by omega⟩ : Fin mX) =
          ⟨dstar + 1 - p + (t - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (t - 1), by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h3, hidx2, ht.hcb] at h2
      exact Or.inr (Or.inr (sym_col_inj_oc (h1.symm.trans h2)))

/-- When `V = rectV X dstar` has short minimal period `1 ≤ p₀ ≤ d*`, EVERY `Blocks1 X c s`
    forces `X[d* - p₀] = .col c` and `X[d* - p₀ + j] = V[(s - 1 + j) % p₀]` for all `j < p₀`. -/
theorem single_star_short_pV_blocks1_eq {mX q dstar p₀ s : Nat} {X : PWord mX q}
    {c : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hp0_1 : 1 ≤ p₀) (hp0_d : p₀ ≤ dstar)
    (hV : FullMatch1 (rectV X dstar (by omega)) p₀)
    (hmin : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → p₀ ≤ r)
    (hb : Blocks1 X c s) :
    p₀ ≤ s ∧ s ≤ mX - 1 - dstar ∧
    X ⟨dstar - p₀, by omega⟩ = .col c ∧
    (∀ (j : Nat) (hj : j < p₀),
      X ⟨dstar - p₀ + j, by omega⟩ =
        rectV X dstar (by omega) ⟨(s - 1 + j) % p₀, by have := Nat.mod_lt (s - 1 + j) hp0_1; omega⟩) := by
  let L := mX - dstar - 1
  let V := rectV X dstar (by omega)
  rcases rect_blocks1_info hm hstar_X hb with ⟨hs_le, hVs, hds, hXc⟩
  have hs_ge : p₀ ≤ s := by
    by_cases hs_lt : s < L
    · exact hmin s hb.1 hs_lt hVs
    · dsimp [L] at *; omega
  have hV_mod : ∀ k : Nat, (hk : k < L) →
      V ⟨k, hk⟩ = V ⟨k % p₀, by have := Nat.mod_lt k hp0_1; omega⟩ := fun k hk => by
    have hp0_L : p₀ ≤ L := by dsimp [L]; omega
    exact period_on_fin_eq_mod hp0_1 hp0_L V hV k hk
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := fun x hx hxm hst =>
    hx ((hstar_X ⟨x, hxm⟩).mp hst)
  have hXd_col : X ⟨dstar - p₀, by omega⟩ = .col c := by
    by_cases hs_eq : s = p₀
    · subst s
      have hrel := (hb.2.2.1 (dstar - p₀) (by omega)).2.2
      have hdst : X ⟨dstar - p₀ + p₀, by omega⟩ = .star := by
        have hidx : (⟨dstar - p₀ + p₀, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact (hstar_X ⟨dstar, by omega⟩).mpr rfl
      rw [hdst] at hrel
      rcases hrel with heq | ⟨hst, _⟩ | ⟨hc, _⟩
      · exact absurd heq (hX_ns _ (by omega) _)
      · exact absurd hst (hX_ns _ (by omega) _)
      · exact hc
    · have hs_gt : p₀ < s := by omega
      have hrel := (hb.2.2.1 (dstar - p₀) (by dsimp [L] at *; omega)).2.2
      have hX1 : X ⟨dstar - p₀, by omega⟩ = X ⟨dstar - p₀ + s, by dsimp [L] at *; omega⟩ :=
        pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) _) hrel
      have hidx : (⟨dstar - p₀ + s, by dsimp [L] at *; omega⟩ : Fin mX) =
          ⟨dstar + 1 + (s - 1 - p₀), by dsimp [L] at *; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hX1
      have hV1 : V ⟨s - 1 - p₀, by dsimp [L] at *; omega⟩ =
          V ⟨s - 1, by dsimp [L] at *; omega⟩ := by
        have hv := hV (s - 1 - p₀) (by dsimp [L] at *; omega)
        have hidx2 : (⟨s - 1 - p₀ + p₀, by dsimp [L] at *; omega⟩ : Fin L) =
            ⟨s - 1, by dsimp [L] at *; omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx2]; exact hv
      have hV2 : V ⟨s - 1, by dsimp [L] at *; omega⟩ = .col c := by
        dsimp [V, rectV]
        have hidx3 : (⟨dstar + 1 + (s - 1), by dsimp [L] at *; omega⟩ : Fin mX) =
            ⟨dstar + s, hds⟩ := Fin.ext (by dsimp; omega)
        rw [hidx3]; exact hXc
      exact hX1.trans (hV1.trans hV2)
  have hV_j : ∀ (j : Nat) (hj : j < p₀),
      X ⟨dstar - p₀ + j, by have := hp0_d; omega⟩ =
        V ⟨(s - 1 + j) % p₀, by have := Nat.mod_lt (s - 1 + j) hp0_1; omega⟩ := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      have hmod0 : (s - 1 + 0) % p₀ = (s - 1) % p₀ := by rw [Nat.add_zero]
      have hV0 := hV_mod (s - 1) (by dsimp [L] at *; omega)
      have hV1 : V ⟨s - 1, by dsimp [L] at *; omega⟩ = .col c := by
        dsimp [V, rectV]
        have hidx : (⟨dstar + 1 + (s - 1), by dsimp [L] at *; omega⟩ : Fin mX) =
            ⟨dstar + s, hds⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hXc
      have hidx_l : (⟨dstar - p₀ + 0, by omega⟩ : Fin mX) = ⟨dstar - p₀, by omega⟩ := rfl
      have hidx_r : (⟨(s - 1 + 0) % p₀, by have := Nat.mod_lt (s - 1 + 0) hp0_1; omega⟩ : Fin L) =
          ⟨(s - 1) % p₀, by have := Nat.mod_lt (s - 1) hp0_1; omega⟩ := Fin.ext (by simp)
      rw [hidx_l, hidx_r, hXd_col, ← hV1]
      exact hV0
    · have hj1 : 1 ≤ j := by omega
      by_cases hs_eq : s = p₀
      · subst s
        have hrel := (hb.2.2.1 (dstar - p₀ + j) (by dsimp [L] at *; omega)).2.2
        have hXeq : X ⟨dstar - p₀ + j, by omega⟩ = X ⟨dstar - p₀ + j + p₀, by dsimp [L] at *; omega⟩ :=
          pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) _) hrel
        have hidx : (⟨dstar - p₀ + j + p₀, by dsimp [L] at *; omega⟩ : Fin mX) =
            ⟨dstar + 1 + (j - 1), by dsimp [L] at *; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hXeq
        have hmod : (p₀ - 1 + j) % p₀ = j - 1 := by
          have hadd : p₀ - 1 + j = (j - 1) + p₀ := by omega
          rw [hadd, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hidx_r : (⟨(p₀ - 1 + j) % p₀, by have := Nat.mod_lt (p₀ - 1 + j) hp0_1; omega⟩ : Fin L) =
            ⟨j - 1, by dsimp [L] at *; omega⟩ := Fin.ext (by dsimp; exact hmod)
        rw [hidx_r]; exact hXeq
      · have hs_gt : p₀ < s := by omega
        have hrel := (hb.2.2.1 (dstar - p₀ + j) (by dsimp [L] at *; omega)).2.2
        have hXeq : X ⟨dstar - p₀ + j, by omega⟩ = X ⟨dstar - p₀ + j + s, by dsimp [L] at *; omega⟩ :=
          pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) _) hrel
        have hidx : (⟨dstar - p₀ + j + s, by dsimp [L] at *; omega⟩ : Fin mX) =
            ⟨dstar + 1 + (s - p₀ - 1 + j), by dsimp [L] at *; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hXeq
        have hVeq := hV_mod (s - p₀ - 1 + j) (by dsimp [L] at *; omega)
        have hmod : (s - p₀ - 1 + j) % p₀ = (s - 1 + j) % p₀ := by
          have hadd : (s - p₀ - 1 + j) + p₀ = s - 1 + j := by omega
          rw [← Nat.add_mod_right (s - p₀ - 1 + j) p₀, hadd]
        have hidx_r : (⟨(s - p₀ - 1 + j) % p₀, by have := Nat.mod_lt (s - p₀ - 1 + j) hp0_1; omega⟩ : Fin L) =
            ⟨(s - 1 + j) % p₀, by have := Nat.mod_lt (s - 1 + j) hp0_1; omega⟩ :=
          Fin.ext (by dsimp; exact hmod)
        rw [← hidx_r]
        exact hXeq.trans hVeq
  exact ⟨hs_ge, hs_le, hXd_col, hV_j⟩

theorem short_pV_blk0_closeXPair_contra {mX q dstar p₀ t s : Nat} {X : PWord mX q}
    {ca cb cc : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hp0_1 : 1 ≤ p₀) (hp0_d : p₀ ≤ dstar)
    (hV : FullMatch1 (rectV X dstar (by omega)) p₀)
    (hmin : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → p₀ ≤ r)
    (hb : Blocks1 X ca s)
    (ht : CloseXPair X dstar t cb cc) :
    ca = cb ∨ ca = cc ∨ cb = cc := by
  have hinfo := single_star_short_pV_blocks1_eq hm hstar_X hp0_1 hp0_d hV hmin hb
  have ht1 := ht.hp1; have htd := ht.hpd
  by_cases htp : t = p₀
  · subst t; exact Or.inl (sym_col_inj_oc (hinfo.2.2.1.symm.trans ht.hca))
  · by_cases hgt : p₀ < t
    · have h1 := hinfo.2.2.1
      have h2 := ht.hUV (t - 1 - p₀) (by omega)
      have hidx : (⟨dstar + 1 - t + (t - 1 - p₀), by omega⟩ : Fin mX) =
          ⟨dstar - p₀, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, h1] at h2
      have h3 := (hV (t - 1 - p₀) (by omega)).symm
      dsimp [rectV] at h3
      have hidx2 : (⟨t - 1 - p₀ + p₀, by omega⟩ : Fin (mX - dstar - 1)) =
          ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx3 : (⟨dstar + 1 + (t - 1), by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h4 : X ⟨dstar + 1 + (t - 1 - p₀), by omega⟩ = X ⟨dstar + t, by omega⟩ := by
        have hVeq : rectV X dstar (by omega) ⟨t - 1 - p₀, by omega⟩ =
            rectV X dstar (by omega) ⟨t - 1, by omega⟩ := by
          rw [← hidx2]; exact hV (t - 1 - p₀) (by omega)
        dsimp [rectV] at hVeq
        rw [hidx3] at hVeq
        exact hVeq
      exact Or.inr (Or.inl (sym_col_inj_oc (h2.trans (h4.trans ht.hcb))))
    · have hlt : t < p₀ := by omega
      let v : Fin p₀ → Sym q := fun r => rectV X dstar (by omega) ⟨r.val, by omega⟩
      let a := (s - 1) % p₀
      have ha : a < p₀ := Nat.mod_lt _ hp0_1
      have hc3 : v ⟨a, ha⟩ = .col ca := by
        have h0 := (hinfo.2.2.2 0 hp0_1).symm
        have hidx1 : (⟨dstar - p₀ + 0, by omega⟩ : Fin mX) = ⟨dstar - p₀, by omega⟩ := rfl
        rw [hidx1, hinfo.2.2.1] at h0
        dsimp [v, a]
        have hidx2 : (⟨(s - 1 + 0) % p₀, by have := Nat.mod_lt (s - 1 + 0) hp0_1; omega⟩ : Fin (mX - dstar - 1)) =
            ⟨(s - 1) % p₀, by have := Nat.mod_lt (s - 1) hp0_1; omega⟩ := Fin.ext (by simp)
        rw [hidx2] at h0
        exact h0
      have hX_v : ∀ j : Nat, (hj : j < p₀) →
          X ⟨dstar - p₀ + j, by have := hp0_d; omega⟩ = v ⟨(a + j) % p₀, Nat.mod_lt _ hp0_1⟩ := by
        intro j hj
        have hj' := hinfo.2.2.2 j hj
        dsimp [v, a]
        have hidx : (⟨(s - 1 + j) % p₀, by have := Nat.mod_lt (s - 1 + j) hp0_1; omega⟩ : Fin (mX - dstar - 1)) =
            ⟨((s - 1) % p₀ + j) % p₀, by have := Nat.mod_lt ((s - 1) % p₀ + j) hp0_1; omega⟩ :=
          Fin.ext (by
            dsimp
            rw [Nat.add_comm ((s - 1) % p₀) j, add_mod_mod_r_oc, Nat.add_comm])
        rw [hidx] at hj'
        exact hj'
      have hW : ∀ k : Nat, (hk : k + t < p₀) →
          v ⟨(a + k) % p₀, Nat.mod_lt _ hp0_1⟩ = v ⟨(a + k + t) % p₀, Nat.mod_lt _ hp0_1⟩ := by
        intro k hk
        have hidx2 : (⟨(a + (k + t)) % p₀, Nat.mod_lt _ hp0_1⟩ : Fin p₀) =
            ⟨(a + k + t) % p₀, Nat.mod_lt _ hp0_1⟩ := Fin.ext (by dsimp; congr 1; omega)
        rw [← hidx2, ← hX_v k (by omega), ← hX_v (k + t) hk]
        have hu := ht.hU (dstar - p₀ + k) (by omega)
        have hidx1 : (⟨dstar - p₀ + k + t, by omega⟩ : Fin mX) =
            ⟨dstar - p₀ + (k + t), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hu
        exact hu
      have hUV : ∀ j : Nat, (hj : j + 1 < t) →
          v ⟨(a + (p₀ - t + 1 + j)) % p₀, Nat.mod_lt _ hp0_1⟩ = v ⟨j, by omega⟩ := by
        intro j hj
        have hj' := hX_v (p₀ - t + 1 + j) (by omega)
        have huv := ht.hUV j hj
        have hidx : (⟨dstar - p₀ + (p₀ - t + 1 + j), by omega⟩ : Fin mX) =
            ⟨dstar + 1 - t + j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, huv] at hj'
        exact hj'.symm
      have hcyc := cycle_eq_three_colors ht1 hlt a ha v hW hUV
      have hcb_eq : v ⟨(a + (p₀ - t)) % p₀, Nat.mod_lt _ hp0_1⟩ = .col cb := by
        have hj' := hX_v (p₀ - t) (by omega)
        have hidx : (⟨dstar - p₀ + (p₀ - t), by omega⟩ : Fin mX) =
            ⟨dstar - t, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, ht.hca] at hj'
        exact hj'.symm
      have hcc_eq : v ⟨t - 1, by omega⟩ = .col cc := by
        dsimp [v, rectV]
        have hidx : (⟨dstar + 1 + (t - 1), by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact ht.hcb
      rcases hcyc with h | h | h
      · exact Or.inl (sym_col_inj_oc (hc3.symm.trans (h.trans hcb_eq)))
      · exact Or.inr (Or.inl (sym_col_inj_oc (hc3.symm.trans (h.trans hcc_eq))))
      · exact Or.inr (Or.inr (sym_col_inj_oc (hcb_eq.symm.trans (h.trans hcc_eq))))

/-- Positive cross-shift / `V`-prefix witness `(q₁, c)`:
    `V₂` (prefix of `V` of length `L₂ ≥ d* + 2`) has period `q₁ ∈ [1, d*]`, `V₂[q₁ - 1] = .col c`,
    and `U[d* + 1 - q₁ + j] = V₂[j]` for `j + 1 < q₁`. -/
structure PseudoXYPos {mX q : Nat} (X : PWord mX q) (L₂ dstar : Nat)
    (c : Fin q) (q₁ : Nat) : Prop where
  hq1_1 : 1 ≤ q₁
  hq1_d : q₁ ≤ dstar
  hL2 : dstar + 2 ≤ L₂
  hL2_m : dstar + 1 + L₂ ≤ mX
  hVc : X ⟨dstar + q₁, by omega⟩ = .col c
  hVfm : ∀ (k : Nat) (hk : k + q₁ < L₂), X ⟨dstar + 1 + k, by omega⟩ = X ⟨dstar + 1 + k + q₁, by omega⟩
  hUV : ∀ (j : Nat) (hj : j + 1 < q₁), X ⟨dstar + 1 - q₁ + j, by omega⟩ = X ⟨dstar + 1 + j, by omega⟩

theorem pseudoXYPos_of_cross_pos {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta : Int}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hpos : 1 ≤ delta) (hle : delta ≤ (dstar : Int))
    (hbC : BlocksCross X Y c delta) :
    PseudoXYPos X (mX - dstar - 1) dstar c (dstar + 1 - delta.toNat) := by
  let q₁ := dstar + 1 - delta.toNat
  have hq1_1 : 1 ≤ q₁ := by dsimp [q₁]; omega
  have hq1_d : q₁ ≤ dstar := by dsimp [q₁]; omega
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .star := fun y hy hst => by
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := by
    intro x hx hxm hst
    exact hx (congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst)))
  have hYc : Y ⟨q₁ - 1, by omega⟩ = .col c := by
    have hrel := (hbC.1 dstar (by omega) (q₁ - 1) (by omega) (by dsimp [q₁]; omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd heq.symm (hY_ns _ _)
    · exact hc
    · exact absurd hc sym_star_ne_col_oc
  refine ⟨hq1_1, hq1_d, by omega, by omega, ?_, ?_, ?_⟩
  · have heq := huvz.2 (dstar + q₁) (by omega) (q₁ - 1) (by omega) (by omega)
    exact heq.trans hYc
  · intro k hk
    have hrel := (hbC.1 (dstar + 1 + k) (by omega) (k + q₁) (by omega) (by dsimp [q₁]; omega)).2.2
    have h1 : X ⟨dstar + 1 + k, by omega⟩ = Y ⟨k + q₁, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ _) hrel
    have h2 := huvz.2 (dstar + 1 + k + q₁) (by omega) (k + q₁) (by omega) (by omega)
    exact h1.trans h2.symm
  · intro j hj
    have hrel := (hbC.1 (dstar + 1 - q₁ + j) (by omega) j (by omega) (by dsimp [q₁]; omega)).2.2
    have h1 : X ⟨dstar + 1 - q₁ + j, by omega⟩ = Y ⟨j, by omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ _) hrel
    have h2 := huvz.2 (dstar + 1 + j) (by omega) j (by omega) (by omega)
    exact h1.trans h2.symm

theorem pseudoXYPos_of_cross_mid {mX mY q dstar pY r : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY : mX < mY)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (_hpY_hi : pY ≤ mY - dstar - 2) (hfmY : FullMatch1 Y pY)
    (hL2 : dstar + 2 ≤ mY - pY) (hL2_lt : mY - pY < mX - dstar - 1)
    (hr_lo : pY - dstar ≤ r) (hr_lt : r < pY) (hr_le : r ≤ mY - 1 - dstar)
    (hbC : BlocksCross X Y c (-(r : Int))) :
    PseudoXYPos X (mY - pY) dstar c (dstar + 1 - (pY - r)) := by
  let L₂ := mY - pY
  let q_t := dstar + 1 - (pY - r)
  have hqt1 : 1 ≤ q_t := by dsimp [q_t]; omega
  have hqtd : q_t ≤ dstar := by dsimp [q_t]; omega
  rcases rect_cross_nonpos_info (by omega) (by omega) hstar huvz hr_le hbC with ⟨hdr, hYc, _⟩
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := by
    intro x hx hxm hst
    exact hx (congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst)))
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .star := fun y hy hst => by
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  refine ⟨hqt1, hqtd, hL2, by omega, ?_, ?_, ?_⟩
  · have h1 := huvz.2 (dstar + q_t) (by dsimp [q_t]; omega) (q_t - 1) (by dsimp [q_t]; omega)
      (by dsimp [q_t]; omega)
    have h2 := hfmY (q_t - 1) (by dsimp [q_t]; omega)
    have hidx : (⟨q_t - 1 + pY, by dsimp [q_t]; omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
      Fin.ext (by dsimp [q_t]; omega)
    rw [hidx, hYc] at h2
    exact h1.trans h2
  · intro k hk
    have h1 : X ⟨dstar + 1 + k, by omega⟩ = Y ⟨dstar + 1 + k + r, by dsimp [q_t, L₂] at *; omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ _)
        (hbC.1 (dstar + 1 + k) (by omega) (dstar + 1 + k + r) (by dsimp [q_t, L₂] at *; omega) (by omega)).2.2
    have h2 := (hfmY (k + q_t) (by dsimp [q_t, L₂] at *; omega)).symm
    have hidx : (⟨k + q_t + pY, by dsimp [q_t, L₂] at *; omega⟩ : Fin mY) =
        ⟨dstar + 1 + k + r, by dsimp [q_t, L₂] at *; omega⟩ := Fin.ext (by dsimp [q_t]; omega)
    rw [hidx] at h2
    have h3 := (huvz.2 (dstar + 1 + k + q_t) (by dsimp [q_t, L₂] at *; omega) (k + q_t)
      (by dsimp [q_t, L₂] at *; omega) (by omega)).symm
    exact h1.trans (h2.trans h3)
  · intro j hj
    have h1 : X ⟨dstar + 1 - q_t + j, by omega⟩ = Y ⟨pY + j, by dsimp [q_t, L₂] at *; omega⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ _)
        (hbC.1 (dstar + 1 - q_t + j) (by omega) (pY + j) (by dsimp [q_t, L₂] at *; omega)
          (by dsimp [q_t]; omega)).2.2
    have h2 := (hfmY j (by dsimp [q_t, L₂] at *; omega)).symm
    have hidx : (⟨j + pY, by dsimp [q_t, L₂] at *; omega⟩ : Fin mY) =
        ⟨pY + j, by dsimp [q_t, L₂] at *; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    have h3 := (huvz.2 (dstar + 1 + j) (by dsimp [q_t, L₂] at *; omega) j
      (by dsimp [q_t, L₂] at *; omega) (by omega)).symm
    exact h1.trans (h2.trans h3)

theorem pseudoXYPos_at_most_one {mX q L₂ L₂' dstar q₁ q₂ : Nat} {X : PWord mX q}
    {c₁ c₂ : Fin q}
    (hp1 : PseudoXYPos X L₂ dstar c₁ q₁)
    (hp2 : PseudoXYPos X L₂' dstar c₂ q₂) :
    c₁ = c₂ := by
  by_cases hq : q₁ = q₂
  · subst q₂; exact sym_col_inj_oc (hp1.hVc.symm.trans hp2.hVc)
  · suffices hord : ∀ {a b La Lb : Nat} {ca cb : Fin q},
        a < b → PseudoXYPos X La dstar ca a → PseudoXYPos X Lb dstar cb b → ca = cb by
      rcases Nat.lt_trichotomy q₁ q₂ with hlt | heq | hgt
      · exact hord hlt hp1 hp2
      · exact absurd heq hq
      · exact (hord hgt hp2 hp1).symm
    intro a b La Lb ca cb hab ha hb
    have ha1 := ha.hq1_1; have hbd := hb.hq1_d
    have haL := ha.hL2; have haLm := ha.hL2_m
    have hbL := hb.hL2; have hbLm := hb.hL2_m
    let W : PWord (b - 1) q := fun k => X ⟨dstar + 1 + k.val, by omega⟩
    have hWa : FullMatch1 W a := fun k hk => by
      dsimp [W]
      have h := ha.hVfm k (by omega)
      have hidx : (⟨dstar + 1 + (k + a), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact h
    have hWba : FullMatch1 W (b - a) := fun k hk => by
      dsimp [W]
      have h1 := (ha.hUV k (by omega)).symm
      have h2 := hb.hUV (k + (b - a)) (by omega)
      have hidx1 : (⟨dstar + 1 - b + (k + (b - a)), by omega⟩ : Fin mX) =
          ⟨dstar + 1 - a + k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (k + (b - a)), by omega⟩ : Fin mX) =
          ⟨dstar + 1 + k + (b - a), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at h2
      rw [h1, h2, hidx2]
    let g := Nat.gcd a (b - a)
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left (b - a) ha1
    have hfw := fullMatch1_fine_wilf hWa hWba ha1 (by omega) (by omega)
    have hg_le_a : g ≤ a := Nat.le_of_dvd ha1 (Nat.gcd_dvd_left a (b - a))
    have hg_le_ba : g ≤ b - a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a (b - a))
    have hmod_a := period_on_fin_eq_mod hg0 (by omega) W hfw (a - 1) (by omega)
    have hmod_ba := period_on_fin_eq_mod hg0 (by omega) W hfw (b - 1 - a) (by omega)
    have hma : (a - 1) % g = g - 1 := pred_mod_gcd_eq ha1 hg0 (Nat.gcd_dvd_left a (b - a))
    have hmba : (b - 1 - a) % g = g - 1 := by
      have hsub : b - 1 - a = b - a - 1 := by omega
      rw [hsub]; exact pred_mod_gcd_eq (by omega) hg0 (Nat.gcd_dvd_right a (b - a))
    have hidx_eq : (⟨(a - 1) % g, by have := Nat.mod_lt (a - 1) hg0; omega⟩ : Fin (b - 1)) =
        ⟨(b - 1 - a) % g, by have := Nat.mod_lt (b - 1 - a) hg0; omega⟩ :=
      Fin.ext (by dsimp; rw [hma, hmba])
    have hW1 : W ⟨a - 1, by omega⟩ = .col ca := by
      dsimp [W]
      have hidx : (⟨dstar + 1 + (a - 1), by omega⟩ : Fin mX) = ⟨dstar + a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact ha.hVc
    have hW2 : W ⟨b - 1 - a, by omega⟩ = .col cb := by
      dsimp [W]
      have h1 := ha.hVfm (b - 1 - a) (by omega)
      have hidx : (⟨dstar + 1 + (b - 1 - a) + a, by omega⟩ : Fin mX) = ⟨dstar + b, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hb.hVc] at h1
      exact h1
    have heq : W ⟨a - 1, by omega⟩ = W ⟨b - 1 - a, by omega⟩ := by
      rw [hmod_a, hidx_eq, ← hmod_ba]
    rw [hW1, hW2] at heq
    exact sym_col_inj_oc heq

theorem pseudoXYPos_closeXPair_contra {mX q L₂ dstar q₁ t : Nat} {X : PWord mX q}
    {c₁ c₂ c₃ : Fin q}
    (hp : PseudoXYPos X L₂ dstar c₁ q₁)
    (ht : CloseXPair X dstar t c₂ c₃) :
    c₁ = c₃ ∨ c₂ = c₃ := by
  have hq1 := hp.hq1_1; have hqd := hp.hq1_d
  have hL2 := hp.hL2; have hLm := hp.hL2_m
  have ht1 := ht.hp1; have htd := ht.hpd; have hm := ht.hm
  by_cases hqt : q₁ = t
  · subst t
    exact Or.inl (sym_col_inj_oc (hp.hVc.symm.trans ht.hcb))
  · by_cases hlt : q₁ < t
    · let W : PWord (t - 1) q := fun k => X ⟨dstar + 1 + k.val, by omega⟩
      have hWq : FullMatch1 W q₁ := fun k hk => by
        dsimp [W]
        have h := hp.hVfm k (by omega)
        have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact h
      have hWtq : FullMatch1 W (t - q₁) := fun k hk => by
        dsimp [W]
        have h1 := (hp.hUV k (by omega)).symm
        have h2 := ht.hUV (k + (t - q₁)) (by omega)
        have hidx1 : (⟨dstar + 1 - t + (k + (t - q₁)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 - q₁ + k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨dstar + 1 + (k + (t - q₁)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 + k + (t - q₁), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at h2
        rw [h1, h2, hidx2]
      let g := Nat.gcd q₁ (t - q₁)
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left (t - q₁) hq1
      have hfw := fullMatch1_fine_wilf hWq hWtq hq1 (by omega) (by omega)
      have hg_le_q : g ≤ q₁ := Nat.le_of_dvd hq1 (Nat.gcd_dvd_left q₁ (t - q₁))
      have hg_le_tq : g ≤ t - q₁ := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right q₁ (t - q₁))
      have hmod1 := period_on_fin_eq_mod hg0 (by omega) W hfw (q₁ - 1) (by omega)
      have hmod2 := period_on_fin_eq_mod hg0 (by omega) W hfw (t - 1 - q₁) (by omega)
      have hm1 : (q₁ - 1) % g = g - 1 := pred_mod_gcd_eq hq1 hg0 (Nat.gcd_dvd_left q₁ (t - q₁))
      have hm2 : (t - 1 - q₁) % g = g - 1 := by
        have hsub : t - 1 - q₁ = t - q₁ - 1 := by omega
        rw [hsub]; exact pred_mod_gcd_eq (by omega) hg0 (Nat.gcd_dvd_right q₁ (t - q₁))
      have hidx_eq : (⟨(q₁ - 1) % g, by have := Nat.mod_lt (q₁ - 1) hg0; omega⟩ : Fin (t - 1)) =
          ⟨(t - 1 - q₁) % g, by have := Nat.mod_lt (t - 1 - q₁) hg0; omega⟩ :=
        Fin.ext (by dsimp; rw [hm1, hm2])
      have hW1 : W ⟨q₁ - 1, by omega⟩ = .col c₁ := by
        dsimp [W]
        have hidx : (⟨dstar + 1 + (q₁ - 1), by omega⟩ : Fin mX) = ⟨dstar + q₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hp.hVc
      have hW2 : W ⟨t - 1 - q₁, by omega⟩ = .col c₃ := by
        dsimp [W]
        have h1 := hp.hVfm (t - 1 - q₁) (by omega)
        have hidx : (⟨dstar + 1 + (t - 1 - q₁) + q₁, by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, ht.hcb] at h1
        exact h1
      have heq : W ⟨q₁ - 1, by omega⟩ = W ⟨t - 1 - q₁, by omega⟩ := by
        rw [hmod1, hidx_eq, ← hmod2]
      rw [hW1, hW2] at heq
      exact Or.inl (sym_col_inj_oc heq)
    · have htl : t < q₁ := by omega
      let W : PWord (q₁ - 1) q := fun k => X ⟨dstar + 1 + k.val, by omega⟩
      have hWt : FullMatch1 W t := fun k hk => by
        dsimp [W]
        have h1 := (hp.hUV k (by omega)).symm
        have h2 := ht.hU (dstar + 1 - q₁ + k) (by omega)
        have h3 := hp.hUV (k + t) (by omega)
        have hidx1 : (⟨dstar + 1 - q₁ + k + t, by omega⟩ : Fin mX) =
            ⟨dstar + 1 - q₁ + (k + t), by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨dstar + 1 + (k + t), by omega⟩ : Fin mX) =
            ⟨dstar + 1 + k + t, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at h2
        exact h1.trans (h2.trans h3)
      have hWqt : FullMatch1 W (q₁ - t) := fun k hk => by
        dsimp [W]
        have h1 := (ht.hUV k (by omega)).symm
        have h2 := hp.hUV (k + (q₁ - t)) (by omega)
        have hidx1 : (⟨dstar + 1 - q₁ + (k + (q₁ - t)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 - t + k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨dstar + 1 + (k + (q₁ - t)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 + k + (q₁ - t), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at h2
        rw [h1, h2, hidx2]
      let g := Nat.gcd t (q₁ - t)
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left (q₁ - t) ht1
      have hfw := fullMatch1_fine_wilf hWt hWqt ht1 (by omega) (by omega)
      have hg_le_t : g ≤ t := Nat.le_of_dvd ht1 (Nat.gcd_dvd_left t (q₁ - t))
      have hg_le_qt : g ≤ q₁ - t := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right t (q₁ - t))
      have hmod1 := period_on_fin_eq_mod hg0 (by omega) W hfw (q₁ - 1 - t) (by omega)
      have hmod2 := period_on_fin_eq_mod hg0 (by omega) W hfw (t - 1) (by omega)
      have hm1 : (q₁ - 1 - t) % g = g - 1 := by
        have hsub : q₁ - 1 - t = q₁ - t - 1 := by omega
        rw [hsub]; exact pred_mod_gcd_eq (by omega) hg0 (Nat.gcd_dvd_right t (q₁ - t))
      have hm2 : (t - 1) % g = g - 1 := pred_mod_gcd_eq ht1 hg0 (Nat.gcd_dvd_left t (q₁ - t))
      have hidx_eq : (⟨(q₁ - 1 - t) % g, by have := Nat.mod_lt (q₁ - 1 - t) hg0; omega⟩ : Fin (q₁ - 1)) =
          ⟨(t - 1) % g, by have := Nat.mod_lt (t - 1) hg0; omega⟩ :=
        Fin.ext (by dsimp; rw [hm1, hm2])
      have hW1 : W ⟨q₁ - 1 - t, by omega⟩ = .col c₂ := by
        dsimp [W]
        have h1 := hp.hUV (q₁ - 1 - t) (by omega)
        have hidx : (⟨dstar + 1 - q₁ + (q₁ - 1 - t), by omega⟩ : Fin mX) = ⟨dstar - t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, ht.hca] at h1
        exact h1.symm
      have hW2 : W ⟨t - 1, by omega⟩ = .col c₃ := by
        dsimp [W]
        have hidx : (⟨dstar + 1 + (t - 1), by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact ht.hcb
      have heq : W ⟨q₁ - 1 - t, by omega⟩ = W ⟨t - 1, by omega⟩ := by
        rw [hmod1, hidx_eq, ← hmod2]
      rw [hW1, hW2] at heq
      exact Or.inr (sym_col_inj_oc heq)

theorem pseudoXYPos_eq_of_blocks1_window {mX q L₂ dstar q₁ p₁ s : Nat}
    {X : PWord mX q} {c_pos c : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hp : PseudoXYPos X L₂ dstar c_pos q₁)
    (hL2_le : L₂ ≤ mX - dstar - 1)
    (hb : Blocks1 X c s)
    (hp1_fm : p₁ = 0 ∨ FullMatch1 (rectV X dstar (by omega)) p₁)
    (hs_lo : p₁ + q₁ ≤ s) (hs_hi : s ≤ p₁ + L₂) :
    c = c_pos := by
  have hq1 := hp.hq1_1; have hqd := hp.hq1_d
  have hL2 := hp.hL2; have hLm := hp.hL2_m
  rcases rect_blocks1_info hm hstar_X hb with ⟨hs_le, _, hds, hXc⟩
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := fun x hx hxm hst =>
    hx ((hstar_X ⟨x, hxm⟩).mp hst)
  let k := s - p₁
  have hk_lo : q₁ ≤ k := by dsimp [k]; omega
  have hk_hi : k ≤ L₂ := by dsimp [k]; omega
  have hVp1 : ∀ (i : Nat) (hi : i + p₁ < mX - dstar - 1),
      X ⟨dstar + 1 + i, by omega⟩ = X ⟨dstar + 1 + i + p₁, by omega⟩ := by
    intro i hi
    rcases hp1_fm with rfl | hfm
    · simp
    · have hv := hfm i hi
      dsimp [rectV] at hv
      have hidx : (⟨dstar + 1 + (i + p₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + i + p₁, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hv
      exact hv
  let V₂ : PWord L₂ q := fun i => X ⟨dstar + 1 + i.val, by omega⟩
  have hV2_fm : FullMatch1 V₂ q₁ := fun i hi => by
    dsimp [V₂]
    have h := hp.hVfm i hi
    have hidx : (⟨dstar + 1 + (i + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + i + q₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; exact h
  have hV2_mod : ∀ (i : Nat) (hi : i < L₂),
      V₂ ⟨i, hi⟩ = V₂ ⟨i % q₁, by have := Nat.mod_lt i hq1; omega⟩ := fun i hi => by
    have hm := period_on_fin_eq_mod hq1 (by omega) V₂ hV2_fm i hi
    exact hm
  have hVk : V₂ ⟨k - 1, by omega⟩ = .col c := by
    dsimp [V₂]
    have h1 := hVp1 (k - 1) (by dsimp [k]; omega)
    have hidx : (⟨dstar + 1 + (k - 1) + p₁, by omega⟩ : Fin mX) = ⟨dstar + s, hds⟩ :=
      Fin.ext (by dsimp [k]; omega)
    rw [hidx, hXc] at h1
    exact h1
  let h : Fin q₁ → Sym q := fun j => V₂ ⟨j.val, by omega⟩
  have hcol_c : h ⟨(k - 1) % q₁, Nat.mod_lt _ hq1⟩ = .col c := by
    dsimp [h]
    have h2 := (hV2_mod (k - 1) (by omega)).symm.trans hVk
    exact h2
  have hcol_pos : h ⟨q₁ - 1, by omega⟩ = .col c_pos := by
    dsimp [h, V₂]
    have hidx : (⟨dstar + 1 + (q₁ - 1), by omega⟩ : Fin mX) = ⟨dstar + q₁, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; exact hp.hVc
  let r := k % q₁
  by_cases hr0 : r = 0
  · have hm1 : (k - 1) % q₁ = q₁ - 1 :=
      pred_mod_gcd_eq (by omega) hq1 (Nat.dvd_of_mod_eq_zero hr0)
    have hidx : (⟨(k - 1) % q₁, Nat.mod_lt _ hq1⟩ : Fin q₁) = ⟨q₁ - 1, by omega⟩ :=
      Fin.ext (by dsimp; exact hm1)
    rw [hidx, hcol_pos] at hcol_c
    exact (sym_col_inj_oc hcol_c).symm
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hr_lt : r < q₁ := Nat.mod_lt k hq1
    have hm1 : (k - 1) % q₁ = r - 1 := by
      have hle := Nat.mod_le k q₁
      have hdvd : q₁ ∣ (k - r) := Nat.dvd_sub_mod k
      rcases hdvd with ⟨t, ht⟩
      have hadd : k - 1 = (r - 1) + t * q₁ := by
        have hmul : q₁ * t = t * q₁ := Nat.mul_comm q₁ t
        omega
      rw [hadd, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
    have hrot : ∀ z : Nat, (hz : z < q₁) → z ≠ q₁ - 1 →
        h ⟨z, hz⟩ = h ⟨(z + r) % q₁, Nat.mod_lt _ hq1⟩ := by
      intro z hz hne
      have hz1 : z + 1 < q₁ := by omega
      have h1 := (hp.hUV z hz1).symm
      have hrel := (hb.2.2.1 (dstar + 1 - q₁ + z) (by dsimp [k] at *; omega)).2.2
      have hXeq : X ⟨dstar + 1 - q₁ + z, by omega⟩ =
          X ⟨dstar + 1 - q₁ + z + s, by dsimp [k] at *; omega⟩ :=
        pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) _) hrel
      have h2 := hVp1 (k - q₁ + z) (by dsimp [k] at *; omega)
      have hidx_a : (⟨dstar + 1 + (k - q₁ + z) + p₁, by omega⟩ : Fin mX) =
          ⟨dstar + 1 - q₁ + z + s, by dsimp [k] at *; omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hidx_a] at h2
      have h3 := hV2_mod (k - q₁ + z) (by omega)
      have hmod : (k - q₁ + z) % q₁ = (z + r) % q₁ := by
        have hadd : (k - q₁ + z) + q₁ = k + z := by omega
        rw [← Nat.add_mod_right (k - q₁ + z) q₁, hadd, Nat.add_comm k z, add_mod_mod_r_oc]
      have hidx_b : (⟨(k - q₁ + z) % q₁, by have := Nat.mod_lt (k - q₁ + z) hq1; omega⟩ : Fin L₂) =
          ⟨(z + r) % q₁, by have := Nat.mod_lt (z + r) hq1; omega⟩ := Fin.ext (by dsimp; exact hmod)
      have h3' : V₂ ⟨k - q₁ + z, by omega⟩ = V₂ ⟨(z + r) % q₁, by have := Nat.mod_lt (z + r) hq1; omega⟩ := by
        rw [← hidx_b]; exact h3
      dsimp [V₂] at h3'
      dsimp [h, V₂]
      exact h1.trans (hXeq.trans (h2.symm.trans h3'))
    have hbrk := pure_rotation_hits_break hq1 h r (q₁ - 1) (by omega) hrot
    have hmod_brk : ((q₁ - 1) + r) % q₁ = r - 1 := by
      have hadd : q₁ - 1 + r = (r - 1) + q₁ := by omega
      rw [hadd, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have hidx1 : (⟨((q₁ - 1) + r) % q₁, Nat.mod_lt _ hq1⟩ : Fin q₁) =
        ⟨(k - 1) % q₁, Nat.mod_lt _ hq1⟩ := Fin.ext (by dsimp; rw [hmod_brk, hm1])
    rw [hidx1, hcol_c, hcol_pos] at hbrk
    exact sym_col_inj_oc hbrk

theorem short_two_prefix_blocks1_eq {mX q dstar L_lo L_hi p_hi s₀ : Nat}
    {X : PWord mX q} {c₀ c₁ : Fin q}
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hL_lo : dstar + 1 ≤ L_lo) (hL_le : L_lo ≤ L_hi) (hL_hi : dstar + 1 + L_hi ≤ mX)
    (_hp_1 : 1 ≤ p_hi) (hp_d : p_hi ≤ dstar)
    (hV_hi : FullMatch1 (rectV (prefX X dstar L_hi hL_hi) dstar (by omega)) p_hi)
    (hs0_ge : dstar + 1 ≤ s₀)
    (hb_lo : Blocks1 (prefX X dstar L_lo (by omega)) c₀ s₀)
    (hXc1 : X ⟨dstar - p_hi, by omega⟩ = .col c₁) :
    c₀ = c₁ := by
  have hstar_lo : ∀ i : Fin (dstar + 1 + L_lo),
      prefX X dstar L_lo (by omega) i = .star ↔ i.val = dstar := prefX_star (by omega) hstar_X
  rcases rect_blocks1_info (by omega) hstar_lo hb_lo with ⟨hs0_le, _, hds0, hXc0⟩
  have hrel := (hb_lo.2.2.1 (dstar - p_hi) (by omega)).2.2
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .star := fun x hx hxm hst =>
    hx ((hstar_X ⟨x, hxm⟩).mp hst)
  dsimp [prefX] at hrel hXc0
  have hXeq : X ⟨dstar - p_hi, by omega⟩ = X ⟨dstar - p_hi + s₀, by omega⟩ :=
    pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hX_ns _ (by omega) _) hrel
  have hv := hV_hi (s₀ - 1 - p_hi) (by omega)
  dsimp [rectV, prefX] at hv
  have hidx1 : (⟨dstar + 1 + (s₀ - 1 - p_hi), by omega⟩ : Fin mX) =
      ⟨dstar - p_hi + s₀, by omega⟩ := Fin.ext (by dsimp; omega)
  have hidx2 : (⟨dstar + 1 + (s₀ - 1 - p_hi + p_hi), by omega⟩ : Fin mX) =
      ⟨dstar + s₀, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx1, hidx2] at hv
  have heq : .col c₁ = (.col c₀ : Sym q) := hXc1.symm.trans (hXeq.trans (hv.trans hXc0))
  exact (sym_col_inj_oc heq).symm

theorem blocksCross_XV_of_blocks1_oc {mX q dstar s : Nat} {X : PWord mX q}
    {c : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hs_lo : dstar + 1 ≤ s) (_hs_hi : s ≤ mX - 1 - dstar)
    (hb : Blocks1 X c s) :
    BlocksCross X (rectV X dstar (by omega)) c (-((s - dstar - 1 : Nat) : Int)) := by
  rcases rect_blocks1_info hm hstar_X hb with ⟨_, _, hds, hXc⟩
  constructor
  · intro x hx y hy hrel
    have hxs : x + s < mX := by omega
    have hidx : (⟨dstar + 1 + y, by omega⟩ : Fin mX) = ⟨x + s, hxs⟩ := Fin.ext (by dsimp; omega)
    dsimp [rectV]
    rw [hidx]
    exact hb.2.2.1 x hxs
  · refine ⟨dstar, by omega, s - 1, by omega, by omega, Or.inl ?_⟩
    have hdst : X ⟨dstar, by omega⟩ = .star := (hstar_X ⟨dstar, by omega⟩).mpr rfl
    have hidx : (⟨dstar + 1 + (s - 1), by omega⟩ : Fin mX) = ⟨dstar + s, hds⟩ :=
      Fin.ext (by dsimp; omega)
    dsimp [rectV]
    rw [hidx]
    exact ⟨hdst, hXc⟩

theorem blocks1_descend_prefX {mX q dstar L₁ p₁ s : Nat} {X : PWord mX q}
    {c : Fin q}
    (hL₁ : dstar + 1 + L₁ ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hp1_pos : 0 < p₁) (hLp1 : dstar + 1 ≤ L₁ - p₁)
    (hV₁ : FullMatch1 (rectV (prefX X dstar L₁ hL₁) dstar (by omega)) p₁)
    (hs_ge : p₁ + dstar + 1 ≤ s) (hs_le : s ≤ L₁)
    (hb : Blocks1 (prefX X dstar L₁ hL₁) c s) :
    Blocks1 (prefX X dstar (L₁ - p₁) (by omega)) c (s - p₁) := by
  have hstar_1 := prefX_star hL₁ hstar_X
  rcases rect_blocks1_info (by omega) hstar_1 hb with ⟨_, _, hds, hXc⟩
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j hj
    have hrel := hb.2.2.1 j (by omega)
    have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - p₁), by omega⟩ := by
      have hv := hV₁ (j + (s - p₁) - dstar - 1) (by omega)
      dsimp [rectV, prefX] at hv
      have hidx1 : (⟨dstar + 1 + (j + (s - p₁) - dstar - 1), by omega⟩ : Fin mX) =
          ⟨j + (s - p₁), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (j + (s - p₁) - dstar - 1 + p₁), by omega⟩ : Fin mX) =
          ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2] at hv
      exact hv.symm
    dsimp [prefX] at hrel ⊢
    rw [← hV_eq]
    exact hrel
  · refine ⟨dstar, by omega, Or.inl ?_⟩
    have hdst : prefX X dstar (L₁ - p₁) (by omega) ⟨dstar, by omega⟩ = .star :=
      (prefX_star (by omega) hstar_X ⟨dstar, by omega⟩).mpr rfl
    have hv := hV₁ (s - 1 - p₁) (by omega)
    dsimp [rectV, prefX] at hv
    have hidx1 : (⟨dstar + 1 + (s - 1 - p₁), by omega⟩ : Fin mX) =
        ⟨dstar + (s - p₁), by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + 1 + (s - 1 - p₁ + p₁), by omega⟩ : Fin mX) =
        ⟨dstar + s, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hv
    have hXc' : X ⟨dstar + s, by omega⟩ = .col c := hXc
    exact ⟨hdst, hv.trans hXc'⟩


/-! ### Part 2: State 2 Closure (`rect_shortY_at_most_three`) -/

theorem single_star_no_xx_short_oc {mX q dstar p : Nat} {X : PWord mX q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hp0 : 0 < p) (_hpm : p < mX) (hfm : FullMatch1 X p) :
    mX - dstar ≤ p := by
  apply Classical.byContradiction
  intro hlt
  have heq := hfm dstar (by omega)
  have hdst : X ⟨dstar, by omega⟩ = .star := (hstar_X ⟨dstar, by omega⟩).mpr rfl
  rw [hdst] at heq
  have := (hstar_X ⟨dstar + p, by omega⟩).mp heq.symm
  dsimp at this; omega

theorem fullMatch1_V_of_lt_L_oc {mX mY q dstar p : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hfmY : FullMatch1 Y p) :
    FullMatch1 (rectV X dstar (by omega)) p := fun k hk => by
  dsimp [rectV]
  have h1 := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
  have h2 := huvz.2 (dstar + 1 + (k + p)) (by omega) (k + p) (by omega) (by omega)
  exact h1.trans ((hfmY k (by omega)).trans h2.symm)

private theorem rect_fullMatchCross_range {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q} {delta : Int}
    (hd_lt : dstar < mX) (hmY : dstar ≤ mY)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hd_lt⟩)
    (hfc : FullMatchCross X Y delta) :
    delta ≤ -((mY - dstar : Nat) : Int) ∨ (dstar : Int) + 1 ≤ delta := by
  apply Classical.byContradiction
  intro hno
  let y : Nat := ((dstar : Int) - delta).toNat
  have hy : y < mY := by dsimp [y]; omega
  have heq := hfc.2 dstar hd_lt y hy (by dsimp [y]; omega)
  have hst : X ⟨dstar, hd_lt⟩ = .star := (hstar (.inl ⟨dstar, hd_lt⟩)).mpr rfl
  rw [hst] at heq
  cases (hstar (.inr ⟨y, hy⟩)).mp heq.symm

/-- Structural invariant for State 2 (`S = {X[d*]}`, `mX - d* - 1 ≤ mY < mX`). -/
private structure ShortYInv {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 2 ≤ mX
  hmY_lo : mX - dstar - 1 ≤ mY
  hmY_lt : mY < mX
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

private theorem shortY_short_pV_at_most_three {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hmY_lo : mX - dstar - 1 ≤ mY) (hmY_lt : mY < mX)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hpV_pos : 1 ≤ pV) (hpV_le : pV ≤ dstar)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  let L := mX - dstar - 1
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hnotst : X ⟨dstar - pV, by omega⟩ ≠ .star := fun hst => by
    have := (hstar_X ⟨dstar - pV, by omega⟩).mp hst; dsimp at this; omega
  have hnotqm : X ⟨dstar - pV, by omega⟩ ≠ .qmark := hnq (.inl ⟨dstar - pV, by omega⟩)
  cases hXP : X ⟨dstar - pV, by omega⟩ with
  | star => exact absurd hXP hnotst
  | qmark => exact absurd hXP hnotqm
  | col cP =>
    have hminX : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u := fun u hu => by
      rw [(hstar u).mp hu]; dsimp [vslotDist2, slotDist]; omega
    let P₀ (c : Fin q) : Prop := c = cP
    let P₁ (c : Fin q) : Prop := ∃ delta : Int, 1 ≤ delta ∧ delta ≤ (dstar : Int) ∧ BlocksCross X Y c delta
    let P₂ (c : Fin q) : Prop := ∃ r : Nat, L - dstar ≤ r ∧ r ≤ mY - 1 - dstar ∧ BlocksCross X Y c (-(r : Int))
    have h0_le1 : ∀ a b, P₀ a → P₀ b → a = b := fun _ _ ha hb => ha.trans hb.symm
    have h1_le1 : ∀ a b, P₁ a → P₁ b → a = b := by
      rintro ca cb ⟨da, ha1, ha2, hba⟩ ⟨db, hb1, hb2', hbb⟩
      exact pseudoXYPos_at_most_one
        (pseudoXYPos_of_cross_pos hmX hmY_lo hstar huvz ha1 ha2 hba)
        (pseudoXYPos_of_cross_pos hmX hmY_lo hstar huvz hb1 hb2' hbb)
    have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
      fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by omega) hminX ha hb hc (by dsimp [L]; omega)
    have hclass : ∀ {c : Fin q}, Blocks2 X Y c → P₀ c ∨ P₁ c ∨ P₂ c := by
      intro c hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · have hinfo := single_star_short_pV_blocks1_eq (by omega) hstar_X hpV_pos hpV_le hV hmin_V hbX
        exact Or.inl (sym_col_inj_oc (hinfo.2.2.1.symm.trans hXP))
      · exact absurd hbY (rect_no_yy (by omega) hstar)
      · rcases rect_cross_range (by omega) (by omega) hstar hbC with ⟨hlo, hhi⟩
        by_cases hpos : 1 ≤ delta
        · exact Or.inr (Or.inl ⟨delta, hpos, hhi, hbC⟩)
        · let r := (-delta).toNat
          have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
          have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
          by_cases hrl : dstar + r < L
          · have hbX := blocks1_X_of_cross_nonpos_lt_L (by omega) hmY_lo hstar huvz
              (by dsimp [L] at *; omega) hbC'
            have hinfo := single_star_short_pV_blocks1_eq (by omega) hstar_X hpV_pos hpV_le hV hmin_V hbX
            exact Or.inl (sym_col_inj_oc (hinfo.2.2.1.symm.trans hXP))
          · exact Or.inr (Or.inr ⟨r, by dsimp [L] at *; omega, by dsimp [r] at *; omega, hbC'⟩)
    rcases pigeonhole_four_1_1_2 h01 h02 h03 h12 h13 h23 h0_le1 h1_le1 h2_le2
        (hclass hb0) (hclass hb1) (hclass hb2) (hclass hb3) with
      ⟨c_xy, ca, cb, hxa, hxb, hab, ⟨d_xy, h1d, h2d, hbXY⟩, ⟨ra, hra1, hra2, hba⟩, ⟨rb, hrb1, hrb2, hbb⟩⟩
    have hpXY := pseudoXYPos_of_cross_pos hmX hmY_lo hstar huvz h1d h2d hbXY
    have hne : ra ≠ rb := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
    rcases Nat.lt_trichotomy ra rb with hlt | heq | hgt
    · have hpair := closeXPair_of_cross_XY (by omega) hmY_lo hstar huvz hlt hrb2
        (by dsimp [L] at *; omega) hba hbb
      rcases pseudoXYPos_closeXPair_contra hpXY hpair with h | h <;> contradiction
    · exact absurd heq hne
    · have hpair := closeXPair_of_cross_XY (by omega) hmY_lo hstar huvz hgt hra2
        (by dsimp [L] at *; omega) hbb hba
      rcases pseudoXYPos_closeXPair_contra hpXY hpair with h | h
      · exact hxa h
      · exact hab h.symm

private inductive ShortYNoMidSplit {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : Prop
  | mk (ca cb cc cd : Fin q) (s₁ s₂ r₁ r₂ : Nat)
      (hab : ca ≠ cb) (hac : ca ≠ cc) (had : ca ≠ cd)
      (hbc : cb ≠ cc) (hbd : cb ≠ cd) (hcd : cc ≠ cd)
      (hs1_d : dstar + 1 ≤ s₁) (hs1_lo : (mX - dstar - 1) - dstar ≤ s₁) (hs1_hi : s₁ ≤ mX - dstar - 1)
      (hbs1 : Blocks1 X ca s₁)
      (hs2_d : dstar + 1 ≤ s₂) (hs2_lo : (mX - dstar - 1) - dstar ≤ s₂) (hs2_hi : s₂ ≤ mX - dstar - 1)
      (hbs2 : Blocks1 X cb s₂)
      (hr1_lo : (mX - dstar - 1) - dstar ≤ r₁) (hr1_hi : r₁ ≤ mY - 1 - dstar)
      (hbr1 : BlocksCross X Y cc (-(r₁ : Int)))
      (hr2_lo : (mX - dstar - 1) - dstar ≤ r₂) (hr2_hi : r₂ ≤ mY - 1 - dstar)
      (hbr2 : BlocksCross X Y cd (-(r₂ : Int))) : ShortYNoMidSplit X Y dstar

private theorem shortY_no_mid_classify {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hmY_lo : mX - dstar - 1 ≤ mY) (hmY_lt : mY < mX)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hno_short : ∀ p, 1 ≤ p → p ≤ dstar → ¬ FullMatch1 (rectV X dstar (by omega)) p)
    (hno_mid : ∀ p, 1 ≤ p → p ≤ (mX - dstar - 1) - dstar - 1 → ¬ FullMatch1 (rectV X dstar (by omega)) p)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    ShortYNoMidSplit X Y dstar := by
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  let P₁ (c : Fin q) : Prop :=
    ∃ s : Nat, dstar + 1 ≤ s ∧ (mX - dstar - 1) - dstar ≤ s ∧ s ≤ mX - dstar - 1 ∧ Blocks1 X c s
  let P₂ (c : Fin q) : Prop :=
    ∃ r : Nat, (mX - dstar - 1) - dstar ≤ r ∧ r ≤ mY - 1 - dstar ∧ BlocksCross X Y c (-(r : Int))
  have hminXV : ∀ u : VSlot mX (mX - dstar - 1),
      pairAt X (rectV X dstar (by omega)) u = .star → dstar ≤ vslotDist2 mX (mX - dstar - 1) u := by
    intro u hu
    cases u with
    | inl i =>
      have hi : i.val = dstar := (hstar_X i).mp hu
      dsimp [vslotDist2, slotDist]; omega
    | inr y =>
      have hst := (hstar_X ⟨dstar + 1 + y.val, by omega⟩).mp hu
      dsimp at hst; omega
  have hminXY : ∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u := fun u hu => by
    rw [(hstar u).mp hu]; dsimp [vslotDist2, slotDist]; omega
  have h1_le2 : ∀ a b c, P₁ a → P₁ b → P₁ c → a = b ∨ a = c ∨ b = c := by
    rintro ca cb cc ⟨sa, hsa_d, hsa1, hsa2, hba⟩ ⟨sb, hsb_d, hsb1, hsb2, hbb⟩ ⟨sc, hsc_d, hsc1, hsc2, hbc⟩
    exact @cross_neg_window_at_most_two mX (mX - dstar - 1) q dstar
      ((mX - dstar - 1) - dstar - 1 - dstar) ((mX - dstar - 1) - dstar - 1)
      X (rectV X dstar (by omega)) (by omega) hminXV ca cb cc
      ⟨sa - dstar - 1, by omega, by omega,
        blocksCross_XV_of_blocks1_oc (by omega) hstar_X hsa_d (by omega) hba⟩
      ⟨sb - dstar - 1, by omega, by omega,
        blocksCross_XV_of_blocks1_oc (by omega) hstar_X hsb_d (by omega) hbb⟩
      ⟨sc - dstar - 1, by omega, by omega,
        blocksCross_XV_of_blocks1_oc (by omega) hstar_X hsc_d (by omega) hbc⟩
      (by omega)
  have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
    fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by omega) hminXY ha hb hc (by omega)
  have hclass : ∀ {c : Fin q}, Blocks2 X Y c → P₁ c ∨ P₂ c := by
    intro c hb
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, hVs, _, _⟩
      have hs_ge_d : dstar + 1 ≤ s := Classical.byContradiction fun hlt =>
        hno_short s hbX.1 (by omega) hVs
      have hs_ge_mid : (mX - dstar - 1) - dstar ≤ s := Classical.byContradiction fun hlt =>
        hno_mid s hbX.1 (by omega) hVs
      exact Or.inl ⟨s, hs_ge_d, hs_ge_mid, by omega, hbX⟩
    · exact absurd hbY (rect_no_yy (by omega) hstar)
    · rcases rect_cross_range (by omega) (by omega) hstar hbC with ⟨hlo, hhi⟩
      by_cases hpos : 1 ≤ delta
      · exfalso
        let hp := pseudoXYPos_of_cross_pos hmX hmY_lo hstar huvz hpos hhi hbC
        have hV' : FullMatch1 (rectV X dstar (by omega)) (dstar + 1 - delta.toNat) := fun k hk => by
          have hk' : k + (dstar + 1 - delta.toNat) < mX - dstar - 1 := hk
          have h := hp.hVfm k hk'
          dsimp [rectV]
          have hidx : (⟨dstar + 1 + (k + (dstar + 1 - delta.toNat)), by omega⟩ : Fin mX) =
              ⟨dstar + 1 + k + (dstar + 1 - delta.toNat), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact h
        exact hno_short _ hp.hq1_1 hp.hq1_d hV'
      · let r := (-delta).toNat
        have hr_eq : -(r : Int) = delta := by dsimp only [r]; omega
        have hr_le_my : r ≤ mY - 1 - dstar := by dsimp only [r]; omega
        have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
        by_cases hrl : dstar + r < mX - dstar - 1
        · have hbX := blocks1_X_of_cross_nonpos_lt_L (by omega) hmY_lo hstar huvz
            (by omega) hbC'
          rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, hVs, _, _⟩
          have hs_ge_mid : (mX - dstar - 1) - dstar ≤ dstar + 1 + r := Classical.byContradiction fun hlt =>
            hno_mid (dstar + 1 + r) (by omega) (by omega) hVs
          exact Or.inl ⟨dstar + 1 + r, by omega, hs_ge_mid, by omega, hbX⟩
        · exact Or.inr ⟨r, by omega, hr_le_my, hbC'⟩
  rcases pigeonhole_four_2_2 h01 h02 h03 h12 h13 h23 h1_le2 h2_le2
      (hclass hb0) (hclass hb1) (hclass hb2) (hclass hb3) with
    ⟨ca, cb, cc, cd, hab, hac, had, hbc, hbd, hcd, ⟨s₁, hs1_d, hs1_lo, hs1_hi, hbs1⟩, ⟨s₂, hs2_d, hs2_lo, hs2_hi, hbs2⟩,
      ⟨r₁, hr1_lo, hr1_hi, hbr1⟩, ⟨r₂, hr2_lo, hr2_hi, hbr2⟩⟩
  exact ⟨ca, cb, cc, cd, s₁, s₂, r₁, r₂, hab, hac, had, hbc, hbd, hcd,
    hs1_d, hs1_lo, hs1_hi, hbs1, hs2_d, hs2_lo, hs2_hi, hbs2, hr1_lo, hr1_hi, hbr1, hr2_lo, hr2_hi, hbr2⟩

private theorem shortY_no_mid_at_most_three {mX mY q dstar : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hmY_lo : mX - dstar - 1 ≤ mY) (hmY_lt : mY < mX)
    (hstar : ∀ u : VSlot mX mY, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hno_short : ∀ p, 1 ≤ p → p ≤ dstar → ¬ FullMatch1 (rectV X dstar (by omega)) p)
    (hno_mid : ∀ p, 1 ≤ p → p ≤ (mX - dstar - 1) - dstar - 1 → ¬ FullMatch1 (rectV X dstar (by omega)) p)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  rcases shortY_no_mid_classify hd1 hmX hmY_lo hmY_lt hstar huvz hno_short hno_mid
      h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3 with
    ⟨ca, cb, cc, cd, s₁, s₂, r₁, r₂, hab, hac, had, hbc, hbd, hcd,
      hs1_d, hs1_lo, hs1_hi, hbs1, hs2_d, hs2_lo, hs2_hi, hbs2, hr1_lo, hr1_hi, hbr1, hr2_lo, hr2_hi, hbr2⟩
  clear h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3 hno_short hno_mid
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hnes : s₁ ≠ s₂ := fun h => hab (blocks1_same_shift_eq_col hbs1 (h ▸ hbs2))
  have hner : r₁ ≠ r₂ := fun h => hcd (blocksCross_same_eq_col hbr1 (h ▸ hbr2))
  have hm2 : 2 * dstar + 2 ≤ mX := by omega
  have hp : ∃ t, CloseXPair X dstar t ca cb ∨ CloseXPair X dstar t cb ca := by
    rcases Nat.lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · have hs2_m : s₂ ≤ mX - 1 - dstar := by omega
      have hdiff : s₂ - s₁ ≤ dstar := by omega
      exact ⟨s₂ - s₁, Or.inl (closeXPair_of_blocks1 hm2 hstar_X hs1_d hlt hs2_m hdiff hbs1 hbs2)⟩
    · exact absurd heq hnes
    · have hs1_m : s₁ ≤ mX - 1 - dstar := by omega
      have hdiff : s₁ - s₂ ≤ dstar := by omega
      exact ⟨s₁ - s₂, Or.inr (closeXPair_of_blocks1 hm2 hstar_X hs2_d hgt hs1_m hdiff hbs2 hbs1)⟩
  have ht : ∃ t, CloseXPair X dstar t cc cd ∨ CloseXPair X dstar t cd cc := by
    rcases Nat.lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · have hdiff : r₂ - r₁ ≤ dstar := by omega
      exact ⟨r₂ - r₁, Or.inl (closeXPair_of_cross_XY hm2 hmY_lo hstar huvz hlt hr2_hi hdiff hbr1 hbr2)⟩
    · exact absurd heq hner
    · have hdiff : r₁ - r₂ ≤ dstar := by omega
      exact ⟨r₁ - r₂, Or.inr (closeXPair_of_cross_XY hm2 hmY_lo hstar huvz hgt hr1_hi hdiff hbr2 hbr1)⟩
  rcases hp with ⟨p, hp' | hp'⟩ <;> rcases ht with ⟨t, ht' | ht'⟩ <;>
    rcases two_closeXPair_contra hp' ht' with h | h | h <;> contradiction

private def contractY_rect {mY q : Nat} (Y : PWord mY q) (L pV : Nat) : PWord (mY - pV) q :=
  fun j => if j.val < L - pV then Y ⟨j.val, by omega⟩ else Y ⟨j.val + pV, by omega⟩

private def inDom_rect (mX mY dstar pV : Nat) : VSlot mX mY → Prop
  | .inl i => i.val < mX - pV ∨ dstar + 1 + pV ≤ i.val
  | .inr j => j.val < mX - dstar - 1 - pV ∨ pV ≤ j.val

private def proj_rect (mX mY dstar pV : Nat) (hpm : pV < mX) (hpmY : pV < mY)
    (hmY_lo : mX - dstar - 1 ≤ mY) :
    VSlot mX mY → VSlot (mX - pV) (mY - pV)
  | .inl i => .inl ⟨if i.val < mX - pV then i.val else i.val - pV, by
      split
      · assumption
      · have := i.isLt; omega⟩
  | .inr j => .inr ⟨if j.val < mX - dstar - 1 - pV then j.val else j.val - pV, by
      split
      · omega
      · have := j.isLt; omega⟩

private theorem pairAt_proj_rect {mX mY q dstar pV : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (_hpV_pos : 0 < pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    {u : VSlot mX mY} (hu : inDom_rect mX mY dstar pV u) :
    pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
      (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo u) = pairAt X Y u := by
  let L := mX - dstar - 1
  cases u with
  | inl i =>
    dsimp [proj_rect, pairAt, contractX_ss]
    by_cases hi : i.val < mX - pV
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      dsimp [inDom_rect] at hu
      have hi_ge : dstar + 1 + pV ≤ i.val := by rcases hu with h | h; exact absurd h hi; exact h
      have hv := hV (i.val - pV - dstar - 1) (by omega)
      dsimp [rectV] at hv
      have hidx1 : (⟨dstar + 1 + (i.val - pV - dstar - 1), by omega⟩ : Fin mX) =
          ⟨i.val - pV, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (i.val - pV - dstar - 1 + pV), by omega⟩ : Fin mX) = i :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2] at hv
      exact hv
  | inr j =>
    dsimp [proj_rect, pairAt, contractY_rect]
    by_cases hj : j.val < mX - dstar - 1 - pV
    · simp only [hj, ↓reduceIte]
    · dsimp [inDom_rect] at hu
      have hj_pV : pV ≤ j.val := by rcases hu with h | h; exact absurd h hj; exact h
      by_cases hjL : j.val < mX - dstar - 1
      · have hsub_lt : j.val - pV < mX - dstar - 1 - pV := by omega
        simp only [hj, ↓reduceIte, hsub_lt]
        have hv := hV (j.val - pV) (by omega)
        dsimp [rectV] at hv
        have h1 := huvz.2 (dstar + 1 + (j.val - pV)) (by omega) (j.val - pV) (by omega) (by omega)
        have h2 := huvz.2 (dstar + 1 + (j.val - pV + pV)) (by omega) (j.val) (by omega) (by omega)
        exact h1.symm.trans (hv.trans h2)
      · have hsub_ge : ¬ j.val - pV < mX - dstar - 1 - pV := by omega
        simp only [hj, ↓reduceIte, hsub_ge]
        have hidx : (⟨j.val - pV + pV, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
        rw [hidx]

private theorem contract_rect_basic {mX mY q dstar pV : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (_hpV_pos : 0 < pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1) :
    let mX' := mX - pV
    let mY' := mY - pV
    let L := mX - dstar - 1
    let X' := contractX_ss X pV
    let Y' := contractY_rect Y L pV
    2 * dstar + 2 ≤ mX' ∧ mX' - dstar - 1 ≤ mY' ∧ mY' < mX' ∧
    (∀ u : VSlot mX' mY', pairAt X' Y' u = .star ↔ u = .inl ⟨dstar, by omega⟩) ∧
    (∀ u : VSlot mX' mY', pairAt X' Y' u ≠ .qmark) ∧
    FullMatchCross X' Y' ((dstar : Int) + 1) := by
  have hmY_lo := hinv.hmY_lo; have hmY_lt := hinv.hmY_lt; have hd1 := hinv.hd1
  dsimp
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro u
    cases u with
    | inl i =>
      change X ⟨i.val, by omega⟩ = .star ↔ Sum.inl i = Sum.inl ⟨dstar, by omega⟩
      constructor
      · intro hst
        have hu := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨i.val, by omega⟩)).mp hst))
        dsimp at hu
        exact congrArg Sum.inl (Fin.ext hu)
      · intro heq
        have hu : i.val = dstar := congrArg Fin.val (Sum.inl.inj heq)
        have hidx : (⟨i.val, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ := Fin.ext hu
        rw [hidx]; exact (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    | inr j =>
      change contractY_rect Y (mX - dstar - 1) pV j = .star ↔
        (Sum.inr j : VSlot (mX - pV) (mY - pV)) = Sum.inl ⟨dstar, by omega⟩
      constructor
      · intro hst
        dsimp [contractY_rect] at hst
        split at hst
        · cases (hinv.hstar (.inr ⟨j.val, by omega⟩)).mp hst
        · cases (hinv.hstar (.inr ⟨j.val + pV, by omega⟩)).mp hst
      · intro h; cases h
  · intro u
    cases u with
    | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
    | inr j =>
      change contractY_rect Y (mX - dstar - 1) pV j ≠ .qmark
      dsimp [contractY_rect]
      split
      · exact hinv.hnq (.inr ⟨j.val, by omega⟩)
      · exact hinv.hnq (.inr ⟨j.val + pV, by omega⟩)
  · constructor
    · intro _; omega
    · intro x hx y hy hrel
      change X ⟨x, by omega⟩ = contractY_rect Y (mX - dstar - 1) pV ⟨y, hy⟩
      dsimp [contractY_rect]
      have hyL' : y < (mX - dstar - 1) - pV := by omega
      simp only [hyL', ↓reduceIte]
      exact hinv.huvz.2 x (by omega) y (by omega) hrel

private def rectProjY (mX dstar pV k : Nat) : Nat :=
  if k < mX - dstar - 1 - pV then k else k - pV

private theorem rectProjY_lt_L' {mX dstar pV k : Nat}
    (hk : k < mX - dstar - 1) (hdom : k < mX - dstar - 1 - pV ∨ pV ≤ k) :
    rectProjY mX dstar pV k < mX - dstar - 1 - pV := by
  dsimp only [rectProjY]
  split
  · assumption
  · rcases hdom with h | h
    · contradiction
    · omega

private theorem rectProjY_lt_mY {mX mY dstar pV k : Nat}
    (hmY_lo : mX - dstar - 1 ≤ mY) (_hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (_hmX3 : 2 * dstar + 3 ≤ mX)
    (hk : k < mX - dstar - 1) (hdom : k < mX - dstar - 1 - pV ∨ pV ≤ k) :
    rectProjY mX dstar pV k < mY - pV := by
  have h1 := rectProjY_lt_L' hk hdom
  omega

private theorem contract_rect_V_cross_bridge {mX mY q dstar pV q0 k₁ k₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (_hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (hq0_pos : 0 < q0) (hq0_lt : q0 < mX - dstar - 1)
    (hVq : FullMatch1 (rectV X dstar (by omega)) q0)
    (hk1 : k₁ < mX - dstar - 1) (hk2 : k₂ < mX - dstar - 1) (hk_eq : k₁ + q0 = k₂)
    (h1 : k₁ < mX - dstar - 1 - pV ∨ pV ≤ k₁)
    (h2 : k₂ < mX - dstar - 1 - pV ∨ pV ≤ k₂) :
    rectProjY mX dstar pV k₁ = rectProjY mX dstar pV k₂ ∨
    ∃ delta : Int, FullMatchCross (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) delta ∧
      ((dstar + 1 + rectProjY mX dstar pV k₂ : Nat) : Int) -
        ((rectProjY mX dstar pV k₁ : Nat) : Int) = delta := by
  have hmY_lo := hinv.hmY_lo
  dsimp only [rectProjY]
  by_cases hk1_lt : k₁ < mX - dstar - 1 - pV <;> by_cases hk2_lt : k₂ < mX - dstar - 1 - pV
  · right
    refine ⟨(dstar : Int) + 1 + (q0 : Int), ⟨fun _ => by omega, fun x hx y hy hrel => ?_⟩, ?_⟩
    · change X ⟨x, by omega⟩ = contractY_rect Y (mX - dstar - 1) pV ⟨y, hy⟩
      dsimp [contractY_rect]
      have hyL' : y < (mX - dstar - 1) - pV := by omega
      simp only [hyL', ↓reduceIte]
      have heq2 := hVq y (by omega)
      have heq3 := hinv.huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
      dsimp [rectV] at heq2
      have hidx2 : (⟨dstar + 1 + (y + q0), by omega⟩ : Fin mX) = ⟨x, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx2] at heq2
      exact heq2.symm.trans heq3
    · simp only [hk1_lt, hk2_lt, ↓reduceIte]; omega
  · have hk2_ge : pV ≤ k₂ := by rcases h2 with h | h; exact absurd h hk2_lt; exact h
    by_cases hq_eq : q0 = pV
    · left; simp only [hk1_lt, hk2_lt, ↓reduceIte]; omega
    · right
      have hp_ge : pV ≤ q0 := hmin_V q0 hq0_pos hq0_lt hVq
      refine ⟨(dstar : Int) + 1 + ((q0 - pV : Nat) : Int), ⟨fun _ => by omega, fun x hx y hy hrel => ?_⟩, ?_⟩
      · change X ⟨x, by omega⟩ = contractY_rect Y (mX - dstar - 1) pV ⟨y, hy⟩
        dsimp [contractY_rect]
        have hyL' : y < (mX - dstar - 1) - pV := by omega
        simp only [hyL', ↓reduceIte]
        have h1' := hV (y + (q0 - pV)) (by omega)
        have h2' := hVq y (by omega)
        have h3' := hinv.huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
        dsimp [rectV] at h1' h2'
        have hidx1 : (⟨dstar + 1 + (y + (q0 - pV) + pV), by omega⟩ : Fin mX) =
            ⟨dstar + 1 + (y + q0), by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx3 : (⟨dstar + 1 + (y + (q0 - pV)), by omega⟩ : Fin mX) = ⟨x, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at h1'; rw [hidx3] at h1'
        exact h1'.trans (h2'.symm.trans h3')
      · simp only [hk1_lt, hk2_lt, ↓reduceIte]; omega
  · exfalso; omega
  · have hk1_ge : pV ≤ k₁ := by rcases h1 with h | h; exact absurd h hk1_lt; exact h
    have hk2_ge : pV ≤ k₂ := by rcases h2 with h | h; exact absurd h hk2_lt; exact h
    right
    refine ⟨(dstar : Int) + 1 + (q0 : Int), ⟨fun _ => by omega, fun x hx y hy hrel => ?_⟩, ?_⟩
    · change X ⟨x, by omega⟩ = contractY_rect Y (mX - dstar - 1) pV ⟨y, hy⟩
      dsimp [contractY_rect]
      have hyL' : y < (mX - dstar - 1) - pV := by omega
      simp only [hyL', ↓reduceIte]
      have heq1 := hV y (by omega)
      have heq2 := hVq (y + pV) (by omega)
      have heq3 := hinv.huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
      have hV_x := hV (y + q0) (by omega)
      dsimp [rectV] at heq1 heq2 hV_x
      have hi1 : (⟨dstar + 1 + (y + q0), by omega⟩ : Fin mX) = ⟨x, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hi2 : (⟨dstar + 1 + (y + q0 + pV), by omega⟩ : Fin mX) =
          ⟨dstar + 1 + (y + pV + q0), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi1, hi2] at hV_x
      exact hV_x.trans (heq2.symm.trans (heq1.symm.trans heq3))
    · simp only [hk1_lt, hk2_lt, ↓reduceIte]; omega

private theorem contract_rect_V_step_any {mX mY q dstar pV q0 k₁ k₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (hnq' : ∀ u : VSlot (mX - pV) (mY - pV),
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u ≠ .qmark)
    (huvz' : FullMatchCross (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hq0_pos : 0 < q0) (hq0_lt : q0 < mX - dstar - 1)
    (hVq : FullMatch1 (rectV X dstar (by omega)) q0)
    (hk1 : k₁ < mX - dstar - 1) (hk2 : k₂ < mX - dstar - 1) (hk_eq : k₁ + q0 = k₂)
    (h1 : k₁ < mX - dstar - 1 - pV ∨ pV ≤ k₁)
    (h2 : k₂ < mX - dstar - 1 - pV ∨ pV ≤ k₂) :
    (Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
        (.inr ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩) →
     Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
        (.inr ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩)) ∧
    (Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
        (.inr ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩) →
     Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
        (.inr ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩)) := by
  have hy2_lt : rectProjY mX dstar pV k₂ < mX - dstar - 1 - pV := rectProjY_lt_L' hk2 h2
  have hy2_x : dstar + 1 + rectProjY mX dstar pV k₂ < mX - pV := by omega
  rcases contract_rect_V_cross_bridge hinv hmX3 hpV_pos hpV_le hV hmin_V hq0_pos hq0_lt
      hVq hk1 hk2 hk_eq h1 h2 with heq | ⟨delta, hfc, hd⟩
  · have hfin : (⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩ : Fin (mY - pV)) =
        ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩ := Fin.ext heq
    exact ⟨fun hr => hfin ▸ hr, fun hr => hfin.symm ▸ hr⟩
  · constructor
    · intro hr1
      have hrX := Reach2.step _ _ hr1 (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩,
         delta, hfc, by dsimp only; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq' _)
      exact Reach2.step _ _ hrX (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩,
         (dstar : Int) + 1, huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq' _)
    · intro hr2
      have hrX := Reach2.step _ _ hr2 (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩,
         (dstar : Int) + 1, huvz', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq' _)
      exact Reach2.step _ _ hrX (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩,
         delta, hfc, by dsimp only; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq' _)

private theorem contract_rect_gap_edge_shell {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_ge : dstar + 1 ≤ pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → FullMatch1 X p → mX - dstar ≤ p)
    {a b : VSlot mX mY}
    (ha_in : ¬ inDom_rect mX mY dstar pV a) (hb_in : inDom_rect mX mY dstar pV b)
    (hedge : FullMatchEdge X Y a b) :
    vslotDist2 mX mY b ≤ dstar := by
  have hmY_lo := hinv.hmY_lo; have hmY_lt := hinv.hmY_lt; have hd1 := hinv.hd1
  have hVq_of_fc : ∀ {delta : Int}, (dstar : Int) + 2 ≤ delta → FullMatchCross X Y delta →
      FullMatch1 (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := by
    intro delta hd_ge hfc k hk
    dsimp [rectV]
    have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have h2 := hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat))
      (by omega) k (by omega) (by omega)
    exact h1.trans h2.symm
  rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨ia, ja, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hp_ge := hno_xx hp0 (by omega) hfmX
    dsimp [inDom_rect] at ha_in; exfalso; omega
  · have hp_ge := hno_xx hp0 (by omega) hfmX
    dsimp [vslotDist2, slotDist]; omega
  · dsimp [inDom_rect] at ha_in hb_in
    have hp_ge : pV ≤ p := by
      by_cases hpL : p < mX - dstar - 1
      · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
      · omega
    by_cases hj2_L : j₂.val < mX - dstar - 1
    · exfalso; omega
    · dsimp [vslotDist2, slotDist]; omega
  · dsimp [inDom_rect] at ha_in hb_in
    have hp_ge : pV ≤ p := by
      by_cases hpL : p < mX - dstar - 1
      · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
      · omega
    exfalso; omega
  · rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
    · dsimp [vslotDist2, slotDist]; dsimp [inDom_rect] at ha_in; omega
    · by_cases hd_eq : delta = (dstar : Int) + 1
      · dsimp [inDom_rect] at ha_in hb_in; exfalso; omega
      · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
        have hq_ge := hmin_V _ (by omega) (by omega) (hVq_of_fc hd_ge hfc)
        dsimp [inDom_rect] at ha_in hb_in; exfalso; omega
  · rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
    · dsimp [inDom_rect] at ha_in; exfalso; omega
    · by_cases hd_eq : delta = (dstar : Int) + 1
      · dsimp [inDom_rect] at ha_in hb_in; exfalso; omega
      · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
        have hq_ge := hmin_V _ (by omega) (by omega) (hVq_of_fc hd_ge hfc)
        dsimp [inDom_rect] at ha_in; exfalso; omega

private theorem contract_rect_reach_proj {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (hnq' : ∀ u : VSlot (mX - pV) (mY - pV),
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u ≠ .qmark)
    (huvz' : FullMatchCross (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → FullMatch1 X p → mX - dstar ≤ p)
    {u : VSlot mX mY} (hu : inDom_rect mX mY dstar pV u) (hr : Reach2 X Y dstar u) :
    Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
      (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo u) := by
  have hmY_lo := hinv.hmY_lo; have hmY_lt := hinv.hmY_lt; have hd1 := hinv.hd1
  have hpair_eq : ∀ {w : VSlot mX mY}, inDom_rect mX mY dstar pV w →
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
        (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) = pairAt X Y w :=
    fun hw => pairAt_proj_rect hmX3 hmY_lo hinv.huvz hV hpV_pos hpV_le hw
  have hshell_proj : ∀ {w : VSlot mX mY}, vslotDist2 mX mY w ≤ dstar →
      inDom_rect mX mY dstar pV w ∧
      vslotDist2 (mX - pV) (mY - pV) (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) ≤ dstar := by
    intro w hle
    cases w with
    | inl i =>
      have hi : i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val := by
        dsimp [vslotDist2, slotDist] at hle
        rw [Nat.min_def] at hle; split at hle <;> omega
      rcases hi with h | h
      · have hlt : i.val < mX - pV := by omega
        refine ⟨Or.inl hlt, ?_⟩
        dsimp [proj_rect, vslotDist2, slotDist]; simp only [hlt, ↓reduceIte]; omega
      · have hnot : ¬ (i.val < mX - pV) := by omega
        refine ⟨Or.inr (by omega), ?_⟩
        dsimp [proj_rect, vslotDist2, slotDist]; simp only [hnot, ↓reduceIte]; omega
    | inr j =>
      have hj : j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val := by
        dsimp [vslotDist2, slotDist] at hle
        rw [Nat.min_def] at hle; split at hle <;> omega
      rcases hj with h | h
      · have hlt : j.val < mX - dstar - 1 - pV := by omega
        refine ⟨Or.inl hlt, ?_⟩
        dsimp [proj_rect, vslotDist2, slotDist]; simp only [hlt, ↓reduceIte]; omega
      · have hj_ge : pV ≤ j.val := by omega
        have hj_not : ¬ j.val < mX - dstar - 1 - pV := by omega
        refine ⟨Or.inr hj_ge, ?_⟩
        dsimp [proj_rect, vslotDist2, slotDist]; simp only [hj_not, ↓reduceIte]; omega
  have hXY_in_reach : ∀ {k : Nat}, k < mX - dstar - 1 - pV → (hk2 : k < mY - pV) → (hk3 : dstar + 1 + k < mX - pV) →
      Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar (.inl ⟨dstar + 1 + k, hk3⟩) ↔
      Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar (.inr ⟨k, hk2⟩) := by
    intro k hk1 hk2 hk3
    constructor
    · intro hrx
      exact Reach2.step _ _ hrx (Or.inr (Or.inr ⟨⟨dstar + 1 + k, hk3⟩, ⟨k, hk2⟩, (dstar : Int) + 1,
        huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq' _)
    · intro hry
      exact Reach2.step _ _ hry (Or.inr (Or.inr ⟨⟨dstar + 1 + k, hk3⟩, ⟨k, hk2⟩, (dstar : Int) + 1,
        huvz', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq' _)
  have hVq_of_fc : ∀ {delta : Int}, (dstar : Int) + 2 ≤ delta → FullMatchCross X Y delta →
      FullMatch1 (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := by
    intro delta hd_ge hfc k hk
    dsimp [rectV]
    have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have h2 := hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat)) (by omega) k (by omega) (by omega)
    exact h1.trans h2.symm
  induction hr with
  | shell w hnq_w hdis =>
    exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_w) (hshell_proj hdis).2
  | @step a b hra he hnq_b ih =>
    by_cases ha_in : inDom_rect mX mY dstar pV a
    · have hr_a := ih ha_in
      rcases he with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
          ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · subst h1; subst h2
        have hp_ge := hno_xx hp0 (by omega) hfmX
        exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
          (hshell_proj (w := .inl i₂) (by dsimp [vslotDist2, slotDist]; omega)).2
      · subst h1; subst h2
        have hp_ge := hno_xx hp0 (by omega) hfmX
        exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
          (hshell_proj (w := .inl i₁) (by dsimp [vslotDist2, slotDist]; omega)).2
      · subst h1; subst h2
        have hp_ge_pV : pV ≤ p := by
          by_cases hpL : p < mX - dstar - 1
          · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
          · omega
        by_cases hj2_L : j₂.val < mX - dstar - 1
        · exact (contract_rect_V_step_any hinv hmX3 hpV_pos hpV_le hV hmin_V hnq' huvz' hp0 (by omega)
            (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
            (by omega) hj2_L hj.symm ha_in hu).1 hr_a
        · exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
            (hshell_proj (w := .inr j₂) (by dsimp [vslotDist2, slotDist]; omega)).2
      · subst h1; subst h2
        have hp_ge_pV : pV ≤ p := by
          by_cases hpL : p < mX - dstar - 1
          · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
          · omega
        by_cases hj1_L : j₁.val < mX - dstar - 1
        · by_cases hj2_L : j₂.val < mX - dstar - 1
          · exact (contract_rect_V_step_any hinv hmX3 hpV_pos hpV_le hV hmin_V hnq' huvz' hp0 (by omega)
              (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
              (by omega) hj2_L hj.symm hu ha_in).2 hr_a
          · by_cases hpeq : p = pV
            · subst p
              have hY'_pV : FullMatch1 (contractY_rect Y (mX - dstar - 1) pV) pV := fun k hk => by
                dsimp [contractY_rect]
                by_cases hk1 : k < mX - dstar - 1 - pV <;> by_cases hk2 : k + pV < mX - dstar - 1 - pV
                · simp only [hk1, hk2, ↓reduceIte]; exact hfmY k (by omega)
                · simp only [hk1, hk2, ↓reduceIte]
                  exact (hfmY k (by omega)).trans (hfmY (k + pV) (by omega))
                · exfalso; omega
                · simp only [hk1, hk2, ↓reduceIte]; exact hfmY (k + pV) (by omega)
              have hj1_not : ¬ j₁.val < mX - dstar - 1 - pV := by omega
              have hj1_ge : pV ≤ j₁.val := by rcases hu with h | h; exact absurd h hj1_not; exact h
              have hsh : Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
                  (.inr ⟨j₂.val - pV, by omega⟩) :=
                Reach2.shell _ (hnq' _) (by dsimp [vslotDist2, slotDist]; omega)
              have hstep := Reach2.step _ _ hsh (Or.inr (Or.inl ⟨⟨j₁.val - pV, by omega⟩,
                ⟨j₂.val - pV, by omega⟩, pV, hpV_pos, hY'_pV, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq' _)
              dsimp [proj_rect]; simp only [hj1_not, ↓reduceIte]; exact hstep
            · have hp_gt : pV < p := by omega
              by_cases hgap_p : mY - (mX - dstar - 1) ≤ p - pV
              · have hj1_lt' : j₁.val < mX - dstar - 1 - pV := by omega
                have hY'_sub : FullMatch1 (contractY_rect Y (mX - dstar - 1) pV) (p - pV) := fun k hk => by
                  dsimp [contractY_rect]
                  have hk1 : k < mX - dstar - 1 - pV := by omega
                  by_cases hk2 : k + (p - pV) < mX - dstar - 1 - pV
                  · simp only [hk1, hk2, ↓reduceIte]
                    have h1 := hfmY k (by omega)
                    have h2 := hV (k + (p - pV)) (by omega)
                    have he1 := hinv.huvz.2 (dstar + 1 + (k + (p - pV))) (by omega) (k + (p - pV)) (by omega) (by omega)
                    have he2 := hinv.huvz.2 (dstar + 1 + (k + (p - pV) + pV)) (by omega) (k + p) (by omega) (by omega)
                    dsimp [rectV] at h2
                    exact h1.trans (he2.symm.trans (h2.symm.trans he1))
                  · simp only [hk1, hk2, ↓reduceIte]
                    have h1 := hfmY k (by omega)
                    have hidx : (⟨k + p, by omega⟩ : Fin mY) = ⟨k + (p - pV) + pV, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hidx] at h1; exact h1
                have hsh : Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
                    (.inr ⟨j₂.val - pV, by omega⟩) :=
                  Reach2.shell _ (hnq' _) (by dsimp [vslotDist2, slotDist]; omega)
                have hstep := Reach2.step _ _ hsh (Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩,
                  ⟨j₂.val - pV, by omega⟩, p - pV, by omega, hY'_sub, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq' _)
                dsimp [proj_rect]; simp only [hj1_lt', ↓reduceIte]; exact hstep
              · by_cases hj1_lt' : j₁.val < mX - dstar - 1 - pV
                · have hshX : Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
                      (.inl ⟨dstar + 1 + j₁.val, by omega⟩) :=
                    Reach2.shell _ (hnq' _) (by dsimp [vslotDist2, slotDist]; omega)
                  have hrY := (hXY_in_reach hj1_lt' (by omega) (by omega)).mp hshX
                  dsimp [proj_rect]; simp only [hj1_lt', ↓reduceIte]; exact hrY
                · have hj1_ge : pV ≤ j₁.val := by rcases hu with h | h; exact absurd h hj1_lt'; exact h
                  by_cases hsum : (mX - dstar - 1) + 2 ≤ pV + p
                  · have hshY : Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
                        (.inr ⟨j₁.val - pV, by omega⟩) :=
                      Reach2.shell _ (hnq' _) (by dsimp [vslotDist2, slotDist]; omega)
                    dsimp [proj_rect]; simp only [hj1_lt', ↓reduceIte]; exact hshY
                  · exfalso
                    have hp_lt_L : p < mX - dstar - 1 := by omega
                    have hVp := fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY
                    have hgcd_pos : 0 < Nat.gcd pV p := Nat.gcd_pos_of_pos_left p hpV_pos
                    have hgcd := fullMatch1_fine_wilf hV hVp hpV_pos hp0 (by omega)
                    have hle_diff : Nat.gcd pV p ≤ p - pV :=
                      Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right pV p) (Nat.gcd_dvd_left pV p))
                    have hge_pV := hmin_V (Nat.gcd pV p) hgcd_pos (by omega) hgcd
                    omega
        · exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
            (hshell_proj (w := .inr j₁) (by dsimp [vslotDist2, slotDist]; omega)).2
      · subst h1; subst h2
        rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
        · exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
            (hshell_proj (w := .inr ja) (by dsimp [vslotDist2, slotDist]; omega)).2
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · by_cases hja_L : ja.val < mX - dstar - 1
            · have hy_lt' := rectProjY_lt_L' hja_L hu
              have hy_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hja_L hu
              have hia_ja : ia.val = dstar + 1 + ja.val := by omega
              have hja_dom : ja.val < mX - dstar - 1 - pV ∨ pV ≤ ja.val := hu
              have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
                  .inl ⟨dstar + 1 + rectProjY mX dstar pV ja.val, by omega⟩ := by
                dsimp only [proj_rect, rectProjY]; congr 1; apply Fin.ext; dsimp only
                split <;> split <;> omega
              have hidx2 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inr ja) =
                  .inr ⟨rectProjY mX dstar pV ja.val, hy_my⟩ := rfl
              rw [hidx1] at hr_a; rw [hidx2]
              exact (hXY_in_reach hy_lt' hy_my (by omega)).mp hr_a
            · exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
                (hshell_proj (w := .inr ja) (by dsimp [vslotDist2, slotDist]; omega)).2
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            let q0 := (delta - ((dstar : Int) + 1)).toNat
            have hq0_lt : q0 < mX - dstar - 1 := by dsimp [q0]; omega
            have hVq := hVq_of_fc hd_ge hfc
            let ka := ia.val - dstar - 1
            have hka_L : ka < mX - dstar - 1 := by dsimp [ka]; omega
            have hka_dom : ka < mX - dstar - 1 - pV ∨ pV ≤ ka := by
              rcases ha_in with h | h
              · left; dsimp [ka]; omega
              · right; dsimp [ka]; omega
            have hka_lt' := rectProjY_lt_L' hka_L hka_dom
            have hka_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hka_L hka_dom
            have hhr_X : Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
                (.inr ⟨rectProjY mX dstar pV ka, hka_my⟩) := by
              have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
                  .inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩ := by
                dsimp [proj_rect, rectProjY]; congr 1; apply Fin.ext
                split <;> split <;> (dsimp [ka]; omega)
              rw [hidx1] at hr_a
              exact (hXY_in_reach hka_lt' hka_my (by omega)).mp hr_a
            exact (contract_rect_V_step_any hinv hmX3 hpV_pos hpV_le hV hmin_V hnq' huvz'
              (by dsimp [q0]; omega) hq0_lt hVq (by omega) hka_L (by dsimp [ka, q0]; omega) hu hka_dom).2 hhr_X
      · subst h1; subst h2
        rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
        · exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
            (hshell_proj (w := .inl ia) (by dsimp [vslotDist2, slotDist]; omega)).2
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · by_cases hja_L : ja.val < mX - dstar - 1
            · have hy_lt' := rectProjY_lt_L' hja_L ha_in
              have hy_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hja_L ha_in
              have hia_ja : ia.val = dstar + 1 + ja.val := by omega
              have hja_dom : ja.val < mX - dstar - 1 - pV ∨ pV ≤ ja.val := ha_in
              have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
                  .inl ⟨dstar + 1 + rectProjY mX dstar pV ja.val, by omega⟩ := by
                dsimp only [proj_rect, rectProjY]; congr 1; apply Fin.ext; dsimp only
                split <;> split <;> omega
              rw [hidx1]
              exact (hXY_in_reach hy_lt' hy_my (by omega)).mpr hr_a
            · exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
                (hshell_proj (w := .inl ia) (by dsimp [vslotDist2, slotDist]; omega)).2
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            let q0 := (delta - ((dstar : Int) + 1)).toNat
            have hq0_lt : q0 < mX - dstar - 1 := by dsimp [q0]; omega
            have hVq := hVq_of_fc hd_ge hfc
            let ka := ia.val - dstar - 1
            have hka_L : ka < mX - dstar - 1 := by dsimp [ka]; omega
            have hka_dom : ka < mX - dstar - 1 - pV ∨ pV ≤ ka := by
              rcases hu with h | h
              · left; dsimp [ka]; omega
              · right; dsimp [ka]; omega
            have hhr_Y := (contract_rect_V_step_any hinv hmX3 hpV_pos hpV_le hV hmin_V hnq' huvz'
              (by dsimp [q0]; omega) hq0_lt hVq (by omega) hka_L (by dsimp [ka, q0]; omega) ha_in hka_dom).1 hr_a
            have hka_lt' := rectProjY_lt_L' hka_L hka_dom
            have hka_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hka_L hka_dom
            have hhr_X := (hXY_in_reach hka_lt' hka_my (by omega)).mpr hhr_Y
            have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
                .inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩ := by
              dsimp [proj_rect, rectProjY]; congr 1; apply Fin.ext; split <;> split <;> (dsimp [ka]; omega)
            rw [hidx1]; exact hhr_X
    · exact Reach2.shell _ (by rw [hpair_eq hu]; exact hnq_b)
        (hshell_proj (contract_rect_gap_edge_shell hinv hmX3 hpV_ge hpV_le hmin_V hno_xx ha_in hu he)).2

private theorem contract_rect_hunreach_bridge {mX mY q dstar pV q0 k₁ k₂ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {u' : VSlot (mX - pV) (mY - pV)}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (huvz' : FullMatchCross (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hq0_pos : 0 < q0) (hq0_lt : q0 < mX - dstar - 1)
    (hVq : FullMatch1 (rectV X dstar (by omega)) q0)
    (hk1 : k₁ < mX - dstar - 1) (hk2 : k₂ < mX - dstar - 1) (hk_eq : k₁ + q0 = k₂)
    (h1 : k₁ < mX - dstar - 1 - pV ∨ pV ≤ k₁) (h2 : k₂ < mX - dstar - 1 - pV ∨ pV ≤ k₂)
    (hc1_col : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
      (.inr ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩) = .col c)
    (hc2_col : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
      (.inr ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩) = .col c) :
    (ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
       (.inr ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩) →
     ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
       (.inr ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩)) ∧
    (ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
       (.inr ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩) →
     ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
       (.inr ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩)) := by
  have hmY_lo := hinv.hmY_lo
  have hy2_lt : rectProjY mX dstar pV k₂ < mX - dstar - 1 - pV := rectProjY_lt_L' hk2 h2
  have hy2_x : dstar + 1 + rectProjY mX dstar pV k₂ < mX - pV := by omega
  have hy2_colX : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
      (.inl ⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩) = .col c := by
    change contractX_ss X pV ⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩ = .col c
    rw [huvz'.2 (dstar + 1 + rectProjY mX dstar pV k₂) hy2_x (rectProjY mX dstar pV k₂) _ (by omega)]
    exact hc2_col
  rcases contract_rect_V_cross_bridge hinv hmX3 hpV_pos hpV_le hV hmin_V hq0_pos hq0_lt
      hVq hk1 hk2 hk_eq h1 h2 with heq | ⟨delta, hfc, hd⟩
  · have hfin : (⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hmY_lo hpV_le hmX3 hk1 h1⟩ : Fin (mY - pV)) =
        ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hmY_lo hpV_le hmX3 hk2 h2⟩ := Fin.ext heq
    exact ⟨fun hcc' => hfin ▸ hcc', fun hcc' => hfin.symm ▸ hcc'⟩
  · constructor
    · intro hcc1
      have hstep1 := ColorConn.step hcc1 (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hmY_lo hpV_le hmX3 hk1 h1⟩,
         delta, hfc, by dsimp only; omega, Or.inr ⟨rfl, rfl⟩⟩)) hy2_colX
      exact ColorConn.step hstep1 (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hmY_lo hpV_le hmX3 hk2 h2⟩,
         (dstar : Int) + 1, huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hc2_col
    · intro hcc2
      have hstep1 := ColorConn.step hcc2 (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hmY_lo hpV_le hmX3 hk2 h2⟩,
         (dstar : Int) + 1, huvz', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hy2_colX
      exact ColorConn.step hstep1 (Or.inr (Or.inr
        ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩,
         ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hmY_lo hpV_le hmX3 hk1 h1⟩,
         delta, hfc, by dsimp only; omega, Or.inl ⟨rfl, rfl⟩⟩)) hc1_col

private theorem contract_rect_hunreach_step {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    {u' : VSlot (mX - pV) (mY - pV)} {a b : VSlot mX mY}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (huvz' : FullMatchCross (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → FullMatch1 X p → mX - dstar ≤ p)
    (ha_in : inDom_rect mX mY dstar pV a) (hb_in : inDom_rect mX mY dstar pV b)
    (hnr_a : ¬ Reach2 X Y dstar a) (hnr_b : ¬ Reach2 X Y dstar b)
    (ha_col : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
      (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo a) = .col c)
    (hb_col : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
      (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo b) = .col c)
    (ih_a : ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
      (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo a))
    (hedge : FullMatchEdge X Y a b) :
    ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
      (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo b) := by
  have hmY_lo := hinv.hmY_lo; have hmY_lt := hinv.hmY_lt; have hd1 := hinv.hd1
  have hVq_of_fc : ∀ {delta : Int}, (dstar : Int) + 2 ≤ delta → FullMatchCross X Y delta →
      FullMatch1 (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := by
    intro delta hd_ge hfc k hk
    dsimp [rectV]
    have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have h2 := hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat)) (by omega) k (by omega) (by omega)
    exact h1.trans h2.symm
  rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨ia, ja, delta, hfc, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · subst h1; subst h2
    have := hno_xx hp0 (by omega) hfmX
    exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_a
  · subst h1; subst h2
    have := hno_xx hp0 (by omega) hfmX
    exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_b
  · subst h1; subst h2
    have hp_ge_pV : pV ≤ p := by
      by_cases hpL : p < mX - dstar - 1
      · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
      · omega
    by_cases hj2_L : j₂.val < mX - dstar - 1
    · change pairAt _ _ (.inr ⟨rectProjY mX dstar pV j₁.val, _⟩) = .col c at ha_col
      change pairAt _ _ (.inr ⟨rectProjY mX dstar pV j₂.val, _⟩) = .col c at hb_col
      exact (contract_rect_hunreach_bridge hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hp0 (by omega)
        (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
        (by omega) hj2_L hj.symm ha_in hb_in ha_col hb_col).1 ih_a
    · exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_b
  · subst h1; subst h2
    have hp_ge_pV : pV ≤ p := by
      by_cases hpL : p < mX - dstar - 1
      · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
      · omega
    by_cases hj2_L : j₂.val < mX - dstar - 1
    · change pairAt _ _ (.inr ⟨rectProjY mX dstar pV j₂.val, _⟩) = .col c at ha_col
      change pairAt _ _ (.inr ⟨rectProjY mX dstar pV j₁.val, _⟩) = .col c at hb_col
      exact (contract_rect_hunreach_bridge hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hp0 (by omega)
        (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
        (by omega) hj2_L hj.symm hb_in ha_in hb_col ha_col).2 ih_a
    · exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_a
  · subst h1; subst h2
    rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
    · exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_b
    · by_cases hd_eq : delta = (dstar : Int) + 1
      · by_cases hja_L : ja.val < mX - dstar - 1
        · have hy_lt' := rectProjY_lt_L' hja_L hb_in
          have hy_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hja_L hb_in
          have hia_ja : ia.val = dstar + 1 + ja.val := by omega
          have hja_dom : ja.val < mX - dstar - 1 - pV ∨ pV ≤ ja.val := hb_in
          have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
              .inl ⟨dstar + 1 + rectProjY mX dstar pV ja.val, by omega⟩ := by
            dsimp only [proj_rect, rectProjY]; congr 1; apply Fin.ext; dsimp only
            split <;> split <;> omega
          have hidx2 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inr ja) =
              .inr ⟨rectProjY mX dstar pV ja.val, hy_my⟩ := rfl
          rw [hidx1] at ih_a; rw [hidx2] at hb_col ⊢
          exact ColorConn.step ih_a (Or.inr (Or.inr
            ⟨⟨dstar + 1 + rectProjY mX dstar pV ja.val, by omega⟩,
             ⟨rectProjY mX dstar pV ja.val, hy_my⟩,
             (dstar : Int) + 1, huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hb_col
        · exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_b
      · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
        let q0 := (delta - ((dstar : Int) + 1)).toNat
        have hq0_lt : q0 < mX - dstar - 1 := by dsimp [q0]; omega
        have hVq := hVq_of_fc hd_ge hfc
        let ka := ia.val - dstar - 1
        have hka_L : ka < mX - dstar - 1 := by dsimp [ka]; omega
        have hka_dom : ka < mX - dstar - 1 - pV ∨ pV ≤ ka := by
          rcases ha_in with h | h
          · left; dsimp [ka]; omega
          · right; dsimp [ka]; omega
        have hka_lt' := rectProjY_lt_L' hka_L hka_dom
        have hka_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hka_L hka_dom
        have hka_colX : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
            (.inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩) = .col c := by
          have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
              .inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩ := by
            dsimp [proj_rect, rectProjY]; congr 1; apply Fin.ext; split <;> split <;> (dsimp [ka]; omega)
          rw [← hidx1]; exact ha_col
        have hka_colY : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
            (.inr ⟨rectProjY mX dstar pV ka, hka_my⟩) = .col c := by
          change contractY_rect Y (mX - dstar - 1) pV ⟨rectProjY mX dstar pV ka, hka_my⟩ = .col c
          rw [← huvz'.2 (dstar + 1 + rectProjY mX dstar pV ka) (by omega)
            (rectProjY mX dstar pV ka) hka_my (by omega)]
          exact hka_colX
        have hstep0 : ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
            (.inr ⟨rectProjY mX dstar pV ka, hka_my⟩) := by
          have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
              .inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩ := by
            dsimp [proj_rect, rectProjY]; congr 1; apply Fin.ext; split <;> split <;> (dsimp [ka]; omega)
          rw [hidx1] at ih_a
          exact ColorConn.step ih_a (Or.inr (Or.inr
            ⟨⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩,
             ⟨rectProjY mX dstar pV ka, hka_my⟩,
             (dstar : Int) + 1, huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) hka_colY
        change pairAt _ _ (.inr ⟨rectProjY mX dstar pV ja.val, _⟩) = .col c at hb_col
        exact (contract_rect_hunreach_bridge hinv hmX3 hpV_pos hpV_le hV hmin_V huvz'
          (by dsimp [q0]; omega) hq0_lt hVq (by omega) hka_L (by dsimp [ka, q0]; omega)
          hb_in hka_dom hb_col hka_colY).2 hstep0
  · subst h1; subst h2
    rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
    · exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_a
    · by_cases hd_eq : delta = (dstar : Int) + 1
      · by_cases hja_L : ja.val < mX - dstar - 1
        · have hy_lt' := rectProjY_lt_L' hja_L ha_in
          have hy_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hja_L ha_in
          have hia_ja : ia.val = dstar + 1 + ja.val := by omega
          have hja_dom : ja.val < mX - dstar - 1 - pV ∨ pV ≤ ja.val := ha_in
          have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
              .inl ⟨dstar + 1 + rectProjY mX dstar pV ja.val, by omega⟩ := by
            dsimp only [proj_rect, rectProjY]; congr 1; apply Fin.ext; dsimp only
            split <;> split <;> omega
          have hidx2 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inr ja) =
              .inr ⟨rectProjY mX dstar pV ja.val, hy_my⟩ := rfl
          rw [hidx2] at ih_a; rw [hidx1] at hb_col ⊢
          exact ColorConn.step ih_a (Or.inr (Or.inr
            ⟨⟨dstar + 1 + rectProjY mX dstar pV ja.val, by omega⟩,
             ⟨rectProjY mX dstar pV ja.val, hy_my⟩,
             (dstar : Int) + 1, huvz', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hb_col
        · exact absurd (Reach2.shell _ (hinv.hnq _) (by dsimp [vslotDist2, slotDist]; omega)) hnr_a
      · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
        let q0 := (delta - ((dstar : Int) + 1)).toNat
        have hq0_lt : q0 < mX - dstar - 1 := by dsimp [q0]; omega
        have hVq := hVq_of_fc hd_ge hfc
        let ka := ia.val - dstar - 1
        have hka_L : ka < mX - dstar - 1 := by dsimp [ka]; omega
        have hka_dom : ka < mX - dstar - 1 - pV ∨ pV ≤ ka := by
          rcases hb_in with h | h
          · left; dsimp [ka]; omega
          · right; dsimp [ka]; omega
        have hka_lt' := rectProjY_lt_L' hka_L hka_dom
        have hka_my := rectProjY_lt_mY hmY_lo hpV_le hmX3 hka_L hka_dom
        have hka_colY : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
            (.inr ⟨rectProjY mX dstar pV ka, hka_my⟩) = .col c := by
          change contractY_rect Y (mX - dstar - 1) pV ⟨rectProjY mX dstar pV ka, hka_my⟩ = .col c
          have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
              .inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩ := by
            dsimp [proj_rect, rectProjY]; congr 1; apply Fin.ext; split <;> split <;> (dsimp [ka]; omega)
          rw [← huvz'.2 (dstar + 1 + rectProjY mX dstar pV ka) (by omega)
            (rectProjY mX dstar pV ka) hka_my (by omega)]
          change pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
            (.inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩) = .col c
          rw [← hidx1]; exact hb_col
        change pairAt _ _ (.inr ⟨rectProjY mX dstar pV ja.val, _⟩) = .col c at ha_col
        have hstep0 := (contract_rect_hunreach_bridge hinv hmX3 hpV_pos hpV_le hV hmin_V huvz'
          (by dsimp [q0]; omega) hq0_lt hVq (by omega) hka_L (by dsimp [ka, q0]; omega)
          ha_in hka_dom ha_col hka_colY).1 ih_a
        have hidx1 : proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
            .inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩ := by
          dsimp [proj_rect, rectProjY]; congr 1; apply Fin.ext; split <;> split <;> (dsimp [ka]; omega)
        rw [hidx1] at hb_col ⊢
        exact ColorConn.step hstep0 (Or.inr (Or.inr
          ⟨⟨dstar + 1 + rectProjY mX dstar pV ka, by omega⟩,
           ⟨rectProjY mX dstar pV ka, hka_my⟩,
           (dstar : Int) + 1, huvz', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) hb_col

private theorem contract_rect_hunreach {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (hnq' : ∀ u : VSlot (mX - pV) (mY - pV),
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u ≠ .qmark)
    (huvz' : FullMatchCross (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → FullMatch1 X p → mX - dstar ≤ p) :
    ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u' : VSlot (mX - pV) (mY - pV),
        pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c →
        ¬ Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar u' →
        ∀ v' : VSlot (mX - pV) (mY - pV),
          pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) v' = .col c →
          ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u' v' := by
  have hmY_lo := hinv.hmY_lo
  have hpair_eq : ∀ {w : VSlot mX mY}, inDom_rect mX mY dstar pV w →
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
        (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) = pairAt X Y w :=
    fun hw => pairAt_proj_rect hmX3 hmY_lo hinv.huvz hV hpV_pos hpV_le hw
  let lift2 : VSlot (mX - pV) (mY - pV) → VSlot mX mY
    | .inl i' => .inl ⟨i'.val, by omega⟩
    | .inr j' => if j'.val < mX - dstar - 1 - pV then .inr ⟨j'.val, by omega⟩
                 else .inr ⟨j'.val + pV, by omega⟩
  have hlift_dom : ∀ w' : VSlot (mX - pV) (mY - pV), inDom_rect mX mY dstar pV (lift2 w') := by
    intro w'; cases w' with
    | inl i' => exact Or.inl i'.isLt
    | inr j' =>
      dsimp only [lift2]
      split
      · dsimp only [inDom_rect]; left; assumption
      · dsimp only [inDom_rect]; right; omega
  have hlift_proj : ∀ w' : VSlot (mX - pV) (mY - pV),
      proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (lift2 w') = w' := by
    intro w'; cases w' with
    | inl i' => dsimp [lift2, proj_rect]; congr 1; apply Fin.ext; simp [show i'.val < mX - pV from i'.isLt]
    | inr j' =>
      dsimp only [lift2]
      split
      · dsimp only [proj_rect]; congr 1; apply Fin.ext; dsimp only; split <;> omega
      · dsimp only [proj_rect]; congr 1; apply Fin.ext; dsimp only; split <;> omega
  intro c hc0 hc1 hc2 hc3 u' hu' hnr' v' hv'
  have hu_nr : ¬ Reach2 X Y dstar (lift2 u') := fun hr => by
    have hp := contract_rect_reach_proj hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V hnq' huvz' hno_xx (hlift_dom u') hr
    rw [hlift_proj u'] at hp; exact hnr' hp
  have hu_c : pairAt X Y (lift2 u') = .col c := by rw [← hpair_eq (hlift_dom u'), hlift_proj u']; exact hu'
  have hv_c : pairAt X Y (lift2 v') = .col c := by rw [← hpair_eq (hlift_dom v'), hlift_proj v']; exact hv'
  have hcc := hinv.hunreach c hc0 hc1 hc2 hc3 (lift2 u') hu_c hu_nr (lift2 v') hv_c
  have hpath_nr : ∀ w : VSlot mX mY, ColorConn X Y c (lift2 u') w → ¬ Reach2 X Y dstar w := by
    intro w hw hrw
    apply hu_nr
    clear hu_c hv_c hu_nr hcc hv'
    induction hw with
    | refl _ => exact hrw
    | @step x y _ he _ ih => exact ih (Reach2.step _ _ hrw (fullMatchEdge_symm_oc he) (hinv.hnq _))
  have hcc_in : ∀ w : VSlot mX mY, ColorConn X Y c (lift2 u') w → inDom_rect mX mY dstar pV w →
      ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
        (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) := by
    intro w hw hwin
    induction hw with
    | refl _ => rw [hlift_proj u']; exact ColorConn.refl _ hu'
    | @step a b hcc_a hedge hb_c ih =>
      have hnr_b : ¬ Reach2 X Y dstar b := hpath_nr b (ColorConn.step hcc_a hedge hb_c)
      by_cases ha_in : inDom_rect mX mY dstar pV a
      · have ih_a := ih ha_in
        have hb_col : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
            (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo b) = .col c := by
          rw [hpair_eq hwin]; exact hb_c
        have ha_col : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
            (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo a) = .col c := by
          rw [hpair_eq ha_in]
          cases hcc_a with
          | refl ha => exact ha
          | step _ _ hw => exact hw
        exact contract_rect_hunreach_step hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V huvz' hno_xx
          ha_in hwin (hpath_nr a hcc_a) hnr_b ha_col hb_col ih_a hedge
      · exact absurd (Reach2.shell _ (hinv.hnq _)
          (contract_rect_gap_edge_shell hinv hmX3 hpV_ge hpV_le hmin_V hno_xx ha_in hwin hedge)) hnr_b
  have hfin := hcc_in (lift2 v') hcc (hlift_dom v')
  rw [hlift_proj v'] at hfin; exact hfin

private theorem contract_rect_proj_build_next {mX mY q dstar pV : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r) :
    ShortYInv (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar c₀ c₁ c₂ c₃ := by
  have hd1 := hinv.hd1
  have hmY_lo := hinv.hmY_lo
  rcases contract_rect_basic hinv hmX3 hpV_pos hpV_le with
    ⟨hmX', hmY'_lo, hmY'_lt, hstar', hnq', huvz'⟩
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hno_xx : ∀ {p : Nat}, 0 < p → p < mX → FullMatch1 X p → mX - dstar ≤ p :=
    fun hp0 hpm hfm => single_star_no_xx_short_oc (by omega) hstar_X hp0 hpm hfm
  let lift2 : VSlot (mX - pV) (mY - pV) → VSlot mX mY
    | .inl i' => .inl ⟨i'.val, by omega⟩
    | .inr j' => if j'.val < mX - dstar - 1 - pV then .inr ⟨j'.val, by omega⟩
                 else .inr ⟨j'.val + pV, by omega⟩
  have hlift_dom : ∀ w' : VSlot (mX - pV) (mY - pV), inDom_rect mX mY dstar pV (lift2 w') := by
    intro w'; cases w' with
    | inl i' => exact Or.inl i'.isLt
    | inr j' =>
      dsimp only [lift2]
      split
      · dsimp only [inDom_rect]; left; assumption
      · dsimp only [inDom_rect]; right; omega
  have hlift_proj : ∀ w' : VSlot (mX - pV) (mY - pV),
      proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (lift2 w') = w' := by
    intro w'; cases w' with
    | inl i' => dsimp [lift2, proj_rect]; congr 1; apply Fin.ext; simp [show i'.val < mX - pV from i'.isLt]
    | inr j' =>
      dsimp only [lift2]
      split
      · dsimp only [proj_rect]; congr 1; apply Fin.ext; dsimp only; split <;> omega
      · dsimp only [proj_rect]; congr 1; apply Fin.ext; dsimp only; split <;> omega
  have hreach' : ∀ u' : VSlot (mX - pV) (mY - pV),
      (pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₀ ∨
       pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₁ ∨
       pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₂ ∨
       pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₃) →
      Reach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar u' := by
    intro u' hc
    have hpe := pairAt_proj_rect hmX3 hmY_lo hinv.huvz hV hpV_pos hpV_le (hlift_dom u')
    rw [hlift_proj u'] at hpe
    have hr := contract_rect_reach_proj hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V hnq' huvz' hno_xx
      (hlift_dom u') (hinv.hreach (lift2 u') (by rw [← hpe]; exact hc))
    rw [hlift_proj u'] at hr; exact hr
  exact ⟨hd1, hmX', hmY'_lo, hmY'_lt, hstar', hnq', huvz', hreach',
    contract_rect_hunreach hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V hnq' huvz' hno_xx⟩

private theorem shortY_blocks1_pV_descend_of_fullMatch_Y {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (_hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (_hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (h2pV : 2 * pV ≤ mY) (hY_pV : FullMatch1 Y pV) (hb : Blocks1 X c pV) :
    BlocksCross (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c
      (-((pV - dstar - 1 : Nat) : Int)) := by
  have hmY_lo := hinv.hmY_lo; have hmY_lt := hinv.hmY_lt
  let L := mX - dstar - 1
  let L' := L - pV
  let r := pV - dstar - 1
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  rcases rect_blocks1_info (by omega) hstar_X hb with ⟨_, _, hds, hXc⟩
  constructor
  · intro x hx y hy hrel
    change pairRel c (X ⟨x, by omega⟩) (contractY_rect Y L pV ⟨y, hy⟩)
    dsimp [contractY_rect]
    have hy_eq : y = x + r := by omega
    have hxy_L : y < mY := by dsimp [r] at *; omega
    have h1 := hinv.huvz.2 (dstar + 1 + y) (by dsimp [r] at *; omega) y hxy_L (by omega)
    have hidx : (⟨dstar + 1 + y, by dsimp [r] at *; omega⟩ : Fin mX) = ⟨x + pV, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hidx] at h1
    have hpr := hb.2.2.1 x (by omega)
    by_cases hyL' : y < L - pV
    · simp only [hyL', ↓reduceIte]
      rw [← h1]; exact hpr
    · simp only [hyL', ↓reduceIte]
      have h2 := hY_pV y (by omega)
      rw [← h2, ← h1]; exact hpr
  · refine ⟨dstar, by omega, r + dstar, by dsimp [r]; omega, by omega, Or.inl ?_⟩
    have hdst : contractX_ss X pV ⟨dstar, by omega⟩ = .star :=
      (hstar_X ⟨dstar, by omega⟩).mpr rfl
    have hYc : contractY_rect Y L pV ⟨r + dstar, by dsimp [r]; omega⟩ = .col c := by
      dsimp [contractY_rect]
      have h1 := hinv.huvz.2 (dstar + pV) hds (r + dstar) (by dsimp [r]; omega) (by dsimp [r]; omega)
      have hYc_base : Y ⟨r + dstar, by dsimp [r]; omega⟩ = .col c := h1.symm.trans hXc
      by_cases hyL' : r + dstar < L - pV
      · simp only [hyL', ↓reduceIte]; exact hYc_base
      · simp only [hyL', ↓reduceIte]
        have hidx : (⟨r + dstar + pV, by dsimp [r]; omega⟩ : Fin mY) = ⟨(r + dstar) + pV, by dsimp [r]; omega⟩ := rfl
        rw [hidx, ← hY_pV (r + dstar) (by dsimp [r]; omega)]
        exact hYc_base
    exact ⟨hdst, hYc⟩

private theorem shortY_caseIII_at_most_three {mX mY q dstar pV p' : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (hp'_pos : 1 ≤ p') (hp'_d : p' ≤ dstar)
    (hV' : FullMatch1 (rectV (contractX_ss X pV) dstar (by omega)) p')
    (hmin_V' : ∀ r, 0 < r → r < mX - pV - dstar - 1 →
      FullMatch1 (rectV (contractX_ss X pV) dstar (by omega)) r → p' ≤ r)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hd1 := hinv.hd1
  have hmY_lo := hinv.hmY_lo
  have hmY_lt := hinv.hmY_lt
  let L := mX - dstar - 1
  let mX' := mX - pV
  let mY' := mY - pV
  let L' := L - pV
  let X' := contractX_ss X pV
  let Y' := contractY_rect Y L pV
  rcases contract_rect_basic hinv hmX3 hpV_pos hpV_le with
    ⟨hmX', hmY'_lo, hmY'_lt, hstar', hnq', huvz'⟩
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hstar_X' : ∀ i : Fin mX', X' i = .star ↔ i.val = dstar := fun i => by
    have h := hstar' (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hL'_eq : L' = mX' - dstar - 1 := by dsimp [L', mX', L]; omega
  let P₀ (c : Fin q) : Prop := (∃ s', Blocks1 X' c s') ∨ (∃ r', dstar + r' < L' ∧ BlocksCross X' Y' c (-(r' : Int)))
  let P_bad (c : Fin q) : Prop := ∃ a : Nat, pV - dstar - 1 ≤ a ∧ a ≤ pV - 1 ∧ BlocksCross X (rectV X dstar (by omega)) c (-(a : Int))
  let P₂ (c : Fin q) : Prop := ∃ r' : Nat, L' - dstar ≤ r' ∧ r' ≤ mY' - 1 - dstar ∧ BlocksCross X' Y' c (-(r' : Int))
  have hXP'_notst : X' ⟨dstar - p', by omega⟩ ≠ .star := fun hst => by
    have := (hstar_X' ⟨dstar - p', by omega⟩).mp hst; dsimp at this; omega
  have hXP'_nq : X' ⟨dstar - p', by omega⟩ ≠ .qmark := hnq' (.inl ⟨dstar - p', by omega⟩)
  cases hXP' : X' ⟨dstar - p', by omega⟩ with
  | star => exact absurd hXP' hXP'_notst
  | qmark => exact absurd hXP' hXP'_nq
  | col cP' =>
    have h0_le1 : ∀ a b, P₀ a → P₀ b → a = b := by
      have helper : ∀ {c : Fin q}, P₀ c → c = cP' := by
        intro c hc
        rcases hc with ⟨s', hbX'⟩ | ⟨r', hr', hbC'⟩
        · have hinfo := single_star_short_pV_blocks1_eq hmX' hstar_X' hp'_pos hp'_d
            (by simpa [hL'_eq] using hV') (by simpa [hL'_eq] using hmin_V') hbX'
          exact sym_col_inj_oc (hinfo.2.2.1.symm.trans hXP')
        · have hbX' := blocks1_X_of_cross_nonpos_lt_L hmX' hmY'_lo hstar' huvz' (by omega) hbC'
          have hinfo := single_star_short_pV_blocks1_eq hmX' hstar_X' hp'_pos hp'_d
            (by simpa [hL'_eq] using hV') (by simpa [hL'_eq] using hmin_V') hbX'
          exact sym_col_inj_oc (hinfo.2.2.1.symm.trans hXP')
      intro a b ha hb; exact (helper ha).trans (helper hb).symm
    have hminXV : ∀ u : VSlot mX L, pairAt X (rectV X dstar (by omega)) u = .star → dstar ≤ vslotDist2 mX L u := fun u hu => by
      cases u with
      | inl i => have := (hstar_X i).mp hu; dsimp [vslotDist2, slotDist]; omega
      | inr y =>
        have hst := (hstar_X ⟨dstar + 1 + y.val, by dsimp [L] at *; omega⟩).mp hu
        dsimp at hst; omega
    have hminXY' : ∀ u : VSlot mX' mY', pairAt X' Y' u = .star → dstar ≤ vslotDist2 mX' mY' u := fun u hu => by
      rw [(hstar' u).mp hu]; dsimp [vslotDist2, slotDist]; omega
    have hbad_le2 : ∀ a b c, P_bad a → P_bad b → P_bad c → a = b ∨ a = c ∨ b = c :=
      fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by dsimp [L]; omega) hminXV ha hb hc (by omega)
    have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
      fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by dsimp [mX', mY']; omega) hminXY' ha hb hc (by dsimp [L', mX', mY', L]; omega)
    have hdesc : ∀ {c : Fin q}, Blocks2 X Y c → P₀ c ∨ P_bad c ∨ P₂ c := by
      intro c hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, hVs, hds, hXc⟩
        have hs_ge_pV : pV ≤ s := by
          by_cases hs_lt : s < L
          · exact hmin_V s hbX.1 hs_lt hVs
          · dsimp [L] at *; omega
        by_cases hs_gt : pV + dstar + 1 ≤ s
        · have hs_sub_lt : s - pV < mX' := by
            have hL : L = mX - dstar - 1 := rfl
            have hm' : mX' = mX - pV := rfl
            omega
          have hbX' : Blocks1 X' c (s - pV) := by
            refine ⟨by omega, hs_sub_lt, ?_, ?_⟩
            · intro j hj
              have hrel := hbX.2.2.1 j (by omega)
              have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
                have hv := hV (j + (s - pV) - dstar - 1) (by omega)
                dsimp [rectV] at hv
                have hidx1 : (⟨dstar + 1 + (j + (s - pV) - dstar - 1), by omega⟩ : Fin mX) =
                    ⟨j + (s - pV), by omega⟩ := Fin.ext (by dsimp; omega)
                have hidx2 : (⟨dstar + 1 + (j + (s - pV) - dstar - 1 + pV), by omega⟩ : Fin mX) =
                    ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx1, hidx2] at hv; exact hv.symm
              dsimp [X', contractX_ss]
              rw [← hV_eq]; exact hrel
            · refine ⟨dstar, by omega, Or.inl ?_⟩
              have hv := hV (s - 1 - pV) (by dsimp [L] at *; omega)
              dsimp [rectV] at hv
              have hidx1 : (⟨dstar + 1 + (s - 1 - pV), by omega⟩ : Fin mX) = ⟨dstar + (s - pV), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx2 : (⟨dstar + 1 + (s - 1 - pV + pV), by omega⟩ : Fin mX) = ⟨dstar + s, hds⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx1, hidx2] at hv
              exact ⟨(hstar_X' ⟨dstar, by omega⟩).mpr rfl, hv.trans hXc⟩
          exact Or.inl (Or.inl ⟨s - pV, hbX'⟩)
        · exact Or.inr (Or.inl ⟨s - dstar - 1, by omega, by omega,
            blocksCross_XV_of_blocks1_oc (by omega) hstar_X (by omega) (by dsimp [L] at *; omega) hbX⟩)
      · exact absurd hbY (rect_no_yy (by omega) hinv.hstar)
      · rcases rect_cross_range (by omega) (by omega) hinv.hstar hbC with ⟨hlo, hhi⟩
        by_cases hpos : 1 ≤ delta
        · exfalso
          let hp := pseudoXYPos_of_cross_pos hmX3 hmY_lo hinv.hstar hinv.huvz hpos hhi hbC
          have hVp : FullMatch1 (rectV X dstar (by omega)) (dstar + 1 - delta.toNat) := fun k hk => by
            dsimp [rectV]
            have h := hp.hVfm k (by omega)
            have hidx : (⟨dstar + 1 + (k + (dstar + 1 - delta.toNat)), by omega⟩ : Fin mX) =
                ⟨dstar + 1 + k + (dstar + 1 - delta.toNat), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; exact h
          exact absurd (hmin_V _ hp.hq1_1 (by omega) hVp) (by omega)
        · let r := (-delta).toNat
          have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
          have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
          have hr_ge : pV - dstar - 1 ≤ r := by
            by_cases hrl : dstar + 1 + r < L
            · rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by omega) hbC' with
                ⟨_, _, hYfm⟩
              have hVr : FullMatch1 (rectV X dstar (by omega)) (dstar + 1 + r) := fun k hk => by
                dsimp [rectV]
                have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
                have h2 := hYfm k (by omega) (by omega)
                have h3 := hinv.huvz.2 (dstar + 1 + (k + (dstar + 1 + r))) (by omega)
                  (k + (dstar + 1 + r)) (by omega) (by omega)
                exact h1.trans (h2.trans h3.symm)
              have hge := hmin_V (dstar + 1 + r) (by omega) (by omega) hVr
              omega
            · dsimp [L] at *; omega
          by_cases hr_hi : r ≤ pV - 1
          · have hbXV : BlocksCross X (rectV X dstar (by omega)) c (-(r : Int)) := by
              rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by omega) hbC' with
                ⟨_, hYc, _⟩
              constructor
              · intro x hx y hy hrel
                have h1 := hinv.huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
                dsimp [rectV]; rw [h1]
                exact hbC'.1 x (by omega) y (by omega) hrel
              · refine ⟨dstar, by omega, dstar + r, by dsimp [L] at *; omega, by omega, Or.inl ?_⟩
                have h1 := hinv.huvz.2 (dstar + 1 + (dstar + r)) (by dsimp [L] at *; omega)
                  (dstar + r) (by omega) (by omega)
                dsimp [rectV]; rw [h1, hYc]
                exact ⟨(hstar_X ⟨dstar, by omega⟩).mpr rfl, rfl⟩
            exact Or.inr (Or.inl ⟨r, hr_ge, hr_hi, hbXV⟩)
          · have hr_pV : pV ≤ r := by omega
            have hbC_desc : BlocksCross X' Y' c (-((r - pV : Nat) : Int)) := by
              rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by dsimp [r] at *; omega) hbC' with
                ⟨hdr, hYc, _⟩
              constructor
              · intro x hx y hy hrel
                change pairRel c (X ⟨x, by omega⟩) (contractY_rect Y L pV ⟨y, hy⟩)
                dsimp [contractY_rect]
                by_cases hyL' : y < L - pV
                · simp only [hyL', ↓reduceIte]
                  have hv := hV y (by dsimp [L] at *; omega)
                  dsimp [rectV] at hv
                  have h1 := hinv.huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
                  have h2 := hinv.huvz.2 (dstar + 1 + (y + pV)) (by omega) (y + pV) (by omega) (by omega)
                  rw [h1] at hv; rw [h2] at hv
                  rw [hv]
                  exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
                · simp only [hyL', ↓reduceIte]
                  exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
              · refine ⟨dstar, by omega, dstar + r - pV, by dsimp [mY', r] at *; omega, by omega, Or.inl ?_⟩
                have hst : X' ⟨dstar, by omega⟩ = .star := (hstar_X' ⟨dstar, by omega⟩).mpr rfl
                have hYc' : Y' ⟨dstar + r - pV, by dsimp [mY', r] at *; omega⟩ = .col c := by
                  dsimp [Y', contractY_rect]
                  by_cases hyL' : dstar + r - pV < L - pV
                  · simp only [hyL', ↓reduceIte]
                    have hv := hV (dstar + r - pV) (by dsimp [L] at *; omega)
                    dsimp [rectV] at hv
                    have h1 := hinv.huvz.2 (dstar + 1 + (dstar + r - pV)) (by omega)
                      (dstar + r - pV) (by omega) (by omega)
                    have h2 := hinv.huvz.2 (dstar + 1 + (dstar + r - pV + pV)) (by omega)
                      (dstar + r - pV + pV) (by omega) (by omega)
                    have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h1] at hv; rw [h2, hidx, hYc] at hv
                    exact hv
                  · simp only [hyL', ↓reduceIte]
                    have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [hidx]; exact hYc
                exact ⟨hst, hYc'⟩
            by_cases hr'_hi : dstar + (r - pV) < L'
            · exact Or.inl (Or.inr ⟨r - pV, hr'_hi, hbC_desc⟩)
            · exact Or.inr (Or.inr ⟨r - pV, by dsimp [L', L] at *; omega, by dsimp [mY', r] at *; omega, hbC_desc⟩)
    have hmkPair_bad : ∀ {ca cb : Fin q}, ca ≠ cb → P_bad ca → P_bad cb →
        ∃ t, CloseXPair X' dstar t ca cb ∨ CloseXPair X' dstar t cb ca := by
      rintro ca cb hab ⟨a₁, ha11, ha12, hba⟩ ⟨a₂, ha21, ha22, hbb⟩
      have hne : a₁ ≠ a₂ := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
      let V0 := rectV X dstar (by omega)
      have hminXV0 : ∀ u : VSlot mX L, pairAt X V0 u = .star ↔ u = .inl ⟨dstar, by omega⟩ := fun u => by
        cases u with
        | inl i => simpa [pairAt, Sum.inl.injEq, Fin.ext_iff] using hstar_X i
        | inr y =>
          constructor
          · intro hst
            have hst' := (hstar_X ⟨dstar + 1 + y.val, by dsimp [L] at *; omega⟩).mp hst
            dsimp at hst'; omega
          · intro h; cases h
      have hV0_uvz : FullMatchCross X V0 ((dstar : Int) + 1) := by
        constructor
        · intro h; omega
        · intro x hx y hy hrel
          dsimp [V0, rectV]
          have : (⟨dstar + 1 + y, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
          rw [this]
      have mkp : ∀ {r₁ r₂ : Nat} {c₁ c₂ : Fin q}, r₁ < r₂ → r₂ ≤ pV - 1 → r₂ - r₁ ≤ dstar →
          BlocksCross X V0 c₁ (-(r₁ : Int)) → BlocksCross X V0 c₂ (-(r₂ : Int)) →
          CloseXPair X' dstar (r₂ - r₁) c₁ c₂ := fun hlt hr2 hd h1 h2 => by
        have hp := closeXPair_of_cross_XY (by omega) (by dsimp [L]; omega) hminXV0 hV0_uvz hlt
          (by dsimp [L] at *; omega) hd h1 h2
        exact ⟨hp.hp1, hp.hpd, hmX',
          fun x hx => hp.hU x hx, hp.hca, fun k hk => hp.hUV k hk, hp.hcb⟩
      rcases Nat.lt_trichotomy a₁ a₂ with hlt | heq | hgt
      · exact ⟨a₂ - a₁, Or.inl (mkp hlt ha22 (by omega) hba hbb)⟩
      · exact absurd heq hne
      · exact ⟨a₁ - a₂, Or.inr (mkp hgt ha12 (by omega) hbb hba)⟩
    have hmkPair_2 : ∀ {ca cb : Fin q}, ca ≠ cb → P₂ ca → P₂ cb →
        ∃ t, CloseXPair X' dstar t ca cb ∨ CloseXPair X' dstar t cb ca := by
      rintro ca cb hab ⟨r₁, hr11, hr12, hba⟩ ⟨r₂, hr21, hr22, hbb⟩
      have hne : r₁ ≠ r₂ := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
      rcases Nat.lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · exact ⟨r₂ - r₁, Or.inl (closeXPair_of_cross_XY hmX' hmY'_lo hstar' huvz' hlt hr22
          (by dsimp [L', mY', L] at *; omega) hba hbb)⟩
      · exact absurd heq hne
      · exact ⟨r₁ - r₂, Or.inr (closeXPair_of_cross_XY hmX' hmY'_lo hstar' huvz' hgt hr12
          (by dsimp [L', mY', L] at *; omega) hbb hba)⟩
    rcases pigeonhole_four_1_2_2 h01 h02 h03 h12 h13 h23 h0_le1 hbad_le2 h2_le2
        (hdesc hb0) (hdesc hb1) (hdesc hb2) (hdesc hb3) with
      ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd⟩ |
      ⟨a, b, c, hab, hac, hbc, ha, hbc_pair⟩
    · rcases hmkPair_bad hab ha hb with ⟨p, hp | hp⟩ <;>
        rcases hmkPair_2 hcd hc hd with ⟨t, ht | ht⟩ <;>
        rcases two_closeXPair_contra hp ht with h | h | h <;> contradiction
    · have hpair_ex : ∃ t, CloseXPair X' dstar t b c ∨ CloseXPair X' dstar t c b := by
        rcases hbc_pair with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · exact hmkPair_bad hbc hb hc
        · exact hmkPair_2 hbc hb hc
      have hblk0 : ∀ t ca cb, CloseXPair X' dstar t ca cb → a = ca ∨ a = cb ∨ ca = cb := by
        intro t ca cb hpair
        rcases ha with ⟨s', hbX'⟩ | ⟨r', hr', hbC'⟩
        · exact short_pV_blk0_closeXPair_contra hmX' hstar_X' hp'_pos hp'_d
            (by simpa [hL'_eq] using hV') (by simpa [hL'_eq] using hmin_V') hbX' hpair
        · have hbX' := blocks1_X_of_cross_nonpos_lt_L hmX' hmY'_lo hstar' huvz' (by omega) hbC'
          exact short_pV_blk0_closeXPair_contra hmX' hstar_X' hp'_pos hp'_d
            (by simpa [hL'_eq] using hV') (by simpa [hL'_eq] using hmin_V') hbX' hpair
      rcases hpair_ex with ⟨t, hp | hp⟩
      · rcases hblk0 t b c hp with h | h | h <;> contradiction
      · rcases hblk0 t c b hp with h | h | h
        · exact hac h
        · exact hab h
        · exact hbc h.symm

private theorem shortY_gap_unique_color {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (h2pV : mX - dstar - 1 + 1 ≤ 2 * pV)
    (hnoY : ∀ q0, pV ≤ q0 → q0 ≤ mY - pV → ¬ FullMatch1 Y q0) :
    ∃ cg : Fin q, cg ≠ c₀ ∧ cg ≠ c₁ ∧ cg ≠ c₂ ∧ cg ≠ c₃ ∧
      Y ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ = .col cg ∧
      X ⟨dstar + pV, by omega⟩ = .col cg ∧
      (∀ v : VSlot mX mY, pairAt X Y v = .col cg →
        v = .inr ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ ∨ v = .inl ⟨dstar + pV, by omega⟩) := by
  have hmY_lo := hinv.hmY_lo; have hmY_lt := hinv.hmY_lt; have hd1 := hinv.hd1
  let k₀ := pV - 1
  let uY : VSlot mX mY := .inr ⟨k₀, by dsimp [k₀]; omega⟩
  let uX : VSlot mX mY := .inl ⟨dstar + 1 + k₀, by dsimp [k₀]; omega⟩
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have huv : ∀ v : VSlot mX mY, FullMatchEdge X Y uY v ∨ FullMatchEdge X Y uX v → v = uY ∨ v = uX := by
    intro v hv
    have hno_xx : ∀ {p : Nat}, 0 < p → p < mX → FullMatch1 X p → mX - dstar ≤ p :=
      fun hp0 hpm hfm => single_star_no_xx_short_oc (by omega) hstar_X hp0 hpm hfm
    rcases hv with hY | hX
    · rcases hY with ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
          ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · dsimp [uY] at h; cases h
      · dsimp [uY] at h; cases h
      · have hj1 : j₁.val = k₀ := (congrArg Fin.val (Sum.inr.inj h1)).symm
        have hp_ge : pV ≤ p := by
          by_cases hpL : p < mX - dstar - 1
          · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
          · omega
        dsimp [k₀] at hj1
        exact absurd hfmY (hnoY p hp_ge (by omega))
      · have hj2 : j₂.val = k₀ := (congrArg Fin.val (Sum.inr.inj h1)).symm
        have hp_ge : pV ≤ p := by
          by_cases hpL : p < mX - dstar - 1
          · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
          · omega
        dsimp [k₀] at hj2; omega
      · dsimp [uY] at h1; cases h1
      · have hja : ja.val = k₀ := (congrArg Fin.val (Sum.inr.inj h1)).symm
        rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
        · dsimp [k₀] at hja; omega
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · right; subst h2; apply congrArg Sum.inl; apply Fin.ext; dsimp [uX]; omega
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            have hq0_lt : (delta - ((dstar : Int) + 1)).toNat < mX - dstar - 1 := by omega
            have hVq : FullMatch1 (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := fun k hk => by
              dsimp [rectV]
              have h1' := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
              have h2' := hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat)) (by omega) k (by omega) (by omega)
              exact h1'.trans h2'.symm
            have := hmin_V _ (by omega) hq0_lt hVq
            dsimp [k₀] at hja; omega
    · rcases hX with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hi1 : i₁.val = dstar + 1 + k₀ := (congrArg Fin.val (Sum.inl.inj h1)).symm
        have := hno_xx hp0 (by omega) hfmX
        dsimp [k₀] at hi1; omega
      · have hi2 : i₂.val = dstar + 1 + k₀ := (congrArg Fin.val (Sum.inl.inj h1)).symm
        have := hno_xx hp0 (by omega) hfmX
        dsimp [k₀] at hi2; omega
      · dsimp [uX] at h1; cases h1
      · dsimp [uX] at h1; cases h1
      · have hia : ia.val = dstar + 1 + k₀ := (congrArg Fin.val (Sum.inl.inj h1)).symm
        rcases rect_fullMatchCross_range (by omega) (by omega) hinv.hstar hfc with hlo | hhi
        · dsimp [k₀] at hia; omega
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · left; subst h2; apply congrArg Sum.inr; apply Fin.ext; dsimp [uY]; omega
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            have hq0_lt : (delta - ((dstar : Int) + 1)).toNat < mX - dstar - 1 := by omega
            have hVq : FullMatch1 (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := fun k hk => by
              dsimp [rectV]
              have h1' := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
              have h2' := hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat)) (by omega) k (by omega) (by omega)
              exact h1'.trans h2'.symm
            have := hmin_V _ (by omega) hq0_lt hVq
            dsimp [k₀] at hia; omega
      · dsimp [uX] at h1; cases h1
  have hnr_uY : ¬ Reach2 X Y dstar uY := by
    have hclosed : ∀ v : VSlot mX mY, Reach2 X Y dstar v → v ≠ uY ∧ v ≠ uX := by
      intro v hr
      induction hr with
      | shell w _ hdis =>
        constructor <;> intro heq <;> subst heq <;> dsimp [uY, uX, vslotDist2, slotDist, k₀] at hdis <;> omega
      | @step a b _ hedge _ ih =>
        have hedge_symm := fullMatchEdge_symm_oc hedge
        constructor <;> intro heq <;> subst heq
        · rcases huv a (Or.inl hedge_symm) with h1 | h2
          · exact ih.1 h1
          · exact ih.2 h2
        · rcases huv a (Or.inr hedge_symm) with h1 | h2
          · exact ih.1 h1
          · exact ih.2 h2
    exact fun hr => (hclosed uY hr).1 rfl
  have huY_notst : Y ⟨k₀, by dsimp [k₀]; omega⟩ ≠ .star := fun hst => by
    have heq := (hinv.hstar uY).mp hst
    dsimp [uY] at heq; cases heq
  have huY_nq : Y ⟨k₀, by dsimp [k₀]; omega⟩ ≠ .qmark := hinv.hnq uY
  obtain ⟨sy, hc_gap⟩ : ∃ sy, Y ⟨k₀, by dsimp [k₀]; omega⟩ = sy := ⟨_, rfl⟩
  cases sy with
  | star => exfalso; exact huY_notst hc_gap
  | qmark => exfalso; exact huY_nq hc_gap
  | col cg =>
    have hcg0 : cg ≠ c₀ := fun h => hnr_uY (hinv.hreach uY (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))
    have hcg1 : cg ≠ c₁ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h]))))
    have hcg2 : cg ≠ c₂ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inr (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))))
    have hcg3 : cg ≠ c₃ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inr (Or.inr (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))))
    have huniq_cg : ∀ v : VSlot mX mY, pairAt X Y v = .col cg →
        v = .inr ⟨pV - 1, by omega⟩ ∨ v = .inl ⟨dstar + pV, by omega⟩ := by
      intro v hv
      have hcc := hinv.hunreach cg hcg0 hcg1 hcg2 hcg3 uY hc_gap hnr_uY v hv
      clear hv
      have h_ind : ∀ {w}, ColorConn X Y cg uY w → w = uY ∨ w = uX := by
        intro w hw
        induction hw with
        | refl _ => exact Or.inl rfl
        | @step a _ _ hedge _ ih =>
          rcases ih with rfl | rfl
          · exact huv _ (Or.inl hedge)
          · exact huv _ (Or.inr hedge)
      rcases h_ind hcc with h1 | h2
      · left; exact h1
      · right; subst h2; apply congrArg Sum.inl; apply Fin.ext; dsimp [uX, k₀]; omega
    have hX_gap_col : X ⟨dstar + pV, by omega⟩ = .col cg :=
      (hinv.huvz.2 (dstar + pV) (by omega) (pV - 1) (by omega) (by omega)).trans hc_gap
    exact ⟨cg, hcg0, hcg1, hcg2, hcg3, hc_gap, hX_gap_col, huniq_cg⟩

private theorem shortY_gap_blocks1_descend {mX mY q dstar pV s : Nat}
    {X : PWord mX q} {Y : PWord mY q} {cg c : Fin q}
    (hmX3 : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (hpV_pos : 0 < pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hX_gap_col : X ⟨dstar + pV, by omega⟩ = .col cg)
    (huniq_cg : ∀ v : VSlot mX mY, pairAt X Y v = .col cg →
      v = .inr ⟨pV - 1, by omega⟩ ∨ v = .inl ⟨dstar + pV, by omega⟩)
    (hne_cg : c ≠ cg) (hbX : Blocks1 X c s) :
    Blocks2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c := by
  rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, _, hds, hXc⟩
  have hs_ge_pd : pV + dstar + 1 ≤ s := by
    apply Classical.byContradiction; intro hlt
    have hs_le_dpV : s ≤ dstar + pV := by omega
    have hrel := (hbX.2.2.1 (dstar + pV - s) (by omega)).2.2
    have hidx : (⟨dstar + pV - s + s, by omega⟩ : Fin mX) = ⟨dstar + pV, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hX_gap_col] at hrel
    rcases hrel with heq | ⟨hst, hc⟩ | ⟨hc, hst⟩
    · rcases huniq_cg (.inl ⟨dstar + pV - s, by omega⟩) heq with h1 | h2
      · cases h1
      · have hval := congrArg Fin.val (Sum.inl.inj h2)
        dsimp at hval; have := hbX.1; omega
    · exact hne_cg (sym_col_inj_oc hc).symm
    · exact absurd hst sym_col_ne_star_oc
  left
  refine ⟨s - pV, by omega, by omega, ?_, ?_⟩
  · intro j hj
    have hrel := hbX.2.2.1 j (by omega)
    have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
      have hv := hV (j + (s - pV) - dstar - 1) (by omega)
      dsimp [rectV] at hv
      have hidx1 : (⟨dstar + 1 + (j + (s - pV) - dstar - 1), by omega⟩ : Fin mX) =
          ⟨j + (s - pV), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (j + (s - pV) - dstar - 1 + pV), by omega⟩ : Fin mX) =
          ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2] at hv; exact hv.symm
    dsimp [contractX_ss]; rw [← hV_eq]; exact hrel
  · refine ⟨dstar, by omega, Or.inl ?_⟩
    dsimp [contractX_ss]
    have hv := hV (s - 1 - pV) (by omega)
    dsimp [rectV] at hv
    have hidx1 : (⟨dstar + 1 + (s - 1 - pV), by omega⟩ : Fin mX) = ⟨dstar + (s - pV), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨dstar + 1 + (s - 1 - pV + pV), by omega⟩ : Fin mX) = ⟨dstar + s, hds⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hv
    exact ⟨(hstar_X ⟨dstar, by omega⟩).mpr rfl, hv.trans hXc⟩

private theorem shortY_gap_cross_descend {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ cg c : Fin q} {delta : Int}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar)
    (hc_gap : Y ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ = .col cg)
    (huniq_cg : ∀ v : VSlot mX mY, pairAt X Y v = .col cg →
      v = .inr ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ ∨ v = .inl ⟨dstar + pV, by omega⟩)
    (hne_cg : c ≠ cg) (hbC : BlocksCross X Y c delta) :
    Blocks2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c := by
  have hmY_lo := hinv.hmY_lo; have hmY_lt := hinv.hmY_lt
  rcases rect_cross_range (by omega) (by omega) hinv.hstar hbC with ⟨hlo, hhi⟩
  by_cases hpos : 1 ≤ delta
  · exfalso
    let hp := pseudoXYPos_of_cross_pos hmX3 hmY_lo hinv.hstar hinv.huvz hpos hhi hbC
    have hVp : FullMatch1 (rectV X dstar (by omega)) (dstar + 1 - delta.toNat) := fun k hk => by
      dsimp [rectV]
      have h := hp.hVfm k (by omega)
      have hidx : (⟨dstar + 1 + (k + (dstar + 1 - delta.toNat)), by omega⟩ : Fin mX) =
          ⟨dstar + 1 + k + (dstar + 1 - delta.toNat), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact h
    exact absurd (hmin_V _ hp.hq1_1 (by omega) hVp) (by omega)
  · let r := (-delta).toNat
    have hr_eq : -(r : Int) = delta := by dsimp only [r]; omega
    have hr_le : r ≤ mY - 1 - dstar := by dsimp only [r]; omega
    have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
    rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz hr_le hbC' with
      ⟨hdr, hYc, _⟩
    have hr_ge_pV : pV ≤ r := by
      apply Classical.byContradiction; intro hlt
      by_cases hrl : dstar + r < mX - dstar - 1
      · have hbX := blocks1_X_of_cross_nonpos_lt_L (by omega) hmY_lo hinv.hstar hinv.huvz
          (by omega) hbC'
        rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨_, hVs, _, _⟩
        have hge := hmin_V _ hbX.1 (by omega) hVs
        have hrel := (hbC'.1 (pV - 1 - r) (by omega) (pV - 1) (by omega) (by omega)).2.2
        have heq_idx : (⟨pV - 1, by omega⟩ : Fin mY) = ⟨pV - 1, by omega⟩ := rfl
        rw [heq_idx, hc_gap] at hrel
        rcases hrel with heq | ⟨hst, hc⟩ | ⟨hc, hst⟩
        · rcases huniq_cg (.inl ⟨pV - 1 - r, by omega⟩) heq with h1 | h2
          · cases h1
          · have hval := congrArg Fin.val (Sum.inl.inj h2)
            dsimp at hval; omega
        · exact hne_cg (sym_col_inj_oc hc).symm
        · exact absurd hst sym_col_ne_star_oc
      · omega
    right; right
    refine ⟨-((r - pV : Nat) : Int), ?_, ?_⟩
    · intro x hx y hy hrel
      change pairRel c (X ⟨x, by omega⟩) (contractY_rect Y (mX - dstar - 1) pV ⟨y, hy⟩)
      dsimp [contractY_rect]
      by_cases hyL' : y < (mX - dstar - 1) - pV
      · simp only [hyL', ↓reduceIte]
        have hv := hV y (by omega)
        dsimp [rectV] at hv
        have h1 := hinv.huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
        have h2 := hinv.huvz.2 (dstar + 1 + (y + pV)) (by omega) (y + pV) (by omega) (by omega)
        rw [h1] at hv; rw [h2] at hv; rw [hv]
        exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
      · simp only [hyL', ↓reduceIte]
        exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
    · refine ⟨dstar, by omega, dstar + r - pV, by omega, by omega, Or.inl ?_⟩
      have hst : contractX_ss X pV ⟨dstar, by omega⟩ = .star := by
        dsimp [contractX_ss]; exact (hstar_X ⟨dstar, by omega⟩).mpr rfl
      have hYc' : contractY_rect Y (mX - dstar - 1) pV ⟨dstar + r - pV, by omega⟩ = .col c := by
        dsimp [contractY_rect]
        by_cases hyL' : dstar + r - pV < (mX - dstar - 1) - pV
        · simp only [hyL', ↓reduceIte]
          have hv := hV (dstar + r - pV) (by omega)
          dsimp [rectV] at hv
          have h1 := hinv.huvz.2 (dstar + 1 + (dstar + r - pV)) (by omega)
            (dstar + r - pV) (by omega) (by omega)
          have h2 := hinv.huvz.2 (dstar + 1 + (dstar + r - pV + pV)) (by omega)
            (dstar + r - pV + pV) (by omega) (by omega)
          have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1] at hv; rw [h2, hidx, hYc] at hv
          exact hv
        · simp only [hyL', ↓reduceIte]
          have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]; exact hYc
      exact ⟨hst, hYc'⟩

private theorem shortY_gap_blocks2_descend {mX mY q dstar pV : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → FullMatch1 (rectV X dstar (by omega)) r → pV ≤ r)
    (h2pV : mX - dstar - 1 + 1 ≤ 2 * pV)
    (hnoY : ∀ q0, pV ≤ q0 → q0 ≤ mY - pV → ¬ FullMatch1 Y q0)
    (_h01 : c₀ ≠ c₁) (_h02 : c₀ ≠ c₂) (_h03 : c₀ ≠ c₃)
    (_h12 : c₁ ≠ c₂) (_h13 : c₁ ≠ c₃) (_h23 : c₂ ≠ c₃) :
    ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y c → Blocks2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c := by
  have hmY_lo := hinv.hmY_lo
  have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  rcases shortY_gap_unique_color hinv hmX3 hpV_pos hpV_ge hpV_le hmin_V h2pV hnoY with
    ⟨cg, hcg0, hcg1, hcg2, hcg3, hc_gap, hX_gap_col, huniq_cg⟩
  intro c hc_mem hb
  have hne_cg : c ≠ cg := fun h => by subst h; rcases hc_mem with rfl | rfl | rfl | rfl <;> contradiction
  rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
  · exact shortY_gap_blocks1_descend hmX3 hmY_lo hpV_pos hpV_le hV hstar_X hX_gap_col huniq_cg hne_cg hbX
  · exact absurd hbY (rect_no_yy (by omega) hinv.hstar)
  · exact shortY_gap_cross_descend hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V hstar_X hc_gap
      (fun v hv => by rcases huniq_cg v hv with h | h; exact Or.inl h; exact Or.inr h) hne_cg hbC

private theorem shortY_inv_at_most_three :
    ∀ (mX : Nat) {mY q dstar : Nat} (X : PWord mX q) (Y : PWord mY q)
      {c₀ c₁ c₂ c₃ : Fin q},
      ShortYInv X Y dstar c₀ c₁ c₂ c₃ →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ →
      c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      Blocks2 X Y c₀ → Blocks2 X Y c₁ →
      Blocks2 X Y c₂ → Blocks2 X Y c₃ → False := by
  intro mX
  induction mX using Nat.strongRecOn with
  | ind mX ih =>
    intro mY q dstar X Y c₀ c₁ c₂ c₃ hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    have hmX := hinv.hmX
    have hmY_lo := hinv.hmY_lo
    have hmY_lt := hinv.hmY_lt
    have hd1 := hinv.hd1
    by_cases hmX_eq : mX = 2 * dstar + 2
    · have hmin : HasMinStarDist2 X Y dstar :=
        ⟨⟨.inl ⟨dstar, by omega⟩, (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl,
          by dsimp [vslotDist2, slotDist]; omega⟩,
         fun u hu => by rw [(hinv.hstar u).mp hu]; dsimp [vslotDist2, slotDist]; omega⟩
      have hvis : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark → Reach2 X Y dstar u := fun u hnq =>
        Reach2.shell u hnq (by
          cases u with
          | inl i => dsimp [vslotDist2, slotDist]; omega
          | inr j => dsimp [vslotDist2, slotDist]; omega)
      have hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v :=
        fun u v hu hv => by
          rw [(hinv.hstar u).mp hu, (hinv.hstar v).mp hv]
          exact StarConn.refl (.inl ⟨dstar, by omega⟩) ((hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl)
      exact two_word_ccenter_at_most_three hmin (by omega) (by omega) hvis hsconn
        h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · have hmX3 : 2 * dstar + 3 ≤ mX := by omega
      let L := mX - dstar - 1
      let V := rectV X dstar (by omega)
      by_cases hex_short : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ FullMatch1 V p
      · rcases fullMatch1_V_min_exists (by rcases hex_short with ⟨p, hp1, hpd, hfm⟩; exact ⟨p, hp1, by dsimp [L] at *; omega, hfm⟩) with
          ⟨pV, hpV_pos, hpV_lt, hV, hmin_V⟩
        have hpV_le : pV ≤ dstar := by
          rcases hex_short with ⟨p, hp1, hpd, hfm⟩
          exact Nat.le_trans (hmin_V p hp1 (by dsimp [L] at *; omega) hfm) hpd
        exact shortY_short_pV_at_most_three hd1 hmX3 hmY_lo hmY_lt hinv.hstar hinv.hnq hinv.huvz
          hpV_pos hpV_le hV hmin_V h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
      · by_cases hex_mid : ∃ p, 1 ≤ p ∧ p ≤ L - dstar - 1 ∧ FullMatch1 V p
        · rcases fullMatch1_V_min_exists (by rcases hex_mid with ⟨p, hp1, hple, hfm⟩; exact ⟨p, hp1, by dsimp [L] at *; omega, hfm⟩) with
            ⟨pV, hpV_pos, hpV_lt, hV, hmin_V⟩
          have hpV_le : pV ≤ L - dstar - 1 := by
            rcases hex_mid with ⟨p, hp1, hple, hfm⟩
            exact Nat.le_trans (hmin_V p hp1 (by dsimp [L] at *; omega) hfm) hple
          have hpV_ge : dstar + 1 ≤ pV := Classical.byContradiction fun hlt =>
            hex_short ⟨pV, hpV_pos, by omega, hV⟩
          by_cases hbranchA : L + 1 ≤ 2 * pV ∧ (∀ q0, pV ≤ q0 → q0 ≤ mY - pV → ¬ FullMatch1 Y q0)
          · have hb0' := shortY_gap_blocks2_descend hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 h01 h02 h03 h12 h13 h23 (Or.inl rfl) hb0
            have hb1' := shortY_gap_blocks2_descend hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 h01 h02 h03 h12 h13 h23 (Or.inr (Or.inl rfl)) hb1
            have hb2' := shortY_gap_blocks2_descend hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 h01 h02 h03 h12 h13 h23 (Or.inr (Or.inr (Or.inl rfl))) hb2
            have hb3' := shortY_gap_blocks2_descend hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega)
              hV hmin_V hbranchA.1 hbranchA.2 h01 h02 h03 h12 h13 h23 (Or.inr (Or.inr (Or.inr rfl))) hb3
            have hinv' := contract_rect_proj_build_next hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega) hV hmin_V
            exact ih (mX - pV) (by omega) (contractX_ss X pV) (contractY_rect Y L pV)
              hinv' h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3'
          · let X' := contractX_ss X pV
            let Y' := contractY_rect Y L pV
            let mX' := mX - pV
            let mY' := mY - pV
            let L' := mX' - dstar - 1
            let V' := rectV X' dstar (by omega)
            by_cases hbranchC : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ FullMatch1 V' q0
            · rcases fullMatch1_V_min_exists (by rcases hbranchC with ⟨q0, hq1, hqd, hfm⟩; exact ⟨q0, hq1, by dsimp [L', mX'] at *; omega, hfm⟩) with
                ⟨p', hp'_pos, hp'_lt, hV', hmin_V'⟩
              have hp'_le : p' ≤ dstar := by
                rcases hbranchC with ⟨q0, hq1, hqd, hfm⟩
                exact Nat.le_trans (hmin_V' q0 hq1 (by dsimp [L', mX'] at *; omega) hfm) hqd
              exact shortY_caseIII_at_most_three hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega)
                hV hmin_V hp'_pos hp'_le hV' hmin_V' h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
            · -- Branch B
              have hhalf : 2 * pV ≤ L ∨ (L + 1 ≤ 2 * pV ∧ 2 * pV ≤ mY ∧ FullMatch1 Y pV) := by
                by_cases h2p : L + 1 ≤ 2 * pV
                · right
                  by_cases h2pm : 2 * pV ≤ mY
                  · refine ⟨h2p, h2pm, Classical.byContradiction fun hnoYpV => ?_⟩
                    have hex_q0 : ∃ q0, pV ≤ q0 ∧ q0 ≤ mY - pV ∧ FullMatch1 Y q0 :=
                      Classical.byContradiction fun hno => hbranchA ⟨h2p, fun q0 h1 h2 hf => hno ⟨q0, h1, h2, hf⟩⟩
                    rcases hex_q0 with ⟨q0, hq0_ge, hq0_le, hfm_q0⟩
                    have hq0_gt : pV < q0 := Classical.byContradiction fun hle =>
                      hnoYpV ((show q0 = pV by omega) ▸ hfm_q0)
                    have hVq : FullMatch1 V q0 := fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfm_q0
                    have hV'_q0 : FullMatch1 V' (q0 - pV) := fun k hk => by
                      dsimp [V', rectV, X', contractX_ss]
                      have h3 := hV (k + (q0 - pV)) (by dsimp [L', mX', L] at *; omega)
                      have hidx2 : (⟨k + (q0 - pV) + pV, by dsimp [L', mX', L] at *; omega⟩ : Fin L) =
                          ⟨k + q0, by dsimp [L', mX', L] at *; omega⟩ := Fin.ext (by dsimp; omega)
                      have hv1 : V ⟨k, by dsimp [L', mX', L] at *; omega⟩ = V ⟨k + q0, by dsimp [L', mX', L] at *; omega⟩ :=
                        hVq k (by dsimp [L', mX', L] at *; omega)
                      rw [← hidx2] at hv1
                      exact hv1.trans h3.symm
                    exact hbranchC ⟨q0 - pV, by omega, by dsimp [L] at *; omega, hV'_q0⟩
                  · exact False.elim (hbranchA ⟨h2p, fun q0 h1 h2 _ => by omega⟩)
                · left; omega
              have hstar_X : ∀ i : Fin mX, X i = .star ↔ i.val = dstar := fun i => by
                have h := hinv.hstar (.inl i)
                simp only [pairAt, Sum.inl.injEq] at h
                exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
              have hdesc_B : ∀ {c : Fin q}, Blocks2 X Y c → Blocks2 X' Y' c := by
                intro c hb
                rcases contract_rect_basic hinv hmX3 hpV_pos (by dsimp [L] at *; omega) with
                  ⟨hmX', hmY'_lo, hmY'_lt, hstar', hnq', huvz'⟩
                rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
                · rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, hVs, hds, hXc⟩
                  have hs_ge_pV : pV ≤ s := by
                    by_cases hs_lt : s < L
                    · exact hmin_V s hbX.1 hs_lt hVs
                    · dsimp [L] at *; omega
                  by_cases hs_lt_pd : s ≤ pV + dstar
                  · by_cases hs_eq : s = pV
                    · subst s
                      rcases hhalf with hsmall | ⟨_, h2pm, hY_pV⟩
                      · left
                        exact ⟨pV, hpV_pos, by omega, fun j hj => hbX.2.2.1 j (by omega),
                          ⟨dstar, by omega, Or.inl ⟨(hstar_X ⟨dstar, by omega⟩).mpr rfl, hXc⟩⟩⟩
                      · right; right
                        exact ⟨_, shortY_blocks1_pV_descend_of_fullMatch_Y hinv hmX3 hpV_pos hpV_ge
                          (by dsimp [L] at *; omega) h2pm hY_pV hbX⟩
                    · exfalso
                      have hV'_sub : FullMatch1 V' (s - pV) := fun k hk => by
                        dsimp [V', rectV, X', contractX_ss]
                        have h3 := hV (k + (s - pV)) (by dsimp [L', mX', L] at *; omega)
                        have hidx2 : (⟨k + (s - pV) + pV, by dsimp [L', mX', L] at *; omega⟩ : Fin L) =
                            ⟨k + s, by dsimp [L', mX', L] at *; omega⟩ := Fin.ext (by dsimp; omega)
                        have hv1 : V ⟨k, by dsimp [L', mX', L] at *; omega⟩ = V ⟨k + s, by dsimp [L', mX', L] at *; omega⟩ :=
                          hVs k (by dsimp [L', mX', L] at *; omega)
                        rw [← hidx2] at hv1
                        exact hv1.trans h3.symm
                      exact hbranchC ⟨s - pV, by omega, by omega, hV'_sub⟩
                  · have hs_ge_pd : pV + dstar + 1 ≤ s := by omega
                    left
                    have hs_sub_lt : s - pV < mX' := by
                      have hL : L = mX - dstar - 1 := rfl
                      have hm' : mX' = mX - pV := rfl
                      omega
                    refine ⟨s - pV, by omega, hs_sub_lt, ?_, ?_⟩
                    · intro j hj
                      have hrel := hbX.2.2.1 j (by omega)
                      have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
                        have hv := hV (j + (s - pV) - dstar - 1) (by omega)
                        dsimp [V, rectV] at hv
                        have hidx1 : (⟨dstar + 1 + (j + (s - pV) - dstar - 1), by omega⟩ : Fin mX) =
                            ⟨j + (s - pV), by omega⟩ := Fin.ext (by dsimp; omega)
                        have hidx2 : (⟨dstar + 1 + (j + (s - pV) - dstar - 1 + pV), by omega⟩ : Fin mX) =
                            ⟨j + s, by omega⟩ := Fin.ext (by dsimp; omega)
                        rw [hidx1, hidx2] at hv; exact hv.symm
                      dsimp [X', contractX_ss]; rw [← hV_eq]; exact hrel
                    · refine ⟨dstar, by omega, Or.inl ?_⟩
                      dsimp [X', contractX_ss]
                      have hv := hV (s - 1 - pV) (by dsimp [L] at *; omega)
                      dsimp [V, rectV] at hv
                      have hidx1 : (⟨dstar + 1 + (s - 1 - pV), by omega⟩ : Fin mX) = ⟨dstar + (s - pV), by omega⟩ :=
                        Fin.ext (by dsimp; omega)
                      have hidx2 : (⟨dstar + 1 + (s - 1 - pV + pV), by omega⟩ : Fin mX) = ⟨dstar + s, hds⟩ :=
                        Fin.ext (by dsimp; omega)
                      rw [hidx1, hidx2] at hv
                      exact ⟨(hstar_X ⟨dstar, by omega⟩).mpr rfl, hv.trans hXc⟩
                · exact absurd hbY (rect_no_yy (by omega) hinv.hstar)
                · rcases rect_cross_range (by omega) (by omega) hinv.hstar hbC with ⟨hlo, hhi⟩
                  by_cases hpos : 1 ≤ delta
                  · exfalso
                    let hp := pseudoXYPos_of_cross_pos hmX3 hmY_lo hinv.hstar hinv.huvz hpos hhi hbC
                    have hVp : FullMatch1 (rectV X dstar (by omega)) (dstar + 1 - delta.toNat) := fun k hk => by
                      dsimp [rectV]
                      have h := hp.hVfm k (by omega)
                      have hidx : (⟨dstar + 1 + (k + (dstar + 1 - delta.toNat)), by omega⟩ : Fin mX) =
                          ⟨dstar + 1 + k + (dstar + 1 - delta.toNat), by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [hidx]; exact h
                    exact hex_short ⟨_, hp.hq1_1, hp.hq1_d, hVp⟩
                  · let r := (-delta).toNat
                    have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
                    have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
                    rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by dsimp [r] at *; omega) hbC' with
                      ⟨hdr, hYc, _⟩
                    by_cases hr_pV : pV ≤ r
                    · right; right
                      refine ⟨-((r - pV : Nat) : Int), ?_, ?_⟩
                      · intro x hx y hy hrel
                        change pairRel c (X ⟨x, by omega⟩) (contractY_rect Y L pV ⟨y, hy⟩)
                        dsimp [contractY_rect]
                        by_cases hyL' : y < L - pV
                        · simp only [hyL', ↓reduceIte]
                          have hv := hV y (by dsimp [L] at *; omega)
                          dsimp [V, rectV] at hv
                          have h1 := hinv.huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
                          have h2 := hinv.huvz.2 (dstar + 1 + (y + pV)) (by omega) (y + pV) (by omega) (by omega)
                          rw [h1] at hv; rw [h2] at hv; rw [hv]
                          exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
                        · simp only [hyL', ↓reduceIte]
                          exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
                      · refine ⟨dstar, by omega, dstar + r - pV, by dsimp [mY', r] at *; omega, by omega, Or.inl ?_⟩
                        have hst : X' ⟨dstar, by omega⟩ = .star := (hstar_X ⟨dstar, by omega⟩).mpr rfl
                        have hYc' : Y' ⟨dstar + r - pV, by dsimp [mY', r] at *; omega⟩ = .col c := by
                          dsimp [Y', contractY_rect]
                          by_cases hyL' : dstar + r - pV < L - pV
                          · simp only [hyL', ↓reduceIte]
                            have hv := hV (dstar + r - pV) (by dsimp [L] at *; omega)
                            dsimp [V, rectV] at hv
                            have h1 := hinv.huvz.2 (dstar + 1 + (dstar + r - pV)) (by omega)
                              (dstar + r - pV) (by omega) (by omega)
                            have h2 := hinv.huvz.2 (dstar + 1 + (dstar + r - pV + pV)) (by omega)
                              (dstar + r - pV + pV) (by omega) (by omega)
                            have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
                              Fin.ext (by dsimp; omega)
                            rw [h1] at hv; rw [h2, hidx, hYc] at hv
                            exact hv
                          · simp only [hyL', ↓reduceIte]
                            have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ :=
                              Fin.ext (by dsimp; omega)
                            rw [hidx]; exact hYc
                        exact ⟨hst, hYc'⟩
                    · have hrl : dstar + r < L := by dsimp [L] at *; omega
                      rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by omega) hbC' with
                        ⟨_, _, hYfm⟩
                      have hVr : FullMatch1 V (dstar + 1 + r) := fun k hk => by
                        dsimp [V, rectV]
                        have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
                        have h2 := hYfm k (by omega) (by omega)
                        have h3 := hinv.huvz.2 (dstar + 1 + (k + (dstar + 1 + r))) (by omega)
                          (k + (dstar + 1 + r)) (by omega) (by omega)
                        exact h1.trans (h2.trans h3.symm)
                      have hge := hmin_V (dstar + 1 + r) (by omega) (by omega) hVr
                      by_cases hgt_pV : pV < dstar + 1 + r
                      · exfalso
                        have hV'_sub : FullMatch1 V' (dstar + 1 + r - pV) := fun k hk => by
                          dsimp [V', rectV, X', contractX_ss]
                          have h3 := hV (k + (dstar + 1 + r - pV)) (by dsimp [L', mX', L] at *; omega)
                          have hidx2 : (⟨k + (dstar + 1 + r - pV) + pV, by dsimp [L', mX', L] at *; omega⟩ : Fin L) =
                              ⟨k + (dstar + 1 + r), by dsimp [L', mX', L] at *; omega⟩ := Fin.ext (by dsimp; omega)
                          have hv1 : V ⟨k, by dsimp [L', mX', L] at *; omega⟩ =
                              V ⟨k + (dstar + 1 + r), by dsimp [L', mX', L] at *; omega⟩ :=
                            hVr k (by dsimp [L', mX', L] at *; omega)
                          rw [← hidx2] at hv1
                          exact hv1.trans h3.symm
                        exact hbranchC ⟨dstar + 1 + r - pV, by omega, by omega, hV'_sub⟩
                      · have hbX_eq := blocks1_X_of_cross_nonpos_lt_L hmX hmY_lo hinv.hstar hinv.huvz
                          (by dsimp [L] at hrl; omega) hbC'
                        have hpeq : dstar + 1 + r = pV := by omega
                        rw [hpeq] at hbX_eq
                        rcases rect_blocks1_info (by omega) hstar_X hbX_eq with ⟨_, _, _, hX_pV⟩
                        rcases hhalf with hsmall | ⟨_, h2pm, hY_pV⟩
                        · left
                          exact ⟨pV, hpV_pos, by omega, fun j hj => hbX_eq.2.2.1 j (by omega),
                            ⟨dstar, by omega, Or.inl ⟨(hstar_X ⟨dstar, by omega⟩).mpr rfl, hX_pV⟩⟩⟩
                        · right; right
                          exact ⟨_, shortY_blocks1_pV_descend_of_fullMatch_Y hinv hmX3 hpV_pos hpV_ge
                            (by dsimp [L] at *; omega) h2pm hY_pV hbX_eq⟩
              have hinv' := contract_rect_proj_build_next hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega) hV hmin_V
              exact ih (mX - pV) (by omega) X' Y' hinv' h01 h02 h03 h12 h13 h23
                (hdesc_B hb0) (hdesc_B hb1) (hdesc_B hb2) (hdesc_B hb3)
        · exact shortY_no_mid_at_most_three hd1 hmX3 hmY_lo hmY_lt hinv.hstar hinv.huvz
            (fun p hp1 hpd hfm => hex_short ⟨p, hp1, hpd, hfm⟩)
            (fun p hp1 hpm hfm => hex_mid ⟨p, hp1, by dsimp [L]; omega, hfm⟩)
            h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3

theorem rect_shortY_at_most_three {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hinv : RectSingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY < mX)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False :=
  shortY_inv_at_most_three mX X Y
    ⟨hinv.hd1, by have := hinv.hmX; omega, hinv.hmY, hmYX,
     hinv.hstar, hinv.hnq, hinv.huvz, hinv.hreach, hinv.hunreach⟩
    h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3