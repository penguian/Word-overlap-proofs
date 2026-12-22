/-
  Closure of ALL One-Sided (`S ⊆ X ∨ S ⊆ Y`, `?`-free) Configurations in the equal-length blocked-colour bound
  (`1 ≤ d*`, `2*d* + 3 ≤ m`):

    1. `CloseXPair`, `PseudoXYPos`, short-period bucket collapse (`single_star_short_pV_blocks1_eq`),
       and pairwise exclusion (`two_closeXPair_contra`, `short_pV_blk0_closeXPair_contra`,
       `pseudoXYPos_closeXPair_contra`).
    2. State 0 & 2 closure (`rect_shortY_at_most_three`): `OneSidedInv` with `L ≤ mY ≤ mX`
       and `∀ p, 0 < p → p ≤ mY - L → ¬ SelfOverlap Y p`.
    3. State 3 closure (`two_prefix_at_most_three` & `rect_longY_sub2_at_most_three`):
       `OneSidedInv` with `mX < mY` and `pY ∈ (mY - L, mY - d* - 2]`.
    4. Master theorem `one_sided_at_most_three`: no `?`-free one-sided counterexample to
       `EqLenBlockedBoundAt m dstar` exists.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.OneSidedReduce

namespace WordOverlapProofs.Pair

private abbrev pairRel {q : Nat} (c : Fin q) (a b : MaskedSym q) : Prop :=
  a ≠ .hole ∧ b ≠ .hole ∧ (a = b ∨ (a = .target ∧ b = .col c) ∨ (a = .col c ∧ b = .target))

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

private theorem fine_wilf_pred_eq {n q p q' : Nat}
    (W : MaskedWord n q) (hp : 0 < p) (hq : 0 < q') (hp_le : p ≤ n) (hq_le : q' ≤ n)
    (hsum : p + q' ≤ n + Nat.gcd p q')
    (hWp : SelfOverlap W p) (hWq : SelfOverlap W q') :
    W ⟨p - 1, by omega⟩ = W ⟨q' - 1, by omega⟩ := by
  let g := Nat.gcd p q'
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left q' hp
  have hfw := fullMatch1_fine_wilf hWp hWq hp hq (by omega)
  have hg_le_p : g ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q')
  have hg_le_q : g ≤ q' := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q')
  have hmp : (p - 1) % g = g - 1 := pred_mod_gcd_eq hp hg0 (Nat.gcd_dvd_left p q')
  have hmq : (q' - 1) % g = g - 1 := pred_mod_gcd_eq hq hg0 (Nat.gcd_dvd_right p q')
  have h1 := period_on_fin_eq_mod hg0 (by omega) W hfw (p - 1) (by omega)
  have h2 := period_on_fin_eq_mod hg0 (by omega) W hfw (q' - 1) (by omega)
  have hidx : (⟨(p - 1) % g, by have := Nat.mod_lt (p - 1) hg0; omega⟩ : Fin n) =
      ⟨(q' - 1) % g, by have := Nat.mod_lt (q' - 1) hg0; omega⟩ :=
    Fin.ext (by dsimp; rw [hmp, hmq])
  rw [h1, hidx, ← h2]

private theorem add_mod_mod_r_oc {a b n : Nat} : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### Part 1: `CloseXPair`, `PseudoXYPos`, and Short-Period Collapse -/

/-- Shared suffix `V = X[d* + 1 .. mX - 1]` of length `L = mX - d* - 1`. -/
def rectV {mX q : Nat} (X : MaskedWord mX q) (dstar : Nat) (hm : dstar + 1 ≤ mX) :
    MaskedWord (mX - dstar - 1) q :=
  fun k => X ⟨dstar + 1 + k.val, by omega⟩

def prefX {mX q : Nat} (X : MaskedWord mX q) (dstar L : Nat) (hL : dstar + 1 + L ≤ mX) :
    MaskedWord (dstar + 1 + L) q :=
  fun k => X ⟨k.val, by omega⟩

theorem prefX_star {mX q dstar L : Nat} {X : MaskedWord mX q} (hL : dstar + 1 + L ≤ mX)
    (hstar : ∀ i : Fin mX, X i = .target ↔ i.val = dstar) :
    ∀ i : Fin (dstar + 1 + L), prefX X dstar L hL i = .target ↔ i.val = dstar := fun i => by
  dsimp [prefX]
  exact hstar ⟨i.val, by omega⟩

private theorem fullMatch1_V_of_cross_pos {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {delta : Int}
    (hmX3 : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hd_ge : (dstar : Int) + 2 ≤ delta) (hfc : CrossOverlap X Y delta) :
    SelfOverlap (rectV X dstar (by omega)) (delta - ((dstar : Int) + 1)).toNat := by
  intro k hk; dsimp [rectV]
  exact (huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)).trans
    (hfc.2 (dstar + 1 + (k + (delta - ((dstar : Int) + 1)).toNat)) (by omega) k (by omega) (by omega)).symm

private theorem hstar_X_of_hstar {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmX3 : 2 * dstar + 3 ≤ mX)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩) :
    ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
  have h := hstar (.inl i); simp only [pairAt, Sum.inl.injEq] at h
  exact ⟨fun hs => congrArg Fin.val (h.mp hs), fun hv => h.mpr (Fin.ext hv)⟩

theorem rect_no_yy {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmX : dstar < mX)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, hmX⟩)
    {c : Fin q} {s : Nat} : ¬ SelfBlocks Y c s := by
  intro hbY
  rcases blocks1_exists_star hbY with ⟨j, hjst⟩
  have := (hstar (.inr j)).mp hjst
  cases this

theorem rect_blocks1_info {mX q dstar s : Nat} {X : MaskedWord mX q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    {c : Fin q} (hb : SelfBlocks X c s) :
    s ≤ mX - 1 - dstar ∧
    SelfOverlap (rectV X dstar (by omega)) s ∧
    ∃ hds : dstar + s < mX, X ⟨dstar + s, hds⟩ = .col c := by
  have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => by
    have h := (hstar_X i).mp hi
    unfold posDist
    omega
  have hs_le : s ≤ mX - 1 - dstar := blocks1_le_sub_dstar hb hminX
  have hds : dstar + s < mX := by omega
  have hV : SelfOverlap (rectV X dstar (by omega)) s := by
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
      have hdst : X ⟨dstar, by omega⟩ = .target := (hstar_X ⟨dstar, by omega⟩).mpr rfl
      rw [hdst] at hrel
      rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
      · have hst := (hstar_X ⟨dstar + s, hds⟩).mp heq.symm
        dsimp at hst
        have hs0 := hb.1
        omega
      · exact hc
      · exact absurd hc MaskedSym.target_ne_col
  exact ⟨hs_le, hV, hds, hXcol⟩

theorem rect_cross_range {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmX : dstar < mX) (hmY : dstar < mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, hmX⟩)
    {c : Fin q} {delta : Int} (hbC : CrossBlocks X Y c delta) :
    -((mY - 1 - dstar : Nat) : Int) ≤ delta ∧ delta ≤ (dstar : Int) := by
  rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · have hxd : x = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hx⟩)).mp hst))
    have hx_le : y ≤ mY - 1 := by omega
    omega
  · cases (hstar (.inr ⟨y, hy⟩)).mp hst

theorem rect_cross_nonpos_info {mX mY q dstar r : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    {c : Fin q} (hr_le : r ≤ mY - 1 - dstar)
    (hbC : CrossBlocks X Y c (-(r : Int))) :
    dstar + r < mY ∧
    Y ⟨dstar + r, by omega⟩ = .col c ∧
    (∀ (k : Nat) (hk1 : k + (dstar + 1 + r) < mY), k + (dstar + 1) < mX →
      Y ⟨k, by omega⟩ = Y ⟨k + (dstar + 1 + r), hk1⟩) := by
  have hdr : dstar + r < mY := by omega
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target := by
    intro x hx hxm hst
    have := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst))
    dsimp at this; exact hx this
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .target := fun y hy hst => by
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  have hYc : Y ⟨dstar + r, hdr⟩ = .col c := by
    have hrel := (hbC.1 dstar (by omega) (dstar + r) hdr (by omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .target := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd heq.symm (hY_ns _ hdr)
    · exact hc
    · exact absurd hc MaskedSym.target_ne_col
  have hfm : ∀ (k : Nat) (hk1 : k + (dstar + 1 + r) < mY) (_hk2 : k + (dstar + 1) < mX),
      Y ⟨k, by omega⟩ = Y ⟨k + (dstar + 1 + r), hk1⟩ := by
    intro k hky hkx
    have heq1 := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have hrel := (hbC.1 (dstar + 1 + k) (by omega) (k + (dstar + 1 + r)) hky (by omega)).2.2
    have heq2 : X ⟨dstar + 1 + k, by omega⟩ = Y ⟨k + (dstar + 1 + r), hky⟩ :=
      pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hky) hrel
    exact heq1.symm.trans heq2
  exact ⟨hdr, hYc, hfm⟩

theorem blocksCross_XV_of_blocks1_oc {mX q dstar s : Nat} {X : MaskedWord mX q}
    {c : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hs_lo : dstar + 1 ≤ s) (_hs_hi : s ≤ mX - 1 - dstar)
    (hb : SelfBlocks X c s) :
    CrossBlocks X (rectV X dstar (by omega)) c (-((s - dstar - 1 : Nat) : Int)) := by
  rcases rect_blocks1_info hm hstar_X hb with ⟨_, _, hds, hXc⟩
  constructor
  · intro x hx y hy hrel
    have hxs : x + s < mX := by omega
    have hidx : (⟨dstar + 1 + y, by omega⟩ : Fin mX) = ⟨x + s, hxs⟩ := Fin.ext (by dsimp; omega)
    dsimp [rectV]; rw [hidx]; exact hb.2.2.1 x hxs
  · refine ⟨dstar, by omega, s - 1, by omega, by omega, Or.inl ?_⟩
    have hdst : X ⟨dstar, by omega⟩ = .target := (hstar_X ⟨dstar, by omega⟩).mpr rfl
    have hidx : (⟨dstar + 1 + (s - 1), by omega⟩ : Fin mX) = ⟨dstar + s, hds⟩ := Fin.ext (by dsimp; omega)
    dsimp [rectV]; rw [hidx]; exact ⟨hdst, hXc⟩

private theorem fullMatch1_V_of_cross_nonpos {mX mY q dstar r : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    (hmX3 : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hrl : dstar + 1 + r < mX - dstar - 1) (hbC : CrossBlocks X Y c (-(r : Int))) :
    SelfOverlap (rectV X dstar (by omega)) (dstar + 1 + r) := by
  rcases rect_cross_nonpos_info (by omega) hmY_lo hstar huvz (by omega) hbC with ⟨_, _, hYfm⟩
  intro k hk; dsimp [rectV]
  exact (huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)).trans
    ((hYfm k (by omega) (by omega)).trans
      (huvz.2 (dstar + 1 + (k + (dstar + 1 + r))) (by omega) (k + (dstar + 1 + r)) (by omega) (by omega)).symm)

theorem blocks1_X_of_cross_nonpos_lt_L {mX mY q dstar r : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    {c : Fin q} (hr_lt : dstar + 1 + r ≤ mX - dstar - 1)
    (hbC : CrossBlocks X Y c (-(r : Int))) :
    SelfBlocks X c (dstar + 1 + r) := by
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
  have hj_nq : X ⟨j, by omega⟩ ≠ .hole := (hbC.1 j (by omega) (j + r) hjs_y (by omega)).1
  have hjs_nq : X ⟨j + s, hj⟩ ≠ .hole := by
    have heq := huvz.2 (j + s) hj (j + r) hjs_y (by dsimp [s]; omega)
    rw [heq]; exact (hbC.1 j (by omega) (j + r) hjs_y (by omega)).2.1
  refine ⟨hj_nq, hjs_nq, ?_⟩
  have heq := huvz.2 (j + s) hj (j + r) hjs_y (by dsimp [s]; omega)
  rw [heq]
  exact (hbC.1 j (by omega) (j + r) hjs_y (by omega)).2.2

/-- A close `X`-pair extracted purely from `X = U · * · V`. -/
structure CloseXPair {mX q : Nat} (X : MaskedWord mX q) (dstar p : Nat)
    (ca cb : Fin q) : Prop where
  hp1 : 1 ≤ p
  hpd : p ≤ dstar
  hm : 2 * dstar + 2 ≤ mX
  hU : ∀ (x : Nat) (hx : x + p < dstar), X ⟨x, by omega⟩ = X ⟨x + p, by omega⟩
  hca : X ⟨dstar - p, by omega⟩ = .col ca
  hUV : ∀ (k : Nat) (hk : k + 1 < p), X ⟨dstar + 1 - p + k, by omega⟩ = X ⟨dstar + 1 + k, by omega⟩
  hcb : X ⟨dstar + p, by omega⟩ = .col cb

theorem closeXPair_of_cross_XY {mX mY q dstar r₁ r₂ : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {ca cb : Fin q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hr12 : r₁ < r₂) (hr2_le : r₂ ≤ mY - 1 - dstar) (hdiff : r₂ - r₁ ≤ dstar)
    (hb1 : CrossBlocks X Y ca (-(r₁ : Int))) (hb2 : CrossBlocks X Y cb (-(r₂ : Int))) :
    CloseXPair X dstar (r₂ - r₁) ca cb := by
  have hi1 := rect_cross_nonpos_info hmX hmY hstar huvz (by omega) hb1
  have hi2 := rect_cross_nonpos_info hmX hmY hstar huvz hr2_le hb2
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target := fun x hx hxm hst =>
    hx (by have := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst)); dsimp at this; exact this)
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .target := fun y hy hst => by
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  refine ⟨by omega, hdiff, hmX, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxr2 : x + r₂ < mY := by omega
    exact (pairRel_eq_of_nonstar (hX_ns x (by omega) _) (hY_ns _ hxr2)
        (hb2.1 x (by omega) (x + r₂) hxr2 (by omega)).2.2).trans
      (pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hxr2)
        (hb1.1 (x + (r₂ - r₁)) (by omega) (x + r₂) hxr2 (by omega)).2.2).symm
  · exact (pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hi1.1)
      (hb2.1 (dstar - (r₂ - r₁)) (by omega) (dstar + r₁) hi1.1 (by omega)).2.2).trans hi1.2.1
  · intro k hk
    have hyr1 : dstar + 1 + k + r₁ < mY := by omega
    exact (pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hyr1)
        (hb2.1 (dstar + 1 - (r₂ - r₁) + k) (by omega) (dstar + 1 + k + r₁) hyr1 (by omega)).2.2).trans
      (pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hyr1)
        (hb1.1 (dstar + 1 + k) (by omega) (dstar + 1 + k + r₁) hyr1 (by omega)).2.2).symm
  · exact (pairRel_eq_of_nonstar (hX_ns _ (by omega) _) (hY_ns _ hi2.1)
      (hb1.1 (dstar + (r₂ - r₁)) (by omega) (dstar + r₂) hi2.1 (by omega)).2.2).trans hi2.2.1

theorem closeXPair_of_blocks1 {mX q dstar s₁ s₂ : Nat} {X : MaskedWord mX q}
    {ca cb : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hs1_ge : dstar + 1 ≤ s₁) (hs12 : s₁ < s₂) (hs2_le : s₂ ≤ mX - 1 - dstar)
    (hdiff : s₂ - s₁ ≤ dstar)
    (hb1 : SelfBlocks X ca s₁) (hb2 : SelfBlocks X cb s₂) :
    CloseXPair X dstar (s₂ - s₁) ca cb := by
  have hstV : ∀ u : PairPos mX (mX - dstar - 1),
      pairAt X (rectV X dstar (by omega)) u = .target ↔ u = .inl ⟨dstar, by omega⟩ := fun u => by
    cases u with
    | inl i => simpa [pairAt, Sum.inl.injEq, Fin.ext_iff] using hstar_X i
    | inr y =>
      refine ⟨fun h => ?_, fun h => by cases h⟩
      have := (hstar_X ⟨dstar + 1 + y.val, by omega⟩).mp h; dsimp at this; omega
  have huvzV : CrossOverlap X (rectV X dstar (by omega)) ((dstar : Int) + 1) :=
    ⟨fun _ => by omega, fun x hx y hy hrel => by
      dsimp [rectV]; exact congrArg X (Fin.ext (by dsimp; omega))⟩
  have h := closeXPair_of_cross_XY hm (Nat.le_refl _) hstV huvzV (by omega) (by omega) (by omega)
    (blocksCross_XV_of_blocks1_oc hm hstar_X hs1_ge (by omega) hb1)
    (blocksCross_XV_of_blocks1_oc hm hstar_X (by omega) hs2_le hb2)
  exact (show s₂ - dstar - 1 - (s₁ - dstar - 1) = s₂ - s₁ by omega) ▸ h

theorem closeXPair_pref {mX q dstar L p : Nat} {X : MaskedWord mX q}
    {ca cb : Fin q} (hL : dstar + 1 + L ≤ mX) (hd1 : 2 * dstar + 2 ≤ dstar + 1 + L)
    (hp : CloseXPair (prefX X dstar L hL) dstar p ca cb) :
    CloseXPair X dstar p ca cb :=
  ⟨hp.hp1, hp.hpd, by omega,
   fun x hx => hp.hU x hx, hp.hca, fun k hk => hp.hUV k hk, hp.hcb⟩

theorem two_closeXPair_contra {mX q dstar p t : Nat} {X : MaskedWord mX q}
    {c₁ c₂ c₃ c₄ : Fin q}
    (hp : CloseXPair X dstar p c₁ c₂)
    (ht : CloseXPair X dstar t c₃ c₄) :
    c₁ = c₃ ∨ c₂ = c₃ ∨ c₁ = c₄ := by
  have hp1 := hp.hp1; have hpd := hp.hpd; have hm := hp.hm
  have ht1 := ht.hp1; have htd := ht.hpd
  by_cases hpt : p = t
  · subst t; exact Or.inl (MaskedSym.col_inj (hp.hca.symm.trans ht.hca))
  · by_cases hlt : p < t
    · have h1 := ht.hca
      have h2 := hp.hU (dstar - t) (by omega)
      have h3 := ht.hUV (p - 1) (by omega)
      have hidx : (⟨dstar - t + p, by omega⟩ : Fin mX) =
          ⟨dstar + 1 - t + (p - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (p - 1), by omega⟩ : Fin mX) = ⟨dstar + p, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h3, hidx2, hp.hcb] at h2
      exact Or.inr (Or.inl (MaskedSym.col_inj (h2.symm.trans h1)))
    · have htl : t < p := by omega
      have h1 := hp.hca
      have h2 := ht.hU (dstar - p) (by omega)
      have h3 := hp.hUV (t - 1) (by omega)
      have hidx : (⟨dstar - p + t, by omega⟩ : Fin mX) =
          ⟨dstar + 1 - p + (t - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (t - 1), by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h3, hidx2, ht.hcb] at h2
      exact Or.inr (Or.inr (MaskedSym.col_inj (h1.symm.trans h2)))

/-- When `V = rectV X dstar` has short minimal period `1 ≤ p₀ ≤ d*`, EVERY `SelfBlocks X c s`
    forces `X[d* - p₀] = .col c` and `X[d* - p₀ + j] = V[(s - 1 + j) % p₀]` for all `j < p₀`. -/
theorem single_star_short_pV_blocks1_eq {mX q dstar p₀ s : Nat} {X : MaskedWord mX q}
    {c : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hp0_1 : 1 ≤ p₀) (hp0_d : p₀ ≤ dstar)
    (hV : SelfOverlap (rectV X dstar (by omega)) p₀)
    (hmin : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → p₀ ≤ r)
    (hb : SelfBlocks X c s) :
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
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target := fun x hx hxm hst =>
    hx ((hstar_X ⟨x, hxm⟩).mp hst)
  have hXd_col : X ⟨dstar - p₀, by omega⟩ = .col c := by
    by_cases hs_eq : s = p₀
    · subst s
      have hrel := (hb.2.2.1 (dstar - p₀) (by omega)).2.2
      have hdst : X ⟨dstar - p₀ + p₀, by omega⟩ = .target := by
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

theorem short_pV_blk0_closeXPair_contra {mX q dstar p₀ t s : Nat} {X : MaskedWord mX q}
    {ca cb cc : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hp0_1 : 1 ≤ p₀) (hp0_d : p₀ ≤ dstar)
    (hV : SelfOverlap (rectV X dstar (by omega)) p₀)
    (hmin : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → p₀ ≤ r)
    (hb : SelfBlocks X ca s)
    (ht : CloseXPair X dstar t cb cc) :
    ca = cb ∨ ca = cc ∨ cb = cc := by
  have hinfo := single_star_short_pV_blocks1_eq hm hstar_X hp0_1 hp0_d hV hmin hb
  have ht1 := ht.hp1; have htd := ht.hpd
  by_cases htp : t = p₀
  · subst t; exact Or.inl (MaskedSym.col_inj (hinfo.2.2.1.symm.trans ht.hca))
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
      exact Or.inr (Or.inl (MaskedSym.col_inj (h2.trans (h4.trans ht.hcb))))
    · have hlt : t < p₀ := by omega
      let v : Fin p₀ → MaskedSym q := fun r => rectV X dstar (by omega) ⟨r.val, by omega⟩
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
      · exact Or.inl (MaskedSym.col_inj (hc3.symm.trans (h.trans hcb_eq)))
      · exact Or.inr (Or.inl (MaskedSym.col_inj (hc3.symm.trans (h.trans hcc_eq))))
      · exact Or.inr (Or.inr (MaskedSym.col_inj (hcb_eq.symm.trans (h.trans hcc_eq))))

/-- Positive cross-shift / `V`-prefix witness `(q₁, c)`:
    `V₂` (prefix of `V` of length `L₂ ≥ d* + 2`) has period `q₁ ∈ [1, d*]`, `V₂[q₁ - 1] = .col c`,
    and `U[d* + 1 - q₁ + j] = V₂[j]` for `j + 1 < q₁`. -/
structure PseudoXYPos {mX q : Nat} (X : MaskedWord mX q) (L₂ dstar : Nat)
    (c : Fin q) (q₁ : Nat) : Prop where
  hq1_1 : 1 ≤ q₁
  hq1_d : q₁ ≤ dstar
  hL2 : dstar + 2 ≤ L₂
  hL2_m : dstar + 1 + L₂ ≤ mX
  hVc : X ⟨dstar + q₁, by omega⟩ = .col c
  hVfm : ∀ (k : Nat) (hk : k + q₁ < L₂), X ⟨dstar + 1 + k, by omega⟩ = X ⟨dstar + 1 + k + q₁, by omega⟩
  hUV : ∀ (j : Nat) (hj : j + 1 < q₁), X ⟨dstar + 1 - q₁ + j, by omega⟩ = X ⟨dstar + 1 + j, by omega⟩

theorem pseudoXYPos_of_cross_pos {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c : Fin q} {delta : Int}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hpos : 1 ≤ delta) (hle : delta ≤ (dstar : Int))
    (hbC : CrossBlocks X Y c delta) :
    PseudoXYPos X (mX - dstar - 1) dstar c (dstar + 1 - delta.toNat) := by
  let q₁ := dstar + 1 - delta.toNat
  have hq1_1 : 1 ≤ q₁ := by dsimp [q₁]; omega
  have hq1_d : q₁ ≤ dstar := by dsimp [q₁]; omega
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .target := fun y hy hst => by
    cases (hstar (.inr ⟨y, hy⟩)).mp hst
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target := by
    intro x hx hxm hst
    exact hx (congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst)))
  have hYc : Y ⟨q₁ - 1, by omega⟩ = .col c := by
    have hrel := (hbC.1 dstar (by omega) (q₁ - 1) (by omega) (by dsimp [q₁]; omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .target := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd heq.symm (hY_ns _ _)
    · exact hc
    · exact absurd hc MaskedSym.target_ne_col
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
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY : mX < mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (_hpY_hi : pY ≤ mY - dstar - 2) (hfmY : SelfOverlap Y pY)
    (hL2 : dstar + 2 ≤ mY - pY) (hL2_lt : mY - pY < mX - dstar - 1)
    (hr_lo : pY - dstar ≤ r) (hr_lt : r < pY) (hr_le : r ≤ mY - 1 - dstar)
    (hbC : CrossBlocks X Y c (-(r : Int))) :
    PseudoXYPos X (mY - pY) dstar c (dstar + 1 - (pY - r)) := by
  let L₂ := mY - pY
  let q_t := dstar + 1 - (pY - r)
  have hqt1 : 1 ≤ q_t := by dsimp [q_t]; omega
  have hqtd : q_t ≤ dstar := by dsimp [q_t]; omega
  rcases rect_cross_nonpos_info (by omega) (by omega) hstar huvz hr_le hbC with ⟨hdr, hYc, _⟩
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target := by
    intro x hx hxm hst
    exact hx (congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hxm⟩)).mp hst)))
  have hY_ns : ∀ (y : Nat) (hy : y < mY), Y ⟨y, hy⟩ ≠ .target := fun y hy hst => by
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

theorem pseudoXYPos_at_most_one {mX q L₂ L₂' dstar q₁ q₂ : Nat} {X : MaskedWord mX q}
    {c₁ c₂ : Fin q}
    (hp1 : PseudoXYPos X L₂ dstar c₁ q₁)
    (hp2 : PseudoXYPos X L₂' dstar c₂ q₂) :
    c₁ = c₂ := by
  by_cases hq : q₁ = q₂
  · subst q₂; exact MaskedSym.col_inj (hp1.hVc.symm.trans hp2.hVc)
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
    let W : MaskedWord (b - 1) q := fun k => X ⟨dstar + 1 + k.val, by omega⟩
    have hWa : SelfOverlap W a := fun k hk => by
      dsimp [W]
      have h := ha.hVfm k (by omega)
      have hidx : (⟨dstar + 1 + (k + a), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact h
    have hWba : SelfOverlap W (b - a) := fun k hk => by
      dsimp [W]
      have h1 := (ha.hUV k (by omega)).symm
      have h2 := hb.hUV (k + (b - a)) (by omega)
      have hidx1 : (⟨dstar + 1 - b + (k + (b - a)), by omega⟩ : Fin mX) =
          ⟨dstar + 1 - a + k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨dstar + 1 + (k + (b - a)), by omega⟩ : Fin mX) =
          ⟨dstar + 1 + k + (b - a), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at h2
      rw [h1, h2, hidx2]
    have hW1 : W ⟨a - 1, by omega⟩ = .col ca := by
      dsimp [W]
      have hidx : (⟨dstar + 1 + (a - 1), by omega⟩ : Fin mX) = ⟨dstar + a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact ha.hVc
    have hW2 : W ⟨b - a - 1, by omega⟩ = .col cb := by
      dsimp [W]
      have h1 := ha.hVfm (b - a - 1) (by omega)
      have hidx : (⟨dstar + 1 + (b - a - 1) + a, by omega⟩ : Fin mX) = ⟨dstar + b, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hb.hVc] at h1
      exact h1
    have heq := fine_wilf_pred_eq W ha1 (by omega) (by omega) (by omega)
      (by have := Nat.gcd_pos_of_pos_left (b - a) ha1; omega) hWa hWba
    rw [hW1, hW2] at heq
    exact MaskedSym.col_inj heq

theorem pseudoXYPos_closeXPair_contra {mX q L₂ dstar q₁ t : Nat} {X : MaskedWord mX q}
    {c₁ c₂ c₃ : Fin q}
    (hp : PseudoXYPos X L₂ dstar c₁ q₁)
    (ht : CloseXPair X dstar t c₂ c₃) :
    c₁ = c₃ ∨ c₂ = c₃ := by
  have hq1 := hp.hq1_1; have hqd := hp.hq1_d
  have hL2 := hp.hL2; have hLm := hp.hL2_m
  have ht1 := ht.hp1; have htd := ht.hpd; have hm := ht.hm
  by_cases hqt : q₁ = t
  · subst t
    exact Or.inl (MaskedSym.col_inj (hp.hVc.symm.trans ht.hcb))
  · by_cases hlt : q₁ < t
    · let W : MaskedWord (t - 1) q := fun k => X ⟨dstar + 1 + k.val, by omega⟩
      have hWq : SelfOverlap W q₁ := fun k hk => by
        dsimp [W]
        have h := hp.hVfm k (by omega)
        have hidx : (⟨dstar + 1 + (k + q₁), by omega⟩ : Fin mX) = ⟨dstar + 1 + k + q₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact h
      have hWtq : SelfOverlap W (t - q₁) := fun k hk => by
        dsimp [W]
        have h1 := (hp.hUV k (by omega)).symm
        have h2 := ht.hUV (k + (t - q₁)) (by omega)
        have hidx1 : (⟨dstar + 1 - t + (k + (t - q₁)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 - q₁ + k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨dstar + 1 + (k + (t - q₁)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 + k + (t - q₁), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at h2
        rw [h1, h2, hidx2]
      have hW1 : W ⟨q₁ - 1, by omega⟩ = .col c₁ := by
        dsimp [W]
        have hidx : (⟨dstar + 1 + (q₁ - 1), by omega⟩ : Fin mX) = ⟨dstar + q₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hp.hVc
      have hW2 : W ⟨t - q₁ - 1, by omega⟩ = .col c₃ := by
        dsimp [W]
        have h1 := hp.hVfm (t - q₁ - 1) (by omega)
        have hidx : (⟨dstar + 1 + (t - q₁ - 1) + q₁, by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, ht.hcb] at h1
        exact h1
      have heq := fine_wilf_pred_eq W hq1 (by omega) (by omega) (by omega)
        (by have := Nat.gcd_pos_of_pos_left (t - q₁) hq1; omega) hWq hWtq
      rw [hW1, hW2] at heq
      exact Or.inl (MaskedSym.col_inj heq)
    · have htl : t < q₁ := by omega
      let W : MaskedWord (q₁ - 1) q := fun k => X ⟨dstar + 1 + k.val, by omega⟩
      have hWt : SelfOverlap W t := fun k hk => by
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
      have hWqt : SelfOverlap W (q₁ - t) := fun k hk => by
        dsimp [W]
        have h1 := (ht.hUV k (by omega)).symm
        have h2 := hp.hUV (k + (q₁ - t)) (by omega)
        have hidx1 : (⟨dstar + 1 - q₁ + (k + (q₁ - t)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 - t + k, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨dstar + 1 + (k + (q₁ - t)), by omega⟩ : Fin mX) =
            ⟨dstar + 1 + k + (q₁ - t), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at h2
        rw [h1, h2, hidx2]
      have hW1 : W ⟨q₁ - t - 1, by omega⟩ = .col c₂ := by
        dsimp [W]
        have h1 := hp.hUV (q₁ - t - 1) (by omega)
        have hidx : (⟨dstar + 1 - q₁ + (q₁ - t - 1), by omega⟩ : Fin mX) = ⟨dstar - t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, ht.hca] at h1
        exact h1.symm
      have hW2 : W ⟨t - 1, by omega⟩ = .col c₃ := by
        dsimp [W]
        have hidx : (⟨dstar + 1 + (t - 1), by omega⟩ : Fin mX) = ⟨dstar + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact ht.hcb
      have heq := fine_wilf_pred_eq W (by omega) ht1 (by omega) (by omega)
        (by have := Nat.gcd_pos_of_pos_left t (by omega : 0 < q₁ - t); omega) hWqt hWt
      rw [hW1, hW2] at heq
      exact Or.inr (MaskedSym.col_inj heq)

theorem pseudoXYPos_eq_of_blocks1_window {mX q L₂ dstar q₁ p₁ s : Nat}
    {X : MaskedWord mX q} {c_pos c : Fin q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hp : PseudoXYPos X L₂ dstar c_pos q₁)
    (hL2_le : L₂ ≤ mX - dstar - 1)
    (hb : SelfBlocks X c s)
    (hp1_fm : p₁ = 0 ∨ SelfOverlap (rectV X dstar (by omega)) p₁)
    (hs_lo : p₁ + q₁ ≤ s) (hs_hi : s ≤ p₁ + L₂) :
    c = c_pos := by
  have hq1 := hp.hq1_1; have hqd := hp.hq1_d
  have hL2 := hp.hL2; have hLm := hp.hL2_m
  rcases rect_blocks1_info hm hstar_X hb with ⟨hs_le, _, hds, hXc⟩
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target := fun x hx hxm hst =>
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
  let V₂ : MaskedWord L₂ q := fun i => X ⟨dstar + 1 + i.val, by omega⟩
  have hV2_fm : SelfOverlap V₂ q₁ := fun i hi => by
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
  let h : Fin q₁ → MaskedSym q := fun j => V₂ ⟨j.val, by omega⟩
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
    exact (MaskedSym.col_inj hcol_c).symm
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
    exact MaskedSym.col_inj hbrk

theorem short_two_prefix_blocks1_eq {mX q dstar L_lo L_hi p_hi s₀ : Nat}
    {X : MaskedWord mX q} {c₀ c₁ : Fin q}
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hL_lo : dstar + 1 ≤ L_lo) (hL_le : L_lo ≤ L_hi) (hL_hi : dstar + 1 + L_hi ≤ mX)
    (_hp_1 : 1 ≤ p_hi) (hp_d : p_hi ≤ dstar)
    (hV_hi : SelfOverlap (rectV (prefX X dstar L_hi hL_hi) dstar (by omega)) p_hi)
    (hs0_ge : dstar + 1 ≤ s₀)
    (hb_lo : SelfBlocks (prefX X dstar L_lo (by omega)) c₀ s₀)
    (hXc1 : X ⟨dstar - p_hi, by omega⟩ = .col c₁) :
    c₀ = c₁ := by
  have hstar_lo : ∀ i : Fin (dstar + 1 + L_lo),
      prefX X dstar L_lo (by omega) i = .target ↔ i.val = dstar := prefX_star (by omega) hstar_X
  rcases rect_blocks1_info (by omega) hstar_lo hb_lo with ⟨hs0_le, _, hds0, hXc0⟩
  have hrel := (hb_lo.2.2.1 (dstar - p_hi) (by omega)).2.2
  have hX_ns : ∀ (x : Nat) (hx : x ≠ dstar) (hxm : x < mX), X ⟨x, hxm⟩ ≠ .target := fun x hx hxm hst =>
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
  have heq : .col c₁ = (.col c₀ : MaskedSym q) := hXc1.symm.trans (hXeq.trans (hv.trans hXc0))
  exact (MaskedSym.col_inj heq).symm

/-! ### Part 2: State 2 Closure (`rect_shortY_at_most_three`) -/

theorem single_star_no_xx_short_oc {mX q dstar p : Nat} {X : MaskedWord mX q}
    (hm : 2 * dstar + 2 ≤ mX)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hp0 : 0 < p) (_hpm : p < mX) (hfm : SelfOverlap X p) :
    mX - dstar ≤ p := by
  apply Classical.byContradiction
  intro hlt
  have heq := hfm dstar (by omega)
  have hdst : X ⟨dstar, by omega⟩ = .target := (hstar_X ⟨dstar, by omega⟩).mpr rfl
  rw [hdst] at heq
  have := (hstar_X ⟨dstar + p, by omega⟩).mp heq.symm
  dsimp at this; omega

theorem fullMatch1_V_of_lt_L_oc {mX mY q dstar p : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmX : 2 * dstar + 2 ≤ mX) (hmY : mX - dstar - 1 ≤ mY)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hfmY : SelfOverlap Y p) :
    SelfOverlap (rectV X dstar (by omega)) p := fun k hk => by
  dsimp [rectV]
  have h1 := huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
  have h2 := huvz.2 (dstar + 1 + (k + p)) (by omega) (k + p) (by omega) (by omega)
  exact h1.trans ((hfmY k (by omega)).trans h2.symm)

theorem fullMatch1_rectV_contract_sub {mX q dstar L p q0 : Nat} {X : MaskedWord mX q}
    (hL : dstar + 1 + L ≤ mX) (hp_le : p ≤ L)
    (hVp : SelfOverlap (rectV (prefX X dstar L hL) dstar (by omega)) p)
    (hp_lt : p < q0) (_hq0_lt : q0 < L)
    (hVq : SelfOverlap (rectV (prefX X dstar L hL) dstar (by omega)) q0) :
    SelfOverlap (rectV (prefX X dstar (L - p) (by omega)) dstar (by omega)) (q0 - p) := by
  intro k hk
  dsimp [rectV, prefX]
  have h1 := hVq k (by omega)
  have h2 := hVp (k + (q0 - p)) (by omega)
  dsimp [rectV, prefX] at h1 h2
  have hidx1 : (⟨dstar + 1 + (k + (q0 - p) + p), by omega⟩ : Fin mX) =
      ⟨dstar + 1 + (k + q0), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx1] at h2
  rw [h1, ← h2]

private theorem rect_no_cross_pos_of_no_short {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q} {delta : Int}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hno_short : ∀ p, 1 ≤ p → p ≤ dstar → ¬ SelfOverlap (rectV X dstar (by omega)) p)
    (hpos : 1 ≤ delta) (hhi : delta ≤ (dstar : Int))
    (hbC : CrossBlocks X Y c delta) : False := by
  let hp := pseudoXYPos_of_cross_pos hmX hmY_lo hstar huvz hpos hhi hbC
  have hVp : SelfOverlap (rectV X dstar (by omega)) (dstar + 1 - delta.toNat) := fun k hk => by
    dsimp [rectV]
    have h := hp.hVfm k (by omega)
    have hidx : (⟨dstar + 1 + (k + (dstar + 1 - delta.toNat)), by omega⟩ : Fin mX) =
        ⟨dstar + 1 + k + (dstar + 1 - delta.toNat), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact h
  exact hno_short _ hp.hq1_1 hp.hq1_d hVp

private theorem contractX_blocks1_descend {mX q dstar pV s : Nat}
    {X : MaskedWord mX q} {c : Fin q}
    (hmX3 : 2 * dstar + 3 ≤ mX) (_hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hs_ge : pV + dstar + 1 ≤ s) (hs_le : s ≤ mX - 1 - dstar)
    (hXc : X ⟨dstar + s, by omega⟩ = .col c)
    (hbX : SelfBlocks X c s) :
    SelfBlocks (contractX_ss X pV) c (s - pV) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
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
    have hidx2 : (⟨dstar + 1 + (s - 1 - pV + pV), by omega⟩ : Fin mX) = ⟨dstar + s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2] at hv
    exact ⟨(hstar_X ⟨dstar, by omega⟩).mpr rfl, hv.trans hXc⟩

/-- Structural invariant for State 0 & 2 (`S = {X[d*]}`, `mX - d* - 1 ≤ mY ≤ mX`). -/
private structure ShortYInv {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hmX : 2 * dstar + 2 ≤ mX
  hmY_lo : mX - dstar - 1 ≤ mY
  hmY_le : mY ≤ mX
  hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩
  hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole
  huvz : CrossOverlap X Y ((dstar : Int) + 1)
  hreach : ∀ u : PairPos mX mY,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    ShellReach2 X Y dstar u
  hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ u : PairPos mX mY, pairAt X Y u = .col c → ¬ ShellReach2 X Y dstar u →
      ∀ v : PairPos mX mY, pairAt X Y v = .col c → ColorConn X Y c u v

private theorem shortY_short_pV_at_most_three {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hmY_lo : mX - dstar - 1 ≤ mY) (hmY_le : mY ≤ mX)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (hnq : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hpV_pos : 1 ≤ pV) (hpV_le : pV ≤ dstar)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  let L := mX - dstar - 1
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
    have h := hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hnotst : X ⟨dstar - pV, by omega⟩ ≠ .target := fun hst => by
    have := (hstar_X ⟨dstar - pV, by omega⟩).mp hst; dsimp at this; omega
  have hnotqm : X ⟨dstar - pV, by omega⟩ ≠ .hole := hnq (.inl ⟨dstar - pV, by omega⟩)
  cases hXP : X ⟨dstar - pV, by omega⟩ with
  | target => exact absurd hXP hnotst
  | hole => exact absurd hXP hnotqm
  | col cP =>
    have hminX : ∀ u : PairPos mX mY, pairAt X Y u = .target → dstar ≤ pairPosDist mX mY u := fun u hu => by
      rw [(hstar u).mp hu]; dsimp [pairPosDist, posDist]; omega
    let P₀ (c : Fin q) : Prop := c = cP
    let P₁ (c : Fin q) : Prop := ∃ delta : Int, 1 ≤ delta ∧ delta ≤ (dstar : Int) ∧ CrossBlocks X Y c delta
    let P₂ (c : Fin q) : Prop := ∃ r : Nat, L - dstar ≤ r ∧ r ≤ mY - 1 - dstar ∧ CrossBlocks X Y c (-(r : Int))
    have h0_le1 : ∀ a b, P₀ a → P₀ b → a = b := fun _ _ ha hb => ha.trans hb.symm
    have h1_le1 : ∀ a b, P₁ a → P₁ b → a = b := by
      rintro ca cb ⟨da, ha1, ha2, hba⟩ ⟨db, hb1, hb2', hbb⟩
      exact pseudoXYPos_at_most_one
        (pseudoXYPos_of_cross_pos hmX hmY_lo hstar huvz ha1 ha2 hba)
        (pseudoXYPos_of_cross_pos hmX hmY_lo hstar huvz hb1 hb2' hbb)
    have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
      fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by omega) hminX ha hb hc (by dsimp [L]; omega)
    have hclass : ∀ {c : Fin q}, Blocks X Y c → P₀ c ∨ P₁ c ∨ P₂ c := by
      intro c hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · have hinfo := single_star_short_pV_blocks1_eq (by omega) hstar_X hpV_pos hpV_le hV hmin_V hbX
        exact Or.inl (MaskedSym.col_inj (hinfo.2.2.1.symm.trans hXP))
      · exact absurd hbY (rect_no_yy (by omega) hstar)
      · rcases rect_cross_range (by omega) (by omega) hstar hbC with ⟨hlo, hhi⟩
        by_cases hpos : 1 ≤ delta
        · exact Or.inr (Or.inl ⟨delta, hpos, hhi, hbC⟩)
        · let r := (-delta).toNat
          have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
          have hbC' : CrossBlocks X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
          by_cases hrl : dstar + r < L
          · have hbX := blocks1_X_of_cross_nonpos_lt_L (by omega) hmY_lo hstar huvz
              (by dsimp [L] at *; omega) hbC'
            have hinfo := single_star_short_pV_blocks1_eq (by omega) hstar_X hpV_pos hpV_le hV hmin_V hbX
            exact Or.inl (MaskedSym.col_inj (hinfo.2.2.1.symm.trans hXP))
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

private theorem shortY_no_mid_at_most_three {mX mY q dstar : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hd1 : 1 ≤ dstar) (hmX : 2 * dstar + 3 ≤ mX)
    (hmY_lo : mX - dstar - 1 ≤ mY) (hmY_le : mY ≤ mX)
    (hstar : ∀ u : PairPos mX mY, pairAt X Y u = .target ↔ u = .inl ⟨dstar, by omega⟩)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hno_short : ∀ p, 1 ≤ p → p ≤ dstar → ¬ SelfOverlap (rectV X dstar (by omega)) p)
    (hno_mid : ∀ p, 1 ≤ p → p ≤ (mX - dstar - 1) - dstar - 1 → ¬ SelfOverlap (rectV X dstar (by omega)) p)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have hstar_X := hstar_X_of_hstar hmX hstar
  let P₁ (c : Fin q) : Prop :=
    ∃ s : Nat, dstar + 1 ≤ s ∧ (mX - dstar - 1) - dstar ≤ s ∧ s ≤ mX - dstar - 1 ∧ SelfBlocks X c s
  let P₂ (c : Fin q) : Prop :=
    ∃ r : Nat, (mX - dstar - 1) - dstar ≤ r ∧ r ≤ mY - 1 - dstar ∧ CrossBlocks X Y c (-(r : Int))
  have hminXV : ∀ u : PairPos mX (mX - dstar - 1),
      pairAt X (rectV X dstar (by omega)) u = .target → dstar ≤ pairPosDist mX (mX - dstar - 1) u := by
    intro u hu; cases u with
    | inl i => have := (hstar_X i).mp hu; dsimp [pairPosDist, posDist]; omega
    | inr y => have := (hstar_X ⟨dstar + 1 + y.val, by omega⟩).mp hu; dsimp at this; omega
  have hminXY : ∀ u : PairPos mX mY, pairAt X Y u = .target → dstar ≤ pairPosDist mX mY u := fun u hu => by
    rw [(hstar u).mp hu]; dsimp [pairPosDist, posDist]; omega
  have h1_le2 : ∀ a b c, P₁ a → P₁ b → P₁ c → a = b ∨ a = c ∨ b = c := by
    rintro ca cb cc ⟨sa, hsa_d, hsa1, hsa2, hba⟩ ⟨sb, hsb_d, hsb1, hsb2, hbb⟩ ⟨sc, hsc_d, hsc1, hsc2, hbc⟩
    exact @cross_neg_window_at_most_two mX (mX - dstar - 1) q dstar
      ((mX - dstar - 1) - dstar - 1 - dstar) ((mX - dstar - 1) - dstar - 1)
      X (rectV X dstar (by omega)) (by omega) hminXV ca cb cc
      ⟨sa - dstar - 1, by omega, by omega, blocksCross_XV_of_blocks1_oc (by omega) hstar_X hsa_d (by omega) hba⟩
      ⟨sb - dstar - 1, by omega, by omega, blocksCross_XV_of_blocks1_oc (by omega) hstar_X hsb_d (by omega) hbb⟩
      ⟨sc - dstar - 1, by omega, by omega, blocksCross_XV_of_blocks1_oc (by omega) hstar_X hsc_d (by omega) hbc⟩
      (by omega)
  have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
    fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by omega) hminXY ha hb hc (by omega)
  have hclass : ∀ {c : Fin q}, Blocks X Y c → P₁ c ∨ P₂ c := by
    intro c hb
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, hVs, _, _⟩
      exact Or.inl ⟨s, Classical.byContradiction fun hlt => hno_short s hbX.1 (by omega) hVs,
        Classical.byContradiction fun hlt => hno_mid s hbX.1 (by omega) hVs, by omega, hbX⟩
    · exact absurd hbY (rect_no_yy (by omega) hstar)
    · rcases rect_cross_range (by omega) (by omega) hstar hbC with ⟨hlo, hhi⟩
      by_cases hpos : 1 ≤ delta
      · exact False.elim (rect_no_cross_pos_of_no_short hmX hmY_lo hstar huvz hno_short hpos hhi hbC)
      · let r := (-delta).toNat
        have hbC' : CrossBlocks X Y c (-(r : Int)) := (by dsimp [r]; omega : -(r : Int) = delta) ▸ hbC
        by_cases hrl : dstar + r < mX - dstar - 1
        · have hbX := blocks1_X_of_cross_nonpos_lt_L (by omega) hmY_lo hstar huvz (by omega) hbC'
          rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, hVs, _, _⟩
          exact Or.inl ⟨dstar + 1 + r, by omega,
            Classical.byContradiction fun hlt => hno_mid (dstar + 1 + r) (by omega) (by omega) hVs, by omega, hbX⟩
        · exact Or.inr ⟨r, by omega, by dsimp [r]; omega, hbC'⟩
  rcases pigeonhole_four_2_2 h01 h02 h03 h12 h13 h23 h1_le2 h2_le2
      (hclass hb0) (hclass hb1) (hclass hb2) (hclass hb3) with
    ⟨ca, cb, cc, cd, hab, hac, had, hbc, hbd, hcd, ⟨s₁, hs1_d, hs1_lo, hs1_hi, hbs1⟩, ⟨s₂, hs2_d, hs2_lo, hs2_hi, hbs2⟩,
      ⟨r₁, hr1_lo, hr1_hi, hbr1⟩, ⟨r₂, hr2_lo, hr2_hi, hbr2⟩⟩
  clear h1_le2 h2_le2 hclass hminXV hminXY hno_short hno_mid hb0 hb1 hb2 hb3
  have hnes : s₁ ≠ s₂ := fun h => hab (blocks1_same_shift_eq_col hbs1 (h ▸ hbs2))
  have hner : r₁ ≠ r₂ := fun h => hcd (blocksCross_same_eq_col hbr1 (h ▸ hbr2))
  have hdiff_band : ∀ {a b L d : Nat}, L - d ≤ a → b ≤ L → b - a ≤ d := fun ha hb => by omega
  have hp : ∃ t, CloseXPair X dstar t ca cb ∨ CloseXPair X dstar t cb ca := by
    have hm2 : 2 * dstar + 2 ≤ mX := Nat.le_of_succ_le hmX
    have hs1_le' : s₁ ≤ mX - 1 - dstar := Nat.sub_right_comm mX dstar 1 ▸ hs1_hi
    have hs2_le' : s₂ ≤ mX - 1 - dstar := Nat.sub_right_comm mX dstar 1 ▸ hs2_hi
    rcases Nat.lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · exact ⟨s₂ - s₁, Or.inl (closeXPair_of_blocks1 hm2 hstar_X hs1_d hlt hs2_le' (hdiff_band hs1_lo hs2_hi) hbs1 hbs2)⟩
    · exact absurd heq hnes
    · exact ⟨s₁ - s₂, Or.inr (closeXPair_of_blocks1 hm2 hstar_X hs2_d hgt hs1_le' (hdiff_band hs2_lo hs1_hi) hbs2 hbs1)⟩
  have ht : ∃ t, CloseXPair X dstar t cc cd ∨ CloseXPair X dstar t cd cc := by
    have hm2 : 2 * dstar + 2 ≤ mX := Nat.le_of_succ_le hmX
    have hmY_sub : mY - 1 - dstar ≤ mX - dstar - 1 :=
      Nat.sub_right_comm mX 1 dstar ▸ Nat.sub_le_sub_right (Nat.sub_le_sub_right hmY_le 1) dstar
    have hr1_hiX : r₁ ≤ mX - dstar - 1 := Nat.le_trans hr1_hi hmY_sub
    have hr2_hiX : r₂ ≤ mX - dstar - 1 := Nat.le_trans hr2_hi hmY_sub
    rcases Nat.lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact ⟨r₂ - r₁, Or.inl (closeXPair_of_cross_XY hm2 hmY_lo hstar huvz hlt hr2_hi (hdiff_band hr1_lo hr2_hiX) hbr1 hbr2)⟩
    · exact absurd heq hner
    · exact ⟨r₁ - r₂, Or.inr (closeXPair_of_cross_XY hm2 hmY_lo hstar huvz hgt hr1_hi (hdiff_band hr2_lo hr1_hiX) hbr2 hbr1)⟩
  rcases hp with ⟨p, hp' | hp'⟩ <;> rcases ht with ⟨t, ht' | ht'⟩ <;>
    rcases two_closeXPair_contra hp' ht' with h | h | h <;> contradiction

private def contractY_rect {mY q : Nat} (Y : MaskedWord mY q) (L pV : Nat) : MaskedWord (mY - pV) q :=
  fun j => if j.val < L - pV then Y ⟨j.val, by omega⟩ else Y ⟨j.val + pV, by omega⟩

private theorem contract_rect_cross_descend {mX mY q dstar pV r : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    (hmX3 : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hr_pV : pV ≤ r) (hdr : dstar + r < mY)
    (hYc : Y ⟨dstar + r, hdr⟩ = .col c)
    (hbC' : CrossBlocks X Y c (-(r : Int))) :
    CrossBlocks (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c (-((r - pV : Nat) : Int)) := by
  let L := mX - dstar - 1
  constructor
  · intro x hx y hy hrel
    change pairRel c (X ⟨x, by omega⟩) (contractY_rect Y L pV ⟨y, hy⟩)
    dsimp [contractY_rect]
    by_cases hyL' : y < L - pV
    · simp only [hyL', ↓reduceIte]
      have hv := hV y (by dsimp [L] at *; omega)
      dsimp [rectV] at hv
      have h1 := huvz.2 (dstar + 1 + y) (by omega) y (by omega) (by omega)
      have h2 := huvz.2 (dstar + 1 + (y + pV)) (by omega) (y + pV) (by omega) (by omega)
      rw [h1] at hv; rw [h2] at hv; rw [hv]
      exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
    · simp only [hyL', ↓reduceIte]
      exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
  · refine ⟨dstar, by omega, dstar + r - pV, by omega, by omega, Or.inl ?_⟩
    have hst : contractX_ss X pV ⟨dstar, by omega⟩ = .target := (hstar_X ⟨dstar, by omega⟩).mpr rfl
    have hYc' : contractY_rect Y L pV ⟨dstar + r - pV, by omega⟩ = .col c := by
      dsimp [contractY_rect]
      by_cases hyL' : dstar + r - pV < L - pV
      · simp only [hyL', ↓reduceIte]
        have hv := hV (dstar + r - pV) (by dsimp [L] at *; omega)
        dsimp [rectV] at hv
        have h1 := huvz.2 (dstar + 1 + (dstar + r - pV)) (by omega) (dstar + r - pV) (by omega) (by omega)
        have h2 := huvz.2 (dstar + 1 + (dstar + r - pV + pV)) (by omega) (dstar + r - pV + pV) (by omega) (by omega)
        have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ := Fin.ext (by dsimp; omega)
        rw [h1] at hv; rw [h2, hidx, hYc] at hv; exact hv
      · simp only [hyL', ↓reduceIte]
        have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin mY) = ⟨dstar + r, hdr⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hYc
    exact ⟨hst, hYc'⟩

private def inDom_rect (mX mY dstar pV : Nat) : PairPos mX mY → Prop
  | .inl i => i.val < mX - pV ∨ dstar + 1 + pV ≤ i.val
  | .inr j => j.val < mX - dstar - 1 - pV ∨ pV ≤ j.val

private def proj_rect (mX mY dstar pV : Nat) (hpm : pV < mX) (hpmY : pV < mY)
    (hmY_lo : mX - dstar - 1 ≤ mY) :
    PairPos mX mY → PairPos (mX - pV) (mY - pV)
  | .inl i => .inl ⟨if i.val < mX - pV then i.val else i.val - pV, by
      split
      · assumption
      · have := i.isLt; omega⟩
  | .inr j => .inr ⟨if j.val < mX - dstar - 1 - pV then j.val else j.val - pV, by
      split
      · omega
      · have := j.isLt; omega⟩

private theorem pairAt_proj_rect {mX mY q dstar pV : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmX : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (huvz : CrossOverlap X Y ((dstar : Int) + 1))
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (_hpV_pos : 0 < pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    {u : PairPos mX mY} (hu : inDom_rect mX mY dstar pV u) :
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

private theorem contract_rect_basic {mX mY q dstar pV : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (_hpV_pos : 0 < pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1) :
    let mX' := mX - pV
    let mY' := mY - pV
    let L := mX - dstar - 1
    let X' := contractX_ss X pV
    let Y' := contractY_rect Y L pV
    2 * dstar + 2 ≤ mX' ∧ mX' - dstar - 1 ≤ mY' ∧ mY' ≤ mX' ∧
    (∀ u : PairPos mX' mY', pairAt X' Y' u = .target ↔ u = .inl ⟨dstar, by omega⟩) ∧
    (∀ u : PairPos mX' mY', pairAt X' Y' u ≠ .hole) ∧
    CrossOverlap X' Y' ((dstar : Int) + 1) := by
  have hmY_lo := hinv.hmY_lo; have hmY_le := hinv.hmY_le; have hd1 := hinv.hd1
  dsimp
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro u
    cases u with
    | inl i =>
      change X ⟨i.val, by omega⟩ = .target ↔ Sum.inl i = Sum.inl ⟨dstar, by omega⟩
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
      change contractY_rect Y (mX - dstar - 1) pV j = .target ↔
        (Sum.inr j : PairPos (mX - pV) (mY - pV)) = Sum.inl ⟨dstar, by omega⟩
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
      change contractY_rect Y (mX - dstar - 1) pV j ≠ .hole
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
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (_hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (hq0_pos : 0 < q0) (hq0_lt : q0 < mX - dstar - 1)
    (hVq : SelfOverlap (rectV X dstar (by omega)) q0)
    (hk1 : k₁ < mX - dstar - 1) (hk2 : k₂ < mX - dstar - 1) (hk_eq : k₁ + q0 = k₂)
    (h1 : k₁ < mX - dstar - 1 - pV ∨ pV ≤ k₁)
    (h2 : k₂ < mX - dstar - 1 - pV ∨ pV ≤ k₂) :
    rectProjY mX dstar pV k₁ = rectProjY mX dstar pV k₂ ∨
    ∃ delta : Int, CrossOverlap (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) delta ∧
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

private theorem contract_rect_V_step_P {mX mY q dstar pV q0 k₁ k₂ : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    {P : PairPos (mX - pV) (mY - pV) → Prop}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (huvz' : CrossOverlap (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hstep_P : ∀ {w₁ w₂}, OverlapEdge (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ w₂ →
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₂ =
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ → P w₁ → P w₂)
    (hq0_pos : 0 < q0) (hq0_lt : q0 < mX - dstar - 1)
    (hVq : SelfOverlap (rectV X dstar (by omega)) q0)
    (hk1 : k₁ < mX - dstar - 1) (hk2 : k₂ < mX - dstar - 1) (hk_eq : k₁ + q0 = k₂)
    (h1 : k₁ < mX - dstar - 1 - pV ∨ pV ≤ k₁)
    (h2 : k₂ < mX - dstar - 1 - pV ∨ pV ≤ k₂) :
    P (.inr ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩) ↔
    P (.inr ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩) := by
  have hy2_lt : rectProjY mX dstar pV k₂ < mX - dstar - 1 - pV := rectProjY_lt_L' hk2 h2
  have hy2_x : dstar + 1 + rectProjY mX dstar pV k₂ < mX - pV := by omega
  rcases contract_rect_V_cross_bridge hinv hmX3 hpV_pos hpV_le hV hmin_V hq0_pos hq0_lt
      hVq hk1 hk2 hk_eq h1 h2 with heq | ⟨delta, hfc, hd⟩
  · have hfin : (⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩ : Fin (mY - pV)) =
        ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩ := Fin.ext heq
    exact ⟨fun hp => hfin ▸ hp, fun hp => hfin.symm ▸ hp⟩
  · let wX : PairPos (mX - pV) (mY - pV) := .inl ⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩
    let w1 : PairPos (mX - pV) (mY - pV) := .inr ⟨rectProjY mX dstar pV k₁, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk1 h1⟩
    let w2 : PairPos (mX - pV) (mY - pV) := .inr ⟨rectProjY mX dstar pV k₂, rectProjY_lt_mY hinv.hmY_lo hpV_le hmX3 hk2 h2⟩
    have he1 : OverlapEdge (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) wX w1 :=
      Or.inr (Or.inr ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩, ⟨rectProjY mX dstar pV k₁, _⟩,
        delta, hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have he2 : OverlapEdge (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) wX w2 :=
      Or.inr (Or.inr ⟨⟨dstar + 1 + rectProjY mX dstar pV k₂, hy2_x⟩, ⟨rectProjY mX dstar pV k₂, _⟩,
        (dstar : Int) + 1, huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have hpe1 : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) wX =
        pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w1 :=
      hfc.2 (dstar + 1 + rectProjY mX dstar pV k₂) hy2_x (rectProjY mX dstar pV k₁) _ (by omega)
    have hpe2 : pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) wX =
        pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w2 :=
      huvz'.2 (dstar + 1 + rectProjY mX dstar pV k₂) hy2_x (rectProjY mX dstar pV k₂) _ (by omega)
    exact ⟨fun hp => hstep_P he2 hpe2.symm (hstep_P (OverlapEdge.symm he1) hpe1 hp),
      fun hp => hstep_P he1 hpe1.symm (hstep_P (OverlapEdge.symm he2) hpe2 hp)⟩

private theorem contract_rect_edge_step_P {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    {P : PairPos (mX - pV) (mY - pV) → Prop} {a b : PairPos mX mY}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (huvz' : CrossOverlap (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → SelfOverlap X p → mX - dstar ≤ p)
    (hstep_P : ∀ {w₁ w₂}, OverlapEdge (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ w₂ →
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₂ =
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ → P w₁ → P w₂)
    (ha_in : inDom_rect mX mY dstar pV a) (hb_in : inDom_rect mX mY dstar pV b)
    (hYY_j2_L : ∀ {j₁ j₂ : Fin mY}, a = .inr j₂ → b = .inr j₁ → j₁.val < j₂.val → j₂.val < mX - dstar - 1)
    (hns_b : ¬ (pairPosDist mX mY b ≤ dstar))
    (hpa : P (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo a))
    (hedge : OverlapEdge X Y a b) :
    P (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo b) := by
  have hmY_lo := hinv.hmY_lo; have hmY_le := hinv.hmY_le; have hd1 := hinv.hd1
  have hXY_iff : ∀ {k : Nat} (hk1 : k < mX - dstar - 1 - pV) (hk2 : k < mY - pV) (hk3 : dstar + 1 + k < mX - pV),
      P (.inl ⟨dstar + 1 + k, hk3⟩) ↔ P (.inr ⟨k, hk2⟩) := fun {k} hk1 hk2 hk3 =>
    let he : OverlapEdge (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
        (.inl ⟨dstar + 1 + k, hk3⟩) (.inr ⟨k, hk2⟩) :=
      Or.inr (Or.inr ⟨⟨dstar + 1 + k, hk3⟩, ⟨k, hk2⟩, (dstar : Int) + 1, huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    let hp := huvz'.2 (dstar + 1 + k) hk3 k hk2 (by omega)
    ⟨hstep_P he hp.symm, hstep_P (OverlapEdge.symm he) hp⟩
  have hproj_X_eq : ∀ {ia : Fin mX} {ka : Nat} (hka_L : ka < mX - dstar - 1)
      (hka_dom : ka < mX - dstar - 1 - pV ∨ pV ≤ ka) (hia_eq : ia.val = dstar + 1 + ka),
      proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo (.inl ia) =
        .inl ⟨dstar + 1 + rectProjY mX dstar pV ka, by have := rectProjY_lt_L' hka_L hka_dom; omega⟩ := by
    intro ia ka hka_L hka_dom hia_eq
    dsimp only [proj_rect, rectProjY]; congr 1; apply Fin.ext; dsimp only; split <;> split <;> omega
  have hnoY : ∀ j : Fin mY, Y j ≠ .target := fun j hj => by cases (hinv.hstar (.inr j)).mp hj
  have hXd : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
  rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · subst h1; subst h2; have := hno_xx hp0 (by omega) hfmX; exfalso; apply hns_b; dsimp [pairPosDist, posDist]; omega
  · subst h1; subst h2; have := hno_xx hp0 (by omega) hfmX; exfalso; apply hns_b; dsimp [pairPosDist, posDist]; omega
  · subst h1; subst h2
    have hj2_L : j₂.val < mX - dstar - 1 := Classical.byContradiction fun hge => hns_b (by dsimp [pairPosDist, posDist]; omega)
    exact (contract_rect_V_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hstep_P hp0 (by omega)
      (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY) (by omega) hj2_L hj.symm ha_in hb_in).mp hpa
  · subst h1; subst h2
    have hj2_L : j₂.val < mX - dstar - 1 := hYY_j2_L rfl rfl (by omega)
    exact (contract_rect_V_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hstep_P hp0 (by omega)
      (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY) (by omega) hj2_L hj.symm hb_in ha_in).mpr hpa
  · subst h1; subst h2
    rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc with hlo | hhi
    · exfalso; apply hns_b; dsimp [pairPosDist, posDist]; omega
    · have hja_L : ja.val < mX - dstar - 1 := Classical.byContradiction fun hge => hns_b (by dsimp [pairPosDist, posDist]; omega)
      by_cases hd_eq : delta = (dstar : Int) + 1
      · rw [hproj_X_eq hja_L hb_in (by omega)] at hpa
        exact (hXY_iff (rectProjY_lt_L' hja_L hb_in) (rectProjY_lt_mY hmY_lo hpV_le hmX3 hja_L hb_in)
          (by have := rectProjY_lt_L' hja_L hb_in; omega)).mp hpa
      · let q0 := (delta - ((dstar : Int) + 1)).toNat
        let ka := ia.val - dstar - 1
        have hka_L : ka < mX - dstar - 1 := by dsimp [ka]; omega
        have hka_dom : ka < mX - dstar - 1 - pV ∨ pV ≤ ka := by
          rcases ha_in with h | h
          · left; dsimp [ka]; omega
          · right; dsimp [ka]; omega
        rw [hproj_X_eq hka_L hka_dom (by dsimp [ka]; omega)] at hpa
        have hp_ka := (hXY_iff (rectProjY_lt_L' hka_L hka_dom) (rectProjY_lt_mY hmY_lo hpV_le hmX3 hka_L hka_dom)
          (by have := rectProjY_lt_L' hka_L hka_dom; omega)).mp hpa
        exact (contract_rect_V_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hstep_P
          (by omega) (by omega)
          (fullMatch1_V_of_cross_pos hmX3 hmY_lo hinv.huvz (by omega) hfc)
          hja_L hka_L (by dsimp [ka, q0]; omega) hb_in hka_dom).mpr hp_ka
  · subst h1; subst h2
    rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc with hlo | hhi
    · exfalso; apply hns_b; dsimp [pairPosDist, posDist]; omega
    · have hja_L : ja.val < mX - dstar - 1 := by omega
      by_cases hd_eq : delta = (dstar : Int) + 1
      · rw [hproj_X_eq hja_L ha_in (by omega)]
        exact (hXY_iff (rectProjY_lt_L' hja_L ha_in) (rectProjY_lt_mY hmY_lo hpV_le hmX3 hja_L ha_in)
          (by have := rectProjY_lt_L' hja_L ha_in; omega)).mpr hpa
      · let q0 := (delta - ((dstar : Int) + 1)).toNat
        let ka := ia.val - dstar - 1
        have hka_L : ka < mX - dstar - 1 := by dsimp [ka]; omega
        have hka_dom : ka < mX - dstar - 1 - pV ∨ pV ≤ ka := by
          rcases hb_in with h | h
          · left; dsimp [ka]; omega
          · right; dsimp [ka]; omega
        have hp_ka := (contract_rect_V_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hstep_P
          (by omega) (by omega)
          (fullMatch1_V_of_cross_pos hmX3 hmY_lo hinv.huvz (by omega) hfc)
          hja_L hka_L (by dsimp [ka, q0]; omega) ha_in hka_dom).mp hpa
        rw [hproj_X_eq hka_L hka_dom (by dsimp [ka]; omega)]
        exact (hXY_iff (rectProjY_lt_L' hka_L hka_dom) (rectProjY_lt_mY hmY_lo hpV_le hmX3 hka_L hka_dom)
          (by have := rectProjY_lt_L' hka_L hka_dom; omega)).mpr hp_ka

private theorem contract_rect_gap_edge_shell {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_ge : dstar + 1 ≤ pV)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → SelfOverlap X p → mX - dstar ≤ p)
    {a b : PairPos mX mY}
    (ha_in : ¬ inDom_rect mX mY dstar pV a) (hb_in : inDom_rect mX mY dstar pV b)
    (hedge : OverlapEdge X Y a b) :
    pairPosDist mX mY b ≤ dstar := by
  have hmY_lo := hinv.hmY_lo; have hmY_le := hinv.hmY_le; have hd1 := hinv.hd1
  have hnoY : ∀ j : Fin mY, Y j ≠ .target := fun j hj => by cases (hinv.hstar (.inr j)).mp hj
  have hXd : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
  rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨ia, ja, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hp_ge := hno_xx hp0 (by omega) hfmX
    dsimp [inDom_rect] at ha_in; exfalso; omega
  · have hp_ge := hno_xx hp0 (by omega) hfmX
    dsimp [pairPosDist, posDist]; omega
  · dsimp [inDom_rect] at ha_in hb_in
    have hp_ge : pV ≤ p := by
      by_cases hpL : p < mX - dstar - 1
      · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
      · omega
    by_cases hj2_L : j₂.val < mX - dstar - 1
    · exfalso; omega
    · dsimp [pairPosDist, posDist]; omega
  · dsimp [inDom_rect] at ha_in hb_in
    have hp_ge : pV ≤ p := by
      by_cases hpL : p < mX - dstar - 1
      · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
      · omega
    exfalso; omega
  · rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc with hlo | hhi
    · dsimp [pairPosDist, posDist]; dsimp [inDom_rect] at ha_in; omega
    · by_cases hd_eq : delta = (dstar : Int) + 1
      · dsimp [inDom_rect] at ha_in hb_in; exfalso; omega
      · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
        have hq_ge := hmin_V _ (by omega) (by omega) (fullMatch1_V_of_cross_pos hmX3 hmY_lo hinv.huvz hd_ge hfc)
        dsimp [inDom_rect] at ha_in hb_in; exfalso; omega
  · rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY hXd hXd hfc with hlo | hhi
    · dsimp [inDom_rect] at ha_in; exfalso; omega
    · by_cases hd_eq : delta = (dstar : Int) + 1
      · dsimp [inDom_rect] at ha_in hb_in; exfalso; omega
      · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
        have hq_ge := hmin_V _ (by omega) (by omega) (fullMatch1_V_of_cross_pos hmX3 hmY_lo hinv.huvz hd_ge hfc)
        dsimp [inDom_rect] at ha_in; exfalso; omega

private theorem contract_rect_reach_proj {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (hnq' : ∀ u : PairPos (mX - pV) (mY - pV),
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u ≠ .hole)
    (huvz' : CrossOverlap (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → SelfOverlap X p → mX - dstar ≤ p)
    {u : PairPos mX mY} (hu : inDom_rect mX mY dstar pV u) (hr : ShellReach2 X Y dstar u) :
    ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar
      (proj_rect mX mY dstar pV (by omega) (by have := hinv.hmY_lo; omega) hinv.hmY_lo u) := by
  have hmY_lo := hinv.hmY_lo; have hmY_le := hinv.hmY_le; have hd1 := hinv.hd1
  have hpair_eq : ∀ {w : PairPos mX mY}, inDom_rect mX mY dstar pV w →
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
        (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) = pairAt X Y w :=
    fun hw => pairAt_proj_rect hmX3 hmY_lo hinv.huvz hV hpV_pos hpV_le hw
  have hshell_proj : ∀ {w : PairPos mX mY}, pairPosDist mX mY w ≤ dstar →
      inDom_rect mX mY dstar pV w ∧
      pairPosDist (mX - pV) (mY - pV) (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) ≤ dstar := by
    intro w hle
    cases w with
    | inl i =>
      have hi : i.val ≤ dstar ∨ mX - 1 - dstar ≤ i.val := by
        dsimp [pairPosDist, posDist] at hle
        rw [Nat.min_def] at hle; split at hle <;> omega
      rcases hi with h | h
      · have hlt : i.val < mX - pV := by omega
        refine ⟨Or.inl hlt, ?_⟩
        dsimp [proj_rect, pairPosDist, posDist]; simp only [hlt, ↓reduceIte]; omega
      · have hnot : ¬ (i.val < mX - pV) := by omega
        refine ⟨Or.inr (by omega), ?_⟩
        dsimp [proj_rect, pairPosDist, posDist]; simp only [hnot, ↓reduceIte]; omega
    | inr j =>
      have hj : j.val ≤ dstar ∨ mY - 1 - dstar ≤ j.val := by
        dsimp [pairPosDist, posDist] at hle
        rw [Nat.min_def] at hle; split at hle <;> omega
      rcases hj with h | h
      · have hlt : j.val < mX - dstar - 1 - pV := by omega
        refine ⟨Or.inl hlt, ?_⟩
        dsimp [proj_rect, pairPosDist, posDist]; simp only [hlt, ↓reduceIte]; omega
      · have hj_ge : pV ≤ j.val := by omega
        have hj_not : ¬ j.val < mX - dstar - 1 - pV := by omega
        refine ⟨Or.inr hj_ge, ?_⟩
        dsimp [proj_rect, pairPosDist, posDist]; simp only [hj_not, ↓reduceIte]; omega
  have hstep_R : ∀ {w₁ w₂}, OverlapEdge (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ w₂ →
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₂ =
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ →
      ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar w₁ →
      ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar w₂ :=
    fun he _ hr => ShellReach2.step _ _ hr he (hnq' _)
  induction hr with
  | shell w hnq_w hdis => exact ShellReach2.shell _ (by rw [hpair_eq hu]; exact hnq_w) (hshell_proj hdis).2
  | @step a b _ he hnq_b ih =>
    by_cases hsh_b : pairPosDist mX mY b ≤ dstar
    · exact ShellReach2.shell _ (by rw [hpair_eq hu]; exact hnq_b) (hshell_proj hsh_b).2
    by_cases ha_in : inDom_rect mX mY dstar pV a
    · by_cases hsh_a : pairPosDist mX mY a ≤ dstar
      · have he' := he
        rcases he' with ⟨_, _, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
            ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
            ⟨_, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact contract_rect_edge_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hno_xx hstep_R ha_in hu (by intro _ _ h; rw [h1] at h; cases h) hsh_b (ih ha_in) he
        · exact contract_rect_edge_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hno_xx hstep_R ha_in hu (by intro _ _ h; rw [h1] at h; cases h) hsh_b (ih ha_in) he
        · exact contract_rect_edge_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hno_xx hstep_R ha_in hu (by intro _ _ h h' _; rw [h1] at h; cases h; rw [h2] at h'; cases h'; omega) hsh_b (ih ha_in) he
        · subst h1; subst h2
          have hp_ge_pV : pV ≤ p := by
            by_cases hpL : p < mX - dstar - 1
            · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY)
            · omega
          have hj1_L : j₁.val < mX - dstar - 1 := Classical.byContradiction fun hge => hsh_b (by dsimp [pairPosDist, posDist]; omega)
          by_cases hj2_ltL : j₂.val < mX - dstar - 1
          · exact (contract_rect_V_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hstep_R hp0 (by omega)
              (fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY) (by omega) hj2_ltL hj.symm hu ha_in).mpr (ih ha_in)
          · by_cases hpeq : p = pV
            · subst p
              have hY'_pV : SelfOverlap (contractY_rect Y (mX - dstar - 1) pV) pV := fun k hk => by
                dsimp [contractY_rect]
                by_cases hk1 : k < mX - dstar - 1 - pV <;> by_cases hk2 : k + pV < mX - dstar - 1 - pV
                · simp only [hk1, hk2, ↓reduceIte]; exact hfmY k (by omega)
                · simp only [hk1, hk2, ↓reduceIte]; exact (hfmY k (by omega)).trans (hfmY (k + pV) (by omega))
                · exfalso; omega
                · simp only [hk1, hk2, ↓reduceIte]; exact hfmY (k + pV) (by omega)
              have hj1_not : ¬ j₁.val < mX - dstar - 1 - pV := by omega
              have hj1_ge : pV ≤ j₁.val := by rcases hu with h | h; exact absurd h hj1_not; exact h
              have hsh : ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar (.inr ⟨j₂.val - pV, by omega⟩) :=
                ShellReach2.shell _ (hnq' _) (by dsimp [pairPosDist, posDist]; omega)
              dsimp [proj_rect]; simp only [hj1_not, ↓reduceIte]
              exact ShellReach2.step _ _ hsh (Or.inr (Or.inl ⟨⟨j₁.val - pV, by omega⟩, ⟨j₂.val - pV, by omega⟩, pV, hpV_pos, hY'_pV, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq' _)
            · by_cases hgap_p : mY - (mX - dstar - 1) ≤ p - pV
              · have hj1_lt' : j₁.val < mX - dstar - 1 - pV := by omega
                have hY'_sub : SelfOverlap (contractY_rect Y (mX - dstar - 1) pV) (p - pV) := fun k hk => by
                  dsimp [contractY_rect]
                  have hk1 : k < mX - dstar - 1 - pV := by omega
                  by_cases hk2 : k + (p - pV) < mX - dstar - 1 - pV
                  · simp only [hk1, hk2, ↓reduceIte]
                    have h1 := hfmY k (by omega); have h2 := hV (k + (p - pV)) (by omega)
                    have he1 := hinv.huvz.2 (dstar + 1 + (k + (p - pV))) (by omega) (k + (p - pV)) (by omega) (by omega)
                    have he2 := hinv.huvz.2 (dstar + 1 + (k + (p - pV) + pV)) (by omega) (k + p) (by omega) (by omega)
                    dsimp [rectV] at h2; exact h1.trans (he2.symm.trans (h2.symm.trans he1))
                  · simp only [hk1, hk2, ↓reduceIte]
                    have h1 := hfmY k (by omega)
                    have hidx : (⟨k + p, by omega⟩ : Fin mY) = ⟨k + (p - pV) + pV, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hidx] at h1; exact h1
                have hsh : ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar (.inr ⟨j₂.val - pV, by omega⟩) :=
                  ShellReach2.shell _ (hnq' _) (by dsimp [pairPosDist, posDist]; omega)
                dsimp [proj_rect]; simp only [hj1_lt', ↓reduceIte]
                exact ShellReach2.step _ _ hsh (Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - pV, by omega⟩, p - pV, by omega, hY'_sub, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)) (hnq' _)
              · by_cases hj1_lt' : j₁.val < mX - dstar - 1 - pV
                · have hshX : ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar (.inl ⟨dstar + 1 + j₁.val, by omega⟩) :=
                    ShellReach2.shell _ (hnq' _) (by dsimp [pairPosDist, posDist]; omega)
                  dsimp [proj_rect]; simp only [hj1_lt', ↓reduceIte]
                  exact ShellReach2.step _ _ hshX (Or.inr (Or.inr ⟨⟨dstar + 1 + j₁.val, by omega⟩, ⟨j₁.val, by omega⟩, (dstar : Int) + 1, huvz', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)) (hnq' _)
                · have hj1_ge : pV ≤ j₁.val := by rcases hu with h | h; exact absurd h hj1_lt'; exact h
                  by_cases hsum : (mX - dstar - 1) + 2 ≤ pV + p
                  · dsimp [proj_rect]; simp only [hj1_lt', ↓reduceIte]
                    exact ShellReach2.shell _ (hnq' _) (by dsimp [pairPosDist, posDist]; omega)
                  · exfalso
                    have hVp := fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfmY
                    have hgcd := fullMatch1_fine_wilf hV hVp hpV_pos hp0 (by have := Nat.gcd_pos_of_pos_left p hpV_pos; omega)
                    have hle_diff : Nat.gcd pV p ≤ p - pV :=
                      Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right pV p) (Nat.gcd_dvd_left pV p))
                    have := hmin_V (Nat.gcd pV p) (Nat.gcd_pos_of_pos_left p hpV_pos) (by omega) hgcd
                    omega
        · exact contract_rect_edge_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hno_xx hstep_R ha_in hu (by intro _ _ h; rw [h1] at h; cases h) hsh_b (ih ha_in) he
        · exact contract_rect_edge_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hno_xx hstep_R ha_in hu (by intro _ _ _ h; rw [h2] at h; cases h) hsh_b (ih ha_in) he
      · exact contract_rect_edge_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hno_xx hstep_R ha_in hu
          (fun {j₁ j₂} h _ _ => Classical.byContradiction fun hge =>
            hsh_a (by rw [h]; dsimp [pairPosDist, posDist]; exact Nat.le_trans (Nat.min_le_right _ _) (by omega)))
          hsh_b (ih ha_in) he
    · exact absurd (contract_rect_gap_edge_shell hinv hmX3 hpV_ge hpV_le hmin_V hno_xx ha_in hu he) hsh_b

private def rect_lift2 (mX mY dstar pV : Nat) (hmX3 : 2 * dstar + 3 ≤ mX)
    (_hpV_le : pV ≤ mX - dstar - 1 - dstar - 1) (_hmY_lo : mX - dstar - 1 ≤ mY) :
    PairPos (mX - pV) (mY - pV) → PairPos mX mY
  | .inl i' => .inl ⟨i'.val, by omega⟩
  | .inr j' => if j'.val < mX - dstar - 1 - pV then .inr ⟨j'.val, by omega⟩
               else .inr ⟨j'.val + pV, by omega⟩

private theorem rect_lift2_dom {mX mY dstar pV : Nat} (hmX3 : 2 * dstar + 3 ≤ mX)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1) (hmY_lo : mX - dstar - 1 ≤ mY)
    (w' : PairPos (mX - pV) (mY - pV)) :
    inDom_rect mX mY dstar pV (rect_lift2 mX mY dstar pV hmX3 hpV_le hmY_lo w') := by
  cases w' with
  | inl i' => exact Or.inl i'.isLt
  | inr j' =>
    dsimp only [rect_lift2]; split
    · dsimp only [inDom_rect]; left; assumption
    · dsimp only [inDom_rect]; right; omega

private theorem rect_lift2_proj {mX mY dstar pV : Nat} (hmX3 : 2 * dstar + 3 ≤ mX)
    (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1) (hmY_lo : mX - dstar - 1 ≤ mY)
    (w' : PairPos (mX - pV) (mY - pV)) :
    proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo
      (rect_lift2 mX mY dstar pV hmX3 hpV_le hmY_lo w') = w' := by
  cases w' with
  | inl i' => dsimp [rect_lift2, proj_rect]; congr 1; apply Fin.ext; simp [show i'.val < mX - pV from i'.isLt]
  | inr j' =>
    dsimp only [rect_lift2]; split <;> (dsimp only [proj_rect]; congr 1; apply Fin.ext; dsimp only; split <;> omega)

private theorem contract_rect_hunreach {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (hnq' : ∀ u : PairPos (mX - pV) (mY - pV),
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u ≠ .hole)
    (huvz' : CrossOverlap (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) ((dstar : Int) + 1))
    (hno_xx : ∀ {p : Nat}, 0 < p → p < mX → SelfOverlap X p → mX - dstar ≤ p) :
    ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u' : PairPos (mX - pV) (mY - pV),
        pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c →
        ¬ ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar u' →
        ∀ v' : PairPos (mX - pV) (mY - pV),
          pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) v' = .col c →
          ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u' v' := by
  have hmY_lo := hinv.hmY_lo
  have hpair_eq : ∀ {w : PairPos mX mY}, inDom_rect mX mY dstar pV w →
      pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV)
        (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) = pairAt X Y w :=
    fun hw => pairAt_proj_rect hmX3 hmY_lo hinv.huvz hV hpV_pos hpV_le hw
  let lift2 := rect_lift2 mX mY dstar pV hmX3 hpV_le hmY_lo
  have hlift_dom := rect_lift2_dom hmX3 hpV_le hmY_lo
  have hlift_proj := rect_lift2_proj hmX3 hpV_le hmY_lo
  intro c hc0 hc1 hc2 hc3 u' hu' hnr' v' hv'
  have hu_nr : ¬ ShellReach2 X Y dstar (lift2 u') := fun hr => by
    have hp := contract_rect_reach_proj hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V hnq' huvz' hno_xx (hlift_dom u') hr
    rw [hlift_proj u'] at hp; exact hnr' hp
  have hu_c : pairAt X Y (lift2 u') = .col c := by rw [← hpair_eq (hlift_dom u'), hlift_proj u']; exact hu'
  have hv_c : pairAt X Y (lift2 v') = .col c := by rw [← hpair_eq (hlift_dom v'), hlift_proj v']; exact hv'
  have hcc := hinv.hunreach c hc0 hc1 hc2 hc3 (lift2 u') hu_c hu_nr (lift2 v') hv_c
  have hpath_nr : ∀ w : PairPos mX mY, ColorConn X Y c (lift2 u') w → ¬ ShellReach2 X Y dstar w := by
    intro w hw hrw
    apply hu_nr
    clear hu_c hv_c hu_nr hcc hv'
    induction hw with
    | refl _ => exact hrw
    | @step x y _ he _ ih => exact ih (ShellReach2.step _ _ hrw (OverlapEdge.symm he) (hinv.hnq _))
  have hcc_in : ∀ w : PairPos mX mY, ColorConn X Y c (lift2 u') w → inDom_rect mX mY dstar pV w →
      ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u'
        (proj_rect mX mY dstar pV (by omega) (by omega) hmY_lo w) := by
    intro w hw hwin
    induction hw with
    | refl _ => rw [hlift_proj u']; exact ColorConn.refl _ hu'
    | @step a b hcc_a hedge hb_c ih =>
      have hnr_b : ¬ ShellReach2 X Y dstar b := hpath_nr b (ColorConn.step hcc_a hedge hb_c)
      by_cases ha_in : inDom_rect mX mY dstar pV a
      · have hstep_C : ∀ {w₁ w₂}, OverlapEdge (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ w₂ →
            pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₂ =
            pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) w₁ →
            ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u' w₁ →
            ColorConn (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c u' w₂ :=
          fun he hp hcc₁ => ColorConn.step hcc₁ he (hp.trans (by cases hcc₁ with | refl h => exact h | step _ _ h => exact h))
        exact contract_rect_edge_step_P hinv hmX3 hpV_pos hpV_le hV hmin_V huvz' hno_xx hstep_C
          ha_in hwin (fun {j₁ j₂} h _ _ => Classical.byContradiction fun hge =>
            have hmY_le := hinv.hmY_le
            hpath_nr a hcc_a (ShellReach2.shell _ (hinv.hnq _) (by rw [h]; dsimp [pairPosDist, posDist]; exact Nat.le_trans (Nat.min_le_right _ _) (by omega))))
          (fun h => hnr_b (ShellReach2.shell _ (hinv.hnq _) h)) (ih ha_in) hedge
      · exact absurd (ShellReach2.shell _ (hinv.hnq _)
          (contract_rect_gap_edge_shell hinv hmX3 hpV_ge hpV_le hmin_V hno_xx ha_in hwin hedge)) hnr_b
  have hfin := hcc_in (lift2 v') hcc (hlift_dom v')
  rw [hlift_proj v'] at hfin; exact hfin

private theorem contract_rect_proj_build_next {mX mY q dstar pV : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r) :
    ShortYInv (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar c₀ c₁ c₂ c₃ := by
  have hd1 := hinv.hd1
  have hmY_lo := hinv.hmY_lo
  rcases contract_rect_basic hinv hmX3 hpV_pos hpV_le with
    ⟨hmX', hmY'_lo, hmY'_le, hstar', hnq', huvz'⟩
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hno_xx : ∀ {p : Nat}, 0 < p → p < mX → SelfOverlap X p → mX - dstar ≤ p :=
    fun hp0 hpm hfm => single_star_no_xx_short_oc (by omega) hstar_X hp0 hpm hfm
  let lift2 := rect_lift2 mX mY dstar pV hmX3 hpV_le hmY_lo
  have hlift_dom := rect_lift2_dom hmX3 hpV_le hmY_lo
  have hlift_proj := rect_lift2_proj hmX3 hpV_le hmY_lo
  have hreach' : ∀ u' : PairPos (mX - pV) (mY - pV),
      (pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₀ ∨
       pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₁ ∨
       pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₂ ∨
       pairAt (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) u' = .col c₃) →
      ShellReach2 (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) dstar u' := by
    intro u' hc
    have hpe := pairAt_proj_rect hmX3 hmY_lo hinv.huvz hV hpV_pos hpV_le (hlift_dom u')
    rw [hlift_proj u'] at hpe
    have hr := contract_rect_reach_proj hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V hnq' huvz' hno_xx
      (hlift_dom u') (hinv.hreach (lift2 u') (by rw [← hpe]; exact hc))
    rw [hlift_proj u'] at hr; exact hr
  exact ⟨hd1, hmX', hmY'_lo, hmY'_le, hstar', hnq', huvz', hreach',
    contract_rect_hunreach hinv hmX3 hpV_pos hpV_ge hpV_le hV hmin_V hnq' huvz' hno_xx⟩

private theorem shortY_blocks1_pV_descend_of_fullMatch_Y {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (_hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (_hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (h2pV : 2 * pV ≤ mY) (hY_pV : SelfOverlap Y pV) (hb : SelfBlocks X c pV) :
    CrossBlocks (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c
      (-((pV - dstar - 1 : Nat) : Int)) := by
  have hmY_lo := hinv.hmY_lo; have hmY_le := hinv.hmY_le
  let L := mX - dstar - 1
  let L' := L - pV
  let r := pV - dstar - 1
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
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
    have hdst : contractX_ss X pV ⟨dstar, by omega⟩ = .target :=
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
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (hp'_pos : 1 ≤ p') (hp'_d : p' ≤ dstar)
    (hV' : SelfOverlap (rectV (contractX_ss X pV) dstar (by omega)) p')
    (hmin_V' : ∀ r, 0 < r → r < mX - pV - dstar - 1 →
      SelfOverlap (rectV (contractX_ss X pV) dstar (by omega)) r → p' ≤ r)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have hd1 := hinv.hd1
  have hmY_lo := hinv.hmY_lo
  have hmY_le := hinv.hmY_le
  let L := mX - dstar - 1
  let mX' := mX - pV
  let mY' := mY - pV
  let L' := L - pV
  let X' := contractX_ss X pV
  let Y' := contractY_rect Y L pV
  rcases contract_rect_basic hinv hmX3 hpV_pos hpV_le with
    ⟨hmX', hmY'_lo, hmY'_le, hstar', hnq', huvz'⟩
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hstar_X' : ∀ i : Fin mX', X' i = .target ↔ i.val = dstar := fun i => by
    have h := hstar' (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have hL'_eq : L' = mX' - dstar - 1 := by dsimp [L', mX', L]; omega
  let P₀ (c : Fin q) : Prop := (∃ s', SelfBlocks X' c s') ∨ (∃ r', dstar + r' < L' ∧ CrossBlocks X' Y' c (-(r' : Int)))
  let P_bad (c : Fin q) : Prop := ∃ a : Nat, pV - dstar - 1 ≤ a ∧ a ≤ pV - 1 ∧ CrossBlocks X (rectV X dstar (by omega)) c (-(a : Int))
  let P₂ (c : Fin q) : Prop := ∃ r' : Nat, L' - dstar ≤ r' ∧ r' ≤ mY' - 1 - dstar ∧ CrossBlocks X' Y' c (-(r' : Int))
  have hXP'_notst : X' ⟨dstar - p', by omega⟩ ≠ .target := fun hst => by
    have := (hstar_X' ⟨dstar - p', by omega⟩).mp hst; dsimp at this; omega
  have hXP'_nq : X' ⟨dstar - p', by omega⟩ ≠ .hole := hnq' (.inl ⟨dstar - p', by omega⟩)
  cases hXP' : X' ⟨dstar - p', by omega⟩ with
  | target => exact absurd hXP' hXP'_notst
  | hole => exact absurd hXP' hXP'_nq
  | col cP' =>
    have h0_le1 : ∀ a b, P₀ a → P₀ b → a = b := by
      have helper : ∀ {c : Fin q}, P₀ c → c = cP' := by
        intro c hc
        rcases hc with ⟨s', hbX'⟩ | ⟨r', hr', hbC'⟩
        · have hinfo := single_star_short_pV_blocks1_eq hmX' hstar_X' hp'_pos hp'_d
            (by simpa [hL'_eq] using hV') (by simpa [hL'_eq] using hmin_V') hbX'
          exact MaskedSym.col_inj (hinfo.2.2.1.symm.trans hXP')
        · have hbX' := blocks1_X_of_cross_nonpos_lt_L hmX' hmY'_lo hstar' huvz' (by omega) hbC'
          have hinfo := single_star_short_pV_blocks1_eq hmX' hstar_X' hp'_pos hp'_d
            (by simpa [hL'_eq] using hV') (by simpa [hL'_eq] using hmin_V') hbX'
          exact MaskedSym.col_inj (hinfo.2.2.1.symm.trans hXP')
      intro a b ha hb; exact (helper ha).trans (helper hb).symm
    have hminXV : ∀ u : PairPos mX L, pairAt X (rectV X dstar (by omega)) u = .target → dstar ≤ pairPosDist mX L u := fun u hu => by
      cases u with
      | inl i => have := (hstar_X i).mp hu; dsimp [pairPosDist, posDist]; omega
      | inr y =>
        have hst := (hstar_X ⟨dstar + 1 + y.val, by dsimp [L] at *; omega⟩).mp hu
        dsimp at hst; omega
    have hminXY' : ∀ u : PairPos mX' mY', pairAt X' Y' u = .target → dstar ≤ pairPosDist mX' mY' u := fun u hu => by
      rw [(hstar' u).mp hu]; dsimp [pairPosDist, posDist]; omega
    have hbad_le2 : ∀ a b c, P_bad a → P_bad b → P_bad c → a = b ∨ a = c ∨ b = c :=
      fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by dsimp [L]; omega) hminXV ha hb hc (by omega)
    have h2_le2 : ∀ a b c, P₂ a → P₂ b → P₂ c → a = b ∨ a = c ∨ b = c :=
      fun _ _ _ ha hb hc => cross_neg_window_at_most_two (by dsimp [mX', mY']; omega) hminXY' ha hb hc (by dsimp [L', mX', mY', L]; omega)
    have hdesc : ∀ {c : Fin q}, Blocks X Y c → P₀ c ∨ P_bad c ∨ P₂ c := by
      intro c hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · rcases rect_blocks1_info (by omega) hstar_X hbX with ⟨hs_le, hVs, hds, hXc⟩
        have hs_ge_pV : pV ≤ s := by
          by_cases hs_lt : s < L
          · exact hmin_V s hbX.1 hs_lt hVs
          · dsimp [L] at *; omega
        by_cases hs_gt : pV + dstar + 1 ≤ s
        · exact Or.inl (Or.inl ⟨s - pV, contractX_blocks1_descend hmX3 hpV_le hstar_X hV hs_gt hs_le hXc hbX⟩)
        · exact Or.inr (Or.inl ⟨s - dstar - 1, by omega, by omega,
            blocksCross_XV_of_blocks1_oc (by omega) hstar_X (by omega) (by dsimp [L] at *; omega) hbX⟩)
      · exact absurd hbY (rect_no_yy (by omega) hinv.hstar)
      · rcases rect_cross_range (by omega) (by omega) hinv.hstar hbC with ⟨hlo, hhi⟩
        by_cases hpos : 1 ≤ delta
        · exact False.elim (rect_no_cross_pos_of_no_short hmX3 hmY_lo hinv.hstar hinv.huvz
            (fun p hp1 hpd hfm => absurd (hmin_V p hp1 (by omega) hfm) (by omega)) hpos hhi hbC)
        · let r := (-delta).toNat
          have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
          have hbC' : CrossBlocks X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
          have hr_ge : pV - dstar - 1 ≤ r := by
            by_cases hrl : dstar + 1 + r < L
            · rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by omega) hbC' with
                ⟨_, _, hYfm⟩
              have hVr : SelfOverlap (rectV X dstar (by omega)) (dstar + 1 + r) := fun k hk => by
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
          · have hbXV : CrossBlocks X (rectV X dstar (by omega)) c (-(r : Int)) := by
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
            rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by dsimp [r] at *; omega) hbC' with
              ⟨hdr, hYc, _⟩
            have hbC_desc := contract_rect_cross_descend hmX3 hmY_lo hpV_le hstar_X hinv.huvz hV hr_pV hdr hYc hbC'
            by_cases hr'_hi : dstar + (r - pV) < L'
            · exact Or.inl (Or.inr ⟨r - pV, hr'_hi, hbC_desc⟩)
            · exact Or.inr (Or.inr ⟨r - pV, by dsimp [L', L] at *; omega, by dsimp [mY', r] at *; omega, hbC_desc⟩)
    have hmkPair_bad : ∀ {ca cb : Fin q}, ca ≠ cb → P_bad ca → P_bad cb →
        ∃ t, CloseXPair X' dstar t ca cb ∨ CloseXPair X' dstar t cb ca := by
      rintro ca cb hab ⟨a₁, ha11, ha12, hba⟩ ⟨a₂, ha21, ha22, hbb⟩
      have hne : a₁ ≠ a₂ := fun h => hab (blocksCross_same_eq_col hba (h ▸ hbb))
      let V0 := rectV X dstar (by omega)
      have hminXV0 : ∀ u : PairPos mX L, pairAt X V0 u = .target ↔ u = .inl ⟨dstar, by omega⟩ := fun u => by
        cases u with
        | inl i => simpa [pairAt, Sum.inl.injEq, Fin.ext_iff] using hstar_X i
        | inr y =>
          constructor
          · intro hst
            have hst' := (hstar_X ⟨dstar + 1 + y.val, by dsimp [L] at *; omega⟩).mp hst
            dsimp at hst'; omega
          · intro h; cases h
      have hV0_uvz : CrossOverlap X V0 ((dstar : Int) + 1) := by
        constructor
        · intro h; omega
        · intro x hx y hy hrel
          dsimp [V0, rectV]
          have : (⟨dstar + 1 + y, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
          rw [this]
      have mkp : ∀ {r₁ r₂ : Nat} {c₁ c₂ : Fin q}, r₁ < r₂ → r₂ ≤ pV - 1 → r₂ - r₁ ≤ dstar →
          CrossBlocks X V0 c₁ (-(r₁ : Int)) → CrossBlocks X V0 c₂ (-(r₂ : Int)) →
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
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (h2pV : mX - dstar - 1 + 1 ≤ 2 * pV)
    (hnoY : ∀ q0, pV ≤ q0 → q0 ≤ mY - pV → ¬ SelfOverlap Y q0) :
    ∃ cg : Fin q, cg ≠ c₀ ∧ cg ≠ c₁ ∧ cg ≠ c₂ ∧ cg ≠ c₃ ∧
      Y ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ = .col cg ∧
      X ⟨dstar + pV, by omega⟩ = .col cg ∧
      (∀ v : PairPos mX mY, pairAt X Y v = .col cg →
        v = .inr ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ ∨ v = .inl ⟨dstar + pV, by omega⟩) := by
  have hmY_lo := hinv.hmY_lo; have hmY_le := hinv.hmY_le; have hd1 := hinv.hd1
  let k₀ := pV - 1
  let uY : PairPos mX mY := .inr ⟨k₀, by dsimp [k₀]; omega⟩
  let uX : PairPos mX mY := .inl ⟨dstar + 1 + k₀, by dsimp [k₀]; omega⟩
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
    have h := hinv.hstar (.inl i)
    simp only [pairAt, Sum.inl.injEq] at h
    exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
  have huv : ∀ v : PairPos mX mY, OverlapEdge X Y uY v ∨ OverlapEdge X Y uX v → v = uY ∨ v = uX := by
    intro v hv
    have hno_xx : ∀ {p : Nat}, 0 < p → p < mX → SelfOverlap X p → mX - dstar ≤ p :=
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
        have hnoY' : ∀ j : Fin mY, Y j ≠ .target := fun j hj => by cases (hinv.hstar (.inr j)).mp hj
        have hXd' : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY' hXd' hXd' hfc with hlo | hhi
        · dsimp [k₀] at hja; omega
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · right; subst h2; apply congrArg Sum.inl; apply Fin.ext; dsimp [uX]; omega
          · have := hmin_V _ (by omega) (by omega) (fullMatch1_V_of_cross_pos hmX3 hmY_lo hinv.huvz (by omega) hfc)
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
        have hnoY' : ∀ j : Fin mY, Y j ≠ .target := fun j hj => by cases (hinv.hstar (.inr j)).mp hj
        have hXd' : X ⟨dstar, by omega⟩ = .target := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        rcases rect_single_star_cross_range (by omega) (by omega) (by omega) (by omega) hnoY' hXd' hXd' hfc with hlo | hhi
        · dsimp [k₀] at hia; omega
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · left; subst h2; apply congrArg Sum.inr; apply Fin.ext; dsimp [uY]; omega
          · have := hmin_V _ (by omega) (by omega) (fullMatch1_V_of_cross_pos hmX3 hmY_lo hinv.huvz (by omega) hfc)
            dsimp [k₀] at hia; omega
      · dsimp [uX] at h1; cases h1
  have hnr_uY : ¬ ShellReach2 X Y dstar uY := by
    have hclosed : ∀ v : PairPos mX mY, ShellReach2 X Y dstar v → v ≠ uY ∧ v ≠ uX := by
      intro v hr
      induction hr with
      | shell w _ hdis =>
        constructor <;> intro heq <;> subst heq <;> dsimp [uY, uX, pairPosDist, posDist, k₀] at hdis <;> omega
      | @step a b _ hedge _ ih =>
        have hedge_symm := OverlapEdge.symm hedge
        constructor <;> intro heq <;> subst heq
        · rcases huv a (Or.inl hedge_symm) with h1 | h2
          · exact ih.1 h1
          · exact ih.2 h2
        · rcases huv a (Or.inr hedge_symm) with h1 | h2
          · exact ih.1 h1
          · exact ih.2 h2
    exact fun hr => (hclosed uY hr).1 rfl
  have huY_notst : Y ⟨k₀, by dsimp [k₀]; omega⟩ ≠ .target := fun hst => by
    have heq := (hinv.hstar uY).mp hst
    dsimp [uY] at heq; cases heq
  have huY_nq : Y ⟨k₀, by dsimp [k₀]; omega⟩ ≠ .hole := hinv.hnq uY
  obtain ⟨sy, hc_gap⟩ : ∃ sy, Y ⟨k₀, by dsimp [k₀]; omega⟩ = sy := ⟨_, rfl⟩
  cases sy with
  | target => exfalso; exact huY_notst hc_gap
  | hole => exfalso; exact huY_nq hc_gap
  | col cg =>
    have hcg0 : cg ≠ c₀ := fun h => hnr_uY (hinv.hreach uY (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))
    have hcg1 : cg ≠ c₁ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h]))))
    have hcg2 : cg ≠ c₂ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inr (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))))
    have hcg3 : cg ≠ c₃ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inr (Or.inr (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))))
    have huniq_cg : ∀ v : PairPos mX mY, pairAt X Y v = .col cg →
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
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {cg c : Fin q}
    (hmX3 : 2 * dstar + 3 ≤ mX) (hmY_lo : mX - dstar - 1 ≤ mY)
    (hpV_pos : 0 < pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hX_gap_col : X ⟨dstar + pV, by omega⟩ = .col cg)
    (huniq_cg : ∀ v : PairPos mX mY, pairAt X Y v = .col cg →
      v = .inr ⟨pV - 1, by omega⟩ ∨ v = .inl ⟨dstar + pV, by omega⟩)
    (hne_cg : c ≠ cg) (hbX : SelfBlocks X c s) :
    Blocks (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c := by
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
    · exact hne_cg (MaskedSym.col_inj hc).symm
    · exact absurd hst MaskedSym.col_ne_target
  exact Or.inl ⟨s - pV, contractX_blocks1_descend hmX3 hpV_le hstar_X hV (by omega) hs_le hXc hbX⟩

private theorem shortY_gap_cross_descend {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ cg c : Fin q} {delta : Int}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar)
    (hc_gap : Y ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ = .col cg)
    (huniq_cg : ∀ v : PairPos mX mY, pairAt X Y v = .col cg →
      v = .inr ⟨pV - 1, by have := hinv.hmY_lo; omega⟩ ∨ v = .inl ⟨dstar + pV, by omega⟩)
    (hne_cg : c ≠ cg) (hbC : CrossBlocks X Y c delta) :
    Blocks (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c := by
  have hmY_lo := hinv.hmY_lo; have hmY_le := hinv.hmY_le
  rcases rect_cross_range (by omega) (by omega) hinv.hstar hbC with ⟨hlo, hhi⟩
  by_cases hpos : 1 ≤ delta
  · exact False.elim (rect_no_cross_pos_of_no_short hmX3 hmY_lo hinv.hstar hinv.huvz
      (fun p hp1 hpd hfm => absurd (hmin_V p hp1 (by omega) hfm) (by omega)) hpos hhi hbC)
  · let r := (-delta).toNat
    have hr_eq : -(r : Int) = delta := by dsimp only [r]; omega
    have hr_le : r ≤ mY - 1 - dstar := by dsimp only [r]; omega
    have hbC' : CrossBlocks X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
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
        · exact hne_cg (MaskedSym.col_inj hc).symm
        · exact absurd hst MaskedSym.col_ne_target
      · omega
    exact Or.inr (Or.inr ⟨-((r - pV : Nat) : Int), contract_rect_cross_descend hmX3 hmY_lo hpV_le hstar_X hinv.huvz hV hr_ge_pV hdr hYc hbC'⟩)

private theorem shortY_gap_blocks2_descend {mX mY q dstar pV : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : ShortYInv X Y dstar c₀ c₁ c₂ c₃)
    (hmX3 : 2 * dstar + 3 ≤ mX) (hpV_pos : 0 < pV)
    (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ mX - dstar - 1 - dstar - 1)
    (hV : SelfOverlap (rectV X dstar (by omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < mX - dstar - 1 → SelfOverlap (rectV X dstar (by omega)) r → pV ≤ r)
    (h2pV : mX - dstar - 1 + 1 ≤ 2 * pV)
    (hnoY : ∀ q0, pV ≤ q0 → q0 ≤ mY - pV → ¬ SelfOverlap Y q0)
    (_h01 : c₀ ≠ c₁) (_h02 : c₀ ≠ c₂) (_h03 : c₀ ≠ c₃)
    (_h12 : c₁ ≠ c₂) (_h13 : c₁ ≠ c₃) (_h23 : c₂ ≠ c₃) :
    ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks X Y c → Blocks (contractX_ss X pV) (contractY_rect Y (mX - dstar - 1) pV) c := by
  have hmY_lo := hinv.hmY_lo
  have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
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
    ∀ (mX : Nat) {mY q dstar : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q)
      {c₀ c₁ c₂ c₃ : Fin q},
      ShortYInv X Y dstar c₀ c₁ c₂ c₃ →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ →
      c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      Blocks X Y c₀ → Blocks X Y c₁ →
      Blocks X Y c₂ → Blocks X Y c₃ → False := by
  intro mX
  induction mX using Nat.strongRecOn with
  | ind mX ih =>
    intro mY q dstar X Y c₀ c₁ c₂ c₃ hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    have hmX := hinv.hmX
    have hmY_lo := hinv.hmY_lo
    have hmY_le := hinv.hmY_le
    have hd1 := hinv.hd1
    by_cases hmX_eq : mX = 2 * dstar + 2
    · have hmin : HasMinTargetDist X Y dstar :=
        ⟨⟨.inl ⟨dstar, by omega⟩, (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl,
          by dsimp [pairPosDist, posDist]; omega⟩,
         fun u hu => by rw [(hinv.hstar u).mp hu]; dsimp [pairPosDist, posDist]; omega⟩
      have hvis : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole → ShellReach2 X Y dstar u := fun u hnq =>
        ShellReach2.shell u hnq (by
          cases u with
          | inl i => dsimp [pairPosDist, posDist]; omega
          | inr j => dsimp [pairPosDist, posDist]; omega)
      have hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v :=
        fun u v hu hv => by
          rw [(hinv.hstar u).mp hu, (hinv.hstar v).mp hv]
          exact TargetConn.refl (.inl ⟨dstar, by omega⟩) ((hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl)
      exact two_word_ccenter_at_most_three hmin (by omega) (by omega) hvis hsconn
        h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · have hmX3 : 2 * dstar + 3 ≤ mX := by omega
      let L := mX - dstar - 1
      let V := rectV X dstar (by omega)
      by_cases hex_short : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ SelfOverlap V p
      · rcases fullMatch1_V_min_exists (by rcases hex_short with ⟨p, hp1, hpd, hfm⟩; exact ⟨p, hp1, by dsimp [L] at *; omega, hfm⟩) with
          ⟨pV, hpV_pos, hpV_lt, hV, hmin_V⟩
        have hpV_le : pV ≤ dstar := by
          rcases hex_short with ⟨p, hp1, hpd, hfm⟩
          exact Nat.le_trans (hmin_V p hp1 (by dsimp [L] at *; omega) hfm) hpd
        exact shortY_short_pV_at_most_three hd1 hmX3 hmY_lo hmY_le hinv.hstar hinv.hnq hinv.huvz
          hpV_pos hpV_le hV hmin_V h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
      · by_cases hex_mid : ∃ p, 1 ≤ p ∧ p ≤ L - dstar - 1 ∧ SelfOverlap V p
        · rcases fullMatch1_V_min_exists (by rcases hex_mid with ⟨p, hp1, hple, hfm⟩; exact ⟨p, hp1, by dsimp [L] at *; omega, hfm⟩) with
            ⟨pV, hpV_pos, hpV_lt, hV, hmin_V⟩
          have hpV_le : pV ≤ L - dstar - 1 := by
            rcases hex_mid with ⟨p, hp1, hple, hfm⟩
            exact Nat.le_trans (hmin_V p hp1 (by dsimp [L] at *; omega) hfm) hple
          have hpV_ge : dstar + 1 ≤ pV := Classical.byContradiction fun hlt =>
            hex_short ⟨pV, hpV_pos, by omega, hV⟩
          by_cases hbranchA : L + 1 ≤ 2 * pV ∧ (∀ q0, pV ≤ q0 → q0 ≤ mY - pV → ¬ SelfOverlap Y q0)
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
            by_cases hbranchC : ∃ q0, 1 ≤ q0 ∧ q0 ≤ dstar ∧ SelfOverlap V' q0
            · rcases fullMatch1_V_min_exists (by rcases hbranchC with ⟨q0, hq1, hqd, hfm⟩; exact ⟨q0, hq1, by dsimp [L', mX'] at *; omega, hfm⟩) with
                ⟨p', hp'_pos, hp'_lt, hV', hmin_V'⟩
              have hp'_le : p' ≤ dstar := by
                rcases hbranchC with ⟨q0, hq1, hqd, hfm⟩
                exact Nat.le_trans (hmin_V' q0 hq1 (by dsimp [L', mX'] at *; omega) hfm) hqd
              exact shortY_caseIII_at_most_three hinv hmX3 hpV_pos hpV_ge (by dsimp [L] at *; omega)
                hV hmin_V hp'_pos hp'_le hV' hmin_V' h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
            · -- Branch B
              have hV_contract : ∀ {q0 : Nat}, pV < q0 → q0 < L → SelfOverlap V q0 → SelfOverlap V' (q0 - pV) :=
                fun {q0} hlt hqL hVq k hk => by
                  dsimp [V', rectV, X', contractX_ss]
                  have h1 := hVq k (by dsimp [L] at *; omega)
                  have h2 := hV (k + (q0 - pV)) (by dsimp [L] at *; omega)
                  dsimp [V, rectV] at h1 h2
                  have hidx : (⟨dstar + 1 + (k + (q0 - pV) + pV), by omega⟩ : Fin mX) =
                      ⟨dstar + 1 + (k + q0), by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx] at h2; rw [h1, ← h2]
              have hhalf : 2 * pV ≤ L ∨ (L + 1 ≤ 2 * pV ∧ 2 * pV ≤ mY ∧ SelfOverlap Y pV) := by
                by_cases h2p : L + 1 ≤ 2 * pV
                · right
                  by_cases h2pm : 2 * pV ≤ mY
                  · refine ⟨h2p, h2pm, Classical.byContradiction fun hnoYpV => ?_⟩
                    have hex_q0 : ∃ q0, pV ≤ q0 ∧ q0 ≤ mY - pV ∧ SelfOverlap Y q0 :=
                      Classical.byContradiction fun hno => hbranchA ⟨h2p, fun q0 h1 h2 hf => hno ⟨q0, h1, h2, hf⟩⟩
                    rcases hex_q0 with ⟨q0, hq0_ge, hq0_le, hfm_q0⟩
                    have hq0_gt : pV < q0 := Classical.byContradiction fun hle =>
                      hnoYpV ((show q0 = pV by omega) ▸ hfm_q0)
                    have hVq : SelfOverlap V q0 := fullMatch1_V_of_lt_L_oc (by omega) hmY_lo hinv.huvz hfm_q0
                    exact hbranchC ⟨q0 - pV, by omega, by dsimp [L] at *; omega, hV_contract hq0_gt (by dsimp [L] at *; omega) hVq⟩
                  · exact False.elim (hbranchA ⟨h2p, fun q0 h1 h2 _ => by omega⟩)
                · left; omega
              have hstar_X : ∀ i : Fin mX, X i = .target ↔ i.val = dstar := fun i => by
                have h := hinv.hstar (.inl i)
                simp only [pairAt, Sum.inl.injEq] at h
                exact ⟨fun hst => congrArg Fin.val (h.mp hst), fun hv => h.mpr (Fin.ext hv)⟩
              have hdesc_B : ∀ {c : Fin q}, Blocks X Y c → Blocks X' Y' c := by
                intro c hb
                rcases contract_rect_basic hinv hmX3 hpV_pos (by dsimp [L] at *; omega) with
                  ⟨hmX', hmY'_lo, hmY'_le, hstar', hnq', huvz'⟩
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
                      exact hbranchC ⟨s - pV, by omega, by omega, hV_contract (by omega) (by dsimp [L] at *; omega) hVs⟩
                  · exact Or.inl ⟨s - pV, contractX_blocks1_descend hmX3 (by dsimp [L] at *; omega) hstar_X hV (by omega) hs_le hXc hbX⟩
                · exact absurd hbY (rect_no_yy (by omega) hinv.hstar)
                · rcases rect_cross_range (by omega) (by omega) hinv.hstar hbC with ⟨hlo, hhi⟩
                  by_cases hpos : 1 ≤ delta
                  · exact False.elim (rect_no_cross_pos_of_no_short hmX3 hmY_lo hinv.hstar hinv.huvz
                      (fun p hp1 hpd hfm => hex_short ⟨p, hp1, hpd, hfm⟩) hpos hhi hbC)
                  · let r := (-delta).toNat
                    have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
                    have hbC' : CrossBlocks X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
                    rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by dsimp [r] at *; omega) hbC' with
                      ⟨hdr, hYc, _⟩
                    by_cases hr_pV : pV ≤ r
                    · exact Or.inr (Or.inr ⟨-((r - pV : Nat) : Int), contract_rect_cross_descend hmX3 hmY_lo (by dsimp [L] at *; omega) hstar_X hinv.huvz hV hr_pV hdr hYc hbC'⟩)
                    · have hrl : dstar + r < L := by dsimp [L] at *; omega
                      rcases rect_cross_nonpos_info (by omega) hmY_lo hinv.hstar hinv.huvz (by omega) hbC' with
                        ⟨_, _, hYfm⟩
                      have hVr : SelfOverlap V (dstar + 1 + r) := fun k hk => by
                        dsimp [V, rectV]
                        have h1 := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
                        have h2 := hYfm k (by omega) (by omega)
                        have h3 := hinv.huvz.2 (dstar + 1 + (k + (dstar + 1 + r))) (by omega)
                          (k + (dstar + 1 + r)) (by omega) (by omega)
                        exact h1.trans (h2.trans h3.symm)
                      have hge := hmin_V (dstar + 1 + r) (by omega) (by omega) hVr
                      by_cases hgt_pV : pV < dstar + 1 + r
                      · exfalso
                        exact hbranchC ⟨dstar + 1 + r - pV, by omega, by omega, hV_contract hgt_pV (by dsimp [L] at *; omega) hVr⟩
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
        · exact shortY_no_mid_at_most_three hd1 hmX3 hmY_lo hmY_le hinv.hstar hinv.huvz
            (fun p hp1 hpd hfm => hex_short ⟨p, hp1, hpd, hfm⟩)
            (fun p hp1 hpm hfm => hex_mid ⟨p, hp1, by dsimp [L]; omega, hfm⟩)
            h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3

theorem rect_shortY_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hinv : OneSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmYX : mY ≤ mX)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False :=
  shortY_inv_at_most_three mX X Y
    ⟨hinv.hd1, by have := hinv.hmX; omega, hinv.hmY, hmYX,
     hinv.hstar, hinv.hnq, hinv.huvz, hinv.hreach, hinv.hunreach⟩
    h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3