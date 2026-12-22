/-
  Formalization of the elementary masked-word boundary-shell theorems:
    1. `two_word_dstar_zero_of_blk_reach`: `d* = 0` ceiling (`≤ 3` colours total).
    2. `two_word_1h_at_most_three`: complete `1H` theorem (single `*`, arbitrary `mX, mY`).
    3. `two_word_ccenter_at_most_three`: complete `C_center` theorem (`mX, mY ≤ 2*d* + 2`).
  Zero external dependencies (Lean 4 core only).
-/
import WordOverlapProofs.Pair.SelfPush

namespace WordOverlapProofs.Pair

/-! ### Part 1: Two-Word `d* = 0` Theorem -/

theorem fullMatchEdge_eq {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (he : OverlapEdge X Y u v) :
    pairAt X Y u = pairAt X Y v := by
  rcases he with ⟨i₁, i₂, p, _, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, _, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, delta, hfm, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h := hfm i₁.val (by omega)
    have ha : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext hi.symm
    rw [ha] at h
    exact h
  · have h := hfm i₁.val (by omega)
    have ha : (⟨i₁.val + p, by omega⟩ : Fin mX) = i₂ := Fin.ext hi.symm
    rw [ha] at h
    exact h.symm
  · have h := hfm j₁.val (by omega)
    have ha : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂ := Fin.ext hj.symm
    rw [ha] at h
    exact h
  · have h := hfm j₁.val (by omega)
    have ha : (⟨j₁.val + p, by omega⟩ : Fin mY) = j₂ := Fin.ext hj.symm
    rw [ha] at h
    exact h.symm
  · exact hfm.2 i.val i.isLt j.val j.isLt hrel
  · exact (hfm.2 i.val i.isLt j.val j.isLt hrel).symm

theorem reach2_preserves_sym {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u : PairPos mX mY} (hr : ShellReach2 X Y dstar u) :
    ∃ v : PairPos mX mY, pairPosDist mX mY v ≤ dstar ∧ pairAt X Y v = pairAt X Y u := by
  induction hr with
  | shell u _ hle =>
    exact ⟨u, hle, rfl⟩
  | step u v _ hedge _ ih =>
    rcases ih with ⟨w, hw_le, hweq⟩
    exact ⟨w, hw_le, hweq.trans (fullMatchEdge_eq hedge)⟩

theorem blocks1_color_occurs {m q s : Nat} {X : MaskedWord m q} {c : Fin q}
    (hb : SelfBlocks X c s) : ∃ i : Fin m, X i = .col c := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨_, hc⟩ | ⟨hc, _⟩⟩
  · exact ⟨⟨j + s, hj⟩, hc⟩
  · exact ⟨⟨j, by omega⟩, hc⟩

theorem blocks2_color_occurs {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    (hb : Blocks X Y c) : ∃ u : PairPos mX mY, pairAt X Y u = .col c := by
  rcases hb with ⟨s, hx⟩ | ⟨s, hy⟩ | ⟨delta, hxy⟩
  · rcases blocks1_color_occurs hx with ⟨i, hi⟩
    exact ⟨.inl i, hi⟩
  · rcases blocks1_color_occurs hy with ⟨j, hj⟩
    exact ⟨.inr j, hj⟩
  · rcases hxy.2 with ⟨x, hx, y, hy, _, ⟨_, hc⟩ | ⟨hc, _⟩⟩
    · exact ⟨.inr ⟨y, hy⟩, hc⟩
    · exact ⟨.inl ⟨x, hx⟩, hc⟩

/-- Boundary pigeonhole for `d* = 0`, requiring `ShellReach2` only on slots carrying the
    four blocked colours `c₀, c₁, c₂, c₃`. -/
theorem two_word_dstar_zero_of_blk_reach {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y 0)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hr0 : ∀ u : PairPos mX mY, pairAt X Y u = .col c₀ → ShellReach2 X Y 0 u)
    (hr1 : ∀ u : PairPos mX mY, pairAt X Y u = .col c₁ → ShellReach2 X Y 0 u)
    (hr2 : ∀ u : PairPos mX mY, pairAt X Y u = .col c₂ → ShellReach2 X Y 0 u)
    (hr3 : ∀ u : PairPos mX mY, pairAt X Y u = .col c₃ → ShellReach2 X Y 0 u)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have hcol_shell : ∀ {c : Fin q},
      (∀ u : PairPos mX mY, pairAt X Y u = .col c → ShellReach2 X Y 0 u) →
      Blocks X Y c →
      ∃ v : PairPos mX mY, pairPosDist mX mY v = 0 ∧ pairAt X Y v = .col c := by
    intro c hrc hbc
    rcases blocks2_color_occurs hbc with ⟨u, hu⟩
    rcases reach2_preserves_sym (hrc u hu) with ⟨v, hv0, hveq⟩
    exact ⟨v, by omega, hveq.trans hu⟩
  rcases hmin.1 with ⟨vstar, hvstar_st, hvstar_d0⟩
  rcases hcol_shell hr0 hb0 with ⟨v₀, hv0_d, hv0_c⟩
  rcases hcol_shell hr1 hb1 with ⟨v₁, hv1_d, hv1_c⟩
  rcases hcol_shell hr2 hb2 with ⟨v₂, hv2_d, hv2_c⟩
  rcases hcol_shell hr3 hb3 with ⟨v₃, hv3_d, hv3_c⟩
  let toB : PairPos mX mY → Nat
    | .inl i => if i.val = 0 then 0 else 1
    | .inr j => if j.val = 0 then 2 else 3
  have toB_lt : ∀ v, toB v < 4 := fun v => by cases v <;> (dsimp [toB]; split <;> omega)
  have toB_eq_imp : ∀ {v w : PairPos mX mY},
      pairPosDist mX mY v = 0 → pairPosDist mX mY w = 0 → toB v = toB w → v = w := by
    intro v w hv hw heq
    cases v with
    | inl iv =>
      cases w with
      | inl iw =>
        dsimp [pairPosDist, posDist, toB] at hv hw heq
        by_cases h1 : iv.val = 0 <;> by_cases h2 : iw.val = 0 <;> simp [h1, h2] at heq
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · exact congrArg Sum.inl (Fin.ext (by omega))
      | inr jw => dsimp [toB] at heq; split at heq <;> split at heq <;> omega
    | inr jv =>
      cases w with
      | inl iw => dsimp [toB] at heq; split at heq <;> split at heq <;> omega
      | inr jw =>
        dsimp [pairPosDist, posDist, toB] at hv hw heq
        by_cases h1 : jv.val = 0 <;> by_cases h2 : jw.val = 0 <;> simp [h1, h2] at heq
        · exact congrArg Sum.inr (Fin.ext (by omega))
        · exact congrArg Sum.inr (Fin.ext (by omega))
  have hs_ne : ∀ {w : PairPos mX mY} {c : Fin q},
      pairPosDist mX mY w = 0 → pairAt X Y w = .col c → toB vstar ≠ toB w := by
    intro w c hw hwc heq
    have := toB_eq_imp hvstar_d0 hw heq; subst this; rw [hvstar_st] at hwc; exact MaskedSym.target_ne_col hwc
  have hc_ne : ∀ {v w : PairPos mX mY} {ca cb : Fin q},
      pairPosDist mX mY v = 0 → pairPosDist mX mY w = 0 →
      ca ≠ cb → pairAt X Y v = .col ca → pairAt X Y w = .col cb → toB v ≠ toB w := by
    intro v w ca cb hv hw hne hvc hwc heq
    have := toB_eq_imp hv hw heq; subst this; exact hne (MaskedSym.col_inj (hvc.symm.trans hwc))
  have := toB_lt vstar; have := toB_lt v₀; have := toB_lt v₁; have := toB_lt v₂; have := toB_lt v₃
  have := hs_ne hv0_d hv0_c; have := hs_ne hv1_d hv1_c; have := hs_ne hv2_d hv2_c; have := hs_ne hv3_d hv3_c
  have := hc_ne hv0_d hv1_d h01 hv0_c hv1_c; have := hc_ne hv0_d hv2_d h02 hv0_c hv2_c
  have := hc_ne hv0_d hv3_d h03 hv0_c hv3_c; have := hc_ne hv1_d hv2_d h12 hv1_c hv2_c
  have := hc_ne hv1_d hv3_d h13 hv1_c hv3_c; have := hc_ne hv2_d hv3_d h23 hv2_c hv3_c
  omega

/-! ### Part 2: Symmetries for `SelfBlocks`, `CrossBlocks`, `Blocks` -/

theorem blocksCross_swap {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c : Fin q} {delta : Int} (hb : CrossBlocks X Y c delta) :
    CrossBlocks Y X c (-delta) := by
  constructor
  · intro y hy x hx hrel
    have h := hb.1 x hx y hy (by omega)
    rcases h with ⟨hnqx, hnqy, hcase⟩
    refine ⟨hnqy, hnqx, ?_⟩
    rcases hcase with heq | ⟨hst, hc⟩ | ⟨hc, hst⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨hc, hst⟩)
    · exact Or.inr (Or.inl ⟨hst, hc⟩)
  · rcases hb.2 with ⟨x, hx, y, hy, hrel, hw⟩
    refine ⟨y, hy, x, hx, by omega, ?_⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem blocksCross_reverse {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c : Fin q} {delta : Int} (hb : CrossBlocks X Y c delta) :
    CrossBlocks X.reverse Y.reverse c ((mX : Int) - (mY : Int) - delta) := by
  constructor
  · intro x hx y hy hrel
    dsimp [MaskedWord.reverse]
    exact hb.1 (mX - 1 - x) (by omega) (mY - 1 - y) (by omega) (by omega)
  · rcases hb.2 with ⟨x, hx, y, hy, hrel, hw⟩
    refine ⟨mX - 1 - x, by omega, mY - 1 - y, by omega, by omega, ?_⟩
    dsimp [MaskedWord.reverse]
    have ha : (⟨mX - 1 - (mX - 1 - x), by omega⟩ : Fin mX) = ⟨x, hx⟩ :=
      Fin.ext (by dsimp; omega)
    have hb_idx : (⟨mY - 1 - (mY - 1 - y), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hb_idx]
    exact hw

theorem blocks2_swap {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    (hb : Blocks X Y c) : Blocks Y X c := by
  rcases hb with h | h | ⟨delta, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨-delta, blocksCross_swap h⟩)

theorem blocks2_reverse {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    (hb : Blocks X Y c) : Blocks X.reverse Y.reverse c := by
  rcases hb with ⟨s, h⟩ | ⟨s, h⟩ | ⟨delta, h⟩
  · exact Or.inl ⟨s, blocks1_reverse h⟩
  · exact Or.inr (Or.inl ⟨s, blocks1_reverse h⟩)
  · exact Or.inr (Or.inr ⟨(mX : Int) - (mY : Int) - delta, blocksCross_reverse h⟩)

theorem blocksCross_same_eq_col {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {delta : Int} {c₁ c₂ : Fin q}
    (hb₁ : CrossBlocks X Y c₁ delta) (hb₂ : CrossBlocks X Y c₂ delta) : c₁ = c₂ := by
  rcases hb₁.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
  · have h2 := (hb₂.1 x hx y hy hrel).2.2
    rw [hst, hc] at h2
    rcases h2 with h | ⟨_, hcc⟩ | ⟨_, hcs⟩
    · exact absurd h MaskedSym.target_ne_col
    · exact MaskedSym.col_inj hcc
    · exact absurd hcs MaskedSym.col_ne_target
  · have h2 := (hb₂.1 x hx y hy hrel).2.2
    rw [hc, hst] at h2
    rcases h2 with h | ⟨hcs, _⟩ | ⟨hcc, _⟩
    · exact absurd h MaskedSym.col_ne_target
    · exact absurd hcs MaskedSym.col_ne_target
    · exact MaskedSym.col_inj hcc

/-! ### Part 3: Complete Proof of `1H` -/

private theorem mod_gcd_eq_of_eq {a b g x y : Nat}
    (ha : g ∣ x) (hb : g ∣ y) (heq : a + x = b + y) : a % g = b % g := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  have h1 := Nat.add_mul_mod_self_right a ka g
  have h2 := Nat.add_mul_mod_self_right b kb g
  rw [← h1, ← h2, Nat.mul_comm ka g, ← hka, Nat.mul_comm kb g, ← hkb, heq]

private structure Canon1H {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) : Prop where
  hmX : 2 * dstar + 1 ≤ mX
  xstar : X ⟨dstar, by omega⟩ = .target
  uniq : ∀ u : PairPos mX mY, pairAt X Y u = .target → u = .inl ⟨dstar, by omega⟩
  outer : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole

private theorem canon1h_star_only_X {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) {i : Fin mX} (h : X i = .target) : i.val = dstar := by
  have heq := hc.uniq (.inl i) h
  cases heq
  rfl

private theorem canon1h_no_star_Y {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) (j : Fin mY) : Y j ≠ .target := by
  intro h
  have heq := hc.uniq (.inr j) h
  cases heq

private theorem canon1h_no_blocks1_Y {mX mY q dstar s : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) (c : Fin q) (hb : SelfBlocks Y c s) : False := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · exact canon1h_no_star_Y hc _ hst
  · exact canon1h_no_star_Y hc _ hst

private theorem canon1h_cross_k {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) {c : Fin q} {delta : Int} (hb : CrossBlocks X Y c delta) :
    ∃ (k : Nat) (hk : k < mY),
      (dstar : Int) - delta = (k : Int) ∧ Y ⟨k, hk⟩ = .col c := by
  rcases hb.2 with ⟨x, hx, y, hy, hrel, ⟨hx_st, hy_c⟩ | ⟨hx_c, hy_st⟩⟩
  · have hxd : x = dstar := canon1h_star_only_X hc hx_st
    subst hxd
    exact ⟨y, hy, hrel, hy_c⟩
  · exact absurd hy_st (canon1h_no_star_Y hc ⟨y, hy⟩)

private theorem canon1h_cross_agree {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c : Fin q} {delta : Int} (hb : CrossBlocks X Y c delta)
    (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY) (hrel : (x : Int) - delta = (y : Int))
    (hx_ne : x ≠ dstar) (hc_canon : Canon1H X Y dstar) :
    X ⟨x, hx⟩ = Y ⟨y, hy⟩ := by
  rcases (hb.1 x hx y hy hrel).2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd (canon1h_star_only_X hc_canon hst) hx_ne
  · exact absurd hst (canon1h_no_star_Y hc_canon ⟨y, hy⟩)

private theorem canon1h_blocks1_agree {mX mY q dstar s : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {c : Fin q} (hb : SelfBlocks X c s) (hc_canon : Canon1H X Y dstar)
    (j : Nat) (hj : j + s < mX) (h1 : j ≠ dstar) (h2 : j + s ≠ dstar) :
    X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ := by
  rcases blocks1_pair_rel hb hj with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd (canon1h_star_only_X hc_canon hst) h1
  · exact absurd (canon1h_star_only_X hc_canon hst) h2

private theorem canon1h_three_cross_comm {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) (_hmX_le : mX ≤ 2 * dstar + 2)
    {d₁ d₂ d₃ : Int} {c₁ c₂ c₃ : Fin q}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hp : d₂ - d₁ ≤ (mX - 1 - dstar : Int))
    (hq : d₃ - d₂ ≤ (dstar : Int))
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂) (hb₃ : CrossBlocks X Y c₃ d₃) :
    c₁ = c₃ := by
  rcases canon1h_cross_k hc hb₁ with ⟨k₁, hk₁, hk₁_rel, hk₁_col⟩
  rcases canon1h_cross_k hc hb₂ with ⟨k₂, hk₂, hk₂_rel, hk₂_col⟩
  rcases canon1h_cross_k hc hb₃ with ⟨k₃, hk₃, hk₃_rel, hk₃_col⟩
  let qn : Nat := (d₃ - d₂).toNat
  let pn : Nat := (d₂ - d₁).toNat
  have hqn : 1 ≤ qn ∧ qn ≤ dstar := by dsimp [qn]; omega
  have hpn : 1 ≤ pn ∧ pn ≤ mX - 1 - dstar := by dsimp [pn]; omega
  have hq_k : k₃ + qn = k₂ := by dsimp [qn]; omega
  have hp_k : k₂ + pn = k₁ := by dsimp [pn]; omega
  have hXdq_Y3 : X ⟨dstar - qn, by omega⟩ = .col c₃ := by
    have h := canon1h_cross_agree hb₂ (dstar - qn) (by omega) k₃ hk₃ (by omega) (by omega) hc
    rw [hk₃_col] at h
    exact h
  have hXdq_Yp : X ⟨dstar - qn, by omega⟩ = Y ⟨k₃ + pn, by omega⟩ :=
    canon1h_cross_agree hb₁ (dstar - qn) (by omega) (k₃ + pn) (by omega) (by omega) (by omega) hc
  have hXdp_Yp : X ⟨dstar + pn, by omega⟩ = Y ⟨k₃ + pn, by omega⟩ :=
    canon1h_cross_agree hb₃ (dstar + pn) (by omega) (k₃ + pn) (by omega) (by omega) (by omega) hc
  have hXdp_Y1 : X ⟨dstar + pn, by omega⟩ = .col c₁ := by
    have h := canon1h_cross_agree hb₂ (dstar + pn) (by omega) k₁ hk₁ (by omega) (by omega) hc
    rw [hk₁_col] at h
    exact h
  exact MaskedSym.col_inj (hXdp_Y1.symm.trans (hXdp_Yp.trans (hXdq_Yp.symm.trans hXdq_Y3)))

private theorem canon1h_four_cross_absurd {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {d₁ d₂ d₃ d₄ : Int} {c₁ c₂ c₃ c₄ : Fin q}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃) (h34 : d₃ < d₄)
    (h13 : c₁ ≠ c₃) (h24 : c₂ ≠ c₄)
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂)
    (hb₃ : CrossBlocks X Y c₃ d₃) (hb₄ : CrossBlocks X Y c₄ d₄) : False := by
  rcases canon1h_cross_k hc hb₁ with ⟨k₁, hk₁, hk₁_rel, hk₁_col⟩
  rcases canon1h_cross_k hc hb₂ with ⟨k₂, hk₂, hk₂_rel, hk₂_col⟩
  rcases canon1h_cross_k hc hb₃ with ⟨k₃, hk₃, hk₃_rel, hk₃_col⟩
  rcases canon1h_cross_k hc hb₄ with ⟨k₄, hk₄, hk₄_rel, hk₄_col⟩
  obtain ⟨g₁, hg₁_int⟩ : ∃ g₁ : Nat, (g₁ : Int) = d₂ - d₁ := ⟨(d₂ - d₁).toNat, by omega⟩
  obtain ⟨g₂, hg₂_int⟩ : ∃ g₂ : Nat, (g₂ : Int) = d₃ - d₂ := ⟨(d₃ - d₂).toNat, by omega⟩
  obtain ⟨g₃, hg₃_int⟩ : ∃ g₃ : Nat, (g₃ : Int) = d₄ - d₃ := ⟨(d₄ - d₃).toNat, by omega⟩
  have hg₁_pos : 1 ≤ g₁ := by omega
  have hg₂_pos : 1 ≤ g₂ := by omega
  have hg₃_pos : 1 ≤ g₃ := by omega
  have hg_k12 : k₂ + g₁ = k₁ := by omega
  have hg_k23 : k₃ + g₂ = k₂ := by omega
  have hg_k34 : k₄ + g₃ = k₃ := by omega
  by_cases hg2_le : g₂ ≤ dstar
  · by_cases hg1_le : g₁ ≤ mX - 1 - dstar
    · exact h13 (canon1h_three_cross_comm hc hmX_le h12 h23
        (by omega) (by omega) hb₁ hb₂ hb₃)
    · have hg3_le : g₃ ≤ dstar := by
        have := hc.hmX
        omega
      exact h24 (canon1h_three_cross_comm hc hmX_le h23 h34
        (by have := hc.hmX; omega) (by omega) hb₂ hb₃ hb₄)
  · have hg2_ge : dstar + 1 ≤ g₂ := by omega
    have hg13_le : g₁ + g₃ ≤ dstar := by omega
    have hmX_ge : 2 * dstar + 1 ≤ mX := hc.hmX
    have hk2_ge : dstar + 2 ≤ k₂ := by omega
    have hyL_eq : (k₂ - dstar) + dstar = k₂ := by omega
    let yL := k₂ - dstar
    let yR := k₃ + (mX - 1 - dstar)
    let lenO := mX - g₂
    have hyL_gt_k3 : k₃ < yL := by dsimp [yL]; omega
    have hyR_lt_k1 : yR + g₁ ≤ k₁ := by dsimp [yR]; omega
    have hyR_lt_mY : yR < mY := by omega
    have hlenO_eq : yL + lenO = yR + 1 := by dsimp [yL, lenO, yR]; omega
    have hlenO_le : lenO ≤ dstar + 1 := by dsimp [lenO]; omega
    have hlenO_ge : g₁ + g₃ ≤ lenO := by dsimp [lenO]; omega
    let O : Word lenO (q + 2) := fun i => (Y ⟨yL + i.val, by omega⟩).toFin
    have hO_p1 : HasPeriod O g₁ := by
      intro j hj
      dsimp [O]
      have hj_lt_d : j < dstar := by dsimp [lenO] at hj; omega
      have h1 := canon1h_cross_agree hb₂ j (by omega) (yL + j) (by omega)
        (by dsimp [yL]; omega) (by omega) hc
      have h2 := canon1h_cross_agree hb₁ j (by omega) (yL + (g₁ + j)) (by omega)
        (by dsimp [yL]; omega) (by omega) hc
      exact congrArg MaskedSym.toFin (h2.symm.trans h1)
    have hO_p3 : HasPeriod O g₃ := by
      intro j hj
      dsimp [O]
      have hx_ge : dstar + 1 ≤ yL + j - k₄ + dstar := by dsimp [yL]; omega
      have hx_lt : yL + j - k₄ + dstar < mX := by dsimp [yL, lenO] at *; omega
      have h1 := canon1h_cross_agree hb₄ (yL + j - k₄ + dstar) hx_lt
        (yL + j) (by omega) (by dsimp [yL]; omega) (by omega) hc
      have h2 := canon1h_cross_agree hb₃ (yL + j - k₄ + dstar) hx_lt
        (yL + (g₃ + j)) (by omega) (by dsimp [yL]; omega) (by omega) hc
      exact congrArg MaskedSym.toFin (h2.symm.trans h1)
    have hO_fw : HasPeriod O (Nat.gcd g₁ g₃) :=
      fine_wilf hO_p1 hO_p3 hg₁_pos hg₃_pos (by
        have : Nat.gcd g₁ g₃ ≤ g₁ := Nat.le_of_dvd hg₁_pos (Nat.gcd_dvd_left g₁ g₃)
        omega)
    have hstep_g3 : ∀ (t : Nat) (y : Nat) (hyL : k₃ ≤ y) (hyR : y + t * g₃ ≤ yR),
        Y ⟨y, by omega⟩ = Y ⟨y + t * g₃, by omega⟩ := by
      intro t
      induction t with
      | zero =>
        intro y hyL hyR
        simp
      | succ t iht =>
        intro y hyL hyR
        have ht_add : (t + 1) * g₃ = t * g₃ + g₃ := Nat.succ_mul t g₃
        have hy_prev : Y ⟨y, by omega⟩ = Y ⟨y + t * g₃, by omega⟩ :=
          iht y hyL (by rw [ht_add] at hyR; omega)
        have hy_sum_R : y + t * g₃ + g₃ ≤ yR := by rw [ht_add] at hyR; omega
        have hx_le : (y + t * g₃) - k₃ + dstar + g₃ < mX := by
          dsimp [yR] at hy_sum_R
          omega
        have ha := canon1h_cross_agree hb₄ ((y + t * g₃) - k₃ + dstar + g₃) hx_le
          (y + t * g₃) (by omega) (by omega) (by omega) hc
        have hb := canon1h_cross_agree hb₃ ((y + t * g₃) - k₃ + dstar + g₃) hx_le
          (y + t * g₃ + g₃) (by omega) (by omega) (by omega) hc
        have hstep1 : Y ⟨y + t * g₃, by omega⟩ = Y ⟨y + t * g₃ + g₃, by omega⟩ := ha.symm.trans hb
        have hidx : (⟨y + (t + 1) * g₃, by omega⟩ : Fin mY) = ⟨y + t * g₃ + g₃, by omega⟩ :=
          Fin.ext (by dsimp; rw [ht_add]; omega)
        rw [hidx]
        exact hy_prev.trans hstep1
    have hland : ∀ (a : Nat) (ha_ge : k₃ ≤ a) (ha_le : a ≤ k₃ + g₁),
        ∃ (i : Fin lenO) (t : Nat), yL + i.val = a + t * g₃ ∧ yL ≤ a + t * g₃ ∧ a + t * g₃ ≤ yR := by
      intro a ha_ge ha_le
      by_cases hay : yL ≤ a
      · have ha_R : a ≤ yR := by dsimp [yR]; omega
        refine ⟨⟨a - yL, by omega⟩, 0, by simp; omega, by simpa using hay, by simpa using ha_R⟩
      · let q_step := (yL - a + g₃ - 1) / g₃
        have hdiv : (yL - a + g₃ - 1) = q_step * g₃ + (yL - a + g₃ - 1) % g₃ := by
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod _ _).symm
        have hmod : (yL - a + g₃ - 1) % g₃ < g₃ := Nat.mod_lt _ hg₃_pos
        have hy_ge : yL ≤ a + q_step * g₃ := by omega
        have hy_lt : a + q_step * g₃ < yL + g₃ := by omega
        have hy_R : a + q_step * g₃ ≤ yR := by omega
        refine ⟨⟨a + q_step * g₃ - yL, by omega⟩, q_step, by dsimp; omega, hy_ge, hy_R⟩
    rcases hland k₃ (Nat.le_refl _) (by omega) with ⟨i₃, t₃, hi₃_eq, _, hi₃_R⟩
    rcases hland (k₃ + g₁) (by omega) (Nat.le_refl _) with ⟨i₁, t₁, hi₁_eq, _, hi₁_R⟩
    have hY_c1 : Y ⟨k₃ + g₁, by omega⟩ = .col c₁ := by
      have hx1 := canon1h_cross_agree hb₂ (dstar + g₁) (by omega) k₁ hk₁ (by omega) (by omega) hc
      have hx2 := canon1h_cross_agree hb₃ (dstar + g₁) (by omega) (k₃ + g₁) (by omega) (by omega) (by omega) hc
      rw [hk₁_col] at hx1
      exact hx2.symm.trans hx1
    have hO3 : O i₃ = (MaskedSym.col c₃ : MaskedSym q).toFin := by
      dsimp [O]
      have h1 := hstep_g3 t₃ k₃ (Nat.le_refl _) hi₃_R
      have hidx : (⟨yL + i₃.val, by omega⟩ : Fin mY) = ⟨k₃ + t₃ * g₃, by omega⟩ :=
        Fin.ext (by dsimp; exact hi₃_eq)
      rw [hidx, ← h1, hk₃_col]
    have hO1 : O i₁ = (MaskedSym.col c₁ : MaskedSym q).toFin := by
      dsimp [O]
      have h1 := hstep_g3 t₁ (k₃ + g₁) (by omega) hi₁_R
      have hidx : (⟨yL + i₁.val, by omega⟩ : Fin mY) = ⟨k₃ + g₁ + t₁ * g₃, by omega⟩ :=
        Fin.ext (by dsimp; exact hi₁_eq)
      rw [hidx, ← h1, hY_c1]
    have hmod_eq : i₃.val % Nat.gcd g₁ g₃ = i₁.val % Nat.gcd g₁ g₃ := by
      rcases Nat.gcd_dvd_left g₁ g₃ with ⟨a₁, ha₁⟩
      rcases Nat.gcd_dvd_right g₁ g₃ with ⟨a₃, ha₃⟩
      exact mod_gcd_eq_of_eq
        ⟨a₁ + t₁ * a₃, by rw [Nat.mul_add, ← ha₁, Nat.mul_left_comm, ← ha₃]⟩
        ⟨t₃ * a₃, by rw [Nat.mul_left_comm, ← ha₃]⟩
        (by omega)
    have hO_eq := hasPeriod_eq_of_mod_eq hO_fw i₃ i₁ hmod_eq
    rw [hO3, hO1] at hO_eq
    exact h13 (MaskedSym.col_inj (MaskedSym.toFin_injective hO_eq)).symm

private theorem canon1h_xx_three_cross_absurd {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {t : Nat} {d₁ d₂ d₃ : Int} {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃) (h13 : c₁ ≠ c₃)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hb_xx : SelfBlocks X c₀ t)
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂) (hb₃ : CrossBlocks X Y c₃ d₃) :
    False := by
  have ht_pos : 0 < t := hb_xx.1
  have hmX_ge := hc.hmX
  have ht_le : t ≤ mX - 1 - dstar := by
    refine blocks1_le_sub_dstar hb_xx ?_
    intro u hu
    dsimp [posDist]
    rw [canon1h_star_only_X hc hu]
    omega
  have hX_plus_t : X ⟨dstar + t, by omega⟩ = .col c₀ := by
    rcases blocks1_pair_rel hb_xx (j := dstar) (by omega) with heq | ⟨_, hc0⟩ | ⟨hcol, _⟩
    · have hst := hc.xstar.symm.trans heq
      have heq_idx := canon1h_star_only_X hc hst.symm
      dsimp at heq_idx
      omega
    · exact hc0
    · exact absurd (hc.xstar.symm.trans hcol) MaskedSym.target_ne_col
  rcases canon1h_cross_k hc hb₁ with ⟨k₁, hk₁, hk₁_rel, hk₁_col⟩
  rcases canon1h_cross_k hc hb₂ with ⟨k₂, hk₂, hk₂_rel, hk₂_col⟩
  rcases canon1h_cross_k hc hb₃ with ⟨k₃, hk₃, hk₃_rel, hk₃_col⟩
  let pn := (d₂ - d₁).toNat
  let qn := (d₃ - d₂).toNat
  have hpn_pos : 1 ≤ pn := by dsimp [pn]; omega
  have hqn_pos : 1 ≤ qn := by dsimp [qn]; omega
  have hp_k : k₂ + pn = k₁ := by dsimp [pn]; omega
  have hq_k : k₃ + qn = k₂ := by dsimp [qn]; omega
  by_cases hp_big : mX - dstar ≤ pn
  · have hqn_le : qn ≤ dstar := by omega
    have hk3t_lt : k₃ + t < k₁ := by omega
    have hY3t_c0 : Y ⟨k₃ + t, by omega⟩ = .col c₀ := by
      have h := canon1h_cross_agree hb₃ (dstar + t) (by omega) (k₃ + t) (by omega)
        (by omega) (by omega) hc
      rw [hX_plus_t] at h
      exact h.symm
    by_cases htq : t = qn
    · have hk_eq : (⟨k₃ + t, by omega⟩ : Fin mY) = ⟨k₂, hk₂⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq, hk₂_col] at hY3t_c0
      exact h02 (MaskedSym.col_inj hY3t_c0.symm)
    · have hXdq_Y3t : X ⟨dstar + t - qn, by omega⟩ = Y ⟨k₃ + t, by omega⟩ :=
        canon1h_cross_agree hb₂ (dstar + t - qn) (by omega) (k₃ + t) (by omega)
          (by omega) (by omega) hc
      have hXdq_step : X ⟨dstar - qn, by omega⟩ = X ⟨dstar + t - qn, by omega⟩ := by
        have h := canon1h_blocks1_agree hb_xx hc (dstar - qn) (by omega) (by omega) (by omega)
        have hidx : (⟨(dstar - qn) + t, by omega⟩ : Fin mX) = ⟨dstar + t - qn, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at h
        exact h
      have hXdq_Y3 : X ⟨dstar - qn, by omega⟩ = .col c₃ := by
        have h := canon1h_cross_agree hb₂ (dstar - qn) (by omega) k₃ hk₃ (by omega) (by omega) hc
        rw [hk₃_col] at h
        exact h
      exact h03 (MaskedSym.col_inj (hY3t_c0.symm.trans (hXdq_Y3t.symm.trans (hXdq_step.symm.trans hXdq_Y3))))
  · have hpn_le : pn ≤ mX - 1 - dstar := by omega
    have hqn_gt : dstar + 1 ≤ qn := by
      exact Classical.byContradiction fun hnot =>
        h13 (canon1h_three_cross_comm hc hmX_le h12 h23 (by dsimp [pn] at hpn_le; omega)
          (by dsimp [qn] at hnot; omega) hb₁ hb₂ hb₃)
    have hpn_le_d : pn ≤ dstar := by omega
    by_cases ht_le_d : t ≤ dstar
    · have hX_minus_t : X ⟨dstar - t, by omega⟩ = .col c₀ := by
        rcases blocks1_pair_rel hb_xx (j := dstar - t) (by omega) with heq | ⟨_, hcol⟩ | ⟨hcol, _⟩
        · have hidx : (⟨(dstar - t) + t, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, hc.xstar] at heq
          have hst := canon1h_star_only_X hc heq
          dsimp at hst
          omega
        · exact absurd (hc.xstar.symm.trans (by
            have hidx : (⟨(dstar - t) + t, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [← hidx]
            exact hcol)) MaskedSym.target_ne_col
        · exact hcol
      have hk1t_gt : k₃ < k₁ - t := by omega
      have hY1t_c0 : Y ⟨k₁ - t, by omega⟩ = .col c₀ := by
        have h := canon1h_cross_agree hb₁ (dstar - t) (by omega) (k₁ - t) (by omega)
          (by omega) (by omega) hc
        rw [hX_minus_t] at h
        exact h.symm
      by_cases htp : t = pn
      · have hk_eq : (⟨k₁ - t, by omega⟩ : Fin mY) = ⟨k₂, hk₂⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, hk₂_col] at hY1t_c0
        exact h02 (MaskedSym.col_inj hY1t_c0.symm)
      · have hXdp_Y1t : X ⟨dstar - t + pn, by omega⟩ = Y ⟨k₁ - t, by omega⟩ :=
          canon1h_cross_agree hb₂ (dstar - t + pn) (by omega) (k₁ - t) (by omega)
            (by omega) (by omega) hc
        have hXdp_step : X ⟨dstar - t + pn, by omega⟩ = X ⟨dstar + pn, by omega⟩ := by
          have h := canon1h_blocks1_agree hb_xx hc (dstar + pn - t) (by omega) (by omega) (by omega)
          have h1 : (⟨dstar + pn - t, by omega⟩ : Fin mX) = ⟨dstar - t + pn, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨(dstar + pn - t) + t, by omega⟩ : Fin mX) = ⟨dstar + pn, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h2] at h
          exact h
        have hXdp_Y1 : X ⟨dstar + pn, by omega⟩ = .col c₁ := by
          have h := canon1h_cross_agree hb₂ (dstar + pn) (by omega) k₁ hk₁ (by omega) (by omega) hc
          rw [hk₁_col] at h
          exact h
        exact h01 (MaskedSym.col_inj (hY1t_c0.symm.trans (hXdp_Y1t.symm.trans (hXdp_step.trans hXdp_Y1))))
    · have ht_eq : t = dstar + 1 := by omega
      have hmX_eq : mX = 2 * dstar + 2 := by omega
      by_cases hqt : qn = t
      · have h := canon1h_cross_agree hb₃ (dstar + t) (by omega) k₂ hk₂ (by omega) (by omega) hc
        rw [hX_plus_t, hk₂_col] at h
        exact h02 (MaskedSym.col_inj h)
      · have hr_pos : 1 ≤ qn - t := by omega
        let rn := qn - t
        have hpr_le : pn + rn ≤ dstar := by dsimp [rn]; omega
        let P : Word dstar (q + 2) := fun i => (X ⟨i.val, by omega⟩).toFin
        have hP_p : HasPeriod P pn := by
          intro j hj
          dsimp [P]
          have hk1_ge : dstar + 2 ≤ k₁ := by omega
          have h1 := canon1h_cross_agree hb₂ (pn + j) (by omega) (k₁ - dstar + j) (by omega)
            (by omega) (by omega) hc
          have h2 := canon1h_cross_agree hb₁ j (by omega) (k₁ - dstar + j) (by omega)
            (by omega) (by omega) hc
          exact congrArg MaskedSym.toFin (h1.trans h2.symm)
        have hP_r : HasPeriod P rn := by
          intro j hj
          dsimp [P]
          have h1 := canon1h_blocks1_agree hb_xx hc (rn + j) (by omega) (by omega) (by omega)
          have h2 := canon1h_cross_agree hb₃ (rn + j + t) (by omega) (k₃ + rn + j + 1) (by omega)
            (by omega) (by omega) hc
          have h3 := canon1h_cross_agree hb₂ j (by omega) (k₃ + rn + j + 1) (by omega)
            (by dsimp [rn]; omega) (by omega) hc
          exact congrArg MaskedSym.toFin (h1.trans (h2.trans h3.symm))
        have hP_fw : HasPeriod P (Nat.gcd pn rn) :=
          fine_wilf hP_p hP_r hpn_pos hr_pos (by
            have : Nat.gcd pn rn ≤ pn := Nat.le_of_dvd hpn_pos (Nat.gcd_dvd_left pn rn)
            omega)
        have hP_dp : P ⟨dstar - pn, by omega⟩ = (MaskedSym.col c₂ : MaskedSym q).toFin := by
          dsimp [P]
          have h := canon1h_cross_agree hb₁ (dstar - pn) (by omega) k₂ hk₂ (by omega) (by omega) hc
          rw [hk₂_col] at h
          exact congrArg MaskedSym.toFin h
        have hP_dr : P ⟨dstar - rn, by omega⟩ = (MaskedSym.col c₀ : MaskedSym q).toFin := by
          dsimp [P]
          have h1 := canon1h_cross_agree hb₃ (dstar + t) (by omega) (k₃ + t) (by omega)
            (by omega) (by omega) hc
          have h2 := canon1h_cross_agree hb₂ (dstar - rn) (by omega) (k₃ + t) (by omega)
            (by dsimp [rn]; omega) (by omega) hc
          rw [hX_plus_t] at h1
          exact congrArg MaskedSym.toFin (h2.trans h1.symm)
        have hmod_eq : (⟨dstar - pn, by omega⟩ : Fin dstar).val % Nat.gcd pn rn =
            (⟨dstar - rn, by omega⟩ : Fin dstar).val % Nat.gcd pn rn :=
          mod_gcd_eq_of_eq (Nat.gcd_dvd_left pn rn) (Nat.gcd_dvd_right pn rn)
            (by dsimp; omega)
        have hP_eq := hasPeriod_eq_of_mod_eq hP_fw ⟨dstar - pn, by omega⟩ ⟨dstar - rn, by omega⟩ hmod_eq
        rw [hP_dp, hP_dr] at hP_eq
        exact h02 (MaskedSym.col_inj (MaskedSym.toFin_injective hP_eq)).symm

private theorem atMostTwo_absurd {q : Nat} {P₁ P₂ : Fin q → Prop}
    (huniq₁ : ∀ a b, P₁ a → P₁ b → a = b)
    (huniq₂ : ∀ a b, P₂ a → P₂ b → a = b)
    {c₁ c₂ c₃ : Fin q}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hc₁ : P₁ c₁ ∨ P₂ c₁) (hc₂ : P₁ c₂ ∨ P₂ c₂) (hc₃ : P₁ c₃ ∨ P₂ c₃) : False := by
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2 <;> rcases hc₃ with h3 | h3
  · exact h12 (huniq₁ c₁ c₂ h1 h2)
  · exact h12 (huniq₁ c₁ c₂ h1 h2)
  · exact h13 (huniq₁ c₁ c₃ h1 h3)
  · exact h23 (huniq₂ c₂ c₃ h2 h3)
  · exact h23 (huniq₁ c₂ c₃ h2 h3)
  · exact h13 (huniq₂ c₁ c₃ h1 h3)
  · exact h12 (huniq₂ c₁ c₂ h1 h2)
  · exact h12 (huniq₂ c₁ c₂ h1 h2)

private theorem atMostThree_absurd {q : Nat} {P₁ P₂ P₃ : Fin q → Prop}
    (huniq₁ : ∀ a b, P₁ a → P₁ b → a = b)
    (huniq₂ : ∀ a b, P₂ a → P₂ b → a = b)
    (huniq₃ : ∀ a b, P₃ a → P₃ b → a = b)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hc₀ : P₁ c₀ ∨ P₂ c₀ ∨ P₃ c₀)
    (hc₁ : P₁ c₁ ∨ P₂ c₁ ∨ P₃ c₁)
    (hc₂ : P₁ c₂ ∨ P₂ c₂ ∨ P₃ c₂)
    (hc₃ : P₁ c₃ ∨ P₂ c₃ ∨ P₃ c₃) : False := by
  have elim : ∀ {A B C : Fin q → Prop},
      (∀ a b, A a → A b → a = b) →
      (∀ a b, B a → B b → a = b) →
      (∀ a b, C a → C b → a = b) →
      A c₀ →
      (A c₁ ∨ B c₁ ∨ C c₁) → (A c₂ ∨ B c₂ ∨ C c₂) → (A c₃ ∨ B c₃ ∨ C c₃) → False :=
    fun huA huB huC h0 h1 h2 h3 =>
      atMostTwo_absurd huB huC h12 h13 h23
        (h1.elim (fun h => absurd (huA _ _ h0 h) h01) id)
        (h2.elim (fun h => absurd (huA _ _ h0 h) h02) id)
        (h3.elim (fun h => absurd (huA _ _ h0 h) h03) id)
  rcases hc₀ with h0 | h0 | h0
  · exact elim huniq₁ huniq₂ huniq₃ h0 hc₁ hc₂ hc₃
  · exact elim huniq₂ huniq₁ huniq₃ h0
      (hc₁.elim (Or.inr ∘ Or.inl) (·.elim Or.inl (Or.inr ∘ Or.inr)))
      (hc₂.elim (Or.inr ∘ Or.inl) (·.elim Or.inl (Or.inr ∘ Or.inr)))
      (hc₃.elim (Or.inr ∘ Or.inl) (·.elim Or.inl (Or.inr ∘ Or.inr)))
  · exact elim huniq₃ huniq₁ huniq₂ h0
      (hc₁.elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr) Or.inl))
      (hc₂.elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr) Or.inl))
      (hc₃.elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr) Or.inl))

private theorem blocks1_unique_of_le_2d2 {m q dstar : Nat} {X : MaskedWord m q}
    (hm : m ≤ 2 * dstar + 2)
    (hmin : ∀ u : Fin m, X u = .target → dstar ≤ posDist m u)
    {ca cb : Fin q} (ha : ∃ s, SelfBlocks X ca s) (hb : ∃ s, SelfBlocks X cb s) :
    ca = cb := by
  rcases ha with ⟨sa, hba⟩
  rcases hb with ⟨sb, hbb⟩
  exact Classical.byContradiction fun hne => by
    have hsa_le : sa ≤ m - 1 - dstar := blocks1_le_sub_dstar hba hmin
    have hsb_le : sb ≤ m - 1 - dstar := blocks1_le_sub_dstar hbb hmin
    rcases Nat.lt_trichotomy sa sb with hlt | rfl | hgt
    · have hpush := xx_push_lemma hba hbb hne hlt hmin
      omega
    · exact hne (blocks1_same_shift_eq_col hba hbb)
    · have hpush := xx_push_lemma hbb hba (Ne.symm hne) hgt hmin
      omega

private theorem sort3_int {q : Nat} {P : Fin q → Int → Prop}
    {a₁ a₂ a₃ : Fin q} {x₁ x₂ x₃ : Int}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hp₁ : P a₁ x₁) (hp₂ : P a₂ x₂) (hp₃ : P a₃ x₃) :
    ∃ (b₁ b₂ b₃ : Fin q) (y₁ y₂ y₃ : Int),
      y₁ < y₂ ∧ y₂ < y₃ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      P b₁ y₁ ∧ P b₂ y₂ ∧ P b₃ y₃ := by
  have step2 : ∃ (u₁ u₂ : Fin q) (z₁ z₂ : Int),
      z₁ < z₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ a₃ ∧ u₂ ≠ a₃ ∧ z₁ ≠ x₃ ∧ z₂ ≠ x₃ ∧
      P u₁ z₁ ∧ P u₂ z₂ := by
    rcases Int.lt_or_gt_of_ne hx12 with hlt | hgt
    · exact ⟨a₁, a₂, x₁, x₂, hlt, h12, h13, h23, hx13, hx23, hp₁, hp₂⟩
    · exact ⟨a₂, a₁, x₂, x₁, hgt, Ne.symm h12, h23, h13, hx23, hx13, hp₂, hp₁⟩
  rcases step2 with ⟨u₁, u₂, z₁, z₂, hz12, hu12, hu13, hu23, hz13, hz23, hpu₁, hpu₂⟩
  rcases Int.lt_or_gt_of_ne hz13 with hz1_lt | hz1_gt
  · rcases Int.lt_or_gt_of_ne hz23 with hz2_lt | hz2_gt
    · exact ⟨u₁, u₂, a₃, z₁, z₂, x₃, hz12, hz2_lt, hu12, hu13, hu23, hpu₁, hpu₂, hp₃⟩
    · exact ⟨u₁, a₃, u₂, z₁, x₃, z₂, hz1_lt, hz2_gt, hu13, hu12, Ne.symm hu23, hpu₁, hp₃, hpu₂⟩
  · exact ⟨a₃, u₁, u₂, x₃, z₁, z₂, hz1_gt, hz12, Ne.symm hu13, Ne.symm hu23, hu12, hp₃, hpu₁, hpu₂⟩

theorem sort4_int {q : Nat} {P : Fin q → Int → Prop}
    {a₁ a₂ a₃ a₄ : Fin q} {x₁ x₂ x₃ x₄ : Int}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx14 : x₁ ≠ x₄)
    (hx23 : x₂ ≠ x₃) (hx24 : x₂ ≠ x₄) (hx34 : x₃ ≠ x₄)
    (hp₁ : P a₁ x₁) (hp₂ : P a₂ x₂) (hp₃ : P a₃ x₃) (hp₄ : P a₄ x₄) :
    ∃ (b₁ b₂ b₃ b₄ : Fin q) (y₁ y₂ y₃ y₄ : Int),
      y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < y₄ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₄ ∧
      P b₁ y₁ ∧ P b₂ y₂ ∧ P b₃ y₃ ∧ P b₄ y₄ := by
  let P' : Fin q → Int → Prop := fun c x => P c x ∧ c ≠ a₄ ∧ x ≠ x₄
  have hs3 := sort3_int (P := P') h12 h13 h23 hx12 hx13 hx23
    ⟨hp₁, h14, hx14⟩ ⟨hp₂, h24, hx24⟩ ⟨hp₃, h34, hx34⟩
  rcases hs3 with ⟨u₁, u₂, u₃, z₁, z₂, z₃, hz12, hz23, hu12, hu13, hu23,
    ⟨hpu₁, hu14, hz14⟩, ⟨hpu₂, hu24, hz24⟩, ⟨hpu₃, hu34, hz34⟩⟩
  rcases Int.lt_or_gt_of_ne hz14 with hz1_lt | hz1_gt
  · rcases Int.lt_or_gt_of_ne hz24 with hz2_lt | hz2_gt
    · rcases Int.lt_or_gt_of_ne hz34 with hz3_lt | hz3_gt
      · exact ⟨u₁, u₂, u₃, a₄, z₁, z₂, z₃, x₄, hz12, hz23, hz3_lt, hu13, hu24, hpu₁, hpu₂, hpu₃, hp₄⟩
      · exact ⟨u₁, u₂, a₄, u₃, z₁, z₂, x₄, z₃, hz12, hz2_lt, hz3_gt, hu14, hu23, hpu₁, hpu₂, hp₄, hpu₃⟩
    · exact ⟨u₁, a₄, u₂, u₃, z₁, x₄, z₂, z₃, hz1_lt, hz2_gt, hz23, hu12, Ne.symm hu34, hpu₁, hp₄, hpu₂, hpu₃⟩
  · exact ⟨a₄, u₁, u₂, u₃, x₄, z₁, z₂, z₃, hz1_gt, hz12, hz23, Ne.symm hu24, hu13, hp₄, hpu₁, hpu₂, hpu₃⟩

private theorem canon1h_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : Canon1H X Y dstar) {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have classify : ∀ {c : Fin q}, Blocks X Y c →
      (∃ s, SelfBlocks X c s) ∨ (∃ d : Int, CrossBlocks X Y c d) := by
    intro c hb
    rcases hb with h | ⟨s, hy⟩ | h
    · exact Or.inl h
    · exact absurd hy (canon1h_no_blocks1_Y hc c)
    · exact Or.inr h
  have hminX : ∀ u : Fin mX, X u = .target → dstar ≤ posDist mX u := by
    intro u hu
    have heq := canon1h_star_only_X hc hu
    dsimp [posDist]
    have := hc.hmX
    omega
  by_cases hd0 : dstar = 0
  · subst hd0
    have hmin2 : HasMinTargetDist X Y 0 :=
      ⟨⟨.inl ⟨0, hc.hmX⟩, hc.xstar, by dsimp [pairPosDist, posDist]; omega⟩,
       fun u hu => by have := hc.uniq u hu; subst this; dsimp [pairPosDist, posDist]; omega⟩
    have hr : ∀ {c : Fin q} (u : PairPos mX mY), pairAt X Y u = .col c → ShellReach2 X Y 0 u :=
      fun u hu => ShellReach2.shell u (by rw [hu]; intro h; cases h)
        (Classical.byContradiction fun hgt => by
          have := hc.outer u (by omega); rw [hu] at this; cases this)
    exact two_word_dstar_zero_of_blk_reach hmin2 h01 h02 h03 h12 h13 h23
      hr hr hr hr hb0 hb1 hb2 hb3
  · have hd_pos : 1 ≤ dstar := by omega
    by_cases hmX_big : 2 * dstar + 3 ≤ mX
    · have hX_qm : X ⟨dstar + 1, by omega⟩ = .hole :=
        hc.outer (.inl ⟨dstar + 1, by omega⟩) (by dsimp [pairPosDist, posDist]; omega)
      have hxx_len : ∀ {c : Fin q} {s : Nat}, SelfBlocks X c s → s = mX - 1 - dstar := by
        intro c s ha
        have hs_le : s ≤ mX - 1 - dstar := blocks1_le_sub_dstar ha hminX
        by_cases hlt : s < mX - 1 - dstar
        · exact absurd hX_qm (blocks1_not_qmark_left ha (j := dstar + 1) (by omega))
        · omega
      have hxx_uniq : ∀ ca cb, (∃ s, SelfBlocks X ca s) → (∃ s, SelfBlocks X cb s) → ca = cb := by
        intro ca cb ⟨sa, ha⟩ ⟨sb, hb⟩
        have hsa := hxx_len ha
        have hsb := hxx_len hb
        subst hsa; subst hsb
        exact blocks1_same_shift_eq_col ha hb
      have hcr_one : ∀ {c : Fin q} {d : Int}, CrossBlocks X Y c d →
          d = (dstar : Int) - ((mY - 1 : Nat) : Int) := by
        intro c d hd
        rcases canon1h_cross_k hc hd with ⟨k, hk, hk_rel, _⟩
        have hmY1 : 1 ≤ mY := by omega
        by_cases hkend : k = mY - 1
        · omega
        · exact absurd hX_qm (hd.1 (dstar + 1) (by omega) (k + 1) (by omega) (by omega)).1
      have hmem : ∀ {c : Fin q}, Blocks X Y c →
          (∃ s, SelfBlocks X c s) ∨ CrossBlocks X Y c ((dstar : Int) - ((mY - 1 : Nat) : Int)) ∨ False := by
        intro c hb
        rcases classify hb with h | ⟨d, hd⟩
        · exact Or.inl h
        · rw [hcr_one hd] at hd
          exact Or.inr (Or.inl hd)
      exact atMostThree_absurd hxx_uniq
        (fun _ _ ha hb => blocksCross_same_eq_col ha hb)
        (fun _ _ h _ => False.elim h)
        h01 h02 h03 h12 h13 h23
        (hmem hb0) (hmem hb1) (hmem hb2) (hmem hb3)
    · have hmX_le : mX ≤ 2 * dstar + 2 := by omega
      have hxx_uniq : ∀ ca cb, (∃ s, SelfBlocks X ca s) → (∃ s, SelfBlocks X cb s) → ca = cb :=
        fun _ _ ha hb => blocks1_unique_of_le_2d2 hmX_le hminX ha hb
      by_cases hmY_big : 2 * dstar + 3 ≤ mY
      · have hcr_two : ∀ {c : Fin q} {d : Int}, CrossBlocks X Y c d →
            d = (dstar : Int) ∨ d = (dstar : Int) - ((mY - 1 : Nat) : Int) := by
          intro c d hd
          have hmX_ge := hc.hmX
          rcases canon1h_cross_k hc hd with ⟨k, hk, hk_rel, _⟩
          by_cases hk0 : k = 0
          · left; omega
          · by_cases hkend : k = mY - 1
            · right; omega
            · by_cases hk_low : k ≤ dstar
              · have hqm : Y ⟨dstar + 1, by omega⟩ = .hole :=
                  hc.outer (.inr ⟨dstar + 1, by omega⟩) (by dsimp [pairPosDist, posDist]; omega)
                have hbad := (hd.1 (dstar + (dstar + 1 - k)) (by omega) (dstar + 1) (by omega) (by omega)).2.1
                exact absurd hqm hbad
              · by_cases hk_mid : k ≤ mY - 2 - dstar
                · have hqm : Y ⟨k, hk⟩ = .hole :=
                    hc.outer (.inr ⟨k, hk⟩) (by dsimp [pairPosDist, posDist]; omega)
                  exact absurd hqm (hd.1 dstar (by omega) k hk hk_rel).2.1
                · let y := mY - 2 - dstar
                  have hy_lt : y < mY := by dsimp [y]; omega
                  have hqm : Y ⟨y, hy_lt⟩ = .hole :=
                    hc.outer (.inr ⟨y, hy_lt⟩) (by dsimp [pairPosDist, posDist, y]; omega)
                  have hbad := (hd.1 (dstar - (k - y)) (by dsimp [y]; omega) y hy_lt
                    (by dsimp [y]; omega)).2.1
                  exact absurd hqm hbad
        have hmem : ∀ {c : Fin q}, Blocks X Y c →
            (∃ s, SelfBlocks X c s) ∨ CrossBlocks X Y c (dstar : Int) ∨
              CrossBlocks X Y c ((dstar : Int) - ((mY - 1 : Nat) : Int)) := by
          intro c hb
          rcases classify hb with h | ⟨d, hd⟩
          · exact Or.inl h
          · rcases hcr_two hd with rfl | rfl
            · exact Or.inr (Or.inl hd)
            · exact Or.inr (Or.inr hd)
        exact atMostThree_absurd hxx_uniq
          (fun _ _ ha hb => blocksCross_same_eq_col ha hb)
          (fun _ _ ha hb => blocksCross_same_eq_col ha hb)
          h01 h02 h03 h12 h13 h23
          (hmem hb0) (hmem hb1) (hmem hb2) (hmem hb3)
      · have hmY_le : mY ≤ 2 * dstar + 2 := by omega
        have cross_three : ∀ {ca : Fin q} {b₁ b₂ b₃ : Fin q}
            (h12' : b₁ ≠ b₂) (h13' : b₁ ≠ b₃) (h23' : b₂ ≠ b₃)
            (ha1 : ca ≠ b₁) (ha2 : ca ≠ b₂) (ha3 : ca ≠ b₃)
            {t : Nat}, SelfBlocks X ca t →
            (∃ d, CrossBlocks X Y b₁ d) → (∃ d, CrossBlocks X Y b₂ d) →
            (∃ d, CrossBlocks X Y b₃ d) → False := by
          intro ca b₁ b₂ b₃ h12' h13' h23' ha1 ha2 ha3 t hbt
            ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ⟨d₃, hd₃⟩
          have hd12 : d₁ ≠ d₂ := fun heq => h12' (blocksCross_same_eq_col hd₁ (heq ▸ hd₂))
          have hd13 : d₁ ≠ d₃ := fun heq => h13' (blocksCross_same_eq_col hd₁ (heq ▸ hd₃))
          have hd23 : d₂ ≠ d₃ := fun heq => h23' (blocksCross_same_eq_col hd₂ (heq ▸ hd₃))
          let P' : Fin q → Int → Prop := fun c d => CrossBlocks X Y c d ∧ ca ≠ c
          rcases sort3_int (P := P') h12' h13' h23' hd12 hd13 hd23
            ⟨hd₁, ha1⟩ ⟨hd₂, ha2⟩ ⟨hd₃, ha3⟩ with
            ⟨e₁, e₂, e₃, s₁, s₂, s₃, hs12, hs23, _, he13, _,
              ⟨hbe1, hcae1⟩, ⟨hbe2, hcae2⟩, ⟨hbe3, hcae3⟩⟩
          exact canon1h_xx_three_cross_absurd hc hd_pos hmX_le hmY_le
            hcae1 hcae2 hcae3 he13 hs12 hs23 hbt hbe1 hbe2 hbe3
        have cross_four :
            (∃ d, CrossBlocks X Y c₀ d) → (∃ d, CrossBlocks X Y c₁ d) →
            (∃ d, CrossBlocks X Y c₂ d) → (∃ d, CrossBlocks X Y c₃ d) → False := by
          intro ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ⟨d₃, hd₃⟩
          have hd01 : d₀ ≠ d₁ := fun heq => h01 (blocksCross_same_eq_col hd₀ (heq ▸ hd₁))
          have hd02 : d₀ ≠ d₂ := fun heq => h02 (blocksCross_same_eq_col hd₀ (heq ▸ hd₂))
          have hd03 : d₀ ≠ d₃ := fun heq => h03 (blocksCross_same_eq_col hd₀ (heq ▸ hd₃))
          have hd12 : d₁ ≠ d₂ := fun heq => h12 (blocksCross_same_eq_col hd₁ (heq ▸ hd₂))
          have hd13 : d₁ ≠ d₃ := fun heq => h13 (blocksCross_same_eq_col hd₁ (heq ▸ hd₃))
          have hd23 : d₂ ≠ d₃ := fun heq => h23 (blocksCross_same_eq_col hd₂ (heq ▸ hd₃))
          rcases sort4_int (P := CrossBlocks X Y)
            h01 h02 h03 h12 h13 h23 hd01 hd02 hd03 hd12 hd13 hd23
            hd₀ hd₁ hd₂ hd₃ with
            ⟨e₁, e₂, e₃, e₄, s₁, s₂, s₃, s₄,
              hs12, hs23, hs34, he13, he24, hbe1, hbe2, hbe3, hbe4⟩
          exact canon1h_four_cross_absurd hc hd_pos hmX_le hmY_le
            hs12 hs23 hs34 he13 he24 hbe1 hbe2 hbe3 hbe4
        rcases classify hb0 with ⟨t₀, hbt0⟩ | hc₀
        · rcases classify hb1 with hxx1 | hc₁
          · exact h01 (hxx_uniq _ _ ⟨t₀, hbt0⟩ hxx1)
          · rcases classify hb2 with hxx2 | hc₂
            · exact h02 (hxx_uniq _ _ ⟨t₀, hbt0⟩ hxx2)
            · rcases classify hb3 with hxx3 | hc₃
              · exact h03 (hxx_uniq _ _ ⟨t₀, hbt0⟩ hxx3)
              · exact cross_three h12 h13 h23 h01 h02 h03 hbt0 hc₁ hc₂ hc₃
        · rcases classify hb1 with ⟨t₁, hbt1⟩ | hc₁
          · rcases classify hb2 with hxx2 | hc₂
            · exact h12 (hxx_uniq _ _ ⟨t₁, hbt1⟩ hxx2)
            · rcases classify hb3 with hxx3 | hc₃
              · exact h13 (hxx_uniq _ _ ⟨t₁, hbt1⟩ hxx3)
              · exact cross_three h02 h03 h23 (Ne.symm h01) h12 h13 hbt1 hc₀ hc₂ hc₃
          · rcases classify hb2 with ⟨t₂, hbt2⟩ | hc₂
            · rcases classify hb3 with hxx3 | hc₃
              · exact h23 (hxx_uniq _ _ ⟨t₂, hbt2⟩ hxx3)
              · exact cross_three h01 h03 h13 (Ne.symm h02) (Ne.symm h12) h23 hbt2 hc₀ hc₁ hc₃
            · rcases classify hb3 with ⟨t₃, hbt3⟩ | hc₃
              · exact cross_three h01 h02 h12 (Ne.symm h03) (Ne.symm h13) (Ne.symm h23) hbt3 hc₀ hc₁ hc₂
              · exact cross_four hc₀ hc₁ hc₂ hc₃

private theorem one_word_star_in_X_1h {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) (i0 : Fin mX)
    (huniq : ∀ u : PairPos mX mY, pairAt X Y u = .target → u = .inl i0)
    (houter : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have hd_eq : posDist mX i0 = dstar := by
    rcases hmin.1 with ⟨v, hvst, hvd⟩
    have hv : v = .inl i0 := huniq v hvst
    subst hv
    exact hvd
  have hx_st : X i0 = .target := by
    by_cases he : ∃ v : PairPos mX mY, pairAt X Y v = .target ∧ pairPosDist mX mY v = dstar
    · rcases he with ⟨v, hvst, _⟩
      have hv : v = .inl i0 := huniq v hvst
      subst hv
      exact hvst
    · exact absurd hmin.1 he
  have hmX_ge : 2 * dstar + 1 ≤ mX := by
    dsimp [posDist] at hd_eq
    omega
  by_cases hi : i0.val = dstar
  · have hc : Canon1H X Y dstar := by
      refine ⟨hmX_ge, ?_, ?_, houter⟩
      · have hi_eq : (⟨dstar, by omega⟩ : Fin mX) = i0 := Fin.ext hi.symm
        rw [hi_eq]; exact hx_st
      · intro u hu
        have := huniq u hu
        subst this
        exact congrArg Sum.inl (Fin.ext hi)
    exact canon1h_at_most_three hc h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
  · have hi0_lt := i0.isLt
    have hi_rev : mX - 1 - i0.val = dstar := by
      dsimp [posDist] at hd_eq
      omega
    have hc : Canon1H X.reverse Y.reverse dstar := by
      refine ⟨hmX_ge, ?_, ?_, ?_⟩
      · dsimp [MaskedWord.reverse]
        have hi_eq : (⟨mX - 1 - dstar, by omega⟩ : Fin mX) = i0 := Fin.ext (by dsimp; omega)
        rw [hi_eq]; exact hx_st
      · intro u hu
        have heq := huniq u.rev (by rw [← pairAt_rev X Y u.rev, u.rev_invol]; exact hu)
        rw [← u.rev_invol, heq]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · intro u hu
        rw [← u.rev_invol, pairAt_rev X Y u.rev]
        exact houter u.rev (by rw [vslotDist2_rev]; exact hu)
    exact canon1h_at_most_three hc h01 h02 h03 h12 h13 h23
      (blocks2_reverse hb0) (blocks2_reverse hb1)
      (blocks2_reverse hb2) (blocks2_reverse hb3)

/-- **Two-Word `1H` Theorem**:
    If `W = (X, Y)` has a unique `*` at minimum boundary distance `d*` and every slot with
    `pairPosDist > d*` is `?`, then at most `3` distinct colours admit blocking shifts. -/
theorem two_word_1h_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) (u0 : PairPos mX mY)
    (huniq : ∀ u : PairPos mX mY, pairAt X Y u = .target → u = u0)
    (houter : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  cases u0 with
  | inl i0 =>
    exact one_word_star_in_X_1h hmin i0 huniq houter h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
  | inr j0 =>
    refine one_word_star_in_X_1h hmin.swap j0
      (fun u hu => by
        have := huniq u.swap (by rw [pairAt_swap Y X]; exact hu)
        cases u <;> cases this <;> rfl)
      (fun u hu => by
        rw [← u.swap_invol, pairAt_swap X Y u.swap]
        exact houter u.swap (by rw [vslotDist2_swap]; exact hu))
      h01 h02 h03 h12 h13 h23
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)

/-! ### Part 4: Complete Proof of `C_center` -/

private theorem ccenter_no_two_stars_X {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hd_pos : 1 ≤ dstar)
    (hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i)
    (hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (i₁ i₂ : Fin mX) (hne : i₁ ≠ i₂)
    (hst₁ : X i₁ = .target) (hst₂ : X i₂ = .target) : False := by
  have hi_bounds : ∀ {i : Fin mX}, X i = .target → i.val = dstar ∨ i.val = dstar + 1 := by
    intro i hi; have hsd := hminX i hi; dsimp [posDist] at hsd; omega
  have hj_bounds : ∀ {j : Fin mY}, Y j = .target → j.val = dstar ∨ j.val = dstar + 1 := by
    intro j hj; have hsd := hminY j hj; dsimp [posDist] at hsd; omega
  have hx_len : 2 * dstar + 2 ≤ mX := by
    have := hminX i₁ hst₁; have := hminX i₂ hst₂; dsimp [posDist] at *
    rcases hi_bounds hst₁ with h1 | h1 <;> rcases hi_bounds hst₂ with h2 | h2
    · exact absurd (Fin.ext (by omega)) hne
    · omega
    · omega
    · exact absurd (Fin.ext (by omega)) hne
  have hx_d : X ⟨dstar, by omega⟩ = .target := by
    rcases hi_bounds hst₁ with h1 | h1 <;> rcases hi_bounds hst₂ with h2 | h2
    · rw [show (⟨dstar, by omega⟩ : Fin mX) = i₁ from Fin.ext (by dsimp; omega)]; exact hst₁
    · rw [show (⟨dstar, by omega⟩ : Fin mX) = i₁ from Fin.ext (by dsimp; omega)]; exact hst₁
    · rw [show (⟨dstar, by omega⟩ : Fin mX) = i₂ from Fin.ext (by dsimp; omega)]; exact hst₂
    · exact absurd (Fin.ext (by omega)) hne
  have hx_d1 : X ⟨dstar + 1, by omega⟩ = .target := by
    rcases hi_bounds hst₁ with h1 | h1 <;> rcases hi_bounds hst₂ with h2 | h2
    · exact absurd (Fin.ext (by omega)) hne
    · rw [show (⟨dstar + 1, by omega⟩ : Fin mX) = i₂ from Fin.ext (by dsimp; omega)]; exact hst₂
    · rw [show (⟨dstar + 1, by omega⟩ : Fin mX) = i₁ from Fin.ext (by dsimp; omega)]; exact hst₁
    · exact absurd (Fin.ext (by omega)) hne
  have hno_edge : ∀ {u : PairPos mX mY}, pairAt X Y u = .target →
      OverlapEdge X Y u (.inl ⟨dstar + 1, by omega⟩) → False := by
    intro u hust hedge
    rcases hedge with ⟨ia, ib, p, hp0, hfm, hi_eq, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩ |
        ⟨_, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
        ⟨ia, ja, delta, hfc, hrel, ⟨rfl, h⟩ | ⟨rfl, ha⟩⟩
    · have hib : ib.val = dstar + 1 := (congrArg Fin.val (Sum.inl.inj hb)).symm
      have hp1 : p = 1 := by rcases hi_bounds hust with h1 | h1 <;> omega
      subst hp1
      have h2 := hfm (dstar - 1) (by omega)
      rw [show (⟨dstar - 1 + 1, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ from Fin.ext (by dsimp; omega), hx_d] at h2
      have hbad := hminX ⟨dstar - 1, by omega⟩ h2; dsimp [posDist] at hbad; omega
    · have hia : ia.val = dstar + 1 := (congrArg Fin.val (Sum.inl.inj ha)).symm
      rcases hi_bounds hust with h1 | h1 <;> omega
    · cases h
    · cases h
    · cases h
    · have hia : ia.val = dstar + 1 := (congrArg Fin.val (Sum.inl.inj ha)).symm
      rcases hj_bounds hust with hjd | hjd1
      · have heq := hfc.2 dstar (by omega) (dstar - 1) (by omega) (by omega)
        rw [hx_d] at heq
        have hbad := hminY ⟨dstar - 1, by omega⟩ heq.symm; dsimp [posDist] at hbad; omega
      · have hmY_eq : mY = 2 * dstar + 2 := by
          have := hminY ja hust; dsimp [posDist] at this; omega
        exact hfc.1 (by omega) (by omega)
  cases hsc : hsconn (.inl ⟨dstar, by omega⟩) (.inl ⟨dstar + 1, by omega⟩) hx_d hx_d1 with
  | step hprev hedge _ => exact hno_edge hprev.dst_target hedge

private theorem ccenter_delta_zero {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i)
    (hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j)
    (hmY_ge : 2 * dstar + 1 ≤ mY) (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hmYX : mY < mX) (hfc : CrossOverlap X Y 0)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (_h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (_h13 : c₁ ≠ c₃) (_h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (_hb3 : Blocks X Y c₃) : False := by
  have hagree : ∀ (k : Nat) (hk : k < mY), X ⟨k, by omega⟩ = Y ⟨k, hk⟩ := by
    intro k hk
    exact hfc.2 k (by omega) k hk (by omega)
  have hcr_to_self : ∀ {c : Fin q} {d : Int}, CrossBlocks X Y c d →
      (∃ s, SelfBlocks X c s) ∨ (∃ s, SelfBlocks Y c s) := by
    intro c d hbc
    rcases hbc.2 with ⟨xw, hxw, yw, hyw, hrelw, hw⟩
    by_cases hd0 : d = 0
    · subst hd0
      have heq := hagree yw hyw
      have hidx : (⟨yw, by omega⟩ : Fin mX) = ⟨xw, hxw⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at heq
      rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · rw [heq] at hst; exact absurd (hst.symm.trans hcol) MaskedSym.target_ne_col
      · rw [heq] at hcol; exact absurd (hcol.symm.trans hst) MaskedSym.col_ne_target
    · by_cases hd_pos : 0 < d
      · left
        let s := d.toNat
        have hmXY : mX ≤ mY + 1 := by omega
        refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
        · intro j hj
          have hjmY : j < mY := by dsimp [s] at hj; omega
          have hrel_j := hbc.1 (j + s) hj j hjmY (by dsimp [s]; omega)
          rw [← hagree j hjmY] at hrel_j
          rcases hrel_j with ⟨hnq1, hnq2, hpair⟩
          refine ⟨hnq2, hnq1, ?_⟩
          rcases hpair with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · exact Or.inl heq.symm
          · exact Or.inr (Or.inr ⟨hcol, hst⟩)
          · exact Or.inr (Or.inl ⟨hst, hcol⟩)
        · refine ⟨yw, by dsimp [s]; omega, ?_⟩
          have heq := hagree yw hyw
          have hidx : (⟨yw + s, by dsimp [s]; omega⟩ : Fin mX) = ⟨xw, hxw⟩ :=
            Fin.ext (by dsimp [s]; omega)
          rw [heq, hidx]
          rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · exact Or.inr ⟨hcol, hst⟩
          · exact Or.inl ⟨hst, hcol⟩
      · right
        let s := (-d).toNat
        refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
        · intro j hj
          have hrel_j := hbc.1 j (by omega) (j + s) hj (by dsimp [s]; omega)
          rw [hagree j (by omega)] at hrel_j
          exact hrel_j
        · refine ⟨xw, by dsimp [s]; omega, ?_⟩
          have heq := hagree xw (by omega)
          have hidx : (⟨xw + s, by dsimp [s]; omega⟩ : Fin mY) = ⟨yw, hyw⟩ :=
            Fin.ext (by dsimp [s]; omega)
          rw [← heq, hidx]
          exact hw
  have hmem : ∀ {c : Fin q}, Blocks X Y c → (∃ s, SelfBlocks X c s) ∨ (∃ s, SelfBlocks Y c s) := by
    intro c hb
    rcases hb with h | h | ⟨d, hd⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact hcr_to_self hd
  exact atMostTwo_absurd
    (fun _ _ ha hb => blocks1_unique_of_le_2d2 hmX_le hminX ha hb)
    (fun _ _ ha hb => blocks1_unique_of_le_2d2 hmY_le hminY ha hb)
    h01 h02 h12 (hmem hb0) (hmem hb1) (hmem hb2)

private theorem ccenter_delta_one {mY q dstar : Nat} {X : MaskedWord (2 * dstar + 2) q} {Y : MaskedWord mY q}
    (hd_pos : 1 ≤ dstar)
    (hmY_ge : 2 * dstar + 1 ≤ mY) (hmY_le : mY ≤ 2 * dstar + 2)
    (hminX : ∀ i : Fin (2 * dstar + 2), X i = .target → dstar ≤ posDist (2 * dstar + 2) i)
    (hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j)
    (hx_st : X ⟨dstar + 1, by omega⟩ = .target) (hy_st : Y ⟨dstar, by omega⟩ = .target)
    (hx_uniq : ∀ i : Fin (2 * dstar + 2), X i = .target → i.val = dstar + 1)
    (hy_uniq : ∀ j : Fin mY, Y j = .target → j.val = dstar)
    (hfc : CrossOverlap X Y 1)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  have hagree : ∀ (k : Nat) (hk : k < 2 * dstar + 1),
      X ⟨k + 1, by omega⟩ = Y ⟨k, by omega⟩ := by
    intro k hk
    exact hfc.2 (k + 1) (by omega) k (by omega) (by omega)
  by_cases hmY_eq : mY = 2 * dstar + 1
  · subst hmY_eq
    have hfc_rev : CrossOverlap X.reverse Y.reverse 0 := by
      have h := hfc.rev
      rwa [show ((2 * dstar + 2 : Nat) : Int) - ((2 * dstar + 1 : Nat) : Int) - 1 = 0 by omega] at h
    exact ccenter_delta_zero
      (fun i hi => by have := hminX _ hi; rwa [posDist_reverse] at this)
      (fun j hj => by have := hminY _ hj; rwa [posDist_reverse] at this)
      (by omega) (by omega) (by omega) (by omega) hfc_rev
      h01 h02 h03 h12 h13 h23
      (blocks2_reverse hb0) (blocks2_reverse hb1) (blocks2_reverse hb2) (blocks2_reverse hb3)
  · have hmY_2 : mY = 2 * dstar + 2 := by omega
    subst hmY_2
    let U : MaskedWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
    have hU_eq_X : ∀ (k : Nat) (hk : k < 2 * dstar + 1),
        U ⟨k, hk⟩ = X ⟨k + 1, by omega⟩ := fun k hk => (hagree k hk).symm
    have hU_min : ∀ k : Fin (2 * dstar + 1), U k = .target → dstar ≤ posDist (2 * dstar + 1) k := by
      intro k hk; have := hy_uniq ⟨k.val, by omega⟩ hk; dsimp at this; dsimp [posDist]; omega
    let P_U : Fin q → Prop := fun c => ∃ s, SelfBlocks U c s
    let P_a : Fin q → Prop := fun c => X ⟨0, by omega⟩ = .col c
    let P_b : Fin q → Prop := fun c => Y ⟨2 * dstar + 1, by omega⟩ = .col c
    have blocks1_X_mem : ∀ {A : MaskedWord (2 * dstar + 2) q} {W : MaskedWord (2 * dstar + 1) q}
        (hAW : ∀ (k : Nat) (hk : k < 2 * dstar + 1), W ⟨k, hk⟩ = A ⟨k + 1, by omega⟩)
        (hAmin : ∀ i, A i = .target → dstar ≤ posDist (2 * dstar + 2) i)
        (hAst : A ⟨dstar + 1, by omega⟩ = .target)
        (hAuniq : ∀ i, A i = .target → i.val = dstar + 1)
        {c : Fin q} {s : Nat}, SelfBlocks A c s →
        (∃ s', SelfBlocks W c s') ∨ A ⟨0, by omega⟩ = .col c := by
      intro A W hAW hAmin hAst hAuniq c s hbx
      have hs_le : s ≤ dstar + 1 := by have := blocks1_le_sub_dstar hbx hAmin; omega
      by_cases hs_top : s = dstar + 1
      · subst hs_top
        rcases blocks1_pair_rel hbx (j := 0) (by omega) with heq | ⟨hst, _⟩ | ⟨hcol, _⟩
        · rw [show (⟨0 + (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) = ⟨dstar + 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hAst] at heq
          have := hAuniq _ heq; dsimp at this; omega
        · have := hAuniq _ hst; dsimp at this; omega
        · exact Or.inr hcol
      · left
        refine ⟨s, hbx.1, by omega, ?_, ?_⟩
        · intro k hk
          rw [hAW k (by omega), hAW (k + s) hk,
            show (⟨k + s + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨k + 1 + s, by omega⟩ from
              Fin.ext (by dsimp; omega)]
          exact hbx.2.2.1 (k + 1) (by omega)
        · rcases hbx.2.2.2 with ⟨j, hj, hw⟩
          have hj_ge : 1 ≤ j := by
            rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩ <;> (have := hAuniq _ hst; dsimp at this; omega)
          refine ⟨j - 1, by omega, ?_⟩
          rw [hAW (j - 1) (by omega), hAW (j - 1 + s) (by omega),
            show (⟨(j - 1) + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨j, by omega⟩ from
              Fin.ext (by dsimp; omega),
            show (⟨(j - 1 + s) + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨j + s, hj⟩ from
              Fin.ext (by dsimp; omega)]
          exact hw
    have walk_d0 : ∀ {A B : MaskedWord (2 * dstar + 2) q} {c : Fin q},
        (∀ (k : Nat) (hk : k < 2 * dstar + 1), A ⟨k + 1, by omega⟩ = B ⟨k, by omega⟩) →
        (∀ (z : Nat) (hz : z < 2 * dstar + 2), z ≠ dstar → z ≠ dstar + 1 → A ⟨z, hz⟩ = B ⟨z, hz⟩) →
        B ⟨dstar + 1, by omega⟩ = .col c → B ⟨2 * dstar + 1, by omega⟩ = .col c := by
      intro A B c hAg hAB hB0
      have hwalk : ∀ (t : Nat) (ht : t ≤ dstar), B ⟨dstar + 1 + t, by omega⟩ = .col c := by
        intro t
        induction t with
        | zero => intro _; simpa using hB0
        | succ t ih =>
          intro ht
          have heq1 := hAg (dstar + 1 + t) (by omega)
          have heq2 := hAB (dstar + 1 + t + 1) (by omega) (by omega) (by omega)
          rw [show (⟨dstar + 1 + (t + 1), by omega⟩ : Fin (2 * dstar + 2)) =
              ⟨dstar + 1 + t + 1, by omega⟩ from Fin.ext (by dsimp; omega), ← heq2, heq1]
          exact ih (by omega)
      have := hwalk dstar (Nat.le_refl _)
      rwa [show (⟨dstar + 1 + dstar, by omega⟩ : Fin (2 * dstar + 2)) =
          ⟨2 * dstar + 1, by omega⟩ from Fin.ext (by dsimp; omega)] at this
    have hmem : ∀ {c : Fin q}, Blocks X Y c → P_U c ∨ P_a c ∨ P_b c := by
      intro c hb
      rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨d, hbc⟩
      · rcases blocks1_X_mem hU_eq_X hminX hx_st hx_uniq hbx with hu | ha
        · exact Or.inl hu
        · exact Or.inr (Or.inl ha)
      · have hUr_eq : ∀ (k : Nat) (hk : k < 2 * dstar + 1),
            U.reverse ⟨k, hk⟩ = Y.reverse ⟨k + 1, by omega⟩ := fun k hk => by
          change Y ⟨2 * dstar + 1 - 1 - k, _⟩ = Y ⟨2 * dstar + 2 - 1 - (k + 1), _⟩
          exact congrArg Y (Fin.ext (by dsimp; omega))
        rcases blocks1_X_mem hUr_eq
          (fun j hj => by have := hminY _ hj; rwa [posDist_reverse] at this)
          (by change Y ⟨2 * dstar + 2 - 1 - (dstar + 1), _⟩ = .target
              rw [show (⟨2 * dstar + 2 - 1 - (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) =
                ⟨dstar, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hy_st)
          (fun j hj => by have := hy_uniq _ hj; dsimp at this; omega)
          (blocks1_reverse hby) with ⟨s', hs'⟩ | hb'
        · have hs'' := blocks1_reverse hs'; rw [MaskedWord.reverse_reverse] at hs''; exact Or.inl ⟨s', hs''⟩
        · exact Or.inr (Or.inr hb')
      · rcases hbc.2 with ⟨xw, hxw, yw, hyw, hrelw, hw⟩
        have hbounds : -(dstar : Int) ≤ d ∧ d ≤ (dstar : Int) + 1 := by
          rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
          · have := hx_uniq _ hst; dsimp at this; omega
          · have := hy_uniq _ hst; dsimp at this; omega
        by_cases hd1 : d = 1
        · subst hd1
          have heq := hagree yw (by
            rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩ <;> (have := (by first | exact hx_uniq _ hst | exact hy_uniq _ hst); dsimp at this; omega))
          rw [show (⟨yw + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ from
            Fin.ext (by dsimp; omega)] at heq
          rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · rw [heq] at hst; exact absurd (hst.symm.trans hcol) MaskedSym.target_ne_col
          · rw [heq] at hcol; exact absurd (hcol.symm.trans hst) MaskedSym.col_ne_target
        · by_cases hd0 : d = 0
          · subst hd0
            have hxy0 : ∀ (z : Nat) (hz : z < 2 * dstar + 2), z ≠ dstar → z ≠ dstar + 1 →
                X ⟨z, hz⟩ = Y ⟨z, hz⟩ := by
              intro z hz hzd hzd1
              rcases (hbc.1 z hz z hz (by omega)).2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
              · exact heq
              · have := hx_uniq _ hst; dsimp at this; omega
              · have := hy_uniq _ hst; dsimp at this; omega
            rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
            · have hxd := hx_uniq _ hst; dsimp at hxd
              exact Or.inr (Or.inr (walk_d0 hagree hxy0
                (by rw [← show (⟨yw, hyw⟩ : Fin (2 * dstar + 2)) = ⟨dstar + 1, by omega⟩ from
                      Fin.ext (by dsimp; omega)]; exact hcol)))
            · have hyd := hy_uniq _ hst; dsimp at hyd
              have hres := walk_d0 (A := Y.reverse) (B := X.reverse)
                (fun k hk => by
                  change Y ⟨2 * dstar + 2 - 1 - (k + 1), _⟩ = X ⟨2 * dstar + 2 - 1 - k, _⟩
                  have h := (hagree (2 * dstar - k) (by omega)).symm
                  rw [show (⟨2 * dstar + 2 - 1 - (k + 1), by omega⟩ : Fin (2 * dstar + 2)) =
                        ⟨2 * dstar - k, by omega⟩ from Fin.ext (by dsimp; omega),
                      show (⟨2 * dstar + 2 - 1 - k, by omega⟩ : Fin (2 * dstar + 2)) =
                        ⟨2 * dstar - k + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
                  exact h)
                (fun z hz hzd hzd1 => by
                  change Y ⟨2 * dstar + 2 - 1 - z, _⟩ = X ⟨2 * dstar + 2 - 1 - z, _⟩
                  exact (hxy0 (2 * dstar + 1 - z) (by omega) (by omega) (by omega)).symm)
                (by
                  change X ⟨2 * dstar + 2 - 1 - (dstar + 1), _⟩ = .col c
                  rw [show (⟨2 * dstar + 2 - 1 - (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) =
                    ⟨xw, hxw⟩ from Fin.ext (by dsimp; omega)]; exact hcol)
              exact Or.inr (Or.inl (by
                change X ⟨2 * dstar + 2 - 1 - (2 * dstar + 1), _⟩ = .col c at hres
                rwa [show (⟨2 * dstar + 2 - 1 - (2 * dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) =
                  ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)] at hres))
          · by_cases hd_gt : 2 ≤ d
            · left
              let s := (d - 1).toNat
              refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
              · intro k hk
                have hrel_k := hbc.1 (k + s + 1) (by dsimp [s] at hk ⊢; omega) k (by omega)
                  (by dsimp [s]; omega)
                rw [← hU_eq_X (k + s) (by dsimp [s] at hk ⊢; omega)] at hrel_k
                rcases hrel_k with ⟨hnq1, hnq2, hpair⟩
                refine ⟨hnq2, hnq1, ?_⟩
                rcases hpair with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
                · exact Or.inl heq.symm
                · exact Or.inr (Or.inr ⟨hcol, hst⟩)
                · exact Or.inr (Or.inl ⟨hst, hcol⟩)
              · have hyws_lt : yw + s < 2 * dstar + 1 := by
                  rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
                  · have := hx_uniq _ hst; dsimp [s] at *; omega
                  · have := hy_uniq _ hst; dsimp [s] at *; omega
                refine ⟨yw, hyws_lt, ?_⟩
                have heq := hU_eq_X (yw + s) hyws_lt
                rw [show (⟨yw + s + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ from
                  Fin.ext (by dsimp [s]; omega)] at heq
                rw [heq]; exact hw.symm.imp And.symm And.symm
            · by_cases hd_min : d = -(dstar : Int)
              · subst hd_min
                rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
                · have hxd := hx_uniq _ hst; dsimp at hxd
                  exact Or.inr (Or.inr (by
                    dsimp [P_b]
                    rw [← show (⟨yw, hyw⟩ : Fin (2 * dstar + 2)) = ⟨2 * dstar + 1, by omega⟩ from
                      Fin.ext (by dsimp; omega)]; exact hcol))
                · have hyd := hy_uniq _ hst; dsimp at hyd
                  exact Or.inr (Or.inl (by
                    dsimp [P_a]
                    rw [← show (⟨xw, hxw⟩ : Fin (2 * dstar + 2)) = 0 from
                      Fin.ext (by dsimp; omega)]; exact hcol))
              · left
                let s := (1 - d).toNat
                have hs_ge2 : 2 ≤ s := by dsimp [s]; omega
                have hs_le_d : s ≤ dstar := by dsimp [s]; omega
                refine ⟨s, by omega, by omega, ?_, ?_⟩
                · intro k hk
                  have hrel_k := hbc.1 (k + 1) (by omega) (k + s) (by omega) (by dsimp [s]; omega)
                  rwa [← hU_eq_X k (by omega)] at hrel_k
                · have hxw_ge : 1 ≤ xw := by
                    rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
                    · have := hx_uniq _ hst; dsimp at this; omega
                    · have := hy_uniq _ hst; dsimp [s] at hs_le_d this ⊢; omega
                  have hyw_lt : yw < 2 * dstar + 1 := by
                    rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
                    · have := hx_uniq _ hst; dsimp [s] at hs_le_d this ⊢; omega
                    · have := hy_uniq _ hst; dsimp at this; omega
                  refine ⟨xw - 1, by dsimp [s]; omega, ?_⟩
                  have hX_eq : X ⟨xw, hxw⟩ = U ⟨xw - 1, by omega⟩ := by
                    rw [hU_eq_X (xw - 1) (by omega)]
                    exact congrArg X (Fin.ext (by dsimp; omega))
                  have hY_eq : Y ⟨yw, hyw⟩ = U ⟨xw - 1 + s, by dsimp [s]; omega⟩ :=
                    congrArg Y (Fin.ext (by dsimp [s]; omega))
                  rwa [hX_eq, hY_eq] at hw
    exact atMostThree_absurd
      (fun _ _ ha hb => blocks1_unique_of_le_2d2 (by omega) hU_min ha hb)
      (fun _ _ ha hb => MaskedSym.col_inj (ha.symm.trans hb))
      (fun _ _ ha hb => MaskedSym.col_inj (ha.symm.trans hb))
      h01 h02 h03 h12 h13 h23 (hmem hb0) (hmem hb1) (hmem hb2) (hmem hb3)

/-- **Two-Word `C_center` Theorem**:
    If `mX, mY ≤ 2*d* + 2`, every non-`?` slot reaches `Shell(W)` through `G_F`, and all `*`
    slots lie in one connected component of `G_F`, then at most `3` distinct colours admit
    blocking shifts. -/
theorem two_word_ccenter_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hvis : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole → ShellReach2 X Y dstar u)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks X Y c₀) (hb1 : Blocks X Y c₁)
    (hb2 : Blocks X Y c₂) (hb3 : Blocks X Y c₃) : False := by
  by_cases hd0 : dstar = 0
  · subst hd0
    have hr : ∀ {c : Fin q} (u : PairPos mX mY), pairAt X Y u = .col c → ShellReach2 X Y 0 u :=
      fun u hu => hvis u (by rw [hu]; intro h; cases h)
    exact two_word_dstar_zero_of_blk_reach hmin h01 h02 h03 h12 h13 h23 hr hr hr hr hb0 hb1 hb2 hb3
  · have hd_pos : 1 ≤ dstar := by omega
    have houter_vac : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole := by
      intro u hgt; cases u <;> (dsimp [pairPosDist, posDist] at hgt; omega)
    have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hmin.2 (.inl i) hi
    have hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j := fun j hj => hmin.2 (.inr j) hj
    have huniqX : ∀ i₁ i₂ : Fin mX, X i₁ = .target → X i₂ = .target → i₁ = i₂ :=
      fun i₁ i₂ hi₁ hi₂ => Classical.byContradiction fun hne =>
        ccenter_no_two_stars_X hd_pos hminX hminY hmX_le hmY_le hsconn i₁ i₂ hne hi₁ hi₂
    have huniqY : ∀ j₁ j₂ : Fin mY, Y j₁ = .target → Y j₂ = .target → j₁ = j₂ :=
      fun j₁ j₂ hj₁ hj₂ => Classical.byContradiction fun hne =>
        ccenter_no_two_stars_X hd_pos hminY hminX hmY_le hmX_le
          (fun u v hu hv => by
            have hc := (hsconn u.swap v.swap (by rw [pairAt_swap Y X]; exact hu)
              (by rw [pairAt_swap Y X]; exact hv)).swap
            rwa [u.swap_invol, v.swap_invol] at hc)
          j₁ j₂ hne hj₁ hj₂
    by_cases hX_st : ∃ i : Fin mX, X i = .target
    · rcases hX_st with ⟨i_st, hi_st⟩
      by_cases hY_st : ∃ j : Fin mY, Y j = .target
      · rcases hY_st with ⟨j_st, hj_st⟩
        have hconn_edge : ∀ w : PairPos mX mY, TargetConn X Y (.inl i_st) w →
            w = .inl i_st ∨ OverlapEdge X Y (.inl i_st) (.inr j_st) := by
          intro w hw
          induction hw with
          | refl _ => exact Or.inl rfl
          | @step _ w' _ hedge hw_st ih =>
            rcases ih with rfl | h_done
            · cases w' with
              | inl iw => exact Or.inl (congrArg Sum.inl (huniqX iw i_st hw_st hi_st))
              | inr jw =>
                have : jw = j_st := huniqY jw j_st hw_st hj_st
                subst this; exact Or.inr hedge
            · exact Or.inr h_done
        have hedge_ij : OverlapEdge X Y (.inl i_st) (.inr j_st) :=
          (hconn_edge (.inr j_st) (hsconn (.inl i_st) (.inr j_st) hi_st hj_st)).elim
            (fun h => by cases h) id
        have hfc_ij : CrossOverlap X Y ((i_st.val : Int) - (j_st.val : Int)) := by
          rcases hedge_ij with ⟨_, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
              ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
              ⟨ia, ja, delta, hfc, hrel, ⟨ha, hb⟩ | ⟨_, hb⟩⟩
          · cases h
          · cases h
          · cases h
          · cases h
          · cases ha; cases hb
            rwa [show delta = (i_st.val : Int) - (j_st.val : Int) by omega] at hfc
          · cases hb
        have hi_b : i_st.val = dstar ∨ i_st.val = dstar + 1 := by
          have := hminX i_st hi_st; dsimp [posDist] at this; omega
        have hj_b : j_st.val = dstar ∨ j_st.val = dstar + 1 := by
          have := hminY j_st hj_st; dsimp [posDist] at this; omega
        by_cases hij : i_st.val = j_st.val
        · rw [show (i_st.val : Int) - (j_st.val : Int) = 0 by omega] at hfc_ij
          have hm_ne : mX ≠ mY := fun h => hfc_ij.1 h rfl
          have hmX_ge : 2 * dstar + 1 ≤ mX := by
            have := hminX i_st hi_st; dsimp [posDist] at this; omega
          have hmY_ge : 2 * dstar + 1 ≤ mY := by
            have := hminY j_st hj_st; dsimp [posDist] at this; omega
          rcases Nat.lt_or_gt_of_ne hm_ne with hlt | hgt
          · exact ccenter_delta_zero hminY hminX hmX_ge hmY_le hmX_le hlt (by simpa using hfc_ij.swap)
              h01 h02 h03 h12 h13 h23
              (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)
          · exact ccenter_delta_zero hminX hminY hmY_ge hmX_le hmY_le hgt hfc_ij
              h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
        · rcases hi_b with hid | hid1 <;> rcases hj_b with hjd | hjd1
          · omega
          · have hmY_eq : mY = 2 * dstar + 2 := by
              have := hminY j_st hj_st; dsimp [posDist] at this; omega
            have hmX_ge : 2 * dstar + 1 ≤ mX := by
              have := hminX i_st hi_st; dsimp [posDist] at this; omega
            subst hmY_eq
            have hfc_sw : CrossOverlap Y X 1 := by
              simpa [show -((i_st.val : Int) - (j_st.val : Int)) = 1 by omega] using hfc_ij.swap
            exact ccenter_delta_one hd_pos hmX_ge hmX_le hminY hminX
              (by rw [show (⟨dstar + 1, by omega⟩ : Fin (2 * dstar + 2)) = j_st from Fin.ext (by dsimp; omega)]; exact hj_st)
              (by rw [show (⟨dstar, by omega⟩ : Fin mX) = i_st from Fin.ext (by dsimp; omega)]; exact hi_st)
              (fun j hj => by have := huniqY j j_st hj hj_st; subst this; exact hjd1)
              (fun i hi => by have := huniqX i i_st hi hi_st; subst this; exact hid)
              hfc_sw h01 h02 h03 h12 h13 h23
              (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)
          · have hmX_eq : mX = 2 * dstar + 2 := by
              have := hminX i_st hi_st; dsimp [posDist] at this; omega
            have hmY_ge : 2 * dstar + 1 ≤ mY := by
              have := hminY j_st hj_st; dsimp [posDist] at this; omega
            subst hmX_eq
            have hfc_1 : CrossOverlap X Y 1 := by
              rwa [show (i_st.val : Int) - (j_st.val : Int) = 1 by omega] at hfc_ij
            exact ccenter_delta_one hd_pos hmY_ge hmY_le hminX hminY
              (by rw [show (⟨dstar + 1, by omega⟩ : Fin (2 * dstar + 2)) = i_st from Fin.ext (by dsimp; omega)]; exact hi_st)
              (by rw [show (⟨dstar, by omega⟩ : Fin mY) = j_st from Fin.ext (by dsimp; omega)]; exact hj_st)
              (fun i hi => by have := huniqX i i_st hi hi_st; subst this; exact hid1)
              (fun j hj => by have := huniqY j j_st hj hj_st; subst this; exact hjd)
              hfc_1 h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
          · omega
      · exact two_word_1h_at_most_three hmin (.inl i_st)
          (fun u hu => by cases u with | inl i => exact congrArg Sum.inl (huniqX i i_st hu hi_st) | inr j => exact absurd ⟨j, hu⟩ hY_st)
          houter_vac h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · by_cases hY_st : ∃ j : Fin mY, Y j = .target
      · rcases hY_st with ⟨j_st, hj_st⟩
        exact two_word_1h_at_most_three hmin (.inr j_st)
          (fun u hu => by cases u with | inl i => exact absurd ⟨i, hu⟩ hX_st | inr j => exact congrArg Sum.inr (huniqY j j_st hu hj_st))
          houter_vac h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
      · rcases hmin.1 with ⟨v, hv_st, _⟩
        cases v with | inl i => exact absurd ⟨i, hv_st⟩ hX_st | inr j => exact absurd ⟨j, hv_st⟩ hY_st

end WordOverlapProofs.Pair
