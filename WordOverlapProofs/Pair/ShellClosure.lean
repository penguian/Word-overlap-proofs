/-
  Purpose:
    Elementary boundary-shell closure theorems proving at most three blocked
    colours for `d* = 0`, single-target pairs, and short masked word pairs.

  Main exports:
    - `overlapEdge_eq`, `crossBlocks_same_eq_col`, `sort4_int`
    - `two_word_dstar_zero_of_blk_reach`
    - `two_word_singleTarget_at_most_three`
    - `two_word_shortShell_at_most_three`

  Key idea:
    Pigeonhole the four blocked colours onto the boundary shell (for `d* = 0`)
    or sort four distinct blocking shifts and rule out consecutive push patterns.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.SelfPush

namespace WordOverlapProofs.Pair

/-! ### Part 1: Two-Word `d* = 0` Theorem -/

/-- Endpoints of an exact overlap-equivalence edge carry equal masked symbols. -/
theorem overlapEdge_eq {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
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

private theorem shellReach2_preserves_sym {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u : PairPos mX mY} (hr : ShellReach2 X Y dstar u) :
    ∃ v : PairPos mX mY, pairPosDist mX mY v ≤ dstar ∧ pairAt X Y v = pairAt X Y u := by
  induction hr with
  | shell u _ hle =>
    exact ⟨u, hle, rfl⟩
  | step u v _ hedge _ ih =>
    rcases ih with ⟨w, hw_le, hweq⟩
    exact ⟨w, hw_le, hweq.trans (overlapEdge_eq hedge)⟩

private theorem selfBlocks_color_occurs {m q s : Nat} {X : MaskedWord m q} {c : Fin q}
    (hb : SelfBlocks X c s) : ∃ i : Fin m, X i = .col c := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨_, hc⟩ | ⟨hc, _⟩⟩
  · exact ⟨⟨j + s, hj⟩, hc⟩
  · exact ⟨⟨j, by omega⟩, hc⟩

private theorem blocks_color_occurs {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q} {c : Fin q}
    (hb : Blocks X Y c) : ∃ u : PairPos mX mY, pairAt X Y u = .col c := by
  rcases hb with ⟨s, hx⟩ | ⟨s, hy⟩ | ⟨delta, hxy⟩
  · rcases selfBlocks_color_occurs hx with ⟨i, hi⟩
    exact ⟨.inl i, hi⟩
  · rcases selfBlocks_color_occurs hy with ⟨j, hj⟩
    exact ⟨.inr j, hj⟩
  · rcases hxy.2 with ⟨x, hx, y, hy, _, ⟨_, hc⟩ | ⟨hc, _⟩⟩
    · exact ⟨.inr ⟨y, hy⟩, hc⟩
    · exact ⟨.inl ⟨x, hx⟩, hc⟩

/-- Boundary pigeonhole for `d* = 0`, requiring `ShellReach2` only on positions carrying the
    four blocked colours in `D`. -/
theorem two_word_dstar_zero_of_blk_reach {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y 0)
    {D : Distinct4 q}
    (hreach : ∀ u : PairPos mX mY, D.symMem (pairAt X Y u) → ShellReach2 X Y 0 u)
    (hb : Blocked4 X Y D) : False := by
  have hcol_shell : ∀ {c : Fin q}, D.mem c → Blocks X Y c →
      ∃ v : PairPos mX mY, pairPosDist mX mY v = 0 ∧ pairAt X Y v = .col c := by
    intro c hcm hbc
    rcases blocks_color_occurs hbc with ⟨u, hu⟩
    have hsm : D.symMem (pairAt X Y u) := by
      rcases hcm with rfl | rfl | rfl | rfl
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl hu))
      · exact Or.inr (Or.inr (Or.inr hu))
    rcases shellReach2_preserves_sym (hreach u hsm) with ⟨v, hv0, hveq⟩
    exact ⟨v, by omega, hveq.trans hu⟩
  rcases hmin.1 with ⟨vstar, hvstar_st, hvstar_d0⟩
  rcases hcol_shell (Or.inl rfl) hb.hb0 with ⟨v₀, hv0_d, hv0_c⟩
  rcases hcol_shell (Or.inr (Or.inl rfl)) hb.hb1 with ⟨v₁, hv1_d, hv1_c⟩
  rcases hcol_shell (Or.inr (Or.inr (Or.inl rfl))) hb.hb2 with ⟨v₂, hv2_d, hv2_c⟩
  rcases hcol_shell (Or.inr (Or.inr (Or.inr rfl))) hb.hb3 with ⟨v₃, hv3_d, hv3_c⟩
  have h01 := D.h01; have h02 := D.h02; have h03 := D.h03
  have h12 := D.h12; have h13 := D.h13; have h23 := D.h23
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

/-! ### Part 2: Blocking Uniqueness Lemmas -/

/-- A single cross-blocking shift `delta` can block at most one colour. -/
theorem crossBlocks_same_eq_col {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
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

section SingleShellHelpers

variable {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}

private structure SingleShell (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) : Prop where
  hmX : 2 * dstar + 1 ≤ mX
  xstar : X ⟨dstar, by omega⟩ = .target
  uniq : ∀ u : PairPos mX mY, pairAt X Y u = .target → u = .inl ⟨dstar, by omega⟩
  outer : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole

private theorem singleShell_star_only_X (hc : SingleShell X Y dstar) {i : Fin mX}
    (h : X i = .target) : i.val = dstar := by
  have heq := hc.uniq (.inl i) h
  cases heq
  rfl

private theorem singleShell_no_star_Y (hc : SingleShell X Y dstar) (j : Fin mY) : Y j ≠ .target := by
  intro h
  have heq := hc.uniq (.inr j) h
  cases heq

private theorem singleShell_no_selfBlocks_Y {s : Nat} (hc : SingleShell X Y dstar)
    (c : Fin q) (hb : SelfBlocks Y c s) : False := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · exact singleShell_no_star_Y hc _ hst
  · exact singleShell_no_star_Y hc _ hst

private theorem singleShell_cross_k (hc : SingleShell X Y dstar)
    {c : Fin q} {delta : Int} (hb : CrossBlocks X Y c delta) :
    ∃ (k : Nat) (hk : k < mY),
      (dstar : Int) - delta = (k : Int) ∧ Y ⟨k, hk⟩ = .col c := by
  rcases hb.2 with ⟨x, hx, y, hy, hrel, ⟨hx_st, hy_c⟩ | ⟨hx_c, hy_st⟩⟩
  · have hxd : x = dstar := singleShell_star_only_X hc hx_st
    subst hxd
    exact ⟨y, hy, hrel, hy_c⟩
  · exact absurd hy_st (singleShell_no_star_Y hc ⟨y, hy⟩)

private theorem singleShell_cross_agree {c : Fin q} {delta : Int} (hb : CrossBlocks X Y c delta)
    (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY) (hrel : (x : Int) - delta = (y : Int))
    (hx_ne : x ≠ dstar) (hc_canon : SingleShell X Y dstar) :
    X ⟨x, hx⟩ = Y ⟨y, hy⟩ := by
  rcases (hb.1 x hx y hy hrel).2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd (singleShell_star_only_X hc_canon hst) hx_ne
  · exact absurd hst (singleShell_no_star_Y hc_canon ⟨y, hy⟩)

private theorem singleShell_selfBlocks_agree {s : Nat} {c : Fin q}
    (hb : SelfBlocks X c s) (hc_canon : SingleShell X Y dstar)
    (j : Nat) (hj : j + s < mX) (h1 : j ≠ dstar) (h2 : j + s ≠ dstar) :
    X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ := by
  rcases selfBlocks_pair_rel hb hj with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd (singleShell_star_only_X hc_canon hst) h1
  · exact absurd (singleShell_star_only_X hc_canon hst) h2

private theorem singleShell_three_cross_comm
    (hc : SingleShell X Y dstar) (_hmX_le : mX ≤ 2 * dstar + 2)
    {d₁ d₂ d₃ : Int} {c₁ c₂ c₃ : Fin q}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hp : d₂ - d₁ ≤ (mX - 1 - dstar : Int))
    (hq : d₃ - d₂ ≤ (dstar : Int))
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂) (hb₃ : CrossBlocks X Y c₃ d₃) :
    c₁ = c₃ := by
  rcases singleShell_cross_k hc hb₁ with ⟨k₁, hk₁, hk₁_rel, hk₁_col⟩
  rcases singleShell_cross_k hc hb₂ with ⟨k₂, hk₂, hk₂_rel, hk₂_col⟩
  rcases singleShell_cross_k hc hb₃ with ⟨k₃, hk₃, hk₃_rel, hk₃_col⟩
  let qn : Nat := (d₃ - d₂).toNat
  let pn : Nat := (d₂ - d₁).toNat
  have hqn : 1 ≤ qn ∧ qn ≤ dstar := by dsimp [qn]; omega
  have hpn : 1 ≤ pn ∧ pn ≤ mX - 1 - dstar := by dsimp [pn]; omega
  have hq_k : k₃ + qn = k₂ := by dsimp [qn]; omega
  have hp_k : k₂ + pn = k₁ := by dsimp [pn]; omega
  have hXdq_Y3 : X ⟨dstar - qn, by omega⟩ = .col c₃ := by
    have h := singleShell_cross_agree hb₂ (dstar - qn) (by omega) k₃ hk₃ (by omega) (by omega) hc
    rw [hk₃_col] at h
    exact h
  have hXdq_Yp : X ⟨dstar - qn, by omega⟩ = Y ⟨k₃ + pn, by omega⟩ :=
    singleShell_cross_agree hb₁ (dstar - qn) (by omega) (k₃ + pn) (by omega) (by omega) (by omega) hc
  have hXdp_Yp : X ⟨dstar + pn, by omega⟩ = Y ⟨k₃ + pn, by omega⟩ :=
    singleShell_cross_agree hb₃ (dstar + pn) (by omega) (k₃ + pn) (by omega) (by omega) (by omega) hc
  have hXdp_Y1 : X ⟨dstar + pn, by omega⟩ = .col c₁ := by
    have h := singleShell_cross_agree hb₂ (dstar + pn) (by omega) k₁ hk₁ (by omega) (by omega) hc
    rw [hk₁_col] at h
    exact h
  exact MaskedSym.col_inj (hXdp_Y1.symm.trans (hXdp_Yp.trans (hXdq_Yp.symm.trans hXdq_Y3)))

/-- Propagate a `Y`-value forward by multiples of `g₃` across two blocking cross-shifts. -/
private theorem singleShell_cross_step_g3 (hc : SingleShell X Y dstar)
    {d₃ d₄ : Int} {c₃ c₄ : Fin q} {k₃ g₃ : Nat}
    (hk₃_rel : (dstar : Int) - d₃ = (k₃ : Int)) (hg₃_int : (g₃ : Int) = d₄ - d₃)
    (hg₃_pos : 1 ≤ g₃)
    (hb₃ : CrossBlocks X Y c₃ d₃) (hb₄ : CrossBlocks X Y c₄ d₄)
    (t y : Nat) (hyL : k₃ ≤ y) (hyR : y + t * g₃ ≤ k₃ + (mX - 1 - dstar)) (hy_lt : y + t * g₃ < mY) :
    Y ⟨y, by omega⟩ = Y ⟨y + t * g₃, hy_lt⟩ := by
  have hmX_ge := hc.hmX
  induction t with
  | zero => simp
  | succ t iht =>
    have ht_add : (t + 1) * g₃ = t * g₃ + g₃ := Nat.succ_mul t g₃
    have hy_prev : Y ⟨y, by omega⟩ = Y ⟨y + t * g₃, by rw [ht_add] at hy_lt; omega⟩ :=
      iht (by rw [ht_add] at hyR; omega) (by rw [ht_add] at hy_lt; omega)
    have hx_le : (y + t * g₃) - k₃ + dstar + g₃ < mX := by
      have : (y + t * g₃) - k₃ + dstar + g₃ = (y + (t + 1) * g₃) - k₃ + dstar := by rw [ht_add]; omega
      omega
    have ha := singleShell_cross_agree hb₄ ((y + t * g₃) - k₃ + dstar + g₃) hx_le
      (y + t * g₃) (by rw [ht_add] at hy_lt; omega) (by omega) (by omega) hc
    have hb := singleShell_cross_agree hb₃ ((y + t * g₃) - k₃ + dstar + g₃) hx_le
      (y + t * g₃ + g₃) (by rw [ht_add] at hy_lt; omega) (by omega) (by omega) hc
    rw [show (⟨y + (t + 1) * g₃, hy_lt⟩ : Fin mY) = ⟨y + t * g₃ + g₃, by rw [ht_add] at hy_lt; omega⟩ from
      Fin.ext (by dsimp; rw [ht_add]; omega)]
    exact hy_prev.trans (ha.symm.trans hb)

/-- Wide-gap case (`g₂ ≥ d* + 1`) of `singleShell_four_cross_absurd`, ruled out by Fine-Wilf on the overlap. -/
private theorem singleShell_four_cross_wide_gap (hc : SingleShell X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {d₁ d₂ d₃ d₄ : Int} {c₁ c₂ c₃ c₄ : Fin q}
    {k₁ k₂ k₃ k₄ g₁ g₂ g₃ : Nat}
    (hk₁ : k₁ < mY) (hk₁_rel : (dstar : Int) - d₁ = (k₁ : Int)) (hk₁_col : Y ⟨k₁, hk₁⟩ = .col c₁)
    (hk₂_rel : (dstar : Int) - d₂ = (k₂ : Int))
    (hk₃ : k₃ < mY) (hk₃_rel : (dstar : Int) - d₃ = (k₃ : Int)) (hk₃_col : Y ⟨k₃, hk₃⟩ = .col c₃)
    (hk₄_rel : (dstar : Int) - d₄ = (k₄ : Int))
    (hg₁_int : (g₁ : Int) = d₂ - d₁) (hg₂_int : (g₂ : Int) = d₃ - d₂) (hg₃_int : (g₃ : Int) = d₄ - d₃)
    (hg₁_pos : 1 ≤ g₁) (hg₃_pos : 1 ≤ g₃) (hg2_ge : dstar + 1 ≤ g₂)
    (h13 : c₁ ≠ c₃)
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂)
    (hb₃ : CrossBlocks X Y c₃ d₃) (hb₄ : CrossBlocks X Y c₄ d₄) : False := by
  have hmX_ge := hc.hmX
  have hg_k12 : k₂ + g₁ = k₁ := by omega
  have hg_k23 : k₃ + g₂ = k₂ := by omega
  have hg_k34 : k₄ + g₃ = k₃ := by omega
  let yL := k₂ - dstar; let yR := k₃ + (mX - 1 - dstar); let lenO := mX - g₂
  have hyR_lt_mY : yR < mY := by dsimp [yR]; omega
  let O : Word lenO (q + 2) := fun i => (Y ⟨yL + i.val, by dsimp [yL, lenO]; omega⟩).toFin
  have hO_p1 : HasPeriod O g₁ := fun j hj => by
    dsimp [O]
    have h1 := singleShell_cross_agree hb₂ j (by dsimp [lenO] at hj; omega) (yL + j) (by dsimp [yL, lenO] at hj ⊢; omega)
      (by dsimp [yL]; omega) (by dsimp [lenO] at hj; omega) hc
    have h2 := singleShell_cross_agree hb₁ j (by dsimp [lenO] at hj; omega) (yL + (g₁ + j)) (by dsimp [yL, lenO] at hj ⊢; omega)
      (by dsimp [yL]; omega) (by dsimp [lenO] at hj; omega) hc
    exact congrArg MaskedSym.toFin (h2.symm.trans h1)
  have hO_p3 : HasPeriod O g₃ := fun j hj => by
    dsimp [O]
    have hx_lt : yL + j - k₄ + dstar < mX := by dsimp [yL, lenO] at *; omega
    have h1 := singleShell_cross_agree hb₄ (yL + j - k₄ + dstar) hx_lt (yL + j) (by dsimp [yL, lenO] at *; omega)
      (by dsimp [yL]; omega) (by dsimp [yL]; omega) hc
    have h2 := singleShell_cross_agree hb₃ (yL + j - k₄ + dstar) hx_lt (yL + (g₃ + j)) (by dsimp [yL, lenO] at *; omega)
      (by dsimp [yL]; omega) (by dsimp [yL]; omega) hc
    exact congrArg MaskedSym.toFin (h2.symm.trans h1)
  have hO_fw : HasPeriod O (Nat.gcd g₁ g₃) := fine_wilf hO_p1 hO_p3 hg₁_pos hg₃_pos (by
    have := Nat.le_of_dvd hg₁_pos (Nat.gcd_dvd_left g₁ g₃); dsimp [lenO]; omega)
  have hland : ∀ (a : Nat), k₃ ≤ a → a ≤ k₃ + g₁ →
      ∃ (i : Fin lenO) (t : Nat), yL + i.val = a + t * g₃ ∧ a + t * g₃ ≤ yR := by
    intro a ha_ge ha_le
    by_cases hay : yL ≤ a
    · exact ⟨⟨a - yL, by dsimp [yL, lenO]; omega⟩, 0, by simp; omega, by simp; dsimp [yR]; omega⟩
    · let qs := (yL - a + g₃ - 1) / g₃
      have hdiv : yL - a + g₃ - 1 = qs * g₃ + (yL - a + g₃ - 1) % g₃ := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      have hmod := Nat.mod_lt (yL - a + g₃ - 1) hg₃_pos
      exact ⟨⟨a + qs * g₃ - yL, by dsimp [yL, lenO]; omega⟩, qs, by dsimp; omega, by dsimp [yR]; omega⟩
  rcases hland k₃ (Nat.le_refl _) (by omega) with ⟨i₃, t₃, hi₃_eq, hi₃_R⟩
  rcases hland (k₃ + g₁) (by omega) (Nat.le_refl _) with ⟨i₁, t₁, hi₁_eq, hi₁_R⟩
  have hY_c1 : Y ⟨k₃ + g₁, by omega⟩ = .col c₁ := by
    have hx1 := singleShell_cross_agree hb₂ (dstar + g₁) (by omega) k₁ hk₁ (by omega) (by omega) hc
    have hx2 := singleShell_cross_agree hb₃ (dstar + g₁) (by omega) (k₃ + g₁) (by omega) (by omega) (by omega) hc
    rw [hk₁_col] at hx1; exact hx2.symm.trans hx1
  have hO3 : O i₃ = (MaskedSym.col c₃ : MaskedSym q).toFin := by
    dsimp [O]
    have h1 := singleShell_cross_step_g3 hc hk₃_rel hg₃_int hg₃_pos hb₃ hb₄ t₃ k₃ (Nat.le_refl _) hi₃_R (by omega)
    rw [show (⟨yL + i₃.val, by dsimp [yL, lenO]; omega⟩ : Fin mY) = ⟨k₃ + t₃ * g₃, by omega⟩ from
      Fin.ext (by dsimp; exact hi₃_eq), ← h1, hk₃_col]
  have hO1 : O i₁ = (MaskedSym.col c₁ : MaskedSym q).toFin := by
    dsimp [O]
    have h1 := singleShell_cross_step_g3 hc hk₃_rel hg₃_int hg₃_pos hb₃ hb₄ t₁ (k₃ + g₁) (by omega) hi₁_R (by omega)
    rw [show (⟨yL + i₁.val, by dsimp [yL, lenO]; omega⟩ : Fin mY) = ⟨k₃ + g₁ + t₁ * g₃, by omega⟩ from
      Fin.ext (by dsimp; exact hi₁_eq), ← h1, hY_c1]
  have hmod_eq : i₃.val % Nat.gcd g₁ g₃ = i₁.val % Nat.gcd g₁ g₃ := by
    rcases Nat.gcd_dvd_left g₁ g₃ with ⟨a₁, ha₁⟩
    rcases Nat.gcd_dvd_right g₁ g₃ with ⟨a₃, ha₃⟩
    exact mod_gcd_eq_of_eq
      ⟨a₁ + t₁ * a₃, by rw [Nat.mul_add, ← ha₁, Nat.mul_left_comm, ← ha₃]⟩
      ⟨t₃ * a₃, by rw [Nat.mul_left_comm, ← ha₃]⟩ (by omega)
  have hO_eq := hasPeriod_eq_of_mod_eq hO_fw i₃ i₁ hmod_eq
  rw [hO3, hO1] at hO_eq
  exact h13 (MaskedSym.col_inj (MaskedSym.toFin_injective hO_eq)).symm

private theorem singleShell_four_cross_absurd
    (hc : SingleShell X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {d₁ d₂ d₃ d₄ : Int} {c₁ c₂ c₃ c₄ : Fin q}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃) (h34 : d₃ < d₄)
    (h13 : c₁ ≠ c₃) (h24 : c₂ ≠ c₄)
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂)
    (hb₃ : CrossBlocks X Y c₃ d₃) (hb₄ : CrossBlocks X Y c₄ d₄) : False := by
  rcases singleShell_cross_k hc hb₁ with ⟨k₁, hk₁, hk₁_rel, hk₁_col⟩
  rcases singleShell_cross_k hc hb₂ with ⟨k₂, hk₂, hk₂_rel, _⟩
  rcases singleShell_cross_k hc hb₃ with ⟨k₃, hk₃, hk₃_rel, hk₃_col⟩
  rcases singleShell_cross_k hc hb₄ with ⟨k₄, hk₄, hk₄_rel, _⟩
  obtain ⟨g₁, hg₁_int⟩ : ∃ g₁ : Nat, (g₁ : Int) = d₂ - d₁ := ⟨(d₂ - d₁).toNat, by omega⟩
  obtain ⟨g₂, hg₂_int⟩ : ∃ g₂ : Nat, (g₂ : Int) = d₃ - d₂ := ⟨(d₃ - d₂).toNat, by omega⟩
  obtain ⟨g₃, hg₃_int⟩ : ∃ g₃ : Nat, (g₃ : Int) = d₄ - d₃ := ⟨(d₄ - d₃).toNat, by omega⟩
  by_cases hg2_le : g₂ ≤ dstar
  · by_cases hg1_le : g₁ ≤ mX - 1 - dstar
    · exact h13 (singleShell_three_cross_comm hc hmX_le h12 h23 (by omega) (by omega) hb₁ hb₂ hb₃)
    · have := hc.hmX
      exact h24 (singleShell_three_cross_comm hc hmX_le h23 h34 (by omega) (by omega) hb₂ hb₃ hb₄)
  · exact singleShell_four_cross_wide_gap hc hd_pos hmX_le hmY_le hk₁ hk₁_rel hk₁_col hk₂_rel
      hk₃ hk₃_rel hk₃_col hk₄_rel hg₁_int hg₂_int hg₃_int (by omega) (by omega) (by omega)
      h13 hb₁ hb₂ hb₃ hb₄

/-- Subcase `t = d* + 1` of `singleShell_xx_three_cross_absurd`, ruled out by Fine-Wilf on `X[0..d*-1]`. -/
private theorem singleShell_xx_three_cross_top_t
    (hc : SingleShell X Y dstar) (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {t pn qn k₁ k₂ k₃ : Nat} {d₁ d₂ d₃ : Int} {c₀ c₁ c₂ c₃ : Fin q}
    (h02 : c₀ ≠ c₂) (ht_gt : dstar < t) (ht_le : t ≤ mX - 1 - dstar)
    (hpn_pos : 1 ≤ pn) (hpn_le : pn ≤ mX - 1 - dstar) (hqn_gt : dstar + 1 ≤ qn)
    (hk₁ : k₁ < mY) (hk₁_rel : (dstar : Int) - d₁ = (k₁ : Int))
    (hk₂ : k₂ < mY) (hk₂_rel : (dstar : Int) - d₂ = (k₂ : Int)) (hk₂_col : Y ⟨k₂, hk₂⟩ = .col c₂)
    (hk₃_rel : (dstar : Int) - d₃ = (k₃ : Int))
    (hp_k : k₂ + pn = k₁) (hq_k : k₃ + qn = k₂)
    (hX_plus_t : X ⟨dstar + t, by omega⟩ = .col c₀)
    (hb_xx : SelfBlocks X c₀ t)
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂) (hb₃ : CrossBlocks X Y c₃ d₃) :
    False := by
  have hmX_ge := hc.hmX
  have ht_eq : t = dstar + 1 := by omega
  by_cases hqt : qn = t
  · have h := singleShell_cross_agree hb₃ (dstar + t) (by omega) k₂ hk₂ (by omega) (by omega) hc
    rw [hX_plus_t, hk₂_col] at h
    exact h02 (MaskedSym.col_inj h)
  · have hr_pos : 1 ≤ qn - t := by omega
    let rn := qn - t
    have hpr_le : pn + rn ≤ dstar := by dsimp [rn]; omega
    let P : Word dstar (q + 2) := fun i => (X ⟨i.val, by omega⟩).toFin
    have hP_p : HasPeriod P pn := fun j hj => by
      dsimp [P]
      have h1 := singleShell_cross_agree hb₂ (pn + j) (by omega) (k₁ - dstar + j) (by omega) (by omega) (by omega) hc
      have h2 := singleShell_cross_agree hb₁ j (by omega) (k₁ - dstar + j) (by omega) (by omega) (by omega) hc
      exact congrArg MaskedSym.toFin (h1.trans h2.symm)
    have hP_r : HasPeriod P rn := fun j hj => by
      dsimp [P]
      have h1 := singleShell_selfBlocks_agree hb_xx hc (rn + j) (by omega) (by omega) (by omega)
      have h2 := singleShell_cross_agree hb₃ (rn + j + t) (by omega) (k₃ + rn + j + 1) (by omega) (by omega) (by omega) hc
      have h3 := singleShell_cross_agree hb₂ j (by omega) (k₃ + rn + j + 1) (by omega) (by dsimp [rn]; omega) (by omega) hc
      exact congrArg MaskedSym.toFin (h1.trans (h2.trans h3.symm))
    have hP_fw : HasPeriod P (Nat.gcd pn rn) := fine_wilf hP_p hP_r hpn_pos hr_pos (by
      have := Nat.le_of_dvd hpn_pos (Nat.gcd_dvd_left pn rn); omega)
    have hP_dp : P ⟨dstar - pn, by omega⟩ = (MaskedSym.col c₂ : MaskedSym q).toFin := by
      dsimp [P]
      have h := singleShell_cross_agree hb₁ (dstar - pn) (by omega) k₂ hk₂ (by omega) (by omega) hc
      rw [hk₂_col] at h; exact congrArg MaskedSym.toFin h
    have hP_dr : P ⟨dstar - rn, by omega⟩ = (MaskedSym.col c₀ : MaskedSym q).toFin := by
      dsimp [P]
      have h1 := singleShell_cross_agree hb₃ (dstar + t) (by omega) (k₃ + t) (by omega) (by omega) (by omega) hc
      have h2 := singleShell_cross_agree hb₂ (dstar - rn) (by omega) (k₃ + t) (by omega) (by dsimp [rn]; omega) (by omega) hc
      rw [hX_plus_t] at h1; exact congrArg MaskedSym.toFin (h2.trans h1.symm)
    have hmod_eq : (⟨dstar - pn, by omega⟩ : Fin dstar).val % Nat.gcd pn rn =
        (⟨dstar - rn, by omega⟩ : Fin dstar).val % Nat.gcd pn rn :=
      mod_gcd_eq_of_eq (Nat.gcd_dvd_left pn rn) (Nat.gcd_dvd_right pn rn) (by dsimp; omega)
    have hP_eq := hasPeriod_eq_of_mod_eq hP_fw ⟨dstar - pn, by omega⟩ ⟨dstar - rn, by omega⟩ hmod_eq
    rw [hP_dp, hP_dr] at hP_eq
    exact h02 (MaskedSym.col_inj (MaskedSym.toFin_injective hP_eq)).symm

private theorem singleShell_xx_three_cross_absurd
    (hc : SingleShell X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {t : Nat} {d₁ d₂ d₃ : Int} {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃) (h13 : c₁ ≠ c₃)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hb_xx : SelfBlocks X c₀ t)
    (hb₁ : CrossBlocks X Y c₁ d₁) (hb₂ : CrossBlocks X Y c₂ d₂) (hb₃ : CrossBlocks X Y c₃ d₃) :
    False := by
  have ht_pos : 0 < t := hb_xx.1
  have hmX_ge := hc.hmX
  have ht_le : t ≤ mX - 1 - dstar :=
    selfBlocks_le_sub_dstar hb_xx (fun u hu => by dsimp [posDist]; rw [singleShell_star_only_X hc hu]; omega)
  have hX_plus_t : X ⟨dstar + t, by omega⟩ = .col c₀ := by
    rcases selfBlocks_pair_rel hb_xx (j := dstar) (by omega) with heq | ⟨_, hc0⟩ | ⟨hcol, _⟩
    · have := singleShell_star_only_X hc (hc.xstar.symm.trans heq).symm; dsimp at this; omega
    · exact hc0
    · exact absurd (hc.xstar.symm.trans hcol) MaskedSym.target_ne_col
  rcases singleShell_cross_k hc hb₁ with ⟨k₁, hk₁, hk₁_rel, hk₁_col⟩
  rcases singleShell_cross_k hc hb₂ with ⟨k₂, hk₂, hk₂_rel, hk₂_col⟩
  rcases singleShell_cross_k hc hb₃ with ⟨k₃, hk₃, hk₃_rel, hk₃_col⟩
  let pn := (d₂ - d₁).toNat; let qn := (d₃ - d₂).toNat
  have hp_k : k₂ + pn = k₁ := by dsimp [pn]; omega
  have hq_k : k₃ + qn = k₂ := by dsimp [qn]; omega
  by_cases hp_big : mX - dstar ≤ pn
  · have hY3t_c0 : Y ⟨k₃ + t, by omega⟩ = .col c₀ := by
      have h := singleShell_cross_agree hb₃ (dstar + t) (by omega) (k₃ + t) (by omega) (by omega) (by omega) hc
      rw [hX_plus_t] at h; exact h.symm
    by_cases htq : t = qn
    · rw [show (⟨k₃ + t, by omega⟩ : Fin mY) = ⟨k₂, hk₂⟩ from Fin.ext (by dsimp; omega), hk₂_col] at hY3t_c0
      exact h02 (MaskedSym.col_inj hY3t_c0.symm)
    · have hXdq_Y3t := singleShell_cross_agree hb₂ (dstar + t - qn) (by omega) (k₃ + t) (by omega) (by omega) (by omega) hc
      have hXdq_step := singleShell_selfBlocks_agree hb_xx hc (dstar - qn) (by omega) (by omega) (by omega)
      rw [show (⟨(dstar - qn) + t, by omega⟩ : Fin mX) = ⟨dstar + t - qn, by omega⟩ from Fin.ext (by dsimp; omega)] at hXdq_step
      have hXdq_Y3 := singleShell_cross_agree hb₂ (dstar - qn) (by omega) k₃ hk₃ (by omega) (by omega) hc
      rw [hk₃_col] at hXdq_Y3
      exact h03 (MaskedSym.col_inj (hY3t_c0.symm.trans (hXdq_Y3t.symm.trans (hXdq_step.symm.trans hXdq_Y3))))
  · have hpn_le : pn ≤ mX - 1 - dstar := by omega
    have hqn_gt : dstar + 1 ≤ qn := Classical.byContradiction fun hnot =>
      h13 (singleShell_three_cross_comm hc hmX_le h12 h23 (by dsimp [pn] at hpn_le; omega) (by dsimp [qn] at hnot; omega) hb₁ hb₂ hb₃)
    by_cases ht_le_d : t ≤ dstar
    · have hX_minus_t : X ⟨dstar - t, by omega⟩ = .col c₀ := by
        rcases selfBlocks_pair_rel hb_xx (j := dstar - t) (by omega) with heq | ⟨_, hcol⟩ | ⟨hcol, _⟩
        · rw [show (⟨(dstar - t) + t, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ from Fin.ext (by dsimp; omega), hc.xstar] at heq
          have := singleShell_star_only_X hc heq; dsimp at this; omega
        · rw [show (⟨(dstar - t) + t, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ from Fin.ext (by dsimp; omega)] at hcol
          exact absurd (hc.xstar.symm.trans hcol) MaskedSym.target_ne_col
        · exact hcol
      have hY1t_c0 : Y ⟨k₁ - t, by omega⟩ = .col c₀ := by
        have h := singleShell_cross_agree hb₁ (dstar - t) (by omega) (k₁ - t) (by omega) (by omega) (by omega) hc
        rw [hX_minus_t] at h; exact h.symm
      by_cases htp : t = pn
      · rw [show (⟨k₁ - t, by omega⟩ : Fin mY) = ⟨k₂, hk₂⟩ from Fin.ext (by dsimp; omega), hk₂_col] at hY1t_c0
        exact h02 (MaskedSym.col_inj hY1t_c0.symm)
      · have hXdp_Y1t := singleShell_cross_agree hb₂ (dstar - t + pn) (by omega) (k₁ - t) (by omega) (by omega) (by omega) hc
        have hXdp_step := singleShell_selfBlocks_agree hb_xx hc (dstar + pn - t) (by omega) (by omega) (by omega)
        rw [show (⟨dstar + pn - t, by omega⟩ : Fin mX) = ⟨dstar - t + pn, by omega⟩ from Fin.ext (by dsimp; omega),
            show (⟨(dstar + pn - t) + t, by omega⟩ : Fin mX) = ⟨dstar + pn, by omega⟩ from Fin.ext (by dsimp; omega)] at hXdp_step
        have hXdp_Y1 := singleShell_cross_agree hb₂ (dstar + pn) (by omega) k₁ hk₁ (by omega) (by omega) hc
        rw [hk₁_col] at hXdp_Y1
        exact h01 (MaskedSym.col_inj (hY1t_c0.symm.trans (hXdp_Y1t.symm.trans (hXdp_step.trans hXdp_Y1))))
    · exact singleShell_xx_three_cross_top_t hc hmX_le hmY_le h02 (by omega) ht_le (by dsimp [pn]; omega)
        hpn_le hqn_gt hk₁ hk₁_rel hk₂ hk₂_rel hk₂_col hk₃_rel hp_k hq_k hX_plus_t hb_xx hb₁ hb₂ hb₃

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

private theorem selfBlocks_unique_of_le_2d2 {m q dstar : Nat} {X : MaskedWord m q}
    (hm : m ≤ 2 * dstar + 2)
    (hmin : ∀ u : Fin m, X u = .target → dstar ≤ posDist m u)
    {ca cb : Fin q} (ha : ∃ s, SelfBlocks X ca s) (hb : ∃ s, SelfBlocks X cb s) :
    ca = cb := by
  rcases ha with ⟨sa, hba⟩
  rcases hb with ⟨sb, hbb⟩
  exact Classical.byContradiction fun hne => by
    have hsa_le : sa ≤ m - 1 - dstar := selfBlocks_le_sub_dstar hba hmin
    have hsb_le : sb ≤ m - 1 - dstar := selfBlocks_le_sub_dstar hbb hmin
    rcases Nat.lt_trichotomy sa sb with hlt | rfl | hgt
    · have hpush := xx_push_lemma hba hbb hne hlt hmin
      omega
    · exact hne (selfBlocks_same_shift_eq_col hba hbb)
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

/-- Sort four pairwise distinct colour-indexed integers into strictly increasing order. -/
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

/-- Wide-`X` subcase (`2 * d* + 3 ≤ mX`) of `singleShell_at_most_three`. -/
private theorem singleShell_wide_X {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : SingleShell X Y dstar) (hd_pos : 1 ≤ dstar) (hmX_big : 2 * dstar + 3 ≤ mX)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
  have hminX : ∀ u : Fin mX, X u = .target → dstar ≤ posDist mX u := fun u hu => by
    have := singleShell_star_only_X hc hu; have := hc.hmX; dsimp [posDist]; omega
  have hX_qm : X ⟨dstar + 1, by omega⟩ = .hole :=
    hc.outer (.inl ⟨dstar + 1, by omega⟩) (by dsimp [pairPosDist, posDist]; omega)
  have hxx_uniq : ∀ ca cb, (∃ s, SelfBlocks X ca s) → (∃ s, SelfBlocks X cb s) → ca = cb := by
    intro ca cb ⟨sa, ha⟩ ⟨sb, hb'⟩
    have hlen : ∀ {c : Fin q} {s : Nat}, SelfBlocks X c s → s = mX - 1 - dstar := fun hs =>
      Classical.byContradiction fun hne => by
        have := selfBlocks_le_sub_dstar hs hminX
        exact selfBlocks_not_qmark_left hs (j := dstar + 1) (by omega) hX_qm
    have hsa := hlen ha; have hsb := hlen hb'; subst hsa; subst hsb
    exact selfBlocks_same_shift_eq_col ha hb'
  have hcr_one : ∀ {c : Fin q} {d : Int}, CrossBlocks X Y c d →
      d = (dstar : Int) - ((mY - 1 : Nat) : Int) := fun hd => by
    rcases singleShell_cross_k hc hd with ⟨k, hk, hk_rel, _⟩
    by_cases hkend : k = mY - 1
    · omega
    · exact absurd hX_qm (hd.1 (dstar + 1) (by omega) (k + 1) (by omega) (by omega)).1
  have hmem : ∀ {c : Fin q}, Blocks X Y c →
      (∃ s, SelfBlocks X c s) ∨ CrossBlocks X Y c ((dstar : Int) - ((mY - 1 : Nat) : Int)) ∨ False := fun hbc => by
    rcases hbc with h | ⟨_, hy⟩ | ⟨d, hd⟩
    · exact Or.inl h
    · exact absurd hy (singleShell_no_selfBlocks_Y hc _)
    · rw [hcr_one hd] at hd; exact Or.inr (Or.inl hd)
  exact atMostThree_absurd hxx_uniq (fun _ _ ha hb' => crossBlocks_same_eq_col ha hb')
    (fun _ _ h _ => False.elim h) D.h01 D.h02 D.h03 D.h12 D.h13 D.h23
    (hmem hb.hb0) (hmem hb.hb1) (hmem hb.hb2) (hmem hb.hb3)

/-- Wide-`Y` subcase (`mX ≤ 2 * d* + 2 < 2 * d* + 3 ≤ mY`) of `singleShell_at_most_three`. -/
private theorem singleShell_wide_Y {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : SingleShell X Y dstar) (hmX_le : mX ≤ 2 * dstar + 2) (hmY_big : 2 * dstar + 3 ≤ mY)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
  have hminX : ∀ u : Fin mX, X u = .target → dstar ≤ posDist mX u := fun u hu => by
    have := singleShell_star_only_X hc hu; have := hc.hmX; dsimp [posDist]; omega
  have hcr_two : ∀ {c : Fin q} {d : Int}, CrossBlocks X Y c d →
      d = (dstar : Int) ∨ d = (dstar : Int) - ((mY - 1 : Nat) : Int) := fun hd => by
    have hmX_ge := hc.hmX
    rcases singleShell_cross_k hc hd with ⟨k, hk, hk_rel, _⟩
    by_cases hk0 : k = 0
    · left; omega
    · by_cases hkend : k = mY - 1
      · right; omega
      · by_cases hk_low : k ≤ dstar
        · exact absurd (hc.outer (.inr ⟨dstar + 1, by omega⟩) (by dsimp [pairPosDist, posDist]; omega))
            (hd.1 (dstar + (dstar + 1 - k)) (by omega) (dstar + 1) (by omega) (by omega)).2.1
        · by_cases hk_mid : k ≤ mY - 2 - dstar
          · exact absurd (hc.outer (.inr ⟨k, hk⟩) (by dsimp [pairPosDist, posDist]; omega))
              (hd.1 dstar (by omega) k hk hk_rel).2.1
          · exact absurd (hc.outer (.inr ⟨mY - 2 - dstar, by omega⟩) (by dsimp [pairPosDist, posDist]; omega))
              (hd.1 (dstar - (k - (mY - 2 - dstar))) (by omega) (mY - 2 - dstar) (by omega) (by omega)).2.1
  have hmem : ∀ {c : Fin q}, Blocks X Y c →
      (∃ s, SelfBlocks X c s) ∨ CrossBlocks X Y c (dstar : Int) ∨
        CrossBlocks X Y c ((dstar : Int) - ((mY - 1 : Nat) : Int)) := fun hbc => by
    rcases hbc with h | ⟨_, hy⟩ | ⟨d, hd⟩
    · exact Or.inl h
    · exact absurd hy (singleShell_no_selfBlocks_Y hc _)
    · rcases hcr_two hd with rfl | rfl
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr hd)
  exact atMostThree_absurd (fun _ _ ha hb' => selfBlocks_unique_of_le_2d2 hmX_le hminX ha hb')
    (fun _ _ ha hb' => crossBlocks_same_eq_col ha hb')
    (fun _ _ ha hb' => crossBlocks_same_eq_col ha hb')
    D.h01 D.h02 D.h03 D.h12 D.h13 D.h23
    (hmem hb.hb0) (hmem hb.hb1) (hmem hb.hb2) (hmem hb.hb3)

/-- Short-`XY` subcase (`mX, mY ≤ 2 * d* + 2`) of `singleShell_at_most_three`. -/
private theorem singleShell_short_XY {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : SingleShell X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
  have h01 := D.h01; have h02 := D.h02; have h03 := D.h03
  have h12 := D.h12; have h13 := D.h13; have h23 := D.h23
  have classify : ∀ {c : Fin q}, Blocks X Y c →
      (∃ s, SelfBlocks X c s) ∨ (∃ d : Int, CrossBlocks X Y c d) := fun hbc => by
    rcases hbc with h | ⟨_, hy⟩ | h
    · exact Or.inl h
    · exact absurd hy (singleShell_no_selfBlocks_Y hc _)
    · exact Or.inr h
  have hxx_uniq : ∀ ca cb, (∃ s, SelfBlocks X ca s) → (∃ s, SelfBlocks X cb s) → ca = cb :=
    fun _ _ ha hb' => selfBlocks_unique_of_le_2d2 hmX_le
      (fun u hu => by have := singleShell_star_only_X hc hu; have := hc.hmX; dsimp [posDist]; omega) ha hb'
  have cross_three : ∀ {ca b₁ b₂ b₃ : Fin q},
      b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ → ca ≠ b₁ → ca ≠ b₂ → ca ≠ b₃ →
      ∀ {t : Nat}, SelfBlocks X ca t →
      (∃ d, CrossBlocks X Y b₁ d) → (∃ d, CrossBlocks X Y b₂ d) → (∃ d, CrossBlocks X Y b₃ d) → False := by
    intro ca b₁ b₂ b₃ h12' h13' h23' ha1 ha2 ha3 t hbt ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ⟨d₃, hd₃⟩
    have hd12 : d₁ ≠ d₂ := fun heq => h12' (crossBlocks_same_eq_col hd₁ (heq ▸ hd₂))
    have hd13 : d₁ ≠ d₃ := fun heq => h13' (crossBlocks_same_eq_col hd₁ (heq ▸ hd₃))
    have hd23 : d₂ ≠ d₃ := fun heq => h23' (crossBlocks_same_eq_col hd₂ (heq ▸ hd₃))
    rcases sort3_int (P := fun c d => CrossBlocks X Y c d ∧ ca ≠ c) h12' h13' h23' hd12 hd13 hd23
      ⟨hd₁, ha1⟩ ⟨hd₂, ha2⟩ ⟨hd₃, ha3⟩ with
      ⟨_, _, _, _, _, _, hs12, hs23, _, he13, _, ⟨hbe1, hcae1⟩, ⟨hbe2, hcae2⟩, ⟨hbe3, hcae3⟩⟩
    exact singleShell_xx_three_cross_absurd hc hd_pos hmX_le hmY_le hcae1 hcae2 hcae3 he13 hs12 hs23 hbt hbe1 hbe2 hbe3
  have cross_four : (∃ d, CrossBlocks X Y D.c₀ d) → (∃ d, CrossBlocks X Y D.c₁ d) →
      (∃ d, CrossBlocks X Y D.c₂ d) → (∃ d, CrossBlocks X Y D.c₃ d) → False := by
    intro ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ⟨d₃, hd₃⟩
    have hd01 : d₀ ≠ d₁ := fun heq => h01 (crossBlocks_same_eq_col hd₀ (heq ▸ hd₁))
    have hd02 : d₀ ≠ d₂ := fun heq => h02 (crossBlocks_same_eq_col hd₀ (heq ▸ hd₂))
    have hd03 : d₀ ≠ d₃ := fun heq => h03 (crossBlocks_same_eq_col hd₀ (heq ▸ hd₃))
    have hd12 : d₁ ≠ d₂ := fun heq => h12 (crossBlocks_same_eq_col hd₁ (heq ▸ hd₂))
    have hd13 : d₁ ≠ d₃ := fun heq => h13 (crossBlocks_same_eq_col hd₁ (heq ▸ hd₃))
    have hd23 : d₂ ≠ d₃ := fun heq => h23 (crossBlocks_same_eq_col hd₂ (heq ▸ hd₃))
    rcases sort4_int (P := CrossBlocks X Y) h01 h02 h03 h12 h13 h23 hd01 hd02 hd03 hd12 hd13 hd23
      hd₀ hd₁ hd₂ hd₃ with ⟨_, _, _, _, _, _, _, _, hs12, hs23, hs34, he13, he24, hbe1, hbe2, hbe3, hbe4⟩
    exact singleShell_four_cross_absurd hc hd_pos hmX_le hmY_le hs12 hs23 hs34 he13 he24 hbe1 hbe2 hbe3 hbe4
  rcases classify hb.hb0 with ⟨t₀, hbt0⟩ | hc₀
  · rcases classify hb.hb1 with hxx1 | hc₁
    · exact h01 (hxx_uniq _ _ ⟨t₀, hbt0⟩ hxx1)
    · rcases classify hb.hb2 with hxx2 | hc₂
      · exact h02 (hxx_uniq _ _ ⟨t₀, hbt0⟩ hxx2)
      · rcases classify hb.hb3 with hxx3 | hc₃
        · exact h03 (hxx_uniq _ _ ⟨t₀, hbt0⟩ hxx3)
        · exact cross_three h12 h13 h23 h01 h02 h03 hbt0 hc₁ hc₂ hc₃
  · rcases classify hb.hb1 with ⟨t₁, hbt1⟩ | hc₁
    · rcases classify hb.hb2 with hxx2 | hc₂
      · exact h12 (hxx_uniq _ _ ⟨t₁, hbt1⟩ hxx2)
      · rcases classify hb.hb3 with hxx3 | hc₃
        · exact h13 (hxx_uniq _ _ ⟨t₁, hbt1⟩ hxx3)
        · exact cross_three h02 h03 h23 (Ne.symm h01) h12 h13 hbt1 hc₀ hc₂ hc₃
    · rcases classify hb.hb2 with ⟨t₂, hbt2⟩ | hc₂
      · rcases classify hb.hb3 with hxx3 | hc₃
        · exact h23 (hxx_uniq _ _ ⟨t₂, hbt2⟩ hxx3)
        · exact cross_three h01 h03 h13 (Ne.symm h02) (Ne.symm h12) h23 hbt2 hc₀ hc₁ hc₃
      · rcases classify hb.hb3 with ⟨t₃, hbt3⟩ | hc₃
        · exact cross_three h01 h02 h12 (Ne.symm h03) (Ne.symm h13) (Ne.symm h23) hbt3 hc₀ hc₁ hc₂
        · exact cross_four hc₀ hc₁ hc₂ hc₃

private theorem singleShell_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hc : SingleShell X Y dstar) {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
  by_cases hd0 : dstar = 0
  · subst hd0
    have hmin2 : HasMinTargetDist X Y 0 :=
      ⟨⟨.inl ⟨0, hc.hmX⟩, hc.xstar, by dsimp [pairPosDist, posDist]; omega⟩,
       fun u hu => by have := hc.uniq u hu; subst this; dsimp [pairPosDist, posDist]; omega⟩
    exact two_word_dstar_zero_of_blk_reach hmin2
      (fun u hu => ShellReach2.shell u
        (by rcases hu with h | h | h | h <;> rw [h] <;> intro hc' <;> cases hc')
        (Classical.byContradiction fun hgt => by
          have ho := hc.outer u (by omega)
          rcases hu with h | h | h | h <;> rw [h] at ho <;> cases ho)) hb
  · have hd_pos : 1 ≤ dstar := by omega
    by_cases hmX_big : 2 * dstar + 3 ≤ mX
    · exact singleShell_wide_X hc hd_pos hmX_big hb
    · by_cases hmY_big : 2 * dstar + 3 ≤ mY
      · exact singleShell_wide_Y hc (by omega) hmY_big hb
      · exact singleShell_short_XY hc hd_pos (by omega) (by omega) hb

end SingleShellHelpers

private theorem one_word_star_in_X_1h {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) (i0 : Fin mX)
    (huniq : ∀ u : PairPos mX mY, pairAt X Y u = .target → u = .inl i0)
    (houter : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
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
  · have hc : SingleShell X Y dstar := by
      refine ⟨hmX_ge, ?_, ?_, houter⟩
      · have hi_eq : (⟨dstar, by omega⟩ : Fin mX) = i0 := Fin.ext hi.symm
        rw [hi_eq]; exact hx_st
      · intro u hu
        have := huniq u hu
        subst this
        exact congrArg Sum.inl (Fin.ext hi)
    exact singleShell_at_most_three hc hb
  · have hi0_lt := i0.isLt
    have hi_rev : mX - 1 - i0.val = dstar := by
      dsimp [posDist] at hd_eq
      omega
    have hc : SingleShell X.reverse Y.reverse dstar := by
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
        exact houter u.rev (by simpa using hu)
    exact singleShell_at_most_three hc hb.rev

/-- **Two-Word `1H` Theorem**:
    If `W = (X, Y)` has a unique `*` at minimum boundary distance `d*` and every position with
    `pairPosDist > d*` is `?`, then at most `3` distinct colours admit blocking shifts. -/
theorem two_word_singleTarget_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) (u0 : PairPos mX mY)
    (huniq : ∀ u : PairPos mX mY, pairAt X Y u = .target → u = u0)
    (houter : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
  cases u0 with
  | inl i0 =>
    exact one_word_star_in_X_1h hmin i0 huniq houter hb
  | inr j0 =>
    refine one_word_star_in_X_1h hmin.swap j0
      (fun u hu => by
        have := huniq u.swap (by rw [pairAt_swap Y X]; exact hu)
        cases u <;> cases this <;> rfl)
      (fun u hu => by
        rw [← u.swap_invol, pairAt_swap X Y u.swap]
        exact houter u.swap (by simpa using hu))
      hb.swap

/-! ### Part 4: Complete Proof of Short-Shell Closure -/

private theorem shortShell_no_two_stars_X {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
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

private theorem shortShell_delta_zero {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i)
    (hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j)
    (hmY_ge : 2 * dstar + 1 ≤ mY) (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hmYX : mY < mX) (hfc : CrossOverlap X Y 0)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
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
    (fun _ _ ha hb => selfBlocks_unique_of_le_2d2 hmX_le hminX ha hb)
    (fun _ _ ha hb => selfBlocks_unique_of_le_2d2 hmY_le hminY ha hb)
    D.h01 D.h02 D.h12 (hmem hb.hb0) (hmem hb.hb1) (hmem hb.hb2)

/-- Reduce a `SelfBlocks` on a length-`2*d*+2` word to either `SelfBlocks` on its `2*d*+1` suffix or its position `0`. -/
private theorem shortShell_delta_one_self_mem {q dstar : Nat}
    {A : MaskedWord (2 * dstar + 2) q} {W : MaskedWord (2 * dstar + 1) q}
    (hAW : ∀ (k : Nat) (hk : k < 2 * dstar + 1), W ⟨k, hk⟩ = A ⟨k + 1, by omega⟩)
    (hAmin : ∀ i, A i = .target → dstar ≤ posDist (2 * dstar + 2) i)
    (hAst : A ⟨dstar + 1, by omega⟩ = .target)
    (hAuniq : ∀ i, A i = .target → i.val = dstar + 1)
    {c : Fin q} {s : Nat} (hbx : SelfBlocks A c s) :
    (∃ s', SelfBlocks W c s') ∨ A ⟨0, by omega⟩ = .col c := by
  have hs_le : s ≤ dstar + 1 := by have := selfBlocks_le_sub_dstar hbx hAmin; omega
  by_cases hs_top : s = dstar + 1
  · subst hs_top
    rcases selfBlocks_pair_rel hbx (j := 0) (by omega) with heq | ⟨hst, _⟩ | ⟨hcol, _⟩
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
        show (⟨(j - 1) + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨(j - 1 + s) + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨j + s, hj⟩ from Fin.ext (by dsimp; omega)]
      exact hw

/-- Propagate a colour from `d* + 1` to `2*d* + 1` along a shift-1 agreement plus `d = 0` agreement. -/
private theorem shortShell_delta_one_walk_d0 {q dstar : Nat}
    {A B : MaskedWord (2 * dstar + 2) q} {c : Fin q}
    (hAg : ∀ (k : Nat) (hk : k < 2 * dstar + 1), A ⟨k + 1, by omega⟩ = B ⟨k, by omega⟩)
    (hAB : ∀ (z : Nat) (hz : z < 2 * dstar + 2), z ≠ dstar → z ≠ dstar + 1 → A ⟨z, hz⟩ = B ⟨z, hz⟩)
    (hB0 : B ⟨dstar + 1, by omega⟩ = .col c) : B ⟨2 * dstar + 1, by omega⟩ = .col c := by
  have hwalk : ∀ (t : Nat) (_ : t ≤ dstar), B ⟨dstar + 1 + t, by omega⟩ = .col c := by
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

/-- Classify a `CrossBlocks X Y c d` shift in the equal-length `δ = 1` case of `shortShell_delta_one`. -/
private theorem shortShell_delta_one_cross_mem {q dstar : Nat}
    {X Y : MaskedWord (2 * dstar + 2) q}
    (hagree : ∀ (k : Nat) (hk : k < 2 * dstar + 1), X ⟨k + 1, by omega⟩ = Y ⟨k, by omega⟩)
    (hx_uniq : ∀ i : Fin (2 * dstar + 2), X i = .target → i.val = dstar + 1)
    (hy_uniq : ∀ j : Fin (2 * dstar + 2), Y j = .target → j.val = dstar)
    {c : Fin q} {d : Int} (hbc : CrossBlocks X Y c d) :
    (∃ s, SelfBlocks (fun k : Fin (2 * dstar + 1) => Y ⟨k.val, by omega⟩) c s) ∨
      X ⟨0, by omega⟩ = .col c ∨ Y ⟨2 * dstar + 1, by omega⟩ = .col c := by
  let U : MaskedWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
  have hU_eq_X : ∀ (k : Nat) (hk : k < 2 * dstar + 1), U ⟨k, hk⟩ = X ⟨k + 1, by omega⟩ :=
    fun k hk => (hagree k hk).symm
  rcases hbc.2 with ⟨xw, hxw, yw, hyw, hrelw, hw⟩
  have hbounds : -(dstar : Int) ≤ d ∧ d ≤ (dstar : Int) + 1 := by
    rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
    · have := hx_uniq _ hst; dsimp at this; omega
    · have := hy_uniq _ hst; dsimp at this; omega
  by_cases hd1 : d = 1
  · subst hd1
    have heq := hagree yw (by
      rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩ <;>
        (have := (by first | exact hx_uniq _ hst | exact hy_uniq _ hst); dsimp at this; omega))
    rw [show (⟨yw + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ from Fin.ext (by dsimp; omega)] at heq
    rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
    · rw [heq] at hst; exact absurd (hst.symm.trans hcol) MaskedSym.target_ne_col
    · rw [heq] at hcol; exact absurd (hcol.symm.trans hst) MaskedSym.col_ne_target
  · by_cases hd0 : d = 0
    · subst hd0
      have hxy0 : ∀ (z : Nat) (hz : z < 2 * dstar + 2), z ≠ dstar → z ≠ dstar + 1 → X ⟨z, hz⟩ = Y ⟨z, hz⟩ := by
        intro z hz hzd hzd1
        rcases (hbc.1 z hz z hz (by omega)).2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
        · exact heq
        · have := hx_uniq _ hst; dsimp at this; omega
        · have := hy_uniq _ hst; dsimp at this; omega
      rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · have hxd := hx_uniq _ hst; dsimp at hxd
        exact Or.inr (Or.inr (shortShell_delta_one_walk_d0 hagree hxy0
          (by rw [← show (⟨yw, hyw⟩ : Fin (2 * dstar + 2)) = ⟨dstar + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hcol)))
      · have hyd := hy_uniq _ hst; dsimp at hyd
        have hres := shortShell_delta_one_walk_d0 (A := Y.reverse) (B := X.reverse)
          (fun k hk => by
            change Y ⟨2 * dstar + 2 - 1 - (k + 1), _⟩ = X ⟨2 * dstar + 2 - 1 - k, _⟩
            rw [show (⟨2 * dstar + 2 - 1 - (k + 1), by omega⟩ : Fin (2 * dstar + 2)) = ⟨2 * dstar - k, by omega⟩ from Fin.ext (by dsimp; omega),
                show (⟨2 * dstar + 2 - 1 - k, by omega⟩ : Fin (2 * dstar + 2)) = ⟨2 * dstar - k + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
            exact (hagree (2 * dstar - k) (by omega)).symm)
          (fun z hz hzd hzd1 => (hxy0 (2 * dstar + 1 - z) (by omega) (by omega) (by omega)).symm)
          (by change X ⟨2 * dstar + 2 - 1 - (dstar + 1), _⟩ = .col c
              rw [show (⟨2 * dstar + 2 - 1 - (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ from Fin.ext (by dsimp; omega)]; exact hcol)
        exact Or.inr (Or.inl (by
          change X ⟨2 * dstar + 2 - 1 - (2 * dstar + 1), _⟩ = .col c at hres
          rwa [show (⟨2 * dstar + 2 - 1 - (2 * dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)] at hres))
    · by_cases hd_gt : 2 ≤ d
      · left; let s := (d - 1).toNat
        refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
        · intro k hk
          have hrel_k := hbc.1 (k + s + 1) (by dsimp [s] at hk ⊢; omega) k (by omega) (by dsimp [s]; omega)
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
          change U ⟨yw, _⟩ = .target ∧ U ⟨yw + s, hyws_lt⟩ = .col c ∨
                 U ⟨yw, _⟩ = .col c ∧ U ⟨yw + s, hyws_lt⟩ = .target
          have heq := hU_eq_X (yw + s) hyws_lt
          rw [show (⟨yw + s + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ from Fin.ext (by dsimp [s]; omega)] at heq
          rw [heq]; exact hw.symm.imp And.symm And.symm
      · by_cases hd_min : d = -(dstar : Int)
        · subst hd_min
          rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · have hxd := hx_uniq _ hst; dsimp at hxd
            exact Or.inr (Or.inr (by
              rw [← show (⟨yw, hyw⟩ : Fin (2 * dstar + 2)) = ⟨2 * dstar + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hcol))
          · have hyd := hy_uniq _ hst; dsimp at hyd
            exact Or.inr (Or.inl (by
              rw [← show (⟨xw, hxw⟩ : Fin (2 * dstar + 2)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hcol))
        · left; let s := (1 - d).toNat
          have hs_le_d : s ≤ dstar := by dsimp [s]; omega
          refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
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
              rw [hU_eq_X (xw - 1) (by omega)]; exact congrArg X (Fin.ext (by dsimp; omega))
            have hY_eq : Y ⟨yw, hyw⟩ = U ⟨xw - 1 + s, by dsimp [s]; omega⟩ :=
              congrArg Y (Fin.ext (by dsimp [s]; omega))
            rwa [hX_eq, hY_eq] at hw

private theorem shortShell_delta_one {mY q dstar : Nat} {X : MaskedWord (2 * dstar + 2) q} {Y : MaskedWord mY q}
    (hd_pos : 1 ≤ dstar)
    (hmY_ge : 2 * dstar + 1 ≤ mY) (hmY_le : mY ≤ 2 * dstar + 2)
    (hminX : ∀ i : Fin (2 * dstar + 2), X i = .target → dstar ≤ posDist (2 * dstar + 2) i)
    (hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j)
    (hx_st : X ⟨dstar + 1, by omega⟩ = .target) (hy_st : Y ⟨dstar, by omega⟩ = .target)
    (hx_uniq : ∀ i : Fin (2 * dstar + 2), X i = .target → i.val = dstar + 1)
    (hy_uniq : ∀ j : Fin mY, Y j = .target → j.val = dstar)
    (hfc : CrossOverlap X Y 1)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
  have hagree : ∀ (k : Nat) (hk : k < 2 * dstar + 1), X ⟨k + 1, by omega⟩ = Y ⟨k, by omega⟩ :=
    fun k hk => hfc.2 (k + 1) (by omega) k (by omega) (by omega)
  by_cases hmY_eq : mY = 2 * dstar + 1
  · subst hmY_eq
    have hfc_rev : CrossOverlap X.reverse Y.reverse 0 := by
      have h := hfc.rev
      rwa [show ((2 * dstar + 2 : Nat) : Int) - ((2 * dstar + 1 : Nat) : Int) - 1 = 0 by omega] at h
    exact shortShell_delta_zero
      (fun i hi => by have := hminX _ hi; rwa [posDist_reverse] at this)
      (fun j hj => by have := hminY _ hj; rwa [posDist_reverse] at this)
      (by omega) (by omega) (by omega) (by omega) hfc_rev hb.rev
  · have hmY_2 : mY = 2 * dstar + 2 := by omega
    subst hmY_2
    let U : MaskedWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
    have hU_min : ∀ k : Fin (2 * dstar + 1), U k = .target → dstar ≤ posDist (2 * dstar + 1) k := by
      intro k hk; have := hy_uniq ⟨k.val, by omega⟩ hk; dsimp at this; dsimp [posDist]; omega
    have hmem : ∀ {c : Fin q}, Blocks X Y c →
        (∃ s, SelfBlocks U c s) ∨ X ⟨0, by omega⟩ = .col c ∨ Y ⟨2 * dstar + 1, by omega⟩ = .col c := by
      intro c hbc
      rcases hbc with ⟨_, hbx⟩ | ⟨_, hby⟩ | ⟨_, hcr⟩
      · rcases shortShell_delta_one_self_mem (W := U) (fun k hk => (hagree k hk).symm) hminX hx_st hx_uniq hbx with hu | ha
        · exact Or.inl hu
        · exact Or.inr (Or.inl ha)
      · have hUr_eq : ∀ (k : Nat) (hk : k < 2 * dstar + 1), U.reverse ⟨k, hk⟩ = Y.reverse ⟨k + 1, by omega⟩ :=
          fun k hk => congrArg Y (Fin.ext (by dsimp; omega))
        rcases shortShell_delta_one_self_mem hUr_eq
          (fun j hj => by have := hminY _ hj; rwa [posDist_reverse] at this)
          (by change Y ⟨2 * dstar + 2 - 1 - (dstar + 1), _⟩ = .target
              rw [show (⟨2 * dstar + 2 - 1 - (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) = ⟨dstar, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hy_st)
          (fun j hj => by have := hy_uniq _ hj; dsimp at this; omega)
          (selfBlocks_reverse hby) with ⟨s', hs'⟩ | hb'
        · have hs'' := selfBlocks_reverse hs'; rw [MaskedWord.reverse_reverse] at hs''; exact Or.inl ⟨s', hs''⟩
        · exact Or.inr (Or.inr hb')
      · exact shortShell_delta_one_cross_mem hagree hx_uniq hy_uniq hcr
    exact atMostThree_absurd
      (fun _ _ ha hb' => selfBlocks_unique_of_le_2d2 (by omega) hU_min ha hb')
      (fun _ _ ha hb' => MaskedSym.col_inj (Eq.symm ha |>.trans hb'))
      (fun _ _ ha hb' => MaskedSym.col_inj (Eq.symm ha |>.trans hb'))
      D.h01 D.h02 D.h03 D.h12 D.h13 D.h23
      (hmem hb.hb0) (hmem hb.hb1) (hmem hb.hb2) (hmem hb.hb3)

/-- **Two-Word Short-Shell Closure Theorem**:
    If `mX, mY ≤ 2*d* + 2`, every non-`?` position reaches `Shell(W)` through `G_F`, and all `*`
    positions lie in one connected component of `G_F`, then at most `3` distinct colours admit
    blocking shifts. -/
theorem two_word_shortShell_at_most_three {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hvis : ∀ u : PairPos mX mY, pairAt X Y u ≠ .hole → ShellReach2 X Y dstar u)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {D : Distinct4 q} (hb : Blocked4 X Y D) : False := by
  by_cases hd0 : dstar = 0
  · subst hd0
    exact two_word_dstar_zero_of_blk_reach hmin
      (fun u hu => hvis u (by rcases hu with h | h | h | h <;> rw [h] <;> intro hc' <;> cases hc')) hb
  · have hd_pos : 1 ≤ dstar := by omega
    have houter_vac : ∀ u : PairPos mX mY, dstar < pairPosDist mX mY u → pairAt X Y u = .hole := by
      intro u hgt; cases u <;> (dsimp [pairPosDist, posDist] at hgt; omega)
    have hminX : ∀ i : Fin mX, X i = .target → dstar ≤ posDist mX i := fun i hi => hmin.2 (.inl i) hi
    have hminY : ∀ j : Fin mY, Y j = .target → dstar ≤ posDist mY j := fun j hj => hmin.2 (.inr j) hj
    have huniqX : ∀ i₁ i₂ : Fin mX, X i₁ = .target → X i₂ = .target → i₁ = i₂ :=
      fun i₁ i₂ hi₁ hi₂ => Classical.byContradiction fun hne =>
        shortShell_no_two_stars_X hd_pos hminX hminY hmX_le hmY_le hsconn i₁ i₂ hne hi₁ hi₂
    have huniqY : ∀ j₁ j₂ : Fin mY, Y j₁ = .target → Y j₂ = .target → j₁ = j₂ :=
      fun j₁ j₂ hj₁ hj₂ => Classical.byContradiction fun hne =>
        shortShell_no_two_stars_X hd_pos hminY hminX hmY_le hmX_le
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
          · exact shortShell_delta_zero hminY hminX hmX_ge hmY_le hmX_le hlt (by simpa using hfc_ij.swap) hb.swap
          · exact shortShell_delta_zero hminX hminY hmY_ge hmX_le hmY_le hgt hfc_ij hb
        · rcases hi_b with hid | hid1 <;> rcases hj_b with hjd | hjd1
          · omega
          · have hmY_eq : mY = 2 * dstar + 2 := by
              have := hminY j_st hj_st; dsimp [posDist] at this; omega
            have hmX_ge : 2 * dstar + 1 ≤ mX := by
              have := hminX i_st hi_st; dsimp [posDist] at this; omega
            subst hmY_eq
            have hfc_sw : CrossOverlap Y X 1 := by
              simpa [show -((i_st.val : Int) - (j_st.val : Int)) = 1 by omega] using hfc_ij.swap
            exact shortShell_delta_one hd_pos hmX_ge hmX_le hminY hminX
              (by rw [show (⟨dstar + 1, by omega⟩ : Fin (2 * dstar + 2)) = j_st from Fin.ext (by dsimp; omega)]; exact hj_st)
              (by rw [show (⟨dstar, by omega⟩ : Fin mX) = i_st from Fin.ext (by dsimp; omega)]; exact hi_st)
              (fun j hj => by have := huniqY j j_st hj hj_st; subst this; exact hjd1)
              (fun i hi => by have := huniqX i i_st hi hi_st; subst this; exact hid)
              hfc_sw hb.swap
          · have hmX_eq : mX = 2 * dstar + 2 := by
              have := hminX i_st hi_st; dsimp [posDist] at this; omega
            have hmY_ge : 2 * dstar + 1 ≤ mY := by
              have := hminY j_st hj_st; dsimp [posDist] at this; omega
            subst hmX_eq
            have hfc_1 : CrossOverlap X Y 1 := by
              rwa [show (i_st.val : Int) - (j_st.val : Int) = 1 by omega] at hfc_ij
            exact shortShell_delta_one hd_pos hmY_ge hmY_le hminX hminY
              (by rw [show (⟨dstar + 1, by omega⟩ : Fin (2 * dstar + 2)) = i_st from Fin.ext (by dsimp; omega)]; exact hi_st)
              (by rw [show (⟨dstar, by omega⟩ : Fin mY) = j_st from Fin.ext (by dsimp; omega)]; exact hj_st)
              (fun i hi => by have := huniqX i i_st hi hi_st; subst this; exact hid1)
              (fun j hj => by have := huniqY j j_st hj hj_st; subst this; exact hjd)
              hfc_1 hb
          · omega
      · exact two_word_singleTarget_at_most_three hmin (.inl i_st)
          (fun u hu => by cases u with | inl i => exact congrArg Sum.inl (huniqX i i_st hu hi_st) | inr j => exact absurd ⟨j, hu⟩ hY_st)
          houter_vac hb
    · by_cases hY_st : ∃ j : Fin mY, Y j = .target
      · rcases hY_st with ⟨j_st, hj_st⟩
        exact two_word_singleTarget_at_most_three hmin (.inr j_st)
          (fun u hu => by cases u with | inl i => exact absurd ⟨i, hu⟩ hX_st | inr j => exact congrArg Sum.inr (huniqY j j_st hu hj_st))
          houter_vac hb
      · rcases hmin.1 with ⟨v, hv_st, _⟩
        cases v with | inl i => exact absurd ⟨i, hv_st⟩ hX_st | inr j => exact absurd ⟨j, hv_st⟩ hY_st

end WordOverlapProofs.Pair
