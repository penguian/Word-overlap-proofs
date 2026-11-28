/-
  Formalization of the elementary pure-word visibility-horizon theorems:
    1. `two_word_2hmin_dstar_zero`: `d* = 0` ceiling (`≤ 3` colours total).
    2. `two_word_1h_at_most_three`: complete `1H` theorem (single `*`, arbitrary `mX, mY`).
    3. `two_word_ccenter_at_most_three`: complete `C_center` theorem (`mX, mY ≤ 2*d* + 2`).
  Zero external dependencies (Lean 4 core only).
-/
import WordOverlapProofs.Pair.OneWord2HMin

namespace WordOverlapProofs.Pair

private theorem sym_col_inj' {q : Nat} {c₁ c₂ : Fin q} (h : (Sym.col c₁ : Sym q) = .col c₂) :
    c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col' {q : Nat} {c : Fin q} (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star' {q : Nat} {c : Fin q} (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

/-! ### Part 1: Two-Word `d* = 0` Theorem -/

theorem fullMatchEdge_eq {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (he : FullMatchEdge X Y u v) :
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

theorem reach2_preserves_sym {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u : VSlot mX mY} (hr : Reach2 X Y dstar u) :
    ∃ v : VSlot mX mY, vslotDist2 mX mY v ≤ dstar ∧ pairAt X Y v = pairAt X Y u := by
  induction hr with
  | shell u _ hle =>
    exact ⟨u, hle, rfl⟩
  | step u v _ hedge _ ih =>
    rcases ih with ⟨w, hw_le, hweq⟩
    exact ⟨w, hw_le, hweq.trans (fullMatchEdge_eq hedge)⟩

theorem blocks1_color_occurs {m q s : Nat} {X : PWord m q} {c : Fin q}
    (hb : Blocks1 X c s) : ∃ i : Fin m, X i = .col c := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨_, hc⟩ | ⟨hc, _⟩⟩
  · exact ⟨⟨j + s, hj⟩, hc⟩
  · exact ⟨⟨j, by omega⟩, hc⟩

theorem blocks2_color_occurs {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hb : Blocks2 X Y c) : ∃ u : VSlot mX mY, pairAt X Y u = .col c := by
  rcases hb with ⟨s, hx⟩ | ⟨s, hy⟩ | ⟨delta, hxy⟩
  · rcases blocks1_color_occurs hx with ⟨i, hi⟩
    exact ⟨.inl i, hi⟩
  · rcases blocks1_color_occurs hy with ⟨j, hj⟩
    exact ⟨.inr j, hj⟩
  · rcases hxy.2 with ⟨x, hx, y, hy, _, ⟨_, hc⟩ | ⟨hc, _⟩⟩
    · exact ⟨.inr ⟨y, hy⟩, hc⟩
    · exact ⟨.inl ⟨x, hx⟩, hc⟩

/-- **Two-Word `d* = 0` Theorem**:
    If `d* = 0` and every non-`?` slot reaches `Shell(W)` through exact full-match edges `G_F`,
    then at most `3` distinct colours admit blocking shifts (even without `*`-connectivity). -/
theorem two_word_2hmin_dstar_zero {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y 0)
    (hvis : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark → Reach2 X Y 0 u)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hcol_shell : ∀ {c : Fin q}, Blocks2 X Y c →
      ∃ v : VSlot mX mY, vslotDist2 mX mY v = 0 ∧ pairAt X Y v = .col c := by
    intro c hbc
    rcases blocks2_color_occurs hbc with ⟨u, hu⟩
    have hnq : pairAt X Y u ≠ .qmark := by rw [hu]; intro h; cases h
    rcases reach2_preserves_sym (hvis u hnq) with ⟨v, hv0, hveq⟩
    exact ⟨v, by omega, hveq.trans hu⟩
  rcases hmin.1 with ⟨vstar, hvstar_st, hvstar_d0⟩
  rcases hcol_shell hb0 with ⟨v₀, hv0_d, hv0_c⟩
  rcases hcol_shell hb1 with ⟨v₁, hv1_d, hv1_c⟩
  rcases hcol_shell hb2 with ⟨v₂, hv2_d, hv2_c⟩
  rcases hcol_shell hb3 with ⟨v₃, hv3_d, hv3_c⟩
  let toB : VSlot mX mY → Nat
    | .inl i => if i.val = 0 then 0 else 1
    | .inr j => if j.val = 0 then 2 else 3
  have toB_lt : ∀ v, toB v < 4 := fun v => by
    cases v with
    | inl i => dsimp [toB]; split <;> omega
    | inr j => dsimp [toB]; split <;> omega
  have toB_eq_imp : ∀ {v w : VSlot mX mY},
      vslotDist2 mX mY v = 0 → vslotDist2 mX mY w = 0 → toB v = toB w → v = w := by
    intro v w hv hw heq
    cases v with
    | inl iv =>
      cases w with
      | inl iw =>
        dsimp [vslotDist2, slotDist] at hv hw
        dsimp [toB] at heq
        by_cases h1 : iv.val = 0 <;> by_cases h2 : iw.val = 0
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · exact congrArg Sum.inl (Fin.ext (by omega))
      | inr jw =>
        dsimp [toB] at heq
        split at heq <;> split at heq <;> omega
    | inr jv =>
      cases w with
      | inl iw =>
        dsimp [toB] at heq
        split at heq <;> split at heq <;> omega
      | inr jw =>
        dsimp [vslotDist2, slotDist] at hv hw
        dsimp [toB] at heq
        by_cases h1 : jv.val = 0 <;> by_cases h2 : jw.val = 0
        · exact congrArg Sum.inr (Fin.ext (by omega))
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · exact congrArg Sum.inr (Fin.ext (by omega))
  have hs_ne : ∀ {w : VSlot mX mY} {c : Fin q},
      vslotDist2 mX mY w = 0 → pairAt X Y w = .col c → toB vstar ≠ toB w := by
    intro w c hw hwc heq
    have := toB_eq_imp hvstar_d0 hw heq
    subst this
    rw [hvstar_st] at hwc
    exact sym_star_ne_col' hwc
  have hc_ne : ∀ {v w : VSlot mX mY} {ca cb : Fin q},
      vslotDist2 mX mY v = 0 → vslotDist2 mX mY w = 0 →
      ca ≠ cb → pairAt X Y v = .col ca → pairAt X Y w = .col cb → toB v ≠ toB w := by
    intro v w ca cb hv hw hne hvc hwc heq
    have := toB_eq_imp hv hw heq
    subst this
    exact hne (sym_col_inj' (hvc.symm.trans hwc))
  have hbs := toB_lt vstar
  have hb0' := toB_lt v₀
  have hb1' := toB_lt v₁
  have hb2' := toB_lt v₂
  have hb3' := toB_lt v₃
  have hs0 := hs_ne hv0_d hv0_c
  have hs1 := hs_ne hv1_d hv1_c
  have hs2 := hs_ne hv2_d hv2_c
  have hs3 := hs_ne hv3_d hv3_c
  have h01' := hc_ne hv0_d hv1_d h01 hv0_c hv1_c
  have h02' := hc_ne hv0_d hv2_d h02 hv0_c hv2_c
  have h03' := hc_ne hv0_d hv3_d h03 hv0_c hv3_c
  have h12' := hc_ne hv1_d hv2_d h12 hv1_c hv2_c
  have h13' := hc_ne hv1_d hv3_d h13 hv1_c hv3_c
  have h23' := hc_ne hv2_d hv3_d h23 hv2_c hv3_c
  omega

/-! ### Part 2: Symmetries for `Blocks1`, `BlocksCross`, `Blocks2` -/

theorem blocks1_reverse {m q s : Nat} {X : PWord m q} {c : Fin q}
    (hb : Blocks1 X c s) : Blocks1 X.reverse c s := by
  refine ⟨hb.1, hb.2.1, ?_, ?_⟩
  · intro j hj
    have hrel := hb.2.2.1 (m - 1 - s - j) (by omega)
    dsimp [PWord.reverse]
    have ha : (⟨m - 1 - j, by omega⟩ : Fin m) = ⟨(m - 1 - s - j) + s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hb_idx : (⟨m - 1 - (j + s), by omega⟩ : Fin m) = ⟨m - 1 - s - j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hb_idx]
    rcases hrel with ⟨hnq1, hnq2, hcase⟩
    refine ⟨hnq2, hnq1, ?_⟩
    rcases hcase with heq | ⟨hst, hc⟩ | ⟨hc, hst⟩
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨hc, hst⟩)
    · exact Or.inr (Or.inl ⟨hst, hc⟩)
  · rcases hb.2.2.2 with ⟨j, hj, hw⟩
    refine ⟨m - 1 - s - j, by omega, ?_⟩
    dsimp [PWord.reverse]
    have ha : (⟨m - 1 - (m - 1 - s - j), by omega⟩ : Fin m) = ⟨j + s, hj⟩ :=
      Fin.ext (by dsimp; omega)
    have hb_idx : (⟨m - 1 - (m - 1 - s - j + s), by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hb_idx]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem blocksCross_swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta : Int} (hb : BlocksCross X Y c delta) :
    BlocksCross Y X c (-delta) := by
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

theorem blocksCross_reverse {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta : Int} (hb : BlocksCross X Y c delta) :
    BlocksCross X.reverse Y.reverse c ((mX : Int) - (mY : Int) - delta) := by
  constructor
  · intro x hx y hy hrel
    dsimp [PWord.reverse]
    exact hb.1 (mX - 1 - x) (by omega) (mY - 1 - y) (by omega) (by omega)
  · rcases hb.2 with ⟨x, hx, y, hy, hrel, hw⟩
    refine ⟨mX - 1 - x, by omega, mY - 1 - y, by omega, by omega, ?_⟩
    dsimp [PWord.reverse]
    have ha : (⟨mX - 1 - (mX - 1 - x), by omega⟩ : Fin mX) = ⟨x, hx⟩ :=
      Fin.ext (by dsimp; omega)
    have hb_idx : (⟨mY - 1 - (mY - 1 - y), by omega⟩ : Fin mY) = ⟨y, hy⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hb_idx]
    exact hw

theorem blocks2_swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hb : Blocks2 X Y c) : Blocks2 Y X c := by
  rcases hb with h | h | ⟨delta, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨-delta, blocksCross_swap h⟩)

theorem blocks2_reverse {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hb : Blocks2 X Y c) : Blocks2 X.reverse Y.reverse c := by
  rcases hb with ⟨s, h⟩ | ⟨s, h⟩ | ⟨delta, h⟩
  · exact Or.inl ⟨s, blocks1_reverse h⟩
  · exact Or.inr (Or.inl ⟨s, blocks1_reverse h⟩)
  · exact Or.inr (Or.inr ⟨(mX : Int) - (mY : Int) - delta, blocksCross_reverse h⟩)

theorem blocksCross_same_eq_col {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} {c₁ c₂ : Fin q}
    (hb₁ : BlocksCross X Y c₁ delta) (hb₂ : BlocksCross X Y c₂ delta) : c₁ = c₂ := by
  rcases hb₁.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
  · have h2 := (hb₂.1 x hx y hy hrel).2.2
    rw [hst, hc] at h2
    rcases h2 with h | ⟨_, hcc⟩ | ⟨_, hcs⟩
    · exact absurd h sym_star_ne_col'
    · exact sym_col_inj' hcc
    · exact absurd hcs sym_col_ne_star'
  · have h2 := (hb₂.1 x hx y hy hrel).2.2
    rw [hc, hst] at h2
    rcases h2 with h | ⟨hcs, _⟩ | ⟨hcc, _⟩
    · exact absurd h sym_col_ne_star'
    · exact absurd hcs sym_col_ne_star'
    · exact sym_col_inj' hcc

/-! ### Part 3: Complete Proof of `1H` -/

private structure Canon1H {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : Prop where
  hmX : 2 * dstar + 1 ≤ mX
  hmY : 0 < mY
  xstar : X ⟨dstar, by omega⟩ = .star
  uniq : ∀ u : VSlot mX mY, pairAt X Y u = .star → u = .inl ⟨dstar, by omega⟩
  outer : ∀ u : VSlot mX mY, dstar < vslotDist2 mX mY u → pairAt X Y u = .qmark

private theorem canon1h_star_only_X {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) {i : Fin mX} (h : X i = .star) : i.val = dstar := by
  have heq := hc.uniq (.inl i) h
  cases heq
  rfl

private theorem canon1h_no_star_Y {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) (j : Fin mY) : Y j ≠ .star := by
  intro h
  have heq := hc.uniq (.inr j) h
  cases heq

private theorem canon1h_no_blocks1_Y {mX mY q dstar s : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) (c : Fin q) (hb : Blocks1 Y c s) : False := by
  rcases hb.2.2.2 with ⟨j, hj, ⟨hst, _⟩ | ⟨_, hst⟩⟩
  · exact canon1h_no_star_Y hc _ hst
  · exact canon1h_no_star_Y hc _ hst

private theorem canon1h_cross_k {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) {c : Fin q} {delta : Int} (hb : BlocksCross X Y c delta) :
    ∃ (k : Nat) (hk : k < mY),
      (dstar : Int) - delta = (k : Int) ∧ Y ⟨k, hk⟩ = .col c := by
  rcases hb.2 with ⟨x, hx, y, hy, hrel, ⟨hx_st, hy_c⟩ | ⟨hx_c, hy_st⟩⟩
  · have hxd : x = dstar := canon1h_star_only_X hc hx_st
    subst hxd
    exact ⟨y, hy, hrel, hy_c⟩
  · exact absurd hy_st (canon1h_no_star_Y hc ⟨y, hy⟩)

private theorem canon1h_cross_agree {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} {delta : Int} (hb : BlocksCross X Y c delta)
    (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY) (hrel : (x : Int) - delta = (y : Int))
    (hx_ne : x ≠ dstar) (hc_canon : Canon1H X Y dstar) :
    X ⟨x, hx⟩ = Y ⟨y, hy⟩ := by
  rcases (hb.1 x hx y hy hrel).2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd (canon1h_star_only_X hc_canon hst) hx_ne
  · exact absurd hst (canon1h_no_star_Y hc_canon ⟨y, hy⟩)

private theorem canon1h_blocks1_agree {mX mY q dstar s : Nat} {X : PWord mX q} {Y : PWord mY q}
    {c : Fin q} (hb : Blocks1 X c s) (hc_canon : Canon1H X Y dstar)
    (j : Nat) (hj : j + s < mX) (h1 : j ≠ dstar) (h2 : j + s ≠ dstar) :
    X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ := by
  rcases blocks1_pair_rel hb hj with heq | ⟨hst, _⟩ | ⟨_, hst⟩
  · exact heq
  · exact absurd (canon1h_star_only_X hc_canon hst) h1
  · exact absurd (canon1h_star_only_X hc_canon hst) h2

private theorem canon1h_three_cross_comm {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) (_hmX_le : mX ≤ 2 * dstar + 2)
    {d₁ d₂ d₃ : Int} {c₁ c₂ c₃ : Fin q}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hp : d₂ - d₁ ≤ (mX - 1 - dstar : Int))
    (hq : d₃ - d₂ ≤ (dstar : Int))
    (hb₁ : BlocksCross X Y c₁ d₁) (hb₂ : BlocksCross X Y c₂ d₂) (hb₃ : BlocksCross X Y c₃ d₃) :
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
  exact sym_col_inj' (hXdp_Y1.symm.trans (hXdp_Yp.trans (hXdq_Yp.symm.trans hXdq_Y3)))

private theorem canon1h_four_cross_absurd {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {d₁ d₂ d₃ d₄ : Int} {c₁ c₂ c₃ c₄ : Fin q}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃) (h34 : d₃ < d₄)
    (h13 : c₁ ≠ c₃) (h24 : c₂ ≠ c₄)
    (hb₁ : BlocksCross X Y c₁ d₁) (hb₂ : BlocksCross X Y c₂ d₂)
    (hb₃ : BlocksCross X Y c₃ d₃) (hb₄ : BlocksCross X Y c₄ d₄) : False := by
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
      exact congrArg Sym.toFin (h2.symm.trans h1)
    have hO_p3 : HasPeriod O g₃ := by
      intro j hj
      dsimp [O]
      have hx_ge : dstar + 1 ≤ yL + j - k₄ + dstar := by dsimp [yL]; omega
      have hx_lt : yL + j - k₄ + dstar < mX := by dsimp [yL, lenO] at *; omega
      have h1 := canon1h_cross_agree hb₄ (yL + j - k₄ + dstar) hx_lt
        (yL + j) (by omega) (by dsimp [yL]; omega) (by omega) hc
      have h2 := canon1h_cross_agree hb₃ (yL + j - k₄ + dstar) hx_lt
        (yL + (g₃ + j)) (by omega) (by dsimp [yL]; omega) (by omega) hc
      exact congrArg Sym.toFin (h2.symm.trans h1)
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
    have hO3 : O i₃ = (Sym.col c₃ : Sym q).toFin := by
      dsimp [O]
      have h1 := hstep_g3 t₃ k₃ (Nat.le_refl _) hi₃_R
      have hidx : (⟨yL + i₃.val, by omega⟩ : Fin mY) = ⟨k₃ + t₃ * g₃, by omega⟩ :=
        Fin.ext (by dsimp; exact hi₃_eq)
      rw [hidx, ← h1, hk₃_col]
    have hO1 : O i₁ = (Sym.col c₁ : Sym q).toFin := by
      dsimp [O]
      have h1 := hstep_g3 t₁ (k₃ + g₁) (by omega) hi₁_R
      have hidx : (⟨yL + i₁.val, by omega⟩ : Fin mY) = ⟨k₃ + g₁ + t₁ * g₃, by omega⟩ :=
        Fin.ext (by dsimp; exact hi₁_eq)
      rw [hidx, ← h1, hY_c1]
    have hmod_eq : i₃.val % Nat.gcd g₁ g₃ = i₁.val % Nat.gcd g₁ g₃ := by
      let g := Nat.gcd g₁ g₃
      have hdg₁ : g ∣ g₁ := Nat.gcd_dvd_left g₁ g₃
      have hdg₃ : g ∣ g₃ := Nat.gcd_dvd_right g₁ g₃
      rcases hdg₁ with ⟨a₁, ha₁⟩
      rcases hdg₃ with ⟨a₃, ha₃⟩
      have h1m : (i₃.val + (a₁ + t₁ * a₃) * g) % g = i₃.val % g :=
        Nat.add_mul_mod_self_right i₃.val (a₁ + t₁ * a₃) g
      have h2m : (i₁.val + (t₃ * a₃) * g) % g = i₁.val % g :=
        Nat.add_mul_mod_self_right i₁.val (t₃ * a₃) g
      have heq_sums : i₃.val + (a₁ + t₁ * a₃) * g = i₁.val + (t₃ * a₃) * g := by
        have h1' : (a₁ + t₁ * a₃) * g = g * a₁ + t₁ * (g * a₃) := by
          rw [Nat.add_mul, Nat.mul_comm a₁ g, Nat.mul_assoc, Nat.mul_comm a₃ g]
        have h2' : (t₃ * a₃) * g = t₃ * (g * a₃) := by
          rw [Nat.mul_assoc, Nat.mul_comm a₃ g]
        rw [h1', h2', ← ha₁, ← ha₃]
        omega
      rw [← h1m, heq_sums, h2m]
    have hO_eq := hasPeriod_eq_of_mod_eq hO_fw i₃ i₁ hmod_eq
    rw [hO3, hO1] at hO_eq
    exact h13 (sym_col_inj' (Sym.toFin_injective hO_eq)).symm

private theorem canon1h_xx_three_cross_absurd {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) (hd_pos : 1 ≤ dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    {t : Nat} {d₁ d₂ d₃ : Int} {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃) (h13 : c₁ ≠ c₃)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hb_xx : Blocks1 X c₀ t)
    (hb₁ : BlocksCross X Y c₁ d₁) (hb₂ : BlocksCross X Y c₂ d₂) (hb₃ : BlocksCross X Y c₃ d₃) :
    False := by
  have ht_pos : 0 < t := hb_xx.1
  have hmX_ge := hc.hmX
  have ht_le : t ≤ mX - 1 - dstar := by
    refine blocks1_le_sub_dstar hb_xx ?_
    intro u hu
    dsimp [slotDist]
    rw [canon1h_star_only_X hc hu]
    omega
  have hX_plus_t : X ⟨dstar + t, by omega⟩ = .col c₀ := by
    rcases blocks1_pair_rel hb_xx (j := dstar) (by omega) with heq | ⟨_, hc0⟩ | ⟨hcol, _⟩
    · have hst := hc.xstar.symm.trans heq
      have heq_idx := canon1h_star_only_X hc hst.symm
      dsimp at heq_idx
      omega
    · exact hc0
    · exact absurd (hc.xstar.symm.trans hcol) sym_star_ne_col'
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
      exact h02 (sym_col_inj' hY3t_c0.symm)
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
      exact h03 (sym_col_inj' (hY3t_c0.symm.trans (hXdq_Y3t.symm.trans (hXdq_step.symm.trans hXdq_Y3))))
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
            exact hcol)) sym_star_ne_col'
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
        exact h02 (sym_col_inj' hY1t_c0.symm)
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
        exact h01 (sym_col_inj' (hY1t_c0.symm.trans (hXdp_Y1t.symm.trans (hXdp_step.trans hXdp_Y1))))
    · have ht_eq : t = dstar + 1 := by omega
      have hmX_eq : mX = 2 * dstar + 2 := by omega
      by_cases hqt : qn = t
      · have h := canon1h_cross_agree hb₃ (dstar + t) (by omega) k₂ hk₂ (by omega) (by omega) hc
        rw [hX_plus_t, hk₂_col] at h
        exact h02 (sym_col_inj' h)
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
          exact congrArg Sym.toFin (h1.trans h2.symm)
        have hP_r : HasPeriod P rn := by
          intro j hj
          dsimp [P]
          have h1 := canon1h_blocks1_agree hb_xx hc (rn + j) (by omega) (by omega) (by omega)
          have h2 := canon1h_cross_agree hb₃ (rn + j + t) (by omega) (k₃ + rn + j + 1) (by omega)
            (by omega) (by omega) hc
          have h3 := canon1h_cross_agree hb₂ j (by omega) (k₃ + rn + j + 1) (by omega)
            (by dsimp [rn]; omega) (by omega) hc
          exact congrArg Sym.toFin (h1.trans (h2.trans h3.symm))
        have hP_fw : HasPeriod P (Nat.gcd pn rn) :=
          fine_wilf hP_p hP_r hpn_pos hr_pos (by
            have : Nat.gcd pn rn ≤ pn := Nat.le_of_dvd hpn_pos (Nat.gcd_dvd_left pn rn)
            omega)
        have hP_dp : P ⟨dstar - pn, by omega⟩ = (Sym.col c₂ : Sym q).toFin := by
          dsimp [P]
          have h := canon1h_cross_agree hb₁ (dstar - pn) (by omega) k₂ hk₂ (by omega) (by omega) hc
          rw [hk₂_col] at h
          exact congrArg Sym.toFin h
        have hP_dr : P ⟨dstar - rn, by omega⟩ = (Sym.col c₀ : Sym q).toFin := by
          dsimp [P]
          have h1 := canon1h_cross_agree hb₃ (dstar + t) (by omega) (k₃ + t) (by omega)
            (by omega) (by omega) hc
          have h2 := canon1h_cross_agree hb₂ (dstar - rn) (by omega) (k₃ + t) (by omega)
            (by dsimp [rn]; omega) (by omega) hc
          rw [hX_plus_t] at h1
          exact congrArg Sym.toFin (h2.trans h1.symm)
        have hmod_eq : (⟨dstar - pn, by omega⟩ : Fin dstar).val % Nat.gcd pn rn =
            (⟨dstar - rn, by omega⟩ : Fin dstar).val % Nat.gcd pn rn := by
          have hrn_le : rn ≤ dstar := by dsimp [rn] at hpr_le ⊢; omega
          have hpn_le' : pn ≤ dstar := by omega
          rcases Nat.gcd_dvd_left pn rn with ⟨ap, hap⟩
          rcases Nat.gcd_dvd_right pn rn with ⟨ar, har⟩
          have h1m : ((dstar - pn) + ap * Nat.gcd pn rn) % Nat.gcd pn rn = (dstar - pn) % Nat.gcd pn rn :=
            Nat.add_mul_mod_self_right _ _ _
          have h2m : ((dstar - rn) + ar * Nat.gcd pn rn) % Nat.gcd pn rn = (dstar - rn) % Nat.gcd pn rn :=
            Nat.add_mul_mod_self_right _ _ _
          have heq1 : (dstar - pn) + ap * Nat.gcd pn rn = dstar := by
            rw [Nat.mul_comm, ← hap]
            exact Nat.sub_add_cancel hpn_le'
          have heq2 : (dstar - rn) + ar * Nat.gcd pn rn = dstar := by
            rw [Nat.mul_comm, ← har]
            exact Nat.sub_add_cancel hrn_le
          dsimp
          rw [← h1m, ← h2m, heq1, heq2]
        have hP_eq := hasPeriod_eq_of_mod_eq hP_fw ⟨dstar - pn, by omega⟩ ⟨dstar - rn, by omega⟩ hmod_eq
        rw [hP_dp, hP_dr] at hP_eq
        exact h02 (sym_col_inj' (Sym.toFin_injective hP_eq)).symm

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
  rcases hc₀ with h0 | h0 | h0
  · refine atMostTwo_absurd huniq₂ huniq₃ h12 h13 h23 ?_ ?_ ?_
    · rcases hc₁ with h | h | h
      · exact absurd (huniq₁ c₀ c₁ h0 h) h01
      · exact Or.inl h
      · exact Or.inr h
    · rcases hc₂ with h | h | h
      · exact absurd (huniq₁ c₀ c₂ h0 h) h02
      · exact Or.inl h
      · exact Or.inr h
    · rcases hc₃ with h | h | h
      · exact absurd (huniq₁ c₀ c₃ h0 h) h03
      · exact Or.inl h
      · exact Or.inr h
  · refine atMostTwo_absurd huniq₁ huniq₃ h12 h13 h23 ?_ ?_ ?_
    · rcases hc₁ with h | h | h
      · exact Or.inl h
      · exact absurd (huniq₂ c₀ c₁ h0 h) h01
      · exact Or.inr h
    · rcases hc₂ with h | h | h
      · exact Or.inl h
      · exact absurd (huniq₂ c₀ c₂ h0 h) h02
      · exact Or.inr h
    · rcases hc₃ with h | h | h
      · exact Or.inl h
      · exact absurd (huniq₂ c₀ c₃ h0 h) h03
      · exact Or.inr h
  · refine atMostTwo_absurd huniq₁ huniq₂ h12 h13 h23 ?_ ?_ ?_
    · rcases hc₁ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (huniq₃ c₀ c₁ h0 h) h01
    · rcases hc₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (huniq₃ c₀ c₂ h0 h) h02
    · rcases hc₃ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (huniq₃ c₀ c₃ h0 h) h03

private theorem blocks1_unique_of_le_2d2 {m q dstar : Nat} {X : PWord m q}
    (hm : m ≤ 2 * dstar + 2)
    (hmin : ∀ u : Fin m, X u = .star → dstar ≤ slotDist m u)
    {ca cb : Fin q} (ha : ∃ s, Blocks1 X ca s) (hb : ∃ s, Blocks1 X cb s) :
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

private theorem sort4_int {q : Nat} {P : Fin q → Int → Prop}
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

private theorem canon1h_at_most_three {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hc : Canon1H X Y dstar) {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have classify : ∀ {c : Fin q}, Blocks2 X Y c →
      (∃ s, Blocks1 X c s) ∨ (∃ d : Int, BlocksCross X Y c d) := by
    intro c hb
    rcases hb with h | ⟨s, hy⟩ | h
    · exact Or.inl h
    · exact absurd hy (canon1h_no_blocks1_Y hc c)
    · exact Or.inr h
  have hminX : ∀ u : Fin mX, X u = .star → dstar ≤ slotDist mX u := by
    intro u hu
    have heq := canon1h_star_only_X hc hu
    dsimp [slotDist]
    have := hc.hmX
    omega
  by_cases hd0 : dstar = 0
  · subst hd0
    have hmX1 : 1 ≤ mX := hc.hmX
    have hmY1 : 1 ≤ mY := hc.hmY
    have hxx_len : ∀ {c : Fin q} {s : Nat}, Blocks1 X c s → s = mX - 1 := by
      intro c s ha
      rcases ha.2.2.2 with ⟨j, _, ⟨hst, _⟩ | ⟨_, hst⟩⟩
      · have hj0 : j = 0 := canon1h_star_only_X hc hst
        subst hj0
        by_cases hs_top : s = mX - 1
        · exact hs_top
        · by_cases hm3 : 3 ≤ mX
          · have hqm : X ⟨1, by omega⟩ = .qmark := hc.outer (.inl ⟨1, by omega⟩) (by
              dsimp [vslotDist2, slotDist]; omega)
            exact absurd hqm (blocks1_not_qmark_left ha (j := 1) (by omega))
          · have := ha.1; have := ha.2.1; omega
      · have hjs0 : j + s = 0 := canon1h_star_only_X hc hst
        have := ha.1; omega
    have hxx_uniq : ∀ ca cb : Fin q, (∃ s, Blocks1 X ca s) → (∃ s, Blocks1 X cb s) → ca = cb := by
      intro ca cb ⟨sa, ha⟩ ⟨sb, hb⟩
      have hsa := hxx_len ha
      have hsb := hxx_len hb
      subst hsa; subst hsb
      exact blocks1_same_shift_eq_col ha hb
    have hcr_two : ∀ {c : Fin q} {d : Int}, BlocksCross X Y c d →
        d = 0 ∨ d = -((mY - 1 : Nat) : Int) := by
      intro c d hd
      rcases canon1h_cross_k hc hd with ⟨k, hk, hk_rel, _⟩
      by_cases hk0 : k = 0
      · left; omega
      · by_cases hkend : k = mY - 1
        · right; omega
        · have hqm : Y ⟨k, hk⟩ = .qmark := hc.outer (.inr ⟨k, hk⟩) (by
            dsimp [vslotDist2, slotDist]; omega)
          exact absurd hqm (hd.1 0 (by omega) k hk hk_rel).2.1
    have hmem : ∀ {c : Fin q}, Blocks2 X Y c →
        (∃ s, Blocks1 X c s) ∨ BlocksCross X Y c 0 ∨ BlocksCross X Y c (-((mY - 1 : Nat) : Int)) := by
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
  · have hd_pos : 1 ≤ dstar := by omega
    by_cases hmX_big : 2 * dstar + 3 ≤ mX
    · have hX_qm : X ⟨dstar + 1, by omega⟩ = .qmark :=
        hc.outer (.inl ⟨dstar + 1, by omega⟩) (by dsimp [vslotDist2, slotDist]; omega)
      have hxx_len : ∀ {c : Fin q} {s : Nat}, Blocks1 X c s → s = mX - 1 - dstar := by
        intro c s ha
        have hs_le : s ≤ mX - 1 - dstar := blocks1_le_sub_dstar ha hminX
        by_cases hlt : s < mX - 1 - dstar
        · exact absurd hX_qm (blocks1_not_qmark_left ha (j := dstar + 1) (by omega))
        · omega
      have hxx_uniq : ∀ ca cb, (∃ s, Blocks1 X ca s) → (∃ s, Blocks1 X cb s) → ca = cb := by
        intro ca cb ⟨sa, ha⟩ ⟨sb, hb⟩
        have hsa := hxx_len ha
        have hsb := hxx_len hb
        subst hsa; subst hsb
        exact blocks1_same_shift_eq_col ha hb
      have hcr_one : ∀ {c : Fin q} {d : Int}, BlocksCross X Y c d →
          d = (dstar : Int) - ((mY - 1 : Nat) : Int) := by
        intro c d hd
        have hmY1 : 1 ≤ mY := hc.hmY
        rcases canon1h_cross_k hc hd with ⟨k, hk, hk_rel, _⟩
        by_cases hkend : k = mY - 1
        · omega
        · exact absurd hX_qm (hd.1 (dstar + 1) (by omega) (k + 1) (by omega) (by omega)).1
      have hmem : ∀ {c : Fin q}, Blocks2 X Y c →
          (∃ s, Blocks1 X c s) ∨ BlocksCross X Y c ((dstar : Int) - ((mY - 1 : Nat) : Int)) ∨ False := by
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
      have hxx_uniq : ∀ ca cb, (∃ s, Blocks1 X ca s) → (∃ s, Blocks1 X cb s) → ca = cb :=
        fun _ _ ha hb => blocks1_unique_of_le_2d2 hmX_le hminX ha hb
      by_cases hmY_big : 2 * dstar + 3 ≤ mY
      · have hcr_two : ∀ {c : Fin q} {d : Int}, BlocksCross X Y c d →
            d = (dstar : Int) ∨ d = (dstar : Int) - ((mY - 1 : Nat) : Int) := by
          intro c d hd
          have hmX_ge := hc.hmX
          rcases canon1h_cross_k hc hd with ⟨k, hk, hk_rel, _⟩
          by_cases hk0 : k = 0
          · left; omega
          · by_cases hkend : k = mY - 1
            · right; omega
            · by_cases hk_low : k ≤ dstar
              · have hqm : Y ⟨dstar + 1, by omega⟩ = .qmark :=
                  hc.outer (.inr ⟨dstar + 1, by omega⟩) (by dsimp [vslotDist2, slotDist]; omega)
                have hbad := (hd.1 (dstar + (dstar + 1 - k)) (by omega) (dstar + 1) (by omega) (by omega)).2.1
                exact absurd hqm hbad
              · by_cases hk_mid : k ≤ mY - 2 - dstar
                · have hqm : Y ⟨k, hk⟩ = .qmark :=
                    hc.outer (.inr ⟨k, hk⟩) (by dsimp [vslotDist2, slotDist]; omega)
                  exact absurd hqm (hd.1 dstar (by omega) k hk hk_rel).2.1
                · let y := mY - 2 - dstar
                  have hy_lt : y < mY := by dsimp [y]; omega
                  have hqm : Y ⟨y, hy_lt⟩ = .qmark :=
                    hc.outer (.inr ⟨y, hy_lt⟩) (by dsimp [vslotDist2, slotDist, y]; omega)
                  have hbad := (hd.1 (dstar - (k - y)) (by dsimp [y]; omega) y hy_lt
                    (by dsimp [y]; omega)).2.1
                  exact absurd hqm hbad
        have hmem : ∀ {c : Fin q}, Blocks2 X Y c →
            (∃ s, Blocks1 X c s) ∨ BlocksCross X Y c (dstar : Int) ∨
              BlocksCross X Y c ((dstar : Int) - ((mY - 1 : Nat) : Int)) := by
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
            {t : Nat}, Blocks1 X ca t →
            (∃ d, BlocksCross X Y b₁ d) → (∃ d, BlocksCross X Y b₂ d) →
            (∃ d, BlocksCross X Y b₃ d) → False := by
          intro ca b₁ b₂ b₃ h12' h13' h23' ha1 ha2 ha3 t hbt
            ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ⟨d₃, hd₃⟩
          have hd12 : d₁ ≠ d₂ := fun heq => h12' (blocksCross_same_eq_col hd₁ (heq ▸ hd₂))
          have hd13 : d₁ ≠ d₃ := fun heq => h13' (blocksCross_same_eq_col hd₁ (heq ▸ hd₃))
          have hd23 : d₂ ≠ d₃ := fun heq => h23' (blocksCross_same_eq_col hd₂ (heq ▸ hd₃))
          let P' : Fin q → Int → Prop := fun c d => BlocksCross X Y c d ∧ ca ≠ c
          rcases sort3_int (P := P') h12' h13' h23' hd12 hd13 hd23
            ⟨hd₁, ha1⟩ ⟨hd₂, ha2⟩ ⟨hd₃, ha3⟩ with
            ⟨e₁, e₂, e₃, s₁, s₂, s₃, hs12, hs23, _, he13, _,
              ⟨hbe1, hcae1⟩, ⟨hbe2, hcae2⟩, ⟨hbe3, hcae3⟩⟩
          exact canon1h_xx_three_cross_absurd hc hd_pos hmX_le hmY_le
            hcae1 hcae2 hcae3 he13 hs12 hs23 hbt hbe1 hbe2 hbe3
        have cross_four :
            (∃ d, BlocksCross X Y c₀ d) → (∃ d, BlocksCross X Y c₁ d) →
            (∃ d, BlocksCross X Y c₂ d) → (∃ d, BlocksCross X Y c₃ d) → False := by
          intro ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ⟨d₃, hd₃⟩
          have hd01 : d₀ ≠ d₁ := fun heq => h01 (blocksCross_same_eq_col hd₀ (heq ▸ hd₁))
          have hd02 : d₀ ≠ d₂ := fun heq => h02 (blocksCross_same_eq_col hd₀ (heq ▸ hd₂))
          have hd03 : d₀ ≠ d₃ := fun heq => h03 (blocksCross_same_eq_col hd₀ (heq ▸ hd₃))
          have hd12 : d₁ ≠ d₂ := fun heq => h12 (blocksCross_same_eq_col hd₁ (heq ▸ hd₂))
          have hd13 : d₁ ≠ d₃ := fun heq => h13 (blocksCross_same_eq_col hd₁ (heq ▸ hd₃))
          have hd23 : d₂ ≠ d₃ := fun heq => h23 (blocksCross_same_eq_col hd₂ (heq ▸ hd₃))
          rcases sort4_int (P := BlocksCross X Y)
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

private theorem one_word_star_in_X_1h {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (i0 : Fin mX)
    (huniq : ∀ u : VSlot mX mY, pairAt X Y u = .star → u = .inl i0)
    (houter : ∀ u : VSlot mX mY, dstar < vslotDist2 mX mY u → pairAt X Y u = .qmark)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hd_eq : slotDist mX i0 = dstar := by
    rcases hmin.1 with ⟨v, hvst, hvd⟩
    have hv : v = .inl i0 := huniq v hvst
    subst hv
    exact hvd
  have hx_st : X i0 = .star := by
    by_cases he : ∃ v : VSlot mX mY, pairAt X Y v = .star ∧ vslotDist2 mX mY v = dstar
    · rcases he with ⟨v, hvst, _⟩
      have hv : v = .inl i0 := huniq v hvst
      subst hv
      exact hvst
    · exact absurd hmin.1 he
  have hmX_ge : 2 * dstar + 1 ≤ mX := by
    dsimp [slotDist] at hd_eq
    omega
  by_cases hmY0 : mY = 0
  · subst hmY0
    let Y' : PWord 1 q := fun _ => .qmark
    have liftB : ∀ {c : Fin q}, Blocks2 X Y c → Blocks2 X Y' c := by
      intro c hb
      rcases hb with h | ⟨s, hy⟩ | ⟨d, hc⟩
      · exact Or.inl h
      · have := hy.1; have := hy.2.1; omega
      · rcases hc.2 with ⟨_, _, y, hy, _⟩
        omega
    have hc' : Canon1H X.reverse Y' dstar ∨ Canon1H X Y' dstar := by
      by_cases hi : i0.val = dstar
      · refine Or.inr ⟨hmX_ge, by omega, ?_, ?_, ?_⟩
        · have hi_eq : (⟨dstar, by omega⟩ : Fin mX) = i0 := Fin.ext hi.symm
          rw [hi_eq]; exact hx_st
        · intro u hu
          cases u with
          | inl i =>
            have : (Sum.inl i : VSlot mX 0) = .inl i0 := huniq (.inl i) hu
            cases this
            exact congrArg Sum.inl (Fin.ext hi)
          | inr j => cases hu
        · intro u hu
          cases u with
          | inl i => exact houter (.inl i) hu
          | inr j => rfl
      · have hi0_lt := i0.isLt
        have hi_rev : mX - 1 - i0.val = dstar := by
          dsimp [slotDist] at hd_eq
          omega
        refine Or.inl ⟨hmX_ge, by omega, ?_, ?_, ?_⟩
        · dsimp [PWord.reverse]
          have hi_eq : (⟨mX - 1 - dstar, by omega⟩ : Fin mX) = i0 := Fin.ext (by dsimp; omega)
          rw [hi_eq]; exact hx_st
        · intro u hu
          cases u with
          | inl i =>
            have heq := huniq (.inl ⟨mX - 1 - i.val, by omega⟩) hu
            have hval : mX - 1 - i.val = i0.val := congrArg Fin.val (Sum.inl.inj heq)
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          | inr j => cases hu
        · intro u hu
          cases u with
          | inl i =>
            have hsd : dstar < vslotDist2 mX 0 (.inl ⟨mX - 1 - i.val, by omega⟩) := by
              dsimp [vslotDist2, slotDist] at hu ⊢
              omega
            exact houter (.inl ⟨mX - 1 - i.val, by omega⟩) hsd
          | inr j => rfl
    rcases hc' with hrev | hfwd
    · exact canon1h_at_most_three hrev h01 h02 h03 h12 h13 h23
        (blocks2_reverse (liftB hb0)) (blocks2_reverse (liftB hb1))
        (blocks2_reverse (liftB hb2)) (blocks2_reverse (liftB hb3))
    · exact canon1h_at_most_three hfwd h01 h02 h03 h12 h13 h23
        (liftB hb0) (liftB hb1) (liftB hb2) (liftB hb3)
  · have hmY_pos : 0 < mY := by omega
    by_cases hi : i0.val = dstar
    · have hc : Canon1H X Y dstar := by
        refine ⟨hmX_ge, hmY_pos, ?_, ?_, houter⟩
        · have hi_eq : (⟨dstar, by omega⟩ : Fin mX) = i0 := Fin.ext hi.symm
          rw [hi_eq]; exact hx_st
        · intro u hu
          have := huniq u hu
          subst this
          exact congrArg Sum.inl (Fin.ext hi)
      exact canon1h_at_most_three hc h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    · have hi0_lt := i0.isLt
      have hi_rev : mX - 1 - i0.val = dstar := by
        dsimp [slotDist] at hd_eq
        omega
      have hc : Canon1H X.reverse Y.reverse dstar := by
        refine ⟨hmX_ge, hmY_pos, ?_, ?_, ?_⟩
        · dsimp [PWord.reverse]
          have hi_eq : (⟨mX - 1 - dstar, by omega⟩ : Fin mX) = i0 := Fin.ext (by dsimp; omega)
          rw [hi_eq]; exact hx_st
        · intro u hu
          cases u with
          | inl i =>
            have heq := huniq (.inl ⟨mX - 1 - i.val, by omega⟩) hu
            have hval : mX - 1 - i.val = i0.val := congrArg Fin.val (Sum.inl.inj heq)
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          | inr j =>
            have heq := huniq (.inr ⟨mY - 1 - j.val, by omega⟩) hu
            cases heq
        · intro u hu
          cases u with
          | inl i =>
            have hsd : dstar < vslotDist2 mX mY (.inl ⟨mX - 1 - i.val, by omega⟩) := by
              dsimp [vslotDist2, slotDist] at hu ⊢
              omega
            exact houter (.inl ⟨mX - 1 - i.val, by omega⟩) hsd
          | inr j =>
            have hsd : dstar < vslotDist2 mX mY (.inr ⟨mY - 1 - j.val, by omega⟩) := by
              dsimp [vslotDist2, slotDist] at hu ⊢
              omega
            exact houter (.inr ⟨mY - 1 - j.val, by omega⟩) hsd
      exact canon1h_at_most_three hc h01 h02 h03 h12 h13 h23
        (blocks2_reverse hb0) (blocks2_reverse hb1)
        (blocks2_reverse hb2) (blocks2_reverse hb3)

/-- **Two-Word `1H` Theorem**:
    If `W = (X, Y)` has a unique `*` at minimum boundary distance `d*` and every slot with
    `vslotDist2 > d*` is `?`, then at most `3` distinct colours admit blocking shifts. -/
theorem two_word_1h_at_most_three {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) (u0 : VSlot mX mY)
    (huniq : ∀ u : VSlot mX mY, pairAt X Y u = .star → u = u0)
    (houter : ∀ u : VSlot mX mY, dstar < vslotDist2 mX mY u → pairAt X Y u = .qmark)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  cases u0 with
  | inl i0 =>
    exact one_word_star_in_X_1h hmin i0 huniq houter h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
  | inr j0 =>
    have swapSlot : VSlot mY mX → VSlot mX mY
      | .inl j => .inr j
      | .inr i => .inl i
    have hmin_sw : HasMinStarDist2 Y X dstar := by
      constructor
      · rcases hmin.1 with ⟨v, hvst, hvd⟩
        cases v with
        | inl i => exact ⟨.inr i, hvst, hvd⟩
        | inr j => exact ⟨.inl j, hvst, hvd⟩
      · intro v hv
        cases v with
        | inl j => exact hmin.2 (.inr j) hv
        | inr i => exact hmin.2 (.inl i) hv
    refine one_word_star_in_X_1h hmin_sw j0 ?_ ?_ h01 h02 h03 h12 h13 h23
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)
    · intro u hu
      cases u with
      | inl j =>
        have heq := huniq (.inr j) hu
        cases heq
        rfl
      | inr i =>
        have heq := huniq (.inl i) hu
        cases heq
    · intro u hu
      cases u with
      | inl j => exact houter (.inr j) hu
      | inr i => exact houter (.inl i) hu

/-! ### Part 4: Complete Proof of `C_center` -/

private theorem fullMatchEdge_symm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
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

private theorem ccenter_no_two_stars_X {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hd_pos : 1 ≤ dstar)
    (hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i)
    (hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    (i₁ i₂ : Fin mX) (hne : i₁ ≠ i₂)
    (hst₁ : X i₁ = .star) (hst₂ : X i₂ = .star) : False := by
  have hi_bounds : ∀ {i : Fin mX}, X i = .star → i.val = dstar ∨ i.val = dstar + 1 := by
    intro i hi
    have hsd := hminX i hi
    dsimp [slotDist] at hsd
    omega
  have hj_bounds : ∀ {j : Fin mY}, Y j = .star → j.val = dstar ∨ j.val = dstar + 1 := by
    intro j hj
    have hsd := hminY j hj
    dsimp [slotDist] at hsd
    omega
  have hx_len : 2 * dstar + 2 ≤ mX := by
    have := hminX i₁ hst₁
    have := hminX i₂ hst₂
    dsimp [slotDist] at *
    rcases hi_bounds hst₁ with h1 | h1 <;> rcases hi_bounds hst₂ with h2 | h2
    · exact absurd (Fin.ext (by omega)) hne
    · omega
    · omega
    · exact absurd (Fin.ext (by omega)) hne
  have hx_d : X ⟨dstar, by omega⟩ = .star := by
    rcases hi_bounds hst₁ with h1 | h1 <;> rcases hi_bounds hst₂ with h2 | h2
    · have : (⟨dstar, by omega⟩ : Fin mX) = i₁ := Fin.ext (by dsimp; omega)
      rw [this]; exact hst₁
    · have : (⟨dstar, by omega⟩ : Fin mX) = i₁ := Fin.ext (by dsimp; omega)
      rw [this]; exact hst₁
    · have : (⟨dstar, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
      rw [this]; exact hst₂
    · exact absurd (Fin.ext (by omega)) hne
  have hx_d1 : X ⟨dstar + 1, by omega⟩ = .star := by
    rcases hi_bounds hst₁ with h1 | h1 <;> rcases hi_bounds hst₂ with h2 | h2
    · exact absurd (Fin.ext (by omega)) hne
    · have : (⟨dstar + 1, by omega⟩ : Fin mX) = i₂ := Fin.ext (by dsimp; omega)
      rw [this]; exact hst₂
    · have : (⟨dstar + 1, by omega⟩ : Fin mX) = i₁ := Fin.ext (by dsimp; omega)
      rw [this]; exact hst₁
    · exact absurd (Fin.ext (by omega)) hne
  have hno_fm1_X : ¬ FullMatch1 X 1 := by
    intro hfm
    have h := hfm (dstar - 1) (by omega)
    have hidx : (⟨(dstar - 1) + 1, by omega⟩ : Fin mX) = ⟨dstar, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hx_d] at h
    have hbad := hminX ⟨dstar - 1, by omega⟩ h
    dsimp [slotDist] at hbad
    omega
  have hno_fm1_Y : ∀ {j₁ j₂ : Fin mY}, Y j₁ = .star → Y j₂ = .star → j₁ ≠ j₂ →
      ¬ FullMatchEdge X Y (.inr j₁) (.inr j₂) := by
    intro j₁ j₂ hy₁ hy₂ hjne hedge
    rcases hedge with ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
        ⟨ja, jb, p, hp0, hfm, hj_eq, hpair⟩ |
        ⟨_, _, _, _, _, ⟨h, _⟩ | ⟨_, h⟩⟩
    · cases h
    · cases h
    · have hjb₁ : j₁.val = dstar ∨ j₁.val = dstar + 1 := hj_bounds hy₁
      have hjb₂ : j₂.val = dstar ∨ j₂.val = dstar + 1 := hj_bounds hy₂
      have hp1 : p = 1 := by
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · cases ha; cases hb; omega
        · cases ha; cases hb; omega
      subst hp1
      rcases hj_bounds hy₁ with h1 | h1
      · have h2 := hfm (dstar - 1) (by omega)
        have ha : (⟨dstar - 1 + 1, by omega⟩ : Fin mY) = j₁ := Fin.ext (by dsimp; omega)
        rw [ha, hy₁] at h2
        have hbad := hminY ⟨dstar - 1, by omega⟩ h2
        dsimp [slotDist] at hbad
        omega
      · have hy_len : 2 * dstar + 2 ≤ mY := by
          have := hminY j₁ hy₁
          dsimp [slotDist] at this
          omega
        have h2 := hfm (dstar + 1) (by omega)
        have ha : (⟨dstar + 1, by omega⟩ : Fin mY) = j₁ := Fin.ext (by dsimp; omega)
        rw [ha, hy₁] at h2
        have hbad := hminY ⟨dstar + 2, by omega⟩ h2.symm
        dsimp [slotDist] at hbad
        omega
    · cases h
    · cases h
  have hno_XX_adj : ¬ FullMatchEdge X Y (.inl ⟨dstar, by omega⟩) (.inl ⟨dstar + 1, by omega⟩) := by
    intro hedge
    rcases hedge with ⟨ia, ib, p, hp0, hfm, hi_eq, hpair⟩ |
        ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
        ⟨_, _, _, _, _, ⟨_, h⟩ | ⟨h, _⟩⟩
    · have hp1 : p = 1 := by
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · cases ha; cases hb; dsimp at hi_eq; omega
        · cases ha; cases hb; dsimp at hi_eq; omega
      subst hp1
      exact hno_fm1_X hfm
    · cases h
    · cases h
    · cases h
    · cases h
  have hno_common_Y : ∀ {j : Fin mY}, Y j = .star →
      FullMatchEdge X Y (.inl ⟨dstar, by omega⟩) (.inr j) →
      FullMatchEdge X Y (.inl ⟨dstar + 1, by omega⟩) (.inr j) → False := by
    intro j hy he1 he2
    rcases he2 with ⟨_, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
        ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
        ⟨ia, ja, delta, hfc, hrel, hpair⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · have hi_eq : ia.val = dstar + 1 ∧ ja = j := by
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · cases ha; cases hb; exact ⟨rfl, rfl⟩
        · cases ha
      rcases hi_eq with ⟨hia, rfl⟩
      rcases hj_bounds hy with hjd | hjd1
      · have hrel_step : ((dstar : Nat) : Int) - delta = ((dstar - 1 : Nat) : Int) := by omega
        have heq := hfc.2 dstar (by omega) (dstar - 1) (by omega) hrel_step
        rw [hx_d] at heq
        have hbad := hminY ⟨dstar - 1, by omega⟩ heq.symm
        dsimp [slotDist] at hbad
        omega
      · have hmY_eq : mY = 2 * dstar + 2 := by
          have := hminY ja hy
          dsimp [slotDist] at this
          omega
        have hmX_eq : mX = 2 * dstar + 2 := by omega
        exact hfc.1 (hmX_eq.trans hmY_eq.symm) (by omega)
  let A : VSlot mX mY → Prop := fun w =>
    w = .inl ⟨dstar, by omega⟩ ∨
      (∃ j : Fin mY, w = .inr j ∧ pairAt X Y (.inr j) = .star ∧
        FullMatchEdge X Y (.inl ⟨dstar, by omega⟩) (.inr j))
  have hA : ∀ w : VSlot mX mY, StarConn X Y (.inl ⟨dstar, by omega⟩) w → A w := by
    intro w hconn
    induction hconn with
    | refl _ => exact Or.inl rfl
    | @step _ w' _ hedge hw ih =>
      rcases ih with rfl | ⟨j, rfl, hj_st, hj_edge⟩
      · cases w' with
        | inl iw =>
          have hwx : X iw = .star := hw
          rcases hi_bounds hwx with hwd | hwd1
          · exact Or.inl (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
          · exact absurd (by
              have : (⟨dstar + 1, by omega⟩ : Fin mX) = iw := Fin.ext (by dsimp; omega)
              rw [this]
              exact hedge) hno_XX_adj
        | inr jw =>
          exact Or.inr ⟨jw, rfl, hw, hedge⟩
      · cases w' with
        | inl iw =>
          have hwx : X iw = .star := hw
          rcases hi_bounds hwx with hwd | hwd1
          · exact Or.inl (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
          · have he2 : FullMatchEdge X Y (.inl ⟨dstar + 1, by omega⟩) (.inr j) := by
              have : (⟨dstar + 1, by omega⟩ : Fin mX) = iw := Fin.ext (by dsimp; omega)
              rw [this]
              exact fullMatchEdge_symm hedge
            exact absurd he2 (hno_common_Y hj_st hj_edge)
        | inr jw =>
          have hwy : Y jw = .star := hw
          by_cases hjj : j = jw
          · subst hjj
            exact Or.inr ⟨j, rfl, hwy, hj_edge⟩
          · exact absurd hedge (hno_fm1_Y hj_st hwy hjj)
  rcases hA (.inl ⟨dstar + 1, by omega⟩) (hsconn (.inl ⟨dstar, by omega⟩) (.inl ⟨dstar + 1, by omega⟩) hx_d hx_d1) with
    heq | ⟨_, heq, _⟩
  · cases heq
  · cases heq

private theorem ccenter_delta_zero {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i)
    (hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j)
    (hmY_ge : 2 * dstar + 1 ≤ mY) (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hmYX : mY < mX) (hfc : FullMatchCross X Y 0)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (_h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (_h13 : c₁ ≠ c₃) (_h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (_hb3 : Blocks2 X Y c₃) : False := by
  have hagree : ∀ (k : Nat) (hk : k < mY), X ⟨k, by omega⟩ = Y ⟨k, hk⟩ := by
    intro k hk
    exact hfc.2 k (by omega) k hk (by omega)
  have hcr_to_self : ∀ {c : Fin q} {d : Int}, BlocksCross X Y c d →
      (∃ s, Blocks1 X c s) ∨ (∃ s, Blocks1 Y c s) := by
    intro c d hbc
    rcases hbc.2 with ⟨xw, hxw, yw, hyw, hrelw, hw⟩
    by_cases hd0 : d = 0
    · subst hd0
      have heq := hagree yw hyw
      have hidx : (⟨yw, by omega⟩ : Fin mX) = ⟨xw, hxw⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at heq
      rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · rw [heq] at hst; exact absurd (hst.symm.trans hcol) sym_star_ne_col'
      · rw [heq] at hcol; exact absurd (hcol.symm.trans hst) sym_col_ne_star'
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
  have hmem : ∀ {c : Fin q}, Blocks2 X Y c → (∃ s, Blocks1 X c s) ∨ (∃ s, Blocks1 Y c s) := by
    intro c hb
    rcases hb with h | h | ⟨d, hd⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact hcr_to_self hd
  exact atMostTwo_absurd
    (fun _ _ ha hb => blocks1_unique_of_le_2d2 hmX_le hminX ha hb)
    (fun _ _ ha hb => blocks1_unique_of_le_2d2 hmY_le hminY ha hb)
    h01 h02 h12 (hmem hb0) (hmem hb1) (hmem hb2)

private theorem ccenter_delta_one {mY q dstar : Nat} {X : PWord (2 * dstar + 2) q} {Y : PWord mY q}
    (hd_pos : 1 ≤ dstar)
    (hmY_ge : 2 * dstar + 1 ≤ mY) (hmY_le : mY ≤ 2 * dstar + 2)
    (hminX : ∀ i : Fin (2 * dstar + 2), X i = .star → dstar ≤ slotDist (2 * dstar + 2) i)
    (hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j)
    (hx_st : X ⟨dstar + 1, by omega⟩ = .star) (hy_st : Y ⟨dstar, by omega⟩ = .star)
    (hx_uniq : ∀ i : Fin (2 * dstar + 2), X i = .star → i.val = dstar + 1)
    (hy_uniq : ∀ j : Fin mY, Y j = .star → j.val = dstar)
    (hfc : FullMatchCross X Y 1)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hagree : ∀ (k : Nat) (hk : k < 2 * dstar + 1),
      X ⟨k + 1, by omega⟩ = Y ⟨k, by omega⟩ := by
    intro k hk
    exact hfc.2 (k + 1) (by omega) k (by omega) (by omega)
  by_cases hmY_eq : mY = 2 * dstar + 1
  · subst hmY_eq
    have hcr_to_self : ∀ {c : Fin q} {d : Int}, BlocksCross X Y c d →
        (∃ s, Blocks1 X c s) ∨ (∃ s, Blocks1 Y c s) := by
      intro c d hbc
      rcases hbc.2 with ⟨xw, hxw, yw, hyw, hrelw, hw⟩
      by_cases hd1 : d = 1
      · subst hd1
        have heq := hagree yw hyw
        have hidx : (⟨yw + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at heq
        rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · rw [heq] at hst; exact absurd (hst.symm.trans hcol) sym_star_ne_col'
        · rw [heq] at hcol; exact absurd (hcol.symm.trans hst) sym_col_ne_star'
      · by_cases hd_gt : 2 ≤ d
        · right
          let s := (d - 1).toNat
          refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
          · intro j hj
            have hrel_j := hbc.1 (j + s + 1) (by dsimp [s] at hj ⊢; omega) j (by omega)
              (by dsimp [s]; omega)
            rw [hagree (j + s) (by dsimp [s] at hj ⊢; omega)] at hrel_j
            rcases hrel_j with ⟨hnq1, hnq2, hpair⟩
            refine ⟨hnq2, hnq1, ?_⟩
            rcases hpair with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
            · exact Or.inl heq.symm
            · exact Or.inr (Or.inr ⟨hcol, hst⟩)
            · exact Or.inr (Or.inl ⟨hst, hcol⟩)
          · refine ⟨yw, by dsimp [s]; omega, ?_⟩
            have heq := hagree (yw + s) (by dsimp [s]; omega)
            have hidx : (⟨yw + s + 1, by dsimp [s]; omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rw [hidx] at heq
            rw [← heq]
            rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
            · exact Or.inr ⟨hcol, hst⟩
            · exact Or.inl ⟨hst, hcol⟩
        · left
          let s := (1 - d).toNat
          refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
          · intro j hj
            have hrel_j := hbc.1 j (by omega) (j + s - 1) (by dsimp [s] at hj ⊢; omega)
              (by dsimp [s]; omega)
            have heq := hagree (j + s - 1) (by dsimp [s] at hj ⊢; omega)
            have hidx : (⟨(j + s - 1) + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp [s]; omega)
            rw [hidx] at heq
            rw [← heq] at hrel_j
            exact hrel_j
          · refine ⟨xw, by dsimp [s]; omega, ?_⟩
            have hY_eq : Y ⟨yw, hyw⟩ = X ⟨xw + s, by dsimp [s]; omega⟩ := by
              rw [← hagree yw hyw]
              exact congrArg X (Fin.ext (by dsimp [s]; omega))
            rw [← hY_eq]
            exact hw
    have hmem : ∀ {c : Fin q}, Blocks2 X Y c → (∃ s, Blocks1 X c s) ∨ (∃ s, Blocks1 Y c s) := by
      intro c hb
      rcases hb with h | h | ⟨d, hd⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact hcr_to_self hd
    exact atMostTwo_absurd
      (fun _ _ ha hb => blocks1_unique_of_le_2d2 (by omega) hminX ha hb)
      (fun _ _ ha hb => blocks1_unique_of_le_2d2 (by omega) hminY ha hb)
      h01 h02 h12 (hmem hb0) (hmem hb1) (hmem hb2)
  · have hmY_2 : mY = 2 * dstar + 2 := by omega
    subst hmY_2
    let U : PWord (2 * dstar + 1) q := fun k => Y ⟨k.val, by omega⟩
    have hU_eq_X : ∀ (k : Nat) (hk : k < 2 * dstar + 1),
        U ⟨k, hk⟩ = X ⟨k + 1, by omega⟩ := fun k hk => (hagree k hk).symm
    have hU_min : ∀ k : Fin (2 * dstar + 1), U k = .star → dstar ≤ slotDist (2 * dstar + 1) k := by
      intro k hk
      have heq := hy_uniq ⟨k.val, by omega⟩ hk
      dsimp at heq
      dsimp [slotDist]
      omega
    let P_U : Fin q → Prop := fun c => ∃ s, Blocks1 U c s
    let P_a : Fin q → Prop := fun c => X ⟨0, by omega⟩ = .col c
    let P_b : Fin q → Prop := fun c => Y ⟨2 * dstar + 1, by omega⟩ = .col c
    have uniqU : ∀ a b, P_U a → P_U b → a = b :=
      fun _ _ ha hb => blocks1_unique_of_le_2d2 (by omega) hU_min ha hb
    have uniqA : ∀ a b, P_a a → P_a b → a = b := fun _ _ ha hb => sym_col_inj' (ha.symm.trans hb)
    have uniqB : ∀ a b, P_b a → P_b b → a = b := fun _ _ ha hb => sym_col_inj' (ha.symm.trans hb)
    have hmem : ∀ {c : Fin q}, Blocks2 X Y c → P_U c ∨ P_a c ∨ P_b c := by
      intro c hb
      rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨d, hbc⟩
      · have hs_le : s ≤ dstar + 1 := by
          have := blocks1_le_sub_dstar hbx hminX
          omega
        by_cases hs_top : s = dstar + 1
        · subst hs_top
          rcases blocks1_pair_rel hbx (j := 0) (by omega) with heq | ⟨hst, _⟩ | ⟨hcol, _⟩
          · have hidx : (⟨0 + (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)) = ⟨dstar + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hx_st] at heq
            have : (⟨0, by omega⟩ : Fin (2 * dstar + 2)).val = dstar + 1 := hx_uniq _ heq
            dsimp at this
            omega
          · have : (⟨0, by omega⟩ : Fin (2 * dstar + 2)).val = dstar + 1 := hx_uniq _ hst
            dsimp at this
            omega
          · exact Or.inr (Or.inl hcol)
        · left
          refine ⟨s, hbx.1, by omega, ?_, ?_⟩
          · intro k hk
            rw [hU_eq_X k (by omega), hU_eq_X (k + s) hk]
            have hk_s : (⟨k + s + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨k + 1 + s, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hk_s]
            exact hbx.2.2.1 (k + 1) (by omega)
          · rcases hbx.2.2.2 with ⟨j, hj, hw⟩
            have hj_ge : 1 ≤ j := by
              rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
              · have := hx_uniq _ hst
                dsimp at this
                omega
              · have := hx_uniq _ hst
                dsimp at this
                omega
            refine ⟨j - 1, by omega, ?_⟩
            rw [hU_eq_X (j - 1) (by omega), hU_eq_X (j - 1 + s) (by omega)]
            have ha : (⟨(j - 1) + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hb_idx : (⟨(j - 1 + s) + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨j + s, hj⟩ :=
              Fin.ext (by dsimp; omega)
            rw [ha, hb_idx]
            exact hw
      · have hs_le : s ≤ dstar + 1 := by
          have := blocks1_le_sub_dstar hby hminY
          omega
        by_cases hs_top : s = dstar + 1
        · subst hs_top
          rcases blocks1_pair_rel hby (j := dstar) (by omega) with heq | ⟨_, hcol⟩ | ⟨_, hst⟩
          · rw [hy_st] at heq
            have : (⟨dstar + (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)).val = dstar :=
              hy_uniq _ heq.symm
            dsimp at this
            omega
          · exact Or.inr (Or.inr (by
              dsimp [P_b]
              have hidx : (⟨2 * dstar + 1, by omega⟩ : Fin (2 * dstar + 2)) =
                  ⟨dstar + (dstar + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx]; exact hcol))
          · have : (⟨dstar + (dstar + 1), by omega⟩ : Fin (2 * dstar + 2)).val = dstar :=
              hy_uniq _ hst
            dsimp at this
            omega
        · left
          refine ⟨s, hby.1, by omega, ?_, ?_⟩
          · intro k hk
            exact hby.2.2.1 k (by omega)
          · rcases hby.2.2.2 with ⟨j, hj, hw⟩
            have hjs_lt : j + s < 2 * dstar + 1 := by
              rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
              · have := hy_uniq _ hst
                dsimp at this
                omega
              · have := hy_uniq _ hst
                dsimp at this
                omega
            exact ⟨j, hjs_lt, hw⟩
      · rcases hbc.2 with ⟨xw, hxw, yw, hyw, hrelw, hw⟩
        have hbounds : -(dstar : Int) ≤ d ∧ d ≤ (dstar : Int) + 1 := by
          rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
          · have hxd := hx_uniq _ hst; dsimp at hxd; omega
          · have hyd := hy_uniq _ hst; dsimp at hyd; omega
        by_cases hd1 : d = 1
        · subst hd1
          have heq := hagree yw (by
            rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
            · have := hx_uniq _ hst; dsimp at this; omega
            · have := hy_uniq _ hst; dsimp at this; omega)
          have hidx : (⟨yw + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at heq
          rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · rw [heq] at hst; exact absurd (hst.symm.trans hcol) sym_star_ne_col'
          · rw [heq] at hcol; exact absurd (hcol.symm.trans hst) sym_col_ne_star'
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
            · have hxd : xw = dstar + 1 := hx_uniq _ hst
              have hyd : yw = dstar + 1 := by omega
              have hY_d1 : Y ⟨dstar + 1, by omega⟩ = .col c := by
                have hidx : (⟨yw, hyw⟩ : Fin (2 * dstar + 2)) = ⟨dstar + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [← hidx]; exact hcol
              have hwalk_right : ∀ (t : Nat) (ht : t ≤ dstar),
                  Y ⟨dstar + 1 + t, by omega⟩ = .col c := by
                intro t
                induction t with
                | zero =>
                  intro _
                  simpa using hY_d1
                | succ t ih =>
                  intro ht
                  have hprev := ih (by omega)
                  have heq1 := hagree (dstar + 1 + t) (by omega)
                  have heq2 := hxy0 (dstar + 1 + t + 1) (by omega) (by omega) (by omega)
                  have hidx : (⟨dstar + 1 + (t + 1), by omega⟩ : Fin (2 * dstar + 2)) =
                      ⟨dstar + 1 + t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx, ← heq2, heq1]
                  exact hprev
              exact Or.inr (Or.inr (by
                have := hwalk_right dstar (Nat.le_refl _)
                have hidx : (⟨dstar + 1 + dstar, by omega⟩ : Fin (2 * dstar + 2)) =
                    ⟨2 * dstar + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx] at this
                exact this))
            · have hyd : yw = dstar := hy_uniq _ hst
              have hxd : xw = dstar := by omega
              have hX_d : X ⟨dstar, by omega⟩ = .col c := by
                have hidx : (⟨xw, hxw⟩ : Fin (2 * dstar + 2)) = ⟨dstar, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [← hidx]; exact hcol
              have hwalk_left : ∀ (t : Nat) (ht : t ≤ dstar),
                  X ⟨dstar - t, by omega⟩ = .col c := by
                intro t
                induction t with
                | zero =>
                  intro _
                  simpa using hX_d
                | succ t ih =>
                  intro ht
                  have hprev := ih (by omega)
                  have heq1 := hagree (dstar - (t + 1)) (by omega)
                  have hidx1 : (⟨dstar - (t + 1) + 1, by omega⟩ : Fin (2 * dstar + 2)) =
                      ⟨dstar - t, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx1] at heq1
                  have heq2 := hxy0 (dstar - (t + 1)) (by omega) (by omega) (by omega)
                  rw [heq2, ← heq1]
                  exact hprev
              exact Or.inr (Or.inl (by
                have := hwalk_left dstar (Nat.le_refl _)
                have hidx : (⟨dstar - dstar, by omega⟩ : Fin (2 * dstar + 2)) =
                    ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx] at this
                exact this))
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
                have hidx : (⟨yw + s + 1, by omega⟩ : Fin (2 * dstar + 2)) = ⟨xw, hxw⟩ :=
                  Fin.ext (by dsimp [s]; omega)
                have heq := hU_eq_X (yw + s) hyws_lt
                rw [hidx] at heq
                rw [heq]
                rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
                · exact Or.inr ⟨hcol, hst⟩
                · exact Or.inl ⟨hst, hcol⟩
            · by_cases hd_min : d = -(dstar : Int)
              · subst hd_min
                rcases hw with ⟨hst, hcol⟩ | ⟨hcol, hst⟩
                · have hxd := hx_uniq _ hst
                  dsimp at hxd
                  have hy_eq : (⟨yw, hyw⟩ : Fin (2 * dstar + 2)) = ⟨2 * dstar + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hy_eq] at hcol
                  exact Or.inr (Or.inr hcol)
                · have hyd := hy_uniq _ hst
                  dsimp at hyd
                  have hx_eq : (⟨xw, hxw⟩ : Fin (2 * dstar + 2)) = ⟨0, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hx_eq] at hcol
                  exact Or.inr (Or.inl hcol)
              · left
                let s := (1 - d).toNat
                have hs_ge2 : 2 ≤ s := by dsimp [s]; omega
                have hs_le_d : s ≤ dstar := by dsimp [s]; omega
                refine ⟨s, by omega, by omega, ?_, ?_⟩
                · intro k hk
                  have hk1_lt : k + 1 < 2 * dstar + 1 := by omega
                  have hrel_k := hbc.1 (k + 1) (by omega) (k + s) (by omega) (by dsimp [s]; omega)
                  rw [← hU_eq_X k (by omega)] at hrel_k
                  exact hrel_k
                · have hxw_ge : 1 ≤ xw := by
                    rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
                    · have hxd := hx_uniq _ hst; dsimp at hxd; omega
                    · have hyd := hy_uniq _ hst; dsimp [s] at hs_le_d hyd ⊢; omega
                  have hyw_lt : yw < 2 * dstar + 1 := by
                    rcases hw with ⟨hst, _⟩ | ⟨_, hst⟩
                    · have hxd := hx_uniq _ hst; dsimp [s] at hs_le_d hxd ⊢; omega
                    · have hyd := hy_uniq _ hst; dsimp at hyd; omega
                  refine ⟨xw - 1, by dsimp [s]; omega, ?_⟩
                  have hX_eq : X ⟨xw, hxw⟩ = U ⟨xw - 1, by omega⟩ := by
                    rw [hU_eq_X (xw - 1) (by omega)]
                    exact congrArg X (Fin.ext (by dsimp; omega))
                  have hY_eq : Y ⟨yw, hyw⟩ = U ⟨xw - 1 + s, by dsimp [s]; omega⟩ := by
                    dsimp [U]
                    exact congrArg Y (Fin.ext (by dsimp [s]; omega))
                  rw [hX_eq, hY_eq] at hw
                  exact hw
    exact atMostThree_absurd uniqU uniqA uniqB h01 h02 h03 h12 h13 h23
      (hmem hb0) (hmem hb1) (hmem hb2) (hmem hb3)

private theorem hasMinStarDist2_swap {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 Y X dstar := by
  constructor
  · rcases hmin.1 with ⟨v, hvst, hvd⟩
    cases v with
    | inl i => exact ⟨.inr i, hvst, hvd⟩
    | inr j => exact ⟨.inl j, hvst, hvd⟩
  · intro v hv
    cases v with
    | inl j => exact hmin.2 (.inr j) hv
    | inr i => exact hmin.2 (.inl i) hv

private theorem fullMatchCross_swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (hfc : FullMatchCross X Y delta) : FullMatchCross Y X (-delta) := by
  constructor
  · intro heq hd0
    exact hfc.1 heq.symm (by omega)
  · intro y hy x hx hrel
    exact (hfc.2 x hx y hy (by omega)).symm

/-- **Two-Word `C_center` Theorem**:
    If `mX, mY ≤ 2*d* + 2`, every non-`?` slot reaches `Shell(W)` through `G_F`, and all `*`
    slots lie in one connected component of `G_F`, then at most `3` distinct colours admit
    blocking shifts. -/
theorem two_word_ccenter_at_most_three {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar)
    (hmX_le : mX ≤ 2 * dstar + 2) (hmY_le : mY ≤ 2 * dstar + 2)
    (hvis : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark → Reach2 X Y dstar u)
    (hsconn : ∀ u v : VSlot mX mY, pairAt X Y u = .star → pairAt X Y v = .star → StarConn X Y u v)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  by_cases hd0 : dstar = 0
  · subst hd0
    exact two_word_2hmin_dstar_zero hmin hvis h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
  · have hd_pos : 1 ≤ dstar := by omega
    have houter_vac : ∀ u : VSlot mX mY, dstar < vslotDist2 mX mY u → pairAt X Y u = .qmark := by
      intro u hgt
      cases u with
      | inl i => dsimp [vslotDist2, slotDist] at hgt; omega
      | inr j => dsimp [vslotDist2, slotDist] at hgt; omega
    have hminX : ∀ i : Fin mX, X i = .star → dstar ≤ slotDist mX i := fun i hi => hmin.2 (.inl i) hi
    have hminY : ∀ j : Fin mY, Y j = .star → dstar ≤ slotDist mY j := fun j hj => hmin.2 (.inr j) hj
    have huniqX : ∀ i₁ i₂ : Fin mX, X i₁ = .star → X i₂ = .star → i₁ = i₂ := by
      intro i₁ i₂ hi₁ hi₂
      exact Classical.byContradiction fun hne =>
        ccenter_no_two_stars_X hd_pos hminX hminY hmX_le hmY_le hsconn i₁ i₂ hne hi₁ hi₂
    have huniqY : ∀ j₁ j₂ : Fin mY, Y j₁ = .star → Y j₂ = .star → j₁ = j₂ := by
      intro j₁ j₂ hj₁ hj₂
      let sw : VSlot mX mY → VSlot mY mX
        | .inl i => .inr i
        | .inr j => .inl j
      let sw' : VSlot mY mX → VSlot mX mY
        | .inl j => .inr j
        | .inr i => .inl i
      have hsw_pair : ∀ u : VSlot mX mY, pairAt Y X (sw u) = pairAt X Y u := by
        intro u; cases u <;> rfl
      have hsw'_inv : ∀ u : VSlot mY mX, sw (sw' u) = u := by
        intro u; cases u <;> rfl
      have hedge_sw : ∀ {a b : VSlot mX mY}, FullMatchEdge X Y a b → FullMatchEdge Y X (sw a) (sw b) := by
        intro a b he
        rcases he with ⟨ia, ib, p, hp0, hfm, hi, hpair⟩ |
            ⟨ja, jb, p, hp0, hfm, hj, hpair⟩ |
            ⟨i, j, delta, hfc, hrel, hpair⟩
        · refine Or.inr (Or.inl ⟨ia, ib, p, hp0, hfm, hi, ?_⟩)
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · refine Or.inl ⟨ja, jb, p, hp0, hfm, hj, ?_⟩
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · refine Or.inr (Or.inr ⟨j, i, -delta, fullMatchCross_swap hfc, by omega, ?_⟩)
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
      have hconn_sw : ∀ {a b : VSlot mX mY}, StarConn X Y a b → StarConn Y X (sw a) (sw b) := by
        intro a b hc
        induction hc with
        | refl hu => exact StarConn.refl (sw a) (by rw [hsw_pair]; exact hu)
        | step _ hedge hw ih => exact StarConn.step ih (hedge_sw hedge) (by rw [hsw_pair]; exact hw)
      have hsconn_sw : ∀ u v : VSlot mY mX, pairAt Y X u = .star → pairAt Y X v = .star →
          StarConn Y X u v := by
        intro u v hu hv
        have hu' : pairAt X Y (sw' u) = .star := by rw [← hsw_pair, hsw'_inv]; exact hu
        have hv' : pairAt X Y (sw' v) = .star := by rw [← hsw_pair, hsw'_inv]; exact hv
        have hc := hconn_sw (hsconn (sw' u) (sw' v) hu' hv')
        rw [hsw'_inv, hsw'_inv] at hc
        exact hc
      exact Classical.byContradiction fun hne =>
        ccenter_no_two_stars_X hd_pos hminY hminX hmY_le hmX_le hsconn_sw j₁ j₂ hne hj₁ hj₂
    by_cases hX_st : ∃ i : Fin mX, X i = .star
    · rcases hX_st with ⟨i_st, hi_st⟩
      by_cases hY_st : ∃ j : Fin mY, Y j = .star
      · rcases hY_st with ⟨j_st, hj_st⟩
        have hconn_edge : ∀ w : VSlot mX mY, StarConn X Y (.inl i_st) w →
            w = .inl i_st ∨ FullMatchEdge X Y (.inl i_st) (.inr j_st) := by
          intro w hw
          induction hw with
          | refl _ => exact Or.inl rfl
          | @step _ w' _ hedge hw_st ih =>
            rcases ih with rfl | h_done
            · cases w' with
              | inl iw =>
                have hwx : X iw = .star := hw_st
                have : iw = i_st := huniqX iw i_st hwx hi_st
                exact Or.inl (congrArg Sum.inl this)
              | inr jw =>
                have hwy : Y jw = .star := hw_st
                have : jw = j_st := huniqY jw j_st hwy hj_st
                subst this
                exact Or.inr hedge
            · exact Or.inr h_done
        have hedge_ij : FullMatchEdge X Y (.inl i_st) (.inr j_st) := by
          rcases hconn_edge (.inr j_st) (hsconn (.inl i_st) (.inr j_st) hi_st hj_st) with h | h
          · cases h
          · exact h
        have hfc_ij : FullMatchCross X Y ((i_st.val : Int) - (j_st.val : Int)) := by
          rcases hedge_ij with ⟨_, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
              ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
              ⟨ia, ja, delta, hfc, hrel, hpair⟩
          · cases h
          · cases h
          · cases h
          · cases h
          · have : ia = i_st ∧ ja = j_st := by
              rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · cases ha; cases hb; exact ⟨rfl, rfl⟩
              · cases hb
            rcases this with ⟨rfl, rfl⟩
            have hdeq : delta = (ia.val : Int) - (ja.val : Int) := by omega
            subst hdeq
            exact hfc
        have hi_b : i_st.val = dstar ∨ i_st.val = dstar + 1 := by
          have := hminX i_st hi_st; dsimp [slotDist] at this; omega
        have hj_b : j_st.val = dstar ∨ j_st.val = dstar + 1 := by
          have := hminY j_st hj_st; dsimp [slotDist] at this; omega
        by_cases hij : i_st.val = j_st.val
        · have hd0' : (i_st.val : Int) - (j_st.val : Int) = 0 := by omega
          rw [hd0'] at hfc_ij
          have hm_ne : mX ≠ mY := fun h => hfc_ij.1 h rfl
          have hmX_ge : 2 * dstar + 1 ≤ mX := by
            have := hminX i_st hi_st; dsimp [slotDist] at this; omega
          have hmY_ge : 2 * dstar + 1 ≤ mY := by
            have := hminY j_st hj_st; dsimp [slotDist] at this; omega
          rcases Nat.lt_or_gt_of_ne hm_ne with hlt | hgt
          · exact ccenter_delta_zero hminY hminX hmX_ge hmY_le hmX_le hlt (by
              have := fullMatchCross_swap hfc_ij
              simpa using this)
              h01 h02 h03 h12 h13 h23
              (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)
          · exact ccenter_delta_zero hminX hminY hmY_ge hmX_le hmY_le hgt hfc_ij
              h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
        · rcases hi_b with hid | hid1 <;> rcases hj_b with hjd | hjd1
          · omega
          · have hmY_eq : mY = 2 * dstar + 2 := by
              have := hminY j_st hj_st; dsimp [slotDist] at this; omega
            have hmX_ge : 2 * dstar + 1 ≤ mX := by
              have := hminX i_st hi_st; dsimp [slotDist] at this; omega
            subst hmY_eq
            have hfc_sw : FullMatchCross Y X 1 := by
              have h := fullMatchCross_swap hfc_ij
              have hd : -((i_st.val : Int) - (j_st.val : Int)) = 1 := by omega
              rw [hd] at h
              exact h
            exact ccenter_delta_one hd_pos hmX_ge hmX_le hminY hminX
              (by
                have hidx : (⟨dstar + 1, by omega⟩ : Fin (2 * dstar + 2)) = j_st :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; exact hj_st)
              (by
                have hidx : (⟨dstar, by omega⟩ : Fin mX) = i_st :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; exact hi_st)
              (fun j hj => by have := huniqY j j_st hj hj_st; subst this; exact hjd1)
              (fun i hi => by have := huniqX i i_st hi hi_st; subst this; exact hid)
              hfc_sw h01 h02 h03 h12 h13 h23
              (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)
          · have hmX_eq : mX = 2 * dstar + 2 := by
              have := hminX i_st hi_st; dsimp [slotDist] at this; omega
            have hmY_ge : 2 * dstar + 1 ≤ mY := by
              have := hminY j_st hj_st; dsimp [slotDist] at this; omega
            subst hmX_eq
            have hfc_1 : FullMatchCross X Y 1 := by
              have hd : (i_st.val : Int) - (j_st.val : Int) = 1 := by omega
              rw [hd] at hfc_ij
              exact hfc_ij
            exact ccenter_delta_one hd_pos hmY_ge hmY_le hminX hminY
              (by
                have hidx : (⟨dstar + 1, by omega⟩ : Fin (2 * dstar + 2)) = i_st :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; exact hi_st)
              (by
                have hidx : (⟨dstar, by omega⟩ : Fin mY) = j_st :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; exact hj_st)
              (fun i hi => by have := huniqX i i_st hi hi_st; subst this; exact hid1)
              (fun j hj => by have := huniqY j j_st hj hj_st; subst this; exact hjd)
              hfc_1 h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
          · omega
      · refine two_word_1h_at_most_three hmin (.inl i_st) ?_ houter_vac
          h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
        intro u hu
        cases u with
        | inl i => exact congrArg Sum.inl (huniqX i i_st hu hi_st)
        | inr j => exact absurd ⟨j, hu⟩ hY_st
    · by_cases hY_st : ∃ j : Fin mY, Y j = .star
      · rcases hY_st with ⟨j_st, hj_st⟩
        refine two_word_1h_at_most_three hmin (.inr j_st) ?_ houter_vac
          h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
        intro u hu
        cases u with
        | inl i => exact absurd ⟨i, hu⟩ hX_st
        | inr j => exact congrArg Sum.inr (huniqY j j_st hu hj_st)
      · rcases hmin.1 with ⟨v, hv_st, _⟩
        cases v with
        | inl i => exact absurd ⟨i, hv_st⟩ hX_st
        | inr j => exact absurd ⟨j, hv_st⟩ hY_st

end WordOverlapProofs.Pair
