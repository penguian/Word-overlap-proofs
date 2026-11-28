/-
  Formalization of `2H_single` (`|S| = 1`, `?`-free) structural & V-contraction reduction
  for Square Regime 2 (`1 ≤ d*`, `2*d* + 3 ≤ m`):

    1. Unique-star normalization (via word swap and reversal) and unconditional `UVZ` forcing:
       any unique-star configuration at `X[d*]` with `≥ 3` blocked colours must satisfy
       `FullMatchCross X Y (d* + 1)` (`X = U * V`, `Y = V Z` with `V` of length `L = m - d* - 1`).
    2. `SingleStarInv` shift algebra, `uvz_xy_pos_at_most_one` (Fine–Wilf bound on `XY(1..d*)`),
       and `uvz_short_pY_at_most_three` (`1 ≤ pY ≤ d*` excludes `4` blocked colours).
    3. `V`-contraction engine (`uvz_V_contraction`): for minimal period `pV` of `V` with
       `d* + 1 ≤ pV ≤ L - d* - 1`, contracting `(X, Y) ↦ (X[:m - pV], Y[:L - pV] ++ Y[L:])`
       preserves `SingleStarInv` and all `4` blocked colours in both the small-period regime
       (`2 * pV + d* ≤ L`) and the gap-isolated regime (`L + d* + 2 ≤ 2 * pV`), closing at
       `m' = 2 * d* + 2` via `two_word_ccenter_at_most_three`.
    4. `single_star_reduces_to_core`: every hypothetical `SquareRegime2BoundAt m dstar`
       counterexample with `|S| = 1` reduces to an irreducible core `(X₀, Y₀)` of length
       `m₀ ≤ m` satisfying `SingleStarInv`, `¬ FullMatch1 Y₀ p` (`1 ≤ p ≤ d*`), and having
       every period `p` of `V₀` in either `1 ≤ p ≤ d*` or Subcase 2c
       (`L₀ - d* < 2 * p ≤ L₀ + d* + 1`), or Case 3 (no period `p ≤ L₀ - d* - 1` of `V₀`).

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.NoCrossF

namespace WordOverlapProofs.Pair

private theorem sym_col_inj_ss {q : Nat} {c₁ c₂ : Fin q}
    (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h
  rfl

private theorem sym_star_ne_col_ss {q : Nat} {c : Fin q}
    (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

private theorem sym_col_ne_star_ss {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

private theorem sym_col_ne_qmark_ss {q : Nat} {c : Fin q}
    (h : (Sym.col c : Sym q) = .qmark) : False := by
  cases h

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

/-! ### Part 1: Unique-Star Shift Constraints and `UVZ` Forcing -/

/-- When `.star` occurs uniquely at `X[d*]` (`2*d* + 3 ≤ m`), no short self-shift `XX(p)`
    (`0 < p < m - d*`) can be a full match. -/
theorem single_star_no_xx_short {m q dstar p : Nat} {X : PWord m q} {Y : PWord m q}
    (hm : 2 * dstar + 3 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (hp0 : 0 < p) (_hpm : p < m) (hfm : FullMatch1 X p) :
    m - dstar ≤ p := by
  apply Classical.byContradiction
  intro hlt
  have hdp : dstar + p < m := by omega
  have heq := hfm dstar hdp
  have hst : X ⟨dstar, by omega⟩ = .star := (hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
  have hst' : pairAt X Y (.inl ⟨dstar + p, hdp⟩) = .star := heq.symm.trans hst
  have hu := (hstar (.inl ⟨dstar + p, hdp⟩)).mp hst'
  have hv := congrArg Fin.val (Sum.inl.inj hu)
  dsimp at hv
  omega

/-- When `.star` occurs uniquely at `X[d*]`, any cross-word full-match shift `S(delta)`
    must avoid aligning `X[d*]` with `Y`, forcing `delta ≤ -(m - d*)` or `d* + 1 ≤ delta`. -/
theorem single_star_cross_range {m q dstar : Nat} {X Y : PWord m q} {delta : Int}
    (hm : dstar < m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hm⟩)
    (hfc : FullMatchCross X Y delta) :
    delta ≤ -((m - dstar : Nat) : Int) ∨ (dstar : Int) + 1 ≤ delta := by
  apply Classical.byContradiction
  intro hno
  have hlo : -((m - dstar : Nat) : Int) < delta := by omega
  have hhi : delta < (dstar : Int) + 1 := by omega
  let y : Nat := ((dstar : Int) - delta).toNat
  have hy_lt : y < m := by dsimp [y]; omega
  have hrel : ((dstar : Int) - delta) = (y : Int) := by dsimp [y]; omega
  have heq := hfc.2 dstar hm y hy_lt hrel
  have hst : X ⟨dstar, hm⟩ = .star := (hstar (.inl ⟨dstar, hm⟩)).mpr rfl
  have hYst : pairAt X Y (.inr ⟨y, hy_lt⟩) = .star := heq.symm.trans hst
  have hbad := (hstar (.inr ⟨y, hy_lt⟩)).mp hYst
  cases hbad

/-- If `FullMatchCross X Y (d* + 1)` fails when `*` is uniquely at `X[d*]`, then slot
    `X[d* + 1]` has degree `0` in `G_F` and is unreachable from `Shell`. -/
theorem single_star_dstar_add_one_deg0 {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (hnofc : ¬ FullMatchCross X Y ((dstar : Int) + 1)) :
    (∀ v : VSlot m m, ¬ FullMatchEdge X Y (.inl ⟨dstar + 1, by omega⟩) v) ∧
    ¬ Reach2 X Y dstar (.inl ⟨dstar + 1, by omega⟩) := by
  have hdeg : ∀ v : VSlot m m, ¬ FullMatchEdge X Y (.inl ⟨dstar + 1, by omega⟩) v := by
    intro v he
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, hpair⟩ |
        ⟨i, j, delta, hfc, hrel, hpair⟩
    · have hp_ge := single_star_no_xx_short hm hstar hp0 (by omega) hfm
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hi1 : i₁.val = dstar + 1 := (congrArg Fin.val (Sum.inl.inj h1)).symm
        omega
      · have hi2 : i₂.val = dstar + 1 := (congrArg Fin.val (Sum.inl.inj h1)).symm
        omega
    · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rcases hpair with ⟨h1, _⟩ | ⟨h2, _⟩
      · have hi : i.val = dstar + 1 := (congrArg Fin.val (Sum.inl.inj h1)).symm
        rcases single_star_cross_range (by omega) hstar hfc with hlo | hhi
        · omega
        · have hne : delta ≠ (dstar : Int) + 1 := fun h => hnofc (h ▸ hfc)
          omega
      · cases h2
  refine ⟨hdeg, ?_⟩
  intro hr
  cases hr with
  | shell _ _ hle =>
    unfold vslotDist2 slotDist at hle
    dsimp at hle
    omega
  | step a _ _ hedge _ =>
    exact hdeg a (fullMatchEdge_symm hedge)

private theorem single_star_eq_dstar_of_star {m q dstar : Nat} {X Y : PWord m q}
    (hm : dstar < m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, hm⟩)
    {u : VSlot m m} (hu : pairAt X Y u = .star) : u = .inl ⟨dstar, hm⟩ :=
  (hstar u).mp hu

/-- Every unique-star configuration at `X[d*]` with `4` blocked colours (under `Reach2` and
    unreached `ColorConn`) must satisfy `FullMatchCross X Y (d* + 1)` (`UVZ`). -/
theorem single_star_forces_uvz {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u : VSlot m m, pairAt X Y u = .col c → ¬ Reach2 X Y dstar u →
        ∀ v : VSlot m m, pairAt X Y v = .col c → ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    FullMatchCross X Y ((dstar : Int) + 1) := by
  apply Classical.byContradiction
  intro hnofc
  rcases single_star_dstar_add_one_deg0 hd1 hm hstar hnofc with ⟨hdeg, hnr⟩
  let u₁ : VSlot m m := .inl ⟨dstar + 1, by omega⟩
  have hnotst : X ⟨dstar + 1, by omega⟩ ≠ .star := by
    intro hst
    have heq := (hstar u₁).mp hst
    have hv := congrArg Fin.val (Sum.inl.inj heq)
    dsimp at hv
    omega
  have hu1_nq : X ⟨dstar + 1, by omega⟩ ≠ .qmark := hnq u₁
  cases hcol : X ⟨dstar + 1, by omega⟩ with
  | star => exact absurd hcol hnotst
  | qmark => exact absurd hcol hu1_nq
  | col c =>
    have hc0 : c ≠ c₀ := fun h => hnr (hreach u₁ (Or.inl (by change X ⟨dstar + 1, by omega⟩ = _; rw [hcol, h])))
    have hc1 : c ≠ c₁ := fun h => hnr (hreach u₁ (Or.inr (Or.inl (by change X ⟨dstar + 1, by omega⟩ = _; rw [hcol, h]))))
    have hc2 : c ≠ c₂ := fun h => hnr (hreach u₁ (Or.inr (Or.inr (Or.inl (by change X ⟨dstar + 1, by omega⟩ = _; rw [hcol, h])))))
    have hc3 : c ≠ c₃ := fun h => hnr (hreach u₁ (Or.inr (Or.inr (Or.inr (by change X ⟨dstar + 1, by omega⟩ = _; rw [hcol, h])))))
    have huniq_c : ∀ v : VSlot m m, pairAt X Y v = .col c → v = u₁ := by
      intro v hv
      have hcc := hunreach c hc0 hc1 hc2 hc3 u₁ hcol hnr v hv
      clear hv
      induction hcc with
      | refl _ => rfl
      | @step a _ _ hedge _ ih =>
        rw [ih] at hedge
        exact absurd hedge (hdeg _)
    have hnoY : ∀ {col : Fin q} {s : Nat}, ¬ Blocks1 Y col s := by
      intro col s hbY
      rcases blocks1_exists_star hbY with ⟨j, hjst⟩
      have heq := (hstar (.inr j)).mp hjst
      cases heq
    have hXX_fixed : ∀ {col : Fin q}, col ≠ c →
        ∀ {s : Nat}, Blocks1 X col s → s = m - 1 - dstar := by
      intro col hne s hbX
      rcases hbX.2.2.2 with ⟨j, hj, ⟨hst, hcc⟩ | ⟨hcc, hst⟩⟩
      · have hj_eq : j = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨j, by omega⟩)).mp hst))
        have hnot_u1 : dstar + 1 + s ≥ m := by
          apply Classical.byContradiction
          intro hlt
          have hrel := (hbX.2.2.1 (dstar + 1) (by omega)).2.2
          rw [hcol] at hrel
          rcases hrel with heq | ⟨hst1, _⟩ | ⟨hc1, hst2⟩
          · have hv := huniq_c (.inl ⟨dstar + 1 + s, by omega⟩) heq.symm
            have hval := congrArg Fin.val (Sum.inl.inj hv)
            have hs0 := hbX.1
            dsimp [u₁] at hval
            omega
          · exact sym_col_ne_star_ss hst1
          · exact hne (sym_col_inj_ss hc1).symm
        omega
      · have hjs_eq : j + s = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨j + s, hj⟩)).mp hst))
        have hrel := (hbX.2.2.1 (dstar + 1) (by omega)).2.2
        rw [hcol] at hrel
        rcases hrel with heq | ⟨hst1, _⟩ | ⟨hc1, hst2⟩
        · have hv := huniq_c (.inl ⟨dstar + 1 + s, by omega⟩) heq.symm
          have hval := congrArg Fin.val (Sum.inl.inj hv)
          have hs0 := hbX.1
          dsimp [u₁] at hval
          omega
        · exact False.elim (sym_col_ne_star_ss hst1)
        · exact False.elim (hne (sym_col_inj_ss hc1).symm)
    have hCross_fixed : ∀ {col : Fin q}, col ≠ c →
        ∀ {delta : Int}, BlocksCross X Y col delta → delta = (dstar : Int) + 1 - (m : Int) := by
      intro col hne delta hbC
      rcases hbC.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, _⟩ | ⟨_, hyst⟩⟩
      · have hxd : x = dstar := congrArg Fin.val (Sum.inl.inj ((hstar (.inl ⟨x, hx⟩)).mp hxst))
        have hy_bad : (dstar : Int) + 1 - delta < 0 ∨ (m : Int) ≤ (dstar : Int) + 1 - delta := by
          apply Classical.byContradiction
          intro hnot
          let y1 : Nat := ((dstar : Int) + 1 - delta).toNat
          have hy1 : y1 < m := by dsimp [y1]; omega
          have hrel1 : ((dstar + 1 : Nat) : Int) - delta = (y1 : Int) := by dsimp [y1]; omega
          have hpr := (hbC.1 (dstar + 1) (by omega) y1 hy1 hrel1).2.2
          rw [hcol] at hpr
          rcases hpr with heq | ⟨hst1, _⟩ | ⟨hc1, _⟩
          · have hv := huniq_c (.inr ⟨y1, hy1⟩) heq.symm
            dsimp [u₁] at hv
            cases hv
          · exact sym_col_ne_star_ss hst1
          · exact hne (sym_col_inj_ss hc1).symm
        omega
      · exact absurd ((hstar (.inr ⟨y, hy⟩)).mp hyst) (fun h => by cases h)
    have hclass : ∀ {col : Fin q}, col ≠ c → Blocks2 X Y col →
        Blocks1 X col (m - 1 - dstar) ∨ BlocksCross X Y col ((dstar : Int) + 1 - (m : Int)) := by
      intro col hne hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · left; rw [← hXX_fixed hne hbX]; exact hbX
      · exact absurd hbY hnoY
      · right; rw [← hCross_fixed hne hbC]; exact hbC
    rcases hclass hc0.symm hb0 with hX0 | hC0 <;>
      rcases hclass hc1.symm hb1 with hX1 | hC1 <;>
      rcases hclass hc2.symm hb2 with hX2 | hC2
    · exact h01 (blocks1_same_shift_eq_col hX0 hX1)
    · rcases hclass hc3.symm hb3 with hX3 | hC3
      · exact h03 (blocks1_same_shift_eq_col hX0 hX3)
      · exact h23 (blocksCross_same_eq_col hC2 hC3)
    · rcases hclass hc3.symm hb3 with hX3 | hC3
      · exact h03 (blocks1_same_shift_eq_col hX0 hX3)
      · exact h13 (blocksCross_same_eq_col hC1 hC3)
    · exact h12 (blocksCross_same_eq_col hC1 hC2)
    · rcases hclass hc3.symm hb3 with hX3 | hC3
      · exact h13 (blocks1_same_shift_eq_col hX1 hX3)
      · exact h03 (blocksCross_same_eq_col hC0 hC3)
    · exact h02 (blocksCross_same_eq_col hC0 hC2)
    · exact h01 (blocksCross_same_eq_col hC0 hC1)
    · exact h01 (blocksCross_same_eq_col hC0 hC1)

/-! ### Part 2: `SingleStarInv`, `UVZ` Algebra, `XY(pos) ≤ 1`, and Short `pY` Elimination -/

/-- Structural invariant for a normalized `2H_single` (`|S| = 1` at `X[d*]`, `UVZ`) instance. -/
structure SingleStarInv {m q : Nat} (X Y : PWord m q) (dstar : Nat)
    (c₀ c₁ c₂ c₃ : Fin q) : Prop where
  hd1 : 1 ≤ dstar
  hm : 2 * dstar + 3 ≤ m
  hstar : ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = .inl ⟨dstar, by omega⟩
  hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark
  huvz : FullMatchCross X Y ((dstar : Int) + 1)
  hreach : ∀ u : VSlot m m,
    (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
     pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
    Reach2 X Y dstar u
  hunreach : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
    ∀ u : VSlot m m, pairAt X Y u = .col c → ¬ Reach2 X Y dstar u →
      ∀ v : VSlot m m, pairAt X Y v = .col c → ColorConn X Y c u v

/-- The shared `V` block `Y[0 .. m - d* - 2] = X[d* + 1 .. m - 1]` of length `L = m - d* - 1`. -/
def uvzV {m q : Nat} (Y : PWord m q) (dstar : Nat) (hm : dstar + 1 ≤ m) :
    PWord (m - dstar - 1) q :=
  fun k => Y ⟨k.val, by omega⟩

theorem uvzV_eq_X {m q dstar : Nat} {X Y : PWord m q}
    (huvz : FullMatchCross X Y ((dstar : Int) + 1)) (hm : dstar + 1 ≤ m)
    (k : Fin (m - dstar - 1)) :
    uvzV Y dstar hm k = X ⟨dstar + 1 + k.val, by omega⟩ :=
  (huvz.2 (dstar + 1 + k.val) (by omega) k.val (by omega) (by omega)).symm

theorem uvz_no_yy_blocks {m q dstar : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃) {s : Nat} :
    ¬ Blocks1 Y c s := by
  intro hbY
  rcases blocks1_exists_star hbY with ⟨j, hjst⟩
  have := (hinv.hstar (.inr j)).mp hjst
  cases this

theorem uvz_blocks1_fullMatch_V {m q dstar s : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hb : Blocks1 X c s) :
    s ≤ m - 1 - dstar ∧
    FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) s ∧
    ∃ hds : dstar + s < m, X ⟨dstar + s, hds⟩ = .col c := by
  have hm := hinv.hm
  have hminX : ∀ i : Fin m, X i = .star → dstar ≤ slotDist m i := fun i hi => by
    have heq := Sum.inl.inj ((hinv.hstar (.inl i)).mp hi)
    have hv := congrArg Fin.val heq
    unfold slotDist
    dsimp at hv
    rw [hv]
    omega
  have hs_le : s ≤ m - 1 - dstar := blocks1_le_sub_dstar hb hminX
  have hds : dstar + s < m := by omega
  have hV : FullMatch1 (uvzV Y dstar (by omega)) s := by
    intro k hk
    rw [uvzV_eq_X hinv.huvz (by omega), uvzV_eq_X hinv.huvz (by omega)]
    have hrel := hb.2.2.1 (dstar + 1 + k) (by omega)
    have hidx : (⟨dstar + 1 + (k + s), by omega⟩ : Fin m) = ⟨dstar + 1 + k + s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    rcases hrel.2.2 with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact heq
    · have hu := Sum.inl.inj ((hinv.hstar (.inl _)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
    · have hu := Sum.inl.inj ((hinv.hstar (.inl _)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
  have hXcol : X ⟨dstar + s, hds⟩ = .col c := by
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · have hjd : j = dstar := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨j, by omega⟩)).mp hst))
      have hidx : (⟨dstar + s, hds⟩ : Fin m) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hcol
    · have hjs : j + s = dstar := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨j + s, hj⟩)).mp hst))
      have hrel := (hb.2.2.1 dstar hds).2.2
      have hdst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
      rw [hdst] at hrel
      rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
      · have hu := Sum.inl.inj ((hinv.hstar (.inl ⟨dstar + s, hds⟩)).mp heq.symm)
        have hv := congrArg Fin.val hu
        have hs0 := hb.1
        dsimp at hv
        omega
      · exact hc
      · exact absurd hc sym_star_ne_col_ss
  exact ⟨hs_le, hV, hds, hXcol⟩

theorem uvz_blocksCross_range {m q dstar : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hb : BlocksCross X Y c delta) :
    -((m - 1 - dstar : Nat) : Int) ≤ delta ∧ delta ≤ (dstar : Int) := by
  have hm := hinv.hm
  rcases hb.2 with ⟨x, hx, y, hy, hrel, ⟨hxst, _⟩ | ⟨_, hyst⟩⟩
  · have hxd : x = dstar := congrArg Fin.val (Sum.inl.inj ((hinv.hstar (.inl ⟨x, hx⟩)).mp hxst))
    omega
  · exact absurd ((hinv.hstar (.inr ⟨y, hy⟩)).mp hyst) (fun h => by cases h)

theorem uvz_blocksCross_nonpos_fullMatch_Y {m q dstar r : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hr : r ≤ m - 1 - dstar) (hb : BlocksCross X Y c (-(r : Int))) :
    dstar + r < m ∧ Y ⟨dstar + r, by have := hinv.hm; omega⟩ = .col c ∧ FullMatch1 Y (dstar + 1 + r) := by
  have hm := hinv.hm
  have hdr : dstar + r < m := by omega
  have hYc : Y ⟨dstar + r, hdr⟩ = .col c := by
    have hrel := (hb.1 dstar (by omega) (dstar + r) hdr (by omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd ((hinv.hstar (.inr ⟨dstar + r, hdr⟩)).mp heq.symm) (fun h => by cases h)
    · exact hc
    · exact absurd hc sym_star_ne_col_ss
  have hfm : FullMatch1 Y (dstar + 1 + r) := by
    intro k hk
    have hXk := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have hrel := (hb.1 (dstar + 1 + k) (by omega) (k + (dstar + 1 + r)) hk (by omega)).2.2
    rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact hXk.symm.trans heq
    · have hu := Sum.inl.inj ((hinv.hstar (.inl ⟨dstar + 1 + k, by omega⟩)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
    · exact absurd ((hinv.hstar (.inr ⟨k + (dstar + 1 + r), hk⟩)).mp hst) (fun h => by cases h)
  exact ⟨hdr, hYc, hfm⟩

theorem uvz_blocksCross_pos_period_Y {m q dstar : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} {delta : Int} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hd_pos : 1 ≤ delta) (hd_le : delta ≤ (dstar : Int))
    (hb : BlocksCross X Y c delta) :
    let d := delta.toNat
    let p := dstar + 1 - d
    1 ≤ p ∧ p ≤ dstar ∧
    (∃ hp_lt : p - 1 < m, Y ⟨p - 1, hp_lt⟩ = .col c) ∧
    (∀ (k : Nat) (hk : k < m - dstar - 1),
      Y ⟨k, by have := hinv.hm; omega⟩ = Y ⟨k + p, by have := hinv.hm; omega⟩) ∧
    FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) p := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  dsimp
  let d := delta.toNat
  let p := dstar + 1 - d
  have hp1 : 1 ≤ p := by dsimp [p, d]; omega
  have hpd : p ≤ dstar := by dsimp [p, d]; omega
  have hp_lt : p - 1 < m := by omega
  have hYc : Y ⟨p - 1, hp_lt⟩ = .col c := by
    have hrel := (hb.1 dstar (by omega) (p - 1) hp_lt (by dsimp [p, d]; omega)).2.2
    have hdst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    rw [hdst] at hrel
    rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
    · exact absurd ((hinv.hstar (.inr ⟨p - 1, hp_lt⟩)).mp heq.symm) (fun h => by cases h)
    · exact hc
    · exact absurd hc sym_star_ne_col_ss
  have hshift : ∀ (k : Nat) (hk : k < m - dstar - 1),
      Y ⟨k, by omega⟩ = Y ⟨k + p, by omega⟩ := by
    intro k hk
    have hXk := hinv.huvz.2 (dstar + 1 + k) (by omega) k (by omega) (by omega)
    have hrel := (hb.1 (dstar + 1 + k) (by omega) (k + p) (by omega) (by dsimp [p, d]; omega)).2.2
    rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
    · exact hXk.symm.trans heq
    · have hu := Sum.inl.inj ((hinv.hstar (.inl ⟨dstar + 1 + k, by omega⟩)).mp hst)
      have hv := congrArg Fin.val hu
      dsimp at hv
      omega
    · exact absurd ((hinv.hstar (.inr ⟨k + p, by omega⟩)).mp hst) (fun h => by cases h)
  have hVfm : FullMatch1 (uvzV Y dstar (by omega)) p := by
    intro k hk
    exact hshift k (by omega)
  exact ⟨hp1, hpd, ⟨hp_lt, hYc⟩, hshift, hVfm⟩

private theorem fullMatch1_mod_eq_ss {n q p : Nat} {W : PWord n q}
    (hp0 : 0 < p) (hp_lt : p ≤ n) (hfm : FullMatch1 W p) :
    ∀ (k : Nat) (hk : k < n), W ⟨k, hk⟩ = W ⟨k % p, by have := Nat.mod_lt k hp0; omega⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hlt : k < p
    · have hmod : k % p = k := Nat.mod_eq_of_lt hlt
      have hidx : (⟨k % p, by have := Nat.mod_lt k hp0; omega⟩ : Fin n) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp; exact hmod)
      rw [hidx]
    · have hstep := hfm (k - p) (by omega)
      have hidx1 : (⟨k - p + p, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hstep
      have hih := ih (k - p) (by omega) (by omega)
      have hmod_eq : (k - p) % p = k % p := by
        have h := Nat.add_mod_right (k - p) p
        have hadd : k - p + p = k := by omega
        rw [hadd] at h
        exact h.symm
      have hidx2 : (⟨(k - p) % p, by have := Nat.mod_lt (k - p) hp0; omega⟩ : Fin n) =
          ⟨k % p, by have := Nat.mod_lt k hp0; omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
      rw [hidx2] at hih
      exact hstep.symm.trans hih

/-- Under `SingleStarInv`, cross-shifts `XY(delta)` with `1 ≤ delta ≤ d*` can block at most `1`
    distinct colour (via Fine–Wilf on `Y[0 .. L + p₂ - 1]`). -/
theorem uvz_xy_pos_at_most_one {m q dstar : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ ca cb : Fin q} {d₁ d₂ : Int}
    (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hd1_lo : 1 ≤ d₁) (hd1_hi : d₁ ≤ (dstar : Int))
    (hd2_lo : 1 ≤ d₂) (hd2_hi : d₂ ≤ (dstar : Int))
    (hba : BlocksCross X Y ca d₁) (hbb : BlocksCross X Y cb d₂) : ca = cb := by
  by_cases heq_d : d₁ = d₂
  · subst heq_d
    exact blocksCross_same_eq_col hba hbb
  · suffices hordered : ∀ {ca' cb' : Fin q} {da db : Int},
        1 ≤ da → da ≤ (dstar : Int) → 1 ≤ db → db ≤ (dstar : Int) → da < db →
        BlocksCross X Y ca' da → BlocksCross X Y cb' db → ca' = cb' by
      rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
      · exact hordered hd1_lo hd1_hi hd2_lo hd2_hi hlt hba hbb
      · exact absurd heq heq_d
      · exact (hordered hd2_lo hd2_hi hd1_lo hd1_hi hgt hbb hba).symm
    intro ca' cb' da db hda_lo hda_hi hdb_lo hdb_hi hlt hbA hbB
    have hm := hinv.hm
    let L := m - dstar - 1
    let p₁ := dstar + 1 - da.toNat
    let p₂ := dstar + 1 - db.toNat
    rcases uvz_blocksCross_pos_period_Y hinv hda_lo hda_hi hbA with ⟨hp1_pos, hp1_le, ⟨hpa, hYa⟩, hsh1, _⟩
    rcases uvz_blocksCross_pos_period_Y hinv hdb_lo hdb_hi hbB with ⟨hp2_pos, hp2_le, ⟨hpb, hYb⟩, hsh2, _⟩
    have hp_lt : p₂ < p₁ := by dsimp [p₁, p₂]; omega
    have hLp2_le : L + p₂ ≤ m := by dsimp [L, p₂]; omega
    let W : PWord (L + p₂) q := fun k => Y ⟨k.val, by omega⟩
    have hW1 : FullMatch1 W p₁ := by
      intro k hk
      exact hsh1 k (by omega)
    have hW2 : FullMatch1 W p₂ := by
      intro k hk
      exact hsh2 k (by omega)
    have hlen : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ L + p₂ := by dsimp [L, p₁, p₂]; omega
    have hfw := fullMatch1_fine_wilf hW1 hW2 hp1_pos hp2_pos hlen
    let g := Nat.gcd p₁ p₂
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left p₂ hp1_pos
    have hg_le_p1 : g ≤ p₁ := Nat.le_of_dvd hp1_pos (Nat.gcd_dvd_left p₁ p₂)
    have hg_le_p2 : g ≤ p₂ := Nat.le_of_dvd hp2_pos (Nat.gcd_dvd_right p₁ p₂)
    have hmod_p1 := fullMatch1_mod_eq_ss hg0 (by omega) hfw (p₁ - 1) (by omega)
    have hmod_p2 := fullMatch1_mod_eq_ss hg0 (by omega) hfw (p₂ - 1) (by omega)
    have hdvd_diff : g ∣ (p₁ - p₂) := Nat.dvd_sub (Nat.gcd_dvd_left p₁ p₂) (Nat.gcd_dvd_right p₁ p₂)
    rcases hdvd_diff with ⟨t, ht⟩
    have hmod_eq : (p₁ - 1) % g = (p₂ - 1) % g := by
      have hadd : p₁ - 1 = (p₂ - 1) + t * g := by
        have hmul : g * t = t * g := Nat.mul_comm g t
        omega
      rw [hadd, Nat.add_mul_mod_self_right]
    have hidx_eq : (⟨(p₁ - 1) % g, by have := Nat.mod_lt (p₁ - 1) hg0; omega⟩ : Fin (L + p₂)) =
        ⟨(p₂ - 1) % g, by have := Nat.mod_lt (p₂ - 1) hg0; omega⟩ := Fin.ext (by dsimp; exact hmod_eq)
    have hW_eq : W ⟨p₁ - 1, by omega⟩ = W ⟨p₂ - 1, by omega⟩ := by
      rw [hmod_p1, hidx_eq, ← hmod_p2]
    have hY_eq : Y ⟨p₁ - 1, hpa⟩ = Y ⟨p₂ - 1, hpb⟩ := hW_eq
    rw [hYa, hYb] at hY_eq
    exact sym_col_inj_ss hY_eq

/-- Under `SingleStarInv`, a short full-match period `p ≤ d*` of `Y` bounds the number of
    blocked colours to at most `3`. -/
theorem uvz_short_pY_at_most_three {m q dstar p : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hp1 : 1 ≤ p) (hpd : p ≤ dstar) (hfmY : FullMatch1 Y p)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) : False := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  have hdp_lt : dstar - p < m := by omega
  have hnotst : X ⟨dstar - p, hdp_lt⟩ ≠ .star := by
    intro hst
    have hu := Sum.inl.inj ((hinv.hstar (.inl ⟨dstar - p, hdp_lt⟩)).mp hst)
    have hv := congrArg Fin.val hu
    dsimp at hv
    omega
  have hnq : X ⟨dstar - p, hdp_lt⟩ ≠ .qmark := hinv.hnq (.inl ⟨dstar - p, hdp_lt⟩)
  cases hcP : X ⟨dstar - p, hdp_lt⟩ with
  | star => exact absurd hcP hnotst
  | qmark => exact absurd hcP hnq
  | col cP =>
    have hV_fm : FullMatch1 (uvzV Y dstar (by omega)) p := fun k hk => hfmY k (by omega)
    have hV_eq_X : ∀ (u : Nat) (hu : dstar + 1 + u + p < m),
        X ⟨dstar + 1 + u + p, hu⟩ = X ⟨dstar + 1 + u, by omega⟩ := by
      intro u hu
      have h1 := (hV_fm u (by omega)).symm
      rw [uvzV_eq_X hinv.huvz (by omega), uvzV_eq_X hinv.huvz (by omega)] at h1
      have hidx1 : (⟨dstar + 1 + (u + p), by omega⟩ : Fin m) = ⟨dstar + 1 + u + p, hu⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1] at h1
      exact h1
    have hc_of_XX_long : ∀ {col : Fin q} {s : Nat},
        dstar + 1 ≤ s → Blocks1 X col s → col = cP := by
      intro col s hs_ge hbX
      rcases uvz_blocks1_fullMatch_V hinv hbX with ⟨hs_le, _, hds, hXc⟩
      let u : Nat := s - 1 - p
      have hu : dstar + 1 + u + p < m := by dsimp [u]; omega
      have hidx_s : (⟨dstar + 1 + u + p, hu⟩ : Fin m) = ⟨dstar + s, hds⟩ :=
        Fin.ext (by dsimp [u]; omega)
      have heqV := hV_eq_X u hu
      rw [hidx_s, hXc] at heqV
      have hrel := (hbX.2.2.1 (dstar - p) (by omega)).2.2
      have hidx_l : (⟨dstar - p + s, by omega⟩ : Fin m) = ⟨dstar + 1 + u, by omega⟩ :=
        Fin.ext (by dsimp [u]; omega)
      rw [hcP, hidx_l] at hrel
      rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
      · exact sym_col_inj_ss (heqV.trans heq.symm)
      · exact absurd hst sym_col_ne_star_ss
      · have hu' := Sum.inl.inj ((hinv.hstar (.inl _)).mp hst)
        have hv := congrArg Fin.val hu'
        dsimp at hv
        omega
    have hc_of_YX : ∀ {col : Fin q} {r : Nat},
        r ≤ m - 1 - dstar → BlocksCross X Y col (-(r : Int)) → col = cP := by
      intro col r hr hbC
      rcases uvz_blocksCross_nonpos_fullMatch_Y hinv hr hbC with ⟨hdr, hYc, _⟩
      have hY_p := (hfmY (dstar + r - p) (by
        have hadd : dstar + r - p + p = dstar + r := by omega
        rw [hadd]; exact hdr))
      have hidx : (⟨dstar + r - p + p, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hYc] at hY_p
      have hrel := (hbC.1 (dstar - p) (by omega) (dstar + r - p) (by omega) (by omega)).2.2
      rw [hcP, hY_p] at hrel
      rcases hrel with heq | ⟨hst, _⟩ | ⟨_, hst⟩
      · exact sym_col_inj_ss heq.symm
      · exact absurd hst sym_col_ne_star_ss
      · have hidx2 : Y ⟨dstar + r - p, by omega⟩ = .star := hY_p.trans hst
        exact absurd ((hinv.hstar (.inr ⟨dstar + r - p, by omega⟩)).mp hidx2) (fun h => by cases h)
    have hminX : ∀ i : Fin m, X i = .star → dstar ≤ slotDist m i := fun i hi => by
      have hu := Sum.inl.inj ((hinv.hstar (.inl i)).mp hi)
      have hv := congrArg Fin.val hu
      unfold slotDist
      dsimp at hv
      rw [hv]
      omega
    -- Classify every blocked colour into three buckets: cP, short XX (`s ≤ d*`), or pos XY (`1 ≤ delta ≤ d*`).
    let inBucket (col : Fin q) (b : Nat) : Prop :=
      (b = 0 ∧ col = cP) ∨
      (b = 1 ∧ ∃ s, s ≤ dstar ∧ Blocks1 X col s) ∨
      (b = 2 ∧ ∃ delta : Int, 1 ≤ delta ∧ delta ≤ (dstar : Int) ∧ BlocksCross X Y col delta)
    have hbucket_ex : ∀ {col : Fin q}, Blocks2 X Y col → ∃ b, inBucket col b := by
      intro col hb
      rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
      · by_cases hs : s ≤ dstar
        · exact ⟨1, Or.inr (Or.inl ⟨rfl, s, hs, hbX⟩)⟩
        · exact ⟨0, Or.inl ⟨rfl, hc_of_XX_long (by omega) hbX⟩⟩
      · exact absurd hbY (uvz_no_yy_blocks hinv)
      · rcases uvz_blocksCross_range hinv hbC with ⟨hlo, hhi⟩
        by_cases hpos : 1 ≤ delta
        · exact ⟨2, Or.inr (Or.inr ⟨rfl, delta, hpos, hhi, hbC⟩)⟩
        · have hd_le0 : delta ≤ 0 := by omega
          let r := (-delta).toNat
          have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
          have hbC' : BlocksCross X Y col (-(r : Int)) := by rw [hr_eq]; exact hbC
          exact ⟨0, Or.inl ⟨rfl, hc_of_YX (by dsimp [r]; omega) hbC'⟩⟩
    have hbucket_inj : ∀ {ca cb : Fin q} {b : Nat},
        inBucket ca b → inBucket cb b → ca = cb := by
      intro ca cb b ha hb
      rcases ha with ⟨rfl, hca⟩ | ⟨rfl, sa, hsa, hba⟩ | ⟨rfl, da, hda1, hda2, hba⟩ <;>
        rcases hb with ⟨hb_eq, hcb⟩ | ⟨hb_eq, sb, hsb, hbb⟩ | ⟨hb_eq, db, hdb1, hdb2, hbb⟩
      · exact hca.trans hcb.symm
      · omega
      · omega
      · omega
      · by_cases hcab : ca = cb
        · exact hcab
        · by_cases hlt₁ : sa < sb
          · exact absurd (xx_push_lemma hba hbb hcab hlt₁ hminX) (by omega)
          · by_cases hlt₂ : sb < sa
            · exact absurd (xx_push_lemma hbb hba (Ne.symm hcab) hlt₂ hminX) (by omega)
            · have hse : sa = sb := by omega
              subst hse
              exact blocks1_same_shift_eq_col hba hbb
      · omega
      · omega
      · omega
      · exact uvz_xy_pos_at_most_one hinv hda1 hda2 hdb1 hdb2 hba hbb
    rcases hbucket_ex hb0 with ⟨b₀, hb₀'⟩
    rcases hbucket_ex hb1 with ⟨b₁, hb₁'⟩
    rcases hbucket_ex hb2 with ⟨b₂, hb₂'⟩
    rcases hbucket_ex hb3 with ⟨b₃, hb₃'⟩
    have hblt : ∀ {col b}, inBucket col b → b < 3 := by
      rintro col b (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> omega
    have h0' := hblt hb₀'
    have h1' := hblt hb₁'
    have h2' := hblt hb₂'
    have h3' := hblt hb₃'
    have hb01 : b₀ ≠ b₁ := fun heq => h01 (hbucket_inj hb₀' (heq ▸ hb₁'))
    have hb02 : b₀ ≠ b₂ := fun heq => h02 (hbucket_inj hb₀' (heq ▸ hb₂'))
    have hb03 : b₀ ≠ b₃ := fun heq => h03 (hbucket_inj hb₀' (heq ▸ hb₃'))
    have hb12 : b₁ ≠ b₂ := fun heq => h12 (hbucket_inj hb₁' (heq ▸ hb₂'))
    have hb13 : b₁ ≠ b₃ := fun heq => h13 (hbucket_inj hb₁' (heq ▸ hb₃'))
    have hb23 : b₂ ≠ b₃ := fun heq => h23 (hbucket_inj hb₂' (heq ▸ hb₃'))
    omega

/-! ### Part 3: `V`-Contraction Engine (`SingleStarInv`) -/

/-- Contracted first word `X' = X[:m - pV]`. -/
def contractX_ss {m q : Nat} (X : PWord m q) (pV : Nat) : PWord (m - pV) q :=
  fun i => X ⟨i.val, by omega⟩

/-- Contracted second word `Y' = Y[:L - pV] ++ Y[L:]` where `L = m - d* - 1`. -/
def contractY_ss {m q : Nat} (Y : PWord m q) (dstar pV : Nat) : PWord (m - pV) q :=
  fun j => if hj : j.val < m - dstar - 1 - pV then Y ⟨j.val, by omega⟩ else Y ⟨j.val + pV, by omega⟩

private theorem fullMatch1_V_min_exists {L q : Nat} {V : PWord L q}
    (h : ∃ p, 0 < p ∧ p < L ∧ FullMatch1 V p) :
    ∃ p₀, 0 < p₀ ∧ p₀ < L ∧ FullMatch1 V p₀ ∧ ∀ p, 0 < p → p < L → FullMatch1 V p → p₀ ≤ p := by
  rcases exists_min_nat h with ⟨p₀, ⟨hp0, hpm, hfm⟩, hmin⟩
  exact ⟨p₀, hp0, hpm, hfm, fun p hp0' hpm' hfm' => hmin p ⟨hp0', hpm', hfm'⟩⟩

private theorem contract_ss_basic {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_le : pV ≤ m - dstar - 1 - dstar - 1) :
    let m' := m - pV
    let X' := contractX_ss X pV
    let Y' := contractY_ss Y dstar pV
    2 * dstar + 2 ≤ m' ∧
    (∀ u : VSlot m' m', pairAt X' Y' u = .star ↔ u = .inl ⟨dstar, by omega⟩) ∧
    (∀ u : VSlot m' m', pairAt X' Y' u ≠ .qmark) ∧
    FullMatchCross X' Y' ((dstar : Int) + 1) := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  dsimp
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro u
    cases u with
    | inl i =>
      change X ⟨i.val, by omega⟩ = .star ↔ Sum.inl i = Sum.inl ⟨dstar, by omega⟩
      constructor
      · intro hst
        have hu := Sum.inl.inj ((hinv.hstar (.inl ⟨i.val, by omega⟩)).mp hst)
        have hv : i.val = dstar := congrArg Fin.val hu
        exact congrArg Sum.inl (Fin.ext hv)
      · intro heq
        have hi := congrArg Fin.val (Sum.inl.inj heq)
        have hidx : (⟨i.val, by omega⟩ : Fin m) = ⟨dstar, by omega⟩ := Fin.ext hi
        rw [hidx]
        exact (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
    | inr j =>
      change contractY_ss Y dstar pV j = .star ↔ (Sum.inr j : VSlot (m - pV) (m - pV)) = Sum.inl ⟨dstar, by omega⟩
      constructor
      · intro hst
        dsimp [contractY_ss] at hst
        split at hst
        · cases (hinv.hstar (.inr ⟨j.val, by omega⟩)).mp hst
        · cases (hinv.hstar (.inr ⟨j.val + pV, by omega⟩)).mp hst
      · intro h; cases h
  · intro u
    cases u with
    | inl i => exact hinv.hnq (.inl ⟨i.val, by omega⟩)
    | inr j =>
      dsimp [pairAt, contractY_ss]
      split
      · exact hinv.hnq (.inr ⟨j.val, by omega⟩)
      · exact hinv.hnq (.inr ⟨j.val + pV, by omega⟩)
  · constructor
    · intro _; omega
    · intro x hx y hy hrel
      have hxy : x = dstar + 1 + y := by omega
      have hy_lt_L' : y < m - dstar - 1 - pV := by omega
      dsimp [contractX_ss, contractY_ss]
      simp only [hy_lt_L', ↓reduceDIte]
      exact hinv.huvz.2 x (by omega) y (by omega) hrel

private theorem fullMatch1_V_proj_short {L q pV p : Nat} {V : PWord L q}
    (_hpV_pos : 0 < pV) (_hpV_lt : pV < L) (hV : FullMatch1 V pV)
    (_hmin_V : ∀ r, 0 < r → r < L → FullMatch1 V r → pV ≤ r)
    (_hp_gt : pV < p) (_hp_lt : p < L) (hfm : FullMatch1 V p) :
    FullMatch1 (fun k : Fin (L - pV) => V ⟨k.val, by omega⟩) (p - pV) := by
  intro k hk
  have hkp : k + p < L := by omega
  have h1 := hfm k hkp
  have h2 := hV (k + (p - pV)) (by omega)
  have hidx : (⟨k + (p - pV) + pV, by omega⟩ : Fin L) = ⟨k + p, hkp⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at h2
  exact h1.trans h2.symm

private theorem contractY_fullMatch1_of_long {m q dstar pV p : Nat} {Y : PWord m q}
    (hm : dstar + 1 ≤ m) (_hL_le : pV < m - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar hm) pV)
    (_hp_ge : pV + dstar + 1 ≤ p) (_hpm : p < m) (hY : FullMatch1 Y p) :
    FullMatch1 (contractY_ss Y dstar pV) (p - pV) := by
  let L := m - dstar - 1
  let L' := L - pV
  intro k hk
  have hk_lt_L' : k < L' := by dsimp [L', L]; omega
  have hk_cond : k < m - dstar - 1 - pV := by dsimp [L', L] at hk_lt_L' ⊢; omega
  dsimp [contractY_ss]
  simp only [hk_cond, ↓reduceDIte]
  by_cases hk2 : k + (p - pV) < m - dstar - 1 - pV
  · simp only [hk2, ↓reduceDIte]
    have hkp : k + p < L := by dsimp [L]; omega
    have h1 := hY k (by omega)
    have h2 := hV (k + (p - pV)) (by dsimp [L] at hkp; omega)
    dsimp [uvzV] at h2
    have hidx : (⟨k + (p - pV) + pV, by omega⟩ : Fin m) = ⟨k + p, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h2
    exact h1.trans h2.symm
  · simp only [hk2, ↓reduceDIte]
    have hidx : (⟨k + (p - pV) + pV, by omega⟩ : Fin m) = ⟨k + p, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hY k (by omega)

/-- `FullMatch1 Y p` descent to `contractY_ss`: either `p ≥ L` (already in `Shell`),
    `p = pV` (when `2*pV + d* ≤ L` or directly `Y' = Y[:m']`), `pV < p ≤ pV + d*`
    (gives `FullMatch1 V' (p - pV)`), or `pV + d* + 1 ≤ p` (gives `FullMatch1 Y' (p - pV)`). -/
private theorem fullMatch1_V_of_lt_L {m q dstar p : Nat} {Y : PWord m q}
    (hm : dstar + 1 ≤ m) (_hpL : p < m - dstar - 1) (hY : FullMatch1 Y p) :
    FullMatch1 (uvzV Y dstar hm) p := fun k hk => hY k (by omega)

private theorem uvz_small_blocks2_descend {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV)
    (hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) r → pV ≤ r)
    (hsmall : 2 * pV + dstar ≤ m - dstar - 1)
    (hb : Blocks2 X Y c) :
    Blocks2 (contractX_ss X pV) (contractY_ss Y dstar pV) c := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  let L := m - dstar - 1
  let m' := m - pV
  let L' := m' - dstar - 1
  let X' := contractX_ss X pV
  let Y' := contractY_ss Y dstar pV
  have hLL' : L' = L - pV := by dsimp [L', m', L]; omega
  have hpV_le_L' : pV + dstar ≤ L' := by omega
  rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
  · -- `Blocks1 X c s`: compare `s` against `L'` (`pV + d* ≤ L'`).
    rcases uvz_blocks1_fullMatch_V hinv hbX with ⟨hs_le, _, hds, hXc⟩
    by_cases hs_lt : s < m'
    · by_cases hs_d : s ≤ dstar
      · -- `s ≤ d*`: stays cleanly inside `X'`, witness at `X'[d*] ↔ X'[d* + s]`.
        left
        refine ⟨s, hbX.1, hs_lt, ?_, ?_⟩
        · intro j hj
          exact hbX.2.2.1 j (by omega)
        · refine ⟨dstar, by omega, Or.inl ?_⟩
          exact ⟨(hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl, hXc⟩
      · -- `d* + 1 ≤ s < m'`: split at `s ≤ L'` vs `L' < s < m'` (Wait: `s ≤ L'` means `d* + s < m'`).
        by_cases hds_lt : dstar + s < m'
        · left
          refine ⟨s, hbX.1, hs_lt, ?_, ?_⟩
          · intro j hj
            exact hbX.2.2.1 j (by omega)
          · refine ⟨dstar, hds_lt, Or.inl ?_⟩
            exact ⟨(hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl, hXc⟩
        · -- Here `m' - d* ≤ s`, so `s ≥ L' + 1 ≥ pV + d* + 1`! Shrink to `s - pV`!
          have hs_ge_pd : pV + dstar + 1 ≤ s := by omega
          left
          refine ⟨s - pV, by omega, by omega, ?_, ?_⟩
          · intro j hj
            have hrel := hbX.2.2.1 j (by omega)
            have hjp : j + (s - pV) + pV = j + s := by omega
            have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
              have hjp_lt : j + (s - pV) ≥ dstar + 1 := by omega
              have h1 := hinv.huvz.2 (j + s) (by omega) (j + s - dstar - 1) (by omega) (by omega)
              have h2 := hinv.huvz.2 (j + (s - pV)) (by omega) (j + (s - pV) - dstar - 1) (by omega) (by omega)
              have hv := hV (j + (s - pV) - dstar - 1) (by omega)
              dsimp [uvzV] at hv
              have hidx1 : (⟨j + (s - pV) - dstar - 1 + pV, by omega⟩ : Fin m) = ⟨j + s - dstar - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx1] at hv
              exact h1.trans (hv.symm.trans h2.symm)
            dsimp [X', contractX_ss]
            rw [← hV_eq]
            exact hrel
          · refine ⟨dstar, by omega, Or.inl ?_⟩
            dsimp [X', contractX_ss]
            have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
            have hV_eq : X ⟨dstar + (s - pV), by omega⟩ = X ⟨dstar + s, hds⟩ := by
              have h1 := hinv.huvz.2 (dstar + s) hds (s - 1) (by omega) (by omega)
              have h2 := hinv.huvz.2 (dstar + (s - pV)) (by omega) (s - 1 - pV) (by omega) (by omega)
              have hv := hV (s - 1 - pV) (by omega)
              dsimp [uvzV] at hv
              have hidx1 : (⟨s - 1 - pV + pV, by omega⟩ : Fin m) = ⟨s - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx1] at hv
              exact h2.trans (hv.trans h1.symm)
            exact ⟨hst, by rw [hV_eq]; exact hXc⟩
    · -- `m' ≤ s`: automatically `pV + d* + 1 ≤ s`.
      have hs_ge_pd : pV + dstar + 1 ≤ s := by omega
      left
      refine ⟨s - pV, by omega, by omega, ?_, ?_⟩
      · intro j hj
        have hrel := hbX.2.2.1 j (by omega)
        have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
          have h1 := hinv.huvz.2 (j + s) (by omega) (j + s - dstar - 1) (by omega) (by omega)
          have h2 := hinv.huvz.2 (j + (s - pV)) (by omega) (j + (s - pV) - dstar - 1) (by omega) (by omega)
          have hv := hV (j + (s - pV) - dstar - 1) (by omega)
          dsimp [uvzV] at hv
          have hidx1 : (⟨j + (s - pV) - dstar - 1 + pV, by omega⟩ : Fin m) = ⟨j + s - dstar - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1] at hv
          exact h1.trans (hv.symm.trans h2.symm)
        dsimp [X', contractX_ss]
        rw [← hV_eq]
        exact hrel
      · refine ⟨dstar, by omega, Or.inl ?_⟩
        dsimp [X', contractX_ss]
        have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        have hV_eq : X ⟨dstar + (s - pV), by omega⟩ = X ⟨dstar + s, hds⟩ := by
          have h1 := hinv.huvz.2 (dstar + s) hds (s - 1) (by omega) (by omega)
          have h2 := hinv.huvz.2 (dstar + (s - pV)) (by omega) (s - 1 - pV) (by omega) (by omega)
          have hv := hV (s - 1 - pV) (by omega)
          dsimp [uvzV] at hv
          have hidx1 : (⟨s - 1 - pV + pV, by omega⟩ : Fin m) = ⟨s - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1] at hv
          exact h2.trans (hv.trans h1.symm)
        exact ⟨hst, by rw [hV_eq]; exact hXc⟩
  · exact absurd hbY (uvz_no_yy_blocks hinv)
  · rcases uvz_blocksCross_range hinv hbC with ⟨hlo, hhi⟩
    by_cases hpos : 1 ≤ delta
    · -- `1 ≤ delta ≤ d*`: survives directly at `delta` in `(X', Y')`!
      right; right
      refine ⟨delta, ?_, ?_⟩
      · intro x hx y hy hrel
        have hx_m : x < m := by omega
        have hy_m : y < m := by omega
        by_cases hy_L' : y < m - dstar - 1 - pV
        · dsimp [X', Y', contractX_ss, contractY_ss]
          simp only [hy_L', ↓reduceDIte]
          exact hbC.1 x hx_m y hy_m hrel
        · -- `L' ≤ y < m'`: since `pV + d* ≤ L'` (`hsmall`) and `1 ≤ delta`, shift `(x + pV, y + pV)`!
          have hx_ge : dstar + 1 + pV ≤ x := by dsimp [L', m', L] at *; omega
          have hx_pV : x + pV < m := by omega
          have hy_pV : y + pV < m := by omega
          have hX_eq : X ⟨x, hx_m⟩ = X ⟨x + pV, hx_pV⟩ := by
            have h1 := hinv.huvz.2 x hx_m (x - dstar - 1) (by omega) (by omega)
            have h2 := hinv.huvz.2 (x + pV) hx_pV (x - dstar - 1 + pV) (by omega) (by omega)
            have hv := hV (x - dstar - 1) (by omega)
            exact h1.trans (hv.trans h2.symm)
          dsimp [X', Y', contractX_ss, contractY_ss]
          simp only [hy_L', ↓reduceDIte]
          rw [hX_eq]
          exact hbC.1 (x + pV) hx_pV (y + pV) hy_pV (by omega)
      · let y0 := (dstar - delta.toNat)
        have hy0 : y0 < m - dstar - 1 - pV := by dsimp [y0, L', m'] at *; omega
        refine ⟨dstar, by omega, y0, by omega, by dsimp [y0]; omega, Or.inl ?_⟩
        dsimp [X', Y', contractX_ss, contractY_ss]
        simp only [hy0, ↓reduceDIte]
        have hrel := (hbC.1 dstar (by omega) y0 (by omega) (by dsimp [y0]; omega)).2.2
        have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        rw [hst] at hrel
        rcases hrel with heq | ⟨_, hc⟩ | ⟨hc, _⟩
        · exact absurd ((hinv.hstar (.inr ⟨y0, by omega⟩)).mp heq.symm) (fun h => by cases h)
        · exact ⟨hst, hc⟩
        · exact absurd hc sym_star_ne_col_ss
    · -- `delta = -r` (`0 ≤ r ≤ m - 1 - d*`)
      let r := (-delta).toNat
      have hr_eq : -(r : Int) = delta := by dsimp [r]; omega
      have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
      rcases uvz_blocksCross_nonpos_fullMatch_Y hinv (by dsimp [r]; omega) hbC' with
        ⟨hdr, hYc, hYfm⟩
      by_cases hr_ge : pV ≤ r
      · -- `pV ≤ r`: contracts cleanly to `YX(r - pV)`!
        right; right
        refine ⟨-((r - pV : Nat) : Int), ?_, ?_⟩
        · intro x hx y hy hrel
          have hy_eq : y = x + (r - pV) := by omega
          by_cases hy_lt_L' : y < m - dstar - 1 - pV
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            have hV_eq : Y ⟨y, by omega⟩ = Y ⟨y + pV, by omega⟩ :=
              hV y (Nat.add_lt_of_lt_sub hy_lt_L')
            rw [hV_eq]
            exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
        · refine ⟨dstar, by omega, dstar + r - pV, by omega, by omega, Or.inl ?_⟩
          have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
          by_cases hy_lt_L' : dstar + r - pV < m - dstar - 1 - pV
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            have hV_eq : Y ⟨dstar + r - pV, by omega⟩ = Y ⟨dstar + r, hdr⟩ := by
              have hv := hV (dstar + r - pV) (Nat.add_lt_of_lt_sub hy_lt_L')
              dsimp [uvzV] at hv
              have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hv
              exact hv
            exact ⟨hst, by rw [hV_eq, hYc]⟩
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
              Fin.ext (by dsimp; omega)
            exact ⟨hst, by rw [hidx, hYc]⟩
      · -- `r < pV` with `2*pV + d* ≤ L`: Fine–Wilf forces `d* + 1 + r = pV` and `FullMatch1 Y pV`!
        have hr_lt : r < pV := by omega
        let qY := dstar + 1 + r
        have hqY_lt_L : qY < L := by dsimp [qY, L]; omega
        have hV_qY : FullMatch1 (uvzV Y dstar (by omega)) qY :=
          fullMatch1_V_of_lt_L (by omega) hqY_lt_L hYfm
        have hqY_ge : pV ≤ qY := hmin_V qY (by dsimp [qY]; omega) hqY_lt_L hV_qY
        have hfw := fullMatch1_fine_wilf hV hV_qY hpV_pos (by dsimp [qY]; omega)
          (by dsimp [qY, L] at *; omega)
        have hg_pos : 0 < Nat.gcd pV qY := Nat.gcd_pos_of_pos_left qY hpV_pos
        have hg_le : Nat.gcd pV qY ≤ pV := Nat.le_of_dvd hpV_pos (Nat.gcd_dvd_left pV qY)
        have hg_lt_L : Nat.gcd pV qY < L := by dsimp [L] at *; omega
        have hg_ge : pV ≤ Nat.gcd pV qY := hmin_V _ hg_pos hg_lt_L hfw
        have hg_eq : Nat.gcd pV qY = pV := by omega
        have hdvd : pV ∣ qY := by rw [← hg_eq]; exact Nat.gcd_dvd_right pV qY
        rcases hdvd with ⟨k, hk⟩
        have hqY_eq_pV : qY = pV := by
          cases k with
          | zero => simp [qY] at hk
          | succ k' =>
            cases k' with
            | zero => simp at hk; exact hk
            | succ k'' =>
              have h2p : 2 * pV ≤ pV * (k'' + 1 + 1) := by
                rw [Nat.mul_comm pV (k'' + 1 + 1)]
                exact Nat.mul_le_mul_right pV (by omega : 2 ≤ k'' + 1 + 1)
              dsimp [qY] at hk
              omega
        -- Hence `d* + 1 + r = pV`, so `FullMatch1 Y pV` holds on ALL of `Y` and `Y' = Y[:m']`!
        have hY_pV : FullMatch1 Y pV := by rw [← hqY_eq_pV]; exact hYfm
        have hY'_eq : ∀ (y : Nat) (hy : y < m'), contractY_ss Y dstar pV ⟨y, hy⟩ = Y ⟨y, by omega⟩ := by
          intro y hy
          dsimp [contractY_ss]
          split
          · rfl
          · have h1 := hY_pV y (by omega)
            exact h1.symm
        right; right
        refine ⟨-(r : Int), ?_, ?_⟩
        · intro x hx y hy hrel
          have hx_m : x < m := by omega
          have hy_m : y < m := by omega
          dsimp [X', Y', contractX_ss]
          rw [hY'_eq y hy]
          exact hbC'.1 x hx_m y hy_m hrel
        · refine ⟨dstar, by omega, dstar + r, by omega, by omega, Or.inl ?_⟩
          have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
          dsimp [X', Y', contractX_ss]
          rw [hY'_eq (dstar + r) (by omega), hYc]
          exact ⟨hst, rfl⟩

/-- `inDom2` domain predicate for `Reach2` projection modulo border `pV`. -/
private def inDom2 (m dstar pV : Nat) : VSlot m m → Prop
  | .inl i => i.val < m - pV ∨ dstar + 1 + pV ≤ i.val
  | .inr j => j.val < m - dstar - 1 - pV ∨ pV ≤ j.val

private def proj2 (m dstar pV : Nat) (hpm : pV < m) : VSlot m m → VSlot (m - pV) (m - pV)
  | .inl i => .inl ⟨if i.val < m - pV then i.val else i.val - pV, by
      split
      · assumption
      · have := i.isLt; omega⟩
  | .inr j => .inr ⟨if j.val < m - dstar - 1 - pV then j.val else j.val - pV, by
      split
      · omega
      · have := j.isLt; omega⟩

private theorem pairAt_proj2 {m q dstar pV : Nat} {X Y : PWord m q}
    (huvz : FullMatchCross X Y ((dstar : Int) + 1)) (hm : dstar + 1 ≤ m)
    (hV : FullMatch1 (uvzV Y dstar hm) pV) (hpV_lt : pV < m - dstar - 1)
    {u : VSlot m m} (hin : inDom2 m dstar pV u) :
    pairAt (contractX_ss X pV) (contractY_ss Y dstar pV) (proj2 m dstar pV (by omega) u) = pairAt X Y u := by
  have hX_eq : ∀ (x : Nat) (hx : dstar + 1 + pV ≤ x) (hxm : x < m),
      X ⟨x - pV, by omega⟩ = X ⟨x, hxm⟩ := by
    intro x hx hxm
    have h1 := huvz.2 (x - pV) (by omega) (x - dstar - 1 - pV) (by omega) (by omega)
    have h2 := huvz.2 x hxm (x - dstar - 1) (by omega) (by omega)
    have hv := hV (x - dstar - 1 - pV) (by omega)
    dsimp [uvzV] at hv
    have hidx : (⟨x - dstar - 1 - pV + pV, by omega⟩ : Fin m) = ⟨x - dstar - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hv
    exact h1.trans (hv.trans h2.symm)
  cases u with
  | inl i =>
    dsimp [proj2, pairAt, contractX_ss]
    split
    · rfl
    · rename_i hge
      rcases hin with h | h
      · exact absurd h hge
      · exact hX_eq i.val h i.isLt
  | inr j =>
    dsimp [proj2, pairAt, contractY_ss]
    by_cases hj : j.val < m - dstar - 1 - pV
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hj_ge : pV ≤ j.val := by
        rcases hin with h | h
        · exact absurd h hj
        · exact h
      by_cases hj' : j.val - pV < m - dstar - 1 - pV
      · simp only [hj', ↓reduceDIte]
        have hj_lt_L : j.val < m - dstar - 1 := by omega
        have hv := hV (j.val - pV) (by omega)
        dsimp [uvzV] at hv
        have hidx : (⟨j.val - pV + pV, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at hv
        exact hv
      · simp only [hj', ↓reduceDIte]
        have hidx : (⟨j.val - pV + pV, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rw [hidx]

private theorem shell_proj2 {m dstar pV : Nat} (hm : 2 * dstar + 3 ≤ m)
    (hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    {u : VSlot m m} (hle : vslotDist2 m m u ≤ dstar) :
    inDom2 m dstar pV u ∧ vslotDist2 (m - pV) (m - pV) (proj2 m dstar pV (by omega) u) ≤ dstar := by
  let L := m - dstar - 1
  let m' := m - pV
  let L' := m' - dstar - 1
  have hm' : 2 * dstar + 2 ≤ m' := by dsimp [m']; omega
  cases u with
  | inl i =>
    dsimp [vslotDist2, slotDist] at hle
    by_cases hi : i.val ≤ dstar
    · have hin : inDom2 m dstar pV (.inl i) := Or.inl (by omega)
      refine ⟨hin, ?_⟩
      dsimp [proj2, vslotDist2, slotDist]
      split <;> omega
    · have him : m - dstar ≤ i.val + 1 := by omega
      have hge : dstar + 1 + pV ≤ i.val := by omega
      have hin : inDom2 m dstar pV (.inl i) := Or.inr hge
      refine ⟨hin, ?_⟩
      dsimp [proj2, vslotDist2, slotDist]
      split <;> omega
  | inr j =>
    dsimp [vslotDist2, slotDist] at hle
    by_cases hj : j.val ≤ dstar
    · have hin : inDom2 m dstar pV (.inr j) := Or.inl (by omega)
      refine ⟨hin, ?_⟩
      dsimp [proj2, vslotDist2, slotDist]
      split <;> omega
    · have hjm : m - 1 - dstar ≤ j.val := by omega
      have hge : pV ≤ j.val := by omega
      have hin : inDom2 m dstar pV (.inr j) := Or.inr hge
      refine ⟨hin, ?_⟩
      dsimp [proj2, vslotDist2, slotDist]
      split <;> omega

private theorem uvz_proj2_near_Z_reach {m q dstar pV : Nat} {X Y : PWord m q}
    (hm : 2 * dstar + 3 ≤ m) (_hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    (huvz : FullMatchCross X Y ((dstar : Int) + 1))
    (_hV : FullMatch1 (uvzV Y dstar (by omega)) pV)
    {j : Nat} (hj_lo : m - dstar - 1 - pV - dstar ≤ j) (hj_hi : j < m - dstar - 1 - pV) :
    Reach2 (contractX_ss X pV) (contractY_ss Y dstar pV) dstar (.inr ⟨j, by omega⟩) := by
  let m' := m - pV
  let X' := contractX_ss X pV
  let Y' := contractY_ss Y dstar pV
  have hx_dist : vslotDist2 m' m' (.inl ⟨dstar + 1 + j, by omega⟩) ≤ dstar := by
    unfold vslotDist2 slotDist
    dsimp [m']
    omega
  have hx_nq : pairAt X' Y' (.inl ⟨dstar + 1 + j, by omega⟩) ≠ .qmark :=
    hnq (.inl ⟨dstar + 1 + j, by omega⟩)
  have hrX : Reach2 X' Y' dstar (.inl ⟨dstar + 1 + j, by omega⟩) :=
    Reach2.shell _ hx_nq hx_dist
  have hfc' : FullMatchCross X' Y' ((dstar : Int) + 1) := by
    constructor
    · intro _; omega
    · intro x hx y hy hrel
      have hyL' : y < m - dstar - 1 - pV := by omega
      dsimp [X', Y', contractX_ss, contractY_ss]
      simp only [hyL', ↓reduceDIte]
      exact huvz.2 x (by omega) y (by omega) hrel
  have hedge : FullMatchEdge X' Y' (.inl ⟨dstar + 1 + j, by omega⟩)
      (.inr ⟨j, by omega⟩) :=
    Or.inr (Or.inr ⟨⟨dstar + 1 + j, by omega⟩, ⟨j, by omega⟩,
      (dstar : Int) + 1, hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
  have hy_nq : pairAt X' Y' (.inr ⟨j, by omega⟩) ≠ .qmark := by
    dsimp [pairAt, Y', contractY_ss]
    simp only [hj_hi, ↓reduceDIte]
    exact hnq (.inr ⟨j, by omega⟩)
  exact Reach2.step _ _ hrX hedge hy_nq

/-- Full `Reach2` projection under `V`-contraction (handles BOTH `2*pV + d* ≤ L` and
    `L + d* + 2 ≤ 2*pV` uniformly!). -/
private theorem uvz_reach2_proj {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) r → pV ≤ r)
    (hcase : 2 * pV + dstar ≤ m - dstar - 1 ∨ m - dstar - 1 + dstar + 2 ≤ 2 * pV) :
    let _m' := m - pV
    let X' := contractX_ss X pV
    let Y' := contractY_ss Y dstar pV
    ∀ {u : VSlot m m}, Reach2 X Y dstar u → inDom2 m dstar pV u →
      Reach2 X' Y' dstar (proj2 m dstar pV (by omega) u) := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  let L := m - dstar - 1
  let m' := m - pV
  let L' := L - pV
  let V := uvzV Y dstar (by omega)
  let V' : PWord (L - pV) q := fun k => V ⟨k.val, by omega⟩
  let X' := contractX_ss X pV
  let Y' := contractY_ss Y dstar pV
  have hL'_eq : L' = L - pV := rfl
  have hpV_lt_L : pV < L := by dsimp [L]; omega
  have hV_min' : ∀ r, 0 < r → r < L → FullMatch1 V r → pV ≤ r := hmin_V
  have hfc' : FullMatchCross X' Y' ((dstar : Int) + 1) := by
    constructor
    · intro _; omega
    · intro x hx y hy hrel
      dsimp [X', Y', contractX_ss, contractY_ss]
      simp only [show y < m - dstar - 1 - pV by omega, ↓reduceDIte]
      exact hinv.huvz.2 x (by omega) y (by omega) hrel
  have hpair_eq : ∀ {w : VSlot m m}, inDom2 m dstar pV w →
      pairAt X' Y' (proj2 m dstar pV (by omega) w) = pairAt X Y w := fun hw =>
    pairAt_proj2 hinv.huvz (by omega) hV hpV_lt_L hw
  have hno_xx_short : ∀ {p : Nat}, 0 < p → p < m → FullMatch1 X p → m - dstar ≤ p := fun hp0 hpm hfm =>
    single_star_no_xx_short hm hinv.hstar hp0 hpm hfm
  have hcross_V_step : ∀ {q0 : Nat} (hq0 : 0 < q0) (hq0_lt : q0 < L') (hVq : FullMatch1 V' q0)
      {k : Nat} (hk : k + q0 < L'),
      Reach2 X' Y' dstar (.inr ⟨k, by omega⟩) →
      Reach2 X' Y' dstar (.inr ⟨k + q0, by omega⟩) := by
    intro q0 hq0 hq0_lt hVq k hk hrk
    have hfc_q : FullMatchCross X' Y' ((dstar + 1 + q0 : Nat) : Int) := by
      constructor
      · intro _; omega
      · intro x hx y hy hrel
        dsimp [X', Y', contractX_ss, contractY_ss]
        simp only [show y < m - dstar - 1 - pV by omega, ↓reduceDIte]
        have hx_eq : x = dstar + 1 + (y + q0) := by omega
        have h1 := hinv.huvz.2 x (by omega) (y + q0) (by omega) (by omega)
        have h2 := hVq y (by dsimp [V'] at *; omega)
        exact h1.trans h2.symm
    have he1 : FullMatchEdge X' Y' (.inr ⟨k, by omega⟩)
        (.inl ⟨dstar + 1 + k + q0, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨dstar + 1 + k + q0, by omega⟩,
        ⟨k, by omega⟩, ((dstar + 1 + q0 : Nat) : Int), hfc_q, by dsimp; omega,
        Or.inr ⟨rfl, rfl⟩⟩)
    have hx_nq : pairAt X' Y' (.inl ⟨dstar + 1 + k + q0, by omega⟩) ≠ .qmark :=
      hinv.hnq (.inl ⟨dstar + 1 + k + q0, by omega⟩)
    have hrX := Reach2.step _ _ hrk he1 hx_nq
    have he2 : FullMatchEdge X' Y' (.inl ⟨dstar + 1 + k + q0, by omega⟩)
        (.inr ⟨k + q0, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨dstar + 1 + k + q0, by omega⟩,
        ⟨k + q0, by omega⟩, (dstar : Int) + 1, hfc', by dsimp; omega,
        Or.inl ⟨rfl, rfl⟩⟩)
    have hy_nq : pairAt X' Y' (.inr ⟨k + q0, by omega⟩) ≠ .qmark := by
      dsimp [pairAt, Y', contractY_ss]
      simp only [show k + q0 < m - dstar - 1 - pV by omega, ↓reduceDIte]
      exact hinv.hnq (.inr ⟨k + q0, by omega⟩)
    exact Reach2.step _ _ hrX he2 hy_nq
  have hcross_V_step_rev : ∀ {q0 : Nat} (hq0 : 0 < q0) (hq0_lt : q0 < L') (hVq : FullMatch1 V' q0)
      {k : Nat} (hk : k + q0 < L'),
      Reach2 X' Y' dstar (.inr ⟨k + q0, by omega⟩) →
      Reach2 X' Y' dstar (.inr ⟨k, by omega⟩) := by
    intro q0 hq0 hq0_lt hVq k hk hrk
    have he1 : FullMatchEdge X' Y' (.inr ⟨k + q0, by omega⟩)
        (.inl ⟨dstar + 1 + k + q0, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨dstar + 1 + k + q0, by omega⟩,
        ⟨k + q0, by omega⟩, (dstar : Int) + 1, hfc', by dsimp; omega,
        Or.inr ⟨rfl, rfl⟩⟩)
    have hx_nq : pairAt X' Y' (.inl ⟨dstar + 1 + k + q0, by omega⟩) ≠ .qmark :=
      hinv.hnq (.inl ⟨dstar + 1 + k + q0, by omega⟩)
    have hrX := Reach2.step _ _ hrk he1 hx_nq
    have hfc_q : FullMatchCross X' Y' ((dstar + 1 + q0 : Nat) : Int) := by
      constructor
      · intro _; omega
      · intro x hx y hy hrel
        dsimp [X', Y', contractX_ss, contractY_ss]
        simp only [show y < m - dstar - 1 - pV by omega, ↓reduceDIte]
        have hx_eq : x = dstar + 1 + (y + q0) := by omega
        have h1 := hinv.huvz.2 x (by omega) (y + q0) (by omega) (by omega)
        have h2 := hVq y (by dsimp [V'] at *; omega)
        exact h1.trans h2.symm
    have he2 : FullMatchEdge X' Y' (.inl ⟨dstar + 1 + k + q0, by omega⟩)
        (.inr ⟨k, by omega⟩) :=
      Or.inr (Or.inr ⟨⟨dstar + 1 + k + q0, by omega⟩,
        ⟨k, by omega⟩, ((dstar + 1 + q0 : Nat) : Int), hfc_q, by dsimp; omega,
        Or.inl ⟨rfl, rfl⟩⟩)
    have hy_nq : pairAt X' Y' (.inr ⟨k, by omega⟩) ≠ .qmark := by
      dsimp [pairAt, Y', contractY_ss]
      simp only [show k < m - dstar - 1 - pV by omega, ↓reduceDIte]
      exact hinv.hnq (.inr ⟨k, by omega⟩)
    exact Reach2.step _ _ hrX he2 hy_nq
  have hXY_in_reach : ∀ {k : Nat} (hk : k < L'),
      (Reach2 X' Y' dstar (.inl ⟨dstar + 1 + k, by omega⟩) ↔
       Reach2 X' Y' dstar (.inr ⟨k, by omega⟩)) := by
    intro k hk
    constructor
    · intro hrl
      have he : FullMatchEdge X' Y' (.inl ⟨dstar + 1 + k, by omega⟩)
          (.inr ⟨k, by omega⟩) :=
        Or.inr (Or.inr ⟨⟨dstar + 1 + k, by omega⟩,
          ⟨k, by omega⟩, (dstar : Int) + 1, hfc', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      have hnq' : pairAt X' Y' (.inr ⟨k, by omega⟩) ≠ .qmark := by
        dsimp [pairAt, Y', contractY_ss]
        simp only [show k < m - dstar - 1 - pV by omega, ↓reduceDIte]
        exact hinv.hnq (.inr ⟨k, by omega⟩)
      exact Reach2.step _ _ hrl he hnq'
    · intro hrr
      have he : FullMatchEdge X' Y' (.inr ⟨k, by omega⟩)
          (.inl ⟨dstar + 1 + k, by omega⟩) :=
        Or.inr (Or.inr ⟨⟨dstar + 1 + k, by omega⟩,
          ⟨k, by omega⟩, (dstar : Int) + 1, hfc', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
      have hnq' : pairAt X' Y' (.inl ⟨dstar + 1 + k, by omega⟩) ≠ .qmark :=
        hinv.hnq (.inl ⟨dstar + 1 + k, by omega⟩)
      exact Reach2.step _ _ hrr he hnq'
  have hV_step_any : ∀ {q0 : Nat} (hq0 : 0 < q0) (hq0_lt : q0 < L) (hVq : FullMatch1 V q0)
      {k₁ k₂ : Nat} (hk1 : k₁ < L) (hk2 : k₂ < L) (hrel : k₂ = k₁ + q0)
      (h1 : k₁ < L' ∨ pV ≤ k₁) (h2 : k₂ < L' ∨ pV ≤ k₂),
      Reach2 X' Y' dstar (.inr ⟨if k₁ < L' then k₁ else k₁ - pV, by split <;> omega⟩) →
      Reach2 X' Y' dstar (.inr ⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩) := by
    intro q0 hq0 hq0_lt hVq k₁ k₂ hk1 hk2 hrel h1 h2 hr1
    have hq_ge : pV ≤ q0 := hV_min' q0 hq0 hq0_lt hVq
    have hk1_lt : k₁ < L' := by omega
    have hpi1 : (⟨if k₁ < L' then k₁ else k₁ - pV, by split <;> omega⟩ : Fin m') =
        ⟨k₁, by omega⟩ := Fin.ext (by simp [hk1_lt])
    rw [hpi1] at hr1
    by_cases hq_eq : q0 = pV
    · subst q0
      by_cases hk2_lt : k₂ < L'
      · have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁ + pV, by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2]
        have hV'_p : FullMatch1 V' pV := fun k hk => hV k (by omega)
        exact hcross_V_step hpV_pos (by omega) hV'_p (by omega) hr1
      · have hk2_ge : pV ≤ k₂ := by
          rcases h2 with h | h
          · exact absurd h hk2_lt
          · exact h
        have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁, by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2]
        exact hr1
    · have hq_gt : pV < q0 := by omega
      by_cases hk2_lt : k₂ < L'
      · have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁ + q0, by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2]
        have hV'_q : FullMatch1 V' q0 := fun k hk => hVq k (by omega)
        exact hcross_V_step hq0 (by omega) hV'_q (by omega) hr1
      · have hk2_ge : pV ≤ k₂ := by
          rcases h2 with h | h
          · exact absurd h hk2_lt
          · exact h
        have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁ + (q0 - pV), by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2]
        have hV'_sub : FullMatch1 V' (q0 - pV) := by
          change FullMatch1 (fun k : Fin (L - pV) => V ⟨k.val, by omega⟩) (q0 - pV)
          exact fullMatch1_V_proj_short hpV_pos hpV_lt_L hV hV_min' hq_gt hq0_lt hVq
        exact hcross_V_step (by omega) (by omega) hV'_sub (by omega) hr1
  have hV_step_any_rev : ∀ {q0 : Nat} (hq0 : 0 < q0) (hq0_lt : q0 < L) (hVq : FullMatch1 V q0)
      {k₁ k₂ : Nat} (hk1 : k₁ < L) (hk2 : k₂ < L) (hrel : k₂ = k₁ + q0)
      (h1 : k₁ < L' ∨ pV ≤ k₁) (h2 : k₂ < L' ∨ pV ≤ k₂),
      Reach2 X' Y' dstar (.inr ⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩) →
      Reach2 X' Y' dstar (.inr ⟨if k₁ < L' then k₁ else k₁ - pV, by split <;> omega⟩) := by
    intro q0 hq0 hq0_lt hVq k₁ k₂ hk1 hk2 hrel h1 h2 hr2
    have hq_ge : pV ≤ q0 := hV_min' q0 hq0 hq0_lt hVq
    have hk1_lt : k₁ < L' := by omega
    have hpi1 : (⟨if k₁ < L' then k₁ else k₁ - pV, by split <;> omega⟩ : Fin m') =
        ⟨k₁, by omega⟩ := Fin.ext (by simp [hk1_lt])
    rw [hpi1]
    by_cases hq_eq : q0 = pV
    · subst q0
      by_cases hk2_lt : k₂ < L'
      · have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁ + pV, by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2] at hr2
        have hV'_p : FullMatch1 V' pV := fun k hk => hV k (by omega)
        exact hcross_V_step_rev hpV_pos (by omega) hV'_p (by omega) hr2
      · have hk2_ge : pV ≤ k₂ := by
          rcases h2 with h | h
          · exact absurd h hk2_lt
          · exact h
        have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁, by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2] at hr2
        exact hr2
    · have hq_gt : pV < q0 := by omega
      by_cases hk2_lt : k₂ < L'
      · have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁ + q0, by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2] at hr2
        have hV'_q : FullMatch1 V' q0 := fun k hk => hVq k (by omega)
        exact hcross_V_step_rev hq0 (by omega) hV'_q (by omega) hr2
      · have hk2_ge : pV ≤ k₂ := by
          rcases h2 with h | h
          · exact absurd h hk2_lt
          · exact h
        have hpi2 : (⟨if k₂ < L' then k₂ else k₂ - pV, by split <;> omega⟩ : Fin m') =
            ⟨k₁ + (q0 - pV), by omega⟩ := Fin.ext (by simp [hk2_lt]; omega)
        rw [hpi2] at hr2
        have hV'_sub : FullMatch1 V' (q0 - pV) := by
          change FullMatch1 (fun k : Fin (L - pV) => V ⟨k.val, by omega⟩) (q0 - pV)
          exact fullMatch1_V_proj_short hpV_pos hpV_lt_L hV hV_min' hq_gt hq0_lt hVq
        exact hcross_V_step_rev (by omega) (by omega) hV'_sub (by omega) hr2
  dsimp only
  intro u hr
  induction hr with
  | shell a hnq_a hle_a =>
    intro hin_a
    have hsh := shell_proj2 hm hpV_le hle_a
    exact Reach2.shell _ (by rw [hpair_eq hin_a]; exact hnq_a) hsh.2
  | @step a b _ hedge hbnq ih =>
    intro hb_in
    by_cases ha_in : inDom2 m dstar pV a
    · have hr_a := ih ha_in
      rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨ia, ja, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hp_ge := hno_xx_short hp0 (by omega) hfmX
        have hsh_b := shell_proj2 hm hpV_le (u := .inl i₂) (by dsimp [vslotDist2, slotDist]; omega)
        exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) hsh_b.2
      · have hp_ge := hno_xx_short hp0 (by omega) hfmX
        have hsh_b := shell_proj2 hm hpV_le (u := .inl i₁) (by dsimp [vslotDist2, slotDist]; omega)
        exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) hsh_b.2
      · -- `FullMatch1 Y p`: `j₁ → j₂ = j₁ + p`
        by_cases hp_lt_L : p < L
        · have hp_ge_pV : pV ≤ p := hV_min' p hp0 hp_lt_L (fullMatch1_V_of_lt_L (by omega) hp_lt_L hfmY)
          by_cases hj2_lt_L : j₂.val < L
          · exact hV_step_any hp0 hp_lt_L (fullMatch1_V_of_lt_L (by omega) hp_lt_L hfmY)
              (by omega) hj2_lt_L hj ha_in hb_in hr_a
          · -- `L ≤ j₂`: `j₂` is in `Z`, so `proj2 (.inr j₂)` is in `Shell(Y')`!
            have hj2_sh : vslotDist2 m m (.inr j₂) ≤ dstar := by
              dsimp [vslotDist2, slotDist, L] at *; omega
            exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) (shell_proj2 hm hpV_le hj2_sh).2
        · -- `L ≤ p`: `j₂` is in `Z`, so `Shell(Y')`!
          have hj2_sh : vslotDist2 m m (.inr j₂) ≤ dstar := by
            dsimp [vslotDist2, slotDist, L] at *; omega
          exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) (shell_proj2 hm hpV_le hj2_sh).2
      · -- `FullMatch1 Y p`: `j₂ → j₁`, `j₂ = j₁ + p`
        by_cases hj1_d : j₁.val ≤ dstar
        · have hj1_sh : vslotDist2 m m (.inr j₁) ≤ dstar := by dsimp [vslotDist2, slotDist]; omega
          exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) (shell_proj2 hm hpV_le hj1_sh).2
        · by_cases hp_lt_L : p < L
          · have hp_ge_pV : pV ≤ p := hV_min' p hp0 hp_lt_L (fullMatch1_V_of_lt_L (by omega) hp_lt_L hfmY)
            by_cases hj2_lt_L : j₂.val < L
            · exact hV_step_any_rev hp0 hp_lt_L (fullMatch1_V_of_lt_L (by omega) hp_lt_L hfmY)
                (by omega) hj2_lt_L hj hb_in ha_in hr_a
            · -- `L ≤ j₂` and `d* < j₁` and `p < L` (`pV ≤ p`).
              have hj1_lt_L : j₁.val < L := by dsimp [L] at *; omega
              by_cases hp_long : pV + dstar + 1 ≤ p
              · -- `p ≥ pV + d* + 1`: `j₁ < L'`, `Y'` has `FullMatch1 Y' (p - pV)`!
                have hj1_lt_L' : j₁.val < L' := by dsimp [L', m', L]; omega
                have hY'_fm := contractY_fullMatch1_of_long (by omega) hpV_lt_L hV hp_long (by omega) hfmY
                have hpi2 : (⟨if j₂.val < m - dstar - 1 - pV then j₂.val else j₂.val - pV,
                    by split <;> dsimp [L] at *; omega; omega⟩ : Fin m') =
                    ⟨j₂.val - pV, by dsimp [m']; omega⟩ :=
                  Fin.ext (by simp [show ¬(j₂.val < m - dstar - 1 - pV) by dsimp [L] at *; omega])
                have hpi1 : (⟨if j₁.val < m - dstar - 1 - pV then j₁.val else j₁.val - pV,
                    by split <;> dsimp [L] at *; omega; omega⟩ : Fin m') =
                    ⟨j₁.val, by dsimp [m']; omega⟩ :=
                  Fin.ext (by simp [show j₁.val < m - dstar - 1 - pV by dsimp [L', m', L] at *; omega])
                dsimp [proj2] at hr_a
                rw [hpi2] at hr_a
                change Reach2 X' Y' dstar (.inr ⟨if j₁.val < m - dstar - 1 - pV then j₁.val else j₁.val - pV, _⟩)
                rw [hpi1]
                have he : FullMatchEdge X' Y' (.inr ⟨j₂.val - pV, by omega⟩)
                    (.inr ⟨j₁.val, by omega⟩) :=
                  Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - pV, by omega⟩,
                    p - pV, by omega, hY'_fm, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                exact Reach2.step _ _ hr_a he (by
                  have := hpair_eq hb_in
                  dsimp [proj2] at this
                  rw [← hpi1, this]
                  exact hbnq)
              · -- `pV ≤ p ≤ pV + d*` and `L ≤ j₂`: split small vs gap!
                have hp_hi : p ≤ pV + dstar := by omega
                rcases hcase with hsmall | hgap
                · -- Small-period case: Fine–Wilf forces `p = pV`!
                  have hV_p := fullMatch1_V_of_lt_L (by omega) hp_lt_L hfmY
                  have hfw := fullMatch1_fine_wilf hV hV_p hpV_pos hp0 (by dsimp [L] at *; omega)
                  have hg_pos : 0 < Nat.gcd pV p := Nat.gcd_pos_of_pos_left p hpV_pos
                  have hg_le : Nat.gcd pV p ≤ pV := Nat.le_of_dvd hpV_pos (Nat.gcd_dvd_left pV p)
                  have hg_ge : pV ≤ Nat.gcd pV p := hV_min' _ hg_pos (by omega) hfw
                  have hg_eq : Nat.gcd pV p = pV := by omega
                  have hdvd : pV ∣ p := by rw [← hg_eq]; exact Nat.gcd_dvd_right pV p
                  rcases hdvd with ⟨k, hk⟩
                  have hp_eq_pV : p = pV := by
                    cases k with
                    | zero => simp at hk; omega
                    | succ k' =>
                      cases k' with
                      | zero => simp at hk; exact hk
                      | succ k'' =>
                        have h2p : 2 * pV ≤ pV * (k'' + 1 + 1) := by
                          rw [Nat.mul_comm pV (k'' + 1 + 1)]
                          exact Nat.mul_le_mul_right pV (by omega : 2 ≤ k'' + 1 + 1)
                        omega
                  have hY_pV : FullMatch1 Y pV := by rw [← hp_eq_pV]; exact hfmY
                  have hY'_pV : FullMatch1 Y' pV := by
                    have hY'_eq : ∀ (y : Nat) (hy : y < m'), Y' ⟨y, hy⟩ = Y ⟨y, by omega⟩ := by
                      intro y hy
                      dsimp [Y', contractY_ss]
                      split
                      · rfl
                      · exact (hY_pV y (by omega)).symm
                    intro k hk
                    rw [hY'_eq k (by omega), hY'_eq (k + pV) hk]
                    exact hY_pV k (by omega)
                  -- In small-period case, `L' ≥ pV + d* ≥ pV`; either `j₁ < L'` (0-shift! impossible since `L ≤ j₁ + pV → L' ≤ j₁`), so `L' ≤ j₁ < L` and `proj2 (.inr j₁) = .inr (j₁ - pV)`!
                  have hj1_ge : L' ≤ j₁.val := by dsimp [L', m', L]; omega
                  have hj1_not_lt : ¬ (j₁.val < m - dstar - 1 - pV) := by dsimp [L', m', L] at *; omega
                  have hj2_not_lt : ¬ (j₂.val < m - dstar - 1 - pV) := by dsimp [L', m', L] at *; omega
                  have hpi1 : (⟨if j₁.val < m - dstar - 1 - pV then j₁.val else j₁.val - pV,
                      by split <;> omega⟩ : Fin m') = ⟨j₁.val - pV, by dsimp [m']; omega⟩ :=
                    Fin.ext (by simp [hj1_not_lt])
                  have hpi2 : (⟨if j₂.val < m - dstar - 1 - pV then j₂.val else j₂.val - pV,
                      by split <;> omega⟩ : Fin m') = ⟨j₂.val - pV, by dsimp [m']; omega⟩ :=
                    Fin.ext (by simp [hj2_not_lt])
                  dsimp [proj2] at hr_a
                  rw [hpi2] at hr_a
                  change Reach2 X' Y' dstar (.inr ⟨if j₁.val < m - dstar - 1 - pV then j₁.val else j₁.val - pV, _⟩)
                  rw [hpi1]
                  have he : FullMatchEdge X' Y' (.inr ⟨j₂.val - pV, by omega⟩)
                      (.inr ⟨j₁.val - pV, by omega⟩) :=
                    Or.inr (Or.inl ⟨⟨j₁.val - pV, by omega⟩, ⟨j₂.val - pV, by omega⟩,
                      pV, hpV_pos, hY'_pV, by dsimp; rw [← hp_eq_pV]; omega, Or.inr ⟨rfl, rfl⟩⟩)
                  exact Reach2.step _ _ hr_a he (by
                    have := hpair_eq hb_in
                    dsimp [proj2] at this
                    rw [← hpi1, this]
                    exact hbnq)
                · -- Gap case: `pV ≤ j₁` makes `j₁ + p ≥ 2*pV ≥ L + d* + 2 > m` impossible; so `j₁ < L'`, hence `j₁ ≥ L' - d*`!
                  have hj1_lt_L' : j₁.val < L' := by
                    rcases hb_in with h | h
                    · exact h
                    · dsimp [L] at *; omega
                  have hj1_lo : m - dstar - 1 - pV - dstar ≤ j₁.val := by dsimp [L] at *; omega
                  have hpi1 : (⟨if j₁.val < m - dstar - 1 - pV then j₁.val else j₁.val - pV,
                      by split <;> omega⟩ : Fin m') = ⟨j₁.val, by dsimp [m']; omega⟩ :=
                    Fin.ext (by simp [show j₁.val < m - dstar - 1 - pV by dsimp [L', m', L] at *; omega])
                  change Reach2 X' Y' dstar (.inr ⟨if j₁.val < m - dstar - 1 - pV then j₁.val else j₁.val - pV, _⟩)
                  rw [hpi1]
                  exact uvz_proj2_near_Z_reach hm hpV_le hinv.hnq hinv.huvz hV hj1_lo
                    (by dsimp [L', m', L] at *; omega)
          · -- `L ≤ p`: since `j₂ = j₁ + p < m`, `j₁ ≤ d*` (contradicts `hj1_d`!).
            omega
      · -- `FullMatchCross X Y delta`: `.inl ia → .inr ja`
        rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
        · have hsh_b := shell_proj2 hm hpV_le (u := .inr ja) (by dsimp [vslotDist2, slotDist]; omega)
          exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) hsh_b.2
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · have hia_eq : ia.val = dstar + 1 + ja.val := by omega
            have hja_lt_L : ja.val < L := by dsimp [L]; omega
            have hja_dom : ja.val < L' ∨ pV ≤ ja.val := hb_in
            have hpi_a : (⟨if ia.val < m - pV then ia.val else ia.val - pV,
                by split <;> omega⟩ : Fin m') =
                ⟨dstar + 1 + (if ja.val < L' then ja.val else ja.val - pV), by
                  split <;> dsimp [L', m', L] at *; omega; omega⟩ := by
              apply Fin.ext
              dsimp [L', m', L]
              split <;> split <;> omega
            change Reach2 X' Y' dstar (.inr ⟨if ja.val < m - dstar - 1 - pV then ja.val else ja.val - pV, _⟩)
            have hpi_b : (⟨if ja.val < m - dstar - 1 - pV then ja.val else ja.val - pV,
                by split <;> omega⟩ : Fin m') =
                ⟨if ja.val < L' then ja.val else ja.val - pV, by split <;> dsimp [L', m', L] at *; omega; omega⟩ :=
              Fin.ext rfl
            rw [hpi_b]
            refine (hXY_in_reach (by split <;> dsimp [L', m', L] at *; omega; omega)).mp ?_
            dsimp [proj2] at hr_a
            rw [hpi_a] at hr_a
            exact hr_a
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            let q0 := (delta - ((dstar : Int) + 1)).toNat
            have hq0_pos : 0 < q0 := by dsimp [q0]; omega
            have hq0_lt : q0 < L := by dsimp [q0, L]; omega
            have hVq : FullMatch1 V q0 := by
              intro k hk
              have h1 := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
              have h2 := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
              exact h2.symm.trans h1
            have hia_eq : ia.val = dstar + 1 + (ja.val + q0) := by dsimp [q0]; omega
            have hjaq_dom : ja.val + q0 < L' ∨ pV ≤ ja.val + q0 := by
              rcases ha_in with h | h
              · left; dsimp [L', m', L] at *; omega
              · right; dsimp [L', m', L] at *; omega
            have hpi_a : (⟨if ia.val < m - pV then ia.val else ia.val - pV,
                by split <;> omega⟩ : Fin m') =
                ⟨dstar + 1 + (if ja.val + q0 < L' then ja.val + q0 else ja.val + q0 - pV), by
                  split <;> dsimp [L', m', L] at *; omega; omega⟩ := by
              apply Fin.ext
              dsimp [L', m', L]
              split <;> split <;> omega
            have hhr_X : Reach2 X' Y' dstar
                (.inl ⟨dstar + 1 + (if ja.val + q0 < L' then ja.val + q0 else ja.val + q0 - pV), by
                  split <;> dsimp [L', m', L] at *; omega; omega⟩) := by
              dsimp [proj2] at hr_a
              rw [hpi_a] at hr_a
              exact hr_a
            have hhr_Y := (hXY_in_reach (by split <;> dsimp [L', m', L] at *; omega; omega)).mp hhr_X
            exact hV_step_any_rev hq0_pos hq0_lt hVq (by dsimp [L] at *; omega) (by dsimp [L] at *; omega) rfl hb_in hjaq_dom hhr_Y
      · -- `FullMatchCross X Y delta`: `.inr ja → .inl ia`
        rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
        · have hsh_b := shell_proj2 hm hpV_le (u := .inl ia) (by dsimp [vslotDist2, slotDist]; omega)
          exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) hsh_b.2
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · have hia_eq : ia.val = dstar + 1 + ja.val := by omega
            have hja_lt_L : ja.val < L := by dsimp [L]; omega
            have hja_dom : ja.val < L' ∨ pV ≤ ja.val := ha_in
            have hpi_a : (⟨if ia.val < m - pV then ia.val else ia.val - pV,
                by split <;> omega⟩ : Fin m') =
                ⟨dstar + 1 + (if ja.val < L' then ja.val else ja.val - pV), by
                  split <;> dsimp [L', m', L] at *; omega; omega⟩ := by
              apply Fin.ext
              dsimp [L', m', L]
              split <;> split <;> omega
            have hpi_a_inr : Reach2 X' Y' dstar
                (.inr ⟨if ja.val < L' then ja.val else ja.val - pV, by split <;> dsimp [L', m', L] at *; omega; omega⟩) := by
              dsimp [proj2, L', m', L] at hr_a ⊢
              exact hr_a
            have hrl := (hXY_in_reach (by split <;> dsimp [L', m', L] at *; omega; omega)).mpr hpi_a_inr
            change Reach2 X' Y' dstar (.inl ⟨if ia.val < m - pV then ia.val else ia.val - pV, _⟩)
            rw [hpi_a]
            exact hrl
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            let q0 := (delta - ((dstar : Int) + 1)).toNat
            have hq0_pos : 0 < q0 := by dsimp [q0]; omega
            have hq0_lt : q0 < L := by dsimp [q0, L]; omega
            have hVq : FullMatch1 V q0 := by
              intro k hk
              have h1 := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
              have h2 := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
              exact h2.symm.trans h1
            have hia_eq : ia.val = dstar + 1 + (ja.val + q0) := by dsimp [q0]; omega
            have hjaq_dom : ja.val + q0 < L' ∨ pV ≤ ja.val + q0 := by
              rcases hb_in with h | h
              · left; dsimp [L', m', L] at *; omega
              · right; dsimp [L', m', L] at *; omega
            have hpi_ja : Reach2 X' Y' dstar
                (.inr ⟨if ja.val < L' then ja.val else ja.val - pV, by split <;> dsimp [L', m', L] at *; omega; omega⟩) := by
              dsimp [proj2, L', m', L] at hr_a ⊢
              exact hr_a
            have hhr_Y := hV_step_any hq0_pos hq0_lt hVq (by dsimp [L] at *; omega) (by dsimp [L] at *; omega) rfl ha_in hjaq_dom hpi_ja
            have hhr_X := (hXY_in_reach (by split <;> dsimp [L', m', L] at *; omega; omega)).mpr hhr_Y
            have hpi_a : (⟨if ia.val < m - pV then ia.val else ia.val - pV,
                by split <;> omega⟩ : Fin m') =
                ⟨dstar + 1 + (if ja.val + q0 < L' then ja.val + q0 else ja.val + q0 - pV), by
                  split <;> dsimp [L', m', L] at *; omega; omega⟩ := by
              apply Fin.ext
              dsimp [L', m', L]
              split <;> split <;> omega
            change Reach2 X' Y' dstar (.inl ⟨if ia.val < m - pV then ia.val else ia.val - pV, _⟩)
            rw [hpi_a]
            exact hhr_X
    · -- `¬ inDom2 m dstar pV a` (`a` is in the gap `[L', pV - 1]`): any `hedge` to `inDom2 b` must land in `Z` (`Shell(Y)`), so `proj2 b` is in `Shell(Y')`!
      have hb_Z : ∃ j : Fin m, b = .inr j ∧ L ≤ j.val := by
        rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨ia, ja, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hp_ge := hno_xx_short hp0 (by omega) hfmX
          dsimp [inDom2] at ha_in
          omega
        · have hp_ge := hno_xx_short hp0 (by omega) hfmX
          dsimp [inDom2] at ha_in
          omega
        · dsimp [inDom2] at ha_in hb_in
          have hp_ge_pV : pV ≤ p := by
            by_cases hpL : p < L
            · exact hV_min' p hp0 hpL (fullMatch1_V_of_lt_L (by omega) hpL hfmY)
            · dsimp [L] at *; omega
          by_cases hj2_L : j₂.val < L
          · exfalso
            omega
          · exact ⟨j₂, rfl, by omega⟩
        · dsimp [inDom2] at ha_in hb_in
          have hp_ge_pV : pV ≤ p := by
            by_cases hpL : p < L
            · exact hV_min' p hp0 hpL (fullMatch1_V_of_lt_L (by omega) hpL hfmY)
            · dsimp [L] at *; omega
          omega
        · rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
          · dsimp [inDom2] at ha_in
            omega
          · by_cases hd_eq : delta = (dstar : Int) + 1
            · dsimp [inDom2] at ha_in hb_in
              omega
            · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
              let q0 := (delta - ((dstar : Int) + 1)).toNat
              have hq0_pos : 0 < q0 := by dsimp [q0]; omega
              have hq0_lt : q0 < L := by dsimp [q0, L]; omega
              have hVq : FullMatch1 V q0 := by
                intro k hk
                have h1 := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
                have h2 := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
                exact h2.symm.trans h1
              have hq_ge : pV ≤ q0 := hV_min' q0 hq0_pos hq0_lt hVq
              dsimp [inDom2] at ha_in
              omega
        · rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
          · dsimp [inDom2] at ha_in
            omega
          · by_cases hd_eq : delta = (dstar : Int) + 1
            · dsimp [inDom2] at ha_in hb_in
              omega
            · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
              let q0 := (delta - ((dstar : Int) + 1)).toNat
              have hq0_pos : 0 < q0 := by dsimp [q0]; omega
              have hq0_lt : q0 < L := by dsimp [q0, L]; omega
              have hVq : FullMatch1 V q0 := by
                intro k hk
                have h1 := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
                have h2 := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
                exact h2.symm.trans h1
              have hq_ge : pV ≤ q0 := hV_min' q0 hq0_pos hq0_lt hVq
              dsimp [inDom2] at ha_in
              omega
      rcases hb_Z with ⟨j, rfl, hjL⟩
      have hsh_b := shell_proj2 hm hpV_le (u := .inr j) (by dsimp [vslotDist2, slotDist, L] at *; omega)
      exact Reach2.shell _ (by rw [hpair_eq hb_in]; exact hbnq) hsh_b.2

private theorem reach2_of_edge_rev {m q dstar : Nat} {X Y : PWord m q}
    {u v : VSlot m m} (he : FullMatchEdge X Y u v)
    (hvnq : pairAt X Y v ≠ .qmark) (hunq : pairAt X Y u ≠ .qmark)
    (hrv : Reach2 X Y dstar v) : Reach2 X Y dstar u := by
  have he_rev : FullMatchEdge X Y v u := by
    rcases he with ⟨i₁, i₂, p, hp0, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, Or.inl ⟨rfl, rfl⟩⟩)
  exact Reach2.step v u hrv he_rev hunq

private theorem gap_k0_lt_m {m dstar pV : Nat} (hm : 2 * dstar + 3 ≤ m)
    (hpV_le : pV ≤ m - dstar - 1 - dstar - 1) : pV - 1 < m := by omega

private theorem gap_pos_bounds {m dstar pV : Nat} {delta : Int} (hm : 2 * dstar + 3 ≤ m)
    (hpV_le : pV ≤ m - dstar - 1 - dstar - 1) (hhi : delta ≤ (dstar : Int)) (hpos : 1 ≤ delta) :
    delta.toNat ≤ dstar ∧ delta.toNat + (pV - 1) < m ∧
      ((delta.toNat + (pV - 1) : Nat) : Int) - delta = ((pV - 1 : Nat) : Int) := by omega

private theorem gap_pos_contra {d k dstar : Nat} (h : d + k = dstar + 1 + k) (hd : d ≤ dstar) : False := by omega

private theorem gap_neg_bounds {k r : Nat} (hle : r ≤ k) (hk : k < m) :
    k - r < m ∧ ((k - r : Nat) : Int) - (-(r : Int)) = (k : Int) := by omega

private theorem gap_neg_contra {k r dstar : Nat} (h : k - r = dstar + 1 + k) : False := by omega

/-- In the gap-isolated case (`L + d* + 2 ≤ 2*pV`, `pV ≤ L - d* - 1`), slot `Y[pV - 1]` is
    isolated from `Reach2`, forcing all blocking shifts past the contracted gap and preserving
    all `4` blocked colours. -/
private theorem uvz_gap_blocks2_descend {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) r → pV ≤ r)
    (hgap : m - dstar - 1 + dstar + 2 ≤ 2 * pV) :
    ∀ {c : Fin q}, (c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃) →
      Blocks2 X Y c → Blocks2 (contractX_ss X pV) (contractY_ss Y dstar pV) c := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  let L := m - dstar - 1
  let m' := m - pV
  let L' := m' - dstar - 1
  let k₀ := pV - 1
  let uY : VSlot m m := .inr ⟨k₀, by dsimp [k₀, L]; omega⟩
  let uX : VSlot m m := .inl ⟨dstar + 1 + k₀, by dsimp [k₀, L]; omega⟩
  have hk₀_lo : dstar + 1 ≤ k₀ := by dsimp [k₀]; omega
  have hk₀_hi : k₀ ≤ L - dstar - 2 := by dsimp [k₀, L]; omega
  have huv : ∀ v : VSlot m m, FullMatchEdge X Y uY v ∨ FullMatchEdge X Y uX v → v = uY ∨ v = uX := by
    intro v hv
    have hno_xx : ∀ {p : Nat}, 0 < p → p < m → FullMatch1 X p → m - dstar ≤ p :=
      fun hp0 hpm hfm => single_star_no_xx_short hm hinv.hstar hp0 hpm hfm
    rcases hv with hY | hX
    · rcases hY with ⟨_, _, _, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
          ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
          ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · dsimp [uY] at h; cases h
      · dsimp [uY] at h; cases h
      · have hj1 : j₁.val = k₀ := (congrArg Fin.val (Sum.inr.inj h1)).symm
        have hp_ge : pV ≤ p := by
          by_cases hpL : p < L
          · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L (by omega) hpL hfmY)
          · dsimp [L] at *; omega
        dsimp [k₀] at hj1
        omega
      · have hj2 : j₂.val = k₀ := (congrArg Fin.val (Sum.inr.inj h1)).symm
        have hp_ge : pV ≤ p := by
          by_cases hpL : p < L
          · exact hmin_V p hp0 hpL (fullMatch1_V_of_lt_L (by omega) hpL hfmY)
          · dsimp [L] at *; omega
        dsimp [k₀] at hj2
        omega
      · dsimp [uY] at h1; cases h1
      · have hja : ja.val = k₀ := (congrArg Fin.val (Sum.inr.inj h1)).symm
        rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
        · dsimp [k₀, L] at hja; omega
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · right; subst h2; apply congrArg Sum.inl; apply Fin.ext; dsimp [uX]; omega
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            let q0 := (delta - ((dstar : Int) + 1)).toNat
            have hq0_pos : 0 < q0 := by dsimp [q0]; omega
            have hq0_lt : q0 < L := by dsimp [q0, L]; omega
            have hVq : FullMatch1 (uvzV Y dstar (by omega)) q0 := by
              intro k hk
              have h1' := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
              have h2' := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
              exact h2'.symm.trans h1'
            have hq_ge := hmin_V q0 hq0_pos hq0_lt hVq
            dsimp [q0, k₀, L] at *; omega
    · rcases hX with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
          ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨ia, ja, delta, hfc, hrel, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hi1 : i₁.val = dstar + 1 + k₀ := (congrArg Fin.val (Sum.inl.inj h1)).symm
        have hp_ge := hno_xx hp0 (by omega) hfmX
        dsimp [k₀, L] at *; omega
      · have hi2 : i₂.val = dstar + 1 + k₀ := (congrArg Fin.val (Sum.inl.inj h1)).symm
        have hp_ge := hno_xx hp0 (by omega) hfmX
        dsimp [k₀, L] at *; omega
      · dsimp [uX] at h1; cases h1
      · dsimp [uX] at h1; cases h1
      · have hia : ia.val = dstar + 1 + k₀ := (congrArg Fin.val (Sum.inl.inj h1)).symm
        rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
        · dsimp [k₀, L] at hia; omega
        · by_cases hd_eq : delta = (dstar : Int) + 1
          · left; subst h2; apply congrArg Sum.inr; apply Fin.ext; dsimp [uY]; omega
          · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
            let q0 := (delta - ((dstar : Int) + 1)).toNat
            have hq0_pos : 0 < q0 := by dsimp [q0]; omega
            have hq0_lt : q0 < L := by dsimp [q0, L]; omega
            have hVq : FullMatch1 (uvzV Y dstar (by omega)) q0 := by
              intro k hk
              have h1' := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
              have h2' := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
              exact h2'.symm.trans h1'
            have hq_ge := hmin_V q0 hq0_pos hq0_lt hVq
            dsimp [q0, k₀] at *; omega
      · dsimp [uX] at h1; cases h1
  have hnr_uY : ¬ Reach2 X Y dstar uY := by
    have hclosed : ∀ w : VSlot m m, Reach2 X Y dstar w → w ≠ uY ∧ w ≠ uX := by
      intro w hw
      induction hw with
      | shell a _ hle =>
        constructor <;> intro heq <;> subst heq <;> dsimp [uY, uX, vslotDist2, slotDist, k₀, L] at hle <;> omega
      | @step a b _ hedge _ ih =>
        have hedge_symm : FullMatchEdge X Y b a := by
          rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
              ⟨j₁, j₂, p, hp0, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
              ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, Or.inl ⟨rfl, rfl⟩⟩)
        constructor <;> intro heq <;> subst heq
        · rcases huv a (Or.inl hedge_symm) with h1 | h2
          · exact ih.1 h1
          · exact ih.2 h2
        · rcases huv a (Or.inr hedge_symm) with h1 | h2
          · exact ih.1 h1
          · exact ih.2 h2
    exact fun hr => (hclosed uY hr).1 rfl
  have huY_not_st : Y ⟨k₀, by dsimp [k₀, L]; omega⟩ ≠ .star := by
    intro hst
    have heq := (hinv.hstar uY).mp hst
    dsimp [uY] at heq
    cases heq
  have huY_nq : Y ⟨k₀, by dsimp [k₀, L]; omega⟩ ≠ .qmark := hinv.hnq uY
  generalize hc_gap : Y ⟨k₀, by dsimp [k₀, L]; omega⟩ = sy
  cases sy with
  | star => exfalso; exact huY_not_st hc_gap
  | qmark => exfalso; exact huY_nq hc_gap
  | col cg =>
    have hcg0 : cg ≠ c₀ := fun h => hnr_uY (hinv.hreach uY (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))
    have hcg1 : cg ≠ c₁ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h]))))
    have hcg2 : cg ≠ c₂ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inr (Or.inl (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))))
    have hcg3 : cg ≠ c₃ := fun h => hnr_uY (hinv.hreach uY (Or.inr (Or.inr (Or.inr (by change Y ⟨k₀, _⟩ = _; rw [hc_gap, h])))))
    have huniq_cg : ∀ v : VSlot m m, pairAt X Y v = .col cg → v = uY ∨ v = uX := by
      intro v hv
      have hcc := hinv.hunreach cg hcg0 hcg1 hcg2 hcg3 uY hc_gap hnr_uY v hv
      clear hv
      induction hcc with
      | refl _ => exact Or.inl rfl
      | @step a _ _ hedge _ ih =>
        rcases ih with rfl | rfl
        · exact huv _ (Or.inl hedge)
        · exact huv _ (Or.inr hedge)
    have hX_gap_col : X ⟨dstar + 1 + k₀, by dsimp [k₀, L]; omega⟩ = .col cg := by
      have hx := hinv.huvz.2 (dstar + 1 + k₀) (by dsimp [k₀, L]; omega) k₀ (by dsimp [k₀, L]; omega) (by omega)
      exact hx.trans hc_gap
    intro c hc_mem hb
    have hne_cg : c ≠ cg := by
      intro h; subst h
      rcases hc_mem with rfl | rfl | rfl | rfl <;> contradiction
    let X' := contractX_ss X pV
    let Y' := contractY_ss Y dstar pV
    rcases hb with ⟨s, hbX⟩ | ⟨s, hbY⟩ | ⟨delta, hbC⟩
    · -- `Blocks1 X c s`: `s ≥ pV + d* + 1` forced!
      rcases uvz_blocks1_fullMatch_V hinv hbX with ⟨hs_le, _, hds, hXc⟩
      have hs_ge_pd : pV + dstar + 1 ≤ s := by
        apply Classical.byContradiction
        intro hlt
        have hs_le_dpV : s ≤ dstar + pV := by omega
        have hrel := (hbX.2.2.1 (dstar + pV - s) (by dsimp [k₀, L] at *; omega)).2.2
        have hidx : (⟨dstar + pV - s + s, by dsimp [k₀, L] at *; omega⟩ : Fin m) =
            ⟨dstar + 1 + k₀, by dsimp [k₀, L]; omega⟩ := Fin.ext (by dsimp [k₀]; omega)
        rw [hidx, hX_gap_col] at hrel
        rcases hrel with heq | ⟨hst, hc⟩ | ⟨hc, hst⟩
        · have hv := huniq_cg (.inl ⟨dstar + pV - s, by dsimp [k₀, L] at *; omega⟩) heq
          rcases hv with h1 | h2
          · dsimp [uY] at h1; cases h1
          · have hval := congrArg Fin.val (Sum.inl.inj h2)
            dsimp [uX, k₀] at hval
            have hs0 := hbX.1
            omega
        · exact hne_cg (sym_col_inj_ss hc).symm
        · exact absurd hst sym_col_ne_star_ss
      left
      refine ⟨s - pV, by omega, by omega, ?_, ?_⟩
      · intro j hj
        have hrel := hbX.2.2.1 j (by omega)
        have hV_eq : X ⟨j + s, by omega⟩ = X ⟨j + (s - pV), by omega⟩ := by
          have h1 := hinv.huvz.2 (j + s) (by omega) (j + s - dstar - 1) (by omega) (by omega)
          have h2 := hinv.huvz.2 (j + (s - pV)) (by omega) (j + (s - pV) - dstar - 1) (by omega) (by omega)
          have hv := hV (j + (s - pV) - dstar - 1) (by omega)
          dsimp [uvzV] at hv
          have hidx1 : (⟨j + (s - pV) - dstar - 1 + pV, by omega⟩ : Fin m) = ⟨j + s - dstar - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1] at hv
          exact h1.trans (hv.symm.trans h2.symm)
        dsimp [X', contractX_ss]
        rw [← hV_eq]
        exact hrel
      · refine ⟨dstar, by omega, Or.inl ?_⟩
        dsimp [X', contractX_ss]
        have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
        have hV_eq : X ⟨dstar + (s - pV), by omega⟩ = X ⟨dstar + s, hds⟩ := by
          have h1 := hinv.huvz.2 (dstar + s) hds (s - 1) (by omega) (by omega)
          have h2 := hinv.huvz.2 (dstar + (s - pV)) (by omega) (s - 1 - pV) (by omega) (by omega)
          have hv := hV (s - 1 - pV) (by omega)
          dsimp [uvzV] at hv
          have hidx1 : (⟨s - 1 - pV + pV, by omega⟩ : Fin m) = ⟨s - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1] at hv
          exact h2.trans (hv.trans h1.symm)
        exact ⟨hst, by rw [hV_eq]; exact hXc⟩
    · exact absurd hbY (uvz_no_yy_blocks hinv)
    · rcases uvz_blocksCross_range hinv hbC with ⟨hlo, hhi⟩
      have hk₀_eq : k₀ = pV - 1 := rfl
      have hk₀_lt : k₀ < m := gap_k0_lt_m hm hpV_le
      by_cases hpos : 1 ≤ delta
      · exfalso
        rcases gap_pos_bounds hm hpV_le hhi hpos with ⟨hdel_le, hx_lt, hrel_int⟩
        have hrel := (hbC.1 (delta.toNat + k₀) hx_lt k₀ hk₀_lt hrel_int).2.2
        rw [hc_gap] at hrel
        rcases hrel with heq | ⟨hst, hc⟩ | ⟨hc, hst⟩
        · have hv := huniq_cg (.inl ⟨delta.toNat + k₀, hx_lt⟩) heq
          rcases hv with h1 | h2
          · dsimp [uY] at h1; cases h1
          · have hval := congrArg Fin.val (Sum.inl.inj h2)
            dsimp [uX, k₀] at hval
            exact gap_pos_contra hval hdel_le
        · exact hne_cg (sym_col_inj_ss hc).symm
        · exact absurd hst sym_col_ne_star_ss
      · let r := (-delta).toNat
        have hr_eq : -(r : Int) = delta := by
          clear hinv hbC huv hnr_uY huniq_cg hX_gap_col X' Y' hV hmin_V hc_gap hcg0 hcg1 hcg2 hcg3 hne_cg hlo hhi huY_not_st huY_nq hgap hm hd1 hk₀_lo hk₀_hi hpV_pos hpV_ge hpV_le uX uY hk₀_lt hk₀_eq
          dsimp [r]; omega
        have hbC' : BlocksCross X Y c (-(r : Int)) := by rw [hr_eq]; exact hbC
        rcases uvz_blocksCross_nonpos_fullMatch_Y hinv (by
          clear hinv hbC hbC' huv hnr_uY huniq_cg hX_gap_col X' Y' hV hmin_V hc_gap hcg0 hcg1 hcg2 hcg3 hne_cg huY_not_st huY_nq hgap hm hd1 hk₀_lo hk₀_hi hpV_pos hpV_ge hpV_le uX uY hk₀_lt hk₀_eq
          dsimp [r]; omega) hbC' with
          ⟨hdr, hYc, _⟩
        have hr_ge : pV ≤ r := by
          apply Classical.byContradiction
          intro hlt
          have hr_le : r ≤ k₀ := by
            clear hinv hbC hbC' huv hnr_uY huniq_cg hX_gap_col X' Y' hV hmin_V hc_gap hcg0 hcg1 hcg2 hcg3 hne_cg hlo hhi huY_not_st huY_nq hgap hm hd1 hk₀_lo hk₀_hi hpV_ge hpV_le uX uY hk₀_lt hr_eq hdr hYc hpos
            rw [hk₀_eq]; exact Nat.le_sub_one_of_lt (Nat.lt_of_not_le hlt)
          rcases gap_neg_bounds hr_le hk₀_lt with ⟨hkr_lt, hrel_int⟩
          have hrel := (hbC'.1 (k₀ - r) hkr_lt k₀ hk₀_lt hrel_int).2.2
          rw [hc_gap] at hrel
          rcases hrel with heq | ⟨hst, hc⟩ | ⟨hc, hst⟩
          · have hv := huniq_cg (.inl ⟨k₀ - r, hkr_lt⟩) heq
            rcases hv with h1 | h2
            · dsimp [uY] at h1; cases h1
            · have hval := congrArg Fin.val (Sum.inl.inj h2)
              dsimp [uX, k₀] at hval
              exact gap_neg_contra hval
          · exact hne_cg (sym_col_inj_ss hc).symm
          · exact absurd hst sym_col_ne_star_ss
        right; right
        refine ⟨-((r - pV : Nat) : Int), ?_, ?_⟩
        · intro x hx y hy hrel
          have hy_eq : y = x + (r - pV) := by omega
          by_cases hy_lt_L' : y < m - dstar - 1 - pV
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            have hV_eq : Y ⟨y, by omega⟩ = Y ⟨y + pV, by omega⟩ :=
              hV y (Nat.add_lt_of_lt_sub hy_lt_L')
            rw [hV_eq]
            exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            exact hbC'.1 x (by omega) (y + pV) (by omega) (by omega)
        · refine ⟨dstar, by omega, dstar + r - pV, by omega, by omega, Or.inl ?_⟩
          have hst : X ⟨dstar, by omega⟩ = .star := (hinv.hstar (.inl ⟨dstar, by omega⟩)).mpr rfl
          by_cases hy_lt_L' : dstar + r - pV < m - dstar - 1 - pV
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            have hV_eq : Y ⟨dstar + r - pV, by omega⟩ = Y ⟨dstar + r, hdr⟩ := by
              have hv := hV (dstar + r - pV) (Nat.add_lt_of_lt_sub hy_lt_L')
              dsimp [uvzV] at hv
              have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hv
              exact hv
            exact ⟨hst, by rw [hV_eq, hYc]⟩
          · dsimp [X', Y', contractX_ss, contractY_ss]
            simp only [hy_lt_L', ↓reduceDIte]
            have hidx : (⟨dstar + r - pV + pV, by omega⟩ : Fin m) = ⟨dstar + r, hdr⟩ :=
              Fin.ext (by dsimp; omega)
            exact ⟨hst, by rw [hidx, hYc]⟩

private theorem unreach_colorConn_to_symPath1_V {m q dstar : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ c : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    {u₀ : VSlot m m} (hnr : ¬ Reach2 X Y dstar u₀)
    {w : VSlot m m} (hc : ColorConn X Y c u₀ w) :
    let L := m - dstar - 1
    let V := uvzV Y dstar (by have := hinv.hm; omega)
    let toIdx : VSlot m m → Nat
      | .inl i => i.val - (dstar + 1)
      | .inr j => j.val
    ∃ (hu : toIdx u₀ < L) (hw : toIdx w < L),
      SymPath1 V (.col c) ⟨toIdx u₀, hu⟩ ⟨toIdx w, hw⟩ := by
  have hm := hinv.hm
  let L := m - dstar - 1
  let V := uvzV Y dstar (by omega)
  have hslot_unreach : ∀ {a : VSlot m m}, ¬ Reach2 X Y dstar a →
      pairAt X Y a ≠ .qmark →
      dstar < vslotDist2 m m a := by
    intro a hna hnq_a
    exact Classical.byContradiction fun hle =>
      hna (Reach2.shell a hnq_a (by omega))
  have hno_xx : ∀ {p : Nat}, 0 < p → p < m → FullMatch1 X p → m - dstar ≤ p := fun hp0 hpm hfm =>
    single_star_no_xx_short hm hinv.hstar hp0 hpm hfm
  induction hc with
  | refl hu =>
    have hgt : dstar < vslotDist2 m m u₀ := hslot_unreach hnr (by rw [hu]; exact sym_col_ne_qmark_ss)
    cases u₀ with
    | inl i =>
      dsimp [vslotDist2, slotDist] at hgt
      have hi_lo : dstar + 1 ≤ i.val := by omega
      have hi_hi : i.val - (dstar + 1) < L := by dsimp [L]; omega
      refine ⟨hi_hi, hi_hi, SymPath1.refl ?_⟩
      rw [uvzV_eq_X hinv.huvz (by omega)]
      have hidx : (⟨dstar + 1 + (i.val - (dstar + 1)), by omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hu
    | inr j =>
      dsimp [vslotDist2, slotDist] at hgt
      have hj_hi : j.val < L := by dsimp [L]; omega
      refine ⟨hj_hi, hj_hi, SymPath1.refl ?_⟩
      exact hu
  | @step a b hc_ab hedge hbc ih =>
    have ha_nr : ¬ Reach2 X Y dstar a := by
      intro hra
      apply hnr
      clear ih hedge hbc
      have hback : ∀ {w : VSlot m m}, ColorConn X Y c u₀ w → ¬ Reach2 X Y dstar w →
          Reach2 X Y dstar w → False := fun _ h1 h2 => h1 h2
      -- Prove directly by symmetry: every `ColorConn` step is reversible in `FullMatchEdge`!
      have hc_rev : ∀ {x y : VSlot m m}, ColorConn X Y c x y → Reach2 X Y dstar y → Reach2 X Y dstar x := by
        intro x y hcc hry
        induction hcc with
        | refl _ => exact hry
        | @step p q _ hedge' _ ih' =>
          apply ih'
          have hnq_p : pairAt X Y p ≠ .qmark := hinv.hnq p
          have hnq_q : pairAt X Y q ≠ .qmark := hinv.hnq q
          exact reach2_of_edge_rev hedge' hnq_q hnq_p hry
      exact hc_rev hc_ab hra
    have hb_nr : ¬ Reach2 X Y dstar b := by
      intro hrb
      apply ha_nr
      exact reach2_of_edge_rev hedge (by rw [hbc]; exact sym_col_ne_qmark_ss) (hinv.hnq a) hrb
    rcases ih with ⟨hu_lt, ha_lt, hp_a⟩
    have hgt_a := hslot_unreach ha_nr (hinv.hnq a)
    have hgt_b := hslot_unreach hb_nr (by rw [hbc]; exact sym_col_ne_qmark_ss)
    rcases hedge with ⟨i₁, i₂, p, hp0, hfmX, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨j₁, j₂, p, hp0, hfmY, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨ia, ja, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hp_ge := hno_xx hp0 (by omega) hfmX
      dsimp [vslotDist2, slotDist] at hgt_a hgt_b
      omega
    · have hp_ge := hno_xx hp0 (by omega) hfmX
      dsimp [vslotDist2, slotDist] at hgt_a hgt_b
      omega
    · dsimp [vslotDist2, slotDist] at hgt_a hgt_b
      have hj2_lt : j₂.val < L := by dsimp [L]; omega
      have hVp : FullMatch1 V p := fullMatch1_V_of_lt_L (by omega) (by omega) hfmY
      have hidx : (⟨j₁.val + p, by dsimp [L]; omega⟩ : Fin L) = ⟨j₂.val, hj2_lt⟩ :=
        Fin.ext (by dsimp; omega)
      refine ⟨hu_lt, hj2_lt, ?_⟩
      have hstep := SymPath1.stepRight p hp0 hVp (by dsimp; omega) hp_a (by rw [hidx]; exact hbc)
      rw [hidx] at hstep
      exact hstep
    · dsimp [vslotDist2, slotDist] at hgt_a hgt_b
      have hj1_lt : j₁.val < L := by dsimp [L]; omega
      have hVp : FullMatch1 V p := fullMatch1_V_of_lt_L (by omega) (by omega) hfmY
      have hidx : (⟨j₂.val - p, by dsimp [L]; omega⟩ : Fin L) = ⟨j₁.val, hj1_lt⟩ :=
        Fin.ext (by dsimp; omega)
      refine ⟨hu_lt, hj1_lt, ?_⟩
      have hstep := SymPath1.stepLeft p hp0 hVp (by dsimp; omega) hp_a (by rw [hidx]; exact hbc)
      rw [hidx] at hstep
      exact hstep
    · rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
      · dsimp [vslotDist2, slotDist] at hgt_a hgt_b; omega
      · by_cases hd_eq : delta = (dstar : Int) + 1
        · dsimp [vslotDist2, slotDist] at hgt_b
          have hja_lt : ja.val < L := by dsimp [L]; omega
          have hidx_eq : (⟨ia.val - (dstar + 1), ha_lt⟩ : Fin L) = ⟨ja.val, hja_lt⟩ :=
            Fin.ext (by dsimp; omega)
          refine ⟨hu_lt, hja_lt, ?_⟩
          rw [← hidx_eq]
          exact hp_a
        · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
          let q0 := (delta - ((dstar : Int) + 1)).toNat
          have hq0_pos : 0 < q0 := by dsimp [q0]; omega
          dsimp [vslotDist2, slotDist] at hgt_b
          have hja_lt : ja.val < L := by dsimp [L]; omega
          have hq0_lt : q0 < L := by dsimp [q0, L]; omega
          have hVq : FullMatch1 V q0 := by
            intro k hk
            have h1 := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
            have h2 := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
            exact h2.symm.trans h1
          have hsub : q0 ≤ ia.val - (dstar + 1) := by dsimp [q0]; omega
          have hidx : (⟨ia.val - (dstar + 1) - q0, by dsimp [L]; omega⟩ : Fin L) = ⟨ja.val, hja_lt⟩ :=
            Fin.ext (by dsimp [q0]; omega)
          refine ⟨hu_lt, hja_lt, ?_⟩
          have hstep := SymPath1.stepLeft q0 hq0_pos hVq hsub hp_a (by rw [hidx]; exact hbc)
          rw [hidx] at hstep
          exact hstep
    · rcases single_star_cross_range (by omega) hinv.hstar hfc with hlo | hhi
      · dsimp [vslotDist2, slotDist] at hgt_a hgt_b; omega
      · by_cases hd_eq : delta = (dstar : Int) + 1
        · dsimp [vslotDist2, slotDist] at hgt_b
          have hia_lt : ia.val - (dstar + 1) < L := by dsimp [L]; omega
          have hidx_eq : (⟨ja.val, ha_lt⟩ : Fin L) = ⟨ia.val - (dstar + 1), hia_lt⟩ :=
            Fin.ext (by dsimp; omega)
          refine ⟨hu_lt, hia_lt, ?_⟩
          rw [← hidx_eq]
          exact hp_a
        · have hd_ge : (dstar : Int) + 2 ≤ delta := by omega
          let q0 := (delta - ((dstar : Int) + 1)).toNat
          have hq0_pos : 0 < q0 := by dsimp [q0]; omega
          dsimp [vslotDist2, slotDist] at hgt_b
          have hia_lt : ia.val - (dstar + 1) < L := by dsimp [L]; omega
          have hq0_lt : q0 < L := by dsimp [q0, L]; omega
          have hVq : FullMatch1 V q0 := by
            intro k hk
            have h1 := hinv.huvz.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) (k + q0) (by dsimp [L] at *; omega) (by omega)
            have h2 := hfc.2 (dstar + 1 + k + q0) (by dsimp [L] at *; omega) k (by dsimp [L] at *; omega) (by dsimp [q0]; omega)
            exact h2.symm.trans h1
          have hadd : ja.val + q0 < L := by dsimp [q0, L]; omega
          have hidx : (⟨ja.val + q0, hadd⟩ : Fin L) = ⟨ia.val - (dstar + 1), hia_lt⟩ :=
            Fin.ext (by dsimp [q0]; omega)
          refine ⟨hu_lt, hia_lt, ?_⟩
          have hstep := SymPath1.stepRight q0 hq0_pos hVq hadd hp_a (by
            rw [hidx]
            dsimp [V]
            rw [uvzV_eq_X hinv.huvz (by omega)]
            have ha' : (⟨dstar + 1 + (ia.val - (dstar + 1)), by omega⟩ : Fin m) = ia :=
              Fin.ext (by dsimp; omega)
            rw [ha']
            exact hbc)
          rw [hidx] at hstep
          exact hstep

private theorem uvz_unreach_colorConn_proj {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) r → pV ≤ r)
    (hcase : 2 * pV + dstar ≤ m - dstar - 1 ∨ m - dstar - 1 + dstar + 2 ≤ 2 * pV) :
    let m' := m - pV
    let X' := contractX_ss X pV
    let Y' := contractY_ss Y dstar pV
    ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u' : VSlot m' m', pairAt X' Y' u' = .col c → ¬ Reach2 X' Y' dstar u' →
        ∀ v' : VSlot m' m', pairAt X' Y' v' = .col c → ColorConn X' Y' c u' v' := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  let L := m - dstar - 1
  let m' := m - pV
  let L' := L - pV
  let V := uvzV Y dstar (by omega)
  let V' : PWord (L - pV) q := fun k => V ⟨k.val, by omega⟩
  let X' := contractX_ss X pV
  let Y' := contractY_ss Y dstar pV
  have hpV_lt_L : pV < L := by dsimp [L]; omega
  have hfc' : FullMatchCross X' Y' ((dstar : Int) + 1) := by
    constructor
    · intro _; omega
    · intro x hx y hy hrel
      have hy_lt_mp : y < m - pV := hy
      have hyL' : y < m - dstar - 1 - pV := by omega
      dsimp [X', Y', contractX_ss, contractY_ss]
      simp only [hyL', ↓reduceDIte]
      exact hinv.huvz.2 x (by omega) y (by omega) hrel
  let lift2 : VSlot m' m' → VSlot m m
    | .inl i' => .inl ⟨i'.val, by dsimp [m'] at *; omega⟩
    | .inr j' => if hj : j'.val < m - dstar - 1 - pV then .inr ⟨j'.val, by omega⟩
                 else .inr ⟨j'.val + pV, by dsimp [m'] at *; omega⟩
  have hlift_dom : ∀ w' : VSlot m' m', inDom2 m dstar pV (lift2 w') := by
    intro w'
    cases w' with
    | inl i' => exact Or.inl i'.isLt
    | inr j' =>
      by_cases hj : j'.val < m - dstar - 1 - pV
      · simp only [lift2, hj, ↓reduceDIte]; exact Or.inl hj
      · simp only [lift2, hj, ↓reduceDIte, inDom2]; right; omega
  have hlift_proj : ∀ w' : VSlot m' m', proj2 m dstar pV (by omega) (lift2 w') = w' := by
    intro w'
    cases w' with
    | inl i' =>
      dsimp [lift2, proj2]
      congr 1; apply Fin.ext; simp [show i'.val < m - pV from i'.isLt]
    | inr j' =>
      dsimp only [lift2]
      by_cases h : j'.val < m - dstar - 1 - pV
      · simp only [h, ↓reduceDIte, ↓reduceIte, proj2]; rfl
      · simp only [h, ↓reduceDIte, proj2]; congr 1; apply Fin.ext
        have h2 : ¬ (j'.val + pV < m - dstar - 1 - pV) := by omega
        simp [h2]
  have hlift_pair : ∀ w' : VSlot m' m', pairAt X Y (lift2 w') = pairAt X' Y' w' := by
    intro w'
    rw [← pairAt_proj2 hinv.huvz (by omega) hV hpV_lt_L (hlift_dom w'), hlift_proj w']
  dsimp only
  intro c hn0 hn1 hn2 hn3 u' hu' hnr' v' hv'
  have hu := hlift_pair u' ▸ hu'
  have hv := hlift_pair v' ▸ hv'
  have hnr_u : ¬ Reach2 X Y dstar (lift2 u') := by
    intro hr_u
    apply hnr'
    have hpr := uvz_reach2_proj hinv hpV_pos hpV_ge hpV_le hV hmin_V hcase hr_u (hlift_dom u')
    rwa [hlift_proj u'] at hpr
  have hc_orig := hinv.hunreach c hn0 hn1 hn2 hn3 (lift2 u') hu hnr_u (lift2 v') hv
  have hV_path := unreach_colorConn_to_symPath1_V hinv hnr_u hc_orig
  rcases hV_path with ⟨_, _, hsym⟩
  have hV_proj := border_proj_symPath1 hpV_pos hpV_lt_L hV hmin_V (rfl : L' = L - pV) hsym
  have hnr_v_orig : ¬ Reach2 X Y dstar (lift2 v') := by
    intro hr_v
    apply hnr_u
    clear hsym hV_proj
    have hc_gen : ∀ {x y : VSlot m m}, ColorConn X Y c x y → Reach2 X Y dstar y → Reach2 X Y dstar x := by
      intro x y hcc hry
      induction hcc with
      | refl _ => exact hry
      | @step a b _ hedge _ ih => exact ih (reach2_of_edge_rev hedge (hinv.hnq b) (hinv.hnq a) hry)
    exact hc_gen hc_orig hr_v
  have hgt_u_orig : dstar < vslotDist2 m m (lift2 u') := Classical.byContradiction fun hle =>
    hnr_u (Reach2.shell _ (by rw [hu]; exact sym_col_ne_qmark_ss) (by omega))
  have hgt_v_orig : dstar < vslotDist2 m m (lift2 v') := Classical.byContradiction fun hle =>
    hnr_v_orig (Reach2.shell _ (by rw [hv]; exact sym_col_ne_qmark_ss) (by omega))
  have hproj_u : ∀ w' : VSlot m' m', pairAt X' Y' w' = .col c →
      dstar < vslotDist2 m m (lift2 w') →
      ∃ (k' : Nat) (hk' : k' < L'),
        (match lift2 w' with | .inl i => i.val - (dstar + 1) | .inr j => j.val) < L' ∧
        (if (match lift2 w' with | .inl i => i.val - (dstar + 1) | .inr j => j.val) < L' then
          (match lift2 w' with | .inl i => i.val - (dstar + 1) | .inr j => j.val)
         else (match lift2 w' with | .inl i => i.val - (dstar + 1) | .inr j => j.val) - pV) = k' ∧
        (w' = .inl ⟨dstar + 1 + k', by dsimp [L', m', L] at *; omega⟩ ∨
         w' = .inr ⟨k', by dsimp [L', m', L] at *; omega⟩) := by
    intro w' hw' hgt_w
    cases w' with
    | inl i' =>
      dsimp [lift2] at hgt_w ⊢
      dsimp [vslotDist2, slotDist] at hgt_w
      have hi'_lo : dstar + 1 ≤ i'.val := by omega
      have hi'_hi : i'.val < m' := i'.isLt
      have hk'_lt : i'.val - (dstar + 1) < L' := by dsimp [L', m']; omega
      refine ⟨i'.val - (dstar + 1), hk'_lt, by simp [hk'_lt], by simp [hk'_lt], Or.inl ?_⟩
      apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
    | inr j' =>
      dsimp [lift2] at hgt_w ⊢
      by_cases hj : j'.val < m - dstar - 1 - pV
      · simp only [hj] at hgt_w ⊢
        have hj'_lt : j'.val < L' := by dsimp [L', m']; omega
        refine ⟨j'.val, hj'_lt, hj'_lt, by simp [hj'_lt], Or.inr ?_⟩
        rfl
      · simp only [hj] at hgt_w
        dsimp [vslotDist2, slotDist] at hgt_w
        dsimp [m'] at *
        omega
  rcases hproj_u u' hu' hgt_u_orig with ⟨ku, hku, hku_in, hku_eq, hu_form⟩
  rcases hproj_u v' hv' hgt_v_orig with ⟨kv, hkv, hkv_in, hkv_eq, hv_form⟩
  have hV_proj' := hV_proj (Or.inl hku_in) (Or.inl hkv_in)
  have hsym_k : SymPath1 V' (.col c) ⟨ku, hku⟩ ⟨kv, hkv⟩ := by
    have h1 : ∀ (a b : Fin L') (ha : a.val = ku) (hb : b.val = kv),
        SymPath1 V' (.col c) a b → SymPath1 V' (.col c) ⟨ku, hku⟩ ⟨kv, hkv⟩ := by
      intro a b ha hb hp
      have ha' : a = ⟨ku, hku⟩ := Fin.ext ha
      have hb' : b = ⟨kv, hkv⟩ := Fin.ext hb
      rw [← ha', ← hb']
      exact hp
    exact h1 _ _ hku_eq hkv_eq hV_proj'
  have hY'_col : ∀ (k : Nat) (hk : k < L'),
      Y' ⟨k, by dsimp [L', m', L] at *; omega⟩ = V' ⟨k, hk⟩ := by
    intro k hk
    dsimp [V', Y', contractY_ss, V, uvzV]
    simp only [show k < m - dstar - 1 - pV by dsimp [L', m', L] at *; omega, ↓reduceDIte]
  have hX'_col : ∀ (k : Nat) (hk : k < L'),
      X' ⟨dstar + 1 + k, by dsimp [L', m', L] at *; omega⟩ = Y' ⟨k, by dsimp [L', m', L] at *; omega⟩ := by
    intro k hk
    exact hfc'.2 (dstar + 1 + k) (by dsimp [L', m', L] at *; omega) k (by dsimp [L', m', L] at *; omega) (by omega)
  have hL'_m : L' = m - dstar - 1 - pV := by dsimp [L', L]
  have hm'_eq : m' = m - pV := rfl
  have hlift_V'_cc : ∀ {a b : Fin L'}, SymPath1 V' (.col c) a b →
      ColorConn X' Y' c (.inr ⟨a.val, by have := a.isLt; omega⟩)
        (.inr ⟨b.val, by have := b.isLt; omega⟩) := by
    intro a b hsp
    induction hsp with
    | refl ha =>
      refine ColorConn.refl _ ?_
      change Y' ⟨a.val, by have := a.isLt; omega⟩ = .col c
      rw [hY'_col a.val a.isLt]
      exact ha
    | @stepRight ka q0 hq0 hV'q hb _ hw ih =>
      have hka_lt := ka.isLt
      have hx_lt : dstar + 1 + ka.val + q0 < m' := by omega
      have hkq_lt_m' : ka.val + q0 < m' := by omega
      have hka_lt_m' : ka.val < m' := by omega
      have hfc_q : FullMatchCross X' Y' ((dstar + 1 + q0 : Nat) : Int) := by
        constructor
        · intro _; omega
        · intro x hx y hy hrel
          have hyL' : y < m - dstar - 1 - pV := by omega
          dsimp [X', Y', contractX_ss, contractY_ss]
          simp only [hyL', ↓reduceDIte]
          have h1 := hinv.huvz.2 x (by omega) (y + q0) (by omega) (by omega)
          have h2 := hV'q y (by omega)
          exact h1.trans h2.symm
      have he1 : FullMatchEdge X' Y' (.inr ⟨ka.val, hka_lt_m'⟩)
          (.inl ⟨dstar + 1 + ka.val + q0, hx_lt⟩) :=
        Or.inr (Or.inr ⟨⟨dstar + 1 + ka.val + q0, hx_lt⟩,
          ⟨ka.val, hka_lt_m'⟩, ((dstar + 1 + q0 : Nat) : Int), hfc_q, by dsimp; omega,
          Or.inr ⟨rfl, rfl⟩⟩)
      have hx_c : pairAt X' Y' (.inl ⟨dstar + 1 + ka.val + q0, hx_lt⟩) = .col c := by
        change X' ⟨dstar + 1 + ka.val + q0, hx_lt⟩ = .col c
        have hidx : (⟨dstar + 1 + ka.val + q0, hx_lt⟩ : Fin m') =
            ⟨dstar + 1 + (ka.val + q0), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hX'_col (ka.val + q0) hb, hY'_col (ka.val + q0) hb]
        exact hw
      have hcc1 := ColorConn.step ih he1 hx_c
      have he2 : FullMatchEdge X' Y' (.inl ⟨dstar + 1 + ka.val + q0, hx_lt⟩)
          (.inr ⟨ka.val + q0, hkq_lt_m'⟩) :=
        Or.inr (Or.inr ⟨⟨dstar + 1 + ka.val + q0, hx_lt⟩,
          ⟨ka.val + q0, hkq_lt_m'⟩, (dstar : Int) + 1, hfc', by dsimp; omega,
          Or.inl ⟨rfl, rfl⟩⟩)
      have hy_c : pairAt X' Y' (.inr ⟨ka.val + q0, hkq_lt_m'⟩) = .col c := by
        change Y' ⟨ka.val + q0, hkq_lt_m'⟩ = .col c
        rw [hY'_col (ka.val + q0) hb]
        exact hw
      exact ColorConn.step hcc1 he2 hy_c
    | @stepLeft ka q0 hq0 hV'q hb _ hw ih =>
      have hka_lt := ka.isLt
      have hx_lt : dstar + 1 + ka.val < m' := by omega
      have hka_lt_m' : ka.val < m' := by omega
      have hsub_lt_m' : ka.val - q0 < m' := by omega
      have hfc_q : FullMatchCross X' Y' ((dstar + 1 + q0 : Nat) : Int) := by
        constructor
        · intro _; omega
        · intro x hx y hy hrel
          have hyL' : y < m - dstar - 1 - pV := by omega
          dsimp [X', Y', contractX_ss, contractY_ss]
          simp only [hyL', ↓reduceDIte]
          have h1 := hinv.huvz.2 x (by omega) (y + q0) (by omega) (by omega)
          have h2 := hV'q y (by omega)
          exact h1.trans h2.symm
      have he1 : FullMatchEdge X' Y' (.inr ⟨ka.val, hka_lt_m'⟩)
          (.inl ⟨dstar + 1 + ka.val, hx_lt⟩) :=
        Or.inr (Or.inr ⟨⟨dstar + 1 + ka.val, hx_lt⟩,
          ⟨ka.val, hka_lt_m'⟩, (dstar : Int) + 1, hfc', by dsimp; omega,
          Or.inr ⟨rfl, rfl⟩⟩)
      have hx_c : pairAt X' Y' (.inl ⟨dstar + 1 + ka.val, hx_lt⟩) = .col c := by
        change X' ⟨dstar + 1 + ka.val, hx_lt⟩ = .col c
        rw [hX'_col ka.val ka.isLt, hY'_col ka.val ka.isLt]
        have h1 := hV'q (ka.val - q0) (by omega)
        have hidx : (⟨ka.val - q0 + q0, by omega⟩ : Fin L') = ka := Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1.symm.trans hw
      have hcc1 := ColorConn.step ih he1 hx_c
      have he2 : FullMatchEdge X' Y' (.inl ⟨dstar + 1 + ka.val, hx_lt⟩)
          (.inr ⟨ka.val - q0, hsub_lt_m'⟩) :=
        Or.inr (Or.inr ⟨⟨dstar + 1 + ka.val, hx_lt⟩,
          ⟨ka.val - q0, hsub_lt_m'⟩, ((dstar + 1 + q0 : Nat) : Int), hfc_q,
          by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
      have hy_c : pairAt X' Y' (.inr ⟨ka.val - q0, hsub_lt_m'⟩) = .col c := by
        change Y' ⟨ka.val - q0, hsub_lt_m'⟩ = .col c
        rw [hY'_col (ka.val - q0) (by omega)]
        exact hw
      exact ColorConn.step hcc1 he2 hy_c
  have hmid := hlift_V'_cc hsym_k
  have hcc_trans : ∀ {a b w : VSlot m' m'}, ColorConn X' Y' c a b → ColorConn X' Y' c b w →
      ColorConn X' Y' c a w := by
    intro a b w h1 h2
    induction h2 with
    | refl _ => exact h1
    | @step _ z _ hedge hw ih => exact ColorConn.step ih hedge hw
  have hstart : ColorConn X' Y' c u' (.inr ⟨ku, by dsimp [L', m', L] at *; omega⟩) := by
    rcases hu_form with hu_eq | hu_eq
    · have hu_c : pairAt X' Y' (.inl ⟨dstar + 1 + ku, by dsimp [L', m', L] at *; omega⟩) = .col c := by
        have h := hu'
        rw [hu_eq] at h
        exact h
      have hcc : ColorConn X' Y' c (.inl ⟨dstar + 1 + ku, by dsimp [L', m', L] at *; omega⟩)
          (.inr ⟨ku, by dsimp [L', m', L] at *; omega⟩) := by
        refine ColorConn.step (ColorConn.refl _ hu_c) ?_ ?_
        · exact Or.inr (Or.inr ⟨⟨dstar + 1 + ku, by dsimp [L', m', L] at *; omega⟩,
            ⟨ku, by dsimp [L', m', L] at *; omega⟩, (dstar : Int) + 1, hfc', by dsimp; omega,
            Or.inl ⟨rfl, rfl⟩⟩)
        · change Y' ⟨ku, by dsimp [L', m', L] at *; omega⟩ = .col c
          rw [← hX'_col ku hku]
          exact hu_c
      exact Eq.mp (congrArg (fun z => ColorConn X' Y' c z _) hu_eq.symm) hcc
    · have hu_c : pairAt X' Y' (.inr ⟨ku, by dsimp [L', m', L] at *; omega⟩) = .col c := by
        have h := hu'
        rw [hu_eq] at h
        exact h
      exact Eq.mp (congrArg (fun z => ColorConn X' Y' c z _) hu_eq.symm) (ColorConn.refl _ hu_c)
  have hend : ColorConn X' Y' c (.inr ⟨kv, by dsimp [L', m', L] at *; omega⟩) v' := by
    rcases hv_form with hv_eq | hv_eq
    · have hv_c : pairAt X' Y' (.inl ⟨dstar + 1 + kv, by dsimp [L', m', L] at *; omega⟩) = .col c := by
        have h := hv'
        rw [hv_eq] at h
        exact h
      have hcc : ColorConn X' Y' c (.inr ⟨kv, by dsimp [L', m', L] at *; omega⟩)
          (.inl ⟨dstar + 1 + kv, by dsimp [L', m', L] at *; omega⟩) := by
        refine ColorConn.step (ColorConn.refl _ ?_) ?_ hv_c
        · change Y' ⟨kv, by dsimp [L', m', L] at *; omega⟩ = .col c
          rw [← hX'_col kv hkv]
          exact hv_c
        · exact Or.inr (Or.inr ⟨⟨dstar + 1 + kv, by dsimp [L', m', L] at *; omega⟩,
            ⟨kv, by dsimp [L', m', L] at *; omega⟩, (dstar : Int) + 1, hfc', by dsimp; omega,
            Or.inr ⟨rfl, rfl⟩⟩)
      exact Eq.mp (congrArg (fun z => ColorConn X' Y' c _ z) hv_eq.symm) hcc
    · have hv_c : pairAt X' Y' (.inr ⟨kv, by dsimp [L', m', L] at *; omega⟩) = .col c := by
        have h := hv'
        rw [hv_eq] at h
        exact h
      exact Eq.mp (congrArg (fun z => ColorConn X' Y' c _ z) hv_eq.symm) (ColorConn.refl _ hv_c)
  exact hcc_trans (hcc_trans hstart hmid) hend

/-- Master `V`-contraction theorem (`2H_single`): whenever `pV` is the minimal period of `V`
    satisfying `d* + 1 ≤ pV ≤ L - d* - 1` and either `2*pV + d* ≤ L` (small-period) or
    `L + d* + 2 ≤ 2*pV` (gap-isolated), contracting `(X, Y) ↦ (contractX_ss, contractY_ss)`
    of length `m' = m - pV ≥ 2*d* + 2` preserves all `SingleStarInv` visibility/connectivity
    conditions and all `4` blocked colours (either closing at `m' = 2*d* + 2` via
    `two_word_ccenter_at_most_three`, or producing a strictly shorter `SingleStarInv` instance). -/
theorem uvz_V_contraction {m q dstar pV : Nat} {X Y : PWord m q}
    {c₀ c₁ c₂ c₃ : Fin q} (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
    (hpV_pos : 0 < pV) (hpV_ge : dstar + 1 ≤ pV) (hpV_le : pV ≤ m - dstar - 1 - dstar - 1)
    (hV : FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) pV)
    (hmin_V : ∀ r, 0 < r → r < m - dstar - 1 → FullMatch1 (uvzV Y dstar (by have := hinv.hm; omega)) r → pV ≤ r)
    (hcase : 2 * pV + dstar ≤ m - dstar - 1 ∨ m - dstar - 1 + dstar + 2 ≤ 2 * pV)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    let m' := m - pV
    let X' := contractX_ss X pV
    let Y' := contractY_ss Y dstar pV
    2 * dstar + 3 ≤ m' ∧
    SingleStarInv X' Y' dstar c₀ c₁ c₂ c₃ ∧
    Blocks2 X' Y' c₀ ∧ Blocks2 X' Y' c₁ ∧ Blocks2 X' Y' c₂ ∧ Blocks2 X' Y' c₃ := by
  have hm := hinv.hm
  have hd1 := hinv.hd1
  let L := m - dstar - 1
  let m' := m - pV
  let L' := m' - dstar - 1
  let X' := contractX_ss X pV
  let Y' := contractY_ss Y dstar pV
  rcases contract_ss_basic hinv hpV_pos hpV_le with ⟨hm'_2d2, hstar', hnq', huvz'⟩
  have hL'_eq : L' = m - dstar - 1 - pV := by dsimp [L', m']; omega
  have hreach' : ∀ u' : VSlot m' m',
      (pairAt X' Y' u' = .col c₀ ∨ pairAt X' Y' u' = .col c₁ ∨
       pairAt X' Y' u' = .col c₂ ∨ pairAt X' Y' u' = .col c₃) →
      Reach2 X' Y' dstar u' := by
    let lift2 : VSlot m' m' → VSlot m m
      | .inl i' => .inl ⟨i'.val, by dsimp [m'] at *; omega⟩
      | .inr j' => if hj : j'.val < m - dstar - 1 - pV then .inr ⟨j'.val, by omega⟩
                   else .inr ⟨j'.val + pV, by dsimp [m'] at *; omega⟩
    have hlift_dom : ∀ w' : VSlot m' m', inDom2 m dstar pV (lift2 w') := fun w' => by
      cases w' with
      | inl i' => exact Or.inl i'.isLt
      | inr j' =>
        by_cases hj : j'.val < m - dstar - 1 - pV
        · simp only [lift2, hj, ↓reduceDIte]; exact Or.inl hj
        · simp only [lift2, hj, ↓reduceDIte, inDom2]; right; omega
    have hlift_proj : ∀ w' : VSlot m' m', proj2 m dstar pV (by omega) (lift2 w') = w' := fun w' => by
      cases w' with
      | inl i' => dsimp [lift2, proj2]; congr 1; apply Fin.ext; simp [show i'.val < m - pV from i'.isLt]
      | inr j' =>
        dsimp only [lift2]
        by_cases h : j'.val < m - dstar - 1 - pV
        · simp only [h, ↓reduceDIte, ↓reduceIte, proj2]; rfl
        · simp only [h, ↓reduceDIte, proj2]; congr 1; apply Fin.ext
          have h2 : ¬ (j'.val + pV < m - dstar - 1 - pV) := by omega
          simp [h2]
    have hlift_pair : ∀ w' : VSlot m' m', pairAt X Y (lift2 w') = pairAt X' Y' w' := fun w' => by
      rw [← pairAt_proj2 hinv.huvz (by omega) hV (by omega) (hlift_dom w'), hlift_proj w']
    intro u' hu'
    have hu_col : pairAt X Y (lift2 u') = .col c₀ ∨ pairAt X Y (lift2 u') = .col c₁ ∨
        pairAt X Y (lift2 u') = .col c₂ ∨ pairAt X Y (lift2 u') = .col c₃ := by
      simpa only [hlift_pair u'] using hu'
    have hpr := uvz_reach2_proj hinv hpV_pos hpV_ge hpV_le hV hmin_V hcase (hinv.hreach (lift2 u') hu_col) (hlift_dom u')
    rwa [hlift_proj u'] at hpr
  have hb0' : Blocks2 X' Y' c₀ := by
    rcases hcase with hsmall | hgap
    · exact uvz_small_blocks2_descend hinv hpV_pos hpV_ge hV hmin_V hsmall hb0
    · exact uvz_gap_blocks2_descend hinv hpV_pos hpV_ge hpV_le hV hmin_V hgap (Or.inl rfl) hb0
  have hb1' : Blocks2 X' Y' c₁ := by
    rcases hcase with hsmall | hgap
    · exact uvz_small_blocks2_descend hinv hpV_pos hpV_ge hV hmin_V hsmall hb1
    · exact uvz_gap_blocks2_descend hinv hpV_pos hpV_ge hpV_le hV hmin_V hgap (Or.inr (Or.inl rfl)) hb1
  have hb2' : Blocks2 X' Y' c₂ := by
    rcases hcase with hsmall | hgap
    · exact uvz_small_blocks2_descend hinv hpV_pos hpV_ge hV hmin_V hsmall hb2
    · exact uvz_gap_blocks2_descend hinv hpV_pos hpV_ge hpV_le hV hmin_V hgap (Or.inr (Or.inr (Or.inl rfl))) hb2
  have hb3' : Blocks2 X' Y' c₃ := by
    rcases hcase with hsmall | hgap
    · exact uvz_small_blocks2_descend hinv hpV_pos hpV_ge hV hmin_V hsmall hb3
    · exact uvz_gap_blocks2_descend hinv hpV_pos hpV_ge hpV_le hV hmin_V hgap (Or.inr (Or.inr (Or.inr rfl))) hb3
  have hm'_ge3 : 2 * dstar + 3 ≤ m' := by
    apply Classical.byContradiction
    intro hnot
    have hm'_le : m' ≤ 2 * dstar + 2 := by omega
    have hmin' : HasMinStarDist2 X' Y' dstar := by
      refine ⟨⟨.inl ⟨dstar, by omega⟩, (hstar' (.inl ⟨dstar, by omega⟩)).mpr rfl, ?_⟩, ?_⟩
      · dsimp [vslotDist2, slotDist]; omega
      · intro u hu
        rw [(hstar' u).mp hu]
        dsimp [vslotDist2, slotDist]; omega
    have hvis' : ∀ u : VSlot m' m', pairAt X' Y' u ≠ .qmark → Reach2 X' Y' dstar u := by
      intro u hnu
      refine Reach2.shell u hnu ?_
      cases u with
      | inl i => dsimp [vslotDist2, slotDist]; omega
      | inr j => dsimp [vslotDist2, slotDist]; omega
    have hsconn' : ∀ u v : VSlot m' m', pairAt X' Y' u = .star → pairAt X' Y' v = .star → StarConn X' Y' u v := by
      intro u v hu hv
      rw [(hstar' u).mp hu, (hstar' v).mp hv]
      exact StarConn.refl _ ((hstar' (.inl ⟨dstar, by omega⟩)).mpr rfl)
    exact two_word_ccenter_at_most_three hmin' hm'_le hm'_le hvis' hsconn'
      h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3'
  refine ⟨hm'_ge3, ⟨hd1, hm'_ge3, hstar', hnq', huvz', hreach',
    uvz_unreach_colorConn_proj hinv hpV_pos hpV_ge hpV_le hV hmin_V hcase⟩,
    hb0', hb1', hb2', hb3'⟩

/-! ### Part 4: Normalization and Master `2H_single` Core Reduction -/

private theorem hasMinStarDist2_swap_ss {m q dstar : Nat} {X Y : PWord m q}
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

private theorem hasMinStarDist2_reverse_ss {m q dstar : Nat} {X Y : PWord m q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 X.reverse Y.reverse dstar := by
  let rev : VSlot m m → VSlot m m
    | .inl i => .inl ⟨m - 1 - i.val, by omega⟩
    | .inr j => .inr ⟨m - 1 - j.val, by omega⟩
  have hpair : ∀ u : VSlot m m, pairAt X.reverse Y.reverse (rev u) = pairAt X Y u := fun u => by
    cases u with
    | inl i =>
      dsimp [rev, pairAt, PWord.reverse]
      congr 1; exact Fin.ext (by dsimp; omega)
    | inr j =>
      dsimp [rev, pairAt, PWord.reverse]
      congr 1; exact Fin.ext (by dsimp; omega)
  have hdist : ∀ u : VSlot m m, vslotDist2 m m (rev u) = vslotDist2 m m u := fun u => by
    cases u with
    | inl i => exact slotDist_reverse i
    | inr j => exact slotDist_reverse j
  have hrev_invol : ∀ u : VSlot m m, rev (rev u) = u := fun u => by
    cases u with
    | inl i => dsimp [rev]; congr 1; apply Fin.ext; dsimp; omega
    | inr j => dsimp [rev]; congr 1; apply Fin.ext; dsimp; omega
  constructor
  · rcases hmin.1 with ⟨v, hvst, hvd⟩
    exact ⟨rev v, by rw [hpair v]; exact hvst, by rw [hdist v]; exact hvd⟩
  · intro u hu
    have hu' : pairAt X Y (rev u) = .star := by rw [← hpair (rev u), hrev_invol u]; exact hu
    have hd := hmin.2 (rev u) hu'
    rw [← hdist (rev u), hrev_invol u] at hd
    exact hd

private theorem reach2_swap_ss {m q dstar : Nat} {X Y : PWord m q}
    {P : VSlot m m → Prop}
    (hreach : ∀ u : VSlot m m, P u → Reach2 X Y dstar u)
    {P' : VSlot m m → Prop}
    (hmap : ∀ w : VSlot m m, P' w → P (match w with | .inl j => .inr j | .inr i => .inl i)) :
    ∀ w : VSlot m m, P' w → Reach2 Y X dstar w := by
  let sw : VSlot m m → VSlot m m
    | .inl i => .inr i
    | .inr j => .inl j
  have hsw_invol : ∀ w, sw (sw w) = w := fun w => by cases w <;> rfl
  have hpair_sw : ∀ w, pairAt Y X (sw w) = pairAt X Y w := fun w => by cases w <;> rfl
  have hedge_sw : ∀ {a b}, FullMatchEdge X Y a b → FullMatchEdge Y X (sw a) (sw b) := by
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
    · refine Or.inr (Or.inr ⟨j, i, -delta, ?_, by omega, ?_⟩)
      · exact ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
          fun y hy x hx hrel' => (hfc.2 x hx y hy (by omega)).symm⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
  have hlift : ∀ {w}, Reach2 X Y dstar w → Reach2 Y X dstar (sw w) := by
    intro w hw
    induction hw with
    | shell a hnq hle =>
      refine Reach2.shell (sw a) (by rw [hpair_sw]; exact hnq) ?_
      cases a <;> exact hle
    | step a b _ he hnq ih =>
      exact Reach2.step (sw a) (sw b) ih (hedge_sw he) (by rw [hpair_sw]; exact hnq)
  intro w hw
  have res := hlift (hreach (sw w) (hmap w hw))
  rw [hsw_invol] at res
  exact res

private def revSlot (m : Nat) : VSlot m m → VSlot m m
  | .inl i => .inl ⟨m - 1 - i.val, by omega⟩
  | .inr j => .inr ⟨m - 1 - j.val, by omega⟩

private theorem revSlot_invol {m : Nat} (w : VSlot m m) : revSlot m (revSlot m w) = w := by
  cases w with
  | inl i => dsimp [revSlot]; congr 1; apply Fin.ext; dsimp; omega
  | inr j => dsimp [revSlot]; congr 1; apply Fin.ext; dsimp; omega

private theorem reach2_reverse_ss {m q dstar : Nat} {X Y : PWord m q}
    {u : VSlot m m} (hr : Reach2 X Y dstar u) :
    Reach2 X.reverse Y.reverse dstar (revSlot m u) := by
  have hpair : ∀ w : VSlot m m, pairAt X.reverse Y.reverse (revSlot m w) = pairAt X Y w := fun w => by
    cases w with
    | inl i => dsimp [revSlot, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
    | inr j => dsimp [revSlot, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
  have hdist : ∀ w : VSlot m m, vslotDist2 m m (revSlot m w) = vslotDist2 m m w := fun w => by
    cases w with
    | inl i => exact slotDist_reverse i
    | inr j => exact slotDist_reverse j
  have hedge : ∀ {a b : VSlot m m}, FullMatchEdge X Y a b → FullMatchEdge X.reverse Y.reverse (revSlot m a) (revSlot m b) := by
    intro a b he
    rcases he with ⟨ia, ib, p, hp0, hfm, hi, hpair'⟩ |
        ⟨ja, jb, p, hp0, hfm, hj, hpair'⟩ |
        ⟨i, j, delta, hfc, hrel, hpair'⟩
    · refine Or.inl ⟨⟨m - 1 - ib.val, by omega⟩, ⟨m - 1 - ia.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
        by dsimp; omega, ?_⟩
      rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨⟨m - 1 - jb.val, by omega⟩, ⟨m - 1 - ja.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
        by dsimp; omega, ?_⟩)
      rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr ⟨⟨m - 1 - i.val, by omega⟩, ⟨m - 1 - j.val, by omega⟩, -delta, ?_, by dsimp; omega, ?_⟩)
      · constructor
        · intro _ h0; exact hfc.1 rfl (by omega)
        · intro x hx y hy hrel'
          dsimp [PWord.reverse]
          exact hfc.2 (m - 1 - x) (by omega) (m - 1 - y) (by omega) (by omega)
      · rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  induction hr with
  | shell a hnq hle =>
    exact Reach2.shell (revSlot m a) (by rw [hpair a]; exact hnq) (by rw [hdist a]; exact hle)
  | step a b _ he hnq ih =>
    exact Reach2.step (revSlot m a) (revSlot m b) ih (hedge he) (by rw [hpair b]; exact hnq)

private theorem colorConn_reverse_ss {m q : Nat} {X Y : PWord m q} {c : Fin q}
    {u v : VSlot m m} (hc : ColorConn X Y c u v) :
    ColorConn X.reverse Y.reverse c (revSlot m u) (revSlot m v) := by
  have hpair : ∀ w : VSlot m m, pairAt X.reverse Y.reverse (revSlot m w) = pairAt X Y w := fun w => by
    cases w with
    | inl i => dsimp [revSlot, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
    | inr j => dsimp [revSlot, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
  have hedge : ∀ {a b : VSlot m m}, FullMatchEdge X Y a b → FullMatchEdge X.reverse Y.reverse (revSlot m a) (revSlot m b) := by
    intro a b he
    rcases he with ⟨ia, ib, p, hp0, hfm, hi, hpair'⟩ |
        ⟨ja, jb, p, hp0, hfm, hj, hpair'⟩ |
        ⟨i, j, delta, hfc, hrel, hpair'⟩
    · refine Or.inl ⟨⟨m - 1 - ib.val, by omega⟩, ⟨m - 1 - ia.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
        by dsimp; omega, ?_⟩
      rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨⟨m - 1 - jb.val, by omega⟩, ⟨m - 1 - ja.val, by omega⟩, p, hp0, fullMatch1_reverse hfm,
        by dsimp; omega, ?_⟩)
      rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr ⟨⟨m - 1 - i.val, by omega⟩, ⟨m - 1 - j.val, by omega⟩, -delta, ?_, by dsimp; omega, ?_⟩)
      · constructor
        · intro _ h0; exact hfc.1 rfl (by omega)
        · intro x hx y hy hrel'
          dsimp [PWord.reverse]
          exact hfc.2 (m - 1 - x) (by omega) (m - 1 - y) (by omega) (by omega)
      · rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  induction hc with
  | refl h => exact ColorConn.refl (revSlot m u) (by rw [hpair u]; exact h)
  | step _ he hw ih => exact ColorConn.step ih (hedge he) (by rw [hpair _]; exact hw)

/-- Normalize any unique-`.star` `SquareRegime2BoundAt` configuration so the unique `.star`
    lies at `X₀[d*]` and `SingleStarInv` holds. -/
theorem single_star_normalize {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (huniq : ∃ u₀ : VSlot m m, ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = u₀)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    ∃ (X₀ Y₀ : PWord m q),
      SingleStarInv X₀ Y₀ dstar c₀ c₁ c₂ c₃ ∧
      Blocks2 X₀ Y₀ c₀ ∧ Blocks2 X₀ Y₀ c₁ ∧ Blocks2 X₀ Y₀ c₂ ∧ Blocks2 X₀ Y₀ c₃ := by
  have hnormX : ∀ {A B : PWord m q} (hminA : HasMinStarDist2 A B dstar)
      {i₀ : Fin m} (huniqA : ∀ u : VSlot m m, pairAt A B u = .star ↔ u = .inl i₀)
      (hnqA : ∀ u : VSlot m m, pairAt A B u ≠ .qmark)
      (hreachA : ∀ u : VSlot m m,
        (pairAt A B u = .col c₀ ∨ pairAt A B u = .col c₁ ∨
         pairAt A B u = .col c₂ ∨ pairAt A B u = .col c₃) →
        Reach2 A B dstar u)
      (hccA : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
        ∀ u v : VSlot m m, pairAt A B u = .col c → pairAt A B v = .col c →
          ColorConn A B c u v)
      (hbA0 : Blocks2 A B c₀) (hbA1 : Blocks2 A B c₁)
      (hbA2 : Blocks2 A B c₂) (hbA3 : Blocks2 A B c₃),
      ∃ (X₀ Y₀ : PWord m q),
        SingleStarInv X₀ Y₀ dstar c₀ c₁ c₂ c₃ ∧
        Blocks2 X₀ Y₀ c₀ ∧ Blocks2 X₀ Y₀ c₁ ∧ Blocks2 X₀ Y₀ c₂ ∧ Blocks2 X₀ Y₀ c₃ := by
    intro A B hminA i₀ huniqA hnqA hreachA hccA hbA0 hbA1 hbA2 hbA3
    have hdi : slotDist m i₀ = dstar := by
      rcases hminA.1 with ⟨v, hvst, hvd⟩
      rw [(huniqA v).mp hvst] at hvd
      exact hvd
    dsimp [slotDist] at hdi
    by_cases hi_eq : i₀.val = dstar
    · have hstarA : ∀ u : VSlot m m, pairAt A B u = .star ↔ u = .inl ⟨dstar, by omega⟩ := by
        intro u
        have heq : (⟨dstar, by omega⟩ : Fin m) = i₀ := Fin.ext hi_eq.symm
        rw [heq]
        exact huniqA u
      have huvzA : FullMatchCross A B ((dstar : Int) + 1) :=
        single_star_forces_uvz hd1 hm hstarA hnqA h01 h02 h03 h12 h13 h23
          hreachA (fun c hn0 hn1 hn2 hn3 u hu _ v hv => hccA c hn0 hn1 hn2 hn3 u v hu hv) hbA0 hbA1 hbA2 hbA3
      exact ⟨A, B, ⟨hd1, hm, hstarA, hnqA, huvzA, hreachA,
        fun c hn0 hn1 hn2 hn3 u hu _ v hv => hccA c hn0 hn1 hn2 hn3 u v hu hv⟩,
        hbA0, hbA1, hbA2, hbA3⟩
    · have him : m - 1 - i₀.val = dstar := by omega
      have hrev_invol : ∀ u, revSlot m (revSlot m u) = u := revSlot_invol
      have hpair_rev : ∀ u, pairAt A.reverse B.reverse (revSlot m u) = pairAt A B u := fun u => by
        cases u with
        | inl i => dsimp [revSlot, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
        | inr j => dsimp [revSlot, pairAt, PWord.reverse]; congr 1; exact Fin.ext (by dsimp; omega)
      have hstarR : ∀ u : VSlot m m, pairAt A.reverse B.reverse u = .star ↔ u = .inl ⟨dstar, by omega⟩ := by
        intro u
        have h1 : pairAt A.reverse B.reverse u = pairAt A B (revSlot m u) := by
          rw [← hpair_rev (revSlot m u), hrev_invol u]
        rw [h1, huniqA (revSlot m u)]
        constructor
        · intro heq
          have heq' := congrArg (revSlot m) heq
          rw [hrev_invol u] at heq'
          rw [heq']
          apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
        · intro heq
          subst heq
          apply congrArg Sum.inl; apply Fin.ext; dsimp [revSlot]; omega
      have hnqR : ∀ u : VSlot m m, pairAt A.reverse B.reverse u ≠ .qmark := by
        intro u
        have h1 : pairAt A.reverse B.reverse u = pairAt A B (revSlot m u) := by
          rw [← hpair_rev (revSlot m u), hrev_invol u]
        rw [h1]
        exact hnqA (revSlot m u)
      have hreachR : ∀ u : VSlot m m,
          (pairAt A.reverse B.reverse u = .col c₀ ∨ pairAt A.reverse B.reverse u = .col c₁ ∨
           pairAt A.reverse B.reverse u = .col c₂ ∨ pairAt A.reverse B.reverse u = .col c₃) →
          Reach2 A.reverse B.reverse dstar u := by
        intro u hu
        have hu' : pairAt A B (revSlot m u) = .col c₀ ∨ pairAt A B (revSlot m u) = .col c₁ ∨
            pairAt A B (revSlot m u) = .col c₂ ∨ pairAt A B (revSlot m u) = .col c₃ := by
          simpa only [← hpair_rev (revSlot m u), hrev_invol u] using hu
        have hr := reach2_reverse_ss (hreachA (revSlot m u) hu')
        rwa [hrev_invol u] at hr
      have hccR : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
          ∀ u v : VSlot m m, pairAt A.reverse B.reverse u = .col c →
            pairAt A.reverse B.reverse v = .col c → ColorConn A.reverse B.reverse c u v := by
        intro c hn0 hn1 hn2 hn3 u v hu hv
        have hu' : pairAt A B (revSlot m u) = .col c := by
          rw [← hpair_rev (revSlot m u), hrev_invol u]; exact hu
        have hv' : pairAt A B (revSlot m v) = .col c := by
          rw [← hpair_rev (revSlot m v), hrev_invol v]; exact hv
        have hc_r := colorConn_reverse_ss (hccA c hn0 hn1 hn2 hn3 (revSlot m u) (revSlot m v) hu' hv')
        rwa [hrev_invol u, hrev_invol v] at hc_r
      have hbR0 := blocks2_reverse hbA0
      have hbR1 := blocks2_reverse hbA1
      have hbR2 := blocks2_reverse hbA2
      have hbR3 := blocks2_reverse hbA3
      have huvzR : FullMatchCross A.reverse B.reverse ((dstar : Int) + 1) :=
        single_star_forces_uvz hd1 hm hstarR hnqR h01 h02 h03 h12 h13 h23
          hreachR (fun c hn0 hn1 hn2 hn3 u hu _ v hv => hccR c hn0 hn1 hn2 hn3 u v hu hv) hbR0 hbR1 hbR2 hbR3
      exact ⟨A.reverse, B.reverse, ⟨hd1, hm, hstarR, hnqR, huvzR, hreachR,
        fun c hn0 hn1 hn2 hn3 u hu _ v hv => hccR c hn0 hn1 hn2 hn3 u v hu hv⟩,
        hbR0, hbR1, hbR2, hbR3⟩
  rcases huniq with ⟨u₀, hu₀⟩
  cases u₀ with
  | inl i₀ => exact hnormX hmin hu₀ hnq hreach hcolconn hb0 hb1 hb2 hb3
  | inr j₀ =>
    let sw : VSlot m m → VSlot m m
      | .inl i => .inr i
      | .inr j => .inl j
    have hsw_invol : ∀ w, sw (sw w) = w := fun w => by cases w <;> rfl
    have hpair_sw : ∀ w, pairAt Y X w = pairAt X Y (sw w) := fun w => by cases w <;> rfl
    have huniq_sw : ∀ u : VSlot m m, pairAt Y X u = .star ↔ u = .inl j₀ := by
      intro u
      rw [hpair_sw u, hu₀ (sw u)]
      constructor
      · intro h; have := congrArg sw h; rw [hsw_invol u] at this; exact this
      · intro h; subst h; rfl
    have hnq_sw : ∀ u : VSlot m m, pairAt Y X u ≠ .qmark := fun u => by
      rw [hpair_sw u]; exact hnq (sw u)
    have hreach_sw : ∀ u : VSlot m m,
        (pairAt Y X u = .col c₀ ∨ pairAt Y X u = .col c₁ ∨
         pairAt Y X u = .col c₂ ∨ pairAt Y X u = .col c₃) →
        Reach2 Y X dstar u := reach2_swap_ss hreach (fun w hw => by simpa only [hpair_sw w] using hw)
    have hcc_sw : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
        ∀ u v : VSlot m m, pairAt Y X u = .col c → pairAt Y X v = .col c →
          ColorConn Y X c u v := by
      intro c hn0 hn1 hn2 hn3 u v hu hv
      have hcc := hcolconn c hn0 hn1 hn2 hn3 (sw u) (sw v) (by rw [← hpair_sw u]; exact hu) (by rw [← hpair_sw v]; exact hv)
      have hedge_sw : ∀ {a b}, FullMatchEdge X Y a b → FullMatchEdge Y X (sw a) (sw b) := by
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
        · refine Or.inr (Or.inr ⟨j, i, -delta, ?_, by omega, ?_⟩)
          · exact ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
              fun y hy x hx hrel' => (hfc.2 x hx y hy (by omega)).symm⟩
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
      have lift : ∀ {a b}, ColorConn X Y c a b → ColorConn Y X c (sw a) (sw b) := by
        intro a b h
        induction h with
        | refl h0 => exact ColorConn.refl _ (by rw [hpair_sw (sw _), hsw_invol _]; exact h0)
        | step _ he hw ih => exact ColorConn.step ih (hedge_sw he) (by rw [hpair_sw (sw _), hsw_invol _]; exact hw)
      have res := lift hcc
      rwa [hsw_invol u, hsw_invol v] at res
    exact hnormX (hasMinStarDist2_swap_ss hmin) huniq_sw hnq_sw hreach_sw hcc_sw
      (blocks2_swap hb0) (blocks2_swap hb1) (blocks2_swap hb2) (blocks2_swap hb3)

private theorem single_star_reduces_to_core_aux :
    ∀ (m : Nat) {q dstar : Nat} (X Y : PWord m q)
      {c₀ c₁ c₂ c₃ : Fin q}
      (hinv : SingleStarInv X Y dstar c₀ c₁ c₂ c₃)
      (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
      (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
      (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
      (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃),
      ∃ (m₀ : Nat) (hm₀ : m₀ ≤ m) (hm₀_ge : 2 * dstar + 3 ≤ m₀) (X₀ Y₀ : PWord m₀ q),
        SingleStarInv X₀ Y₀ dstar c₀ c₁ c₂ c₃ ∧
        Blocks2 X₀ Y₀ c₀ ∧ Blocks2 X₀ Y₀ c₁ ∧ Blocks2 X₀ Y₀ c₂ ∧ Blocks2 X₀ Y₀ c₃ ∧
        (∀ p, 1 ≤ p → p ≤ dstar → ¬ FullMatch1 Y₀ p) ∧
        ((∀ p, 1 ≤ p → p ≤ m₀ - 2 * dstar - 2 →
            ¬ FullMatch1 (uvzV Y₀ dstar (by omega)) p) ∨
         (∃ pV, 1 ≤ pV ∧ pV ≤ m₀ - 2 * dstar - 2 ∧
            FullMatch1 (uvzV Y₀ dstar (by omega)) pV ∧
            (∀ r, 0 < r → r < m₀ - dstar - 1 →
              FullMatch1 (uvzV Y₀ dstar (by omega)) r → pV ≤ r) ∧
            (pV ≤ dstar ∨ (m₀ - 2 * dstar - 1 < 2 * pV ∧ 2 * pV ≤ m₀)))) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q dstar X Y c₀ c₁ c₂ c₃ hinv h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3
    have hm := hinv.hm
    have hd1 := hinv.hd1
    by_cases hpY : ∃ p, 1 ≤ p ∧ p ≤ dstar ∧ FullMatch1 Y p
    · rcases hpY with ⟨p, hp1, hpd, hfmY⟩
      exact absurd h01 (fun _ => uvz_short_pY_at_most_three hinv hp1 hpd hfmY h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3)
    · let L := m - dstar - 1
      let V := uvzV Y dstar (by omega)
      by_cases hexV : ∃ p, 1 ≤ p ∧ p ≤ L - dstar - 1 ∧ FullMatch1 V p
      · rcases fullMatch1_V_min_exists (by rcases hexV with ⟨p, hp1, hp_le, hfm⟩; exact ⟨p, hp1, by dsimp [L] at *; omega, hfm⟩) with
          ⟨pV, hpV_pos, hpV_lt, hV, hmin_V⟩
        have hpV_le : pV ≤ L - dstar - 1 := by
          rcases hexV with ⟨p, hp1, hp_le, hfm⟩
          have := hmin_V p hp1 (by dsimp [L] at *; omega) hfm
          omega
        by_cases hpV_d : pV ≤ dstar
        · refine ⟨m, Nat.le_refl _, hm, X, Y, hinv, hb0, hb1, hb2, hb3,
            fun p hp1 hpd hfm => hpY ⟨p, hp1, hpd, hfm⟩,
            Or.inr ⟨pV, hpV_pos, by dsimp [L] at hpV_le; omega, hV, hmin_V, Or.inl hpV_d⟩⟩
        · have hpV_ge : dstar + 1 ≤ pV := by omega
          by_cases hband : 2 * pV + dstar ≤ L ∨ L + dstar + 2 ≤ 2 * pV
          · rcases uvz_V_contraction hinv hpV_pos hpV_ge (by dsimp [L] at *; omega) hV hmin_V hband
                h01 h02 h03 h12 h13 h23 hb0 hb1 hb2 hb3 with
              ⟨hm'_ge, hinv', hb0', hb1', hb2', hb3'⟩
            have hlt_m : m - pV < m := by omega
            rcases ih (m - pV) hlt_m (contractX_ss X pV) (contractY_ss Y dstar pV) hinv'
                h01 h02 h03 h12 h13 h23 hb0' hb1' hb2' hb3' with
              ⟨m₀, hm₀_le, hm₀_ge, X₀, Y₀, hinv₀, hb₀0, hb₀1, hb₀2, hb₀3, hnY₀, hcore⟩
            exact ⟨m₀, by omega, hm₀_ge, X₀, Y₀, hinv₀, hb₀0, hb₀1, hb₀2, hb₀3, hnY₀, hcore⟩
          · refine ⟨m, Nat.le_refl _, hm, X, Y, hinv, hb0, hb1, hb2, hb3,
              fun p hp1 hpd hfm => hpY ⟨p, hp1, hpd, hfm⟩,
              Or.inr ⟨pV, hpV_pos, by dsimp [L] at hpV_le; omega, hV, hmin_V,
                Or.inr ⟨by dsimp [L] at *; omega, by dsimp [L] at *; omega⟩⟩⟩
      · exact ⟨m, Nat.le_refl _, hm, X, Y, hinv, hb0, hb1, hb2, hb3,
          fun p hp1 hpd hfm => hpY ⟨p, hp1, hpd, hfm⟩, Or.inl (by
            intro p hp1 hp_le hfm
            exact hexV ⟨p, hp1, by dsimp [L]; omega, hfm⟩)⟩

/-- **Master `2H_single` Contraction Theorem**:
    Every hypothetical `SquareRegime2BoundAt m dstar` counterexample with a single `.star`
    slot reduces to an irreducible `SingleStarInv` core `(X₀, Y₀)` of length `m₀ ≤ m`
    (`2*d* + 3 ≤ m₀`) with no short period `1 ≤ p ≤ d*` in `Y₀`, and whose shared block
    `V₀` has either no period `≤ m₀ - 2*d* - 2` (Case 3) or a minimal period `pV` in
    `1 ≤ pV ≤ d*` or Subcase 2c (`m₀ - 2*d* - 1 < 2*pV ≤ m₀`). -/
theorem single_star_reduces_to_core {m q dstar : Nat} {X Y : PWord m q}
    (hd1 : 1 ≤ dstar) (hm : 2 * dstar + 3 ≤ m)
    (hmin : HasMinStarDist2 X Y dstar)
    (huniq : ∃ u₀ : VSlot m m, ∀ u : VSlot m m, pairAt X Y u = .star ↔ u = u₀)
    (hnq : ∀ u : VSlot m m, pairAt X Y u ≠ .qmark)
    {c₀ c₁ c₂ c₃ : Fin q}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hreach : ∀ u : VSlot m m,
      (pairAt X Y u = .col c₀ ∨ pairAt X Y u = .col c₁ ∨
       pairAt X Y u = .col c₂ ∨ pairAt X Y u = .col c₃) →
      Reach2 X Y dstar u)
    (hcolconn : ∀ c : Fin q, c ≠ c₀ → c ≠ c₁ → c ≠ c₂ → c ≠ c₃ →
      ∀ u v : VSlot m m, pairAt X Y u = .col c → pairAt X Y v = .col c →
        ColorConn X Y c u v)
    (hb0 : Blocks2 X Y c₀) (hb1 : Blocks2 X Y c₁)
    (hb2 : Blocks2 X Y c₂) (hb3 : Blocks2 X Y c₃) :
    ∃ (m₀ : Nat) (_hm₀ : m₀ ≤ m) (hm₀_ge : 2 * dstar + 3 ≤ m₀) (X₀ Y₀ : PWord m₀ q),
      SingleStarInv X₀ Y₀ dstar c₀ c₁ c₂ c₃ ∧
      Blocks2 X₀ Y₀ c₀ ∧ Blocks2 X₀ Y₀ c₁ ∧ Blocks2 X₀ Y₀ c₂ ∧ Blocks2 X₀ Y₀ c₃ ∧
      (∀ p, 1 ≤ p → p ≤ dstar → ¬ FullMatch1 Y₀ p) ∧
      ((∀ p, 1 ≤ p → p ≤ m₀ - 2 * dstar - 2 →
          ¬ FullMatch1 (uvzV Y₀ dstar (by omega)) p) ∨
       (∃ pV, 1 ≤ pV ∧ pV ≤ m₀ - 2 * dstar - 2 ∧
          FullMatch1 (uvzV Y₀ dstar (by omega)) pV ∧
          (∀ r, 0 < r → r < m₀ - dstar - 1 →
            FullMatch1 (uvzV Y₀ dstar (by omega)) r → pV ≤ r) ∧
          (pV ≤ dstar ∨ (m₀ - 2 * dstar - 1 < 2 * pV ∧ 2 * pV ≤ m₀)))) := by
  rcases single_star_normalize hd1 hm hmin huniq hnq h01 h02 h03 h12 h13 h23
      hreach hcolconn hb0 hb1 hb2 hb3 with
    ⟨X₁, Y₁, hinv₁, hb10, hb11, hb12, hb13⟩
  exact single_star_reduces_to_core_aux m X₁ Y₁ hinv₁ h01 h02 h03 h12 h13 h23 hb10 hb11 hb12 hb13

end WordOverlapProofs.Pair
