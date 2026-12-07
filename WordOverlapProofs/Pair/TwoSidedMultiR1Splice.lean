/-
  Rectangular two-sided `R1_CX` (`E1`/`E2` simultaneous splice) contraction
  (`rect_r1_e1e2_contract`):
    1. Regime A (`q₀ ≤ mY - q₀`): closes via `rect_r4Y_contract_empty_gap`.
    2. Regime B + `hno_mid`: closes via `rect_r4Y_contract_of_no_mid` on `(X, Y)`.
    3. Regime B + middle cross-match `dM ∈ [0, mX - mY]`: simultaneous splice
       `(r1X' dM q₀ X, r4Y' q₀ Y)` reducing `mX + mY` by `2 * q₀`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.TwoSidedMultiR3Case2

namespace WordOverlapProofs.Pair

/-! ### Part 1: Simultaneous Splice Definitions, Reversal, `HasMinStarDist2`, and `hnq` -/

private def r1X' {mX mY q : Nat} (dM q₀ : Nat) (_hdM_M : dM + mY ≤ mX) (_hq0_le : q₀ ≤ mY)
    (X : PWord mX q) : PWord (mX - q₀) q := fun i =>
  if _ : i.val < dM + (mY - q₀) then X ⟨i.val, by omega⟩ else X ⟨i.val + q₀, by omega⟩

private theorem r1_X_alt {mX mY q : Nat} (dM q₀ : Nat) (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    {X : PWord mX q} {Y : PWord mY q}
    (hfcM : FullMatchCross X Y (dM : Int)) (hq0_fm : FullMatch1 Y q₀)
    (i : Nat) (hi : i < mX - q₀) (hge : dM ≤ i) :
    r1X' dM q₀ hdM_M hq0_le X ⟨i, hi⟩ = X ⟨i + q₀, by omega⟩ := by
  dsimp [r1X']
  split
  · have h1 := hfcM.2 i (by omega) (i - dM) (by omega) (by omega)
    have h2 := hfcM.2 (i + q₀) (by omega) (i - dM + q₀) (by omega) (by omega)
    have hy := hq0_fm (i - dM) (by omega)
    exact h1.trans (hy.trans h2.symm)
  · rfl

private theorem r1_Y_alt {mY q₀ q : Nat} {Y : PWord mY q} (hq0_fm : FullMatch1 Y q₀)
    (j : Nat) (hj : j < mY - q₀) :
    r4Y' q₀ Y ⟨j, hj⟩ = Y ⟨j + q₀, by omega⟩ :=
  hq0_fm j (by omega)

private theorem r1X'_reverse {mX mY q : Nat} (dM q₀ : Nat)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    {X : PWord mX q} {Y : PWord mY q}
    (hfcM : FullMatchCross X Y (dM : Int)) (hq0_fm : FullMatch1 Y q₀) :
    (r1X' dM q₀ hdM_M hq0_le X).reverse =
      r1X' (mX - mY - dM) q₀ (by omega) hq0_le X.reverse := by
  funext i
  have hi := i.isLt
  dsimp [PWord.reverse, r1X']
  split
  · rename_i h1
    split
    · rename_i h2
      have h_eq := r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm (mX - q₀ - 1 - i.val) (by omega) (by omega)
      dsimp [r1X'] at h_eq
      split at h_eq
      · have hidx : (⟨mX - 1 - i.val, by omega⟩ : Fin mX) = ⟨mX - q₀ - 1 - i.val + q₀, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact h_eq
      · omega
    · rename_i h2
      congr 1; exact Fin.ext (by dsimp; omega)
  · rename_i h1
    split
    · rename_i h2
      congr 1; exact Fin.ext (by dsimp; omega)
    · rename_i h2
      omega

private theorem r1_hpX_bnd_of_min {mX mY q dstar pX q₀ : Nat}
    {X : PWord mX q}
    (hXX : StarXXShift X dstar pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hpX_rem_lt : mX - pX < mY - q₀) :
    ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p := by
  intro p hp0 hfm
  have hp_ge : pX ≤ p := Classical.byContradiction fun hlt => hpX_min p hp0 (by omega) hfm
  have hpX_le : pX ≤ mX := by have := hXX.2.1; omega
  omega

private theorem r1_huniq_YX {mX mY q dstar pX q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (_hd1 : 1 ≤ dstar)
    (hXX : StarXXShift X dstar pX)
    (hSY : StarYYShift Y dstar q₀)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂) :
    ∀ a b : Int, a < b → StarCrossShift Y X a → StarCrossShift Y X b →
      HitsGap mY mX q₀ a → HitsGap mY mX q₀ b → ¬ SameRegion mY mX a b := by
  intro a b hab hsca hscb hga hgb hsame
  have hq0_ge : 2 ≤ q₀ := by have := hSY.1; omega
  have hpX_le : pX ≤ mX := by have := hXX.2.1; omega
  have hsc_a : StarCrossShift X Y (-a) := r3c2_starCrossShift_swap hsca
  have hsc_b : StarCrossShift X Y (-b) := r3c2_starCrossShift_swap hscb
  have hg_a : HitsGap mX mY pX (-a) := ⟨by dsimp [HitsGap] at hga ⊢; omega,
    by dsimp [HitsGap] at hga ⊢; omega⟩
  have hg_b : HitsGap mX mY pX (-b) := ⟨by dsimp [HitsGap] at hgb ⊢; omega,
    by dsimp [HitsGap] at hgb ⊢; omega⟩
  have hsame' : SameRegion mX mY (-b) (-a) := by
    rcases hsame with ⟨ha0, hb0⟩ | ⟨ha0, haM, hb0, hbM⟩ | ⟨haM, hbM⟩
    · have ha_nmid : (mX : Int) - mY < -a :=
        Classical.byContradiction fun hle => hno_mid (-a) (by omega) (by omega) hsc_a
      have hb_nmid : (mX : Int) - mY < -b :=
        Classical.byContradiction fun hle => hno_mid (-b) (by omega) (by omega) hsc_b
      exact Or.inr (Or.inr ⟨hb_nmid, ha_nmid⟩)
    · exfalso; omega
    · have ha_neg : -a < 0 :=
        Classical.byContradiction fun hge => hno_mid (-a) (by omega) (by omega) hsc_a
      have hb_neg : -b < 0 :=
        Classical.byContradiction fun hge => hno_mid (-b) (by omega) (by omega) hsc_b
      exact Or.inl ⟨hb_neg, ha_neg⟩
  exact hgap_uniq (-b) (-a) (by omega) hsc_b hsc_a hg_b hg_a hsame'

private theorem r1_starYYShift_reverse {mY q dstar q₀ : Nat} {Y : PWord mY q}
    (hSY : StarYYShift Y dstar q₀) : StarYYShift Y.reverse dstar q₀ :=
  starXXShift_reverse hSY

private theorem r1_hpX_bnd_reverse {mX r q : Nat} {X : PWord mX q}
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - r < p) :
    ∀ p : Nat, 0 < p → FullMatch1 X.reverse p → mX - r < p := fun p hp0 hfm =>
  hpX_bnd p hp0 (PWord.reverse_reverse X ▸ fullMatch1_reverse_tm hfm)

private theorem r1_hgap_uniq_reverse {mX mY q pX : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂) :
    ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X.reverse Y.reverse d₁ →
      StarCrossShift X.reverse Y.reverse d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂ := by
  intro d₁ d₂ hd12 hsc1 hsc2 hg1 hg2 hsame
  let a₁ : Int := (mX : Int) - mY - d₂
  let a₂ : Int := (mX : Int) - mY - d₁
  have hsc1' : StarCrossShift X Y a₁ := by
    have hiff := starCrossShift_reverse_iff X Y a₁
    have heq : (mX : Int) - mY - a₁ = d₂ := by dsimp [a₁]; omega
    rw [heq] at hiff
    exact hiff.mp hsc2
  have hsc2' : StarCrossShift X Y a₂ := by
    have hiff := starCrossShift_reverse_iff X Y a₂
    have heq : (mX : Int) - mY - a₂ = d₁ := by dsimp [a₂]; omega
    rw [heq] at hiff
    exact hiff.mp hsc1
  have hg1' : HitsGap mX mY pX a₁ := by
    have hiff := hitsGap_reverse_iff mX mY pX a₁
    have heq : (mX : Int) - mY - a₁ = d₂ := by dsimp [a₁]; omega
    rw [heq] at hiff
    exact hiff.mp hg2
  have hg2' : HitsGap mX mY pX a₂ := by
    have hiff := hitsGap_reverse_iff mX mY pX a₂
    have heq : (mX : Int) - mY - a₂ = d₁ := by dsimp [a₂]; omega
    rw [heq] at hiff
    exact hiff.mp hg1
  have hsame' : SameRegion mX mY a₁ a₂ := by
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨by dsimp [a₁]; omega, by dsimp [a₂]; omega⟩)
    · exact Or.inr (Or.inl ⟨by dsimp [a₁]; omega, by dsimp [a₁]; omega,
        by dsimp [a₂]; omega, by dsimp [a₂]; omega⟩)
    · exact Or.inl ⟨by dsimp [a₁]; omega, by dsimp [a₂]; omega⟩
  exact hgap_uniq a₁ a₂ (by dsimp [a₁, a₂]; omega) hsc1' hsc2' hg1' hg2' hsame'

private theorem r1_min_new {mX mY q dstar dM q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hmin : HasMinStarDist2 X Y dstar) (hSY : StarYYShift Y dstar q₀)
    (hfcM : FullMatchCross X Y (dM : Int)) :
    HasMinStarDist2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar := by
  have hrem := r3c2_rem_ge hmin hSY
  have hSY' := hSY
  rcases hSY' with ⟨_, _, hq0_fm, j_st, hj_st_bnd, hst_j⟩
  have hjd_st : dstar ≤ j_st := by
    have h := hmin.2 (.inr ⟨j_st, by omega⟩) hst_j
    dsimp [vslotDist2, slotDist] at h
    omega
  have hmin_ge : ∀ u : VSlot (mX - q₀) (mY - q₀),
      pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u = .star →
      dstar ≤ vslotDist2 (mX - q₀) (mY - q₀) u := by
    intro u hu
    cases u with
    | inl i =>
      have hi_lt := i.isLt
      dsimp [pairAt] at hu
      have hleft : dstar ≤ i.val := by
        by_cases hid : i.val < dM + (mY - q₀)
        · have hx_st : X ⟨i.val, by omega⟩ = .star := by
            dsimp [r1X'] at hu; split at hu; exact hu; omega
          have h := hmin.2 (.inl ⟨i.val, by omega⟩) hx_st
          dsimp [vslotDist2, slotDist] at h; omega
        · omega
      have hright : dstar ≤ (mX - q₀) - 1 - i.val := by
        by_cases hidM : dM ≤ i.val
        · have h_eq := r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm i.val hi_lt hidM
          have hx_st : X ⟨i.val + q₀, by omega⟩ = .star := by rw [← h_eq]; exact hu
          have h := hmin.2 (.inl ⟨i.val + q₀, by omega⟩) hx_st
          dsimp [vslotDist2, slotDist] at h; omega
        · omega
      dsimp [vslotDist2, slotDist]; omega
    | inr j =>
      have hst : Y ⟨j.val, by omega⟩ = .star := hu
      have hst2 : Y ⟨j.val + q₀, by omega⟩ = .star := by
        have he := hq0_fm j.val (by omega)
        rw [← he]; exact hst
      have hd1 := hmin.2 (.inr ⟨j.val, by omega⟩) hst
      have hd2 := hmin.2 (.inr ⟨j.val + q₀, by omega⟩) hst2
      dsimp [vslotDist2, slotDist] at hd1 hd2 ⊢; omega
  refine ⟨?_, hmin_ge⟩
  rcases hmin.1 with ⟨u, hust, hud⟩
  cases u with
  | inl i =>
    have hi_lt := i.isLt
    dsimp [pairAt, vslotDist2, slotDist] at hust hud
    by_cases hid : i.val < dM + (mY - q₀)
    · have hst' : r1X' dM q₀ hdM_M hq0_le X ⟨i.val, by omega⟩ = .star := by
        dsimp [r1X']; split; exact hust; omega
      have hle : vslotDist2 (mX - q₀) (mY - q₀) (.inl ⟨i.val, by omega⟩) ≤ dstar := by
        dsimp [vslotDist2, slotDist]; omega
      exact ⟨.inl ⟨i.val, by omega⟩, hst', Nat.le_antisymm hle (hmin_ge _ hst')⟩
    · have hge_q : dM + q₀ ≤ i.val := by omega
      have hiq_lt : i.val - q₀ < mX - q₀ := by omega
      have h_eq := r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm (i.val - q₀) hiq_lt (by omega)
      have hidx : (⟨i.val - q₀ + q₀, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at h_eq
      have hst' : r1X' dM q₀ hdM_M hq0_le X ⟨i.val - q₀, hiq_lt⟩ = .star := by
        rw [h_eq]; exact hust
      have hle : vslotDist2 (mX - q₀) (mY - q₀) (.inl ⟨i.val - q₀, hiq_lt⟩) ≤ dstar := by
        dsimp [vslotDist2, slotDist]; omega
      exact ⟨.inl ⟨i.val - q₀, hiq_lt⟩, hst', Nat.le_antisymm hle (hmin_ge _ hst')⟩
  | inr j =>
    dsimp [pairAt, vslotDist2, slotDist] at hust hud
    by_cases hj_lo : j.val < mY - q₀
    · exact ⟨.inr ⟨j.val, hj_lo⟩, hust, by dsimp [vslotDist2, slotDist]; omega⟩
    · have hj_hi : q₀ ≤ j.val := by omega
      have hj_sub : j.val - q₀ < mY - q₀ := by omega
      have hst_sub : Y ⟨j.val - q₀, by omega⟩ = .star := by
        have he := hq0_fm (j.val - q₀) (by omega)
        have hidx : (⟨(j.val - q₀) + q₀, by omega⟩ : Fin mY) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at he; rw [he]; exact hust
      exact ⟨.inr ⟨j.val - q₀, hj_sub⟩, hst_sub, by dsimp [vslotDist2, slotDist]; omega⟩

private theorem r1_hnq_new {mX mY q dM q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hnq : ∀ u : VSlot mX mY, pairAt X Y u ≠ .qmark) :
    ∀ u : VSlot (mX - q₀) (mY - q₀),
      pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u ≠ .qmark := by
  intro u
  cases u with
  | inl i =>
    dsimp [pairAt, r1X']
    split
    · exact hnq (.inl ⟨i.val, by omega⟩)
    · exact hnq (.inl ⟨i.val + q₀, by omega⟩)
  | inr j =>
    exact hnq (.inr ⟨j.val, by omega⟩)

private theorem r1_exists_min_nat (P : Nat → Prop) :
    ∀ bound : Nat, (∃ n : Nat, n ≤ bound ∧ P n) →
      ∃ k : Nat, k ≤ bound ∧ P k ∧ ∀ j : Nat, j < k → ¬ P j := by
  intro bound
  induction bound with
  | zero =>
    intro ⟨n, hn, hP⟩
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨0, Nat.le_refl 0, hP, fun j hj => by omega⟩
  | succ b ih =>
    intro hex
    by_cases h_le : ∃ n : Nat, n ≤ b ∧ P n
    · obtain ⟨k, hk_le, hk_P, hk_min⟩ := ih h_le
      exact ⟨k, by omega, hk_P, hk_min⟩
    · obtain ⟨n, hn_le, hn_P⟩ := hex
      have hn_eq : n = b + 1 := Classical.byContradiction fun hne => h_le ⟨n, by omega, hn_P⟩
      subst hn_eq
      exact ⟨b + 1, Nat.le_refl _, hn_P, fun j hj => fun hPj => h_le ⟨j, by omega, hPj⟩⟩

private theorem r1_exists_max_nat_le (P : Nat → Prop) (bound : Nat)
    (hex : ∃ n : Nat, n ≤ bound ∧ P n) :
    ∃ k : Nat, k ≤ bound ∧ P k ∧ ∀ j : Nat, k < j → j ≤ bound → ¬ P j := by
  let Q : Nat → Prop := fun t => t ≤ bound ∧ P (bound - t)
  have hexQ : ∃ t : Nat, t ≤ bound ∧ Q t := by
    obtain ⟨n, hn, hPn⟩ := hex
    refine ⟨bound - n, by omega, by omega, ?_⟩
    have heq : bound - (bound - n) = n := by omega
    rwa [heq]
  obtain ⟨t₀, ht0_le, ⟨_, hPt0⟩, ht0_min⟩ := r1_exists_min_nat Q bound hexQ
  refine ⟨bound - t₀, by omega, hPt0, fun j hgt hj_le hPj => ?_⟩
  exact ht0_min (bound - j) (by omega) ⟨by omega, by
    have heq : bound - (bound - j) = j := by omega
    rwa [heq]⟩

private def R1SymEq {q : Nat} (c : Fin q) (a b : Sym q) : Prop :=
  a = b ∨ ((a = .star ∨ a = .col c) ∧ (b = .star ∨ b = .col c))

private theorem r1SymEq_of_bp {q : Nat} {c : Fin q} {a b : Sym q}
    (h : a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star))) :
    R1SymEq c a b := by
  rcases h.2.2 with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl heq
  · exact Or.inr ⟨Or.inl ha, Or.inr hb⟩
  · exact Or.inr ⟨Or.inr ha, Or.inl hb⟩

private theorem r1SymEq_to_bp {q : Nat} {c : Fin q} {a b : Sym q}
    (ha : a ≠ .qmark) (hb : b ≠ .qmark) (h : R1SymEq c a b) :
    a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)) := by
  refine ⟨ha, hb, ?_⟩
  rcases h with rfl | ⟨ha', hb'⟩
  · exact Or.inl rfl
  · rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl

private theorem r1SymEq_symm {q : Nat} {c : Fin q} {a b : Sym q}
    (h : R1SymEq c a b) : R1SymEq c b a := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hb, ha⟩

private theorem r1SymEq_trans {q : Nat} {c : Fin q} {a b d : Sym q}
    (h1 : R1SymEq c a b) (h2 : R1SymEq c b d) : R1SymEq c a d := by
  rcases h1 with rfl | ⟨ha, _⟩
  · exact h2
  · rcases h2 with rfl | ⟨_, hd⟩
    · exact Or.inr ⟨ha, ‹_›⟩
    · exact Or.inr ⟨ha, hd⟩

private theorem r1_bp_flip {q : Nat} {c : Fin q} {a b : Sym q}
    (h : a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star))) :
    b ≠ .qmark ∧ a ≠ .qmark ∧ (b = a ∨ (b = .star ∧ a = .col c) ∨ (b = .col c ∧ a = .star)) :=
  r1SymEq_to_bp h.2.1 h.1 (r1SymEq_symm (r1SymEq_of_bp h))

private theorem r1_bp_trans {q : Nat} {c : Fin q} {a b d : Sym q}
    (h1 : a ≠ .qmark ∧ b ≠ .qmark ∧ (a = b ∨ (a = .star ∧ b = .col c) ∨ (a = .col c ∧ b = .star)))
    (h2 : b ≠ .qmark ∧ d ≠ .qmark ∧ (b = d ∨ (b = .star ∧ d = .col c) ∨ (b = .col c ∧ d = .star))) :
    a ≠ .qmark ∧ d ≠ .qmark ∧ (a = d ∨ (a = .star ∧ d = .col c) ∨ (a = .col c ∧ d = .star)) :=
  r1SymEq_to_bp h1.1 h2.2.1 (r1SymEq_trans (r1SymEq_of_bp h1) (r1SymEq_of_bp h2))

/-! ### Part 2: Structural Properties P1–P4 and Gap Isolation -/

private theorem r1_lr_cross_makes_fm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) {dL dR : Int} (hdL : dL < 0) (hdR : (mX : Int) - mY < dR)
    (hcL : FullMatchCross X Y dL) (hcR : FullMatchCross X Y dR) :
    FullMatch1 X (dR - dL).toNat := by
  let p : Nat := (dR - dL).toNat
  intro u hu
  let ju : Nat := ((u : Int) - dL).toNat
  have hju_lt : ju < mY := by dsimp [ju, p] at hu ⊢; omega
  have heL := hcL.2 u (by omega) ju hju_lt (by dsimp [ju]; omega)
  have heR := hcR.2 (u + p) hu ju hju_lt (by dsimp [ju, p]; omega)
  exact heL.trans heR.symm

private theorem r1_P1_unique_mid {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hd1 : 1 ≤ dstar) (hXX : StarXXShift X dstar pX)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hSY : StarYYShift Y dstar q₀)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {d : Int} (hd_0 : 0 ≤ d) (hd_M : d ≤ (mX : Int) - mY) (hfc : FullMatchCross X Y d) :
    d = (dM : Int) := by
  have hq0_ge : 2 ≤ q₀ := by have := hSY.1; omega
  have hpX_le : pX ≤ mX := by have := hXX.2.1; omega
  have hgap_d : HitsGap mX mY pX d := ⟨by omega, by omega⟩
  have hgap_M : HitsGap mX mY pX (dM : Int) := ⟨by omega, by omega⟩
  have hsc_d : StarCrossShift X Y d := fullMatchCross_hitsGap_is_star hXX hstarY hfc hgap_d
  refine Classical.byContradiction fun hne => ?_
  rcases Int.lt_trichotomy d (dM : Int) with hlt | heq | hgt
  · exact hgap_uniq d (dM : Int) hlt hsc_d hscM hgap_d hgap_M
      (Or.inr (Or.inl ⟨hd_0, hd_M, by omega, by omega⟩))
  · exact hne heq
  · exact hgap_uniq (dM : Int) d hgt hscM hsc_d hgap_M hgap_d
      (Or.inr (Or.inl ⟨by omega, by omega, hd_0, hd_M⟩))

private theorem r1_P3a_no_near_dM {mX mY q dM q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX)
    (hfcM : FullMatchCross X Y (dM : Int))
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    {d : Int} (hfc : FullMatchCross X Y d) :
    ¬ ((dM : Int) - q₀ < d ∧ d < (dM : Int)) ∧ ¬ ((dM : Int) < d ∧ d < (dM : Int) + q₀) := by
  constructor
  · intro ⟨hlo, hhi⟩
    let p : Nat := ((dM : Int) - d).toNat
    have hp0 : 0 < p := by dsimp [p]; omega
    have hplt : p < q₀ := by dsimp [p]; omega
    refine hq0_min p hp0 hplt fun k hk => ?_
    have h1 := hfcM.2 (k + dM) (by omega) k (by omega) (by omega)
    have h2 := hfc.2 (k + dM) (by omega) (k + p) hk (by dsimp [p]; omega)
    exact h1.symm.trans h2
  · intro ⟨hlo, hhi⟩
    let p : Nat := (d - (dM : Int)).toNat
    have hp0 : 0 < p := by dsimp [p]; omega
    have hplt : p < q₀ := by dsimp [p]; omega
    refine hq0_min p hp0 hplt fun k hk => ?_
    have h1 := hfcM.2 (k + p + dM) (by omega) (k + p) hk (by omega)
    have h2 := hfc.2 (k + p + dM) (by omega) k (by omega) (by dsimp [p]; omega)
    exact h2.symm.trans h1

private theorem r1_cross_trichotomy {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hd1 : 1 ≤ dstar) (hXX : StarXXShift X dstar pX)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {d : Int} (hfc : FullMatchCross X Y d) :
    (d < 0 ∧ d ≤ (dM : Int) - q₀) ∨
    d = (dM : Int) ∨
    ((mX : Int) - mY < d ∧ (dM : Int) + q₀ ≤ d) := by
  have hp3a := r1_P3a_no_near_dM hdM_M hscM.1 hq0_min hfc
  by_cases h0 : d < 0
  · exact Or.inl ⟨h0, by omega⟩
  · by_cases hM : d ≤ (mX : Int) - mY
    · exact Or.inr (Or.inl (r1_P1_unique_mid hd1 hXX hstarY hSY hpX_rem_lt hdM_M hscM hgap_uniq
        (by omega) hM hfc))
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private theorem r1_hits_GY_unique {mX mY q dstar pX q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hd1 : 1 ≤ dstar) (hXX : StarXXShift X dstar pX)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂) :
    (∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → FullMatchCross X Y d₁ → FullMatchCross X Y d₂ →
      ∀ g₁ g₂ : Nat, mY - q₀ ≤ g₁ → g₁ < q₀ → 0 ≤ (g₁ : Int) + d₁ → (g₁ : Int) + d₁ < mX →
      mY - q₀ ≤ g₂ → g₂ < q₀ → 0 ≤ (g₂ : Int) + d₂ → (g₂ : Int) + d₂ < mX → d₁ = d₂) ∧
    (∀ d₁ d₂ : Int, (mX : Int) - mY < d₁ → (mX : Int) - mY < d₂ →
      FullMatchCross X Y d₁ → FullMatchCross X Y d₂ →
      ∀ g₁ g₂ : Nat, mY - q₀ ≤ g₁ → g₁ < q₀ → 0 ≤ (g₁ : Int) + d₁ → (g₁ : Int) + d₁ < mX →
      mY - q₀ ≤ g₂ → g₂ < q₀ → 0 ≤ (g₂ : Int) + d₂ → (g₂ : Int) + d₂ < mX → d₁ = d₂) := by
  have hpX_ge : 2 ≤ pX := by have := hXX.1; omega
  have hpX_le : pX ≤ mX := by have := hXX.2.1; omega
  constructor
  · intro d₁ d₂ hd1 hd2 hfc1 hfc2 g₁ g₂ _ hg1_hi h1_lo _ _ hg2_hi h2_lo _
    have hg1 : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
    have hg2 : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
    have hsc1 := fullMatchCross_hitsGap_is_star hXX hstarY hfc1 hg1
    have hsc2 := fullMatchCross_hitsGap_is_star hXX hstarY hfc2 hg2
    refine Classical.byContradiction fun hne => ?_
    rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exact hgap_uniq d₁ d₂ hlt hsc1 hsc2 hg1 hg2 (Or.inl ⟨hd1, hd2⟩)
    · exact hne heq
    · exact hgap_uniq d₂ d₁ hgt hsc2 hsc1 hg2 hg1 (Or.inl ⟨hd2, hd1⟩)
  · intro d₁ d₂ hd1 hd2 hfc1 hfc2 g₁ g₂ hg1_lo _ _ h1_hi hg2_lo _ _ h2_hi
    have hg1 : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
    have hg2 : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
    have hsc1 := fullMatchCross_hitsGap_is_star hXX hstarY hfc1 hg1
    have hsc2 := fullMatchCross_hitsGap_is_star hXX hstarY hfc2 hg2
    refine Classical.byContradiction fun hne => ?_
    rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exact hgap_uniq d₁ d₂ hlt hsc1 hsc2 hg1 hg2 (Or.inr (Or.inr ⟨hd1, hd2⟩))
    · exact hne heq
    · exact hgap_uniq d₂ d₁ hgt hsc2 hsc1 hg2 hg1 (Or.inr (Or.inr ⟨hd2, hd1⟩))

private theorem r1_hits_midX_unique {mX mY q dstar pX q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hd1 : 1 ≤ dstar) (hXX : StarXXShift X dstar pX)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂) :
    (∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → FullMatchCross X Y d₁ → FullMatchCross X Y d₂ →
      ∀ x₁ x₂ : Nat, mY - q₀ ≤ x₁ → x₁ ≤ mX - 1 - (mY - q₀) → 0 ≤ (x₁ : Int) - d₁ → (x₁ : Int) - d₁ < mY →
      mY - q₀ ≤ x₂ → x₂ ≤ mX - 1 - (mY - q₀) → 0 ≤ (x₂ : Int) - d₂ → (x₂ : Int) - d₂ < mY → d₁ = d₂) ∧
    (∀ d₁ d₂ : Int, d₁ < 0 → d₂ < 0 → FullMatchCross X Y d₁ → FullMatchCross X Y d₂ →
      ∀ x₁ g₂ : Nat, mY - q₀ ≤ x₁ → x₁ ≤ mX - 1 - (mY - q₀) → 0 ≤ (x₁ : Int) - d₁ → (x₁ : Int) - d₁ < mY →
      mY - q₀ ≤ g₂ → g₂ < q₀ → 0 ≤ (g₂ : Int) + d₂ → (g₂ : Int) + d₂ < mX → d₁ = d₂) := by
  have hpX_ge : 2 ≤ pX := by have := hXX.1; omega
  have hpX_le : pX ≤ mX := by have := hXX.2.1; omega
  constructor
  · intro d₁ d₂ hd1 hd2 hfc1 hfc2 x₁ x₂ hx1_lo _ _ hx1_hi hx2_lo _ _ hx2_hi
    have hg1 : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
    have hg2 : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
    have hsc1 := fullMatchCross_hitsGap_is_star hXX hstarY hfc1 hg1
    have hsc2 := fullMatchCross_hitsGap_is_star hXX hstarY hfc2 hg2
    refine Classical.byContradiction fun hne => ?_
    rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exact hgap_uniq d₁ d₂ hlt hsc1 hsc2 hg1 hg2 (Or.inl ⟨hd1, hd2⟩)
    · exact hne heq
    · exact hgap_uniq d₂ d₁ hgt hsc2 hsc1 hg2 hg1 (Or.inl ⟨hd2, hd1⟩)
  · intro d₁ d₂ hd1 hd2 hfc1 hfc2 x₁ g₂ hx1_lo _ _ hx1_hi _ hg2_hi h2_lo _
    have hg1 : HitsGap mX mY pX d₁ := ⟨by omega, by omega⟩
    have hg2 : HitsGap mX mY pX d₂ := ⟨by omega, by omega⟩
    have hsc1 := fullMatchCross_hitsGap_is_star hXX hstarY hfc1 hg1
    have hsc2 := fullMatchCross_hitsGap_is_star hXX hstarY hfc2 hg2
    refine Classical.byContradiction fun hne => ?_
    rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · exact hgap_uniq d₁ d₂ hlt hsc1 hsc2 hg1 hg2 (Or.inl ⟨hd1, hd2⟩)
    · exact hne heq
    · exact hgap_uniq d₂ d₁ hgt hsc2 hsc1 hg2 hg1 (Or.inl ⟨hd2, hd1⟩)

private theorem r1_P4_GY_exit {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX)
    (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {g : Nat} (hg_lo : mY - q₀ ≤ g) (hg_hi : g < q₀) (hg_mY : g < mY)
    (hg_sc : Y ⟨g, hg_mY⟩ = .star ∨ Y ⟨g, hg_mY⟩ = .col c) :
    ∃ d : Int, d ≠ (dM : Int) ∧ FullMatchCross X Y d ∧
      0 ≤ (g : Int) + d ∧ (g : Int) + d < mX ∧
      ((d < 0 ∧ d ≤ (dM : Int) - q₀) ∨ ((mX : Int) - mY < d ∧ (dM : Int) + q₀ ≤ d)) := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hSY' := hSY
  rcases hSY' with ⟨_, _, _, j_st, hj_st_bnd, hst_j⟩
  have hdj_st : dstar ≤ j_st := by
    have h := hinv.hmin.2 (.inr ⟨j_st, by omega⟩) hst_j
    dsimp [vslotDist2, slotDist] at h; omega
  have hj_st_lt : j_st < mY - q₀ := by omega
  let inPair : VSlot mX mY → Prop := fun v =>
    v = .inr ⟨g, hg_mY⟩ ∨ v = .inl ⟨dM + g, by omega⟩
  have hstep_out : ∀ a b : VSlot mX mY, FullMatchEdge X Y a b → ¬ inPair a → inPair b →
      ∃ d : Int, d ≠ (dM : Int) ∧ FullMatchCross X Y d ∧ 0 ≤ (g : Int) + d ∧ (g : Int) + d < mX := by
    intro a b hedge hna hb
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · exfalso
      have hpb := hpX_bnd p hp0 hfm
      rcases hb with h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
      · cases h2
      · cases h2
      · have hi := congrArg Fin.val (Sum.inl.inj h2); dsimp at hi; omega
      · have hi := congrArg Fin.val (Sum.inl.inj h2); have := i₂.isLt; dsimp at hi; omega
    · exfalso
      have hp_ge : q₀ ≤ p := Classical.byContradiction fun hlt => hq0_min p hp0 (by omega) hfm
      rcases hb with h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
      · have hj := congrArg Fin.val (Sum.inr.inj h2); dsimp at hj; omega
      · have hj := congrArg Fin.val (Sum.inr.inj h2); have := j₂.isLt; dsimp at hj; omega
      · cases h2
      · cases h2
    · rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
        ⟨hd_neg, hd_le⟩ | rfl | ⟨hd_gt, hd_ge⟩
      · rcases hb with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hi_lt := i.isLt
          exact ⟨d, by omega, hfc, by omega, by omega⟩
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · exfalso
          rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt
          omega
      · exfalso
        rcases hb with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          apply hna
          rw [h1]
          exact Or.inr (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          apply hna
          rw [h1]
          exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
      · rcases hb with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hi_lt := i.isLt
          exact ⟨d, by omega, hfc, by omega, by omega⟩
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · exfalso
          rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt
          omega
  have hex_d : ∃ d : Int, d ≠ (dM : Int) ∧ FullMatchCross X Y d ∧ 0 ≤ (g : Int) + d ∧ (g : Int) + d < mX := by
    rcases hg_sc with hst | hcol
    · have hsc := hinv.hsconn (.inr ⟨j_st, by omega⟩) (.inr ⟨g, hg_mY⟩) hst_j hst
      have hwalk : ∀ {u v : VSlot mX mY}, StarConn X Y u v → ¬ inPair u → inPair v →
          ∃ d : Int, d ≠ (dM : Int) ∧ FullMatchCross X Y d ∧ 0 ≤ (g : Int) + d ∧ (g : Int) + d < mX := by
        intro u v hc_st
        induction hc_st with
        | refl _ => intro hna hb; exact absurd hb hna
        | @step x y _ hedge _ ih =>
          intro hna hy
          by_cases hx : inPair x
          · exact ih hna hx
          · exact hstep_out x y hedge hx hy
      exact hwalk hsc (by
        intro hbad
        rcases hbad with h1 | h2
        · have hj := congrArg Fin.val (Sum.inr.inj h1); dsimp at hj; omega
        · cases h2) (Or.inl rfl)
    · have hr : Reach2 X Y dstar (.inr ⟨g, hg_mY⟩) := by
        apply hinv.hreach
        rcases hc with rfl | rfl | rfl | rfl
        · exact Or.inl hcol
        · exact Or.inr (Or.inl hcol)
        · exact Or.inr (Or.inr (Or.inl hcol))
        · exact Or.inr (Or.inr (Or.inr hcol))
      have hwalk : ∀ {v : VSlot mX mY}, Reach2 X Y dstar v → inPair v →
          ∃ d : Int, d ≠ (dM : Int) ∧ FullMatchCross X Y d ∧ 0 ≤ (g : Int) + d ∧ (g : Int) + d < mX := by
        intro v hv
        induction hv with
        | shell w _ hle =>
          intro hw
          exfalso
          rcases hw with rfl | rfl <;> (dsimp [vslotDist2, slotDist] at hle; omega)
        | @step x y _ hedge _ ih =>
          intro hy
          by_cases hx : inPair x
          · exact ih hx
          · exact hstep_out x y hedge hx hy
      exact hwalk hr (Or.inl rfl)
  rcases hex_d with ⟨d, hd_ne, hfc, hlo, hhi⟩
  rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
    hL | rfl | hR
  · exact ⟨d, hd_ne, hfc, hlo, hhi, Or.inl hL⟩
  · exact absurd rfl hd_ne
  · exact ⟨d, hd_ne, hfc, hlo, hhi, Or.inr hR⟩

private theorem r1_gap_trio_isolated {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX)
    (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {g : Nat} (hg_lo : mY - q₀ ≤ g) (hg_hi : g < q₀) (hg_mY : g < mY)
    (hg_sc : Y ⟨g, hg_mY⟩ = .star ∨ Y ⟨g, hg_mY⟩ = .col c)
    {dL : Int} (hdL_neg : dL < 0) (hfcL : FullMatchCross X Y dL)
    (hxd_lo : mY - q₀ ≤ (g : Int) + dL) (hxd_hi : (g : Int) + dL < mX) :
    False := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hSY' := hSY
  rcases hSY' with ⟨_, _, _, j_st, hj_st_bnd, hst_j⟩
  have hdj_st : dstar ≤ j_st := by
    have h := hinv.hmin.2 (.inr ⟨j_st, by omega⟩) hst_j
    dsimp [vslotDist2, slotDist] at h; omega
  have hdL_le : dL ≤ (dM : Int) - q₀ := by
    rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfcL with
      hL | heq | hR
    · exact hL.2
    · omega
    · omega
  let x_d : Nat := ((g : Int) + dL).toNat
  have hxd_mX : x_d < mX := by dsimp [x_d]; omega
  have hxd_lt_dM : x_d < dM := by dsimp [x_d]; omega
  have hxd_mid_hi : x_d ≤ mX - 1 - (mY - q₀) := by omega
  let inTrio : VSlot mX mY → Prop := fun v =>
    v = .inr ⟨g, hg_mY⟩ ∨ v = .inl ⟨dM + g, by omega⟩ ∨ v = .inl ⟨x_d, hxd_mX⟩
  have hstep_out : ∀ a b : VSlot mX mY, FullMatchEdge X Y a b → ¬ inTrio a → inTrio b → False := by
    intro a b hedge hna hb
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · have hpb := hpX_bnd p hp0 hfm
      rcases hb with h | h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
      · cases h2
      · cases h2
      · have hi := congrArg Fin.val (Sum.inl.inj h2); dsimp at hi; omega
      · have hi := congrArg Fin.val (Sum.inl.inj h2); have := i₂.isLt; dsimp at hi; omega
      · have hi := congrArg Fin.val (Sum.inl.inj h2); dsimp at hi; omega
      · have hi := congrArg Fin.val (Sum.inl.inj h2); have := i₂.isLt; dsimp at hi; omega
    · have hp_ge : q₀ ≤ p := Classical.byContradiction fun hlt => hq0_min p hp0 (by omega) hfm
      rcases hb with h | h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
      · have hj := congrArg Fin.val (Sum.inr.inj h2); dsimp at hj; omega
      · have hj := congrArg Fin.val (Sum.inr.inj h2); have := j₂.isLt; dsimp at hj; omega
      · cases h2
      · cases h2
      · cases h2
      · cases h2
    · rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
        ⟨hd_neg, hd_le⟩ | rfl | ⟨hd_gt, hd_ge⟩
      · rcases hb with h | h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hi_lt := i.isLt
          have hd_eq := (r1_hits_GY_unique hinv.hd1 hXX hinv.hstarY hpX_rem_lt hgap_uniq).1 d dL
            hd_neg hdL_neg hfc hfcL g g hg_lo hg_hi (by omega) (by omega) hg_lo hg_hi (by omega) (by omega)
          subst hd_eq
          apply hna; rw [h1]
          exact Or.inr (Or.inr (congrArg Sum.inl (Fin.ext (by dsimp [x_d]; omega))))
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt; omega
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hix : i.val = x_d := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt
          have hd_eq := (r1_hits_midX_unique hinv.hd1 hXX hinv.hstarY hpX_rem_lt hgap_uniq).2 d dL
            hd_neg hdL_neg hfc hfcL x_d g (by dsimp [x_d]; omega) hxd_mid_hi (by dsimp [x_d] at hix; omega)
            (by dsimp [x_d] at hix; omega) hg_lo hg_hi (by omega) (by omega)
          subst hd_eq
          apply hna; rw [h1]
          exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp [x_d] at *; omega)))
      · rcases hb with h | h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          apply hna; rw [h1]
          exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext (by dsimp; omega))))
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          apply hna; rw [h1]
          exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hix : i.val = x_d := (congrArg Fin.val (Sum.inl.inj h2)).symm
          omega
      · rcases hb with h | h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hi_lt := i.isLt
          have hfmX := r1_lr_cross_makes_fm hmy hdL_neg hd_gt hfcL hfc
          have hp_gt := hpX_bnd (d - dL).toNat (by omega) hfmX
          omega
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt; omega
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hix : i.val = x_d := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt; omega
  rcases hg_sc with hst | hcol
  · have hsc := hinv.hsconn (.inr ⟨j_st, by omega⟩) (.inr ⟨g, hg_mY⟩) hst_j hst
    have hwalk : ∀ {u v : VSlot mX mY}, StarConn X Y u v → ¬ inTrio u → ¬ inTrio v := by
      intro u v hc_st
      induction hc_st with
      | refl _ => intro hna; exact hna
      | @step x y _ hedge _ ih =>
        intro hna hy
        exact hstep_out x y hedge (ih hna) hy
    exact hwalk hsc (by
      intro hbad
      rcases hbad with h1 | h2 | h3
      · have hj := congrArg Fin.val (Sum.inr.inj h1); dsimp at hj; omega
      · cases h2
      · cases h3) (Or.inl rfl)
  · have hr : Reach2 X Y dstar (.inr ⟨g, hg_mY⟩) := by
      apply hinv.hreach
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl hcol
      · exact Or.inr (Or.inl hcol)
      · exact Or.inr (Or.inr (Or.inl hcol))
      · exact Or.inr (Or.inr (Or.inr hcol))
    have hwalk : ∀ {v : VSlot mX mY}, Reach2 X Y dstar v → ¬ inTrio v := by
      intro v hv
      induction hv with
      | shell w _ hle =>
        intro hw
        have := hinv.hmY
        rcases hw with rfl | rfl | rfl <;> (dsimp [vslotDist2, slotDist, x_d] at hle; omega)
      | @step x y _ hedge _ ih =>
        intro hy
        exact hstep_out x y hedge ih hy
    exact hwalk hr (Or.inl rfl)

private theorem r1_midX_deg0_isolated {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX)
    (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {x : Nat} (hx_lo : mY - q₀ ≤ x) (hx_lt_dM : x < dM) (hx_mX : x < mX)
    (hx_sc : X ⟨x, hx_mX⟩ = .star ∨ X ⟨x, hx_mX⟩ = .col c)
    (hno_cross : ∀ d : Int, d < 0 → FullMatchCross X Y d → ¬ (0 ≤ (x : Int) - d ∧ (x : Int) - d < mY)) :
    False := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hSY' := hSY
  rcases hSY' with ⟨_, _, _, j_st, hj_st_bnd, hst_j⟩
  have hstep_out : ∀ a b : VSlot mX mY, FullMatchEdge X Y a b →
      b = .inl ⟨x, hx_mX⟩ → False := by
    intro a b hedge hb
    subst hb
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
        ⟨j₁, j₂, p, _, _, _, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · have hpb := hpX_bnd p hp0 hfm
      rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hi := congrArg Fin.val (Sum.inl.inj h2); dsimp at hi; omega
      · have hi := congrArg Fin.val (Sum.inl.inj h2); have := i₂.isLt; dsimp at hi; omega
    · rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
      · cases h2
      · have hix : i.val = x := (congrArg Fin.val (Sum.inl.inj h2)).symm
        have hj_lt := j.isLt
        rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
          ⟨hd_neg, _⟩ | rfl | ⟨hd_gt, hd_ge⟩
        · exact hno_cross d hd_neg hfc ⟨by omega, by omega⟩
        · omega
        · omega
  rcases hx_sc with hst | hcol
  · have hsc := hinv.hsconn (.inr ⟨j_st, by omega⟩) (.inl ⟨x, hx_mX⟩) hst_j hst
    cases hsc with
    | step _ hedge _ => exact hstep_out _ _ hedge rfl
  · have hr : Reach2 X Y dstar (.inl ⟨x, hx_mX⟩) := by
      apply hinv.hreach
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl hcol
      · exact Or.inr (Or.inl hcol)
      · exact Or.inr (Or.inr (Or.inl hcol))
      · exact Or.inr (Or.inr (Or.inr hcol))
    cases hr with
    | shell _ _ hle =>
      have := hinv.hmY
      dsimp [vslotDist2, slotDist] at hle; omega
    | step _ _ _ hedge _ => exact hstep_out _ _ hedge rfl

/-! ### Part 3: `SoftReach2` and `SoftStarConn` Transfers -/

private def r1InGap (mX mY dM q₀ : Nat) : VSlot mX mY → Prop
  | .inl i => dM + (mY - q₀) ≤ i.val ∧ i.val < dM + q₀
  | .inr j => mY - q₀ ≤ j.val ∧ j.val < q₀

private def r1Pi {mX mY dM q₀ : Nat} (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (v : VSlot mX mY) (hv : ¬ r1InGap mX mY dM q₀ v) : VSlot (mX - q₀) (mY - q₀) :=
  match v with
  | .inl i => .inl ⟨if i.val < dM + (mY - q₀) then i.val else i.val - q₀, by
      dsimp [r1InGap] at hv; split <;> omega⟩
  | .inr j => .inr ⟨if j.val < mY - q₀ then j.val else j.val - q₀, by
      dsimp [r1InGap] at hv; split <;> omega⟩

private theorem r1_pi_inl_lt {mX mY dM q₀ : Nat} (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (i : Fin mX) (hv : ¬ r1InGap mX mY dM q₀ (.inl i)) (h : i.val < dM + (mY - q₀)) :
    r1Pi hdM_M hq0_le (.inl i) hv = .inl ⟨i.val, by omega⟩ := by
  dsimp [r1Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r1_pi_inl_ge {mX mY dM q₀ : Nat} (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (i : Fin mX) (hv : ¬ r1InGap mX mY dM q₀ (.inl i)) (h : ¬ (i.val < dM + (mY - q₀))) :
    r1Pi hdM_M hq0_le (.inl i) hv = .inl ⟨i.val - q₀, by dsimp [r1InGap] at hv; omega⟩ := by
  dsimp [r1Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r1_pi_inr_lt {mX mY dM q₀ : Nat} (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (j : Fin mY) (hv : ¬ r1InGap mX mY dM q₀ (.inr j)) (h : j.val < mY - q₀) :
    r1Pi hdM_M hq0_le (.inr j) hv = .inr ⟨j.val, h⟩ := by
  dsimp [r1Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r1_pi_inr_ge {mX mY dM q₀ : Nat} (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (j : Fin mY) (hv : ¬ r1InGap mX mY dM q₀ (.inr j)) (h : ¬ (j.val < mY - q₀)) :
    r1Pi hdM_M hq0_le (.inr j) hv = .inr ⟨j.val - q₀, by dsimp [r1InGap] at hv; omega⟩ := by
  dsimp [r1Pi]; congr 1; exact Fin.ext (by dsimp; split <;> omega)

private theorem r1_pi_pairAt {mX mY dM q₀ q : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross X Y (dM : Int)) (hq0_fm : FullMatch1 Y q₀)
    (v : VSlot mX mY) (hv : ¬ r1InGap mX mY dM q₀ v) :
    pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) (r1Pi hdM_M hq0_le v hv) = pairAt X Y v := by
  cases v with
  | inl i =>
    by_cases h1 : i.val < dM + (mY - q₀)
    · rw [r1_pi_inl_lt hdM_M hq0_le i hv h1]
      dsimp [pairAt, r1X']; split
      · rfl
      · omega
    · rw [r1_pi_inl_ge hdM_M hq0_le i hv h1]
      dsimp [r1InGap] at hv
      have hge : dM + q₀ ≤ i.val := by omega
      dsimp [pairAt]
      rw [r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm (i.val - q₀) (by omega) (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
  | inr j =>
    by_cases h1 : j.val < mY - q₀
    · rw [r1_pi_inr_lt hdM_M hq0_le j hv h1]; rfl
    · rw [r1_pi_inr_ge hdM_M hq0_le j hv h1]
      dsimp [r1InGap] at hv
      have hge : q₀ ≤ j.val := by omega
      have hlt' : j.val - q₀ < mY - q₀ := by omega
      dsimp [pairAt]
      rw [r1_Y_alt hq0_fm (j.val - q₀) hlt']
      congr 1; exact Fin.ext (by dsimp; omega)

private theorem r1_pi_eq {mX mY dM q₀ : Nat} (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    {u v : VSlot mX mY} (huv : u = v) (hu : ¬ r1InGap mX mY dM q₀ u) (hv : ¬ r1InGap mX mY dM q₀ v) :
    r1Pi hdM_M hq0_le u hu = r1Pi hdM_M hq0_le v hv := by
  subst huv; rfl

private theorem r1_pi_dist_le {mX mY dM q₀ : Nat}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (v : VSlot mX mY) (hv : ¬ r1InGap mX mY dM q₀ v) :
    vslotDist2 (mX - q₀) (mY - q₀) (r1Pi hdM_M hq0_le v hv) ≤ vslotDist2 mX mY v := by
  cases v with
  | inl i =>
    by_cases h1 : i.val < dM + (mY - q₀)
    · rw [r1_pi_inl_lt hdM_M hq0_le i hv h1]
      dsimp [vslotDist2, slotDist]; omega
    · rw [r1_pi_inl_ge hdM_M hq0_le i hv h1]
      dsimp [r1InGap] at hv
      dsimp [vslotDist2, slotDist]; omega
  | inr j =>
    by_cases h1 : j.val < mY - q₀
    · rw [r1_pi_inr_lt hdM_M hq0_le j hv h1]
      dsimp [vslotDist2, slotDist]; omega
    · rw [r1_pi_inr_ge hdM_M hq0_le j hv h1]
      dsimp [r1InGap] at hv
      dsimp [vslotDist2, slotDist]; omega

private theorem r1_fmX_transfer {mX mY q dM q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross X Y (dM : Int)) (hq0_fm : FullMatch1 Y q₀)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    {p : Nat} (hp0 : 0 < p) (hfm : FullMatch1 X p) :
    0 < p - q₀ ∧ FullMatch1 (r1X' dM q₀ hdM_M hq0_le X) (p - q₀) := by
  have hpb := hpX_bnd p hp0 hfm
  refine ⟨by omega, fun i hi => ?_⟩
  have h_eq := hfm i (by omega)
  have h1 : r1X' dM q₀ hdM_M hq0_le X ⟨i, by omega⟩ = X ⟨i, by omega⟩ := by
    dsimp [r1X']; split; rfl; omega
  have h2 := r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm (i + (p - q₀)) hi (by omega)
  have hidx : (⟨i + (p - q₀) + q₀, by omega⟩ : Fin mX) = ⟨i + p, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at h2
  rw [h1, h2]
  exact h_eq

private theorem r1_fmc_dM {mX mY q dM q₀ : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross X Y (dM : Int)) :
    SoftFullMatchCross (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) (dM : Int) := by
  intro x hx y hy hrel
  dsimp [r1X', r4Y']
  split
  · exact hfcM.2 x (by omega) y (by omega) hrel
  · omega

private theorem r1_fmc_L {mX mY q dM q₀ : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    {d : Int} (hd_le : d ≤ (dM : Int) - q₀) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) d := by
  intro x hx y hy hrel
  dsimp [r1X', r4Y']
  split
  · exact hfc.2 x (by omega) y (by omega) hrel
  · omega

private theorem r1_fmc_L_add {mX mY q dM q₀ : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY) (hq0_fm : FullMatch1 Y q₀)
    {d : Int} (hd_le : d ≤ (dM : Int) - q₀) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) (d + (q₀ : Int)) := by
  intro x hx y hy hrel
  dsimp [r1X']
  split
  · rw [r1_Y_alt hq0_fm y hy]
    exact hfc.2 x (by omega) (y + q₀) (by omega) (by omega)
  · omega

private theorem r1_fmc_R_sub {mX mY q dM q₀ : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross X Y (dM : Int)) (hq0_fm : FullMatch1 Y q₀)
    {d : Int} (hd_ge : (dM : Int) + q₀ ≤ d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) (d - (q₀ : Int)) := by
  intro x hx y hy hrel
  rw [r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm x hx (by omega)]
  exact hfc.2 (x + q₀) (by omega) y (by omega) (by omega)

private theorem r1_fmc_R {mX mY q dM q₀ : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross X Y (dM : Int)) (hq0_fm : FullMatch1 Y q₀)
    {d : Int} (hd_ge : (dM : Int) + q₀ ≤ d) (hfc : FullMatchCross X Y d) :
    SoftFullMatchCross (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) d := by
  intro x hx y hy hrel
  rw [r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm x hx (by omega)]
  rw [r1_Y_alt hq0_fm y hy]
  exact hfc.2 (x + q₀) (by omega) (y + q₀) (by omega) (by omega)

private theorem r1_X_walk_reach_bridge {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (hd1 : 1 ≤ dstar) (hXX : StarXXShift X dstar pX)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hnq_new : ∀ u : VSlot (mX - q₀) (mY - q₀),
      pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u ≠ .qmark)
    {g : Nat} (hg_lo : mY - q₀ ≤ g) (hg_hi : g < q₀)
    {d₁ d₂ : Int} (hd1_ne : d₁ ≠ (dM : Int)) (hd2_ne : d₂ ≠ (dM : Int))
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hx1_lo : 0 ≤ (g : Int) + d₁) (hx1_hi : (g : Int) + d₁ < mX)
    (hx2_lo : 0 ≤ (g : Int) + d₂) (hx2_hi : (g : Int) + d₂ < mX)
    (hn1 : ¬ r1InGap mX mY dM q₀ (.inl ⟨((g : Int) + d₁).toNat, by omega⟩))
    (hn2 : ¬ r1InGap mX mY dM q₀ (.inl ⟨((g : Int) + d₂).toNat, by omega⟩))
    (hr1 : SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar
      (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d₁).toNat, by omega⟩) hn1)) :
    SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar
      (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d₂).toNat, by omega⟩) hn2) := by
  have huniq_GY := r1_hits_GY_unique hd1 hXX hstarY hpX_rem_lt hgap_uniq
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  rcases r1_cross_trichotomy hd1 hXX hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc1 with
    ⟨hd1_neg, hd1_le⟩ | rfl | ⟨hd1_gt, hd1_ge⟩ <;>
  rcases r1_cross_trichotomy hd1 hXX hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc2 with
    ⟨hd2_neg, hd2_le⟩ | rfl | ⟨hd2_gt, hd2_ge⟩
  · have heq := huniq_GY.1 d₁ d₂ hd1_neg hd2_neg hfc1 hfc2 g g hg_lo hg_hi hx1_lo hx1_hi hg_lo hg_hi hx2_lo hx2_hi
    subst heq; exact hr1
  · exact absurd rfl hd2_ne
  · have hfmX := r1_lr_cross_makes_fm hmy hd1_neg hd2_gt hfc1 hfc2
    have hfmX' := r1_fmX_transfer hdM_M hq0_le hscM.1 hq0_fm hpX_bnd (by omega) hfmX
    let x1 : Nat := ((g : Int) + d₁).toNat
    let x2 : Nat := ((g : Int) + d₂).toNat
    have hpi1 : r1Pi hdM_M hq0_le (.inl ⟨x1, by dsimp [x1]; omega⟩) hn1 = .inl ⟨x1, by dsimp [x1]; omega⟩ :=
      r1_pi_inl_lt hdM_M hq0_le ⟨x1, by dsimp [x1]; omega⟩ hn1 (by dsimp [x1]; omega)
    have hpi2 : r1Pi hdM_M hq0_le (.inl ⟨x2, by dsimp [x2]; omega⟩) hn2 = .inl ⟨x2 - q₀, by dsimp [x2]; omega⟩ :=
      r1_pi_inl_ge hdM_M hq0_le ⟨x2, by dsimp [x2]; omega⟩ hn2 (by dsimp [x2]; omega)
    rw [hpi1] at hr1
    rw [hpi2]
    refine .step _ _ hr1 ?_ (hnq_new _)
    exact Or.inl ⟨⟨x1, by dsimp [x1]; omega⟩, ⟨x2 - q₀, by dsimp [x2]; omega⟩, (d₂ - d₁).toNat - q₀,
      hfmX'.1, hfmX'.2, by dsimp [x1, x2]; omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd rfl hd1_ne
  · exact absurd rfl hd1_ne
  · exact absurd rfl hd1_ne
  · have hfmX := r1_lr_cross_makes_fm hmy hd2_neg hd1_gt hfc2 hfc1
    have hfmX' := r1_fmX_transfer hdM_M hq0_le hscM.1 hq0_fm hpX_bnd (by omega) hfmX
    let x1 : Nat := ((g : Int) + d₁).toNat
    let x2 : Nat := ((g : Int) + d₂).toNat
    have hpi1 : r1Pi hdM_M hq0_le (.inl ⟨x1, by dsimp [x1]; omega⟩) hn1 = .inl ⟨x1 - q₀, by dsimp [x1]; omega⟩ :=
      r1_pi_inl_ge hdM_M hq0_le ⟨x1, by dsimp [x1]; omega⟩ hn1 (by dsimp [x1]; omega)
    have hpi2 : r1Pi hdM_M hq0_le (.inl ⟨x2, by dsimp [x2]; omega⟩) hn2 = .inl ⟨x2, by dsimp [x2]; omega⟩ :=
      r1_pi_inl_lt hdM_M hq0_le ⟨x2, by dsimp [x2]; omega⟩ hn2 (by dsimp [x2]; omega)
    rw [hpi1] at hr1
    rw [hpi2]
    refine .step _ _ hr1 ?_ (hnq_new _)
    exact Or.inl ⟨⟨x2, by dsimp [x2]; omega⟩, ⟨x1 - q₀, by dsimp [x1]; omega⟩, (d₁ - d₂).toNat - q₀,
      hfmX'.1, hfmX'.2, by dsimp [x1, x2]; omega, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hd2_ne
  · have heq := huniq_GY.2 d₁ d₂ hd1_gt hd2_gt hfc1 hfc2 g g hg_lo hg_hi hx1_lo hx1_hi hg_lo hg_hi hx2_lo hx2_hi
    subst heq; exact hr1

private def R1ReachProp {mX mY q : Nat} (dstar dM q₀ : Nat)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (X : PWord mX q) (Y : PWord mY q) : VSlot mX mY → Prop
  | v =>
    (∀ hv : ¬ r1InGap mX mY dM q₀ v,
      SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar (r1Pi hdM_M hq0_le v hv)) ∧
    (∀ (g : Nat) (_hg_lo : mY - q₀ ≤ g) (_hg_hi : g < q₀) (hg_mY : g < mY) (hid : dM + g < mX),
      (v = .inr ⟨g, hg_mY⟩ ∨ v = .inl ⟨dM + g, hid⟩) →
      (∃ d : Int, d ≠ (dM : Int) ∧ FullMatchCross X Y d ∧ 0 ≤ (g : Int) + d ∧ (g : Int) + d < mX) ∧
      (∀ d : Int, d ≠ (dM : Int) → FullMatchCross X Y d →
        ∀ (hlo : 0 ≤ (g : Int) + d) (hhi : (g : Int) + d < mX)
          (hn : ¬ r1InGap mX mY dM q₀ (.inl ⟨((g : Int) + d).toNat, by omega⟩)),
        SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar
          (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d).toNat, by omega⟩) hn)))

private theorem r1_reach2_transfer {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hregB : mY - q₀ < q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {v : VSlot mX mY} (hr : Reach2 X Y dstar v) :
    R1ReachProp dstar dM q₀ hdM_M hq0_le X Y v := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  have hnq_new := r1_hnq_new hdM_M hq0_le hinv.hnq
  induction hr with
  | shell u hnq_u hle =>
    refine ⟨fun hu => SoftReach2.shell _ (by rw [r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm]; exact hnq_u)
      (Nat.le_trans (r1_pi_dist_le hdM_M hq0_le u hu) hle), ?_⟩
    intro g hg_lo hg_hi hg_mY hid hor
    exfalso
    rcases hor with rfl | rfl <;> (dsimp [vslotDist2, slotDist] at hle; omega)
  | @step a b _ hedge hnq_b ih =>
    have hb_out : ∀ hb : ¬ r1InGap mX mY dM q₀ b,
        SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar (r1Pi hdM_M hq0_le b hb) := by
      intro hb
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · have hpb := hpX_bnd p hp0 hfm
        have hfm' := r1_fmX_transfer hdM_M hq0_le hscM.1 hq0_fm hpX_bnd hp0 hfm
        have ha : ¬ r1InGap mX mY dM q₀ a := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            (dsimp [r1InGap]; have := i₂.isLt; omega)
        have hia := ih.1 ha
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [r1_pi_inl_lt hdM_M hq0_le i₁ ha (by omega)] at hia
          rw [r1_pi_inl_ge hdM_M hq0_le i₂ hb (by omega)]
          refine .step _ _ hia ?_ (hnq_new _)
          exact Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q₀, by omega⟩, p - q₀,
            hfm'.1, hfm'.2, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
        · rw [r1_pi_inl_ge hdM_M hq0_le i₂ ha (by omega)] at hia
          rw [r1_pi_inl_lt hdM_M hq0_le i₁ hb (by omega)]
          refine .step _ _ hia ?_ (hnq_new _)
          exact Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q₀, by omega⟩, p - q₀,
            hfm'.1, hfm'.2, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩
      · have hp_ge : q₀ ≤ p := Classical.byContradiction fun hlt => hq0_min p hp0 (by omega) hfm
        have ha : ¬ r1InGap mX mY dM q₀ a := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            (dsimp [r1InGap]; have := j₂.isLt; omega)
        have hia := ih.1 ha
        by_cases hpeq : p = q₀
        · have hj2_lt := j₂.isLt
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [r1_pi_inr_lt hdM_M hq0_le j₁ ha (by omega)] at hia
            rw [r1_pi_inr_ge hdM_M hq0_le j₂ hb (by omega)]
            have hidx : (⟨j₂.val - q₀, by dsimp [r1InGap] at hb; omega⟩ : Fin (mY - q₀)) = ⟨j₁.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [hidx]
          · rw [r1_pi_inr_ge hdM_M hq0_le j₂ ha (by omega)] at hia
            rw [r1_pi_inr_lt hdM_M hq0_le j₁ hb (by omega)]
            have hidx : (⟨j₁.val, by omega⟩ : Fin (mY - q₀)) = ⟨j₂.val - q₀, by dsimp [r1InGap] at ha; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [hidx]
        · have hpm : p < mY := by have := j₂.isLt; omega
          have hfm' : FullMatch1 (r4Y' q₀ Y) (p - q₀) := by
            rcases r4y_Y_to_Yp_fm (by omega) hq0_fm hq0_min hp0 hpm hfm with
              rfl | ⟨_, _, hres⟩ | ⟨_, hle, _⟩
            · exact absurd rfl hpeq
            · exact hres
            · omega
          have hj2_lt := j₂.isLt
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [r1_pi_inr_lt hdM_M hq0_le j₁ ha (by omega)] at hia
            rw [r1_pi_inr_ge hdM_M hq0_le j₂ hb (by omega)]
            refine .step _ _ hia ?_ (hnq_new _)
            exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q₀, by omega⟩, p - q₀,
              by omega, hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
          · rw [r1_pi_inr_ge hdM_M hq0_le j₂ ha (by omega)] at hia
            rw [r1_pi_inr_lt hdM_M hq0_le j₁ hb (by omega)]
            refine .step _ _ hia ?_ (hnq_new _)
            exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q₀, by omega⟩, p - q₀,
              by omega, hfm', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
      · rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
          ⟨hd_neg, hd_le⟩ | rfl | ⟨hd_gt, hd_ge⟩
        · have hi_lt : i.val < dM + (mY - q₀) := by have := j.isLt; omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have ha : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
            have hia := ih.1 ha
            rw [r1_pi_inl_lt hdM_M hq0_le i ha hi_lt] at hia
            dsimp [r1InGap] at hb
            by_cases hj_lo : j.val < mY - q₀
            · rw [r1_pi_inr_lt hdM_M hq0_le j hb hj_lo]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, d,
                r1_fmc_L hdM_M hq0_le hd_le hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · rw [r1_pi_inr_ge hdM_M hq0_le j hb hj_lo]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val - q₀, by omega⟩,
                d + (q₀ : Int), r1_fmc_L_add hdM_M hq0_le hq0_fm hd_le hfc,
                by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
          · by_cases ha_gap : r1InGap mX mY dM q₀ (.inr j)
            · dsimp [r1InGap] at ha_gap
              have hj_lt := j.isLt; have hi_lt' := i.isLt
              have hidx : (⟨((j.val : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
              have hr_a := (ih.2 j.val ha_gap.1 ha_gap.2 hj_lt (by omega) (Or.inl rfl)).2
                d (by omega) hfc (by omega) (by omega) (by rw [hidx]; exact hb)
              rwa [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)] at hr_a
            · have hia := ih.1 ha_gap
              rw [r1_pi_inl_lt hdM_M hq0_le i hb hi_lt]
              dsimp [r1InGap] at ha_gap
              by_cases hj_lo : j.val < mY - q₀
              · rw [r1_pi_inr_lt hdM_M hq0_le j ha_gap hj_lo] at hia
                refine .step _ _ hia ?_ (hnq_new _)
                exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, d,
                  r1_fmc_L hdM_M hq0_le hd_le hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
              · rw [r1_pi_inr_ge hdM_M hq0_le j ha_gap hj_lo] at hia
                refine .step _ _ hia ?_ (hnq_new _)
                exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val - q₀, by omega⟩,
                  d + (q₀ : Int), r1_fmc_L_add hdM_M hq0_le hq0_fm hd_le hfc,
                  by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
        · have ha : ¬ r1InGap mX mY dM q₀ a := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (dsimp [r1InGap] at hb ⊢; omega)
          have hia := ih.1 ha
          dsimp [r1InGap] at ha hb
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hj_lo : j.val < mY - q₀
            · rw [r1_pi_inl_lt hdM_M hq0_le i ha (by omega)] at hia
              rw [r1_pi_inr_lt hdM_M hq0_le j hb hj_lo]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, (dM : Int),
                r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · rw [r1_pi_inl_ge hdM_M hq0_le i ha (by omega)] at hia
              rw [r1_pi_inr_ge hdM_M hq0_le j hb hj_lo]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩, (dM : Int),
                r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
          · by_cases hj_lo : j.val < mY - q₀
            · rw [r1_pi_inr_lt hdM_M hq0_le j ha hj_lo] at hia
              rw [r1_pi_inl_lt hdM_M hq0_le i hb (by omega)]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, (dM : Int),
                r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
            · rw [r1_pi_inr_ge hdM_M hq0_le j ha hj_lo] at hia
              rw [r1_pi_inl_ge hdM_M hq0_le i hb (by omega)]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩, (dM : Int),
                r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
        · have hi_ge : ¬ (i.val < dM + (mY - q₀)) := by omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have ha : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
            have hia := ih.1 ha
            rw [r1_pi_inl_ge hdM_M hq0_le i ha hi_ge] at hia
            dsimp [r1InGap] at hb
            by_cases hj_lo : j.val < mY - q₀
            · rw [r1_pi_inr_lt hdM_M hq0_le j hb hj_lo]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val, hj_lo⟩, d - (q₀ : Int),
                r1_fmc_R_sub hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · rw [r1_pi_inr_ge hdM_M hq0_le j hb hj_lo]
              refine .step _ _ hia ?_ (hnq_new _)
              exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩,
                d, r1_fmc_R hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
          · by_cases ha_gap : r1InGap mX mY dM q₀ (.inr j)
            · dsimp [r1InGap] at ha_gap
              have hj_lt := j.isLt; have hi_lt := i.isLt
              have hidx : (⟨((j.val : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
              have hr_a := (ih.2 j.val ha_gap.1 ha_gap.2 hj_lt (by omega) (Or.inl rfl)).2
                d (by omega) hfc (by omega) (by omega) (by rw [hidx]; exact hb)
              rwa [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)] at hr_a
            · have hia := ih.1 ha_gap
              rw [r1_pi_inl_ge hdM_M hq0_le i hb hi_ge]
              dsimp [r1InGap] at ha_gap
              by_cases hj_lo : j.val < mY - q₀
              · rw [r1_pi_inr_lt hdM_M hq0_le j ha_gap hj_lo] at hia
                refine .step _ _ hia ?_ (hnq_new _)
                exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val, hj_lo⟩, d - (q₀ : Int),
                  r1_fmc_R_sub hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
              · rw [r1_pi_inr_ge hdM_M hq0_le j ha_gap hj_lo] at hia
                refine .step _ _ hia ?_ (hnq_new _)
                exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩,
                  d, r1_fmc_R hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
    refine ⟨hb_out, ?_⟩
    intro g hg_lo hg_hi hg_mY hid hor
    rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
        ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
    · exfalso
      have hpb := hpX_bnd p hp0 hfm
      rcases hor with h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
      · cases h2
      · cases h2
      · have hi := congrArg Fin.val (Sum.inl.inj h2); dsimp at hi; omega
      · have hi := congrArg Fin.val (Sum.inl.inj h2); have := i₂.isLt; dsimp at hi; omega
    · exfalso
      have hp_ge : q₀ ≤ p := Classical.byContradiction fun hlt => hq0_min p hp0 (by omega) hfm
      rcases hor with h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
      · have hj := congrArg Fin.val (Sum.inr.inj h2); dsimp at hj; omega
      · have hj := congrArg Fin.val (Sum.inr.inj h2); have := j₂.isLt; dsimp at hj; omega
      · cases h2
      · cases h2
    · rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
        ⟨hd_neg, hd_le⟩ | rfl | ⟨hd_gt, hd_ge⟩
      · rcases hor with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hi_lt := i.isLt
          have hna : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
          have hia : SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar (r1Pi hdM_M hq0_le (.inl i) hna) := by
            rw [← r1_pi_eq hdM_M hq0_le h1 (by rw [h1]; exact hna) hna]
            exact ih.1 (by rw [h1]; exact hna)
          have hidx : (⟨((g : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
          refine ⟨⟨d, by omega, hfc, by omega, by omega⟩, fun d' hd'_ne hfc' hlo' hhi' hn' => ?_⟩
          refine r1_X_walk_reach_bridge hmy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hscM hgap_uniq hnq_new hg_lo hg_hi (by omega) hd'_ne hfc hfc'
            (by omega) (by omega) hlo' hhi' (by rw [hidx]; exact hna) hn' ?_
          rw [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)]
          exact hia
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · exfalso
          rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt; omega
      · rcases hor with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hia_eq : a = .inl ⟨dM + g, hid⟩ := by rw [h1]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          rw [hia_eq] at ih
          exact ih.2 g hg_lo hg_hi hg_mY hid (Or.inr rfl)
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hia_eq : a = .inr ⟨g, hg_mY⟩ := by rw [h1]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
          rw [hia_eq] at ih
          exact ih.2 g hg_lo hg_hi hg_mY hid (Or.inl rfl)
      · rcases hor with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h] at h2
          have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
          have hi_lt := i.isLt
          have hna : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
          have hia : SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar (r1Pi hdM_M hq0_le (.inl i) hna) := by
            rw [← r1_pi_eq hdM_M hq0_le h1 (by rw [h1]; exact hna) hna]
            exact ih.1 (by rw [h1]; exact hna)
          have hidx : (⟨((g : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
          refine ⟨⟨d, by omega, hfc, by omega, by omega⟩, fun d' hd'_ne hfc' hlo' hhi' hn' => ?_⟩
          refine r1_X_walk_reach_bridge hmy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hscM hgap_uniq hnq_new hg_lo hg_hi (by omega) hd'_ne hfc hfc'
            (by omega) (by omega) hlo' hhi' (by rw [hidx]; exact hna) hn' ?_
          rw [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)]
          exact hia
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
        · exfalso
          rw [h] at h2
          have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
          have hj_lt := j.isLt; omega

private theorem r1_X_walk_sc_bridge {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q}
    (hmy : mY ≤ mX) (hd1 : 1 ≤ dstar) (hXX : StarXXShift X dstar pX)
    (hstarY : ∃ j₀ : Fin mY, Y j₀ = .star) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {u₀ : VSlot (mX - q₀) (mY - q₀)}
    {g : Nat} (hg_lo : mY - q₀ ≤ g) (hg_hi : g < q₀)
    {d₁ d₂ : Int} (hd1_ne : d₁ ≠ (dM : Int)) (hd2_ne : d₂ ≠ (dM : Int))
    (hfc1 : FullMatchCross X Y d₁) (hfc2 : FullMatchCross X Y d₂)
    (hx1_lo : 0 ≤ (g : Int) + d₁) (hx1_hi : (g : Int) + d₁ < mX)
    (hx2_lo : 0 ≤ (g : Int) + d₂) (hx2_hi : (g : Int) + d₂ < mX)
    (hn1 : ¬ r1InGap mX mY dM q₀ (.inl ⟨((g : Int) + d₁).toNat, by omega⟩))
    (hn2 : ¬ r1InGap mX mY dM q₀ (.inl ⟨((g : Int) + d₂).toNat, by omega⟩))
    (hst2 : pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y)
      (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d₂).toNat, by omega⟩) hn2) = .star)
    (hsc1 : SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀
      (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d₁).toNat, by omega⟩) hn1)) :
    SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀
      (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d₂).toNat, by omega⟩) hn2) := by
  have huniq_GY := r1_hits_GY_unique hd1 hXX hstarY hpX_rem_lt hgap_uniq
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  rcases r1_cross_trichotomy hd1 hXX hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc1 with
    ⟨hd1_neg, hd1_le⟩ | rfl | ⟨hd1_gt, hd1_ge⟩ <;>
  rcases r1_cross_trichotomy hd1 hXX hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc2 with
    ⟨hd2_neg, hd2_le⟩ | rfl | ⟨hd2_gt, hd2_ge⟩
  · have heq := huniq_GY.1 d₁ d₂ hd1_neg hd2_neg hfc1 hfc2 g g hg_lo hg_hi hx1_lo hx1_hi hg_lo hg_hi hx2_lo hx2_hi
    subst heq; exact hsc1
  · exact absurd rfl hd2_ne
  · have hfmX := r1_lr_cross_makes_fm hmy hd1_neg hd2_gt hfc1 hfc2
    have hfmX' := r1_fmX_transfer hdM_M hq0_le hscM.1 hq0_fm hpX_bnd (by omega) hfmX
    let x1 : Nat := ((g : Int) + d₁).toNat
    let x2 : Nat := ((g : Int) + d₂).toNat
    have hpi1 : r1Pi hdM_M hq0_le (.inl ⟨x1, by dsimp [x1]; omega⟩) hn1 = .inl ⟨x1, by dsimp [x1]; omega⟩ :=
      r1_pi_inl_lt hdM_M hq0_le ⟨x1, by dsimp [x1]; omega⟩ hn1 (by dsimp [x1]; omega)
    have hpi2 : r1Pi hdM_M hq0_le (.inl ⟨x2, by dsimp [x2]; omega⟩) hn2 = .inl ⟨x2 - q₀, by dsimp [x2]; omega⟩ :=
      r1_pi_inl_ge hdM_M hq0_le ⟨x2, by dsimp [x2]; omega⟩ hn2 (by dsimp [x2]; omega)
    rw [hpi1] at hsc1
    rw [hpi2] at hst2 ⊢
    refine .step hsc1 ?_ hst2
    exact Or.inl ⟨⟨x1, by dsimp [x1]; omega⟩, ⟨x2 - q₀, by dsimp [x2]; omega⟩, (d₂ - d₁).toNat - q₀,
      hfmX'.1, hfmX'.2, by dsimp [x1, x2]; omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd rfl hd1_ne
  · exact absurd rfl hd1_ne
  · exact absurd rfl hd1_ne
  · have hfmX := r1_lr_cross_makes_fm hmy hd2_neg hd1_gt hfc2 hfc1
    have hfmX' := r1_fmX_transfer hdM_M hq0_le hscM.1 hq0_fm hpX_bnd (by omega) hfmX
    let x1 : Nat := ((g : Int) + d₁).toNat
    let x2 : Nat := ((g : Int) + d₂).toNat
    have hpi1 : r1Pi hdM_M hq0_le (.inl ⟨x1, by dsimp [x1]; omega⟩) hn1 = .inl ⟨x1 - q₀, by dsimp [x1]; omega⟩ :=
      r1_pi_inl_ge hdM_M hq0_le ⟨x1, by dsimp [x1]; omega⟩ hn1 (by dsimp [x1]; omega)
    have hpi2 : r1Pi hdM_M hq0_le (.inl ⟨x2, by dsimp [x2]; omega⟩) hn2 = .inl ⟨x2, by dsimp [x2]; omega⟩ :=
      r1_pi_inl_lt hdM_M hq0_le ⟨x2, by dsimp [x2]; omega⟩ hn2 (by dsimp [x2]; omega)
    rw [hpi1] at hsc1
    rw [hpi2] at hst2 ⊢
    refine .step hsc1 ?_ hst2
    exact Or.inl ⟨⟨x2, by dsimp [x2]; omega⟩, ⟨x1 - q₀, by dsimp [x1]; omega⟩, (d₁ - d₂).toNat - q₀,
      hfmX'.1, hfmX'.2, by dsimp [x1, x2]; omega, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hd2_ne
  · have heq := huniq_GY.2 d₁ d₂ hd1_gt hd2_gt hfc1 hfc2 g g hg_lo hg_hi hx1_lo hx1_hi hg_lo hg_hi hx2_lo hx2_hi
    subst heq; exact hsc1

private def R1StarProp {mX mY q : Nat} (dM q₀ : Nat)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (X : PWord mX q) (Y : PWord mY q) (u₀ : VSlot (mX - q₀) (mY - q₀)) : VSlot mX mY → Prop
  | v =>
    (∀ hv : ¬ r1InGap mX mY dM q₀ v,
      SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀ (r1Pi hdM_M hq0_le v hv)) ∧
    (∀ (g : Nat) (_hg_lo : mY - q₀ ≤ g) (_hg_hi : g < q₀) (hg_mY : g < mY) (hid : dM + g < mX),
      (v = .inr ⟨g, hg_mY⟩ ∨ v = .inl ⟨dM + g, hid⟩) →
      ∀ d : Int, d ≠ (dM : Int) → FullMatchCross X Y d →
        ∀ (hlo : 0 ≤ (g : Int) + d) (hhi : (g : Int) + d < mX)
          (hn : ¬ r1InGap mX mY dM q₀ (.inl ⟨((g : Int) + d).toNat, by omega⟩)),
        SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀
          (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d).toNat, by omega⟩) hn))

private theorem r1_starConn_transfer {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hregB : mY - q₀ < q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂) :
    ∀ u v : VSlot (mX - q₀) (mY - q₀),
      pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u = .star →
      pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) v = .star →
      SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u v := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  have hstar_at : ∀ {a b : VSlot mX mY}, StarConn X Y a b → pairAt X Y b = .star := by
    intro a b hc; induction hc with | refl h => exact h | step _ _ h => exact h
  have haux : ∀ (u₀ : VSlot (mX - q₀) (mY - q₀))
      (hu0 : pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀ = .star)
      {a b : VSlot mX mY} (ha : ¬ r1InGap mX mY dM q₀ a),
      r1Pi hdM_M hq0_le a ha = u₀ → StarConn X Y a b →
      R1StarProp dM q₀ hdM_M hq0_le X Y u₀ b := by
    intro u₀ hu0 a b ha hpi_a hsc
    induction hsc with
    | refl _ =>
      refine ⟨fun ha' => ?_, fun g hg_lo hg_hi hg_mY hid hor => ?_⟩
      · have heq : r1Pi hdM_M hq0_le a ha' = u₀ := by rw [← hpi_a]
        rw [heq]; exact SoftStarConn.refl u₀ hu0
      · exfalso
        apply ha
        dsimp [r1InGap]
        rcases hor with rfl | rfl <;> exact ⟨by dsimp; omega, by dsimp; omega⟩
    | @step x y hcx hedge hwy ih =>
      have hy_out : ∀ hy : ¬ r1InGap mX mY dM q₀ y,
          SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀ (r1Pi hdM_M hq0_le y hy) := by
        intro hy
        have hwy' : pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) (r1Pi hdM_M hq0_le y hy) = .star := by
          rw [r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm]; exact hwy
        rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
            ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
        · have hpb := hpX_bnd p hp0 hfm
          have hfm' := r1_fmX_transfer hdM_M hq0_le hscM.1 hq0_fm hpX_bnd hp0 hfm
          have hx : ¬ r1InGap mX mY dM q₀ x := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (dsimp [r1InGap]; have := i₂.isLt; omega)
          have hsc_x := ih.1 hx
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [r1_pi_inl_lt hdM_M hq0_le i₁ hx (by omega)] at hsc_x
            rw [r1_pi_inl_ge hdM_M hq0_le i₂ hy (by omega)] at hwy' ⊢
            refine .step hsc_x ?_ hwy'
            exact Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q₀, by omega⟩, p - q₀,
              hfm'.1, hfm'.2, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
          · rw [r1_pi_inl_ge hdM_M hq0_le i₂ hx (by omega)] at hsc_x
            rw [r1_pi_inl_lt hdM_M hq0_le i₁ hy (by omega)] at hwy' ⊢
            refine .step hsc_x ?_ hwy'
            exact Or.inl ⟨⟨i₁.val, by omega⟩, ⟨i₂.val - q₀, by omega⟩, p - q₀,
              hfm'.1, hfm'.2, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩
        · have hp_ge : q₀ ≤ p := Classical.byContradiction fun hlt => hq0_min p hp0 (by omega) hfm
          have hx : ¬ r1InGap mX mY dM q₀ x := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (dsimp [r1InGap]; have := j₂.isLt; omega)
          have hsc_x := ih.1 hx
          by_cases hpeq : p = q₀
          · have hj2_lt := j₂.isLt
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r1_pi_inr_lt hdM_M hq0_le j₁ hx (by omega)] at hsc_x
              rw [r1_pi_inr_ge hdM_M hq0_le j₂ hy (by omega)]
              have hidx : (⟨j₂.val - q₀, by dsimp [r1InGap] at hy; omega⟩ : Fin (mY - q₀)) = ⟨j₁.val, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hidx]
            · rw [r1_pi_inr_ge hdM_M hq0_le j₂ hx (by omega)] at hsc_x
              rw [r1_pi_inr_lt hdM_M hq0_le j₁ hy (by omega)]
              have hidx : (⟨j₁.val, by omega⟩ : Fin (mY - q₀)) = ⟨j₂.val - q₀, by dsimp [r1InGap] at hx; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [hidx]
          · have hpm : p < mY := by have := j₂.isLt; omega
            have hfm' : FullMatch1 (r4Y' q₀ Y) (p - q₀) := by
              rcases r4y_Y_to_Yp_fm (by omega) hq0_fm hq0_min hp0 hpm hfm with
                rfl | ⟨_, _, hres⟩ | ⟨_, hle, _⟩
              · exact absurd rfl hpeq
              · exact hres
              · omega
            have hj2_lt := j₂.isLt
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [r1_pi_inr_lt hdM_M hq0_le j₁ hx (by omega)] at hsc_x
              rw [r1_pi_inr_ge hdM_M hq0_le j₂ hy (by omega)] at hwy' ⊢
              refine .step hsc_x ?_ hwy'
              exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q₀, by omega⟩, p - q₀,
                by omega, hfm', by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · rw [r1_pi_inr_ge hdM_M hq0_le j₂ hx (by omega)] at hsc_x
              rw [r1_pi_inr_lt hdM_M hq0_le j₁ hy (by omega)] at hwy' ⊢
              refine .step hsc_x ?_ hwy'
              exact Or.inr (Or.inl ⟨⟨j₁.val, by omega⟩, ⟨j₂.val - q₀, by omega⟩, p - q₀,
                by omega, hfm', by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
        · rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
            ⟨hd_neg, hd_le⟩ | rfl | ⟨hd_gt, hd_ge⟩
          · have hi_lt : i.val < dM + (mY - q₀) := by have := j.isLt; omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hx : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
              have hsc_x := ih.1 hx
              rw [r1_pi_inl_lt hdM_M hq0_le i hx hi_lt] at hsc_x
              dsimp [r1InGap] at hy
              by_cases hj_lo : j.val < mY - q₀
              · rw [r1_pi_inr_lt hdM_M hq0_le j hy hj_lo] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, d,
                  r1_fmc_L hdM_M hq0_le hd_le hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
              · rw [r1_pi_inr_ge hdM_M hq0_le j hy hj_lo] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val - q₀, by omega⟩,
                  d + (q₀ : Int), r1_fmc_L_add hdM_M hq0_le hq0_fm hd_le hfc,
                  by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · by_cases hx_gap : r1InGap mX mY dM q₀ (.inr j)
              · dsimp [r1InGap] at hx_gap
                have hj_lt := j.isLt; have hi_lt' := i.isLt
                have hidx : (⟨((j.val : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
                have hsc_a := ih.2 j.val hx_gap.1 hx_gap.2 hj_lt (by omega) (Or.inl rfl)
                  d (by omega) hfc (by omega) (by omega) (by rw [hidx]; exact hy)
                rwa [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)] at hsc_a
              · have hsc_x := ih.1 hx_gap
                rw [r1_pi_inl_lt hdM_M hq0_le i hy hi_lt] at hwy' ⊢
                dsimp [r1InGap] at hx_gap
                by_cases hj_lo : j.val < mY - q₀
                · rw [r1_pi_inr_lt hdM_M hq0_le j hx_gap hj_lo] at hsc_x
                  refine .step hsc_x ?_ hwy'
                  exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, d,
                    r1_fmc_L hdM_M hq0_le hd_le hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                · rw [r1_pi_inr_ge hdM_M hq0_le j hx_gap hj_lo] at hsc_x
                  refine .step hsc_x ?_ hwy'
                  exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val - q₀, by omega⟩,
                    d + (q₀ : Int), r1_fmc_L_add hdM_M hq0_le hq0_fm hd_le hfc,
                    by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
          · have hx : ¬ r1InGap mX mY dM q₀ x := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (dsimp [r1InGap] at hy ⊢; omega)
            have hsc_x := ih.1 hx
            dsimp [r1InGap] at hx hy
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · by_cases hj_lo : j.val < mY - q₀
              · rw [r1_pi_inl_lt hdM_M hq0_le i hx (by omega)] at hsc_x
                rw [r1_pi_inr_lt hdM_M hq0_le j hy hj_lo] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, (dM : Int),
                  r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
              · rw [r1_pi_inl_ge hdM_M hq0_le i hx (by omega)] at hsc_x
                rw [r1_pi_inr_ge hdM_M hq0_le j hy hj_lo] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩, (dM : Int),
                  r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · by_cases hj_lo : j.val < mY - q₀
              · rw [r1_pi_inr_lt hdM_M hq0_le j hx hj_lo] at hsc_x
                rw [r1_pi_inl_lt hdM_M hq0_le i hy (by omega)] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lo⟩, (dM : Int),
                  r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
              · rw [r1_pi_inr_ge hdM_M hq0_le j hx hj_lo] at hsc_x
                rw [r1_pi_inl_ge hdM_M hq0_le i hy (by omega)] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩, (dM : Int),
                  r1_fmc_dM hdM_M hq0_le hscM.1, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
          · have hi_ge : ¬ (i.val < dM + (mY - q₀)) := by omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hx : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
              have hsc_x := ih.1 hx
              rw [r1_pi_inl_ge hdM_M hq0_le i hx hi_ge] at hsc_x
              dsimp [r1InGap] at hy
              by_cases hj_lo : j.val < mY - q₀
              · rw [r1_pi_inr_lt hdM_M hq0_le j hy hj_lo] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val, hj_lo⟩, d - (q₀ : Int),
                  r1_fmc_R_sub hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
              · rw [r1_pi_inr_ge hdM_M hq0_le j hy hj_lo] at hwy' ⊢
                refine .step hsc_x ?_ hwy'
                exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩,
                  d, r1_fmc_R hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
            · by_cases hx_gap : r1InGap mX mY dM q₀ (.inr j)
              · dsimp [r1InGap] at hx_gap
                have hj_lt := j.isLt; have hi_lt := i.isLt
                have hidx : (⟨((j.val : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
                have hsc_a := ih.2 j.val hx_gap.1 hx_gap.2 hj_lt (by omega) (Or.inl rfl)
                  d (by omega) hfc (by omega) (by omega) (by rw [hidx]; exact hy)
                rwa [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)] at hsc_a
              · have hsc_x := ih.1 hx_gap
                rw [r1_pi_inl_ge hdM_M hq0_le i hy hi_ge] at hwy' ⊢
                dsimp [r1InGap] at hx_gap
                by_cases hj_lo : j.val < mY - q₀
                · rw [r1_pi_inr_lt hdM_M hq0_le j hx_gap hj_lo] at hsc_x
                  refine .step hsc_x ?_ hwy'
                  exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val, hj_lo⟩, d - (q₀ : Int),
                    r1_fmc_R_sub hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
                · rw [r1_pi_inr_ge hdM_M hq0_le j hx_gap hj_lo] at hsc_x
                  refine .step hsc_x ?_ hwy'
                  exact Or.inr (Or.inr ⟨⟨i.val - q₀, by omega⟩, ⟨j.val - q₀, by omega⟩,
                    d, r1_fmc_R hdM_M hq0_le hscM.1 hq0_fm hd_ge hfc, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
      refine ⟨hy_out, ?_⟩
      intro g hg_lo hg_hi hg_mY hid hor d' hd'_ne hfc' hlo' hhi' hn'
      have hst_d' : pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y)
          (r1Pi hdM_M hq0_le (.inl ⟨((g : Int) + d').toNat, by omega⟩) hn') = .star := by
        rw [r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm]
        dsimp [pairAt]
        have he1 := hfc'.2 ((g : Int) + d').toNat (by omega) g hg_mY (by omega)
        rw [he1]
        rcases hor with rfl | rfl
        · exact hwy
        · have he2 := hscM.1.2 (dM + g) hid g hg_mY (by omega)
          rw [← he2]; exact hwy
      rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
          ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
      · exfalso
        have hpb := hpX_bnd p hp0 hfm
        rcases hor with h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
        · cases h2
        · cases h2
        · have hi := congrArg Fin.val (Sum.inl.inj h2); dsimp at hi; omega
        · have hi := congrArg Fin.val (Sum.inl.inj h2); have := i₂.isLt; dsimp at hi; omega
      · exfalso
        have hp_ge : q₀ ≤ p := Classical.byContradiction fun hlt => hq0_min p hp0 (by omega) hfm
        rcases hor with h | h <;> rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h] at h2
        · have hj := congrArg Fin.val (Sum.inr.inj h2); dsimp at hj; omega
        · have hj := congrArg Fin.val (Sum.inr.inj h2); have := j₂.isLt; dsimp at hj; omega
        · cases h2
        · cases h2
      · rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt hdM_M hscM hgap_uniq hfc with
          ⟨hd_neg, hd_le⟩ | rfl | ⟨hd_gt, hd_ge⟩
        · rcases hor with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h2
            have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
            have hi_lt := i.isLt
            have hnx : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
            have hsc_x : SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀
                (r1Pi hdM_M hq0_le (.inl i) hnx) := by
              rw [← r1_pi_eq hdM_M hq0_le h1 (by rw [h1]; exact hnx) hnx]
              exact ih.1 (by rw [h1]; exact hnx)
            have hidx : (⟨((g : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
            refine r1_X_walk_sc_bridge hmy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_bnd hpX_rem_lt
              hdM_M hq0_le hscM hgap_uniq hg_lo hg_hi (by omega) hd'_ne hfc hfc'
              (by omega) (by omega) hlo' hhi' (by rw [hidx]; exact hnx) hn' hst_d' ?_
            rw [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)]
            exact hsc_x
          · rw [h] at h2; cases h2
          · rw [h] at h2; cases h2
          · exfalso
            rw [h] at h2
            have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
            have hj_lt := j.isLt; omega
        · rcases hor with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h2
            have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
            have hx_eq : x = .inl ⟨dM + g, hid⟩ := by rw [h1]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
            rw [hx_eq] at ih
            exact ih.2 g hg_lo hg_hi hg_mY hid (Or.inr rfl) d' hd'_ne hfc' hlo' hhi' hn'
          · rw [h] at h2; cases h2
          · rw [h] at h2; cases h2
          · rw [h] at h2
            have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
            have hx_eq : x = .inr ⟨g, hg_mY⟩ := by rw [h1]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
            rw [hx_eq] at ih
            exact ih.2 g hg_lo hg_hi hg_mY hid (Or.inl rfl) d' hd'_ne hfc' hlo' hhi' hn'
        · rcases hor with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h2
            have hjg : j.val = g := (congrArg Fin.val (Sum.inr.inj h2)).symm
            have hi_lt := i.isLt
            have hnx : ¬ r1InGap mX mY dM q₀ (.inl i) := by dsimp [r1InGap]; omega
            have hsc_x : SoftStarConn (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u₀
                (r1Pi hdM_M hq0_le (.inl i) hnx) := by
              rw [← r1_pi_eq hdM_M hq0_le h1 (by rw [h1]; exact hnx) hnx]
              exact ih.1 (by rw [h1]; exact hnx)
            have hidx : (⟨((g : Int) + d).toNat, by omega⟩ : Fin mX) = i := Fin.ext (by dsimp; omega)
            refine r1_X_walk_sc_bridge hmy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_bnd hpX_rem_lt
              hdM_M hq0_le hscM hgap_uniq hg_lo hg_hi (by omega) hd'_ne hfc hfc'
              (by omega) (by omega) hlo' hhi' (by rw [hidx]; exact hnx) hn' hst_d' ?_
            rw [r1_pi_eq hdM_M hq0_le (congrArg Sum.inl hidx)]
            exact hsc_x
          · rw [h] at h2; cases h2
          · rw [h] at h2; cases h2
          · exfalso
            rw [h] at h2
            have hig : i.val = dM + g := (congrArg Fin.val (Sum.inl.inj h2)).symm
            have hj_lt := j.isLt; omega
  have hpre : ∀ w : VSlot (mX - q₀) (mY - q₀),
      pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) w = .star →
      ∃ (a : VSlot mX mY) (ha : ¬ r1InGap mX mY dM q₀ a),
        r1Pi hdM_M hq0_le a ha = w ∧ pairAt X Y a = .star := by
    intro w hw
    cases w with
    | inl i =>
      have hi_lt := i.isLt
      by_cases hi1 : i.val < dM + (mY - q₀)
      · have ha : ¬ r1InGap mX mY dM q₀ (.inl ⟨i.val, by omega⟩) := by dsimp [r1InGap]; omega
        have hpa := r1_pi_inl_lt hdM_M hq0_le ⟨i.val, by omega⟩ ha hi1
        exact ⟨.inl ⟨i.val, by omega⟩, ha, hpa, by
          rw [← r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm _ ha, hpa]; exact hw⟩
      · have ha : ¬ r1InGap mX mY dM q₀ (.inl ⟨i.val + q₀, by omega⟩) := by dsimp [r1InGap]; omega
        have hpa := r1_pi_inl_ge hdM_M hq0_le ⟨i.val + q₀, by omega⟩ ha (by dsimp; omega)
        have hidx : (⟨i.val + q₀ - q₀, by omega⟩ : Fin (mX - q₀)) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at hpa
        exact ⟨.inl ⟨i.val + q₀, by omega⟩, ha, hpa, by
          rw [← r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm _ ha, hpa]; exact hw⟩
    | inr j =>
      have ha : ¬ r1InGap mX mY dM q₀ (.inr ⟨j.val, by omega⟩) := by dsimp [r1InGap]; omega
      have hpa := r1_pi_inr_lt hdM_M hq0_le ⟨j.val, by omega⟩ ha j.isLt
      exact ⟨.inr ⟨j.val, by omega⟩, ha, hpa, by
        rw [← r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm _ ha, hpa]; exact hw⟩
  intro u v hu hv
  rcases hpre u hu with ⟨a, ha, hpa, ha_st⟩
  rcases hpre v hv with ⟨b, hb, hpb, hb_st⟩
  rw [← hpb]
  exact (haux u hu ha hpa (hinv.hsconn a b ha_st hb_st)).1 hb

/-! ### Part 4: `Blocks2` Reduction — Level 0 (`BlocksCross` outside gap-plus) -/

private theorem r1_blocksCross_sub2_pair_chain {mX mY q dM q₀ : Nat}
    {U : PWord mX q} {V : PWord mY q} {c : Fin q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross U V (dM : Int)) (hq0_fm : FullMatch1 V q₀)
    {delta dR : Int} (hbc : BlocksCross U V c delta)
    (hdR_gt : (mX : Int) - mY < dR) (hdR_ge : (dM : Int) + q₀ ≤ dR) (hdR_lt : dR < delta)
    (hfcR : FullMatchCross U V dR)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hx0_ge : dM + q₀ ≤ x₀) (hy0_lo : mY - q₀ ≤ y₀)
    (hw : (U ⟨x₀, hx₀⟩ = .star ∧ V ⟨y₀, hy₀⟩ = .col c) ∨
          (U ⟨x₀, hx₀⟩ = .col c ∧ V ⟨y₀, hy₀⟩ = .star))
    (hmin_y : ∀ (y : Nat) (_ : y < y₀) (_ : 0 ≤ (y : Int) + delta) (_ : (y : Int) + delta < mX),
      U ⟨((y : Int) + delta).toNat, by omega⟩ = V ⟨y, by omega⟩)
    (hk_ex : ∃ k : Nat, 1 ≤ k ∧ k * (delta - dR).toNat ≤ y₀ ∧
      y₀ - k * (delta - dR).toNat < mY - q₀) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le U) (r4Y' q₀ V) c := by
  let s : Nat := (delta - dR).toNat
  have hs0 : 0 < s := by dsimp [s]; omega
  have hdel_eq : (delta.toNat : Int) = delta := by omega
  have hs_eq : (s : Int) = delta - dR := by dsimp [s]; omega
  obtain ⟨k, hk1, hk_le, hk_lt, hprev, hkmul⟩ :=
    r3c2_min_step_back (x := y₀) (r := s) (l := mY - q₀) hs0 hy0_lo hk_ex
  have hkm1_le : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
  have hk_m1 : k * s = (k - 1) * s + s := hkmul.symm
  have hchain : ∀ (t a : Nat) (_ : a + t * s < y₀),
      V ⟨a, by omega⟩ = V ⟨a + t * s, by omega⟩ := by
    intro t
    induction t with
    | zero => intro a ha; simp
    | succ t ih =>
      intro a ha
      have hmul : (t + 1) * s = t * s + s := Nat.succ_mul t s
      have ha1 : a + t * s < y₀ := by rw [hmul] at ha; omega
      have h1 := ih a ha1
      have hmin1 := hmin_y (a + t * s) ha1 (by omega) (by omega)
      have hfc1 := hfcR.2 ((a + t * s : Nat) + delta.toNat) (by omega) (a + (t + 1) * s)
        (by rw [hmul]; omega) (by rw [hmul]; omega)
      have hidx1 : (⟨((a + t * s : Nat) + delta).toNat, by omega⟩ : Fin mX) =
          ⟨a + t * s + delta.toNat, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hmin1
      exact h1.trans (hmin1.symm.trans hfc1)
  let j₀ : Nat := y₀ - k * s
  let delta' : Int := delta + (k * s : Nat) - (q₀ : Int)
  refine Or.inr (Or.inr ⟨delta', ?_, x₀ - q₀, by omega, j₀, by dsimp [j₀]; omega,
    by dsimp [delta', j₀]; omega, ?_⟩)
  · intro i hi j hj hrel'
    have hidM : dM ≤ i := by dsimp [delta'] at hrel'; omega
    have hjks_lt : j + k * s < mY := by dsimp [delta'] at hrel'; omega
    have hjkm1_lt : j + (k - 1) * s < y₀ := by omega
    have hV_eq := hchain (k - 1) j hjkm1_lt
    let x' : Nat := j + (k - 1) * s + delta.toNat
    have hx'_lt : x' < mX := by dsimp [x']; omega
    have hmin_x' := hmin_y (j + (k - 1) * s) hjkm1_lt (by omega) (by omega)
    have hidx1 : (⟨((j + (k - 1) * s : Nat) + delta).toNat, by omega⟩ : Fin mX) =
        ⟨x', hx'_lt⟩ := Fin.ext (by dsimp [x']; omega)
    rw [hidx1] at hmin_x'
    have hfc_x' := hfcR.2 x' hx'_lt (j + k * s) hjks_lt (by dsimp [x']; omega)
    have hbc_i := hbc.1 (i + q₀) (by omega) (j + k * s) hjks_lt (by dsimp [delta'] at hrel'; omega)
    rw [r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm i hi hidM]
    dsimp [r4Y']
    rw [hV_eq, ← hmin_x', hfc_x']
    exact hbc_i
  · have hV_eq : V ⟨j₀, by omega⟩ = V ⟨y₀, hy₀⟩ := by
      have h1 := hchain (k - 1) j₀ (by dsimp [j₀]; omega)
      have hmin1 := hmin_y (j₀ + (k - 1) * s) (by dsimp [j₀]; omega) (by omega) (by omega)
      have hidx1 : (⟨((j₀ + (k - 1) * s : Nat) + delta).toNat, by omega⟩ : Fin mX) =
          ⟨j₀ + (k - 1) * s + delta.toNat, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hmin1
      have hfc1 := hfcR.2 (j₀ + (k - 1) * s + delta.toNat) (by omega) y₀ hy₀
        (by dsimp [j₀]; omega)
      exact h1.trans (hmin1.symm.trans hfc1)
    rw [r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm (x₀ - q₀) (by omega) (by omega)]
    have hidx_x : (⟨x₀ - q₀ + q₀, by omega⟩ : Fin mX) = ⟨x₀, hx₀⟩ := Fin.ext (by dsimp; omega)
    rw [hidx_x]
    dsimp [r4Y']
    rw [hV_eq]
    exact hw

private theorem r1_blocksCross_sub3_pair_chain {mX mY q dM q₀ : Nat}
    {U : PWord mX q} {V : PWord mY q} {c : Fin q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross U V (dM : Int)) (hq0_fm : FullMatch1 V q₀)
    {delta dR : Int} (hbc : BlocksCross U V c delta)
    (hdel_gt : (mX : Int) - mY < delta) (hdel_ge : (dM : Int) + q₀ ≤ delta) (hdel_lt : delta < dR)
    (hfcR : FullMatchCross U V dR)
    {x₀ y₀ : Nat} (hx₀ : x₀ < mX) (hy₀ : y₀ < mY) (hrel : (x₀ : Int) - delta = y₀)
    (hy0_lo : mY - q₀ ≤ y₀) (hyd_hi : (y₀ : Int) + dR < mX)
    (hw : (U ⟨x₀, hx₀⟩ = .star ∧ V ⟨y₀, hy₀⟩ = .col c) ∨
          (U ⟨x₀, hx₀⟩ = .col c ∧ V ⟨y₀, hy₀⟩ = .star))
    (hmin_y : ∀ (y : Nat) (_ : y < y₀) (_ : 0 ≤ (y : Int) + delta) (_ : (y : Int) + delta < mX),
      U ⟨((y : Int) + delta).toNat, by omega⟩ = V ⟨y, by omega⟩)
    (hk_ex : ∃ k : Nat, 1 ≤ k ∧ k * (dR - delta).toNat ≤ y₀ ∧
      y₀ - k * (dR - delta).toNat < mY - q₀) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le U) (r4Y' q₀ V) c := by
  let s : Nat := (dR - delta).toNat
  have hs0 : 0 < s := by dsimp [s]; omega
  have hdR_eq : (dR.toNat : Int) = dR := by omega
  have hs_eq : (s : Int) = dR - delta := by dsimp [s]; omega
  obtain ⟨k, hk1, hk_le, hk_lt, hprev, hkmul⟩ :=
    r3c2_min_step_back (x := y₀) (r := s) (l := mY - q₀) hs0 hy0_lo hk_ex
  have hkm1_le : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
  have hk_m1 : k * s = (k - 1) * s + s := hkmul.symm
  have hchain : ∀ (t a : Nat) (_ : a + t * s < y₀),
      V ⟨a, by omega⟩ = V ⟨a + t * s, by omega⟩ := by
    intro t
    induction t with
    | zero => intro a ha; simp
    | succ t ih =>
      intro a ha
      have hmul : (t + 1) * s = t * s + s := Nat.succ_mul t s
      have ha1 : a + t * s < y₀ := by rw [hmul] at ha; omega
      have h1 := ih a ha1
      have hfc1 := hfcR.2 (a + t * s + dR.toNat) (by omega) (a + t * s) (by omega) (by omega)
      have hmin1 := hmin_y (a + (t + 1) * s) (by omega) (by omega) (by rw [hmul]; omega)
      have hidx_eq : ((a + (t + 1) * s : Nat) + delta).toNat = a + t * s + dR.toNat := by
        rw [hmul]; omega
      have hidx1 : (⟨((a + (t + 1) * s : Nat) + delta).toNat, by rw [hmul]; omega⟩ : Fin mX) =
          ⟨a + t * s + dR.toNat, by omega⟩ := Fin.ext hidx_eq
      rw [hidx1] at hmin1
      exact h1.trans (hfc1.symm.trans hmin1)
  let j₀ : Nat := y₀ - k * s
  let delta' : Int := delta + (k * s : Nat) + (s : Int) - (q₀ : Int)
  let x_w : Nat := ((y₀ : Int) + dR).toNat - q₀
  have hx_w_ge : dM ≤ x_w := by dsimp [x_w]; omega
  have hx_w_lt : x_w < mX - q₀ := by dsimp [x_w]; omega
  refine Or.inr (Or.inr ⟨delta', ?_, x_w, hx_w_lt, j₀, by dsimp [j₀]; omega,
    by dsimp [delta', x_w, j₀]; omega, ?_⟩)
  · intro i hi j hj hrel'
    have hidM : dM ≤ i := by dsimp [delta'] at hrel'; omega
    have hjks_lt : j + k * s < mY := by dsimp [delta'] at hrel'; omega
    have hjkm1_lt : j + (k - 1) * s < y₀ := by omega
    have hV_eq := hchain (k - 1) j hjkm1_lt
    let x' : Nat := j + (k - 1) * s + dR.toNat
    have hx'_lt : x' < mX := by dsimp [x']; omega
    have hfc_x' := hfcR.2 x' hx'_lt (j + (k - 1) * s) (by omega) (by dsimp [x']; omega)
    have hbc_x' := hbc.1 x' hx'_lt (j + k * s) hjks_lt (by dsimp [x']; omega)
    have hfc_i := hfcR.2 (i + q₀) (by omega) (j + k * s) hjks_lt
      (by dsimp [delta'] at hrel'; omega)
    rw [r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm i hi hidM]
    dsimp [r4Y']
    rw [hV_eq, ← hfc_x', hfc_i]
    exact r1_bp_flip hbc_x'
  · have hj0_km1 : j₀ + (k - 1) * s < y₀ := by dsimp [j₀]; omega
    have hV_eq := hchain (k - 1) j₀ hj0_km1
    have hidx1 : (⟨j₀ + (k - 1) * s, by omega⟩ : Fin mY) = ⟨y₀ - s, by omega⟩ :=
      Fin.ext (by dsimp [j₀]; omega)
    rw [hidx1] at hV_eq
    have hfc_x0 := hfcR.2 x₀ hx₀ (y₀ - s) (by omega) (by omega)
    have hfc_xd := hfcR.2 (x_w + q₀) (by dsimp [x_w]; omega) y₀ hy₀ (by dsimp [x_w]; omega)
    rw [r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm x_w hx_w_lt hx_w_ge]
    dsimp [r4Y']
    rw [hV_eq, ← hfc_x0, hfc_xd]
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem r1_blocksCross_neg_le {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {delta : Int} (hdel_neg : delta < 0) (hdel_le : delta ≤ (dM : Int) - q₀)
    (hbc : BlocksCross X Y c delta) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  have hq0_pos : 0 < q₀ := by omega
  by_cases hex_lo : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
      (x : Int) - delta = y ∧
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ y < mY - q₀
  · obtain ⟨x, hx, y, hy, hrel, hw, hy_lt⟩ := hex_lo
    have hx_lt_d : x < dM + (mY - q₀) := by omega
    refine Or.inr (Or.inr ⟨delta, ?_, x, by omega, y, hy_lt, hrel, ?_⟩)
    · intro i hi j hj hrel'
      have hi_lt : i < dM + (mY - q₀) := by omega
      dsimp [r1X', r4Y']
      split
      · exact hbc.1 i (by omega) j (by omega) hrel'
      · omega
    · dsimp [r1X', r4Y']
      split
      · exact hw
      · omega
  · by_cases hex_hi : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
        (x : Int) - delta = y ∧
        ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
         (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ q₀ ≤ y
    · obtain ⟨x, hx, y, hy, hrel, hw, hy_ge⟩ := hex_hi
      have hx_lt_d : x < dM + (mY - q₀) := by omega
      refine Or.inr (Or.inr ⟨delta + (q₀ : Int), ?_, x, by omega, y - q₀, by omega, by omega, ?_⟩)
      · intro i hi j hj hrel'
        have hi_lt : i < dM + (mY - q₀) := by omega
        dsimp [r1X']
        split
        · rw [r1_Y_alt hq0_fm j hj]
          exact hbc.1 i (by omega) (j + q₀) (by omega) (by omega)
        · omega
      · dsimp [r1X']
        split
        · rw [r1_Y_alt hq0_fm (y - q₀) (by omega)]
          have hidx : (⟨y - q₀ + q₀, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hw
        · omega
    · have honly : ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY), (x : Int) - delta = y →
          ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
           (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) → mY - q₀ ≤ y ∧ y < q₀ := fun x hx y hy hrel hw =>
        ⟨Classical.byContradiction fun hlt => hex_lo ⟨x, hx, y, hy, hrel, hw, by omega⟩,
         Classical.byContradiction fun hge => hex_hi ⟨x, hx, y, hy, hrel, hw, by omega⟩⟩
      let P_y : Nat → Prop := fun y =>
        ∃ (hy : y < mY) (x : Nat) (hx : x < mX), (x : Int) - delta = y ∧
          ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
           (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))
      have hex_y : ∃ y : Nat, y ≤ q₀ - 1 ∧ P_y y := by
        rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
        have hg := honly x hx y hy hrel hw
        exact ⟨y, by omega, hy, x, hx, hrel, hw⟩
      obtain ⟨y_max, _, ⟨hy_max, x_max, hx_max, hrel_max, hw_max⟩, hmax_m⟩ :=
        r1_exists_max_nat_le P_y (q₀ - 1) hex_y
      have hy_max_gap := honly x_max hx_max y_max hy_max hrel_max hw_max
      have hx_max_lt_dM : x_max < dM := by omega
      have hy_max_sc : Y ⟨y_max, hy_max⟩ = .star ∨ Y ⟨y_max, hy_max⟩ = .col c := by
        rcases hw_max with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr h2
        · exact Or.inl h2
      obtain ⟨d, hd_ne, hfc_d, hlo_d, hhi_d, hd_LR⟩ :=
        r1_P4_GY_exit hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
          hy_max_gap.1 hy_max_gap.2 hy_max hy_max_sc
      rcases hd_LR with ⟨hdL_neg, hdL_le⟩ | ⟨hdR_gt, hdR_ge⟩
      · have hdL_ne_del : d ≠ delta := by
          intro heq; subst heq
          have he := hfc_d.2 x_max hx_max y_max hy_max hrel_max
          rcases hw_max with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at he <;> cases he
        have hinvR := rectTwoSidedInv_reverse hinv
        have hXXR := starXXShift_reverse hXX
        have hSYR := r1_starYYShift_reverse hSY
        have hq0_minR : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
          hq0_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
        have hpX_bndR := r1_hpX_bnd_reverse hpX_bnd
        have hgap_uniqR := r1_hgap_uniq_reverse hgap_uniq
        have hscMR : StarCrossShift X.reverse Y.reverse ((mX - mY - dM : Nat) : Int) := by
          have h := starCrossShift_reverse hscM
          have heq : ((mX - mY - dM : Nat) : Int) = (mX : Int) - mY - dM := by omega
          rwa [heq]
        have hbcR := blocksCross_reverse hbc
        let dM_rev : Nat := mX - mY - dM
        let delta_rev : Int := (mX : Int) - mY - delta
        let dR_rev : Int := (mX : Int) - mY - d
        let y0_rev : Nat := mY - 1 - y_max
        let x0_rev : Nat := mX - 1 - x_max
        have hy0_rev_lt : y0_rev < mY := by dsimp [y0_rev]; omega
        have hx0_rev_lt : x0_rev < mX := by dsimp [x0_rev]; omega
        have hrel_rev : (x0_rev : Int) - delta_rev = y0_rev := by dsimp [x0_rev, y0_rev, delta_rev]; omega
        have hw_rev : (X.reverse ⟨x0_rev, hx0_rev_lt⟩ = .star ∧ Y.reverse ⟨y0_rev, hy0_rev_lt⟩ = .col c) ∨
            (X.reverse ⟨x0_rev, hx0_rev_lt⟩ = .col c ∧ Y.reverse ⟨y0_rev, hy0_rev_lt⟩ = .star) := by
          dsimp [PWord.reverse, x0_rev, y0_rev]
          have hx_id : (⟨mX - 1 - (mX - 1 - x_max), by omega⟩ : Fin mX) = ⟨x_max, hx_max⟩ := Fin.ext (by dsimp; omega)
          have hy_id : (⟨mY - 1 - (mY - 1 - y_max), by omega⟩ : Fin mY) = ⟨y_max, hy_max⟩ := Fin.ext (by dsimp; omega)
          rw [hx_id, hy_id]; exact hw_max
        have hmin_y_rev : ∀ (y : Nat) (_ : y < y0_rev) (_ : 0 ≤ (y : Int) + delta_rev)
            (_ : (y : Int) + delta_rev < mX),
            X.reverse ⟨((y : Int) + delta_rev).toNat, by omega⟩ = Y.reverse ⟨y, by omega⟩ := by
          intro y hy_lt hy_lo hy_hi
          have h1 := (hbcR.1 ((y : Int) + delta_rev).toNat (by omega) y (by omega) (by omega)).2.2
          rcases h1 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · exact heq
          · exfalso
            let x' : Nat := mX - 1 - ((y : Int) + delta_rev).toNat
            have hx'_lt : x' < mX := by dsimp [x']; omega
            have hy'_lt : mY - 1 - y < mY := by omega
            have hrel' : (x' : Int) - delta = (mY - 1 - y : Nat) := by dsimp [x', delta_rev]; omega
            have hw' : (X ⟨x', hx'_lt⟩ = .star ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .col c) ∨
                (X ⟨x', hx'_lt⟩ = .col c ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .star) := by
              dsimp [PWord.reverse, x'] at hst hcol ⊢; exact Or.inl ⟨hst, hcol⟩
            have hgap' := honly x' hx'_lt (mY - 1 - y) hy'_lt hrel' hw'
            exact hmax_m (mY - 1 - y) (by dsimp [y0_rev] at hy_lt; omega) (by omega) ⟨hy'_lt, x', hx'_lt, hrel', hw'⟩
          · exfalso
            let x' : Nat := mX - 1 - ((y : Int) + delta_rev).toNat
            have hx'_lt : x' < mX := by dsimp [x']; omega
            have hy'_lt : mY - 1 - y < mY := by omega
            have hrel' : (x' : Int) - delta = (mY - 1 - y : Nat) := by dsimp [x', delta_rev]; omega
            have hw' : (X ⟨x', hx'_lt⟩ = .star ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .col c) ∨
                (X ⟨x', hx'_lt⟩ = .col c ∧ Y ⟨mY - 1 - y, hy'_lt⟩ = .star) := by
              dsimp [PWord.reverse, x'] at hst hcol ⊢; exact Or.inr ⟨hcol, hst⟩
            have hgap' := honly x' hx'_lt (mY - 1 - y) hy'_lt hrel' hw'
            exact hmax_m (mY - 1 - y) (by dsimp [y0_rev] at hy_lt; omega) (by omega) ⟨hy'_lt, x', hx'_lt, hrel', hw'⟩
        have hfcR_rev : FullMatchCross X.reverse Y.reverse dR_rev :=
          fullMatchCross_reverseTm hfc_d
        rcases Int.lt_trichotomy delta d with h_del_lt | h_eq | h_d_lt
        · by_cases hgap_d : mY - q₀ ≤ (y_max : Int) + d
          · exact False.elim (r1_gap_trio_isolated hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
              hdM_M hscM hgap_uniq hy_max_gap.1 hy_max_gap.2 hy_max hy_max_sc hdL_neg hfc_d hgap_d hhi_d)
          · let s : Nat := (delta_rev - dR_rev).toNat
            have hs0 : 0 < s := by dsimp [s, delta_rev, dR_rev]; omega
            have hs_lt : s < mY - q₀ := by dsimp [s, delta_rev, dR_rev]; omega
            let k : Nat := y0_rev / s
            have hdiv := Nat.div_add_mod y0_rev s
            have hmod_lt : y0_rev % s < s := Nat.mod_lt y0_rev hs0
            have hk1 : 1 ≤ k := by
              by_cases hk0 : k = 0
              · have hrem_eq : y0_rev = y0_rev % s := by
                  dsimp [k] at hk0; rw [hk0, Nat.mul_zero, Nat.zero_add] at hdiv; exact hdiv.symm
                have hlt_s : y0_rev < s := by rw [hrem_eq]; exact hmod_lt
                dsimp [y0_rev] at hlt_s; omega
              · exact Nat.pos_of_ne_zero hk0
            have hk_le : k * s ≤ y0_rev := by dsimp [k]; rw [Nat.mul_comm]; exact Nat.mul_div_le y0_rev s
            have hk_sub : y0_rev - k * s < mY - q₀ := by dsimp [k]; rw [Nat.mul_comm] at hdiv; omega
            have hb2R := r1_blocksCross_sub2_pair_chain (dM := dM_rev) (by omega) hq0_le
              hscMR.1 (fullMatch1_reverse_tm hq0_fm) hbcR
              (by dsimp [dR_rev]; omega) (by dsimp [dM_rev, dR_rev]; omega) (by dsimp [dR_rev, delta_rev]; omega)
              hfcR_rev hx0_rev_lt hy0_rev_lt hrel_rev (by dsimp [x0_rev, dM_rev]; omega)
              (by dsimp [y0_rev]; omega) hw_rev hmin_y_rev ⟨k, hk1, hk_le, hk_sub⟩
            have hb2 := blocks2_reverse hb2R
            rw [← r1X'_reverse dM q₀ hdM_M hq0_le hscM.1 hq0_fm,
                ← r4Y'_reverse hq0_le hq0_fm] at hb2
            have heq_X : (r1X' dM q₀ hdM_M hq0_le X).reverse.reverse = r1X' dM q₀ hdM_M hq0_le X :=
              PWord.reverse_reverse _
            have heq_Y : (r4Y' q₀ Y).reverse.reverse = r4Y' q₀ Y := PWord.reverse_reverse _
            rwa [heq_X, heq_Y] at hb2
        · exact absurd h_eq.symm hdL_ne_del
        · let s : Nat := (dR_rev - delta_rev).toNat
          have hs0 : 0 < s := by dsimp [s, dR_rev, delta_rev]; omega
          by_cases hk_ex : ∃ k : Nat, 1 ≤ k ∧ k * s ≤ y0_rev ∧ y0_rev - k * s < mY - q₀
          · have hb2R := r1_blocksCross_sub3_pair_chain (dM := dM_rev) (by omega) hq0_le
              hscMR.1 (fullMatch1_reverse_tm hq0_fm) hbcR
              (by omega) (by dsimp [dM_rev]; omega) (by dsimp [dR_rev]; omega)
              hfcR_rev hx0_rev_lt hy0_rev_lt hrel_rev (by dsimp [y0_rev]; omega)
              (by dsimp [y0_rev, dR_rev]; omega) hw_rev hmin_y_rev hk_ex
            have hb2 := blocks2_reverse hb2R
            rw [← r1X'_reverse dM q₀ hdM_M hq0_le hscM.1 hq0_fm,
                ← r4Y'_reverse hq0_le hq0_fm] at hb2
            have heq_X : (r1X' dM q₀ hdM_M hq0_le X).reverse.reverse = r1X' dM q₀ hdM_M hq0_le X :=
              PWord.reverse_reverse _
            have heq_Y : (r4Y' q₀ Y).reverse.reverse = r4Y' q₀ Y := PWord.reverse_reverse _
            rwa [heq_X, heq_Y] at hb2
          · exfalso
            have hmYq_le_s : mY - q₀ ≤ s := by
              refine Classical.byContradiction fun hlt => ?_
              have hdiv := Nat.div_add_mod y0_rev s
              have hmod_lt : y0_rev % s < s := Nat.mod_lt y0_rev hs0
              let k : Nat := y0_rev / s
              have hk1 : 1 ≤ k := by
                by_cases hk0 : k = 0
                · have hrem_eq : y0_rev = y0_rev % s := by
                    dsimp [k] at hk0; rw [hk0, Nat.mul_zero, Nat.zero_add] at hdiv; exact hdiv.symm
                  have hlt_s : y0_rev < s := by rw [hrem_eq]; exact hmod_lt
                  dsimp [y0_rev] at hlt_s; omega
                · exact Nat.pos_of_ne_zero hk0
              have hk_le : k * s ≤ y0_rev := by dsimp [k]; rw [Nat.mul_comm]; exact Nat.mul_div_le y0_rev s
              have hk_sub : y0_rev - k * s < mY - q₀ := by dsimp [k]; rw [Nat.mul_comm] at hdiv; omega
              exact hk_ex ⟨k, hk1, hk_le, hk_sub⟩
            have hx_max_lo : mY - q₀ ≤ x_max := by dsimp [s, dR_rev, delta_rev] at hmYq_le_s; omega
            have hx_max_sc : X ⟨x_max, hx_max⟩ = .star ∨ X ⟨x_max, hx_max⟩ = .col c := by
              rcases hw_max with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl h1
              · exact Or.inr h1
            by_cases hys_ge : mY ≤ y_max + s
            · refine r1_midX_deg0_isolated hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
                hx_max_lo hx_max_lt_dM hx_max hx_max_sc ?_
              intro d' hd'_neg hfc' ⟨hlo', hhi'⟩
              have hx_max_mid : x_max ≤ mX - 1 - (mY - q₀) := by omega
              have hd_eq := (r1_hits_midX_unique hinv.hd1 hXX hinv.hstarY hpX_rem_lt hgap_uniq).2 d' d
                hd'_neg hdL_neg hfc' hfc_d x_max y_max hx_max_lo hx_max_mid hlo' hhi'
                hy_max_gap.1 hy_max_gap.2 hlo_d hhi_d
              subst hd_eq
              dsimp [s, dR_rev, delta_rev] at hys_ge
              omega
            · let y'' : Nat := y_max + s
              have hy''_lt_mY : y'' < mY := by dsimp [y'']; omega
              have hy''_lt_q0 : y'' < q₀ := by
                refine Classical.byContradiction fun hge => hk_ex ⟨1, Nat.le_refl 1, ?_, ?_⟩
                · dsimp [y0_rev]; dsimp [y''] at hy''_lt_mY; omega
                · dsimp [y0_rev]; dsimp [y''] at hge; omega
              have hy''_lo : mY - q₀ ≤ y'' := by dsimp [y'']; omega
              have hy''_sc : Y ⟨y'', hy''_lt_mY⟩ = .star ∨ Y ⟨y'', hy''_lt_mY⟩ = .col c := by
                have he := hfc_d.2 x_max hx_max y'' hy''_lt_mY (by dsimp [y'', s, dR_rev, delta_rev]; omega)
                rw [← he]; exact hx_max_sc
              exact r1_gap_trio_isolated hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
                hdM_M hscM hgap_uniq hy''_lo hy''_lt_q0 hy''_lt_mY hy''_sc hdL_neg hfc_d
                (by dsimp [y'', s, dR_rev, delta_rev]; omega) (by dsimp [y'', s, dR_rev, delta_rev]; omega)
      · let s' : Nat := (d - delta).toNat - q₀
        have hs'_pos : 0 < s' := by dsimp [s']; omega
        have hs'_ge_dM : dM + 1 ≤ s' := by dsimp [s']; omega
        have hs'_lt : s' < mX - q₀ := by dsimp [s']; omega
        refine Or.inl ⟨s', hs'_pos, hs'_lt, fun i hi => ?_, x_max, by omega, ?_⟩
        · have hi_lt_d : i < dM + (mY - q₀) := by dsimp [s'] at hi; omega
          let j : Nat := ((i : Int) - delta).toNat
          have hj_lt : j < mY := by dsimp [j, s'] at hi ⊢; omega
          have h1 := hbc.1 i (by omega) j hj_lt (by dsimp [j]; omega)
          have h2 := hfc_d.2 (i + (d - delta).toNat) (by dsimp [s'] at hi; omega) j hj_lt
            (by dsimp [j]; omega)
          have hL : r1X' dM q₀ hdM_M hq0_le X ⟨i, by omega⟩ = X ⟨i, by omega⟩ := by
            dsimp [r1X']; split; rfl; omega
          have hR := r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (i + s') hi (by omega)
          have hidx : (⟨i + s' + q₀, by dsimp [s'] at hi; omega⟩ : Fin mX) = ⟨i + (d - delta).toNat, by omega⟩ :=
            Fin.ext (by dsimp [s']; omega)
          rw [hL, hR, hidx, h2]; exact h1
        · have hx_w_lt : x_max + s' < mX - q₀ := by dsimp [s']; omega
          have h2 := hfc_d.2 (x_max + s' + q₀) (by dsimp [s']; omega) y_max hy_max (by dsimp [s']; omega)
          have hL : r1X' dM q₀ hdM_M hq0_le X ⟨x_max, by omega⟩ = X ⟨x_max, hx_max⟩ := by
            dsimp [r1X']; split; rfl; omega
          have hR := r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (x_max + s') hx_w_lt (by omega)
          rw [hL, hR, h2]; exact hw_max

private theorem r1_blocksCross_pos_ge {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {delta : Int} (hdel_gt : (mX : Int) - mY < delta) (hdel_ge : (dM : Int) + q₀ ≤ delta)
    (hbc : BlocksCross X Y c delta) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  have hinvR := rectTwoSidedInv_reverse hinv
  have hXXR := starXXShift_reverse hXX
  have hSYR := r1_starYYShift_reverse hSY
  have hq0_minR : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
    hq0_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
  have hpX_bndR := r1_hpX_bnd_reverse hpX_bnd
  have hgap_uniqR := r1_hgap_uniq_reverse hgap_uniq
  have hscMR : StarCrossShift X.reverse Y.reverse ((mX - mY - dM : Nat) : Int) := by
    have h := starCrossShift_reverse hscM
    have heq : ((mX - mY - dM : Nat) : Int) = (mX : Int) - mY - dM := by omega
    rwa [heq]
  have hb2R := r1_blocksCross_neg_le hinvR hmy hc hXXR hSYR hq0_minR hpX_bndR hpX_rem_lt
    (dM := mX - mY - dM) (by omega) hq0_le hscMR hgap_uniqR
    (by omega) (by omega) (blocksCross_reverse hbc)
  have hb2 := blocks2_reverse hb2R
  rw [← r1X'_reverse dM q₀ hdM_M hq0_le hscM.1 hSY.2.2.1,
      ← r4Y'_reverse hq0_le hSY.2.2.1] at hb2
  have heq_X : (r1X' dM q₀ hdM_M hq0_le X).reverse.reverse = r1X' dM q₀ hdM_M hq0_le X :=
    PWord.reverse_reverse _
  have heq_Y : (r4Y' q₀ Y).reverse.reverse = r4Y' q₀ Y := PWord.reverse_reverse _
  rwa [heq_X, heq_Y] at hb2

/-! ### Level 3a-high: `Blocks1 X c s` with `mX - mY < s` and `q₀ ≤ s` -/

private theorem r1_blocks1_X_sub_q0 {mX mY q dM q₀ s : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c : Fin q}
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hfcM : FullMatchCross X Y (dM : Int)) (hq0_fm : FullMatch1 Y q₀)
    (hs_gt_q0 : q₀ < s) (_hs_lt : s < mX) (hs_lo : dM + q₀ ≤ s) (hs_hi : mX - s ≤ dM + (mY - q₀))
    (hbx : Blocks1 X c s) :
    Blocks1 (r1X' dM q₀ hdM_M hq0_le X) c (s - q₀) := by
  have hsq0_pos : 0 < s - q₀ := by omega
  refine ⟨by omega, by omega, fun i hi => ?_, ?_⟩
  · have hi_lt : i < dM + (mY - q₀) := by omega
    have h1 := hbx.2.2.1 i (by omega)
    have hL : r1X' dM q₀ hdM_M hq0_le X ⟨i, by omega⟩ = X ⟨i, by omega⟩ := by
      dsimp [r1X']; split; rfl; omega
    have hR := r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm (i + (s - q₀)) hi (by omega)
    have hidx : (⟨i + (s - q₀) + q₀, by omega⟩ : Fin mX) = ⟨i + s, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hL, hR, hidx]; exact h1
  · rcases hbx.2.2.2 with ⟨u, hu, huw⟩
    have hu_lt : u < dM + (mY - q₀) := by omega
    refine ⟨u, by omega, ?_⟩
    have hL : r1X' dM q₀ hdM_M hq0_le X ⟨u, by omega⟩ = X ⟨u, by omega⟩ := by
      dsimp [r1X']; split; rfl; omega
    have hR := r1_X_alt dM q₀ hdM_M hq0_le hfcM hq0_fm (u + (s - q₀)) (by omega) (by omega)
    have hidx : (⟨u + (s - q₀) + q₀, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hL, hR, hidx]; exact huw

private theorem r1_blocks1_X_straddle_lower {mX mY q dstar pX q₀ dM s : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hs_gt_q0 : q₀ < s) (_hs_lt : s < mX)
    (hfc_sub : FullMatchCross X Y ((dM : Int) - s))
    (hfc_add : FullMatchCross X Y ((dM : Int) + s))
    (hbx : Blocks1 X c s) :
    dM + q₀ ≤ s := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hdM_lt_s : dM < s := Classical.byContradiction fun hle => by
    have heq := r1_P1_unique_mid hinv.hd1 hXX hinv.hstarY hSY hpX_rem_lt hdM_M hscM hgap_uniq
      (d := (dM : Int) - s) (by omega) (by omega) hfc_sub
    omega
  have hmXM_lt_s : mX - mY - dM < s := Classical.byContradiction fun hle => by
    have heq := r1_P1_unique_mid hinv.hd1 hXX hinv.hstarY hSY hpX_rem_lt hdM_M hscM hgap_uniq
      (d := (dM : Int) + s) (by omega) (by omega) hfc_add
    omega
  refine Classical.byContradiction fun hlt => ?_
  rcases hbx.2.2.2 with ⟨u, hu, huw⟩
  have hus_ge : dM + mY ≤ u + s := Classical.byContradiction fun hlt' => by
    by_cases hudM : dM ≤ u
    · have he := hfc_add.2 (u + s) hu (u - dM) (by omega) (by omega)
      have heM := hscM.1.2 u (by omega) (u - dM) (by omega) (by omega)
      rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [he, ← heM, h1] at h2 <;> cases h2
    · have hudM' : dM ≤ u + s := by omega
      have he := hfc_sub.2 u (by omega) (u + s - dM) (by omega) (by omega)
      have heM := hscM.1.2 (u + s) hu (u + s - dM) (by omega) (by omega)
      rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [heM, ← he, h1] at h2 <;> cases h2
  have hu_lo : mY - q₀ ≤ u := by omega
  have hu_lt_dM : u < dM := Classical.byContradiction fun hudM => by
    have hudM_lt : u - dM < mY := by omega
    have he := hfc_add.2 (u + s) hu (u - dM) hudM_lt (by omega)
    have heM := hscM.1.2 u (by omega) (u - dM) hudM_lt (by omega)
    rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [he, ← heM, h1] at h2 <;> cases h2
  have hu_sc : X ⟨u, by omega⟩ = .star ∨ X ⟨u, by omega⟩ = .col c := by
    rcases huw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  refine r1_midX_deg0_isolated hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
    hu_lo hu_lt_dM (by omega) hu_sc ?_
  intro d' hd'_neg hfc' ⟨hlo', hhi'⟩
  have hpX_ge : 2 ≤ pX := by have := hXX.1; omega
  have hpX_le : pX ≤ mX := by have := hXX.2.1; omega
  have hne : d' ≠ (dM : Int) - s := by
    intro heq; subst heq; omega
  have hg1 : HitsGap mX mY pX d' := ⟨by omega, by omega⟩
  have hg2 : HitsGap mX mY pX ((dM : Int) - s) := ⟨by omega, by omega⟩
  have hsc1 := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc' hg1
  have hsc2 := fullMatchCross_hitsGap_is_star hXX hinv.hstarY hfc_sub hg2
  rcases Int.lt_trichotomy d' ((dM : Int) - s) with h1 | h2 | h3
  · exact hgap_uniq d' ((dM : Int) - s) h1 hsc1 hsc2 hg1 hg2 (Or.inl ⟨hd'_neg, by omega⟩)
  · exact hne h2
  · exact hgap_uniq ((dM : Int) - s) d' h3 hsc2 hsc1 hg2 hg1 (Or.inl ⟨by omega, hd'_neg⟩)

private theorem r1_blocks1_X_reduce_high {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {s : Nat} (hs_gt_M : (mX : Int) - mY < (s : Int)) (hs_ge_q0 : q₀ ≤ s)
    (hbx : Blocks1 X c s) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  have hmY_lt_mX : mY < mX := Classical.byContradiction fun hle => by
    have heq : mX = mY := by omega
    exact hscM.1.1 heq (by omega)
  have hbc_add_or : BlocksCross X Y c ((dM : Int) + s) ∨
      FullMatchCross X Y ((dM : Int) + s) := by
    by_cases h : BlocksCross X Y c ((dM : Int) + s)
    · exact Or.inl h
    · right
      refine ⟨fun heq _ => absurd heq (by omega), fun x hx y hy hrel => ?_⟩
      have hxs : x - s + s = x := by omega
      have h1 := hscM.1.2 (x - s) (by omega) y hy (by omega)
      have h2 := hbx.2.2.1 (x - s) (by omega)
      have hidx : (⟨x - s + s, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext hxs
      rw [hidx] at h2
      rcases h2.2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · exact heq.symm.trans h1
      · exfalso; apply h
        refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inr ⟨hcol, by rw [← h1]; exact hst⟩⟩
        have hM := hscM.1.2 (i - s) (by omega) j hj (by omega)
        have hbx1 := hbx.2.2.1 (i - s) (by omega)
        have hidx' : (⟨i - s + s, by omega⟩ : Fin mX) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        rw [hidx'] at hbx1; rw [← hM]; exact r1_bp_flip hbx1
      · exfalso; apply h
        refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inl ⟨hst, by rw [← h1]; exact hcol⟩⟩
        have hM := hscM.1.2 (i - s) (by omega) j hj (by omega)
        have hbx1 := hbx.2.2.1 (i - s) (by omega)
        have hidx' : (⟨i - s + s, by omega⟩ : Fin mX) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        rw [hidx'] at hbx1; rw [← hM]; exact r1_bp_flip hbx1
  have hbc_sub_or : BlocksCross X Y c ((dM : Int) - s) ∨
      FullMatchCross X Y ((dM : Int) - s) := by
    by_cases h : BlocksCross X Y c ((dM : Int) - s)
    · exact Or.inl h
    · right
      refine ⟨fun heq _ => absurd heq (by omega), fun x hx y hy hrel => ?_⟩
      have h1 := hscM.1.2 (x + s) (by omega) y hy (by omega)
      have h2 := hbx.2.2.1 x (by omega)
      rcases h2.2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · exact heq.trans h1
      · exfalso; apply h
        refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inl ⟨hst, by rw [← h1]; exact hcol⟩⟩
        have hM := hscM.1.2 (i + s) (by omega) j hj (by omega)
        have hbx1 := hbx.2.2.1 i (by omega)
        rw [← hM]; exact hbx1
      · exfalso; apply h
        refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inr ⟨hcol, by rw [← h1]; exact hst⟩⟩
        have hM := hscM.1.2 (i + s) (by omega) j hj (by omega)
        have hbx1 := hbx.2.2.1 i (by omega)
        rw [← hM]; exact hbx1
  rcases hbc_add_or with hbc_add | hfc_add
  · exact r1_blocksCross_pos_ge hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
      hscM hgap_uniq (by omega) (by omega) hbc_add
  · rcases hbc_sub_or with hbc_sub | hfc_sub
    · exact r1_blocksCross_neg_le hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
        hscM hgap_uniq (by omega) (by omega) hbc_sub
    · by_cases hseq : s = q₀
      · exfalso
        rcases hbx.2.2.2 with ⟨u, hu, huw⟩
        by_cases hudM : dM ≤ u
        · have he := hfc_add.2 (u + s) hu (u - dM) (by omega) (by omega)
          have heM := hscM.1.2 u (by omega) (u - dM) (by omega) (by omega)
          rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [he, ← heM, h1] at h2 <;> cases h2
        · have hudM' : dM ≤ u + s := by omega
          have he := hfc_sub.2 u (by omega) (u + s - dM) (by omega) (by omega)
          have heM := hscM.1.2 (u + s) hu (u + s - dM) (by omega) (by omega)
          rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [heM, ← he, h1] at h2 <;> cases h2
      · have hs_gt_q0 : q₀ < s := by omega
        have hs_lo := r1_blocks1_X_straddle_lower hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
          hdM_M hscM hgap_uniq hs_gt_q0 hbx.2.1 hfc_sub hfc_add hbx
        have hinvR := rectTwoSidedInv_reverse hinv
        have hXXR := starXXShift_reverse hXX
        have hSYR := r1_starYYShift_reverse hSY
        have hq0_minR : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
          hq0_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
        have hpX_bndR := r1_hpX_bnd_reverse hpX_bnd
        have hgap_uniqR := r1_hgap_uniq_reverse hgap_uniq
        have hscMR : StarCrossShift X.reverse Y.reverse ((mX - mY - dM : Nat) : Int) := by
          have h := starCrossShift_reverse hscM
          have heq : ((mX - mY - dM : Nat) : Int) = (mX : Int) - mY - dM := by omega
          rwa [heq]
        have hfc_subR : FullMatchCross X.reverse Y.reverse (((mX - mY - dM : Nat) : Int) - s) := by
          have h := fullMatchCross_reverseTm hfc_add
          have heq : ((mX - mY - dM : Nat) : Int) - s = (mX : Int) - mY - ((dM : Int) + s) := by omega
          rwa [heq]
        have hfc_addR : FullMatchCross X.reverse Y.reverse (((mX - mY - dM : Nat) : Int) + s) := by
          have h := fullMatchCross_reverseTm hfc_sub
          have heq : ((mX - mY - dM : Nat) : Int) + s = (mX : Int) - mY - ((dM : Int) - s) := by omega
          rwa [heq]
        have hs_loR := r1_blocks1_X_straddle_lower hinvR hc hXXR hSYR hq0_minR hpX_bndR hpX_rem_lt
          (by omega) hscMR hgap_uniqR hs_gt_q0 hbx.2.1 hfc_subR hfc_addR (blocks1_reverse hbx)
        exact Or.inl ⟨s - q₀, r1_blocks1_X_sub_q0 hdM_M hq0_le hscM.1 hq0_fm hs_gt_q0 hbx.2.1 hs_lo (by omega) hbx⟩

/-! ### Part 4: `Blocks2` Reduction — Level 1 (`Blocks1 Y`) -/

private theorem r1_blocks1_Y_reduce {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY) (hregB : mY - q₀ < q₀)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {s : Nat} (hby : Blocks1 Y c s) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  have hs0 : 0 < s := hby.1
  have hs_mY : s < mY := hby.2.1
  by_cases hq0_le_s : q₀ ≤ s
  · by_cases hs_eq : s = q₀
    · exfalso
      rcases hby.2.2.2 with ⟨j, hj, hw⟩
      have hfq := hq0_fm j (by omega)
      have hidx : (⟨j + q₀, by omega⟩ : Fin mY) = ⟨j + s, hj⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hfq
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← hfq, h1] at h2 <;> cases h2
    · refine Or.inr (Or.inl ⟨s - q₀, by omega, by omega, ?_, ?_⟩)
      · intro j hj
        have hY1 := hq0_fm (j + (s - q₀)) (by omega)
        have hidx1 : (⟨j + (s - q₀) + q₀, by omega⟩ : Fin mY) = ⟨j + s, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hY1
        have hbp := hby.2.2.1 j (by omega)
        dsimp [r4Y']
        rw [hY1]
        exact hbp
      · rcases hby.2.2.2 with ⟨j, hj, hw⟩
        refine ⟨j, by omega, ?_⟩
        have hY1 := hq0_fm (j + (s - q₀)) (by omega)
        have hidx1 : (⟨j + (s - q₀) + q₀, by omega⟩ : Fin mY) = ⟨j + s, hj⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1] at hY1
        dsimp [r4Y']
        rw [hY1]
        exact hw
  · have hs_lt_q0 : s < q₀ := by omega
    rcases hby.2.2.2 with ⟨u, hu, hwu⟩
    by_cases hu_LL : u + s < mY - q₀
    · refine Or.inr (Or.inl ⟨s, hs0, by omega, ?_, ?_⟩)
      · intro j hj
        dsimp [r4Y']
        exact hby.2.2.1 j (by omega)
      · refine ⟨u, hu_LL, ?_⟩
        dsimp [r4Y']
        exact hwu
    · by_cases hu_HH : q₀ ≤ u
      · refine Or.inr (Or.inl ⟨s, hs0, by omega, ?_, ?_⟩)
        · intro j hj
          have hY0 := hq0_fm j (by omega)
          have hY1 := hq0_fm (j + s) (by omega)
          have hbp := hby.2.2.1 (j + q₀) (by omega)
          have hidx : (⟨j + q₀ + s, by omega⟩ : Fin mY) = ⟨j + s + q₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hbp
          dsimp [r4Y']
          rw [hY0, hY1]
          exact hbp
        · refine ⟨u - q₀, by omega, ?_⟩
          have hY0 := hq0_fm (u - q₀) (by omega)
          have hY1 := hq0_fm (u - q₀ + s) (by omega)
          have hidx0 : (⟨u - q₀ + q₀, by omega⟩ : Fin mY) = ⟨u, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx1 : (⟨u - q₀ + s + q₀, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx0] at hY0
          rw [hidx1] at hY1
          dsimp [r4Y']
          rw [hY0, hY1]
          exact hwu
      · by_cases hu_L : u < mY - q₀
        · by_cases hv_H : q₀ ≤ u + s
          · refine Or.inr (Or.inl ⟨q₀ - s, by omega, by omega, ?_, ?_⟩)
            · intro j hj
              have hY0 := hq0_fm j (by omega)
              have hbp := hby.2.2.1 (j + (q₀ - s)) (by omega)
              have hidx : (⟨j + (q₀ - s) + s, by omega⟩ : Fin mY) = ⟨j + q₀, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hbp
              dsimp [r4Y']
              rw [hY0]
              exact r1_bp_flip hbp
            · refine ⟨u + s - q₀, by omega, ?_⟩
              have hY0 := hq0_fm (u + s - q₀) (by omega)
              have hidx0 : (⟨u + s - q₀ + q₀, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx1 : (⟨u + s - q₀ + (q₀ - s), by omega⟩ : Fin mY) = ⟨u, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx0] at hY0
              dsimp [r4Y']
              rw [hY0, hidx1]
              rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩
          · have hv_sc : Y ⟨u + s, hu⟩ = .star ∨ Y ⟨u + s, hu⟩ = .col c := by
              rcases hwu with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr h2
              · exact Or.inl h2
            obtain ⟨d_v, _, hfc_v, hd_v_lo, hd_v_hi, hd_v_LR⟩ :=
              r1_P4_GY_exit hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
                (g := u + s) (by omega) (by omega) hu hv_sc
            rcases hd_v_LR with ⟨_, hdL_le⟩ | ⟨_, hdR_ge⟩
            · refine Or.inr (Or.inr ⟨d_v + (s : Int), ?_, (((u + s : Nat) : Int) + d_v).toNat,
                  by omega, u, hu_L, by omega, ?_⟩)
              · intro i hi j hj hrel
                have hi_lt : i < dM + (mY - q₀) := by omega
                have hj_s : j + s < mY := by omega
                have hfc_i := hfc_v.2 i (by omega) (j + s) hj_s (by omega)
                have hbp := hby.2.2.1 j hj_s
                have heq : r1X' dM q₀ hdM_M hq0_le X ⟨i, hi⟩ = X ⟨i, by omega⟩ := by
                  dsimp [r1X']
                  split
                  · rfl
                  · omega
                rw [heq]
                dsimp [r4Y']
                rw [hfc_i]
                exact r1_bp_flip hbp
              · have heq : r1X' dM q₀ hdM_M hq0_le X ⟨(((u + s : Nat) : Int) + d_v).toNat, by omega⟩ =
                    X ⟨(((u + s : Nat) : Int) + d_v).toNat, by omega⟩ := by
                  dsimp [r1X']
                  split
                  · rfl
                  · omega
                have hfc_0 := hfc_v.2 ((((u + s : Nat) : Int) + d_v).toNat) (by omega) (u + s) hu
                  (by omega)
                rw [heq, hfc_0]
                dsimp [r4Y']
                rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
                · exact Or.inl ⟨h2, h1⟩
            · refine Or.inr (Or.inr ⟨d_v + (s : Int) - (q₀ : Int), ?_,
                  (((u + s : Nat) : Int) + d_v).toNat - q₀, by omega, u, hu_L, by omega, ?_⟩)
              · intro i hi j hj hrel
                have hi_dM : dM ≤ i := by omega
                have hj_s : j + s < mY := by omega
                have hfc_i := hfc_v.2 (i + q₀) (by omega) (j + s) hj_s (by omega)
                have hbp := hby.2.2.1 j hj_s
                rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm i hi hi_dM, hfc_i]
                dsimp [r4Y']
                exact r1_bp_flip hbp
              · have hi0_dM : dM ≤ (((u + s : Nat) : Int) + d_v).toNat - q₀ := by omega
                rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm _ (by omega) hi0_dM]
                have hidx0 : (⟨(((u + s : Nat) : Int) + d_v).toNat - q₀ + q₀, by omega⟩ : Fin mX) =
                    ⟨(((u + s : Nat) : Int) + d_v).toNat, by omega⟩ := Fin.ext (by dsimp; omega)
                have hfc_0 := hfc_v.2 ((((u + s : Nat) : Int) + d_v).toNat) (by omega) (u + s) hu
                  (by omega)
                rw [hidx0, hfc_0]
                dsimp [r4Y']
                rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
                · exact Or.inl ⟨h2, h1⟩
        · by_cases hv_H : q₀ ≤ u + s
          · have hu_sc : Y ⟨u, by omega⟩ = .star ∨ Y ⟨u, by omega⟩ = .col c := by
              rcases hwu with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl h1
              · exact Or.inr h1
            obtain ⟨d_u, _, hfc_u, hd_u_lo, hd_u_hi, hd_u_LR⟩ :=
              r1_P4_GY_exit hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
                (g := u) (by omega) (by omega) (by omega) hu_sc
            rcases hd_u_LR with ⟨_, hdL_le⟩ | ⟨_, hdR_ge⟩
            · refine Or.inr (Or.inr ⟨d_u + (q₀ : Int) - (s : Int), ?_,
                  ((u : Int) + d_u).toNat, by omega, u + s - q₀, by omega, by omega, ?_⟩)
              · intro i hi j hj hrel
                have hi_lt : i < dM + (mY - q₀) := by omega
                have hfc_i := hfc_u.2 i (by omega) (j + q₀ - s) (by omega) (by omega)
                have hY1 := hq0_fm j (by omega)
                have hbp := hby.2.2.1 (j + q₀ - s) (by omega)
                have hidx : (⟨j + q₀ - s + s, by omega⟩ : Fin mY) = ⟨j + q₀, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hbp
                have heq : r1X' dM q₀ hdM_M hq0_le X ⟨i, hi⟩ = X ⟨i, by omega⟩ := by
                  dsimp [r1X']
                  split
                  · rfl
                  · omega
                rw [heq, hfc_i]
                dsimp [r4Y']
                rw [hY1]
                exact hbp
              · have heq : r1X' dM q₀ hdM_M hq0_le X ⟨((u : Int) + d_u).toNat, by omega⟩ =
                    X ⟨((u : Int) + d_u).toNat, by omega⟩ := by
                  dsimp [r1X']
                  split
                  · rfl
                  · omega
                have hfc_0 := hfc_u.2 (((u : Int) + d_u).toNat) (by omega) u (by omega) (by omega)
                have hY1 := hq0_fm (u + s - q₀) (by omega)
                have hidx : (⟨u + s - q₀ + q₀, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hY1
                rw [heq, hfc_0]
                dsimp [r4Y']
                rw [hY1]
                exact hwu
            · refine Or.inr (Or.inr ⟨d_u - (s : Int), ?_,
                  ((u : Int) + d_u).toNat - q₀, by omega, u + s - q₀, by omega, by omega, ?_⟩)
              · intro i hi j hj hrel
                have hi_dM : dM ≤ i := by omega
                have hfc_i := hfc_u.2 (i + q₀) (by omega) (j + q₀ - s) (by omega) (by omega)
                have hY1 := hq0_fm j (by omega)
                have hbp := hby.2.2.1 (j + q₀ - s) (by omega)
                have hidx : (⟨j + q₀ - s + s, by omega⟩ : Fin mY) = ⟨j + q₀, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx] at hbp
                rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm i hi hi_dM, hfc_i]
                dsimp [r4Y']
                rw [hY1]
                exact hbp
              · have hi0_dM : dM ≤ ((u : Int) + d_u).toNat - q₀ := by omega
                rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm _ (by omega) hi0_dM]
                have hidx0 : (⟨((u : Int) + d_u).toNat - q₀ + q₀, by omega⟩ : Fin mX) =
                    ⟨((u : Int) + d_u).toNat, by omega⟩ := Fin.ext (by dsimp; omega)
                have hfc_0 := hfc_u.2 (((u : Int) + d_u).toNat) (by omega) u (by omega) (by omega)
                have hY1 := hq0_fm (u + s - q₀) (by omega)
                have hidx1 : (⟨u + s - q₀ + q₀, by omega⟩ : Fin mY) = ⟨u + s, hu⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx1] at hY1
                rw [hidx0, hfc_0]
                dsimp [r4Y']
                rw [hY1]
                exact hwu
          · have hu_sc : Y ⟨u, by omega⟩ = .star ∨ Y ⟨u, by omega⟩ = .col c := by
              rcases hwu with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl h1
              · exact Or.inr h1
            have hv_sc : Y ⟨u + s, hu⟩ = .star ∨ Y ⟨u + s, hu⟩ = .col c := by
              rcases hwu with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr h2
              · exact Or.inl h2
            obtain ⟨d_u, _, hfc_u, hd_u_lo, hd_u_hi, hd_u_LR⟩ :=
              r1_P4_GY_exit hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
                (g := u) (by omega) (by omega) (by omega) hu_sc
            obtain ⟨d_v, _, hfc_v, hd_v_lo, hd_v_hi, hd_v_LR⟩ :=
              r1_P4_GY_exit hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
                (g := u + s) (by omega) (by omega) hu hv_sc
            rcases hd_u_LR with ⟨hd_u_neg, hd_u_le⟩ | ⟨hd_u_gt, hd_u_ge⟩
            · rcases hd_v_LR with ⟨hd_v_neg, hd_v_le⟩ | ⟨hd_v_gt, hd_v_ge⟩
              · have hd_eq := (r1_hits_GY_unique hinv.hd1 hXX hinv.hstarY hpX_rem_lt hgap_uniq).1
                  d_u d_v hd_u_neg hd_v_neg hfc_u hfc_v u (u + s) (by omega) (by omega) hd_u_lo hd_u_hi
                  (by omega) (by omega) hd_v_lo hd_v_hi
                subst hd_eq
                refine r1_blocksCross_neg_le hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
                  hscM hgap_uniq (delta := d_u - (s : Int)) (by omega) (by omega) ⟨?_, ?_⟩
                · intro x hx y hy hrel
                  have hy_s_ge : s ≤ y := by omega
                  have hfc_x := hfc_u.2 x hx (y - s) (by omega) (by omega)
                  have hbp := hby.2.2.1 (y - s) (by omega)
                  have hidx : (⟨y - s + s, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx] at hbp
                  rw [hfc_x]
                  exact hbp
                · refine ⟨((u : Int) + d_u).toNat, by omega, u + s, hu, by omega, ?_⟩
                  have hfc_0 := hfc_u.2 (((u : Int) + d_u).toNat) (by omega) u (by omega) (by omega)
                  rw [hfc_0]
                  exact hwu
              · refine r1_blocks1_X_reduce_high hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
                  hdM_M hq0_le hscM hgap_uniq (s := (d_v - d_u + (s : Int)).toNat)
                  (by omega) (by omega) ⟨by omega, by omega, ?_, ?_⟩
                · intro j hj
                  have hy_lt : ((j : Int) - d_u).toNat + s < mY := by omega
                  have hfc_j := hfc_u.2 j (by omega) ((j : Int) - d_u).toNat (by omega) (by omega)
                  have hfc_k := hfc_v.2 (j + (d_v - d_u + (s : Int)).toNat) hj
                    (((j : Int) - d_u).toNat + s) hy_lt (by omega)
                  have hbp := hby.2.2.1 ((j : Int) - d_u).toNat hy_lt
                  rw [hfc_j, hfc_k]
                  exact hbp
                · refine ⟨((u : Int) + d_u).toNat, by omega, ?_⟩
                  have hfc_0 := hfc_u.2 (((u : Int) + d_u).toNat) (by omega) u (by omega) (by omega)
                  have hfc_1 := hfc_v.2 (((u : Int) + d_u).toNat + (d_v - d_u + (s : Int)).toNat)
                    (by omega) (u + s) hu (by omega)
                  rw [hfc_0, hfc_1]
                  exact hwu
            · rcases hd_v_LR with ⟨hd_v_neg, hd_v_le⟩ | ⟨hd_v_gt, hd_v_ge⟩
              · have hv_lt_gap : (u + s : Int) + d_v < mY - q₀ := Classical.byContradiction fun hge =>
                  r1_gap_trio_isolated hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hscM hgap_uniq
                    (g := u + s) (by omega) (by omega) hu hv_sc hd_v_neg hfc_v (by omega) hd_v_hi
                have hinvR := rectTwoSidedInv_reverse hinv
                have hXXR := starXXShift_reverse hXX
                have hSYR := r1_starYYShift_reverse hSY
                have hq0_minR : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
                  hq0_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
                have hpX_bndR := r1_hpX_bnd_reverse hpX_bnd
                have hgap_uniqR := r1_hgap_uniq_reverse hgap_uniq
                have hscMR : StarCrossShift X.reverse Y.reverse ((mX - mY - dM : Nat) : Int) := by
                  have h := starCrossShift_reverse hscM
                  have heq : ((mX - mY - dM : Nat) : Int) = (mX : Int) - mY - dM := by omega
                  rwa [heq]
                have huR_sc : Y.reverse ⟨mY - 1 - u, by omega⟩ = .star ∨
                    Y.reverse ⟨mY - 1 - u, by omega⟩ = .col c := by
                  dsimp [PWord.reverse]
                  have hidx : (⟨mY - 1 - (mY - 1 - u), by omega⟩ : Fin mY) = ⟨u, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx]; exact hu_sc
                have hfc_uR : FullMatchCross X.reverse Y.reverse ((mX : Int) - mY - d_u) :=
                  fullMatchCross_reverseTm hfc_u
                have hu_hi_gap : (mX : Int) - (mY - q₀) ≤ (u : Int) + d_u := Classical.byContradiction fun hlt =>
                  r1_gap_trio_isolated hinvR hmy hc hXXR hSYR hq0_minR hpX_bndR hpX_rem_lt
                    (by omega) hscMR hgap_uniqR (g := mY - 1 - u) (by omega) (by omega) (by omega) huR_sc
                    (dL := (mX : Int) - mY - d_u) (by omega) hfc_uR (by omega) (by omega)
                have hfm_lr := r1_lr_cross_makes_fm hmy hd_v_neg hd_u_gt hfc_v hfc_u
                have hlr_bnd := hpX_bnd (d_u - d_v).toNat (by omega) hfm_lr
                refine r1_blocks1_X_reduce_high hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
                  hdM_M hq0_le hscM hgap_uniq (s := (d_u - d_v - (s : Int)).toNat)
                  (by omega) (by omega) ⟨by omega, by omega, ?_, ?_⟩
                · intro j hj
                  have hj_v_lt : ((j : Int) - d_v).toNat < mY := by omega
                  have hj_u_ge : s ≤ ((j : Int) - d_v).toNat := by omega
                  have hfc_j := hfc_v.2 j (by omega) ((j : Int) - d_v).toNat hj_v_lt (by omega)
                  have hfc_k := hfc_u.2 (j + (d_u - d_v - (s : Int)).toNat) hj
                    (((j : Int) - d_v).toNat - s) (by omega) (by omega)
                  have hbp := hby.2.2.1 (((j : Int) - d_v).toNat - s) (by omega)
                  have hidx : (⟨((j : Int) - d_v).toNat - s + s, by omega⟩ : Fin mY) =
                      ⟨((j : Int) - d_v).toNat, hj_v_lt⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx] at hbp
                  rw [hfc_j, hfc_k]
                  exact r1_bp_flip hbp
                · refine ⟨(((u + s : Nat) : Int) + d_v).toNat, by omega, ?_⟩
                  have hfc_0 := hfc_v.2 (((u + s : Nat) : Int) + d_v).toNat (by omega) (u + s) hu (by omega)
                  have hfc_1 := hfc_u.2 ((((u + s : Nat) : Int) + d_v).toNat + (d_u - d_v - (s : Int)).toNat)
                    (by omega) u (by omega) (by omega)
                  rw [hfc_0, hfc_1]
                  rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inr ⟨h2, h1⟩
                  · exact Or.inl ⟨h2, h1⟩
              · have hd_eq := (r1_hits_GY_unique hinv.hd1 hXX hinv.hstarY hpX_rem_lt hgap_uniq).2
                  d_u d_v hd_u_gt hd_v_gt hfc_u hfc_v u (u + s) (by omega) (by omega) hd_u_lo hd_u_hi
                  (by omega) (by omega) hd_v_lo hd_v_hi
                subst hd_eq
                refine r1_blocksCross_pos_ge hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
                  hscM hgap_uniq (delta := d_u + (s : Int)) (by omega) (by omega) ⟨?_, ?_⟩
                · intro x hx y hy hrel
                  have hy_s_lt : y + s < mY := by omega
                  have hfc_x := hfc_u.2 x hx (y + s) hy_s_lt (by omega)
                  have hbp := hby.2.2.1 y hy_s_lt
                  rw [hfc_x]
                  exact r1_bp_flip hbp
                · refine ⟨(((u + s : Nat) : Int) + d_u).toNat, by omega, u, by omega, by omega, ?_⟩
                  have hfc_0 := hfc_u.2 ((((u + s : Nat) : Int) + d_u).toNat) (by omega) (u + s) hu
                    (by omega)
                  rw [hfc_0]
                  rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inr ⟨h2, h1⟩
                  · exact Or.inl ⟨h2, h1⟩

/-! ### Part 4: `Blocks2` Reduction — Level 2 (`BlocksCross`) -/

private theorem r1_blocksCross_mid_hi {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY) (hregB : mY - q₀ < q₀)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {delta : Int} (hdel_ge : (dM : Int) + q₀ ≤ delta) (hdel_le : delta ≤ (mX : Int) - mY)
    (hbc : BlocksCross X Y c delta) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  by_cases hex_lo : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
      (x : Int) - delta = y ∧
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ x < dM + mY
  · obtain ⟨x, hx, y, hy, hrel, hw, hx_lt⟩ := hex_lo
    let s : Nat := (delta - dM).toNat
    refine r1_blocks1_Y_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
      hregB hscM hgap_uniq (s := s) ⟨by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
    · intro j hj
      have hx' : j + s + dM < mX := by dsimp [s] at hj ⊢; omega
      have hbc_j := hbc.1 (j + s + dM) hx' j (by omega) (by dsimp [s]; omega)
      have hM := hscM.1.2 (j + s + dM) hx' (j + s) hj (by omega)
      rw [hM] at hbc_j
      exact r1_bp_flip hbc_j
    · refine ⟨y, by dsimp [s]; omega, ?_⟩
      have hM := hscM.1.2 x hx (y + s) (by dsimp [s]; omega) (by dsimp [s]; omega)
      rw [hM] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
  · by_cases hex_y_lo : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
        (x : Int) - delta = y ∧
        ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
         (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ y < mY - q₀
    · obtain ⟨x, hx, y, hy, hrel, hw, hy_lt⟩ := hex_y_lo
      have hx_ge : dM + mY ≤ x := Classical.byContradiction fun hlt =>
        hex_lo ⟨x, hx, y, hy, hrel, hw, by omega⟩
      refine Or.inr (Or.inr ⟨delta - (q₀ : Int), ?_, x - q₀, by omega, y, hy_lt, by omega, ?_⟩)
      · intro i hi j hj hrel'
        have hi_dM : dM ≤ i := by omega
        rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm i hi hi_dM]
        dsimp [r4Y']
        exact hbc.1 (i + q₀) (by omega) j (by omega) (by omega)
      · have hx0_dM : dM ≤ x - q₀ := by omega
        rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (x - q₀) (by omega) hx0_dM]
        have hidx : (⟨x - q₀ + q₀, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        dsimp [r4Y']
        exact hw
    · by_cases hex_y_hi : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
          (x : Int) - delta = y ∧
          ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
           (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ q₀ ≤ y
      · obtain ⟨x, hx, y, hy, hrel, hw, hy_ge⟩ := hex_y_hi
        have hx_ge : dM + mY ≤ x := Classical.byContradiction fun hlt =>
          hex_lo ⟨x, hx, y, hy, hrel, hw, by omega⟩
        refine Or.inr (Or.inr ⟨delta, ?_, x - q₀, by omega, y - q₀, by omega, by omega, ?_⟩)
        · intro i hi j hj hrel'
          have hi_dM : dM ≤ i := by omega
          rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm i hi hi_dM]
          have hY1 := hq0_fm j (by omega)
          dsimp [r4Y']
          rw [hY1]
          exact hbc.1 (i + q₀) (by omega) (j + q₀) (by omega) (by omega)
        · have hx0_dM : dM ≤ x - q₀ := by omega
          rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (x - q₀) (by omega) hx0_dM]
          have hidx0 : (⟨x - q₀ + q₀, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
          have hY1 := hq0_fm (y - q₀) (by omega)
          have hidx1 : (⟨y - q₀ + q₀, by omega⟩ : Fin mY) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1] at hY1
          rw [hidx0]
          dsimp [r4Y']
          rw [hY1]
          exact hw
      · rcases hbc.2 with ⟨x₀, hx₀, y₀, hy₀, hrel₀, hw₀⟩
        have hx0_ge : dM + mY ≤ x₀ := Classical.byContradiction fun hlt =>
          hex_lo ⟨x₀, hx₀, y₀, hy₀, hrel₀, hw₀, by omega⟩
        have hy0_lo : mY - q₀ ≤ y₀ := Classical.byContradiction fun hlt =>
          hex_y_lo ⟨x₀, hx₀, y₀, hy₀, hrel₀, hw₀, by omega⟩
        have hy0_hi : y₀ < q₀ := Classical.byContradiction fun hge =>
          hex_y_hi ⟨x₀, hx₀, y₀, hy₀, hrel₀, hw₀, by omega⟩
        have hex_edge : ∃ a : VSlot mX mY, FullMatchEdge X Y a (.inl ⟨x₀, hx₀⟩) := by
          rcases hw₀ with ⟨hx_st, _⟩ | ⟨hx_c, _⟩
          · obtain ⟨_, _, _, j_st, hj_st_bnd, hst_j⟩ := hSY
            have hsc := hinv.hsconn (.inr ⟨j_st, by omega⟩) (.inl ⟨x₀, hx₀⟩) hst_j hx_st
            cases hsc with
            | step _ hedge _ => exact ⟨_, hedge⟩
          · have hx0_col : pairAt X Y (.inl ⟨x₀, hx₀⟩) = .col c₀ ∨
                pairAt X Y (.inl ⟨x₀, hx₀⟩) = .col c₁ ∨
                pairAt X Y (.inl ⟨x₀, hx₀⟩) = .col c₂ ∨
                pairAt X Y (.inl ⟨x₀, hx₀⟩) = .col c₃ := by
              dsimp [pairAt]
              rcases hc with rfl | rfl | rfl | rfl <;> simp [hx_c]
            cases hinv.hreach (.inl ⟨x₀, hx₀⟩) hx0_col with
            | shell _ _ hle =>
              dsimp [vslotDist2, slotDist] at hle; omega
            | step a _ _ hedge _ => exact ⟨a, hedge⟩
        obtain ⟨a, hedge⟩ := hex_edge
        have hex_dR : ∃ dR : Int, (mX : Int) - mY < dR ∧ FullMatchCross X Y dR ∧
            0 ≤ (x₀ : Int) - dR ∧ (x₀ : Int) - dR < mY := by
          rcases hedge with ⟨i₁, i₂, p, hp0, hfm, hip, hpair⟩ |
              ⟨j₁, j₂, p, hp0, hfm, hjp, hpair⟩ | ⟨i, j, d, hfc, hrel, hpair⟩
          · exfalso
            have hpb := hpX_bnd p hp0 hfm
            rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              (have hi := congrArg Fin.val (Sum.inl.inj h2); have := i₂.isLt; dsimp at hi; omega)
          · exfalso
            rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · have hi_eq : i.val = x₀ := by
              rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
              · cases h2
              · exact (congrArg Fin.val (Sum.inl.inj h2)).symm
            have hj_lt := j.isLt
            rcases r1_cross_trichotomy hinv.hd1 hXX hinv.hstarY hSY hq0_min hpX_rem_lt
                hdM_M hscM hgap_uniq hfc with ⟨hd_neg, hd_le⟩ | rfl | ⟨hd_gt, _⟩
            · omega
            · omega
            · exact ⟨d, hd_gt, hfc, by omega, by omega⟩
        obtain ⟨dR, hdR_gt, hfcR, hlo_R, hhi_R⟩ := hex_dR
        let s : Nat := (dR - delta).toNat
        refine r1_blocks1_Y_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
          hregB hscM hgap_uniq (s := s) ⟨by dsimp [s]; omega, by dsimp [s]; omega, ?_, ?_⟩
        · intro j hj
          have hx' : (j : Int) + dR < mX := by dsimp [s] at hj ⊢; omega
          have hfc_j := hfcR.2 ((j : Int) + dR).toNat (by omega) j (by omega) (by omega)
          have hbc_j := hbc.1 ((j : Int) + dR).toNat (by omega) (j + s) hj (by dsimp [s]; omega)
          rw [hfc_j] at hbc_j
          exact hbc_j
        · refine ⟨((x₀ : Int) - dR).toNat, by dsimp [s]; omega, ?_⟩
          have hfc_0 := hfcR.2 x₀ hx₀ ((x₀ : Int) - dR).toNat (by omega) (by omega)
          have hidx : (⟨((x₀ : Int) - dR).toNat + s, by dsimp [s]; omega⟩ : Fin mY) =
              ⟨y₀, hy₀⟩ := Fin.ext (by dsimp [s]; omega)
          rw [hidx, ← hfc_0]
          exact hw₀

private theorem r1_blocksCross_reduce {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY) (hregB : mY - q₀ < q₀)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {delta : Int} (hbc : BlocksCross X Y c delta) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  by_cases h_eq : delta = (dM : Int)
  · exfalso
    subst h_eq
    rcases hbc.2 with ⟨x, hx, y, hy, hrel, hw⟩
    have hM := hscM.1.2 x hx y hy hrel
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← hM, h1] at h2 <;> cases h2
  · by_cases h_near_hi : (dM : Int) < delta ∧ delta < (dM : Int) + q₀
    · let s : Nat := (delta - dM).toNat
      have hs0 : 0 < s := by dsimp [s]; omega
      have hs_lt : s < q₀ := by dsimp [s]; omega
      have hex_w : ∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
          (x : Int) - delta = y ∧
          ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
           (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)) ∧ x < dM + mY := by
        refine Classical.byContradiction fun hno => ?_
        apply hq0_min s hs0 hs_lt
        intro j hj
        have hx' : j + s + dM < mX := by dsimp [s] at hj ⊢; omega
        have hM := hscM.1.2 (j + s + dM) hx' (j + s) hj (by omega)
        have hbc_j := hbc.1 (j + s + dM) hx' j (by omega) (by dsimp [s]; omega)
        rcases hbc_j.2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact (hM.symm.trans heq).symm
        · exfalso; apply hno
          exact ⟨j + s + dM, hx', j, by omega, by dsimp [s]; omega, Or.inl ⟨hst, hcol⟩, by omega⟩
        · exfalso; apply hno
          exact ⟨j + s + dM, hx', j, by omega, by dsimp [s]; omega, Or.inr ⟨hcol, hst⟩, by omega⟩
      obtain ⟨x, hx, y, hy, hrel, hw, hx_lt⟩ := hex_w
      refine r1_blocks1_Y_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
        hregB hscM hgap_uniq (s := s) ⟨hs0, by omega, ?_, ?_⟩
      · intro j hj
        have hx' : j + s + dM < mX := by dsimp [s] at hj ⊢; omega
        have hbc_j := hbc.1 (j + s + dM) hx' j (by omega) (by dsimp [s]; omega)
        have hM := hscM.1.2 (j + s + dM) hx' (j + s) hj (by omega)
        rw [hM] at hbc_j
        exact r1_bp_flip hbc_j
      · refine ⟨y, by dsimp [s]; omega, ?_⟩
        have hM := hscM.1.2 x hx (y + s) (by dsimp [s]; omega) (by dsimp [s]; omega)
        rw [hM] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
    · by_cases h_near_lo : (dM : Int) - q₀ < delta ∧ delta < (dM : Int)
      · let s : Nat := (dM - delta).toNat
        have hs0 : 0 < s := by dsimp [s]; omega
        have hs_lt : s < q₀ := by dsimp [s]; omega
        have hex_j0 : ∃ (j₀ : Nat) (hj₀ : j₀ + s < mY),
            (Y ⟨j₀, by omega⟩ = .star ∧ Y ⟨j₀ + s, hj₀⟩ = .col c) ∨
            (Y ⟨j₀, by omega⟩ = .col c ∧ Y ⟨j₀ + s, hj₀⟩ = .star) := by
          refine Classical.byContradiction fun hno => ?_
          apply hq0_min s hs0 hs_lt
          intro j hj
          have hx' : j + dM < mX := by omega
          have hM := hscM.1.2 (j + dM) hx' j (by omega) (by omega)
          have hbc_j := hbc.1 (j + dM) hx' (j + s) hj (by dsimp [s]; omega)
          rcases hbc_j.2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
          · exact hM.symm.trans heq
          · exfalso; apply hno; exact ⟨j, hj, Or.inl ⟨by rw [← hM]; exact hst, hcol⟩⟩
          · exfalso; apply hno; exact ⟨j, hj, Or.inr ⟨by rw [← hM]; exact hcol, hst⟩⟩
        obtain ⟨j₀, hj₀, hw₀⟩ := hex_j0
        refine r1_blocks1_Y_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
          hregB hscM hgap_uniq (s := s) ⟨hs0, by omega, ?_, ⟨j₀, hj₀, hw₀⟩⟩
        intro j hj
        have hx' : j + dM < mX := by omega
        have hM := hscM.1.2 (j + dM) hx' j (by omega) (by omega)
        have hbc_j := hbc.1 (j + dM) hx' (j + s) hj (by dsimp [s]; omega)
        rw [hM] at hbc_j
        exact hbc_j
      · by_cases h_hi_ge : (dM : Int) + q₀ ≤ delta
        · by_cases h_le_M : delta ≤ (mX : Int) - mY
          · exact r1_blocksCross_mid_hi hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
              hdM_M hq0_le hregB hscM hgap_uniq h_hi_ge h_le_M hbc
          · exact r1_blocksCross_pos_ge hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
              hdM_M hq0_le hscM hgap_uniq (by omega) h_hi_ge hbc
        · by_cases h_neg : delta < 0
          · exact r1_blocksCross_neg_le hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
              hdM_M hq0_le hscM hgap_uniq h_neg (by omega) hbc
          · have hinvR := rectTwoSidedInv_reverse hinv
            have hXXR := starXXShift_reverse hXX
            have hSYR := r1_starYYShift_reverse hSY
            have hq0_minR : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
              hq0_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
            have hpX_bndR := r1_hpX_bnd_reverse hpX_bnd
            have hgap_uniqR := r1_hgap_uniq_reverse hgap_uniq
            have hscMR : StarCrossShift X.reverse Y.reverse ((mX - mY - dM : Nat) : Int) := by
              have h := starCrossShift_reverse hscM
              have heq : ((mX - mY - dM : Nat) : Int) = (mX : Int) - mY - dM := by omega
              rwa [heq]
            have hb2R := r1_blocksCross_mid_hi hinvR hmy hc hXXR hSYR hq0_minR hpX_bndR hpX_rem_lt
              (by omega) hq0_le hregB hscMR hgap_uniqR
              (delta := (mX : Int) - mY - delta) (by omega) (by omega) (blocksCross_reverse hbc)
            have hb2 := blocks2_reverse hb2R
            rw [← r1X'_reverse dM q₀ hdM_M hq0_le hscM.1 hq0_fm,
                ← r4Y'_reverse hq0_le hq0_fm] at hb2
            have heq_X : (r1X' dM q₀ hdM_M hq0_le X).reverse.reverse = r1X' dM q₀ hdM_M hq0_le X :=
              PWord.reverse_reverse _
            have heq_Y : (r4Y' q₀ Y).reverse.reverse = r4Y' q₀ Y := PWord.reverse_reverse _
            rwa [heq_X, heq_Y] at hb2

/-! ### Part 4: `Blocks2` Reduction — Level 3 (`Blocks1 X`) and Level 4 (`Blocks2`) -/

private theorem r1_blocks1_X_reduce {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY) (hregB : mY - q₀ < q₀)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    {s : Nat} (hbx : Blocks1 X c s) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  have hrem := r3c2_rem_ge hinv.hmin hSY
  have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
  have hs0 : 0 < s := hbx.1
  by_cases hs_lt_q0 : s < q₀
  · have hex_j0 : ∃ (j₀ : Nat) (hj₀ : j₀ + s < mY),
        (Y ⟨j₀, by omega⟩ = .star ∧ Y ⟨j₀ + s, hj₀⟩ = .col c) ∨
        (Y ⟨j₀, by omega⟩ = .col c ∧ Y ⟨j₀ + s, hj₀⟩ = .star) := by
      refine Classical.byContradiction fun hno => ?_
      apply hq0_min s hs0 hs_lt_q0
      intro j hj
      have hM1 := hscM.1.2 (j + dM) (by omega) j (by omega) (by omega)
      have hM2 := hscM.1.2 (j + s + dM) (by omega) (j + s) hj (by omega)
      have hbp := hbx.2.2.1 (j + dM) (by omega)
      have hidx : (⟨j + dM + s, by omega⟩ : Fin mX) = ⟨j + s + dM, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hbp
      rcases hbp.2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
      · exact hM1.symm.trans (heq.trans hM2)
      · exfalso; apply hno; exact ⟨j, hj, Or.inl ⟨by rw [← hM1]; exact hst, by rw [← hM2]; exact hcol⟩⟩
      · exfalso; apply hno; exact ⟨j, hj, Or.inr ⟨by rw [← hM1]; exact hcol, by rw [← hM2]; exact hst⟩⟩
    obtain ⟨j₀, hj₀, hw₀⟩ := hex_j0
    refine r1_blocks1_Y_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt hdM_M hq0_le
      hregB hscM hgap_uniq (s := s) ⟨hs0, by omega, ?_, ⟨j₀, hj₀, hw₀⟩⟩
    intro j hj
    have hM1 := hscM.1.2 (j + dM) (by omega) j (by omega) (by omega)
    have hM2 := hscM.1.2 (j + s + dM) (by omega) (j + s) hj (by omega)
    have hbp := hbx.2.2.1 (j + dM) (by omega)
    have hidx : (⟨j + dM + s, by omega⟩ : Fin mX) = ⟨j + s + dM, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hbp
    rw [← hM1, ← hM2]
    exact hbp
  · have hbc_add_or : BlocksCross X Y c ((dM : Int) + s) ∨
        FullMatchCross X Y ((dM : Int) + s) := by
      by_cases h : BlocksCross X Y c ((dM : Int) + s)
      · exact Or.inl h
      · right
        refine ⟨fun heq _ => absurd heq (by have := hscM.1.1; omega), fun x hx y hy hrel => ?_⟩
        have hxs : x - s + s = x := by omega
        have h1 := hscM.1.2 (x - s) (by omega) y hy (by omega)
        have h2 := hbx.2.2.1 (x - s) (by omega)
        have hidx : (⟨x - s + s, by omega⟩ : Fin mX) = ⟨x, hx⟩ := Fin.ext hxs
        rw [hidx] at h2
        rcases h2.2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact heq.symm.trans h1
        · exfalso; apply h
          refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inr ⟨hcol, by rw [← h1]; exact hst⟩⟩
          have hM := hscM.1.2 (i - s) (by omega) j hj (by omega)
          have hbx1 := hbx.2.2.1 (i - s) (by omega)
          have hidx' : (⟨i - s + s, by omega⟩ : Fin mX) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
          rw [hidx'] at hbx1; rw [← hM]; exact r1_bp_flip hbx1
        · exfalso; apply h
          refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inl ⟨hst, by rw [← h1]; exact hcol⟩⟩
          have hM := hscM.1.2 (i - s) (by omega) j hj (by omega)
          have hbx1 := hbx.2.2.1 (i - s) (by omega)
          have hidx' : (⟨i - s + s, by omega⟩ : Fin mX) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
          rw [hidx'] at hbx1; rw [← hM]; exact r1_bp_flip hbx1
    have hbc_sub_or : BlocksCross X Y c ((dM : Int) - s) ∨
        FullMatchCross X Y ((dM : Int) - s) := by
      by_cases h : BlocksCross X Y c ((dM : Int) - s)
      · exact Or.inl h
      · right
        refine ⟨fun heq _ => absurd heq (by have := hscM.1.1; omega), fun x hx y hy hrel => ?_⟩
        have h1 := hscM.1.2 (x + s) (by omega) y hy (by omega)
        have h2 := hbx.2.2.1 x (by omega)
        rcases h2.2.2 with heq | ⟨hst, hcol⟩ | ⟨hcol, hst⟩
        · exact heq.trans h1
        · exfalso; apply h
          refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inl ⟨hst, by rw [← h1]; exact hcol⟩⟩
          have hM := hscM.1.2 (i + s) (by omega) j hj (by omega)
          have hbx1 := hbx.2.2.1 i (by omega)
          rw [← hM]; exact hbx1
        · exfalso; apply h
          refine ⟨fun i hi j hj hrel' => ?_, x, hx, y, hy, hrel, Or.inr ⟨hcol, by rw [← h1]; exact hst⟩⟩
          have hM := hscM.1.2 (i + s) (by omega) j hj (by omega)
          have hbx1 := hbx.2.2.1 i (by omega)
          rw [← hM]; exact hbx1
    rcases hbc_add_or with hbc_add | hfc_add
    · exact r1_blocksCross_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
        hdM_M hq0_le hregB hscM hgap_uniq hbc_add
    · rcases hbc_sub_or with hbc_sub | hfc_sub
      · exact r1_blocksCross_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
          hdM_M hq0_le hregB hscM hgap_uniq hbc_sub
      · by_cases hs_eq : s = q₀
        · rcases hbx.2.2.2 with ⟨u, hu, hw⟩
          have hus_disj : u + s < dM ∨ dM + mY ≤ u := by
            refine Classical.byContradiction fun hno => ?_
            by_cases hudM : dM ≤ u
            · by_cases huM : u < dM + mY
              · have he := hfc_add.2 (u + s) hu (u - dM) (by omega) (by omega)
                have heM := hscM.1.2 u (by omega) (u - dM) (by omega) (by omega)
                rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [he, ← heM, h1] at h2 <;> cases h2
              · omega
            · by_cases husM : dM ≤ u + s
              · have hus_lt : u + s < dM + mY := by omega
                have he := hfc_sub.2 u (by omega) (u + s - dM) (by omega) (by omega)
                have heM := hscM.1.2 (u + s) hu (u + s - dM) (by omega) (by omega)
                rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [heM, ← he, h1] at h2 <;> cases h2
              · omega
          have hq0_lt_X' : q₀ < mX - q₀ := by
            rcases hus_disj with h1 | h2 <;> omega
          refine Or.inl ⟨q₀, by omega, hq0_lt_X', ?_, ?_⟩
          · intro j hj
            by_cases hj_lo : j + q₀ < dM + (mY - q₀)
            · have hj_lt : j < dM + (mY - q₀) := by omega
              have heq1 : r1X' dM q₀ hdM_M hq0_le X ⟨j, by omega⟩ = X ⟨j, by omega⟩ := by
                dsimp [r1X']
                split
                · rfl
                · omega
              have heq2 : r1X' dM q₀ hdM_M hq0_le X ⟨j + q₀, hj⟩ = X ⟨j + q₀, by omega⟩ := by
                dsimp [r1X']
                split
                · rfl
                · omega
              have hbp := hbx.2.2.1 j (by omega)
              have hidx : (⟨j + s, by omega⟩ : Fin mX) = ⟨j + q₀, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at hbp
              rw [heq1, heq2]
              exact hbp
            · by_cases hj_ge : dM ≤ j
              · rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm j (by omega) hj_ge,
                    r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (j + q₀) hj (by omega)]
                have hbp := hbx.2.2.1 (j + q₀) (by omega)
                have hidx1 : (⟨j + q₀ + s, by omega⟩ : Fin mX) = ⟨j + q₀ + q₀, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx1] at hbp
                exact hbp
              · have hj_lt : j < dM + (mY - q₀) := by omega
                have heq1 : r1X' dM q₀ hdM_M hq0_le X ⟨j, by omega⟩ = X ⟨j, by omega⟩ := by
                  dsimp [r1X']
                  split
                  · rfl
                  · omega
                rw [heq1, r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (j + q₀) hj (by omega)]
                have hy_mid : j + q₀ - dM < mY := by omega
                have hsub := hfc_sub.2 j (by omega) (j + q₀ - dM) hy_mid (by omega)
                have hM := hscM.1.2 (j + q₀) (by omega) (j + q₀ - dM) hy_mid (by omega)
                have hX_eq : X ⟨j, by omega⟩ = X ⟨j + q₀, by omega⟩ := hsub.trans hM.symm
                have hbp := hbx.2.2.1 (j + q₀) (by omega)
                have hidx1 : (⟨j + q₀ + s, by omega⟩ : Fin mX) = ⟨j + q₀ + q₀, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx1] at hbp
                rw [hX_eq]
                exact hbp
          · rcases hus_disj with hu_lo | hu_hi
            · refine ⟨u, by omega, ?_⟩
              have heq1 : r1X' dM q₀ hdM_M hq0_le X ⟨u, by omega⟩ = X ⟨u, by omega⟩ := by
                dsimp [r1X']
                split
                · rfl
                · omega
              have heq2 : r1X' dM q₀ hdM_M hq0_le X ⟨u + q₀, by omega⟩ = X ⟨u + q₀, by omega⟩ := by
                dsimp [r1X']
                split
                · rfl
                · omega
              have hidx : (⟨u + q₀, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ := Fin.ext (by dsimp; omega)
              rw [heq1, heq2, hidx]
              exact hw
            · refine ⟨u - q₀, by omega, ?_⟩
              rw [r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (u - q₀) (by omega) (by omega),
                  r1_X_alt dM q₀ hdM_M hq0_le hscM.1 hq0_fm (u - q₀ + q₀) (by omega) (by omega)]
              have hidx0 : (⟨u - q₀ + q₀, by omega⟩ : Fin mX) = ⟨u, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx1 : (⟨u - q₀ + q₀ + q₀, by omega⟩ : Fin mX) = ⟨u + s, hu⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx0, hidx1]
              exact hw
        · have hs_gt_q0 : q₀ < s := by omega
          have hs_lo := r1_blocks1_X_straddle_lower hinv hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
            hdM_M hscM hgap_uniq hs_gt_q0 hbx.2.1 hfc_sub hfc_add hbx
          have hinvR := rectTwoSidedInv_reverse hinv
          have hXXR := starXXShift_reverse hXX
          have hSYR := r1_starYYShift_reverse hSY
          have hq0_minR : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y.reverse p := fun p hp0 hplt hfm =>
            hq0_min p hp0 hplt (PWord.reverse_reverse Y ▸ fullMatch1_reverse_tm hfm)
          have hpX_bndR := r1_hpX_bnd_reverse hpX_bnd
          have hgap_uniqR := r1_hgap_uniq_reverse hgap_uniq
          have hscMR : StarCrossShift X.reverse Y.reverse ((mX - mY - dM : Nat) : Int) := by
            have h := starCrossShift_reverse hscM
            have heq : ((mX - mY - dM : Nat) : Int) = (mX : Int) - mY - dM := by omega
            rwa [heq]
          have hfc_subR : FullMatchCross X.reverse Y.reverse (((mX - mY - dM : Nat) : Int) - s) := by
            have h := fullMatchCross_reverseTm hfc_add
            have heq : ((mX - mY - dM : Nat) : Int) - s = (mX : Int) - mY - ((dM : Int) + s) := by omega
            rwa [heq]
          have hfc_addR : FullMatchCross X.reverse Y.reverse (((mX - mY - dM : Nat) : Int) + s) := by
            have h := fullMatchCross_reverseTm hfc_sub
            have heq : ((mX - mY - dM : Nat) : Int) + s = (mX : Int) - mY - ((dM : Int) - s) := by omega
            rwa [heq]
          have hs_loR := r1_blocks1_X_straddle_lower hinvR hc hXXR hSYR hq0_minR hpX_bndR hpX_rem_lt
            (by omega) hscMR hgap_uniqR hs_gt_q0 hbx.2.1 hfc_subR hfc_addR (blocks1_reverse hbx)
          exact Or.inl ⟨s - q₀, r1_blocks1_X_sub_q0 hdM_M hq0_le hscM.1 hq0_fm hs_gt_q0 hbx.2.1 hs_lo (by omega) hbx⟩

private theorem r1_blocks2_reduce {mX mY q dstar pX q₀ dM : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ c : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃) (hmy : mY ≤ mX)
    (hc : c = c₀ ∨ c = c₁ ∨ c = c₂ ∨ c = c₃)
    (hXX : StarXXShift X dstar pX) (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_bnd : ∀ p : Nat, 0 < p → FullMatch1 X p → mX - (mY - q₀) < p)
    (hpX_rem_lt : mX - pX < mY - q₀)
    (hdM_M : dM + mY ≤ mX) (hq0_le : q₀ ≤ mY) (hregB : mY - q₀ < q₀)
    (hscM : StarCrossShift X Y (dM : Int))
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hb : Blocks2 X Y c) :
    Blocks2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) c := by
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact r1_blocks1_X_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
      hdM_M hq0_le hregB hscM hgap_uniq hbx
  · exact r1_blocks1_Y_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
      hdM_M hq0_le hregB hscM hgap_uniq hby
  · exact r1_blocksCross_reduce hinv hmy hc hXX hSY hq0_min hpX_bnd hpX_rem_lt
      hdM_M hq0_le hregB hscM hgap_uniq hbc

/-! ### Part 5: Public Contraction Theorem -/

theorem rect_r1_e1e2_contract {mX mY q dstar pX q₀ : Nat}
    {X : PWord mX q} {Y : PWord mY q} {c₀ c₁ c₂ c₃ : Fin q}
    (hinv : RectTwoSidedInv X Y dstar c₀ c₁ c₂ c₃)
    (hmy : mY ≤ mX)
    (hXX : StarXXShift X dstar pX)
    (hpX_min : ∀ p : Nat, 0 < p → p < pX → ¬ FullMatch1 X p)
    (hgap_uniq : ∀ d₁ d₂ : Int, d₁ < d₂ → StarCrossShift X Y d₁ → StarCrossShift X Y d₂ →
      HitsGap mX mY pX d₁ → HitsGap mX mY pX d₂ → ¬ SameRegion mX mY d₁ d₂)
    (hSY : StarYYShift Y dstar q₀)
    (hq0_min : ∀ p : Nat, 0 < p → p < q₀ → ¬ FullMatch1 Y p)
    (hpX_rem_lt : mX - pX < mY - q₀) :
    False ∨ ∃ (mX' mY' : Nat) (X' : PWord mX' q) (Y' : PWord mY' q),
      mX' + mY' < mX + mY ∧ RectTwoSidedInv X' Y' dstar c₀ c₁ c₂ c₃ := by
  by_cases hregA : q₀ ≤ mY - q₀
  · exact rect_r4Y_contract_empty_gap hinv hmy hSY hq0_min hregA
  · have hregB : mY - q₀ < q₀ := by omega
    have hpX_bnd := r1_hpX_bnd_of_min hXX hpX_min hpX_rem_lt
    by_cases hno_mid : ∀ d : Int, 0 ≤ d → d ≤ (mX : Int) - mY → ¬ StarCrossShift X Y d
    · exact rect_r4Y_contract_of_no_mid hinv hmy hSY hq0_min hno_mid hpX_bnd
        (r1_huniq_YX hmy hinv.hd1 hXX hSY hpX_rem_lt hno_mid hgap_uniq)
    · have hex_mid : ∃ d : Int, 0 ≤ d ∧ d ≤ (mX : Int) - mY ∧ StarCrossShift X Y d :=
        Classical.byContradiction fun hno =>
          hno_mid (fun d hd0 hdm hsc => hno ⟨d, hd0, hdm, hsc⟩)
      obtain ⟨d_int, hd0, hdm, hscM_int⟩ := hex_mid
      let dM : Nat := d_int.toNat
      have hdM_eq : (dM : Int) = d_int := by dsimp [dM]; omega
      have hdM_M : dM + mY ≤ mX := by omega
      have hscM : StarCrossShift X Y (dM : Int) := by rwa [hdM_eq]
      have hrem := r3c2_rem_ge hinv.hmin hSY
      have hq0_pos : 0 < q₀ := by omega
      have hq0_le : q₀ ≤ mY := by omega
      have hq0_fm : FullMatch1 Y q₀ := hSY.2.2.1
      have hmin' := r1_min_new hdM_M hq0_le hinv.hmin hSY hscM.1
      have hnq' := r1_hnq_new hdM_M hq0_le hinv.hnq
      have hstarY' : ∃ j : Fin (mY - q₀), r4Y' q₀ Y j = .star := by
        have hSY' := hSY
        rcases hSY' with ⟨_, _, _, j_st, hj_st_bnd, hst_j⟩
        exact ⟨⟨j_st, by omega⟩, hst_j⟩
      have hstarX' : ∃ i : Fin (mX - q₀), r1X' dM q₀ hdM_M hq0_le X i = .star := by
        rcases hstarY' with ⟨j, hj⟩
        have hlt : dM + j.val < dM + (mY - q₀) := by omega
        have heq1 : r1X' dM q₀ hdM_M hq0_le X ⟨dM + j.val, by omega⟩ =
            X ⟨dM + j.val, by omega⟩ := by
          dsimp [r1X']
          split
          · rfl
          · omega
        have heqM := hscM.1.2 (dM + j.val) (by omega) j.val (by omega) (by omega)
        refine ⟨⟨dM + j.val, by omega⟩, ?_⟩
        rw [heq1, heqM]
        exact hj
      have hreach' : ∀ u : VSlot (mX - q₀) (mY - q₀),
          (pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u = .col c₀ ∨
           pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u = .col c₁ ∨
           pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u = .col c₂ ∨
           pairAt (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) u = .col c₃) →
          SoftReach2 (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar u := by
        intro u hu
        cases u with
        | inl i =>
          have hi_lt := i.isLt
          by_cases hi1 : i.val < dM + (mY - q₀)
          · have ha : ¬ r1InGap mX mY dM q₀ (.inl ⟨i.val, by omega⟩) := by
              dsimp [r1InGap]; omega
            have hpi := r1_pi_inl_lt hdM_M hq0_le ⟨i.val, by omega⟩ ha hi1
            have hca : pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₀ ∨
                pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₁ ∨
                pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₂ ∨
                pairAt X Y (.inl ⟨i.val, by omega⟩) = .col c₃ := by
              rwa [← r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm _ ha, hpi]
            have hr := (r1_reach2_transfer hinv hmy hXX hSY hregB hq0_min hpX_bnd hpX_rem_lt
              hdM_M hq0_le hscM hgap_uniq (hinv.hreach _ hca)).1 ha
            rwa [hpi] at hr
          · have ha : ¬ r1InGap mX mY dM q₀ (.inl ⟨i.val + q₀, by omega⟩) := by
              dsimp [r1InGap]; omega
            have hpi := r1_pi_inl_ge hdM_M hq0_le ⟨i.val + q₀, by omega⟩ ha (by dsimp; omega)
            have hidx : (⟨i.val + q₀ - q₀, by omega⟩ : Fin (mX - q₀)) = i :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hpi
            have hca : pairAt X Y (.inl ⟨i.val + q₀, by omega⟩) = .col c₀ ∨
                pairAt X Y (.inl ⟨i.val + q₀, by omega⟩) = .col c₁ ∨
                pairAt X Y (.inl ⟨i.val + q₀, by omega⟩) = .col c₂ ∨
                pairAt X Y (.inl ⟨i.val + q₀, by omega⟩) = .col c₃ := by
              rwa [← r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm _ ha, hpi]
            have hr := (r1_reach2_transfer hinv hmy hXX hSY hregB hq0_min hpX_bnd hpX_rem_lt
              hdM_M hq0_le hscM hgap_uniq (hinv.hreach _ hca)).1 ha
            rwa [hpi] at hr
        | inr j =>
          have ha : ¬ r1InGap mX mY dM q₀ (.inr ⟨j.val, by omega⟩) := by
            dsimp [r1InGap]; omega
          have hpi := r1_pi_inr_lt hdM_M hq0_le ⟨j.val, by omega⟩ ha j.isLt
          have hca : pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₀ ∨
              pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₁ ∨
              pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₂ ∨
              pairAt X Y (.inr ⟨j.val, by omega⟩) = .col c₃ := by
            rwa [← r1_pi_pairAt hdM_M hq0_le hscM.1 hq0_fm _ ha, hpi]
          have hr := (r1_reach2_transfer hinv hmy hXX hSY hregB hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hscM hgap_uniq (hinv.hreach _ hca)).1 ha
          rwa [hpi] at hr
      have hsoft : SoftRectInv (r1X' dM q₀ hdM_M hq0_le X) (r4Y' q₀ Y) dstar c₀ c₁ c₂ c₃ :=
        { hd1 := hinv.hd1
          hmX := by omega
          hmY := hrem.1
          hmin := hmin'
          hnq := hnq'
          hstarX := hstarX'
          hstarY := hstarY'
          hsconn := r1_starConn_transfer hinv hmy hXX hSY hregB hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hscM hgap_uniq
          h01 := hinv.h01
          h02 := hinv.h02
          h03 := hinv.h03
          h12 := hinv.h12
          h13 := hinv.h13
          h23 := hinv.h23
          hreach := hreach'
          hb0 := r1_blocks2_reduce hinv hmy (Or.inl rfl) hXX hSY hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hregB hscM hgap_uniq hinv.hb0
          hb1 := r1_blocks2_reduce hinv hmy (Or.inr (Or.inl rfl)) hXX hSY hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hregB hscM hgap_uniq hinv.hb1
          hb2 := r1_blocks2_reduce hinv hmy (Or.inr (Or.inr (Or.inl rfl))) hXX hSY hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hregB hscM hgap_uniq hinv.hb2
          hb3 := r1_blocks2_reduce hinv hmy (Or.inr (Or.inr (Or.inr rfl))) hXX hSY hq0_min hpX_bnd hpX_rem_lt
            hdM_M hq0_le hregB hscM hgap_uniq hinv.hb3 }
      rcases softRectInv_to_inv_or_false hsoft with hfalse | hinv'
      · exact Or.inl hfalse
      · exact Or.inr ⟨mX - q₀, mY - q₀, r1X' dM q₀ hdM_M hq0_le X, r4Y' q₀ Y, by omega, hinv'⟩

end WordOverlapProofs.Pair
