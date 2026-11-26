/-
  Boundary distance, `minDist`-maximal vertex selection, reduction from
  subset-free `M2_strong` to `g2_three_degenerate`, and zero-distance /
  unbordered base theorems for `2`-word `G_2(M)`.

  Zero external dependencies (Lean 4 core only), zero `sorry`.
-/
import WordOverlapProofs.Pair.HypergraphDefs
import WordOverlapProofs.Pair.Regimes

namespace WordOverlapProofs.Pair

/-- Underlying index in `Fin m` for a slot in `(X, Y)`. -/
def slotIndex {m : Nat} : Slot m → Fin m
  | .inl i => i
  | .inr i => i

/-- Boundary distance of a slot in `Fin m ⊕ Fin m`. -/
def slotDist2 (m : Nat) (p : Slot m) : Nat :=
  min (slotIndex p).val (m - 1 - (slotIndex p).val)

/-- Total preorder comparing component minimum boundary distance: `minDist N ≤ minDist C`. -/
def minDistLeComp {m : Nat} (M : CorrMatrix m) (N C : Component M) : Prop :=
  ∀ p : Slot m, compOf M p = C → ∃ q : Slot m, compOf M q = N ∧ slotDist2 m q ≤ slotDist2 m p

theorem minDistLeComp_refl {m : Nat} {M : CorrMatrix m} (C : Component M) :
    minDistLeComp M C C :=
  fun p hp => ⟨p, hp, Nat.le_refl _⟩

theorem minDistLeComp_trans {m : Nat} {M : CorrMatrix m} {A B C : Component M}
    (h1 : minDistLeComp M A B) (h2 : minDistLeComp M B C) : minDistLeComp M A C := by
  intro p hp
  rcases h2 p hp with ⟨q, hq, hqp⟩
  rcases h1 q hq with ⟨r, hr, hrq⟩
  exact ⟨r, hr, Nat.le_trans hrq hqp⟩

theorem minDistLeComp_total {m : Nat} {M : CorrMatrix m} (A B : Component M) :
    minDistLeComp M A B ∨ minDistLeComp M B A := by
  by_cases h : minDistLeComp M A B
  · exact Or.inl h
  · right
    intro q hq
    apply Classical.byContradiction
    intro hno
    apply h
    intro p hp
    cases Nat.lt_or_ge (slotDist2 m q) (slotDist2 m p) with
    | inl hlt => exact ⟨q, hq, Nat.le_of_lt hlt⟩
    | inr hge => exact False.elim (hno ⟨p, hp, hge⟩)

/-- Every non-empty list `S : List (Component M)` contains an element maximizing `minDist`. -/
theorem exists_minDist_max_comp {m : Nat} {M : CorrMatrix m} :
    ∀ S : List (Component M), S ≠ [] → ∃ C ∈ S, ∀ N ∈ S, minDistLeComp M N C
  | [], hne => absurd rfl hne
  | [c], _ => ⟨c, List.mem_cons_self, fun N hN => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rw [hN]; exact minDistLeComp_refl c⟩
  | c :: d :: rest, _ => by
    rcases exists_minDist_max_comp (d :: rest) (by simp) with ⟨C', hC', hmax⟩
    rcases minDistLeComp_total C' c with hc | hC'max
    · refine ⟨c, List.mem_cons_self, fun N hN => ?_⟩
      rcases List.mem_cons.mp hN with hNc | hNr
      · rw [hNc]; exact minDistLeComp_refl c
      · exact minDistLeComp_trans (hmax N hNr) hc
    · refine ⟨C', List.mem_cons_of_mem c hC', fun N hN => ?_⟩
      rcases List.mem_cons.mp hN with hNc | hNr
      · rw [hNc]; exact hC'max
      · exact hmax N hNr

/-- Subset-free `M2_strong` immediately implies `3`-degeneracy of every induced subgraph `S`. -/
theorem g2_three_degenerate_of_m2_strong {m : Nat} {M : CorrMatrix m}
    (hm2 : ∀ C : Component M, ∃ N₁ N₂ N₃ : Component M,
      ∀ N : Component M, G2Edge M C N → minDistLeComp M N C → N = N₁ ∨ N = N₂ ∨ N = N₃)
    (S : List (Component M)) (hne : S ≠ []) :
    ∃ C ∈ S, ∃ N₁ N₂ N₃ : Component M,
      ∀ N ∈ S, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  rcases exists_minDist_max_comp S hne with ⟨C, hC, hmax⟩
  rcases hm2 C with ⟨N₁, N₂, N₃, hbound⟩
  exact ⟨C, hC, N₁, N₂, N₃, fun N hN hE => hbound N hE (hmax N hN)⟩

/-- Base Theorem 1 (`minDist = 0`): if component `C` contains a boundary slot (`slotDist2 = 0`),
    at most 3 other components `N ≠ C` can satisfy `minDist N ≤ minDist C` (by four-slot boundary pigeonhole). -/
theorem pair_g2_m2_strong_zero_dist {m : Nat} {M : CorrMatrix m} (hm : 0 < m)
    {C : Component M} (h0 : ∃ p₀ : Slot m, slotDist2 m p₀ = 0 ∧ compOf M p₀ = C) :
    ∃ N₁ N₂ N₃ : Component M, ∀ N : Component M, N ≠ C → minDistLeComp M N C →
      N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  let b₀ : Slot m := .inl ⟨0, hm⟩
  let b₁ : Slot m := .inl ⟨m - 1, by omega⟩
  let b₂ : Slot m := .inr ⟨0, hm⟩
  let b₃ : Slot m := .inr ⟨m - 1, by omega⟩
  have hb_of_sd0 : ∀ q : Slot m, slotDist2 m q = 0 →
      q = b₀ ∨ q = b₁ ∨ q = b₂ ∨ q = b₃ := by
    intro q hq
    have hidx : (slotIndex q).val = 0 ∨ (slotIndex q).val = m - 1 := by
      simp only [slotDist2] at hq
      omega
    cases q with
    | inl i =>
      rcases hidx with hi0 | him
      · exact Or.inl (congrArg Sum.inl (Fin.ext hi0))
      · exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext him)))
    | inr i =>
      rcases hidx with hi0 | him
      · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inr (Fin.ext hi0))))
      · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Fin.ext him))))
  rcases h0 with ⟨p₀, hp₀_sd, hp₀_C⟩
  have hmem4 : ∀ N : Component M, minDistLeComp M N C →
      N = compOf M b₀ ∨ N = compOf M b₁ ∨ N = compOf M b₂ ∨ N = compOf M b₃ := by
    intro N hmd
    rcases hmd p₀ hp₀_C with ⟨q, hq_N, hq_le⟩
    have hq_sd : slotDist2 m q = 0 := by omega
    rcases hb_of_sd0 q hq_sd with h | h | h | h <;> rw [← hq_N, h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hb_of_sd0 p₀ hp₀_sd with h | h | h | h
  · refine ⟨compOf M b₁, compOf M b₂, compOf M b₃, fun N hne hmd => ?_⟩
    rcases hmem4 N hmd with h0' | h1' | h2' | h3'
    · exact absurd (h0'.trans (congrArg (compOf M) h.symm |>.trans hp₀_C)) hne
    · exact Or.inl h1'
    · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr h3')
  · refine ⟨compOf M b₀, compOf M b₂, compOf M b₃, fun N hne hmd => ?_⟩
    rcases hmem4 N hmd with h0' | h1' | h2' | h3'
    · exact Or.inl h0'
    · exact absurd (h1'.trans (congrArg (compOf M) h.symm |>.trans hp₀_C)) hne
    · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr h3')
  · refine ⟨compOf M b₀, compOf M b₁, compOf M b₃, fun N hne hmd => ?_⟩
    rcases hmem4 N hmd with h0' | h1' | h2' | h3'
    · exact Or.inl h0'
    · exact Or.inr (Or.inl h1')
    · exact absurd (h2'.trans (congrArg (compOf M) h.symm |>.trans hp₀_C)) hne
    · exact Or.inr (Or.inr h3')
  · refine ⟨compOf M b₀, compOf M b₁, compOf M b₂, fun N hne hmd => ?_⟩
    rcases hmem4 N hmd with h0' | h1' | h2' | h3'
    · exact Or.inl h0'
    · exact Or.inr (Or.inl h1')
    · exact Or.inr (Or.inr h2')
    · exact absurd (h3'.trans (congrArg (compOf M) h.symm |>.trans hp₀_C)) hne

/-- Shift-bound lemma: any `G2Edge` witness shift `s` satisfies `s + d < m`
    whenever every slot in `C` has boundary distance at least `d`. -/
theorem g2Edge_shift_lt_sub_minDist {m d : Nat} {M : CorrMatrix m} {C : Component M}
    (hc_dist : ∀ p : Slot m, compOf M p = C → d ≤ slotDist2 m p)
    {E : Entry} {s : Fin m} {j : Nat} (hj : s.val + j < m)
    (hall : compOf M (alignedSlots E s j hj).1 = C ∨ compOf M (alignedSlots E s j hj).2 = C) :
    s.val + d < m := by
  rcases hall with h1 | h2
  · have hd := hc_dist _ h1
    have hidx : (slotIndex (alignedSlots E s j hj).1).val = s.val + j := by
      cases E <;> rfl
    simp only [slotDist2, hidx] at hd
    omega
  · have hd := hc_dist _ h2
    have hidx : (slotIndex (alignedSlots E s j hj).2).val = j := by
      cases E <;> rfl
    simp only [slotDist2, hidx] at hd
    omega

private theorem yx_zero_eq_false {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M) (hm : 0 < m) :
    M.yx ⟨0, hm⟩ = false := by
  have hswap : Realizable m q M.swapWords :=
    realizable_of_sameCorrClass hreal (Or.inr (Or.inr (Or.inl rfl)))
  exact xy_zero_eq_false hswap hm

/-- Base Theorem 2 (unbordered pair): if all positive shifts of `M` are `false`,
    then every component `C` has `G2`-degree at most 3 (its `G2`-neighbours can only
    be boundary slots). -/
theorem pair_g2_m2_strong_unbordered {m q : Nat} {M : CorrMatrix m}
    (hreal : Realizable m q M)
    (hunb : ∀ (E : Entry) (s : Fin m), 0 < s.val → M.get E s = false)
    (C : Component M) :
    ∃ N₁ N₂ N₃ : Component M, ∀ N : Component M, G2Edge M C N → N = N₁ ∨ N = N₂ ∨ N = N₃ := by
  cases m with
  | zero =>
    exfalso
    rcases Quotient.ind (motive := fun c => ∃ p : Slot 0, compOf M p = c)
        (fun p => ⟨p, rfl⟩) C with ⟨p, _⟩
    cases p with
    | inl i => exact Fin.elim0 i
    | inr i => exact Fin.elim0 i
  | succ m' =>
    let m := m' + 1
    have hm : 0 < m := Nat.zero_lt_succ m'
    have hstep_eq : ∀ {x y : Slot m}, OneBitStep M x y → x = y := by
      rintro x y ⟨E, s, j, hj, hbit, hpair⟩
      have hs0 : s.val = 0 := by
        apply Classical.byContradiction
        intro hs_ne
        have hfalse := hunb E s (Nat.pos_of_ne_zero hs_ne)
        rw [hfalse] at hbit
        exact Bool.noConfusion hbit
      have hs_fin : s = ⟨0, hm⟩ := Fin.ext hs0
      rw [hs_fin] at hbit
      have heq_al : (alignedSlots E s j hj).1 = (alignedSlots E s j hj).2 := by
        cases E with
        | XX => apply congrArg Sum.inl; apply Fin.ext; dsimp [alignedSlots]; omega
        | YY => apply congrArg Sum.inr; apply Fin.ext; dsimp [alignedSlots]; omega
        | XY =>
          change M.xy ⟨0, hm⟩ = true at hbit
          rw [xy_zero_eq_false hreal hm] at hbit
          exact Bool.noConfusion hbit
        | YX =>
          change M.yx ⟨0, hm⟩ = true at hbit
          rw [yx_zero_eq_false hreal hm] at hbit
          exact Bool.noConfusion hbit
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq_al
      · exact heq_al.symm
    have hsc_eq : ∀ {a b : Slot m}, SameComp M a b → a = b := by
      intro a b hs
      induction hs with
      | refl _ => rfl
      | step st _ ih => exact (hstep_eq st).trans ih
    have hcomp_eq : ∀ {a b : Slot m}, compOf M a = compOf M b → a = b :=
      fun hab => hsc_eq (Quotient.exact hab)
    by_cases hm2 : m < 2
    · let s0 : Fin m := ⟨0, hm⟩
      refine ⟨compOf M (.inl s0), compOf M (.inr s0), C, fun N _ => ?_⟩
      rcases Quotient.ind (motive := fun c => ∃ p : Slot m, compOf M p = c)
          (fun p => ⟨p, rfl⟩) N with ⟨p, hp⟩
      rw [← hp]
      cases p with
      | inl i => left; congr 1; apply congrArg Sum.inl; apply Fin.ext; omega
      | inr i => right; left; congr 1; apply congrArg Sum.inr; apply Fin.ext; omega
    · let b₀ : Slot m := .inl ⟨0, hm⟩
      let b₁ : Slot m := .inl ⟨m - 1, by omega⟩
      let b₂ : Slot m := .inr ⟨0, hm⟩
      let b₃ : Slot m := .inr ⟨m - 1, by omega⟩
      have al_idx1 : ∀ E s j (hj : s.val + j < m), (slotIndex (alignedSlots E s j hj).1).val = s.val + j := by
        intro E s j hj; cases E <;> rfl
      have al_idx2 : ∀ E s j (hj : s.val + j < m), (slotIndex (alignedSlots E s j hj).2).val = j := by
        intro E s j hj; cases E <;> rfl
      have h_all_bdr : ∀ A B : Component M, G2Edge M A B →
          (∃ p : Slot m, (p = b₀ ∨ p = b₁ ∨ p = b₂ ∨ p = b₃) ∧ compOf M p = B) := by
        intro A B ⟨hne, E, s, hzero, ⟨j₀, hj₀, hne₀⟩, hall⟩
        have hs_end : s.val = m - 1 := by
          by_cases hs0 : s.val = 0
          · exfalso
            have hE_cross : E = .XY ∨ E = .YX := by
              cases E with
              | XX =>
                exfalso; apply hne₀; congr 1; apply congrArg Sum.inl; apply Fin.ext; dsimp [alignedSlots]; omega
              | YY =>
                exfalso; apply hne₀; congr 1; apply congrArg Sum.inr; apply Fin.ext; dsimp [alignedSlots]; omega
              | XY => exact Or.inl rfl
              | YX => exact Or.inr rfl
            have hne_s0 : ∀ (j : Nat) (hj : s.val + j < m),
                compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 := by
              intro j hj heq
              have h := hcomp_eq heq
              rcases hE_cross with rfl | rfl <;> simp [alignedSlots] at h
            have hne_c0 := hne_s0 0 (by omega)
            have hne_c1 := hne_s0 1 (by omega)
            have hd1 : (alignedSlots E s 1 (by omega)).1 ≠ (alignedSlots E s 0 (by omega)).1 := by
              intro h
              have hv := congrArg (fun p => (slotIndex p).val) h
              rw [al_idx1, al_idx1] at hv; omega
            have hd2 : (alignedSlots E s 1 (by omega)).1 ≠ (alignedSlots E s 0 (by omega)).2 := by
              intro h
              have hv := congrArg (fun p => (slotIndex p).val) h
              rw [al_idx1, al_idx2] at hv; omega
            rcases hall 0 (by omega) with h | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩
            · exact absurd h hne_c0
            · rcases hall 1 (by omega) with h1 | ⟨h1a, _⟩ | ⟨h1a, _⟩
              · exact absurd h1 hne_c1
              · exact hd1 (hcomp_eq (h1a.trans h0a.symm))
              · exact hd2 (hcomp_eq (h1a.trans h0b.symm))
            · rcases hall 1 (by omega) with h1 | ⟨h1a, _⟩ | ⟨h1a, _⟩
              · exact absurd h1 hne_c1
              · exact hd2 (hcomp_eq (h1a.trans h0b.symm))
              · exact hd1 (hcomp_eq (h1a.trans h0a.symm))
          · by_cases hsm : s.val < m - 1
            · exfalso
              have hne_s_pos : ∀ (j : Nat) (hj : s.val + j < m),
                  compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 := by
                intro j hj heq
                have hv := congrArg (fun p => (slotIndex p).val) (hcomp_eq heq)
                rw [al_idx1, al_idx2] at hv; omega
              have hne_c0 := hne_s_pos 0 (by omega)
              have hne_c1 := hne_s_pos 1 (by omega)
              have hd1 : (alignedSlots E s 1 (by omega)).1 ≠ (alignedSlots E s 0 (by omega)).1 := by
                intro h
                have hv := congrArg (fun p => (slotIndex p).val) h
                rw [al_idx1, al_idx1] at hv; omega
              have hd2 : (alignedSlots E s 1 (by omega)).1 ≠ (alignedSlots E s 0 (by omega)).2 := by
                intro h
                have hv := congrArg (fun p => (slotIndex p).val) h
                rw [al_idx1, al_idx2] at hv; omega
              rcases hall 0 (by omega) with h | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩
              · exact absurd h hne_c0
              · rcases hall 1 (by omega) with h1 | ⟨h1a, _⟩ | ⟨h1a, _⟩
                · exact absurd h1 hne_c1
                · exact hd1 (hcomp_eq (h1a.trans h0a.symm))
                · exact hd2 (hcomp_eq (h1a.trans h0b.symm))
              · rcases hall 1 (by omega) with h1 | ⟨h1a, _⟩ | ⟨h1a, _⟩
                · exact absurd h1 hne_c1
                · exact hd2 (hcomp_eq (h1a.trans h0b.symm))
                · exact hd1 (hcomp_eq (h1a.trans h0a.symm))
            · omega
        have hj0_zero : j₀ = 0 := by omega
        subst hj0_zero
        have hb_p1 : (alignedSlots E s 0 hj₀).1 = b₀ ∨ (alignedSlots E s 0 hj₀).1 = b₁ ∨
            (alignedSlots E s 0 hj₀).1 = b₂ ∨ (alignedSlots E s 0 hj₀).1 = b₃ := by
          cases E with
          | XX | XY => right; left; apply congrArg Sum.inl; apply Fin.ext; dsimp [alignedSlots, b₁]; omega
          | YX | YY => right; right; right; apply congrArg Sum.inr; apply Fin.ext; dsimp [alignedSlots, b₃]; omega
        have hb_p2 : (alignedSlots E s 0 hj₀).2 = b₀ ∨ (alignedSlots E s 0 hj₀).2 = b₁ ∨
            (alignedSlots E s 0 hj₀).2 = b₂ ∨ (alignedSlots E s 0 hj₀).2 = b₃ := by
          cases E with
          | XX | YX => left; apply congrArg Sum.inl; apply Fin.ext; rfl
          | XY | YY => right; right; left; apply congrArg Sum.inr; apply Fin.ext; rfl
        rcases hall 0 hj₀ with heq | ⟨_, hb⟩ | ⟨hb, _⟩
        · exact absurd heq hne₀
        · exact ⟨_, hb_p2, hb⟩
        · exact ⟨_, hb_p1, hb⟩
      by_cases hexC : ∃ N₀ : Component M, G2Edge M C N₀
      · rcases hexC with ⟨N₀, hCN₀⟩
        rcases h_all_bdr N₀ C (g2Edge_symm hCN₀) with ⟨pC, hpC_bdr, hpC_eq⟩
        have hN_bdr : ∀ N : Component M, G2Edge M C N →
            N = compOf M b₀ ∨ N = compOf M b₁ ∨ N = compOf M b₂ ∨ N = compOf M b₃ := by
          intro N hCN
          rcases h_all_bdr C N hCN with ⟨pN, hpN_bdr, hpN_eq⟩
          rcases hpN_bdr with h | h | h | h <;> rw [← hpN_eq, h]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hpC_bdr with h | h | h | h
        · refine ⟨compOf M b₁, compOf M b₂, compOf M b₃, fun N hCN => ?_⟩
          rcases hN_bdr N hCN with h0 | h1 | h2 | h3
          · exact absurd (h0.trans (congrArg (compOf M) h.symm |>.trans hpC_eq)) hCN.1.symm
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · refine ⟨compOf M b₀, compOf M b₂, compOf M b₃, fun N hCN => ?_⟩
          rcases hN_bdr N hCN with h0 | h1 | h2 | h3
          · exact Or.inl h0
          · exact absurd (h1.trans (congrArg (compOf M) h.symm |>.trans hpC_eq)) hCN.1.symm
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · refine ⟨compOf M b₀, compOf M b₁, compOf M b₃, fun N hCN => ?_⟩
          rcases hN_bdr N hCN with h0 | h1 | h2 | h3
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact absurd (h2.trans (congrArg (compOf M) h.symm |>.trans hpC_eq)) hCN.1.symm
          · exact Or.inr (Or.inr h3)
        · refine ⟨compOf M b₀, compOf M b₁, compOf M b₂, fun N hCN => ?_⟩
          rcases hN_bdr N hCN with h0 | h1 | h2 | h3
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact absurd (h3.trans (congrArg (compOf M) h.symm |>.trans hpC_eq)) hCN.1.symm
      · exact ⟨C, C, C, fun N hCN => absurd ⟨N, hCN⟩ hexC⟩

/-- Interior shell localization for `2`-word `G_2(M)`: if every slot in `C` and `N`
    has boundary distance at least `1`, any `G2Edge` witness shift `(E, s)` matches
    on both boundary offsets (`j = 0` and `j = m - 1 - s`) and keeps all mismatches
    strictly in the interior `1 ≤ j` and `s + j + 1 < m`. -/
theorem g2Edge_interior_mismatch_of_pos_minDist {m : Nat} {M : CorrMatrix m} {C N : Component M}
    (hc : ∀ p : Slot m, compOf M p = C → 1 ≤ slotDist2 m p)
    (hn : ∀ p : Slot m, compOf M p = N → 1 ≤ slotDist2 m p)
    {E : Entry} {s : Fin m}
    (hall : ∀ (j : Nat) (hj : s.val + j < m),
      let pair := alignedSlots E s j hj
      compOf M pair.1 = compOf M pair.2 ∨
      (compOf M pair.1 = C ∧ compOf M pair.2 = N) ∨
      (compOf M pair.1 = N ∧ compOf M pair.2 = C)) :
    (∀ (j : Nat) (hj : s.val + j < m),
      compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
      1 ≤ j ∧ s.val + j + 1 < m) ∧
    compOf M (alignedSlots E s 0 s.isLt).1 = compOf M (alignedSlots E s 0 s.isLt).2 ∧
    compOf M (alignedSlots E s (m - 1 - s.val) (by omega)).1 =
      compOf M (alignedSlots E s (m - 1 - s.val) (by omega)).2 := by
  have hint : ∀ (j : Nat) (hj : s.val + j < m),
      compOf M (alignedSlots E s j hj).1 ≠ compOf M (alignedSlots E s j hj).2 →
      1 ≤ j ∧ s.val + j + 1 < m := by
    intro j hj hne
    have hidx1 : (slotIndex (alignedSlots E s j hj).1).val = s.val + j := by cases E <;> rfl
    have hidx2 : (slotIndex (alignedSlots E s j hj).2).val = j := by cases E <;> rfl
    rcases hall j hj with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd heq hne
    · have d1 := hc _ h1
      have d2 := hn _ h2
      simp only [slotDist2, hidx1, hidx2] at d1 d2
      omega
    · have d1 := hn _ h1
      have d2 := hc _ h2
      simp only [slotDist2, hidx1, hidx2] at d1 d2
      omega
  refine ⟨hint, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hne
    have := (hint 0 s.isLt hne).1
    omega
  · apply Classical.byContradiction
    intro hne
    have := (hint (m - 1 - s.val) (by omega) hne).2
    omega

end WordOverlapProofs.Pair
