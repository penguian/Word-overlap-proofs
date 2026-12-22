/-
  Purpose:
    Universal one-colour blocking transfer across word pairs sharing matching
    prefix and suffix windows, plus single-word self-blocking projection helpers.

  Main exports:
    - `leftSpan`, `rightSpan`
    - `universal_blocks_transfer`
    - `blocks_diag_to_selfBlocks`, `selfBlocks_prefix_transfer`

  Key idea:
    Follow a `ShellReach2` path from a colour occurrence to the boundary shell
    to extract a blocking window anchored near one end, then copy it across
    matching prefix/suffix windows.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Pair.ShellClosure

namespace WordOverlapProofs.Pair

/-! ### Left/Right Window Shifts -/

/-- Distance from a pair position to the left end of its own word. -/
def leftSpan (mX mY : Nat) : PairPos mX mY → Nat
  | .inl i => i.val
  | .inr j => j.val

/-- Distance from a pair position to the right end of its own word. -/
def rightSpan (mX mY : Nat) : PairPos mX mY → Nat
  | .inl i => mX - 1 - i.val
  | .inr j => mY - 1 - j.val

private theorem leftLen_rev {mX mY : Nat} (u : PairPos mX mY) :
    leftSpan mX mY u.rev = rightSpan mX mY u := by
  cases u <;> rfl

private theorem rightLen_rev {mX mY : Nat} (u : PairPos mX mY) :
    rightSpan mX mY u.rev = leftSpan mX mY u := by
  cases u <;> (dsimp [PairPos.rev, leftSpan, rightSpan]; omega)

private theorem leftLen_swap {mX mY : Nat} (u : PairPos mX mY) :
    leftSpan mY mX u.swap = leftSpan mX mY u := by
  cases u <;> rfl

private theorem rightLen_swap {mX mY : Nat} (u : PairPos mX mY) :
    rightSpan mY mX u.swap = rightSpan mX mY u := by
  cases u <;> rfl

private def shiftLeft {mX mY : Nat} (u : PairPos mX mY) (k : Nat) (hk : k ≤ leftSpan mX mY u) :
    PairPos mX mY :=
  match u with
  | .inl i => .inl ⟨i.val - k, by dsimp [leftSpan] at hk; omega⟩
  | .inr j => .inr ⟨j.val - k, by dsimp [leftSpan] at hk; omega⟩

private def shiftRight {mX mY : Nat} (u : PairPos mX mY) (k : Nat) (hk : k ≤ rightSpan mX mY u) :
    PairPos mX mY :=
  (shiftLeft u.rev k (by rw [leftLen_rev]; exact hk)).rev

private theorem pairAt_shiftRight_eq {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q)
    (u : PairPos mX mY) (k : Nat) (hk : k ≤ rightSpan mX mY u) :
    pairAt X Y (shiftRight u k hk) =
      pairAt X.reverse Y.reverse (shiftLeft u.rev k (by rw [leftLen_rev]; exact hk)) := by
  dsimp [shiftRight]
  rw [← pairAt_rev X.reverse Y.reverse]
  simp only [MaskedWord.reverse_reverse]

private theorem shiftRight_eq_add {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q)
    (u : PairPos mX mY) (k : Nat) (hk : k ≤ rightSpan mX mY u) :
    pairAt X Y (shiftRight u k hk) = match u with
      | .inl i => X ⟨i.val + k, by dsimp [rightSpan] at hk; omega⟩
      | .inr j => Y ⟨j.val + k, by dsimp [rightSpan] at hk; omega⟩ := by
  cases u with
  | inl i =>
    change X ⟨mX - 1 - (mX - 1 - i.val - k), _⟩ = X ⟨i.val + k, _⟩
    exact congrArg X (Fin.ext (by dsimp [rightSpan] at hk ⊢; omega))
  | inr j =>
    change Y ⟨mY - 1 - (mY - 1 - j.val - k), _⟩ = Y ⟨j.val + k, _⟩
    exact congrArg Y (Fin.ext (by dsimp [rightSpan] at hk ⊢; omega))

private def R1BP {q : Nat} (a b : MaskedSym q) (c : Fin q) : Prop :=
  a = b ∨ (a = .target ∧ b = .col c) ∨ (a = .col c ∧ b = .target)

private theorem r1BP_symm {q : Nat} {a b : MaskedSym q} {c : Fin q} (h : R1BP a b c) : R1BP b a c :=
  h.elim (fun e => Or.inl e.symm)
    (fun h12 => h12.elim (fun ⟨x, y⟩ => Or.inr (Or.inr ⟨y, x⟩))
                          (fun ⟨x, y⟩ => Or.inr (Or.inl ⟨y, x⟩)))

private theorem overlapEdge_shiftLeft {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (he : OverlapEdge X Y u v) {k : Nat}
    (hu : k ≤ leftSpan mX mY u) (hv : k ≤ leftSpan mX mY v) :
    pairAt X Y (shiftLeft u k hu) = pairAt X Y (shiftLeft v k hv) := by
  rcases he with ⟨i₁, i₂, p, _, hfm, hi, hpair⟩ |
      ⟨j₁, j₂, p, _, hfm, hj, hpair⟩ |
      ⟨i, j, d, hfc, hrel, hpair⟩
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
      dsimp [shiftLeft, pairAt, leftSpan] at hu hv ⊢
      have h := hfm (i₁.val - k) (by omega)
      rw [(Fin.ext (by dsimp; omega) : (⟨i₁.val - k + p, by omega⟩ : Fin mX) = ⟨i₂.val - k, by omega⟩)] at h
      first | exact h | exact h.symm }
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
      dsimp [shiftLeft, pairAt, leftSpan] at hu hv ⊢
      have h := hfm (j₁.val - k) (by omega)
      rw [(Fin.ext (by dsimp; omega) : (⟨j₁.val - k + p, by omega⟩ : Fin mY) = ⟨j₂.val - k, by omega⟩)] at h
      first | exact h | exact h.symm }
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
      dsimp [shiftLeft, pairAt, leftSpan] at hu hv ⊢
      first
      | exact hfc.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)
      | exact (hfc.2 (i.val - k) (by omega) (j.val - k) (by omega) (by omega)).symm }

private theorem targetConn_shiftLeft {mX mY q L_S : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hminL : ∀ w : PairPos mX mY, pairAt X Y w = .target → L_S ≤ leftSpan mX mY w)
    {u v : PairPos mX mY} (hsc : TargetConn X Y u v) {k : Nat} (hk : k ≤ L_S)
    (hu : k ≤ leftSpan mX mY u) (hv : k ≤ leftSpan mX mY v) :
    pairAt X Y (shiftLeft u k hu) = pairAt X Y (shiftLeft v k hv) := by
  induction hsc with
  | refl _ => rfl
  | @step b c hcb he _ ih =>
    have hb : k ≤ leftSpan mX mY b := Nat.le_trans hk (hminL b hcb.dst_target)
    exact (ih hb).trans (overlapEdge_shiftLeft he hb hv)

private theorem overlapEdge_shiftRight {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (he : OverlapEdge X Y u v) {k : Nat}
    (hu : k ≤ rightSpan mX mY u) (hv : k ≤ rightSpan mX mY v) :
    pairAt X Y (shiftRight u k hu) = pairAt X Y (shiftRight v k hv) := by
  rw [pairAt_shiftRight_eq, pairAt_shiftRight_eq]
  exact overlapEdge_shiftLeft he.rev (by rw [leftLen_rev]; exact hu) (by rw [leftLen_rev]; exact hv)

private theorem targetConn_shiftRight {mX mY q R_S : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hminR : ∀ w : PairPos mX mY, pairAt X Y w = .target → R_S ≤ rightSpan mX mY w)
    {u v : PairPos mX mY} (hsc : TargetConn X Y u v) {k : Nat} (hk : k ≤ R_S)
    (hu : k ≤ rightSpan mX mY u) (hv : k ≤ rightSpan mX mY v) :
    pairAt X Y (shiftRight u k hu) = pairAt X Y (shiftRight v k hv) := by
  rw [pairAt_shiftRight_eq, pairAt_shiftRight_eq]
  exact targetConn_shiftLeft
    (fun w hw => by
      have := hminR w.rev (by rw [← pairAt_rev X Y w.rev, w.rev_invol]; exact hw)
      rwa [← leftLen_rev, w.rev_invol] at this)
    hsc.rev hk (by rw [leftLen_rev]; exact hu) (by rw [leftLen_rev]; exact hv)

/-! ### `WinLR` Propagation to Boundary -/

private def WinLR {mX mY q L_S R_S : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q)
    (s_L s_R : PairPos mX mY) (hsL : L_S ≤ leftSpan mX mY s_L) (hsR : R_S ≤ rightSpan mX mY s_R)
    (c : Fin q) (u : PairPos mX mY) : Prop :=
  pairAt X Y u = .col c ∧
  (∀ (k : Nat) (hkL : k ≤ L_S) (hku : k ≤ leftSpan mX mY u),
    R1BP (pairAt X Y (shiftLeft s_L k (Nat.le_trans hkL hsL)))
         (pairAt X Y (shiftLeft u k hku)) c) ∧
  (∀ (k : Nat) (hkR : k ≤ R_S) (hku : k ≤ rightSpan mX mY u),
    R1BP (pairAt X Y (shiftRight s_R k (Nat.le_trans hkR hsR)))
         (pairAt X Y (shiftRight u k hku)) c)

private theorem blocks_exists_winLR {mX mY q L_S R_S : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {s_L s_R : PairPos mX mY} (hsL_st : pairAt X Y s_L = .target) (hsR_st : pairAt X Y s_R = .target)
    (hsL : L_S ≤ leftSpan mX mY s_L) (hsR : R_S ≤ rightSpan mX mY s_R)
    (hminL : ∀ w : PairPos mX mY, pairAt X Y w = .target → L_S ≤ leftSpan mX mY w)
    (hminR : ∀ w : PairPos mX mY, pairAt X Y w = .target → R_S ≤ rightSpan mX mY w)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    {c : Fin q} (hb : Blocks X Y c) :
    ∃ u : PairPos mX mY, WinLR X Y s_L s_R hsL hsR c u := by
  have mk_win : ∀ (w u : PairPos mX mY), pairAt X Y w = .target → pairAt X Y u = .col c →
      (∀ (k : Nat) (hkw : k ≤ leftSpan mX mY w) (hku : k ≤ leftSpan mX mY u),
        R1BP (pairAt X Y (shiftLeft w k hkw)) (pairAt X Y (shiftLeft u k hku)) c) →
      (∀ (k : Nat) (hkw : k ≤ rightSpan mX mY w) (hku : k ≤ rightSpan mX mY u),
        R1BP (pairAt X Y (shiftRight w k hkw)) (pairAt X Y (shiftRight u k hku)) c) →
      WinLR X Y s_L s_R hsL hsR c u := fun w u hw_st hu_c hL hR =>
    ⟨hu_c,
     fun k hkL hku => by
       have hkw : k ≤ leftSpan mX mY w := Nat.le_trans hkL (hminL w hw_st)
       rw [targetConn_shiftLeft hminL (hsconn s_L w hsL_st hw_st) hkL (Nat.le_trans hkL hsL) hkw]
       exact hL k hkw hku,
     fun k hkR hku => by
       have hkw : k ≤ rightSpan mX mY w := Nat.le_trans hkR (hminR w hw_st)
       rw [targetConn_shiftRight hminR (hsconn s_R w hsR_st hw_st) hkR (Nat.le_trans hkR hsR) hkw]
       exact hR k hkw hku⟩
  have win_b1 : ∀ {m : Nat} {W : MaskedWord m q} {s : Nat}, SelfBlocks W c s →
      ∀ (emb : Fin m → PairPos mX mY),
        (∀ i, pairAt X Y (emb i) = W i) →
        (∀ i, leftSpan mX mY (emb i) = i.val) →
        (hr : ∀ i, rightSpan mX mY (emb i) = m - 1 - i.val) →
        (∀ i k hk, pairAt X Y (shiftLeft (emb i) k hk) = W ⟨i.val - k, by omega⟩) →
        (∀ i k hk, pairAt X Y (shiftRight (emb i) k hk) = W ⟨i.val + k, by rw [hr i] at hk; omega⟩) →
        ∃ u : PairPos mX mY, WinLR X Y s_L s_R hsL hsR c u := by
    intro m W s hbw emb hp hl hr hsL' hsR'
    have rel_b1 : ∀ (a b : Fin m), b.val = a.val + s → R1BP (W a) (W b) c := fun a b h => by
      have r := selfBlocks_pair_rel hbw (j := a.val) (by omega)
      rwa [(Fin.ext h.symm : (⟨a.val + s, by omega⟩ : Fin m) = b)] at r
    rcases hbw.2.2.2 with ⟨j, hj, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
    · exact ⟨emb ⟨j + s, hj⟩, mk_win (emb ⟨j, by omega⟩) (emb ⟨j + s, hj⟩)
        (by rw [hp]; exact hst) (by rw [hp]; exact hc)
        (fun k hkw hku => by rw [hsL', hsL']; exact rel_b1 _ _ (by rw [hl] at hkw hku; dsimp at hkw hku ⊢; omega))
        (fun k hkw hku => by rw [hsR', hsR']; exact rel_b1 _ _ (by rw [hr] at hkw hku; dsimp at hkw hku ⊢; omega))⟩
    · exact ⟨emb ⟨j, by omega⟩, mk_win (emb ⟨j + s, hj⟩) (emb ⟨j, by omega⟩)
        (by rw [hp]; exact hst) (by rw [hp]; exact hc)
        (fun k hkw hku => by rw [hsL', hsL']; exact r1BP_symm (rel_b1 _ _ (by rw [hl] at hkw hku; dsimp at hkw hku ⊢; omega)))
        (fun k hkw hku => by rw [hsR', hsR']; exact r1BP_symm (rel_b1 _ _ (by rw [hr] at hkw hku; dsimp at hkw hku ⊢; omega)))⟩
  rcases hb with ⟨s, hbx⟩ | ⟨s, hby⟩ | ⟨delta, hbc⟩
  · exact win_b1 hbx .inl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) (fun i k hk => shiftRight_eq_add X Y (.inl i) k hk)
  · exact win_b1 hby .inr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) (fun j k hk => shiftRight_eq_add X Y (.inr j) k hk)
  · rcases hbc.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hc⟩ | ⟨hc, hst⟩⟩
    · exact ⟨.inr ⟨y, hy⟩, mk_win (.inl ⟨x, hx⟩) (.inr ⟨y, hy⟩) hst hc
        (fun k hkw hku => (hbc.1 (x - k) (by dsimp [leftSpan] at hkw; omega) (y - k) (by dsimp [leftSpan] at hku; omega) (by dsimp [leftSpan] at hkw hku; omega)).2.2)
        (fun k hkw hku => by
          rw [shiftRight_eq_add, shiftRight_eq_add]
          exact (hbc.1 (x + k) (by dsimp [rightSpan] at hkw; omega) (y + k) (by dsimp [rightSpan] at hku; omega) (by dsimp [rightSpan] at hkw hku; omega)).2.2)⟩
    · exact ⟨.inl ⟨x, hx⟩, mk_win (.inr ⟨y, hy⟩) (.inl ⟨x, hx⟩) hst hc
        (fun k hkw hku => r1BP_symm (hbc.1 (x - k) (by dsimp [leftSpan] at hku; omega) (y - k) (by dsimp [leftSpan] at hkw; omega) (by dsimp [leftSpan] at hkw hku; omega)).2.2)
        (fun k hkw hku => by
          rw [shiftRight_eq_add, shiftRight_eq_add]
          exact r1BP_symm (hbc.1 (x + k) (by dsimp [rightSpan] at hku; omega) (y + k) (by dsimp [rightSpan] at hkw; omega) (by dsimp [rightSpan] at hkw hku; omega)).2.2)⟩

private theorem shellReach2_winLR_to_boundary {mX mY q dstar L_S R_S : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {s_L s_R : PairPos mX mY} (hsL : L_S ≤ leftSpan mX mY s_L) (hsR : R_S ≤ rightSpan mX mY s_R)
    (hdL : dstar ≤ L_S) (hdR : dstar ≤ R_S) {c : Fin q}
    {u : PairPos mX mY} (hr : ShellReach2 X Y dstar u) (hW : WinLR X Y s_L s_R hsL hsR c u) :
    ∃ v : PairPos mX mY, WinLR X Y s_L s_R hsL hsR c v ∧
      (leftSpan mX mY v ≤ L_S ∨ rightSpan mX mY v ≤ R_S) := by
  induction hr with
  | shell u _ hle =>
    exact ⟨u, hW, by cases u <;> (dsimp [pairPosDist, posDist, leftSpan, rightSpan] at hle ⊢; omega)⟩
  | step a b _ he _ ih =>
    by_cases hbd : leftSpan mX mY b ≤ L_S ∨ rightSpan mX mY b ≤ R_S
    · exact ⟨b, hW, hbd⟩
    · refine ih ⟨(overlapEdge_eq he).trans hW.1, fun k hkL hka => ?_, fun k hkR hka => ?_⟩
      · have hkb : k ≤ leftSpan mX mY b := by omega
        rw [overlapEdge_shiftLeft he hka hkb]; exact hW.2.1 k hkL hkb
      · have hkb : k ≤ rightSpan mX mY b := by omega
        rw [overlapEdge_shiftRight he hka hkb]; exact hW.2.2 k hkR hkb

/-! ### Alignment and `universal_blocks_transfer` -/

private theorem align_same_lt {m q : Nat} {W : MaskedWord m q} {c : Fin q}
    (hnq : ∀ i : Fin m, W i ≠ .hole) {ia ib : Fin m} (hlt : ia.val < ib.val)
    (ha : W ia = .target) (hb : W ib = .col c)
    (hL : ∀ (k : Nat) (_ : k ≤ ia.val) (_ : k ≤ ib.val),
      R1BP (W ⟨ia.val - k, by omega⟩) (W ⟨ib.val - k, by omega⟩) c)
    (hR : ∀ (k : Nat) (_ : k ≤ m - 1 - ia.val) (_ : k ≤ m - 1 - ib.val),
      R1BP (W ⟨ia.val + k, by omega⟩) (W ⟨ib.val + k, by omega⟩) c) :
    SelfBlocks W c (ib.val - ia.val) := by
  refine ⟨by omega, by omega, fun j hj =>
    ⟨hnq ⟨j, by omega⟩, hnq ⟨j + (ib.val - ia.val), hj⟩, ?_⟩,
    ⟨ia.val, by omega, Or.inl ⟨ha, by
      rwa [(Fin.ext (by dsimp; omega) : (⟨ia.val + (ib.val - ia.val), by omega⟩ : Fin m) = ib)]⟩⟩⟩
  by_cases hja : j ≤ ia.val
  · have hr := hL (ia.val - j) (by omega) (by omega)
    rwa [(Fin.ext (by dsimp; omega) : (⟨ia.val - (ia.val - j), by omega⟩ : Fin m) = ⟨j, by omega⟩),
         (Fin.ext (by dsimp; omega) : (⟨ib.val - (ia.val - j), by omega⟩ : Fin m) = ⟨j + (ib.val - ia.val), hj⟩)] at hr
  · have hr := hR (j - ia.val) (by omega) (by omega)
    rwa [(Fin.ext (by dsimp; omega) : (⟨ia.val + (j - ia.val), by omega⟩ : Fin m) = ⟨j, by omega⟩),
         (Fin.ext (by dsimp; omega) : (⟨ib.val + (j - ia.val), by omega⟩ : Fin m) = ⟨j + (ib.val - ia.val), hj⟩)] at hr

private theorem align_same_any {m q : Nat} {W : MaskedWord m q} {c : Fin q}
    (hnq : ∀ i : Fin m, W i ≠ .hole) {ia ib : Fin m}
    (ha : W ia = .target) (hb : W ib = .col c)
    (hL : ∀ (k : Nat) (_ : k ≤ ia.val) (_ : k ≤ ib.val),
      R1BP (W ⟨ia.val - k, by omega⟩) (W ⟨ib.val - k, by omega⟩) c)
    (hR : ∀ (k : Nat) (_ : k ≤ m - 1 - ia.val) (_ : k ≤ m - 1 - ib.val),
      R1BP (W ⟨ia.val + k, by omega⟩) (W ⟨ib.val + k, by omega⟩) c) :
    ∃ s, SelfBlocks W c s := by
  have hne : ia.val ≠ ib.val := fun heq => by
    have : ia = ib := Fin.ext heq; subst this; rw [ha] at hb; cases hb
  by_cases hlt : ia.val < ib.val
  · exact ⟨ib.val - ia.val, align_same_lt hnq hlt ha hb hL hR⟩
  · have hr := selfBlocks_reverse (align_same_lt (W := W.reverse)
      (fun i => hnq ⟨m - 1 - i.val, by omega⟩)
      (ia := ⟨m - 1 - ia.val, by omega⟩) (ib := ⟨m - 1 - ib.val, by omega⟩)
      (by dsimp; omega)
      (by change W ⟨m - 1 - (m - 1 - ia.val), _⟩ = .target
          rwa [(Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - ia.val), by omega⟩ : Fin m) = ia)])
      (by change W ⟨m - 1 - (m - 1 - ib.val), _⟩ = .col c
          rwa [(Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - ib.val), by omega⟩ : Fin m) = ib)])
      (fun k h1 h2 => by
        change R1BP (W ⟨m - 1 - (m - 1 - ia.val - k), _⟩) (W ⟨m - 1 - (m - 1 - ib.val - k), _⟩) c
        dsimp at h1 h2
        have h := hR k (by omega) (by omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - ia.val - k), by omega⟩ : Fin m) = ⟨ia.val + k, by omega⟩),
             (Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - ib.val - k), by omega⟩ : Fin m) = ⟨ib.val + k, by omega⟩)])
      (fun k h1 h2 => by
        change R1BP (W ⟨m - 1 - (m - 1 - ia.val + k), _⟩) (W ⟨m - 1 - (m - 1 - ib.val + k), _⟩) c
        dsimp at h1 h2
        have h := hL k (by omega) (by omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - ia.val + k), by omega⟩ : Fin m) = ⟨ia.val - k, by omega⟩),
             (Fin.ext (by dsimp; omega) : (⟨m - 1 - (m - 1 - ib.val + k), by omega⟩ : Fin m) = ⟨ib.val - k, by omega⟩)]))
    rw [MaskedWord.reverse_reverse] at hr
    exact ⟨_, hr⟩

private theorem align_cross {mX' mY' q : Nat} {X' : MaskedWord mX' q} {Y' : MaskedWord mY' q}
    {c : Fin q} (hnq : ∀ u : PairPos mX' mY', pairAt X' Y' u ≠ .hole)
    {ia : Fin mX'} {jb : Fin mY'}
    (ha : X' ia = .target) (hb : Y' jb = .col c)
    (hL : ∀ (k : Nat) (_ : k ≤ ia.val) (_ : k ≤ jb.val),
      R1BP (X' ⟨ia.val - k, by omega⟩) (Y' ⟨jb.val - k, by omega⟩) c)
    (hR : ∀ (k : Nat) (_ : k ≤ mX' - 1 - ia.val) (_ : k ≤ mY' - 1 - jb.val),
      R1BP (X' ⟨ia.val + k, by omega⟩) (Y' ⟨jb.val + k, by omega⟩) c) :
    CrossBlocks X' Y' c ((ia.val : Int) - (jb.val : Int)) := by
  let d : Int := (ia.val : Int) - (jb.val : Int)
  refine ⟨fun x hx y hy hrel => ⟨hnq (.inl ⟨x, hx⟩), hnq (.inr ⟨y, hy⟩), ?_⟩,
    ia.val, ia.isLt, jb.val, jb.isLt, by omega, Or.inl ⟨ha, hb⟩⟩
  by_cases hxa : x ≤ ia.val
  · have hr := hL (ia.val - x) (by omega) (by dsimp [d] at *; omega)
    rwa [(Fin.ext (by dsimp; omega) : (⟨ia.val - (ia.val - x), by omega⟩ : Fin mX') = ⟨x, hx⟩),
         (Fin.ext (by dsimp [d] at *; omega) : (⟨jb.val - (ia.val - x), by omega⟩ : Fin mY') = ⟨y, hy⟩)] at hr
  · have hr := hR (x - ia.val) (by omega) (by dsimp [d] at *; omega)
    rwa [(Fin.ext (by dsimp; omega) : (⟨ia.val + (x - ia.val), by omega⟩ : Fin mX') = ⟨x, hx⟩),
         (Fin.ext (by dsimp [d] at *; omega) : (⟨jb.val + (x - ia.val), by omega⟩ : Fin mY') = ⟨y, hy⟩)] at hr

private theorem align_makes_blocks {mX' mY' q : Nat} {X' : MaskedWord mX' q} {Y' : MaskedWord mY' q}
    {c : Fin q} (hnq : ∀ u : PairPos mX' mY', pairAt X' Y' u ≠ .hole)
    {a b : PairPos mX' mY'} (ha : pairAt X' Y' a = .target) (hb : pairAt X' Y' b = .col c)
    (hL : ∀ (k : Nat) (hka : k ≤ leftSpan mX' mY' a) (hkb : k ≤ leftSpan mX' mY' b),
      R1BP (pairAt X' Y' (shiftLeft a k hka)) (pairAt X' Y' (shiftLeft b k hkb)) c)
    (hR : ∀ (k : Nat) (hka : k ≤ rightSpan mX' mY' a) (hkb : k ≤ rightSpan mX' mY' b),
      R1BP (pairAt X' Y' (shiftRight a k hka)) (pairAt X' Y' (shiftRight b k hkb)) c) :
    Blocks X' Y' c := by
  cases a with
  | inl ia =>
    cases b with
    | inl ib =>
      exact Or.inl (align_same_any (fun i => hnq (.inl i)) ha hb hL
        (fun k h1 h2 => by
          have h := hR k h1 h2
          rwa [shiftRight_eq_add X' Y' (.inl ia) k h1, shiftRight_eq_add X' Y' (.inl ib) k h2] at h))
    | inr jb =>
      exact Or.inr (Or.inr ⟨_, align_cross hnq ha hb hL
        (fun k h1 h2 => by
          have h := hR k h1 h2
          rwa [shiftRight_eq_add X' Y' (.inl ia) k h1, shiftRight_eq_add X' Y' (.inr jb) k h2] at h)⟩)
  | inr ja =>
    cases b with
    | inl ib =>
      have hc := align_cross (X' := Y') (Y' := X')
        (fun u => by rw [← u.swap_invol, pairAt_swap X' Y']; exact hnq u.swap) ha hb
        (fun k h1 h2 => hL k h1 h2)
        (fun k h1 h2 => by
          have h := hR k h1 h2
          rwa [shiftRight_eq_add X' Y' (.inr ja) k h1, shiftRight_eq_add X' Y' (.inl ib) k h2] at h)
      exact Or.inr (Or.inr ⟨_, crossBlocks_swap hc⟩)
    | inr jb =>
      exact Or.inr (Or.inl (align_same_any (fun j => hnq (.inr j)) ha hb hL
        (fun k h1 h2 => by
          have h := hR k h1 h2
          rwa [shiftRight_eq_add X' Y' (.inr ja) k h1, shiftRight_eq_add X' Y' (.inr jb) k h2] at h)))

private theorem univ_transfer_left {mX mY mX' mY' q L_S R_S M : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q} {X' : MaskedWord mX' q} {Y' : MaskedWord mY' q}
    (hnq_new : ∀ u : PairPos mX' mY', pairAt X' Y' u ≠ .hole)
    (hminL : ∀ w : PairPos mX mY, pairAt X Y w = .target → L_S ≤ leftSpan mX mY w)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hM_X' : M ≤ mX') (hM_X : M ≤ mX)
    (hprefX : ∀ (i : Nat) (hi : i < M), X' ⟨i, by omega⟩ = X ⟨i, by omega⟩)
    (hsufX : ∀ (k : Nat) (hk : k < M), X' ⟨mX' - 1 - k, by omega⟩ = X ⟨mX - 1 - k, by omega⟩)
    (hM_Y' : M ≤ mY') (hM_Y : M ≤ mY)
    (hprefY : ∀ (j : Nat) (hj : j < M), Y' ⟨j, by omega⟩ = Y ⟨j, by omega⟩)
    (hsufY : ∀ (k : Nat) (hk : k < M), Y' ⟨mY' - 1 - k, by omega⟩ = Y ⟨mY - 1 - k, by omega⟩)
    (hLR_M : L_S + R_S + 1 ≤ M)
    {s_L s_R v : PairPos mX mY} (hsL_st : pairAt X Y s_L = .target) (hsR_st : pairAt X Y s_R = .target)
    (hsL_ge : L_S ≤ leftSpan mX mY s_L) (hsR_eq : rightSpan mX mY s_R = R_S)
    (hsR_ltM : rightSpan mX mY s_R < M)
    {c : Fin q} (hWv : WinLR X Y s_L s_R hsL_ge (Nat.le_of_eq hsR_eq.symm) c v)
    (hvL : leftSpan mX mY v ≤ L_S) :
    Blocks X' Y' c := by
  let projL : (u : PairPos mX mY) → leftSpan mX mY u < M → PairPos mX' mY'
    | .inl i, hu => .inl ⟨i.val, by dsimp [leftSpan] at hu; omega⟩
    | .inr j, hu => .inr ⟨j.val, by dsimp [leftSpan] at hu; omega⟩
  let projR : (u : PairPos mX mY) → rightSpan mX mY u < M → PairPos mX' mY'
    | .inl i, hu => .inl ⟨mX' - 1 - (mX - 1 - i.val), by dsimp [rightSpan] at hu; omega⟩
    | .inr j, hu => .inr ⟨mY' - 1 - (mY - 1 - j.val), by dsimp [rightSpan] at hu; omega⟩
  have hpairL : ∀ (u : PairPos mX mY) (hu : leftSpan mX mY u < M),
      pairAt X' Y' (projL u hu) = pairAt X Y u := fun u hu => by
    cases u with
    | inl i => exact hprefX i.val (by dsimp [leftSpan] at hu; omega)
    | inr j => exact hprefY j.val (by dsimp [leftSpan] at hu; omega)
  have hpairR : ∀ (u : PairPos mX mY) (hu : rightSpan mX mY u < M),
      pairAt X' Y' (projR u hu) = pairAt X Y u := fun u hu => by
    cases u with
    | inl i =>
      dsimp [projR, pairAt, rightSpan] at hu ⊢
      have h := hsufX (mX - 1 - i.val) (by omega)
      rwa [(Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val), by omega⟩ : Fin mX) = i)] at h
    | inr j =>
      dsimp [projR, pairAt, rightSpan] at hu ⊢
      have h := hsufY (mY - 1 - j.val) (by omega)
      rwa [(Fin.ext (by dsimp; omega) : (⟨mY - 1 - (mY - 1 - j.val), by omega⟩ : Fin mY) = j)] at h
  have hv_ltM : leftSpan mX mY v < M := by omega
  have hleftL : leftSpan mX' mY' (projL v hv_ltM) = leftSpan mX mY v := by cases v <;> rfl
  have hrightR : rightSpan mX' mY' (projR s_R hsR_ltM) = rightSpan mX mY s_R := by
    cases s_R <;> (dsimp [projR, rightSpan] at hsR_ltM ⊢; omega)
  refine align_makes_blocks hnq_new
    (a := projR s_R hsR_ltM) (b := projL v hv_ltM)
    (by rw [hpairR]; exact hsR_st) (by rw [hpairL]; exact hWv.1) ?_ ?_
  · intro k hka hkb
    have hk_L : k ≤ L_S := by rw [hleftL] at hkb; omega
    have hksR_lt : rightSpan mX mY s_R + k < M := by omega
    have hksR : k ≤ leftSpan mX mY s_R := by
      cases s_R with
      | inl i => dsimp [rightSpan, leftSpan] at hksR_lt ⊢; have := i.isLt; omega
      | inr j => dsimp [rightSpan, leftSpan] at hksR_lt ⊢; have := j.isLt; omega
    have hkv : k ≤ leftSpan mX mY v := by rwa [hleftL] at hkb
    have hpR_sL : pairAt X' Y' (shiftLeft (projR s_R hsR_ltM) k hka) = pairAt X Y (shiftLeft s_R k hksR) := by
      cases s_R with
      | inl i =>
        dsimp [projR, shiftLeft, pairAt, rightSpan] at hsR_ltM hksR_lt hka hksR ⊢
        have h := hsufX (mX - 1 - i.val + k) (by omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨mX' - 1 - (mX - 1 - i.val + k), by omega⟩ : Fin mX') =
                ⟨mX' - 1 - (mX - 1 - i.val) - k, by omega⟩),
             (Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val + k), by omega⟩ : Fin mX) =
                ⟨i.val - k, by omega⟩)] at h
      | inr j =>
        dsimp [projR, shiftLeft, pairAt, rightSpan] at hsR_ltM hksR_lt hka hksR ⊢
        have h := hsufY (mY - 1 - j.val + k) (by omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨mY' - 1 - (mY - 1 - j.val + k), by omega⟩ : Fin mY') =
                ⟨mY' - 1 - (mY - 1 - j.val) - k, by omega⟩),
             (Fin.ext (by dsimp; omega) : (⟨mY - 1 - (mY - 1 - j.val + k), by omega⟩ : Fin mY) =
                ⟨j.val - k, by omega⟩)] at h
    have hpL_sL : pairAt X' Y' (shiftLeft (projL v hv_ltM) k hkb) = pairAt X Y (shiftLeft v k hkv) := by
      cases v with
      | inl i => exact hprefX (i.val - k) (by dsimp [leftSpan] at hv_ltM; omega)
      | inr j => exact hprefY (j.val - k) (by dsimp [leftSpan] at hv_ltM; omega)
    rw [hpR_sL, hpL_sL,
        targetConn_shiftLeft hminL (hsconn s_R s_L hsR_st hsL_st) hk_L hksR (Nat.le_trans hk_L hsL_ge)]
    exact hWv.2.1 k hk_L hkv
  · intro k hka hkb
    have hk_R : k ≤ R_S := by rw [hrightR] at hka; omega
    have hksR : k ≤ rightSpan mX mY s_R := by rwa [hrightR] at hka
    have hkv_lt : leftSpan mX mY v + k < M := by omega
    have hkv : k ≤ rightSpan mX mY v := by
      cases v with
      | inl i => dsimp [leftSpan, rightSpan] at hkv_lt ⊢; have := i.isLt; omega
      | inr j => dsimp [leftSpan, rightSpan] at hkv_lt ⊢; have := j.isLt; omega
    have hpR_sR : pairAt X' Y' (shiftRight (projR s_R hsR_ltM) k hka) = pairAt X Y (shiftRight s_R k hksR) := by
      rw [shiftRight_eq_add, shiftRight_eq_add]
      cases s_R with
      | inl i =>
        dsimp [projR, rightSpan] at hsR_ltM hka hksR ⊢
        have h := hsufX (mX - 1 - i.val - k) (by omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨mX' - 1 - (mX - 1 - i.val - k), by omega⟩ : Fin mX') =
                ⟨mX' - 1 - (mX - 1 - i.val) + k, by omega⟩),
             (Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - i.val - k), by omega⟩ : Fin mX) =
                ⟨i.val + k, by omega⟩)] at h
      | inr j =>
        dsimp [projR, rightSpan] at hsR_ltM hka hksR ⊢
        have h := hsufY (mY - 1 - j.val - k) (by omega)
        rwa [(Fin.ext (by dsimp; omega) : (⟨mY' - 1 - (mY - 1 - j.val - k), by omega⟩ : Fin mY') =
                ⟨mY' - 1 - (mY - 1 - j.val) + k, by omega⟩),
             (Fin.ext (by dsimp; omega) : (⟨mY - 1 - (mY - 1 - j.val - k), by omega⟩ : Fin mY) =
                ⟨j.val + k, by omega⟩)] at h
    have hpL_sR : pairAt X' Y' (shiftRight (projL v hv_ltM) k hkb) = pairAt X Y (shiftRight v k hkv) := by
      rw [shiftRight_eq_add, shiftRight_eq_add]
      cases v with
      | inl i => exact hprefX (i.val + k) (by dsimp [leftSpan] at hkv_lt; omega)
      | inr j => exact hprefY (j.val + k) (by dsimp [leftSpan] at hkv_lt; omega)
    rw [hpR_sR, hpL_sR]
    exact hWv.2.2 k hk_R hkv

/-- Universal 1-colour `Blocks` transfer between any two pairs sharing prefix and suffix
    windows of length at least `M` covering a pair of extremal stars (`leftSpan sL + rightSpan sR + 1 ≤ M`). -/
theorem universal_blocks_transfer
    {mX mY mX' mY' q dstar M : Nat}
    {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {X' : MaskedWord mX' q} {Y' : MaskedWord mY' q}
    (hmin : HasMinTargetDist X Y dstar)
    (hnq_new : ∀ u : PairPos mX' mY', pairAt X' Y' u ≠ .hole)
    (hsconn : ∀ u v : PairPos mX mY, pairAt X Y u = .target → pairAt X Y v = .target → TargetConn X Y u v)
    (hM_X' : M ≤ mX') (hM_X : M ≤ mX)
    (hprefX : ∀ (i : Nat) (hi : i < M), X' ⟨i, by omega⟩ = X ⟨i, by omega⟩)
    (hsufX : ∀ (k : Nat) (hk : k < M), X' ⟨mX' - 1 - k, by omega⟩ = X ⟨mX - 1 - k, by omega⟩)
    (hM_Y' : M ≤ mY') (hM_Y : M ≤ mY)
    (hprefY : ∀ (j : Nat) (hj : j < M), Y' ⟨j, by omega⟩ = Y ⟨j, by omega⟩)
    (hsufY : ∀ (k : Nat) (hk : k < M), Y' ⟨mY' - 1 - k, by omega⟩ = Y ⟨mY - 1 - k, by omega⟩)
    (hstarM : ∃ sL sR : PairPos mX mY,
      pairAt X Y sL = .target ∧ pairAt X Y sR = .target ∧
      leftSpan mX mY sL + rightSpan mX mY sR + 1 ≤ M)
    {c : Fin q}
    (hreach_c : ∀ u : PairPos mX mY, pairAt X Y u = .col c → ShellReach2 X Y dstar u)
    (hb : Blocks X Y c) :
    Blocks X' Y' c := by
  rcases hstarM with ⟨sL0, sR0, hsL0_st, hsR0_st, hLR0_M⟩
  rcases exists_min_nat (P := fun k => ∃ w : PairPos mX mY, pairAt X Y w = .target ∧ leftSpan mX mY w = k)
    ⟨leftSpan mX mY sL0, sL0, hsL0_st, rfl⟩ with ⟨L_S, ⟨s_L, hsL_st, hsL_eq⟩, hL_least⟩
  rcases exists_min_nat (P := fun k => ∃ w : PairPos mX mY, pairAt X Y w = .target ∧ rightSpan mX mY w = k)
    ⟨rightSpan mX mY sR0, sR0, hsR0_st, rfl⟩ with ⟨R_S, ⟨s_R, hsR_st, hsR_eq⟩, hR_least⟩
  have hminL : ∀ w : PairPos mX mY, pairAt X Y w = .target → L_S ≤ leftSpan mX mY w :=
    fun w hw => hL_least _ ⟨w, hw, rfl⟩
  have hminR : ∀ w : PairPos mX mY, pairAt X Y w = .target → R_S ≤ rightSpan mX mY w :=
    fun w hw => hR_least _ ⟨w, hw, rfl⟩
  have hLR_M : L_S + R_S + 1 ≤ M := by
    have h1 := hminL sL0 hsL0_st; have h2 := hminR sR0 hsR0_st; omega
  have hdL : dstar ≤ L_S := by
    have h := hmin.2 s_L hsL_st; cases s_L <;> (dsimp [pairPosDist, posDist] at h; dsimp [leftSpan] at hsL_eq; omega)
  have hdR : dstar ≤ R_S := by
    have h := hmin.2 s_R hsR_st; cases s_R <;> (dsimp [pairPosDist, posDist] at h; dsimp [rightSpan] at hsR_eq; omega)
  have hsL_ge : L_S ≤ leftSpan mX mY s_L := Nat.le_of_eq hsL_eq.symm
  have hsR_ge : R_S ≤ rightSpan mX mY s_R := Nat.le_of_eq hsR_eq.symm
  rcases blocks_exists_winLR hsL_st hsR_st hsL_ge hsR_ge hminL hminR hsconn hb with ⟨u, hWu⟩
  rcases shellReach2_winLR_to_boundary hsL_ge hsR_ge hdL hdR (hreach_c u hWu.1) hWu with ⟨v, hWv, hv_bd⟩
  rcases hv_bd with hvL | hvR
  · exact univ_transfer_left hnq_new hminL hsconn hM_X' hM_X hprefX hsufX hM_Y' hM_Y hprefY hsufY
      hLR_M hsL_st hsR_st hsL_ge hsR_eq (by omega) hWv hvL
  · have hWv_rev : WinLR (L_S := R_S) (R_S := L_S) X.reverse Y.reverse s_R.rev s_L.rev
        (by rw [leftLen_rev]; exact hsR_ge)
        (Nat.le_of_eq (by rw [rightLen_rev]; exact hsL_eq.symm)) c v.rev := by
      refine ⟨by rw [pairAt_rev]; exact hWv.1, fun k hkR hkv => ?_, fun k hkL hkv => ?_⟩
      · have hkv' : k ≤ rightSpan mX mY v := by rwa [leftLen_rev] at hkv
        have h := hWv.2.2 k hkR hkv'
        rwa [pairAt_shiftRight_eq, pairAt_shiftRight_eq] at h
      · have hkv' : k ≤ leftSpan mX mY v := by rwa [rightLen_rev] at hkv
        have hksL : k ≤ leftSpan mX mY s_L := Nat.le_trans hkL hsL_ge
        have h := hWv.2.1 k hkL hkv'
        have hs1 : pairAt X.reverse Y.reverse (shiftRight s_L.rev k (by rw [rightLen_rev]; exact hksL)) =
            pairAt X Y (shiftLeft s_L k hksL) := by
          cases s_L with
          | inl i =>
            rw [shiftRight_eq_add]; change X ⟨mX - 1 - (mX - 1 - i.val + k), _⟩ = X ⟨i.val - k, _⟩
            exact congrArg X (Fin.ext (by dsimp [leftSpan] at hksL ⊢; omega))
          | inr j =>
            rw [shiftRight_eq_add]; change Y ⟨mY - 1 - (mY - 1 - j.val + k), _⟩ = Y ⟨j.val - k, _⟩
            exact congrArg Y (Fin.ext (by dsimp [leftSpan] at hksL ⊢; omega))
        have hv1 : pairAt X.reverse Y.reverse (shiftRight v.rev k hkv) =
            pairAt X Y (shiftLeft v k hkv') := by
          cases v with
          | inl i =>
            rw [shiftRight_eq_add]; change X ⟨mX - 1 - (mX - 1 - i.val + k), _⟩ = X ⟨i.val - k, _⟩
            exact congrArg X (Fin.ext (by dsimp [leftSpan] at hkv' ⊢; omega))
          | inr j =>
            rw [shiftRight_eq_add]; change Y ⟨mY - 1 - (mY - 1 - j.val + k), _⟩ = Y ⟨j.val - k, _⟩
            exact congrArg Y (Fin.ext (by dsimp [leftSpan] at hkv' ⊢; omega))
        rwa [hs1, hv1]
    have hres := univ_transfer_left (X := X.reverse) (Y := Y.reverse) (X' := X'.reverse) (Y' := Y'.reverse)
      (L_S := R_S) (R_S := L_S)
      (fun w => by rw [← w.rev_invol, pairAt_rev X' Y']; exact hnq_new w.rev)
      (fun w hw => by
        have := hminR w.rev (by rw [← pairAt_rev X Y w.rev, w.rev_invol]; exact hw)
        rwa [← leftLen_rev, w.rev_invol] at this)
      (fun a b ha hb => by
        have := (hsconn a.rev b.rev (by rw [← pairAt_rev X Y a.rev, a.rev_invol]; exact ha)
          (by rw [← pairAt_rev X Y b.rev, b.rev_invol]; exact hb)).rev
        rwa [a.rev_invol, b.rev_invol] at this)
      hM_X' hM_X hsufX (fun k hk => by
        dsimp [MaskedWord.reverse]
        rw [(Fin.ext (by dsimp; omega) : (⟨mX' - 1 - (mX' - 1 - k), by omega⟩ : Fin mX') = ⟨k, by omega⟩),
            (Fin.ext (by dsimp; omega) : (⟨mX - 1 - (mX - 1 - k), by omega⟩ : Fin mX) = ⟨k, by omega⟩),
            hprefX k hk])
      hM_Y' hM_Y hsufY (fun k hk => by
        dsimp [MaskedWord.reverse]
        rw [(Fin.ext (by dsimp; omega) : (⟨mY' - 1 - (mY' - 1 - k), by omega⟩ : Fin mY') = ⟨k, by omega⟩),
            (Fin.ext (by dsimp; omega) : (⟨mY - 1 - (mY - 1 - k), by omega⟩ : Fin mY) = ⟨k, by omega⟩),
            hprefY k hk])
      (by omega)
      (by rw [pairAt_rev]; exact hsR_st) (by rw [pairAt_rev]; exact hsL_st)
      (by rw [leftLen_rev]; exact hsR_ge) (by rw [rightLen_rev]; exact hsL_eq)
      (by rw [rightLen_rev]; omega) hWv_rev (by rw [leftLen_rev]; exact hvR)
    have hfin := blocks_reverse hres
    rwa [MaskedWord.reverse_reverse, MaskedWord.reverse_reverse] at hfin

/-! ### Single-Word `SelfBlocks` Helpers -/

/-- Convert `Blocks W W c` on identical words into a single-word `SelfBlocks W c s`. -/
theorem blocks_diag_to_selfBlocks {m q : Nat} {W : MaskedWord m q} {c : Fin q}
    (hb : Blocks W W c) : ∃ s, SelfBlocks W c s := by
  rcases hb with ⟨s, h⟩ | ⟨s, h⟩ | ⟨delta, h⟩
  · exact ⟨s, h⟩
  · exact ⟨s, h⟩
  · by_cases hd0 : delta = 0
    · subst hd0
      rcases h.2 with ⟨x, hx, y, hy, hrel, ⟨hst, hc'⟩ | ⟨hc', hst⟩⟩ <;> {
        rw [(Fin.ext (by dsimp; omega) : (⟨x, hx⟩ : Fin m) = ⟨y, hy⟩)] at *
        rw [hst] at hc'; cases hc' }
    · by_cases hpos : 0 < delta
      · let s := delta.toNat
        rcases h.2 with ⟨x, hx, y, hy, hrel, hw⟩
        refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, fun j hj => ?_, ?_⟩
        · rcases h.1 (j + s) (by dsimp [s] at hj ⊢; omega) j (by omega) (by dsimp [s]; omega)
            with ⟨hn1, hn2, hcase⟩
          exact ⟨hn2, hn1, hcase.elim (fun e => Or.inl e.symm)
            (fun h12 => h12.elim (fun ⟨a, b⟩ => Or.inr (Or.inr ⟨b, a⟩))
                                  (fun ⟨a, b⟩ => Or.inr (Or.inl ⟨b, a⟩)))⟩
        · refine ⟨y, by dsimp [s]; omega, ?_⟩
          rw [(Fin.ext (by dsimp [s]; omega) : (⟨y + s, by dsimp [s]; omega⟩ : Fin m) = ⟨x, hx⟩)]
          exact hw.symm.imp And.symm And.symm
      · let s := (-delta).toNat
        rcases h.2 with ⟨x, hx, y, hy, hrel, hw⟩
        refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega,
          fun j hj => h.1 j (by omega) (j + s) (by dsimp [s] at hj ⊢; omega) (by dsimp [s]; omega),
          ⟨x, by dsimp [s]; omega, by
            rwa [(Fin.ext (by dsimp; omega) : (⟨x + s, by dsimp [s]; omega⟩ : Fin m) = ⟨y, hy⟩)]⟩⟩

/-- Project a single-word blocking shift `SelfBlocks X c s` onto the prefix `X[0 .. m - p₀)`
    along a full period `SelfOverlap X p₀`, given that the gap `[m - p₀, p₀)` contains
    neither `.target` nor `.col c`. -/
theorem selfBlocks_prefix_transfer {m p₀ m' q s : Nat} {X : MaskedWord m q} {c : Fin q}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < m) (hp₀ : SelfOverlap X p₀)
    (hm' : m' = m - p₀)
    (hgap_nostar : ∀ v : Fin m, m' ≤ v.val → v.val < p₀ → X v ≠ .target)
    (hgap_nocol : ∀ v : Fin m, m' ≤ v.val → v.val < p₀ → X v ≠ .col c)
    (hb : SelfBlocks X c s) :
    ∃ s', SelfBlocks (fun i : Fin m' => X ⟨i.val, by omega⟩) c s' := by
  let B : MaskedWord m' q := fun i => X ⟨i.val, by omega⟩
  have hsm : s < m := hb.2.1
  have hne_p₀ : s ≠ p₀ := by
    rintro rfl
    rcases hb.2.2.2 with ⟨j, hj, ⟨hst, hcol⟩ | ⟨hcol, hst⟩⟩
    · exact MaskedSym.target_ne_col (hst.symm.trans ((hp₀ j hj).trans hcol))
    · exact MaskedSym.col_ne_target (hcol.symm.trans ((hp₀ j hj).trans hst))
  by_cases hs_gt : p₀ < s
  · have hshift : ∀ (j : Nat) (hj : j + (s - p₀) < m'), B ⟨j + (s - p₀), hj⟩ = X ⟨j + s, by omega⟩ := by
      intro j hj
      have h1 := hp₀ (j + (s - p₀)) (by omega)
      rwa [(Fin.ext (by dsimp; omega) : (⟨j + (s - p₀) + p₀, by omega⟩ : Fin m) = ⟨j + s, by omega⟩)] at h1
    exact ⟨s - p₀, by omega, by omega,
      fun j hj => by simpa [B, hshift j hj] using hb.2.2.1 j (by omega),
      let ⟨j, hj, hw⟩ := hb.2.2.2; ⟨j, by omega, by simpa [B, hshift j (by omega)] using hw⟩⟩
  · have hs_lt : s < p₀ := by omega
    rcases hb.2.2.2 with ⟨u, hu, huw⟩
    have hu_ok : u < m' ∨ p₀ ≤ u := Classical.byContradiction fun hbad => by
      rcases huw with ⟨hst, _⟩ | ⟨hcol, _⟩
      · exact hgap_nostar ⟨u, by omega⟩ (by dsimp; omega) (by dsimp; omega) hst
      · exact hgap_nocol ⟨u, by omega⟩ (by dsimp; omega) (by dsimp; omega) hcol
    have hus_ok : u + s < m' ∨ p₀ ≤ u + s := Classical.byContradiction fun hbad => by
      rcases huw with ⟨_, hcol⟩ | ⟨_, hst⟩
      · exact hgap_nocol ⟨u + s, hu⟩ (by dsimp; omega) (by dsimp; omega) hcol
      · exact hgap_nostar ⟨u + s, hu⟩ (by dsimp; omega) (by dsimp; omega) hst
    rcases hus_ok with hus_lt | hus_ge
    · exact ⟨s, hb.1, by omega, fun j hj => hb.2.2.1 j (by omega), u, hus_lt, huw⟩
    · rcases hu_ok with hu_lt | hu_ge
      · refine ⟨p₀ - s, by omega, by omega, ?_, ?_⟩
        · intro j hj
          have hrel := hb.2.2.1 (j + (p₀ - s)) (by omega)
          rw [(Fin.ext (by dsimp; omega) : (⟨j + (p₀ - s) + s, by omega⟩ : Fin m) = ⟨j + p₀, by omega⟩)] at hrel
          dsimp [B]; rw [hp₀ j (by omega)]
          rcases hrel with ⟨hnq1, hnq2, hcase⟩
          exact ⟨hnq2, hnq1, hcase.elim (fun e => Or.inl e.symm)
            (fun h12 => h12.elim (fun ⟨a, b⟩ => Or.inr (Or.inr ⟨b, a⟩))
                                  (fun ⟨a, b⟩ => Or.inr (Or.inl ⟨b, a⟩)))⟩
        · refine ⟨u + s - p₀, by omega, ?_⟩
          have hBr : B ⟨u + s - p₀, by omega⟩ = X ⟨u + s, hu⟩ := by
            dsimp [B]; have h1 := hp₀ (u + s - p₀) (by omega)
            rwa [(Fin.ext (by dsimp; omega) : (⟨(u + s - p₀) + p₀, by omega⟩ : Fin m) = ⟨u + s, hu⟩)] at h1
          rw [(Fin.ext (by dsimp; omega) : (⟨u + s - p₀ + (p₀ - s), by omega⟩ : Fin m') = ⟨u, hu_lt⟩)]
          change B ⟨u + s - p₀, by omega⟩ = .target ∧ B ⟨u, hu_lt⟩ = .col c ∨
            B ⟨u + s - p₀, by omega⟩ = .col c ∧ B ⟨u, hu_lt⟩ = .target
          rw [hBr]
          exact huw.symm.imp And.symm And.symm
      · refine ⟨s, hb.1, by omega, fun j hj => hb.2.2.1 j (by omega), u - p₀, by omega, ?_⟩
        have hBu : B ⟨u - p₀, by omega⟩ = X ⟨u, by omega⟩ := by
          dsimp [B]; have h1 := hp₀ (u - p₀) (by omega)
          rwa [(Fin.ext (by dsimp; omega) : (⟨(u - p₀) + p₀, by omega⟩ : Fin m) = ⟨u, by omega⟩)] at h1
        have hBus : B ⟨u - p₀ + s, by omega⟩ = X ⟨u + s, hu⟩ := by
          dsimp [B]; have h1 := hp₀ (u - p₀ + s) (by omega)
          rwa [(Fin.ext (by dsimp; omega) : (⟨(u - p₀ + s) + p₀, by omega⟩ : Fin m) = ⟨u + s, hu⟩)] at h1
        change B ⟨u - p₀, by omega⟩ = .target ∧ B ⟨u - p₀ + s, by omega⟩ = .col c ∨
          B ⟨u - p₀, by omega⟩ = .col c ∧ B ⟨u - p₀ + s, by omega⟩ = .target
        rw [hBu, hBus]
        exact huw

end WordOverlapProofs.Pair
