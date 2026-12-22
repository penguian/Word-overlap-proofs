/-
  Core definitions and helper lemmas for the pure-word boundary-shell
  framework (`1H`, `C_center`, `2H_min`, and `d* = 0`).
  Zero external dependencies (Lean 4 core only).
-/
import WordOverlapProofs.Basic
import WordOverlapProofs.FineWilf

namespace WordOverlapProofs.Pair

/-- Masked-word alphabet over `q` colours together with `*` (`target`) and `?` (`hole`). -/
inductive MaskedSym (q : Nat) where
  | col (c : Fin q)
  | target
  | hole
  deriving DecidableEq

/-- A length-`m` masked word over `MaskedSym q`. -/
abbrev MaskedWord (m q : Nat) := Fin m → MaskedSym q

/-- Inject `MaskedSym q` into `Fin (q + 2)`. -/
def MaskedSym.toFin {q : Nat} : MaskedSym q → Fin (q + 2)
  | .col c => ⟨c.val, by omega⟩
  | .target => ⟨q, by omega⟩
  | .hole => ⟨q + 1, by omega⟩

theorem MaskedSym.toFin_injective {q : Nat} {a b : MaskedSym q} (h : a.toFin = b.toFin) : a = b := by
  cases a with
  | col c₁ =>
    have hc₁ := c₁.isLt
    cases b with
    | col c₂ =>
      simp only [MaskedSym.toFin, Fin.mk.injEq] at h
      exact congrArg MaskedSym.col (Fin.ext h)
    | target =>
      simp only [MaskedSym.toFin, Fin.mk.injEq] at h
      omega
    | hole =>
      simp only [MaskedSym.toFin, Fin.mk.injEq] at h
      omega
  | target =>
    cases b with
    | col c₂ =>
      have hc₂ := c₂.isLt
      simp only [MaskedSym.toFin, Fin.mk.injEq] at h
      omega
    | target => rfl
    | hole =>
      simp only [MaskedSym.toFin, Fin.mk.injEq] at h
      omega
  | hole =>
    cases b with
    | col c₂ =>
      have hc₂ := c₂.isLt
      simp only [MaskedSym.toFin, Fin.mk.injEq] at h
      omega
    | target =>
      simp only [MaskedSym.toFin, Fin.mk.injEq] at h
      omega
    | hole => rfl

theorem MaskedSym.col_inj {q : Nat} {c₁ c₂ : Fin q} (h : (MaskedSym.col c₁ : MaskedSym q) = .col c₂) : c₁ = c₂ := by
  cases h; rfl

theorem MaskedSym.target_ne_col {q : Nat} {c : Fin q} (h : (MaskedSym.target : MaskedSym q) = .col c) : False := by
  cases h

theorem MaskedSym.col_ne_target {q : Nat} {c : Fin q} (h : (MaskedSym.col c : MaskedSym q) = .target) : False := by
  cases h

/-- Embed a masked word `MaskedWord m q` as a total word `Word m (q + 2)`. -/
def MaskedWord.toWord {m q : Nat} (X : MaskedWord m q) : Word m (q + 2) :=
  fun i => (X i).toFin

/-- Distance of slot `i` to the nearest end of a length-`m` word. -/
def posDist (m : Nat) (i : Fin m) : Nat :=
  min i.val (m - 1 - i.val)

/-- Reverse a masked word of length `m`. -/
def MaskedWord.reverse {m q : Nat} (X : MaskedWord m q) : MaskedWord m q :=
  fun i => X ⟨m - 1 - i.val, by omega⟩

theorem MaskedWord.reverse_reverse {m q : Nat} (X : MaskedWord m q) :
    X.reverse.reverse = X := by
  funext i
  simp only [MaskedWord.reverse]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem posDist_reverse {m : Nat} (i : Fin m) :
    posDist m ⟨m - 1 - i.val, by omega⟩ = posDist m i := by
  dsimp [posDist]
  omega

/-! ### Single-Word Definitions and Periodicity Bridge -/

/-- Exact full-match self-shift `XX(p)`: `X[j] = X[j + p]` for all `0 ≤ j` with `j + p < m`. -/
def SelfOverlap {m q : Nat} (X : MaskedWord m q) (p : Nat) : Prop :=
  ∀ (j : Nat) (hj : j + p < m), X ⟨j, by omega⟩ = X ⟨j + p, hj⟩

theorem fullMatch1_iff_hasPeriod {m q : Nat} (X : MaskedWord m q) (p : Nat) :
    SelfOverlap X p ↔ HasPeriod X.toWord p := by
  constructor
  · intro h j hj
    have heq := h j (by omega)
    have hidx : (⟨p + j, hj⟩ : Fin m) = ⟨j + p, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact (congrArg MaskedSym.toFin heq).symm
  · intro h j hj
    have heq := h j (by omega)
    have hidx : (⟨p + j, by omega⟩ : Fin m) = ⟨j + p, hj⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at heq
    exact MaskedSym.toFin_injective heq.symm

theorem fullMatch1_fine_wilf {m q : Nat} {X : MaskedWord m q} {p r : Nat}
    (hp : SelfOverlap X p) (hr : SelfOverlap X r)
    (hp0 : 0 < p) (hr0 : 0 < r) (hlen : p + r - Nat.gcd p r ≤ m) :
    SelfOverlap X (Nat.gcd p r) := by
  rw [fullMatch1_iff_hasPeriod] at hp hr ⊢
  exact fine_wilf hp hr hp0 hr0 hlen

theorem SelfOverlap.reverse {m q p : Nat} {X : MaskedWord m q} (hfm : SelfOverlap X p) :
    SelfOverlap X.reverse p := by
  intro j hj
  dsimp [MaskedWord.reverse]
  have heq := hfm (m - 1 - (j + p)) (by omega)
  have h1 : (⟨m - 1 - (j + p) + p, by omega⟩ : Fin m) = ⟨m - 1 - j, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1] at heq
  exact heq.symm

/-- Self-shift `XX(s)` blocks colour `c` in `X` (`0 < s < m`, `?`-free window,
    all pairs either equal or `(*, c)`/`(c, *)`, and at least one `(*, c)`/`(c, *)` pair). -/
def SelfBlocks {m q : Nat} (X : MaskedWord m q) (c : Fin q) (s : Nat) : Prop :=
  0 < s ∧ s < m ∧
    (∀ (j : Nat) (hj : j + s < m),
      X ⟨j, by omega⟩ ≠ .hole ∧
      X ⟨j + s, hj⟩ ≠ .hole ∧
      (X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ ∨
        (X ⟨j, by omega⟩ = .target ∧ X ⟨j + s, hj⟩ = .col c) ∨
        (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .target))) ∧
    (∃ (j : Nat) (hj : j + s < m),
      (X ⟨j, by omega⟩ = .target ∧ X ⟨j + s, hj⟩ = .col c) ∨
      (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .target))

theorem blocks1_not_qmark_left {m q : Nat} {X : MaskedWord m q} {c : Fin q} {s : Nat}
    (hb : SelfBlocks X c s) {j : Nat} (hj : j + s < m) : X ⟨j, by omega⟩ ≠ .hole :=
  (hb.2.2.1 j hj).1

theorem blocks1_pair_rel {m q : Nat} {X : MaskedWord m q} {c : Fin q} {s : Nat}
    (hb : SelfBlocks X c s) {j : Nat} (hj : j + s < m) :
    X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ ∨
      (X ⟨j, by omega⟩ = .target ∧ X ⟨j + s, hj⟩ = .col c) ∨
      (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .target) :=
  (hb.2.2.1 j hj).2.2

theorem blocks1_reverse {m q s : Nat} {X : MaskedWord m q} {c : Fin q}
    (hb : SelfBlocks X c s) : SelfBlocks X.reverse c s := by
  refine ⟨hb.1, hb.2.1, ?_, ?_⟩
  · intro j hj
    have hrel := hb.2.2.1 (m - 1 - s - j) (by omega)
    dsimp [MaskedWord.reverse]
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
    dsimp [MaskedWord.reverse]
    have ha : (⟨m - 1 - (m - 1 - s - j), by omega⟩ : Fin m) = ⟨j + s, hj⟩ :=
      Fin.ext (by dsimp; omega)
    have hb_idx : (⟨m - 1 - (m - 1 - s - j + s), by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hb_idx]
    exact hw.symm.imp And.symm And.symm

/-- Minimum target boundary distance in a single word. -/
def HasMinTargetDist1 {m q : Nat} (X : MaskedWord m q) (dstar : Nat) : Prop :=
  (∃ u : Fin m, X u = .target ∧ posDist m u = dstar) ∧
  (∀ u : Fin m, X u = .target → dstar ≤ posDist m u)

/-- Shell reachability of slot `u` to the boundary shell `posDist ≤ dstar` in `G_{F(X)}`. -/
inductive ShellReach1 {m q : Nat} (X : MaskedWord m q) (dstar : Nat) : Fin m → Prop where
  | shell (u : Fin m) : X u ≠ .hole → posDist m u ≤ dstar → ShellReach1 X dstar u
  | stepRight (u : Fin m) (p : Nat) (hp0 : 0 < p) (hfm : SelfOverlap X p) (hbound : u.val + p < m) :
      ShellReach1 X dstar u → X ⟨u.val + p, hbound⟩ ≠ .hole → ShellReach1 X dstar ⟨u.val + p, hbound⟩
  | stepLeft (u : Fin m) (p : Nat) (hp0 : 0 < p) (hfm : SelfOverlap X p) (hbound : p ≤ u.val) :
      ShellReach1 X dstar u → X ⟨u.val - p, by omega⟩ ≠ .hole → ShellReach1 X dstar ⟨u.val - p, by omega⟩

/-! ### Two-Word Definitions -/

/-- Disjoint union of slot indices of `X` (`Fin mX`) and `Y` (`Fin mY`). -/
abbrev PairPos (mX mY : Nat) := Fin mX ⊕ Fin mY

def pairAt {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) : PairPos mX mY → MaskedSym q
  | .inl i => X i
  | .inr j => Y j

def pairPosDist (mX mY : Nat) : PairPos mX mY → Nat
  | .inl i => posDist mX i
  | .inr j => posDist mY j

def HasMinTargetDist {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) : Prop :=
  (∃ u : PairPos mX mY, pairAt X Y u = .target ∧ pairPosDist mX mY u = dstar) ∧
  (∀ u : PairPos mX mY, pairAt X Y u = .target → dstar ≤ pairPosDist mX mY u)

/-- Signed cross-shift exact full match `S(delta)`: aligns `X[x]` with `Y[y]` where `(x : Int) - delta = y`.
    Excludes `delta = 0` when `mX = mY`. -/
def CrossOverlap {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (delta : Int) : Prop :=
  (mX = mY → delta ≠ 0) ∧
  ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) → X ⟨x, hx⟩ = Y ⟨y, hy⟩

/-- Signed cross-shift `S(delta)` blocks colour `c`. -/
def CrossBlocks {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (c : Fin q) (delta : Int) : Prop :=
  (∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) →
      X ⟨x, hx⟩ ≠ .hole ∧
      Y ⟨y, hy⟩ ≠ .hole ∧
      (X ⟨x, hx⟩ = Y ⟨y, hy⟩ ∨
        (X ⟨x, hx⟩ = .target ∧ Y ⟨y, hy⟩ = .col c) ∨
        (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .target))) ∧
  (∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) ∧
      ((X ⟨x, hx⟩ = .target ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .target)))

/-- Colour `c` admits a blocking shift in `(X, Y)`. -/
def Blocks {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (c : Fin q) : Prop :=
  (∃ s, SelfBlocks X c s) ∨ (∃ s, SelfBlocks Y c s) ∨ (∃ delta : Int, CrossBlocks X Y c delta)

/-- Undirected exact full-match edge in `G_{F(W)}`. -/
def OverlapEdge {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (u v : PairPos mX mY) : Prop :=
  (∃ (i₁ i₂ : Fin mX) (p : Nat), 0 < p ∧ SelfOverlap X p ∧ i₂.val = i₁.val + p ∧
    ((u = .inl i₁ ∧ v = .inl i₂) ∨ (u = .inl i₂ ∧ v = .inl i₁))) ∨
  (∃ (j₁ j₂ : Fin mY) (p : Nat), 0 < p ∧ SelfOverlap Y p ∧ j₂.val = j₁.val + p ∧
    ((u = .inr j₁ ∧ v = .inr j₂) ∨ (u = .inr j₂ ∧ v = .inr j₁))) ∨
  (∃ (i : Fin mX) (j : Fin mY) (delta : Int), CrossOverlap X Y delta ∧
    (i.val : Int) - delta = (j.val : Int) ∧
    ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)))

/-- Shell reachability of slot `u` to the shell `{pairPosDist ≤ dstar}` via non-`?` slots in `G_F`. -/
inductive ShellReach2 {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (dstar : Nat) : PairPos mX mY → Prop where
  | shell (u : PairPos mX mY) : pairAt X Y u ≠ .hole → pairPosDist mX mY u ≤ dstar → ShellReach2 X Y dstar u
  | step (u v : PairPos mX mY) : ShellReach2 X Y dstar u → OverlapEdge X Y u v →
      pairAt X Y v ≠ .hole → ShellReach2 X Y dstar v

/-- Connectivity inside `S = {u : pairAt X Y u = .target}` through `G_F`. -/
inductive TargetConn {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) :
    PairPos mX mY → PairPos mX mY → Prop where
  | refl (u : PairPos mX mY) : pairAt X Y u = .target → TargetConn X Y u u
  | step {u v w : PairPos mX mY} : TargetConn X Y u v → OverlapEdge X Y v w →
      pairAt X Y w = .target → TargetConn X Y u w

/-! ### Shared Swap and Reversal Primitives -/

/-- Swap the word sides of a slot (`Fin mX ⊕ Fin mY ↦ Fin mY ⊕ Fin mX`). -/
def PairPos.swap {mX mY : Nat} : PairPos mX mY → PairPos mY mX
  | .inl i => .inr i
  | .inr j => .inl j

@[simp]
theorem PairPos.swap_invol {mX mY : Nat} (u : PairPos mX mY) : u.swap.swap = u := by
  cases u <;> rfl

theorem pairAt_swap {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (u : PairPos mX mY) :
    pairAt Y X u.swap = pairAt X Y u := by
  cases u <;> rfl

theorem vslotDist2_swap {mX mY : Nat} (u : PairPos mX mY) :
    pairPosDist mY mX u.swap = pairPosDist mX mY u := by
  cases u <;> rfl

theorem CrossOverlap.swap {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {delta : Int} (hfc : CrossOverlap X Y delta) : CrossOverlap Y X (-delta) :=
  ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
   fun y hy x hx hrel => (hfc.2 x hx y hy (by omega)).symm⟩

theorem OverlapEdge.symm {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (h : OverlapEdge X Y u v) : OverlapEdge X Y v u := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, hp⟩ | ⟨j₁, j₂, p, hp0, hfm, hj, hp⟩ |
      ⟨i, j, delta, hfc, hrel, hp⟩
  · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, hp.symm.imp And.symm And.symm⟩
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, hp.symm.imp And.symm And.symm⟩)
  · exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, hp.symm.imp And.symm And.symm⟩)

theorem OverlapEdge.swap {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (h : OverlapEdge X Y u v) : OverlapEdge Y X u.swap v.swap := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inr ⟨j, i, -delta, hfc.swap, by omega, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨j, i, -delta, hfc.swap, by omega, Or.inl ⟨rfl, rfl⟩⟩)

theorem HasMinTargetDist.swap {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) : HasMinTargetDist Y X dstar :=
  ⟨let ⟨v, hst, hd⟩ := hmin.1
   ⟨v.swap, by rw [pairAt_swap]; exact hst, by rw [vslotDist2_swap]; exact hd⟩,
   fun v hv => by
     have := hmin.2 v.swap (by rw [pairAt_swap Y X]; exact hv)
     rwa [vslotDist2_swap] at this⟩

theorem ShellReach2.swap {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u : PairPos mX mY} (hr : ShellReach2 X Y dstar u) : ShellReach2 Y X dstar u.swap := by
  induction hr with
  | shell a hnq hle =>
    exact ShellReach2.shell a.swap (by rw [pairAt_swap]; exact hnq) (by rw [vslotDist2_swap]; exact hle)
  | step a b _ he hnq ih =>
    exact ShellReach2.step a.swap b.swap ih he.swap (by rw [pairAt_swap]; exact hnq)

theorem TargetConn.swap {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (hc : TargetConn X Y u v) : TargetConn Y X u.swap v.swap := by
  induction hc with
  | refl h => exact TargetConn.refl _ (by rw [pairAt_swap]; exact h)
  | step _ he hw ih => exact TargetConn.step ih he.swap (by rw [pairAt_swap]; exact hw)

/-- Reverse a slot index within its own word. -/
def PairPos.rev {mX mY : Nat} : PairPos mX mY → PairPos mX mY
  | .inl i => .inl ⟨mX - 1 - i.val, by omega⟩
  | .inr j => .inr ⟨mY - 1 - j.val, by omega⟩

@[simp]
theorem PairPos.rev_invol {mX mY : Nat} (u : PairPos mX mY) : u.rev.rev = u := by
  cases u with
  | inl i => exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  | inr j => exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

theorem pairAt_rev {mX mY q : Nat} (X : MaskedWord mX q) (Y : MaskedWord mY q) (u : PairPos mX mY) :
    pairAt X.reverse Y.reverse u.rev = pairAt X Y u := by
  cases u with
  | inl i =>
    change X ⟨mX - 1 - (mX - 1 - i.val), _⟩ = X i
    exact congrArg X (Fin.ext (by dsimp; omega))
  | inr j =>
    change Y ⟨mY - 1 - (mY - 1 - j.val), _⟩ = Y j
    exact congrArg Y (Fin.ext (by dsimp; omega))

theorem vslotDist2_rev {mX mY : Nat} (u : PairPos mX mY) :
    pairPosDist mX mY u.rev = pairPosDist mX mY u := by
  cases u <;> exact posDist_reverse _

theorem CrossOverlap.rev {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {delta : Int} (hfc : CrossOverlap X Y delta) :
    CrossOverlap X.reverse Y.reverse ((mX : Int) - (mY : Int) - delta) :=
  ⟨fun heq hd0 => hfc.1 heq (by omega),
   fun x hx y hy hrel => hfc.2 (mX - 1 - x) (by omega) (mY - 1 - y) (by omega) (by omega)⟩

theorem OverlapEdge.rev {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (h : OverlapEdge X Y u v) :
    OverlapEdge X.reverse Y.reverse u.rev v.rev := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨⟨mX - 1 - i₂.val, by omega⟩, ⟨mX - 1 - i₁.val, by omega⟩, p, hp0, hfm.reverse,
      by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨⟨mX - 1 - i₂.val, by omega⟩, ⟨mX - 1 - i₁.val, by omega⟩, p, hp0, hfm.reverse,
      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨⟨mY - 1 - j₂.val, by omega⟩, ⟨mY - 1 - j₁.val, by omega⟩, p, hp0, hfm.reverse,
      by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inl ⟨⟨mY - 1 - j₂.val, by omega⟩, ⟨mY - 1 - j₁.val, by omega⟩, p, hp0, hfm.reverse,
      by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨mX - 1 - i.val, by omega⟩, ⟨mY - 1 - j.val, by omega⟩,
      (mX : Int) - (mY : Int) - delta, hfc.rev, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨mX - 1 - i.val, by omega⟩, ⟨mY - 1 - j.val, by omega⟩,
      (mX : Int) - (mY : Int) - delta, hfc.rev, by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩)

theorem HasMinTargetDist.rev {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    (hmin : HasMinTargetDist X Y dstar) : HasMinTargetDist X.reverse Y.reverse dstar :=
  ⟨let ⟨v, hst, hd⟩ := hmin.1
   ⟨v.rev, by rw [pairAt_rev]; exact hst, by rw [vslotDist2_rev]; exact hd⟩,
   fun v hv => by
     have := hmin.2 v.rev (by rw [← pairAt_rev X Y v.rev, v.rev_invol]; exact hv)
     rwa [vslotDist2_rev] at this⟩

theorem ShellReach2.rev {mX mY q dstar : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u : PairPos mX mY} (hr : ShellReach2 X Y dstar u) : ShellReach2 X.reverse Y.reverse dstar u.rev := by
  induction hr with
  | shell a hnq hle =>
    exact ShellReach2.shell a.rev (by rw [pairAt_rev]; exact hnq) (by rw [vslotDist2_rev]; exact hle)
  | step a b _ he hnq ih =>
    exact ShellReach2.step a.rev b.rev ih he.rev (by rw [pairAt_rev]; exact hnq)

theorem TargetConn.rev {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (hc : TargetConn X Y u v) : TargetConn X.reverse Y.reverse u.rev v.rev := by
  induction hc with
  | refl h => exact TargetConn.refl _ (by rw [pairAt_rev]; exact h)
  | step _ he hw ih => exact TargetConn.step ih he.rev (by rw [pairAt_rev]; exact hw)

theorem TargetConn.dst_target {mX mY q : Nat} {X : MaskedWord mX q} {Y : MaskedWord mY q}
    {u v : PairPos mX mY} (hc : TargetConn X Y u v) : pairAt X Y v = .target := by
  induction hc with
  | refl h => exact h
  | step _ _ h => exact h

/-! ### Elementary Minimal-Witness Helper -/

private theorem exists_min_nat_aux (P : Nat → Prop) :
    ∀ (n : Nat), P n → ∃ k₀ : Nat, P k₀ ∧ ∀ k : Nat, P k → k₀ ≤ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k < n, P k
    · rcases hlt with ⟨k, hklt, hk⟩
      exact ih k hklt hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      exact Classical.byContradiction fun hnot => hlt ⟨k, by omega, hk⟩

theorem exists_min_nat {P : Nat → Prop} (h : ∃ n : Nat, P n) :
    ∃ k₀ : Nat, P k₀ ∧ ∀ k : Nat, P k → k₀ ≤ k := by
  rcases h with ⟨n, hn⟩
  exact exists_min_nat_aux P n hn

end WordOverlapProofs.Pair
