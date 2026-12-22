/-
  Core definitions and helper lemmas for the pure-word visibility-horizon
  framework (`1H`, `C_center`, `2H_min`, and `d* = 0`).
  Zero external dependencies (Lean 4 core only).
-/
import WordOverlapProofs.Basic
import WordOverlapProofs.FineWilf

namespace WordOverlapProofs.Pair

/-- Partial-word alphabet over `q` colours together with `*` (`star`) and `?` (`qmark`). -/
inductive Sym (q : Nat) where
  | col (c : Fin q)
  | star
  | qmark
  deriving DecidableEq

/-- A length-`m` partial word over `Sym q`. -/
abbrev PWord (m q : Nat) := Fin m → Sym q

/-- Inject `Sym q` into `Fin (q + 2)`. -/
def Sym.toFin {q : Nat} : Sym q → Fin (q + 2)
  | .col c => ⟨c.val, by omega⟩
  | .star => ⟨q, by omega⟩
  | .qmark => ⟨q + 1, by omega⟩

theorem Sym.toFin_injective {q : Nat} {a b : Sym q} (h : a.toFin = b.toFin) : a = b := by
  cases a with
  | col c₁ =>
    have hc₁ := c₁.isLt
    cases b with
    | col c₂ =>
      simp only [Sym.toFin, Fin.mk.injEq] at h
      exact congrArg Sym.col (Fin.ext h)
    | star =>
      simp only [Sym.toFin, Fin.mk.injEq] at h
      omega
    | qmark =>
      simp only [Sym.toFin, Fin.mk.injEq] at h
      omega
  | star =>
    cases b with
    | col c₂ =>
      have hc₂ := c₂.isLt
      simp only [Sym.toFin, Fin.mk.injEq] at h
      omega
    | star => rfl
    | qmark =>
      simp only [Sym.toFin, Fin.mk.injEq] at h
      omega
  | qmark =>
    cases b with
    | col c₂ =>
      have hc₂ := c₂.isLt
      simp only [Sym.toFin, Fin.mk.injEq] at h
      omega
    | star =>
      simp only [Sym.toFin, Fin.mk.injEq] at h
      omega
    | qmark => rfl

theorem Sym.col_inj {q : Nat} {c₁ c₂ : Fin q} (h : (Sym.col c₁ : Sym q) = .col c₂) : c₁ = c₂ := by
  cases h; rfl

theorem Sym.star_ne_col {q : Nat} {c : Fin q} (h : (Sym.star : Sym q) = .col c) : False := by
  cases h

theorem Sym.col_ne_star {q : Nat} {c : Fin q} (h : (Sym.col c : Sym q) = .star) : False := by
  cases h

/-- Embed a partial word `PWord m q` as a total word `Word m (q + 2)`. -/
def PWord.toWord {m q : Nat} (X : PWord m q) : Word m (q + 2) :=
  fun i => (X i).toFin

/-- Distance of slot `i` to the nearest end of a length-`m` word. -/
def slotDist (m : Nat) (i : Fin m) : Nat :=
  min i.val (m - 1 - i.val)

/-- Reverse a partial word of length `m`. -/
def PWord.reverse {m q : Nat} (X : PWord m q) : PWord m q :=
  fun i => X ⟨m - 1 - i.val, by omega⟩

theorem PWord.reverse_reverse {m q : Nat} (X : PWord m q) :
    X.reverse.reverse = X := by
  funext i
  simp only [PWord.reverse]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem slotDist_reverse {m : Nat} (i : Fin m) :
    slotDist m ⟨m - 1 - i.val, by omega⟩ = slotDist m i := by
  dsimp [slotDist]
  omega

/-! ### Single-Word Definitions and Periodicity Bridge -/

/-- Exact full-match self-shift `XX(p)`: `X[j] = X[j + p]` for all `0 ≤ j` with `j + p < m`. -/
def FullMatch1 {m q : Nat} (X : PWord m q) (p : Nat) : Prop :=
  ∀ (j : Nat) (hj : j + p < m), X ⟨j, by omega⟩ = X ⟨j + p, hj⟩

theorem fullMatch1_iff_hasPeriod {m q : Nat} (X : PWord m q) (p : Nat) :
    FullMatch1 X p ↔ HasPeriod X.toWord p := by
  constructor
  · intro h j hj
    have heq := h j (by omega)
    have hidx : (⟨p + j, hj⟩ : Fin m) = ⟨j + p, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact (congrArg Sym.toFin heq).symm
  · intro h j hj
    have heq := h j (by omega)
    have hidx : (⟨p + j, by omega⟩ : Fin m) = ⟨j + p, hj⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at heq
    exact Sym.toFin_injective heq.symm

theorem fullMatch1_fine_wilf {m q : Nat} {X : PWord m q} {p r : Nat}
    (hp : FullMatch1 X p) (hr : FullMatch1 X r)
    (hp0 : 0 < p) (hr0 : 0 < r) (hlen : p + r - Nat.gcd p r ≤ m) :
    FullMatch1 X (Nat.gcd p r) := by
  rw [fullMatch1_iff_hasPeriod] at hp hr ⊢
  exact fine_wilf hp hr hp0 hr0 hlen

theorem FullMatch1.reverse {m q p : Nat} {X : PWord m q} (hfm : FullMatch1 X p) :
    FullMatch1 X.reverse p := by
  intro j hj
  dsimp [PWord.reverse]
  have heq := hfm (m - 1 - (j + p)) (by omega)
  have h1 : (⟨m - 1 - (j + p) + p, by omega⟩ : Fin m) = ⟨m - 1 - j, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1] at heq
  exact heq.symm

/-- Self-shift `XX(s)` blocks colour `c` in `X` (`0 < s < m`, `?`-free window,
    all pairs either equal or `(*, c)`/`(c, *)`, and at least one `(*, c)`/`(c, *)` pair). -/
def Blocks1 {m q : Nat} (X : PWord m q) (c : Fin q) (s : Nat) : Prop :=
  0 < s ∧ s < m ∧
    (∀ (j : Nat) (hj : j + s < m),
      X ⟨j, by omega⟩ ≠ .qmark ∧
      X ⟨j + s, hj⟩ ≠ .qmark ∧
      (X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ ∨
        (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
        (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star))) ∧
    (∃ (j : Nat) (hj : j + s < m),
      (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
      (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star))

theorem blocks1_not_qmark_left {m q : Nat} {X : PWord m q} {c : Fin q} {s : Nat}
    (hb : Blocks1 X c s) {j : Nat} (hj : j + s < m) : X ⟨j, by omega⟩ ≠ .qmark :=
  (hb.2.2.1 j hj).1

theorem blocks1_pair_rel {m q : Nat} {X : PWord m q} {c : Fin q} {s : Nat}
    (hb : Blocks1 X c s) {j : Nat} (hj : j + s < m) :
    X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ ∨
      (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
      (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star) :=
  (hb.2.2.1 j hj).2.2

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
    exact hw.symm.imp And.symm And.symm

/-- Minimum star boundary distance in a single word. -/
def HasMinStarDist1 {m q : Nat} (X : PWord m q) (dstar : Nat) : Prop :=
  (∃ u : Fin m, X u = .star ∧ slotDist m u = dstar) ∧
  (∀ u : Fin m, X u = .star → dstar ≤ slotDist m u)

/-- Visibility reachability of slot `u` to the boundary shell `slotDist ≤ dstar` in `G_{F(X)}`. -/
inductive Reach1 {m q : Nat} (X : PWord m q) (dstar : Nat) : Fin m → Prop where
  | shell (u : Fin m) : X u ≠ .qmark → slotDist m u ≤ dstar → Reach1 X dstar u
  | stepRight (u : Fin m) (p : Nat) (hp0 : 0 < p) (hfm : FullMatch1 X p) (hbound : u.val + p < m) :
      Reach1 X dstar u → X ⟨u.val + p, hbound⟩ ≠ .qmark → Reach1 X dstar ⟨u.val + p, hbound⟩
  | stepLeft (u : Fin m) (p : Nat) (hp0 : 0 < p) (hfm : FullMatch1 X p) (hbound : p ≤ u.val) :
      Reach1 X dstar u → X ⟨u.val - p, by omega⟩ ≠ .qmark → Reach1 X dstar ⟨u.val - p, by omega⟩

/-! ### Two-Word Definitions -/

/-- Disjoint union of slot indices of `X` (`Fin mX`) and `Y` (`Fin mY`). -/
abbrev VSlot (mX mY : Nat) := Fin mX ⊕ Fin mY

def pairAt {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) : VSlot mX mY → Sym q
  | .inl i => X i
  | .inr j => Y j

def vslotDist2 (mX mY : Nat) : VSlot mX mY → Nat
  | .inl i => slotDist mX i
  | .inr j => slotDist mY j

def HasMinStarDist2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : Prop :=
  (∃ u : VSlot mX mY, pairAt X Y u = .star ∧ vslotDist2 mX mY u = dstar) ∧
  (∀ u : VSlot mX mY, pairAt X Y u = .star → dstar ≤ vslotDist2 mX mY u)

/-- Signed cross-shift exact full match `S(delta)`: aligns `X[x]` with `Y[y]` where `(x : Int) - delta = y`.
    Excludes `delta = 0` when `mX = mY`. -/
def FullMatchCross {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (delta : Int) : Prop :=
  (mX = mY → delta ≠ 0) ∧
  ∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) → X ⟨x, hx⟩ = Y ⟨y, hy⟩

/-- Signed cross-shift `S(delta)` blocks colour `c`. -/
def BlocksCross {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (c : Fin q) (delta : Int) : Prop :=
  (∀ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) →
      X ⟨x, hx⟩ ≠ .qmark ∧
      Y ⟨y, hy⟩ ≠ .qmark ∧
      (X ⟨x, hx⟩ = Y ⟨y, hy⟩ ∨
        (X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
        (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star))) ∧
  (∃ (x : Nat) (hx : x < mX) (y : Nat) (hy : y < mY),
    (x : Int) - delta = (y : Int) ∧
      ((X ⟨x, hx⟩ = .star ∧ Y ⟨y, hy⟩ = .col c) ∨
       (X ⟨x, hx⟩ = .col c ∧ Y ⟨y, hy⟩ = .star)))

/-- Colour `c` admits a blocking shift in `(X, Y)`. -/
def Blocks2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (c : Fin q) : Prop :=
  (∃ s, Blocks1 X c s) ∨ (∃ s, Blocks1 Y c s) ∨ (∃ delta : Int, BlocksCross X Y c delta)

/-- Undirected exact full-match edge in `G_{F(W)}`. -/
def FullMatchEdge {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (u v : VSlot mX mY) : Prop :=
  (∃ (i₁ i₂ : Fin mX) (p : Nat), 0 < p ∧ FullMatch1 X p ∧ i₂.val = i₁.val + p ∧
    ((u = .inl i₁ ∧ v = .inl i₂) ∨ (u = .inl i₂ ∧ v = .inl i₁))) ∨
  (∃ (j₁ j₂ : Fin mY) (p : Nat), 0 < p ∧ FullMatch1 Y p ∧ j₂.val = j₁.val + p ∧
    ((u = .inr j₁ ∧ v = .inr j₂) ∨ (u = .inr j₂ ∧ v = .inr j₁))) ∨
  (∃ (i : Fin mX) (j : Fin mY) (delta : Int), FullMatchCross X Y delta ∧
    (i.val : Int) - delta = (j.val : Int) ∧
    ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)))

/-- Visibility reachability of slot `u` to the shell `{vslotDist2 ≤ dstar}` via non-`?` slots in `G_F`. -/
inductive Reach2 {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (dstar : Nat) : VSlot mX mY → Prop where
  | shell (u : VSlot mX mY) : pairAt X Y u ≠ .qmark → vslotDist2 mX mY u ≤ dstar → Reach2 X Y dstar u
  | step (u v : VSlot mX mY) : Reach2 X Y dstar u → FullMatchEdge X Y u v →
      pairAt X Y v ≠ .qmark → Reach2 X Y dstar v

/-- Connectivity inside `S = {u : pairAt X Y u = .star}` through `G_F`. -/
inductive StarConn {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) :
    VSlot mX mY → VSlot mX mY → Prop where
  | refl (u : VSlot mX mY) : pairAt X Y u = .star → StarConn X Y u u
  | step {u v w : VSlot mX mY} : StarConn X Y u v → FullMatchEdge X Y v w →
      pairAt X Y w = .star → StarConn X Y u w

/-! ### Shared Swap and Reversal Primitives -/

/-- Swap the word sides of a slot (`Fin mX ⊕ Fin mY ↦ Fin mY ⊕ Fin mX`). -/
def VSlot.swap {mX mY : Nat} : VSlot mX mY → VSlot mY mX
  | .inl i => .inr i
  | .inr j => .inl j

@[simp]
theorem VSlot.swap_invol {mX mY : Nat} (u : VSlot mX mY) : u.swap.swap = u := by
  cases u <;> rfl

theorem pairAt_swap {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (u : VSlot mX mY) :
    pairAt Y X u.swap = pairAt X Y u := by
  cases u <;> rfl

theorem vslotDist2_swap {mX mY : Nat} (u : VSlot mX mY) :
    vslotDist2 mY mX u.swap = vslotDist2 mX mY u := by
  cases u <;> rfl

theorem FullMatchCross.swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (hfc : FullMatchCross X Y delta) : FullMatchCross Y X (-delta) :=
  ⟨fun heq hd0 => hfc.1 heq.symm (by omega),
   fun y hy x hx hrel => (hfc.2 x hx y hy (by omega)).symm⟩

theorem FullMatchEdge.symm {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : FullMatchEdge X Y u v) : FullMatchEdge X Y v u := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, hp⟩ | ⟨j₁, j₂, p, hp0, hfm, hj, hp⟩ |
      ⟨i, j, delta, hfc, hrel, hp⟩
  · exact Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, hp.symm.imp And.symm And.symm⟩
  · exact Or.inr (Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, hp.symm.imp And.symm And.symm⟩)
  · exact Or.inr (Or.inr ⟨i, j, delta, hfc, hrel, hp.symm.imp And.symm And.symm⟩)

theorem FullMatchEdge.swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : FullMatchEdge X Y u v) : FullMatchEdge Y X u.swap v.swap := by
  rcases h with ⟨i₁, i₂, p, hp0, hfm, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j₁, j₂, p, hp0, hfm, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, delta, hfc, hrel, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inl ⟨i₁, i₂, p, hp0, hfm, hi, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨j₁, j₂, p, hp0, hfm, hj, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inr ⟨j, i, -delta, hfc.swap, by omega, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨j, i, -delta, hfc.swap, by omega, Or.inl ⟨rfl, rfl⟩⟩)

theorem HasMinStarDist2.swap {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 Y X dstar :=
  ⟨let ⟨v, hst, hd⟩ := hmin.1
   ⟨v.swap, by rw [pairAt_swap]; exact hst, by rw [vslotDist2_swap]; exact hd⟩,
   fun v hv => by
     have := hmin.2 v.swap (by rw [pairAt_swap Y X]; exact hv)
     rwa [vslotDist2_swap] at this⟩

theorem Reach2.swap {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u : VSlot mX mY} (hr : Reach2 X Y dstar u) : Reach2 Y X dstar u.swap := by
  induction hr with
  | shell a hnq hle =>
    exact Reach2.shell a.swap (by rw [pairAt_swap]; exact hnq) (by rw [vslotDist2_swap]; exact hle)
  | step a b _ he hnq ih =>
    exact Reach2.step a.swap b.swap ih he.swap (by rw [pairAt_swap]; exact hnq)

theorem StarConn.swap {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (hc : StarConn X Y u v) : StarConn Y X u.swap v.swap := by
  induction hc with
  | refl h => exact StarConn.refl _ (by rw [pairAt_swap]; exact h)
  | step _ he hw ih => exact StarConn.step ih he.swap (by rw [pairAt_swap]; exact hw)

/-- Reverse a slot index within its own word. -/
def VSlot.rev {mX mY : Nat} : VSlot mX mY → VSlot mX mY
  | .inl i => .inl ⟨mX - 1 - i.val, by omega⟩
  | .inr j => .inr ⟨mY - 1 - j.val, by omega⟩

@[simp]
theorem VSlot.rev_invol {mX mY : Nat} (u : VSlot mX mY) : u.rev.rev = u := by
  cases u with
  | inl i => exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  | inr j => exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

theorem pairAt_rev {mX mY q : Nat} (X : PWord mX q) (Y : PWord mY q) (u : VSlot mX mY) :
    pairAt X.reverse Y.reverse u.rev = pairAt X Y u := by
  cases u with
  | inl i =>
    change X ⟨mX - 1 - (mX - 1 - i.val), _⟩ = X i
    exact congrArg X (Fin.ext (by dsimp; omega))
  | inr j =>
    change Y ⟨mY - 1 - (mY - 1 - j.val), _⟩ = Y j
    exact congrArg Y (Fin.ext (by dsimp; omega))

theorem vslotDist2_rev {mX mY : Nat} (u : VSlot mX mY) :
    vslotDist2 mX mY u.rev = vslotDist2 mX mY u := by
  cases u <;> exact slotDist_reverse _

theorem FullMatchCross.rev {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {delta : Int} (hfc : FullMatchCross X Y delta) :
    FullMatchCross X.reverse Y.reverse ((mX : Int) - (mY : Int) - delta) :=
  ⟨fun heq hd0 => hfc.1 heq (by omega),
   fun x hx y hy hrel => hfc.2 (mX - 1 - x) (by omega) (mY - 1 - y) (by omega) (by omega)⟩

theorem FullMatchEdge.rev {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (h : FullMatchEdge X Y u v) :
    FullMatchEdge X.reverse Y.reverse u.rev v.rev := by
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

theorem HasMinStarDist2.rev {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    (hmin : HasMinStarDist2 X Y dstar) : HasMinStarDist2 X.reverse Y.reverse dstar :=
  ⟨let ⟨v, hst, hd⟩ := hmin.1
   ⟨v.rev, by rw [pairAt_rev]; exact hst, by rw [vslotDist2_rev]; exact hd⟩,
   fun v hv => by
     have := hmin.2 v.rev (by rw [← pairAt_rev X Y v.rev, v.rev_invol]; exact hv)
     rwa [vslotDist2_rev] at this⟩

theorem Reach2.rev {mX mY q dstar : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u : VSlot mX mY} (hr : Reach2 X Y dstar u) : Reach2 X.reverse Y.reverse dstar u.rev := by
  induction hr with
  | shell a hnq hle =>
    exact Reach2.shell a.rev (by rw [pairAt_rev]; exact hnq) (by rw [vslotDist2_rev]; exact hle)
  | step a b _ he hnq ih =>
    exact Reach2.step a.rev b.rev ih he.rev (by rw [pairAt_rev]; exact hnq)

theorem StarConn.rev {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (hc : StarConn X Y u v) : StarConn X.reverse Y.reverse u.rev v.rev := by
  induction hc with
  | refl h => exact StarConn.refl _ (by rw [pairAt_rev]; exact h)
  | step _ he hw ih => exact StarConn.step ih he.rev (by rw [pairAt_rev]; exact hw)

theorem StarConn.dst_star {mX mY q : Nat} {X : PWord mX q} {Y : PWord mY q}
    {u v : VSlot mX mY} (hc : StarConn X Y u v) : pairAt X Y v = .star := by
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
