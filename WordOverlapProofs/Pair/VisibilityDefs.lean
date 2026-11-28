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

theorem fullMatch1_of_dvd {m q : Nat} {X : PWord m q} {d p : Nat}
    (hd : FullMatch1 X d) (hdvd : d ∣ p) : FullMatch1 X p := by
  rw [fullMatch1_iff_hasPeriod] at hd ⊢
  exact hasPeriod_of_dvd hd hdvd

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

theorem blocks1_not_qmark_right {m q : Nat} {X : PWord m q} {c : Fin q} {s : Nat}
    (hb : Blocks1 X c s) {j : Nat} (hj : j + s < m) : X ⟨j + s, hj⟩ ≠ .qmark :=
  (hb.2.2.1 j hj).2.1

theorem blocks1_pair_rel {m q : Nat} {X : PWord m q} {c : Fin q} {s : Nat}
    (hb : Blocks1 X c s) {j : Nat} (hj : j + s < m) :
    X ⟨j, by omega⟩ = X ⟨j + s, hj⟩ ∨
      (X ⟨j, by omega⟩ = .star ∧ X ⟨j + s, hj⟩ = .col c) ∨
      (X ⟨j, by omega⟩ = .col c ∧ X ⟨j + s, hj⟩ = .star) :=
  (hb.2.2.1 j hj).2.2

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
