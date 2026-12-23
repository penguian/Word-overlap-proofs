/-
  Purpose:
    Fine and Wilf's Periodicity Theorem (1965) for finite words.

  Main exports:
    - `HasPeriod`, `fine_wilf`
    - `hasPeriod_iff_overlapMatch`, `hasPeriod_mul`, `hasPeriod_eq_of_mod_eq`

  Key idea:
    Strong induction on `p + q` shifts the word by the smaller period `p` to
    replace `(p, q)` with `(p, q - p)`, preserving `gcd p q`.

  Zero external dependencies (Lean 4 core only), zero `sorry`, zero `axiom`.
-/
import WordOverlapProofs.Basic

namespace WordOverlapProofs

/-- `HasPeriod w p` means `w[p + j] = w[j]` for all `j` with `p + j < m`. -/
def HasPeriod {m q : Nat} (w : Word m q) (p : Nat) : Prop :=
  ∀ (j : Nat) (hj : p + j < m), w ⟨p + j, hj⟩ = w ⟨j, by omega⟩

/-- A word `w` has period `s.val` iff its self-overlap indicator at shift `s` is `true`. -/
theorem hasPeriod_iff_overlapMatch {m q : Nat} {w : Word m q} {s : Fin m} :
    HasPeriod w s.val ↔ overlapMatch w w s = true :=
  overlapMatch_eq_true_iff.symm

private theorem hasPeriod_zero {m q : Nat} (w : Word m q) : HasPeriod w 0 := by
  intro j hj
  simp

private theorem hasPeriod_add {m q : Nat} {w : Word m q} {p₁ p₂ : Nat}
    (h₁ : HasPeriod w p₁) (h₂ : HasPeriod w p₂) : HasPeriod w (p₁ + p₂) := by
  intro j hj
  have hstep1 : w ⟨p₁ + (p₂ + j), by omega⟩ = w ⟨p₂ + j, by omega⟩ := h₁ (p₂ + j) (by omega)
  have hstep2 : w ⟨p₂ + j, by omega⟩ = w ⟨j, by omega⟩ := h₂ j (by omega)
  have hidx : (⟨p₁ + p₂ + j, hj⟩ : Fin m) = ⟨p₁ + (p₂ + j), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]
  exact hstep1.trans hstep2

/-- Every natural-number multiple `k * p` of a period `p` is also a period of `w`. -/
theorem hasPeriod_mul {m q : Nat} {w : Word m q} {p : Nat}
    (hp : HasPeriod w p) (k : Nat) : HasPeriod w (k * p) := by
  induction k with
  | zero => simpa using hasPeriod_zero w
  | succ n ih =>
    have h := hasPeriod_add ih hp
    simpa [Nat.succ_mul] using h

private theorem hasPeriod_of_dvd {m q : Nat} {w : Word m q} {d p : Nat}
    (hd : HasPeriod w d) (hdvd : d ∣ p) : HasPeriod w p := by
  rcases hdvd with ⟨k, rfl⟩
  have h := hasPeriod_mul hd k
  simpa [Nat.mul_comm] using h

/-- Positions congruent modulo a period `p` of `w` carry equal letters. -/
theorem hasPeriod_eq_of_mod_eq {m q : Nat} {w : Word m q} {p : Nat}
    (hp : HasPeriod w p) (i j : Fin m) (hmod : i.val % p = j.val % p) :
    w i = w j := by
  have h_le : ∀ (a b : Fin m), a.val ≤ b.val → a.val % p = b.val % p → w b = w a := by
    intro a b hle hmod'
    have hdvd : p ∣ b.val - a.val := by
      have ha : p * (a.val / p) + a.val % p = a.val := Nat.div_add_mod a.val p
      have hb : p * (b.val / p) + b.val % p = b.val := Nat.div_add_mod b.val p
      refine ⟨b.val / p - a.val / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hper := hasPeriod_of_dvd hp hdvd
    have hidx : b = ⟨(b.val - a.val) + a.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hper a.val (by omega)
  by_cases hle : i.val ≤ j.val
  · exact (h_le i j hle hmod).symm
  · exact h_le j i (by omega) hmod.symm

private theorem fine_wilf_step {m α : Nat} {w : Word m α} {p q : Nat}
    (hp : HasPeriod w p) (hq : HasPeriod w q)
    (hp0 : 0 < p) (hlt : p < q) (hlen : p + q - Nat.gcd p q ≤ m)
    (ih : ∀ (m' : Nat) (w' : Word m' α) (p' q' : Nat),
      p' + q' < p + q → HasPeriod w' p' → HasPeriod w' q' →
      0 < p' → 0 < q' → p' + q' - Nat.gcd p' q' ≤ m' →
      HasPeriod w' (Nat.gcd p' q')) :
    HasPeriod w (Nat.gcd p q) := by
  let d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp0
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right p q
  have hd_le_p : d ≤ p := Nat.le_of_dvd hp0 hd_dvd_p
  have hd_dvd_sub : d ∣ (q - p) := Nat.dvd_sub hd_dvd_q hd_dvd_p
  have hd_le_sub : d ≤ q - p := Nat.le_of_dvd (by omega) hd_dvd_sub
  have h2p_le : 2 * p ≤ m := by omega
  let w' : Word (m - p) α := fun i => w ⟨i.val + p, by omega⟩
  have hw'p : HasPeriod w' p := by
    intro j hj
    simp only [w']
    have h1 := hp (j + p) (by omega)
    have ha : (⟨p + j + p, by omega⟩ : Fin m) = ⟨p + (j + p), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, h1]
  have hw'q : HasPeriod w' (q - p) := by
    intro j hj
    simp only [w']
    have h2 := hp j (by omega)
    have ha : (⟨q - p + j + p, by omega⟩ : Fin m) = ⟨q + j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hb : w ⟨q + j, by omega⟩ = w ⟨j, by omega⟩ := hq j (by omega)
    have hc : (⟨p + j, by omega⟩ : Fin m) = ⟨j + p, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hb, ← h2, hc]
  have hgcd_sub : Nat.gcd p (q - p) = d := Nat.gcd_sub_self_right (by omega)
  have hlen_sub : p + (q - p) - Nat.gcd p (q - p) ≤ m - p := by
    change p + (q - p) - Nat.gcd p (q - p) ≤ m - p
    rw [hgcd_sub]
    omega
  have hw'd : HasPeriod w' d := by
    rw [← hgcd_sub]
    exact ih (m - p) w' p (q - p) (by omega) hw'p hw'q hp0 (by omega) hlen_sub
  intro j hj
  by_cases hjp : p ≤ j
  · have h1 := hw'd (j - p) (by omega)
    simp only [w'] at h1
    have ha : (⟨d + (j - p) + p, by omega⟩ : Fin m) = ⟨d + j, hj⟩ :=
      Fin.ext (by dsimp; omega)
    have hb : (⟨j - p + p, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha, hb] at h1
    exact h1
  · by_cases hdj : p ≤ d + j
    · have h1 : w ⟨p + j, by omega⟩ = w ⟨j, by omega⟩ := hp j (by omega)
      have hd_dvd_pd : d ∣ (p - d) := Nat.dvd_sub hd_dvd_p (Nat.dvd_refl d)
      have hw'pd := hasPeriod_of_dvd hw'd hd_dvd_pd
      have h2 := hw'pd (d + j - p) (by omega)
      simp only [w'] at h2
      have ha : (⟨(p - d) + (d + j - p) + p, by omega⟩ : Fin m) = ⟨p + j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hb : (⟨d + j - p + p, by omega⟩ : Fin m) = ⟨d + j, hj⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha, hb] at h2
      exact h2.symm.trans h1
    · have h1 : w ⟨p + (d + j), by omega⟩ = w ⟨d + j, hj⟩ := hp (d + j) (by omega)
      have h2 : w ⟨p + j, by omega⟩ = w ⟨j, by omega⟩ := hp j (by omega)
      have h3 := hw'd j (by omega)
      simp only [w'] at h3
      have ha : (⟨d + j + p, by omega⟩ : Fin m) = ⟨p + (d + j), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hb : (⟨j + p, by omega⟩ : Fin m) = ⟨p + j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha, hb] at h3
      exact h1.symm.trans (h3.trans h2)

private theorem fine_wilf_aux :
    ∀ (s m α : Nat) (w : Word m α) (p q : Nat),
      p + q ≤ s → HasPeriod w p → HasPeriod w q →
      0 < p → 0 < q → p + q - Nat.gcd p q ≤ m →
      HasPeriod w (Nat.gcd p q) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m α w p q hs hp hq hp0 hq0 hlen
    by_cases heq : p = q
    · subst heq
      simpa [Nat.gcd_self] using hp
    · by_cases hlt : p < q
      · exact fine_wilf_step hp hq hp0 hlt hlen fun m' w' p' q' hlt' =>
          ih (p' + q') (by omega) m' α w' p' q' (Nat.le_refl _)
      · have hgt : q < p := by omega
        have hcomm : Nat.gcd q p = Nat.gcd p q := Nat.gcd_comm q p
        have hlen' : q + p - Nat.gcd q p ≤ m := by
          simpa [hcomm, Nat.add_comm] using hlen
        rw [← hcomm]
        exact fine_wilf_step hq hp hq0 hgt hlen' fun m' w' p' q' hlt' =>
          ih (p' + q') (by omega) m' α w' p' q' (Nat.le_refl _)

/-- **Fine and Wilf's Periodicity Theorem (1965)**:
    If a word `w` of length `m` has positive periods `p` and `q`, and
    `m ≥ p + q - gcd p q`, then `w` has period `gcd p q`. -/
theorem fine_wilf {m α : Nat} {w : Word m α} {p q : Nat}
    (hp : HasPeriod w p) (hq : HasPeriod w q)
    (hp0 : 0 < p) (hq0 : 0 < q) (hlen : p + q - Nat.gcd p q ≤ m) :
    HasPeriod w (Nat.gcd p q) :=
  fine_wilf_aux (p + q) m α w p q (Nat.le_refl _) hp hq hp0 hq0 hlen

end WordOverlapProofs
