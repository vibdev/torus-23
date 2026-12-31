import Torus.Base

namespace Torus23

-- A power whose first nonzero digit above 1 is exactly 1.
private theorem firstDigit (p s : ℕ)
    (hp : (p = 2 ∧ s = 3) ∨ (p = 3 ∧ s = 2)) (n : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∃ t : ℤ,
      (s : ℤ)^e = 1 + (p : ℤ)^(n+4) * (1 + p*t) := by
  induction n with
  | zero =>
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨4, by decide, 2, by norm_num⟩
    · refine ⟨54, by decide, ((2:ℤ)^54 - 1) / 243, ?_⟩
      norm_num
  | succ n ih =>
    obtain ⟨e, he, t, ht⟩ := ih
    refine ⟨e*p, Nat.mul_pos he (by omega), ?_⟩
    rw [pow_mul, ht, show n.succ + 4 = n + 4 + 1 by omega, pow_succ]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨t + 2^(n+2) * (1+2*t)^2, ?_⟩
      push_cast
      ring
    · refine ⟨t + 3^(n+3) * (1+3*t)^2 + 3^(2*n+6) * (1+3*t)^3, ?_⟩
      push_cast
      ring

-- Each further multiplication adds one to the digit being corrected.
private theorem addDigits (p d x y q t : ℤ) (hd : p ∣ d)
    (hx : x = 1 + d * (1 + p*t)) (hy : y = 1 + d*q) (j : ℕ) :
    ∃ z : ℤ, x^j * y = 1 + d * (q + j + p*z) := by
  obtain ⟨a, rfl⟩ := hd
  induction j with
  | zero => exact ⟨0, by simp [hy]⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + t + a * (1+p*t) * (q+j+p*z), ?_⟩
    rw [pow_succ', mul_assoc, hz, hx]
    push_cast
    ring

private theorem liftDigits (p s n : ℕ) (B : ℤ)
    (hp : (p=2 ∧ s=3) ∨ (p=3 ∧ s=2)) (hb : (p:ℤ)^4 ∣ B) :
    ∀ b : ℕ, ∃ R : ℕ, (n = 0 ∨ b ≤ R) ∧
      (p:ℤ)^(n+4) ∣ (s:ℤ)^R * (1-B) - 1 := by
  induction n with
  | zero =>
    intro b
    exact ⟨0, Or.inl rfl, by simpa using dvd_neg.mpr hb⟩
  | succ n ih =>
    intro b
    obtain ⟨R, _, q, hq⟩ := ih 0
    obtain ⟨e, he, t, ht⟩ := firstDigit p s hp n
    have digit : ∃ j : ℕ, b ≤ j ∧ (p : ℤ) ∣ q + j := by
      refine ⟨b + ((-q - b) % p).toNat, by omega, ?_⟩
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨j, hj, k, hk⟩ := digit
    have hd : (p:ℤ) ∣ (p:ℤ)^(n+4) := dvd_pow_self _ (by omega)
    obtain ⟨z, hz⟩ := addDigits _ _ _ ((s:ℤ)^R * (1-B)) q _ hd ht
      (by rw [← hq]; ring) j
    refine ⟨e*j+R, Or.inr (hj.trans ((Nat.le_mul_of_pos_left j he).trans
      (Nat.le_add_right _ _))), k+z, ?_⟩
    rw [pow_add, pow_mul, mul_assoc, hz, hk,
      show n.succ + 4 = n + 4 + 1 by omega, pow_succ]
    ring

theorem lift23 (p s N bound : ℕ) (B : ℤ)
    (hp : (p=2 ∧ s=3) ∨ (p=3 ∧ s=2)) (hb : (p:ℤ)^4 ∣ B) :
    ∃ R : ℕ, bound ≤ R ∧ (p:ℤ)^N ∣ (s:ℤ)^R * (1-B) - 1 := by
  obtain ⟨R, hR, hd⟩ := liftDigits p s (N+1) B hp hb bound
  exact ⟨R, by omega, dvd_trans (pow_dvd_pow _ (by omega)) hd⟩

end Torus23
