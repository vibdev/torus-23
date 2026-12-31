import Torus.Base
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Torus23

private theorem nonzeroModFive (a b : ℕ) : den a b % 5 ≠ 0 := by
  unfold den
  induction b with
  | zero =>
    rw [pow_zero, mul_one]
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  | succ b ih => rw [pow_succ, ← mul_assoc]; omega

-- Correct the residue of Sᵢ/2 by at most three extra powers of three.
private theorem shiftPower (a b : ℕ) :
    ∃ m : ℕ, 3^m ≤ 27 ∧ den a (b+m) % 5 = 3 := by
  have hn := nonzeroModFive a b
  unfold den at *
  have h : 2^a * 3^b % 5 = 1 ∨ 2^a * 3^b % 5 = 2 ∨
      2^a * 3^b % 5 = 3 ∨ 2^a * 3^b % 5 = 4 := by omega
  rcases h with h | h | h | h
  · exact ⟨1, by decide, by rw [pow_add, ← mul_assoc]; norm_num; omega⟩
  · exact ⟨2, by decide, by rw [pow_add, ← mul_assoc]; norm_num; omega⟩
  · exact ⟨0, by decide, h⟩
  · exact ⟨3, by decide, by rw [pow_add, ← mul_assoc]; norm_num; omega⟩

private theorem approachAt (s : Seq) (g : Good s) (x : V → ℝ) (hx : Close s x)
    (ε : ℝ) (hε : 0 < ε) (i : ℕ)
    (hi : 27 / ε < (i : ℝ))
    (ho : 0 < s.a i ∧ Odd (s.A i 1) ∧ Odd (s.A i 2)) :
    ∃ a b : ℕ, s.a i = a+1 ∧ s.b i ≤ b ∧ ∃ m n : ℤ,
      |(den a b : ℝ)*(x 1 + 1/5) - m - 1/10| < ε ∧
      |(den a b : ℝ)*(x 2 + 1/5) - n - 1/10| < ε := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero ho.1.ne'
  obtain ⟨r, hr, hmod⟩ := shiftPower a (s.b i)
  let h := den a (s.b i + r)
  have hpos : 0 < (h : ℝ) := by exact_mod_cast den_pos _ _
  have hs : 0 < (S s i : ℝ) := by exact_mod_cast S_pos _ _
  have ht : 0 < (S s (i+1) : ℝ) := by exact_mod_cast S_pos _ _
  have he : 2 * (h : ℝ) = 3^r * (S s i : ℝ) := by
    exact_mod_cast (show 2*h = 3^r * S s i from by
      unfold h S den
      rw [ha, pow_succ, pow_add]
      ring)
  have herr : (h : ℝ) * (1 / (S s (i+1) : ℝ)) < ε := by
    have hg : ((i : ℝ)+4) * S s i ≤ S s (i+1) := by exact_mod_cast g.growth i
    have hr' : (3 : ℝ)^r ≤ 27 := by exact_mod_cast hr
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ ht]
    calc
      (h : ℝ) ≤ 3^r * (S s i : ℝ) := by linarith
      _ ≤ 27 * (S s i : ℝ) := by gcongr
      _ < (ε * (i+4 : ℝ)) * S s i := by
        apply mul_lt_mul_of_pos_right _ hs
        linarith [(div_lt_iff₀ hε).mp hi]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg hε.le
  have hq : (h : ℝ) = 5 * ((h / 5 : ℕ) : ℝ) + 3 := by
    change h % 5 = 3 at hmod
    exact_mod_cast (show h = 5 * (h / 5) + 3 by omega)
  have coord (v : V) (hv : Odd (s.A i v)) :
      ∃ z : ℤ, |(h : ℝ)*(x v + 1/5) - z - 1/10| < ε := by
    obtain ⟨k, hk⟩ := ((show Odd (3 : ℤ) from ⟨1, by decide⟩).pow (n := r)).mul hv
    have hk' : (3 : ℝ)^r * s.A i v = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have ha' : (h : ℝ) * approx s i v = (k : ℝ) + 1/2 := by
      unfold approx
      field_simp
      linarith [congrArg (fun t : ℝ => t * s.A i v) he,
        congrArg (fun t : ℝ => t * S s i) hk']
    refine ⟨k + (h / 5 : ℕ) + 1, ?_⟩
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    rw [show (h : ℝ)*(x v + 1/5) - ((k : ℝ) + ((h / 5 : ℕ) : ℝ) + 1) =
        h * (x v - approx s i v) + 1/10 by linarith, add_sub_cancel_right,
      abs_mul, abs_of_pos hpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i v).1 hpos.le) herr
  obtain ⟨m, hm⟩ := coord 1 ho.2.1
  obtain ⟨n, hn⟩ := coord 2 ho.2.2
  exact ⟨a, s.b i + r, ha, Nat.le_add_right _ _, m, n, hm, hn⟩

theorem approach23_point (s : Seq) (g : Good s)
    (odd : ∀ i : ℕ, i % 6 = 4 → 0 < s.a i ∧ Odd (s.A i 1) ∧ Odd (s.A i 2))
    (large : ∀ k : ℕ, ∃ i, i % 6 = 4 ∧ k < i ∧ k < s.a i ∧ k < s.b i)
    (x : V → ℝ) (hx : Close s x) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ N < b ∧ ∃ m n : ℤ,
      |(den a b : ℝ)*(x 1 + 1/5) - m - 1/10| < ε ∧
      |(den a b : ℝ)*(x 2 + 1/5) - n - 1/10| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (27 / ε)
  obtain ⟨i, hmod, hi, ha, hb⟩ := large (M+N+1)
  have hi' : (M : ℝ) < i := by exact_mod_cast (show M < i by omega)
  obtain ⟨a, b, ha', hb', hit⟩ := approachAt s g x hx ε hε i (hM.trans hi') (odd i hmod)
  exact ⟨a, b, by omega, by omega, hit⟩

private theorem nearTenth {y L : ℝ} (h : |y - 1/10| < L - 1/10) : |y| < L := by
  rw [abs_lt] at *
  constructor <;> linarith

theorem approach23 (s : Seq) (g : Good s)
    (odd : ∀ i : ℕ, i % 6 = 4 → 0 < s.a i ∧ Odd (s.A i 1) ∧ Odd (s.A i 2))
    (x : V → ℝ) (hx : Close s x) (L : ℝ) (hL : 1/10 < L) :
    Hit (x 1 + 1/5) (x 2 + 1/5) L := by
  obtain ⟨N, hN⟩ := exists_nat_gt (27 / (L - 1/10))
  have hi : (N : ℝ) < ((6*N+4 : ℕ) : ℝ) := by
    exact_mod_cast (show N < 6*N+4 by omega)
  obtain ⟨a, b, _, _, m, n, hm, hn⟩ :=
    approachAt s g x hx (L - 1/10) (sub_pos.mpr hL) (6*N+4) (hN.trans hi) (odd _ (by omega))
  exact ⟨a, b, m, n, nearTenth hm, nearTenth hn⟩

theorem approach23_large (s : Seq) (g : Good s)
    (odd : ∀ i : ℕ, i % 6 = 4 → 0 < s.a i ∧ Odd (s.A i 1) ∧ Odd (s.A i 2))
    (large : ∀ k : ℕ, ∃ i, i % 6 = 4 ∧ k < i ∧ k < s.a i ∧ k < s.b i)
    (x : V → ℝ) (hx : Close s x) (L : ℝ) (hL : 1/10 < L) (k : ℕ) :
    ∃ a b : ℕ, k < a ∧ k < b ∧ ∃ m n : ℤ,
      |(den a b : ℝ)*(x 1 + 1/5) - m| < L ∧
      |(den a b : ℝ)*(x 2 + 1/5) - n| < L := by
  obtain ⟨a, b, ha, hb, m, n, hm, hn⟩ :=
    approach23_point s g odd large x hx (L - 1/10) (sub_pos.mpr hL) k
  exact ⟨a, b, ha, hb, m, n, nearTenth hm, nearTenth hn⟩

end Torus23
