import Torus.Spec

namespace Torus23

theorem reaches (s : Seq) (g : Cert s) (i : ℕ) :
    (i+1)/2 ≤ s.a i ∧ i/2 ≤ s.b i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨R, hR, h⟩ := g.update i
    split at h <;> omega

private theorem scaled_close (s : Seq) (g : Cert s) (x : V → ℝ) (hx : Close s x)
    (a b i : ℕ) (ha : a < s.a i) (hb : b < s.b i) (v : V) :
    let z := (den (s.a i - a) (s.b i - b) : ℝ) * (den a b * x v) - s.A i v
    |z| ≤ 1/4 ∧ (u i = v → z ≤ 0) ∧ (u i ≠ v → 0 ≤ z) := by
  have factor : den (s.a i - a) (s.b i - b) * den a b = S s i := by
    unfold S den
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add,
      Nat.sub_add_cancel ha.le, Nat.sub_add_cancel hb.le]
  have hp : 0 < (S s i : ℝ) := by exact_mod_cast S_pos s i
  have hq : 0 < (S s (i+1) : ℝ) := by exact_mod_cast S_pos s (i+1)
  have growth : 4 * (S s i : ℝ) ≤ S s (i+1) := by
    exact_mod_cast (Nat.mul_le_mul_right (S s i) (show 4 ≤ i+4 by omega)).trans (g.growth i)
  have err : (S s i : ℝ) * x v - s.A i v = S s i * (x v - approx s i v) := by
    unfold approx
    field_simp
  dsimp only
  rw [← mul_assoc, ← Nat.cast_mul, factor, err]
  obtain ⟨he, hl, hu⟩ := hx i v
  refine ⟨?_, fun h => mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (hl h)),
    fun h => mul_nonneg hp.le (sub_nonneg.mpr (hu h))⟩
  rw [abs_mul, abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left he hp.le).trans
  rw [← mul_div_assoc, div_le_div_iff₀ hq (by norm_num)]
  linarith

theorem witness23 (s : Seq) (g : Cert s) (x : V → ℝ) (hx : Close s x) (a b : ℕ) :
    Nonempty (Witness x (den a b)) := by
  have ex : ∃ i, a < s.a i ∧ b < s.b i := by
    refine ⟨2*(a+b+1), ?_⟩
    have := reaches s g (2*(a+b+1))
    omega
  obtain ⟨ha, hb⟩ := Nat.find_spec ex
  have first : ∀ i < Nat.find ex, ¬ (a < s.a i ∧ b < s.b i) := fun _ => Nat.find_min ex
  cases h : Nat.find ex with
  | zero =>
    rw [h, g.start.1] at ha
    omega
  | succ j =>
    rw [h] at ha hb first
    have prev := first j (by omega)
    have d₁ : u (j+1) ≠ u j := by simp only [u, ne_eq, Fin.mk.injEq]; omega
    have d₂ : u (j+1) ≠ u (j+1+1) := by simp only [u, ne_eq, Fin.mk.injEq]; omega
    have d₃ : u j ≠ u (j+1+1) := by simp only [u, ne_eq, Fin.mk.injEq]; omega
    have err := scaled_close s g x hx a b (j+1) ha hb
    obtain ⟨R, hR, update⟩ := g.update j
    split at update
    · rename_i hj
      refine ⟨⟨u (j+1), u j, u (j+1+1), ⟨d₁, d₂, d₃⟩,
        s.a (j+1)-a, s.b (j+1)-b, by omega, by omega, s.A (j+1), ?_, ?_, err⟩⟩
      · intro v
        have hf := g.fresh j v
        rw [ite_eq_left hj] at hf
        exact dvd_trans (pow_dvd_pow _ (by omega)) hf
      · intro v
        exact dvd_trans (pow_dvd_pow _ (by omega)) (g.odd (j+1) (by omega) v)
    · rename_i hj
      refine ⟨⟨u (j+1), u (j+1+1), u j, ⟨d₂, d₁, d₃.symm⟩,
        s.a (j+1)-a, s.b (j+1)-b, by omega, by omega, s.A (j+1), ?_, ?_, err⟩⟩
      · intro v
        exact dvd_trans (pow_dvd_pow _ (by omega)) (g.even (j+1) (by omega) v)
      · intro v
        have hf := g.fresh j v
        rw [ite_eq_right hj] at hf
        exact dvd_trans (pow_dvd_pow _ (by omega)) hf

end Torus23
