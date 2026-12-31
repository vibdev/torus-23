import Torus.Base
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Torus23
noncomputable section

variable {s : Seq}

private theorem positiveS (s : Seq) (i : ℕ) : 0 < (S s i : ℝ) := by
  exact_mod_cast S_pos s i

private theorem growS (g : Good s) (i : ℕ) :
    ((i : ℝ) + 4) * S s i ≤ S s (i+1) := by
  exact_mod_cast g.growth i

private theorem increment (g : Good s) (i : ℕ) (v : V) :
    approx s (i+1) v = approx s i v +
      ((bit (i+1) v : ℝ) - bit i v) * (1 / S s (i+1)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (g.step i v)
  push_cast at h
  have h₀ := positiveS s i
  have h₁ := positiveS s (i+1)
  unfold approx
  field_simp
  linarith

-- At each step the old bit determines which endpoint stays fixed.
private theorem coordinate (g : Good s) (v : V) :
    ∃ y : ℝ, ∀ i, |y - approx s i v| ≤ 1 / (S s (i+1) : ℝ) ∧
      (u i = v → y ≤ approx s i v) ∧ (u i ≠ v → approx s i v ≤ y) := by
  let w (i : ℕ) : ℝ := 1 / S s i
  let L (i : ℕ) := approx s i v - bit i v * w i
  let H (i : ℕ) := L i + w i
  have wp (i : ℕ) : 0 < w i := one_div_pos.mpr (positiveS s i)
  have step (i : ℕ) : L (i+1) = approx s i v - bit i v * w (i+1) := by
    unfold L w
    rw [increment g]
    ring
  have nest (i : ℕ) : L i ≤ L (i+1) ∧ H (i+1) ≤ H i := by
    have hw : w (i+1) ≤ w i := by
      apply one_div_le_one_div_of_le (positiveS s i)
      nlinarith [growS g i, positiveS s i]
    unfold H
    rw [step]
    unfold L bit
    split <;> norm_num <;> linarith
  have ml : Monotone L := monotone_nat_of_le_succ fun i => (nest i).1
  have mh : Antitone H := antitone_nat_of_succ_le fun i => (nest i).2
  have upper (i : ℕ) : H i ∈ upperBounds (Set.range L) := by
    rintro _ ⟨j, rfl⟩
    have lh (k : ℕ) : L k ≤ H k := le_add_of_nonneg_right (wp k).le
    rcases le_total i j with h | h
    · exact (lh j).trans (mh h)
    · exact (ml h).trans (lh i)
  refine ⟨sSup (Set.range L), fun i => ?_⟩
  have lo := le_csSup ⟨_, upper 0⟩ (Set.mem_range_self (i+1))
  have hi := csSup_le (Set.range_nonempty L) (upper (i+1))
  unfold H at hi
  rw [step] at lo hi
  rw [abs_le]
  have hw := wp (i+1)
  unfold w at hw lo hi
  by_cases h : u i = v <;> simp [bit, h] at lo hi ⊢ <;> constructor <;>
    first | constructor <;> linarith | linarith

private theorem bitsum (i : ℕ) :
    (bit i 0 : ℝ) + bit i 1 + bit i 2 = 1 := by
  have h : u i = 0 ∨ u i = 1 ∨ u i = 2 := by
    simp only [Fin.ext_iff]
    change (u i).val = 0 ∨ (u i).val = 1 ∨ (u i).val = 2
    omega
  rcases h with h | h | h <;> norm_num [bit, h]

private theorem approx_sum (g : Good s) (i : ℕ) :
    approx s i 0 + approx s i 1 + approx s i 2 = 0 := by
  induction i with
  | zero => simp [approx, g.init]
  | succ i ih =>
    simp only [increment g i]
    linarith [congrArg (fun a : ℝ => a * (1 / S s (i+1)))
      ((bitsum (i+1)).trans (bitsum i).symm)]

private theorem limit_sum (g : Good s) {x : V → ℝ} (hx : Close s x) :
    x 0 + x 1 + x 2 = 0 := by
  by_contra h
  have hp := abs_pos.mpr h
  obtain ⟨i, hi⟩ := exists_nat_gt (3 / |x 0 + x 1 + x 2|)
  have hs : (i : ℝ) ≤ S s (i+1) := by
    have hs' : 1 ≤ (S s i : ℝ) := by exact_mod_cast S_pos s i
    nlinarith [growS g i]
  have bound := (div_lt_iff₀ hp).mp (hi.trans_le hs)
  have small : 3 / (S s (i+1) : ℝ) < |x 0 + x 1 + x 2| :=
    (div_lt_iff₀ (positiveS s _)).mpr (by rwa [mul_comm])
  have err (v : V) := abs_le.mp (hx i v).1
  rw [show (3 : ℝ) / S s (i+1) = 3 * (1 / S s (i+1)) by ring, lt_abs] at small
  rcases small with h | h <;> linarith [err 0, err 1, err 2, approx_sum g i]

-- An integral relation at the limit holds exactly at every sufficiently late stage.
private theorem eventual_relation (g : Good s) {x : V → ℝ} (hx : Close s x)
    (m n k : ℤ) (h : (m : ℝ)*x 1 + (n : ℝ)*x 2 = k)
    (i : ℕ) (hi : |(m : ℝ)| + |(n : ℝ)| < i) :
    (m : ℝ)*approx s i 1 + (n : ℝ)*approx s i 2 = k := by
  have hp := positiveS s i
  have hq := positiveS s (i+1)
  have diff :
      |(m : ℝ)*(x 1 - approx s i 1) + (n : ℝ)*(x 2 - approx s i 2)| <
      1 / S s i := by
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_mul]
    apply lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left (hx i 1).1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hx i 2).1 (abs_nonneg _)))
    rw [← add_mul, ← mul_div_assoc, mul_one, div_lt_div_iff₀ hq hp]
    linarith [mul_lt_mul_of_pos_right hi hp, growS g i]
  let z : ℤ := k * S s i - (m * s.A i 1 + n * s.A i 2)
  have hz : (z : ℝ) =
      ((m : ℝ)*(x 1 - approx s i 1) + (n : ℝ)*(x 2 - approx s i 2)) * S s i := by
    unfold z approx
    push_cast
    rw [← h]
    field_simp
    ring
  have small : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos hp]
    exact (lt_div_iff₀ hp).mp diff
  have zero : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast small)
  rw [zero, Int.cast_zero] at hz
  have eq := (mul_eq_zero.mp hz.symm).resolve_right hp.ne'
  linarith

private theorem limit_irr (g : Good s) {x : V → ℝ} (hx : Close s x) :
    Irr (x 1) (x 2) := by
  intro m n k h
  obtain ⟨j, hj⟩ := exists_nat_gt (|(m : ℝ)| + |(n : ℝ)|)
  have rel (i : ℕ) (hi : j ≤ i) :=
    eventual_relation g hx m n k h i (hj.trans_le (by exact_mod_cast hi))
  have edge (i : ℕ) (hi : j ≤ i) :
      (m : ℝ)*(bit (i+1) 1 - (bit i 1 : ℝ)) +
      (n : ℝ)*(bit (i+1) 2 - (bit i 2 : ℝ)) = 0 := by
    have hnext := rel (i+1) (by omega)
    rw [increment g, increment g] at hnext
    apply (mul_eq_zero.mp (show _ * (1 / (S s (i+1) : ℝ)) = 0 from
      ?_)).resolve_right (one_div_pos.mpr (positiveS s _)).ne'
    linarith [rel i hi]
  have h0 : u (3*j) = 0 := by apply Fin.ext; change (3*j)%3 = 0; omega
  have h1 : u (3*j+1) = 1 := by apply Fin.ext; change (3*j+1)%3 = 1; omega
  have h2 : u (3*j+1+1) = 2 := by apply Fin.ext; change (3*j+1+1)%3 = 2; omega
  have a := edge (3*j) (by omega)
  have b := edge (3*j+1) (by omega)
  norm_num [bit, h0, h1, h2] at a b
  exact ⟨a, by simpa [a] using b⟩

theorem limit23 (s : Seq) (g : Good s) :
    ∃ x : V → ℝ, Close s x ∧ x 0 + x 1 + x 2 = 0 ∧ Irr (x 1) (x 2) := by
  let x := fun v => Classical.choose (coordinate g v)
  have close : Close s x := fun i v => Classical.choose_spec (coordinate g v) i
  exact ⟨x, close, limit_sum g close, limit_irr g close⟩

end
end Torus23
