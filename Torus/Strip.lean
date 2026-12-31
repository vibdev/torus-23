import Torus.Spec

namespace Torus23

theorem common23 {x : V → ℝ} (h : ℕ) (w : Witness x h) :
    (den w.r w.t : ℤ) ∣ w.A w.U - 1 := by
  rw [Int.ofNat_dvd_left]
  apply ((show Nat.Coprime 2 3 by decide).pow w.r w.t).mul_dvd_of_dvd_of_dvd
  · rw [← Int.ofNat_dvd_left]
    simpa [Ne.symm w.diff.1] using w.c2 w.U
  · rw [← Int.ofNat_dvd_left]
    simpa [Ne.symm w.diff.2.1] using w.c3 w.U

theorem strip23 {x : V → ℝ} {h : ℕ} (w : Witness x h) :
    ∃ k : ℤ, 0 < h * x w.U - k ∧ h * x w.U - k ≤ 1/6 := by
  obtain ⟨k, hk⟩ := common23 h w
  have hk' : (w.A w.U : ℝ) - 1 = (den w.r w.t : ℝ) * k := by exact_mod_cast hk
  have hd : (6 : ℝ) ≤ den w.r w.t := by
    exact_mod_cast (show 2^1 * 3^1 ≤ den w.r w.t from
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) w.hr)
        (Nat.pow_le_pow_right (by decide) w.ht))
  have hd' : 0 < (den w.r w.t : ℝ) := by linarith
  obtain ⟨he, hu, _⟩ := w.err w.U
  refine ⟨k, ?_, ?_⟩
  · apply pos_of_mul_pos_right _ hd'.le
    linarith [(abs_le.mp he).1]
  · apply le_of_mul_le_mul_left _ hd'
    linarith [hu rfl]

private theorem noInteger (z : ℤ) (h₁ : 0 < (z : ℝ)) (h₂ : (z : ℝ) < 1) : False := by
  have : 0 < z := by exact_mod_cast h₁
  have : z < 1 := by exact_mod_cast h₂
  omega

theorem square23 (x : V → ℝ) (hs : x 0 + x 1 + x 2 = 0)
    (hw : ∀ a b : ℕ, Nonempty (Witness x (den a b))) (a b : ℕ) (m n : ℤ) :
    ¬ (1/4 < (den a b : ℝ)*x 1 - m ∧ (den a b : ℝ)*x 1 - m < 5/12 ∧
       1/4 < (den a b : ℝ)*x 2 - n ∧ (den a b : ℝ)*x 2 - n < 5/12) := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨w⟩ := hw a b
  obtain ⟨k, hk, hk'⟩ := strip23 w
  have casesU : w.U = 0 ∨ w.U = 1 ∨ w.U = 2 := by
    exact (show ∀ u : V, u = 0 ∨ u = 1 ∨ u = 2 by decide) w.U
  rcases casesU with hu | hu | hu <;> rw [hu] at hk hk'
  · have hsum := congrArg (fun t : ℝ => (den a b : ℝ) * t) hs
    apply noInteger (-k - m - n) <;> push_cast <;> linarith
  · apply noInteger (k - m) <;> push_cast <;> linarith
  · apply noInteger (k - n) <;> push_cast <;> linarith

end Torus23
