import Torus.Strip

namespace Torus23

private theorem denResidue (a b : ℕ) : den a b % 5 ≠ 0 := by
  unfold den
  induction b with
  | zero =>
    rw [pow_zero, mul_one]
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  | succ b ih => rw [pow_succ, ← mul_assoc]; omega

variable {x : V → ℝ} {h : ℕ}

private theorem sixFactor (w : Witness x h) : (6 : ℤ) ∣ den w.r w.t := by
  have hd : 2^1 * 3^1 ∣ den w.r w.t :=
    mul_dvd_mul (pow_dvd_pow 2 w.hr) (pow_dvd_pow 3 w.ht)
  exact_mod_cast (show 6 ∣ den w.r w.t from hd)

-- Below one half, the nonnegative error leaves at least three quarters
-- of one grid step between the coordinate and the midpoint.
private theorem belowHalf (w : Witness x h) (v : V) (hv : w.U ≠ v)
    (m : ℤ) (hm : h * x v - m < 1/2) :
    (den w.r w.t : ℝ) * (h * x v - m) ≤ den w.r w.t / (2 : ℝ) - 3/4 := by
  obtain ⟨he, _, hp⟩ := w.err v
  have hd : 0 < (den w.r w.t : ℝ) := by exact_mod_cast den_pos _ _
  have ht : 2 * (w.A v - (den w.r w.t : ℤ) * m) < (den w.r w.t : ℤ) := by
    have ht' : 2 * ((w.A v : ℝ) - den w.r w.t * (m : ℝ)) < den w.r w.t := by
      linarith [hp hv, mul_lt_mul_of_pos_left hm hd]
    exact_mod_cast ht'
  obtain ⟨d, hd'⟩ := sixFactor w
  have hl : 2 * (w.A v - (den w.r w.t : ℤ) * m) ≤ (den w.r w.t : ℤ) - 2 := by omega
  have hl' : 2 * ((w.A v : ℝ) - den w.r w.t * (m : ℝ)) ≤ den w.r w.t - (2 : ℝ) := by
    exact_mod_cast hl
  linarith [(abs_le.mp he).2]

private theorem tightStrip (w : Witness x h) :
    ∃ q : ℤ, 0 < h * x w.U - q ∧ h * x w.U - q ≤ 1/6 ∧
      (den w.r w.t : ℝ) * (h * x w.U - q) ≤ 1 := by
  obtain ⟨q, hq⟩ := common23 h w
  have hq' : (w.A w.U : ℝ) - 1 = (den w.r w.t : ℝ) * q := by exact_mod_cast hq
  have hd : (6 : ℝ) ≤ den w.r w.t := by
    exact_mod_cast (show 2^1 * 3^1 ≤ den w.r w.t from
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) w.hr)
        (Nat.pow_le_pow_right (by decide) w.ht))
  obtain ⟨he, hu, _⟩ := w.err w.U
  have hd' : 0 < (den w.r w.t : ℝ) := by linarith
  refine ⟨q, ?_, ?_, ?_⟩
  · apply pos_of_mul_pos_right _ hd'.le
    linarith [(abs_le.mp he).1]
  · apply le_of_mul_le_mul_left _ hd'
    linarith [hu rfl]
  · linarith [hu rfl]

private theorem sideCase (w : Witness x h) (v : V) (hv : w.U ≠ v)
    (m n : ℤ) (k : ℤ)
    (hU : 1/10 < h * x w.U - m) (hU' : h * x w.U - m < 9/10)
    (hK : (k : ℝ)/5 - 1/10 < h * x w.U - m)
    (hV : 1/10 < h * x v - n) (hV' : h * x v - n < (k : ℝ)/5 + 1/10) :
    False := by
  obtain ⟨m', hp, hp', hgrid⟩ := tightStrip w
  have hmm : m' = m := by
    have h₁ : (m' : ℝ) < (m : ℝ) + 1 := by linarith
    have h₂ : (m : ℝ) < (m' : ℝ) + 1 := by linarith
    have : m' < m + 1 := by exact_mod_cast h₁
    have : m < m' + 1 := by exact_mod_cast h₂
    omega
  subst m'
  have hk : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by linarith)
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
  have hd : 0 < (den w.r w.t : ℝ) := by exact_mod_cast den_pos _ _
  have hlt : (den w.r w.t : ℝ) < 10 := by
    linarith [mul_lt_mul_of_pos_left hU hd]
  obtain ⟨d, hd'⟩ := sixFactor w
  have : den w.r w.t < 10 := by exact_mod_cast hlt
  have := den_pos w.r w.t
  have hd6 : den w.r w.t = 6 := by omega
  obtain ⟨he', _, hv'⟩ := w.err v
  rw [hd6] at he' hv'
  push_cast at he' hv'
  have ha : 0 < w.A v - 6*n := by
    exact_mod_cast (show 0 < (w.A v : ℝ) - 6*n by linarith [(abs_le.mp he').2])
  have hb : w.A v - 6*n < 2 := by
    exact_mod_cast (show (w.A v : ℝ) - 6*n < 2 by linarith [hv' hv])
  have hc := dvd_trans (dvd_pow_self (3 : ℤ) (Nat.ne_of_gt w.ht)) (w.c3 v)
  simp only [hv, ↓reduceIte] at hc
  split at hc <;> omega

theorem exclude23 (x : V → ℝ) (hs : x 0 + x 1 + x 2 = 0)
    (hw : ∀ a b : ℕ, Nonempty (Witness x (den a b))) :
    ¬ Hit (x 1 + 1/5) (x 2 + 1/5) (1/10) := by
  rintro ⟨a, b, m, n, hm, hn⟩
  rw [abs_lt] at hm hn
  let h := den a b
  obtain ⟨w⟩ := hw a b
  change Witness x h at w
  let k : ℤ := 5 - (h % 5 : ℕ)
  let q : ℤ := (h / 5 : ℕ) + 1
  have hr : h % 5 ≠ 0 := denResidue a b
  have hq : (h : ℝ) = 5 * (q : ℝ) - k := by
    exact_mod_cast (show (h : ℤ) = 5 * q - k by unfold q k; omega)
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by unfold k; omega)
  let i := m - q
  let j := n - q
  have hi : k / (5 : ℝ) - 1/10 < h * x 1 - i ∧ h * x 1 - i < k / (5 : ℝ) + 1/10 := by
    unfold i; push_cast; unfold h at *; constructor <;> linarith
  have hj : k / (5 : ℝ) - 1/10 < h * x 2 - j ∧ h * x 2 - j < k / (5 : ℝ) + 1/10 := by
    unfold j; push_cast; unfold h at *; constructor <;> linarith
  have casesU : w.U = 0 ∨ w.U = 1 ∨ w.U = 2 :=
    (show ∀ u : V, u = 0 ∨ u = 1 ∨ u = 2 by decide) w.U
  rcases casesU with hu | hu | hu
  · obtain ⟨p, hp, hp', hgrid⟩ := tightStrip w
    rw [hu] at hp hp' hgrid
    have hs' := congrArg (fun t : ℝ => (h : ℝ) * t) hs
    have hl : 0 < -p - i - j := by
      exact_mod_cast (show 0 < -(p : ℝ) - i - j by linarith)
    have hu' : -p - i - j < 2 := by
      exact_mod_cast (show -(p : ℝ) - i - j < 2 by linarith)
    have heq : -(p : ℝ) - i - j = 1 := by
      exact_mod_cast (show -p - i - j = 1 by omega)
    have hlow : k ≤ 2 := by
      by_contra! hhigh
      have : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      linarith
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hlow
    have h₁ := belowHalf w 1 (by rw [hu]; decide) i (by linarith)
    have h₂ := belowHalf w 2 (by rw [hu]; decide) j (by linarith)
    have hsum : (h * x 1 - i) + (h * x 2 - j) + (h * x 0 - p) = 1 := by linarith
    linarith [congrArg (fun t : ℝ => (den w.r w.t : ℝ) * t) hsum]
  · apply sideCase w 2 (by rw [hu]; decide) i j k _ _ _ _ hj.2 <;> (try rw [hu]) <;> linarith
  · apply sideCase w 1 (by rw [hu]; decide) j i k _ _ _ _ hi.2 <;> (try rw [hu]) <;> linarith

end Torus23
