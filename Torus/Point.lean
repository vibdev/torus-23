import Torus.First
import Torus.Approach

namespace Torus23

-- At indices 4 modulo 6 the edge from vertex 2 to vertex 1 has both entries odd.
theorem odd23 (s : Seq) (g : Cert s) (i : ℕ) (hi : i % 6 = 4) :
    0 < s.a i ∧ Odd (s.A i 1) ∧ Odd (s.A i 2) := by
  have ha : 0 < s.a i := by
    have := reaches s g i
    omega
  have h₁ : u i = 1 := by apply Fin.ext; change i % 3 = 1; omega
  have h₂ : u (i+1) = 2 := by apply Fin.ext; change (i+1) % 3 = 2; omega
  have parity (v : V) : (2 : ℤ) ∣ s.A i v - edge i (i+1) v :=
    dvd_trans (dvd_pow_self _ ha.ne') (g.even i (by omega) v)
  obtain ⟨m, hm⟩ := parity 1
  obtain ⟨n, hn⟩ := parity 2
  norm_num [edge, bit, h₁, h₂] at hm hn
  exact ⟨ha, ⟨m, by omega⟩, ⟨n-1, by omega⟩⟩

theorem large23 (s : Seq) (g : Cert s) (k : ℕ) :
    ∃ i, i % 6 = 4 ∧ k < i ∧ k < s.a i ∧ k < s.b i := by
  have := reaches s g (6*k+4)
  exact ⟨6*k+4, by omega, by omega, by omega, by omega⟩

theorem point23 (s : Seq) (g : Cert s) (x : V → ℝ) (hx : Close s x)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ N < b ∧ ∃ m n : ℤ,
      |(den a b : ℝ)*(x 1 + 1/5) - m - 1/10| < ε ∧
      |(den a b : ℝ)*(x 2 + 1/5) - n - 1/10| < ε :=
  approach23_point s g.toGood (odd23 s g) (large23 s g) x hx ε hε N

end Torus23
