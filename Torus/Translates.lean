import Torus.Base

namespace Torus23

/-- A finite family of nontrivial integer linear forms, each with a prescribed
value modulo one, misses a common point of the doubling orbit. -/
theorem noCover23 (x y : ℝ) (hi : Irr x y) (N : ℕ)
    (m n : Fin N → ℤ) (c : Fin N → ℝ) (hne : ∀ i, m i ≠ 0 ∨ n i ≠ 0) :
    ∃ a : ℕ, ∀ i : Fin N, ∀ k : ℤ,
      (2:ℝ)^a * ((m i : ℝ)*x + (n i : ℝ)*y) ≠ c i + k := by
  by_contra! h
  choose f k hk using h
  have inj : Function.Injective (fun a : Fin (N+1) => f a.val) := by
    intro a b hab
    change f a.val = f b.val at hab
    have ha := hk a.val
    rw [hab] at ha
    let d := (2:ℤ)^a.val - 2^b.val
    obtain ⟨hm, hn⟩ := hi (d * m (f b.val)) (d * n (f b.val)) (k a.val - k b.val)
      (by
        dsimp [d]
        push_cast
        linarith only [ha, hk b.val])
    have hd : d = 0 := by
      rcases hne (f b.val) with h | h
      · exact (mul_eq_zero.mp hm).resolve_right h
      · exact (mul_eq_zero.mp hn).resolve_right h
    exact Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℤ) < 2)).injective
      (sub_eq_zero.mp hd))
  simpa using Fintype.card_le_of_injective _ inj

end Torus23
