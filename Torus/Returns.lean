import Torus.Base

namespace Torus23

theorem irrShift (x y : ℝ) (h : Irr x y) : Irr (x+1/5) (y+1/5) := by
  intro m n k e
  obtain ⟨hm, hn⟩ := h (5*m) (5*n) (5*k-m-n) (by push_cast; linarith)
  omega

/-- Rational boundary values are impossible in either coordinate. -/
theorem strict23 (x y : ℝ) (hi : Irr x y) (he : ¬ Hit x y (1/10))
    (a b : ℕ) (m n : ℤ) :
    1/10 < max |(den a b : ℝ)*x - m| |(den a b : ℝ)*y - n| := by
  by_contra! bound
  obtain ⟨hx, hy⟩ := max_le_iff.mp bound
  have pos := den_pos a b
  apply he
  refine ⟨a, b, m, n, hx.lt_of_ne ?_, hy.lt_of_ne ?_⟩
  · intro eq
    rcases le_total 0 ((den a b : ℝ)*x - m) with h | h
    · rw [abs_of_nonneg h] at eq
      have := (hi (10*(den a b : ℤ)) 0 (10*m+1) (by push_cast; linarith)).1
      omega
    · rw [abs_of_nonpos h] at eq
      have := (hi (10*(den a b : ℤ)) 0 (10*m-1) (by push_cast; linarith)).1
      omega
  · intro eq
    rcases le_total 0 ((den a b : ℝ)*y - n) with h | h
    · rw [abs_of_nonneg h] at eq
      have := (hi 0 (10*(den a b : ℤ)) (10*n+1) (by push_cast; linarith)).2
      omega
    · rw [abs_of_nonpos h] at eq
      have := (hi 0 (10*(den a b : ℤ)) (10*n-1) (by push_cast; linarith)).2
      omega

def Approaches (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ a b : ℕ, N < a ∧ N < b ∧ ∃ m n : ℤ,
      |(den a b : ℝ)*x - m - 1/10| < ε ∧ |(den a b : ℝ)*y - n - 1/10| < ε

theorem threshold23 (x y : ℝ) (he : ¬ Hit x y (1/10))
    (hp : Approaches x y) (L : ℝ) : Hit x y L ↔ 1/10 < L := by
  constructor
  · rintro ⟨a,b,m,n,h,k⟩
    by_contra! le
    exact he ⟨a,b,m,n,h.trans_le le,k.trans_le le⟩
  · intro h
    obtain ⟨a,b,_,_,m,n,hx,hy⟩ := hp (L-1/10) (by linarith) 0
    rw [abs_lt] at hx hy
    exact ⟨a,b,m,n,abs_lt.mpr (by constructor <;> linarith),
      abs_lt.mpr (by constructor <;> linarith)⟩

end Torus23
