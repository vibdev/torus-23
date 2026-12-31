import Torus.Base
import Mathlib.Topology.Instances.AddCircle.Real

namespace Torus23

/-- A rectangle avoided by every integer translate of the lifted orbit
projects to a nonempty open set missed by the orbit on the torus. -/
theorem nondense23 (x y : ℝ)
    (h : ∀ a b : ℕ, ∀ m n : ℤ,
      ¬ (1/4 < (den a b : ℝ)*x - m ∧ (den a b : ℝ)*x - m < 5/12 ∧
         1/4 < (den a b : ℝ)*y - n ∧ (den a b : ℝ)*y - n < 5/12)) :
    ¬ Dense (Set.range (fun p : ℕ × ℕ =>
      ((((den p.1 p.2 : ℝ) * x : ℝ) : UnitAddCircle),
       (((den p.1 p.2 : ℝ) * y : ℝ) : UnitAddCircle)))) := by
  let π : ℝ → UnitAddCircle := fun z => ↑z
  let U := π '' Set.Ioo (1/4) (5/12)
  have ho : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have hu : IsOpen U := ho _ isOpen_Ioo
  have hn : U.Nonempty := ⟨π (1/3), 1/3, by norm_num, rfl⟩
  have lift_mem (z : ℝ) (hz : π z ∈ U) :
      ∃ m : ℤ, 1/4 < z - m ∧ z - m < 5/12 := by
    obtain ⟨w, hw, he⟩ := hz
    have hz' : ((z-w : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr he.symm
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz'
    rw [zsmul_eq_mul, mul_one] at hm
    exact ⟨m, by rw [show z - (m : ℝ) = w by linarith]; exact hw⟩
  intro hd
  obtain ⟨_, ⟨hx, hy⟩, ⟨a, b⟩, rfl⟩ := hd.inter_open_nonempty _ (hu.prod hu) (hn.prod hn)
  obtain ⟨m, hm⟩ := lift_mem ((den a b : ℝ)*x) hx
  obtain ⟨n, hn'⟩ := lift_mem ((den a b : ℝ)*y) hy
  exact h a b m n ⟨hm.1, hm.2, hn'⟩

end Torus23
