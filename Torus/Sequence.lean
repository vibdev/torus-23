import Torus.Returns
import Torus.Topology

namespace Torus23

open Filter

/-- Choose returns of increasing accuracy with both exponents tending to infinity. -/
theorem sequence23 (x y : ℝ) (hp : Approaches x y) :
    ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      Tendsto (fun j => ((((den (a j) (b j) : ℝ)*x : ℝ) : UnitAddCircle),
        (((den (a j) (b j) : ℝ)*y : ℝ) : UnitAddCircle))) atTop
        (nhds (((1/10 : ℝ) : UnitAddCircle), ((1/10 : ℝ) : UnitAddCircle))) := by
  choose a b ha hb h using fun j : ℕ => hp (1 / ((j : ℝ) + 1)) (by positivity) j
  choose m n hx hy using h
  refine ⟨a, b, tendsto_atTop_mono (fun j => (ha j).le) tendsto_id,
    tendsto_atTop_mono (fun j => (hb j).le) tendsto_id, ?_⟩
  have coord (z : ℝ) (k : ℕ → ℤ)
      (hk : ∀ j, |(den (a j) (b j) : ℝ)*z - k j - 1/10| < 1 / ((j : ℝ) + 1)) :
      Tendsto (fun j => (((den (a j) (b j) : ℝ)*z : ℝ) : UnitAddCircle)) atTop
        (nhds ((1/10 : ℝ) : UnitAddCircle)) := by
    have hl : Tendsto (fun j => (den (a j) (b j) : ℝ)*z - k j) atTop (nhds (1/10)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine eventually_atTop.2 ⟨N, fun j hj => ?_⟩
      rw [Real.dist_eq]
      exact (hk j).trans ((one_div_lt (by positivity) hε).mpr
        (hN.trans_le ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))))
    have hc : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' 1
    refine ((hc.tendsto _).comp hl).congr fun j => ?_
    have hz : ((k j : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k j, by rw [zsmul_eq_mul, mul_one]⟩
    simp only [Function.comp_apply, AddCircle.coe_sub, hz, sub_zero]
  exact (coord x m hx).prodMk_nhds (coord y n hy)

end Torus23
