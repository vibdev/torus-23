import Torus.Topology

namespace Torus23

/-- The image of an open interval, allowing wraparound at the origin. -/
def arc (c L : ℝ) : Set UnitAddCircle :=
  (fun z : ℝ => (z : UnitAddCircle)) '' Set.Ioo c (c + L)

/-- Some translate by a doubling/tripling multiple of the displacement
meets the original open square based at (c,d). -/
def Returns (x y c d L : ℝ) : Prop :=
  let Q := arc c L ×ˢ arc d L
  ∃ a b : ℕ, (Q ∩ (fun z : UnitAddCircle × UnitAddCircle =>
    z + ((((den a b : ℝ)*x : ℝ) : UnitAddCircle),
         (((den a b : ℝ)*y : ℝ) : UnitAddCircle))) '' Q).Nonempty

private theorem arc_return (c L t : ℝ) :
    (∃ z ∈ arc c L, z + (t : UnitAddCircle) ∈ arc c L) ↔
    ∃ m : ℤ, |t - m| < L := by
  constructor
  · rintro ⟨_, ⟨u, ⟨hu, hu'⟩, rfl⟩, v, ⟨hv, hv'⟩, he⟩
    have hz : ((u + t - v : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_add]
      exact sub_eq_zero.mpr he.symm
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
    rw [zsmul_eq_mul, mul_one] at hm
    exact ⟨m, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨m, hm⟩
    obtain ⟨hl, hr⟩ := abs_lt.mp hm
    let u := c + (L - (t - m))/2
    refine ⟨(u : UnitAddCircle), ⟨u, ?_, rfl⟩, u + t - m, ?_, ?_⟩
    · constructor <;> dsimp [u] <;> linarith
    · constructor <;> dsimp [u] <;> linarith
    · have hz : (((m : ℝ) : UnitAddCircle)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m, by simp⟩
      change ((u + t - m : ℝ) : UnitAddCircle) = _
      rw [AddCircle.coe_sub, hz, sub_zero, AddCircle.coe_add]

theorem returns_iff (x y c d L : ℝ) : Returns x y c d L ↔ Hit x y L := by
  constructor
  · rintro ⟨a, b, _, ⟨hx, hy⟩, ⟨u,v⟩, ⟨hu, hv⟩, rfl⟩
    obtain ⟨m, hm⟩ := (arc_return c L ((den a b : ℝ)*x)).mp ⟨u, hu, hx⟩
    obtain ⟨n, hn⟩ := (arc_return d L ((den a b : ℝ)*y)).mp ⟨v, hv, hy⟩
    exact ⟨a, b, m, n, hm, hn⟩
  · rintro ⟨a, b, m, n, hm, hn⟩
    obtain ⟨u, hu, hx⟩ := (arc_return c L ((den a b : ℝ)*x)).mpr ⟨m, hm⟩
    obtain ⟨v, hv, hy⟩ := (arc_return d L ((den a b : ℝ)*y)).mpr ⟨n, hn⟩
    exact ⟨a, b, _, ⟨hx, hy⟩, (u,v), ⟨hu, hv⟩, rfl⟩

end Torus23
