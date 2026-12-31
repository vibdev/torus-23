import Torus.Yu
import Torus

namespace Review

/-- Translate the real lifts into the simultaneous action on the quotient.
Only the independence and non-density conclusions of the construction enter. -/
theorem negativeAnswer : ¬ Yu.remark1_10 := by
  intro h
  obtain ⟨x, y, ha, _⟩ := Torus23.torus23
  let p : Yu.Torus := (↑x, ↑y)
  have hi : Yu.Independent p := by
    intro m n hm
    change m • (x : UnitAddCircle) + n • (y : UnitAddCircle) = 0 at hm
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add,
        AddCircle.coe_eq_zero_iff] at hm
    obtain ⟨k, hk⟩ := hm
    simp only [zsmul_eq_mul, mul_one] at hk
    exact ha.independent m n k hk.symm
  apply ha.nondense
  apply (h p hi).mono
  rintro _ ⟨a, b, rfl⟩
  refine ⟨(a, b), ?_⟩
  ext <;> simp only [p, Prod.smul_fst, Prod.smul_snd, ← AddCircle.coe_nsmul,
    nsmul_eq_mul, Torus23.den]
end Review
