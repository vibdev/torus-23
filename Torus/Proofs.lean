import Torus
import Torus.Statements

theorem Review.main : Review.Main := by
  obtain ⟨x, y, h, k⟩ := Torus23.torus23
  exact ⟨x, y, ⟨h.independent, h.tests, h.misses, h.nondense, h.noFiniteCover⟩,
    ⟨k.independent, k.strict, k.limitPoint, k.threshold⟩⟩
