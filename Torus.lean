import Torus.Orbit
import Torus.Limit
import Torus.Point
import Torus.Sequence
import Torus.Square
import Torus.Construct
import Torus.Exclude

/-! The two-generator example on the two-torus. Coordinates are real lifts.
The square intersection and orbit closure use the quotient topology. -/

namespace Torus23
open Filter

/-- Theorem 1. Each orbit point passes at least one of three distance tests. -/
structure Avoidance (x y : ℝ) : Prop where
  independent : Irr x y
  tests : ∀ a b : ℕ, Near (den a b*x) ∨ Near (den a b*y) ∨ Near (den a b*(x+y))
  misses : ∀ a b : ℕ, ∀ m n : ℤ,
    ¬ (1/4 < (den a b : ℝ)*x - m ∧ (den a b : ℝ)*x - m < 5/12 ∧
       1/4 < (den a b : ℝ)*y - n ∧ (den a b : ℝ)*y - n < 5/12)
  nondense : ¬ Dense (orbit x y)
  noFiniteCover : ∀ N : ℕ, ∀ u v : Fin N → ℝ, ∀ p q : Fin N → ℤ,
    ¬ closure (orbit x y) ⊆ ⋃ i, line (u i) (v i) (p i) (q i)

/-- Proposition 2. The strict lower bound holds for all integer representatives. -/
structure SharpReturn (x y : ℝ) : Prop where
  independent : Irr x y
  strict : ∀ a b : ℕ, ∀ m n : ℤ,
    1/10 < max |(den a b : ℝ)*x - m| |(den a b : ℝ)*y - n|
  limitPoint : ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
    Tendsto (fun j => ((((den (a j) (b j) : ℝ)*x : ℝ) : UnitAddCircle),
      (((den (a j) (b j) : ℝ)*y : ℝ) : UnitAddCircle))) atTop
      (nhds (((1/10 : ℝ) : UnitAddCircle), ((1/10 : ℝ) : UnitAddCircle)))
  threshold : ∀ c d L : ℝ, Returns x y c d L ↔ 1/10 < L

/-- The same point witnesses Theorem 1 and, after translation, Proposition 2. -/
theorem torus23 : ∃ x y : ℝ, Avoidance x y ∧ SharpReturn (x+1/5) (y+1/5) := by
  obtain ⟨s,g⟩ := construct23
  obtain ⟨x,hx,hs,hi⟩ := limit23 s g.toGood
  have hw := witness23 s g x hx
  have hm := square23 x hs hw
  have he := exclude23 x hs hw
  have hp : Approaches (x 1+1/5) (x 2+1/5) := point23 s g x hx
  have hj := irrShift _ _ hi
  exact ⟨x 1,x 2,
    ⟨hi, fun a b => tests23 x hs (hw a b).some, hm, nondense23 _ _ hm, noLines _ _ hi⟩,
    ⟨hj, strict23 _ _ hj he, sequence23 _ _ hp, fun c d L =>
      (returns_iff _ _ c d L).trans (threshold23 _ _ he hp L)⟩⟩

end Torus23
