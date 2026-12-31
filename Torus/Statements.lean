import Mathlib.Topology.Instances.AddCircle.Real

/-! The doubling and tripling orbit on the two-torus, with coordinates lifted to ℝ. -/

namespace Review

open Filter

abbrev Plane := UnitAddCircle × UnitAddCircle

def point (x y : ℝ) : Plane := ((x : UnitAddCircle), (y : UnitAddCircle))

noncomputable def scale (a b : ℕ) : ℝ := ((2 ^ a * 3 ^ b : ℕ) : ℝ)

noncomputable def multiple (x y : ℝ) (a b : ℕ) : Plane :=
  point (scale a b * x) (scale a b * y)

def orbit (x y : ℝ) : Set Plane :=
  Set.range fun p : ℕ × ℕ => multiple x y p.1 p.2

/-- A translated circle in an integral direction, or a point when both entries vanish. -/
def line (u v : ℝ) (p q : ℤ) : Set Plane :=
  Set.range fun t : ℝ => point (u + p * t) (v + q * t)

/-- Rational independence of 1, x and y. -/
def Independent (x y : ℝ) : Prop :=
  ∀ m n k : ℤ, m * x + n * y = (k : ℝ) → m = 0 ∧ n = 0

def Near (z : ℝ) : Prop := ∃ k : ℤ, |z - k| ≤ 1 / 6

def Avoidance (x y : ℝ) : Prop :=
  Independent x y ∧
  (∀ a b : ℕ, Near (scale a b * x) ∨ Near (scale a b * y) ∨ Near (scale a b * (x + y))) ∧
  (∀ a b : ℕ, ∀ m n : ℤ,
    ¬ (1 / 4 < scale a b * x - m ∧ scale a b * x - m < 5 / 12 ∧
       1 / 4 < scale a b * y - n ∧ scale a b * y - n < 5 / 12)) ∧
  ¬ Dense (orbit x y) ∧
  ∀ N : ℕ, ∀ u v : Fin N → ℝ, ∀ p q : Fin N → ℤ,
    ¬ closure (orbit x y) ⊆ ⋃ i, line (u i) (v i) (p i) (q i)

def arc (c L : ℝ) : Set UnitAddCircle :=
  (fun z : ℝ => (z : UnitAddCircle)) '' Set.Ioo c (c + L)

/-- The projected open square meets one of its translates by an orbit point. -/
def Returns (x y c d L : ℝ) : Prop :=
  let Q := arc c L ×ˢ arc d L
  ∃ a b : ℕ, (Q ∩ (fun z : Plane => z + multiple x y a b) '' Q).Nonempty

def SharpReturn (x y : ℝ) : Prop :=
  Independent x y ∧
  (∀ a b : ℕ, ∀ m n : ℤ, 1 / 10 < max |scale a b * x - m| |scale a b * y - n|) ∧
  (∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
    Tendsto (fun j => multiple x y (a j) (b j)) atTop (nhds (point (1 / 10) (1 / 10)))) ∧
  ∀ c d L : ℝ, Returns x y c d L ↔ 1 / 10 < L

/-- A single point exhibits avoidance and, after translation, the sharp return threshold. -/
def Main : Prop :=
  ∃ x y : ℝ, Avoidance x y ∧ SharpReturn (x + 1 / 5) (y + 1 / 5)

end Review
