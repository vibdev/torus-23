import Mathlib.Topology.Instances.AddCircle.Real

/-!
Han Yu, https://arxiv.org/pdf/2009.00441, §§1.2–1.3, pp. 2–3.
These propositions record Theorem 1.7 and the affirmative answer to the
question in Remark 1.10. They assert no proofs or axioms.
-/

namespace Yu

abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The hypothesis preceding Theorem 1.7, expressed directly in the torus.
For real lifts x,y, vanishing in ℝ/ℤ means mx + ny = k for some integer k.
Any such relation with (m,n) nonzero can be divided by gcd(m,n,k) to
give the primitive triple of §1.3. Requiring gcd(m,n) = 1 would lose
relations. Taking one coefficient zero excludes a rational coordinate. -/
def Independent (p : Torus) : Prop :=
  ∀ m n : ℤ, m • p.1 + n • p.2 = 0 → m = 0 ∧ n = 0

/-- Question 1.6. Each multiplier acts on both coordinates together.
The exponents range independently over the nonnegative integers. -/
def orbit235 (p : Torus) : Set Torus :=
  {q | ∃ a b c : ℕ, (2 ^ a * 3 ^ b * 5 ^ c : ℕ) • p = q}

/-- The orbit in Remark 1.10, omitting the ×5 action. -/
def orbit23 (p : Torus) : Set Torus :=
  {q | ∃ a b : ℕ, (2 ^ a * 3 ^ b : ℕ) • p = q}

/-- Theorem 1.7 includes the converse. -/
def theorem1_7 : Prop :=
  ∀ p : Torus, Independent p ↔ Dense (orbit235 p)

/-- Remark 1.10 asks whether the two actions suffice under the same hypothesis. -/
def remark1_10 : Prop :=
  ∀ p : Torus, Independent p → Dense (orbit23 p)

end Yu
