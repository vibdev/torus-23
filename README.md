# A nondense orbit of ×2 and ×3 on the two-torus

[Read the six-page paper](paper.pdf) · [Markdown source](paper.md) · [Lean theorem](Torus.lean)

**Research draft for independent review.** The construction, exposition and Lean formalization were developed with substantial AI assistance. Independent checks of the statement and pointers to earlier work are welcome.

## The result

Can two irrational rotations each have a dense orbit under multiplication by 2 and 3, yet miss an open square when the same multiplier acts on both coordinates?

We construct real numbers $x,y$ with $1,x,y$ linearly independent over the rationals. For every $h=2^a3^b$ with $a,b$ nonnegative integers,

$$
\min\{\lVert hx\rVert,\lVert hy\rVert,\lVert h(x+y)\rVert\}\leq 1/6,
$$

where the norm denotes distance to the nearest integer. The orbit misses $(1/4,5/12)^2$ modulo one. Its closure cannot be covered by finitely many translated circles of integral direction, even allowing isolated points. This addresses Remark 1.10 and Conjecture 1.4 of [Han Yu (2022)](https://doi.org/10.1016/j.aim.2022.108289).

The same example gives a sharp return threshold. Translate the point by $(1/5,1/5)$ and use the resulting point as a translation vector on the torus. An open axis-parallel square meets one of its translates at a time $2^a3^b$ exactly when its side exceeds $1/10$. The boundary displacement is approached with both exponents tending to infinity and is never attained.

## Check the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run the following commands. The first build needs network access. The toolchain and dependency manifest pin Lean and Mathlib.

```sh
git clone https://github.com/vibdev/torus-23.git
cd torus-23
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Basic.Real.Basic \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring \
  Mathlib.Topology.Instances.AddCircle.Real
lake build
lake env lean Audit.lean
```

The [audit](Audit.lean) should report only the standard Lean axioms for the combined theorem.

```text
'Torus23.torus23' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What Lean checks

Start with [Torus.lean](Torus.lean). The theorem has no hypotheses.

```lean
theorem torus23 : ∃ x y : ℝ, Avoidance x y ∧ SharpReturn (x+1/5) (y+1/5)
```

- [Base](Torus/Base.lean) and [Spec](Torus/Spec.lean) define the arithmetic and approximation conditions. [Lift](Torus/Lift.lean) and [Construct](Torus/Construct.lean) produce the sequence. [Limit](Torus/Limit.lean) proves independence of the limiting coordinates together with 1.
- [First](Torus/First.lean) and [Strip](Torus/Strip.lean) prove the three distance tests and square exclusion. [Topology](Torus/Topology.lean), [Translates](Torus/Translates.lean) and [Orbit](Torus/Orbit.lean) establish non-density and the finite-cover obstruction.
- [Exclude](Torus/Exclude.lean) and [Returns](Torus/Returns.lean) give the strict displacement bound. [Approach](Torus/Approach.lean), [Point](Torus/Point.lean) and [Sequence](Torus/Sequence.lean) prove convergence on the torus. [Square](Torus/Square.lean) relates the displacement test to actual square intersections.

Lean chooses sufficiently large exponents satisfying the congruences. The paper uses the least even choices for its numerical appendix. The appendix, Furstenberg’s circle-density theorem, the classification of proper subtori by integral directions and historical priority are outside the formalization.
