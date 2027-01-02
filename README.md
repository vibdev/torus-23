# A nondense orbit of ×2 and ×3 on the two-torus

**Rusty**

[Paper (6 pages)](paper.pdf) · [Source](paper.md) · [Question](Torus/Yu.lean) · [Answer](Torus/Answer.lean) · [Full statement](Torus/Statements.lean)

[![Verify Lean](https://github.com/vibdev/torus-23/actions/workflows/verify.yml/badge.svg)](https://github.com/vibdev/torus-23/actions/workflows/verify.yml)

**Draft for independent review.** Lean checks the results below. Human mathematical review and the search for prior work are open. AI assisted substantially with the construction, writing and formalization.

The [simplex construction](https://github.com/vibdev/torus-simplex) recovers the three strips of Theorem 1 in dimension two. The explicit planar construction here also gives the exact return threshold in Proposition 2. With [three pairwise coprime multipliers](https://github.com/vibdev/torus-density), every totally irrational pair has dense orbit.

## A short route through the proof

1. Compare [Yu’s Remark 1.10, p. 3](https://arxiv.org/pdf/2009.00441#page=3) with [Yu.lean](Torus/Yu.lean). Does the orbit of every totally irrational point remain dense when we drop multiplication by five? The same multiplier acts on both coordinates.
2. Read [Answer.lean](Torus/Answer.lean). It proves `¬ Yu.remark1_10` by transferring independence and non-density from real lifts to the torus. The three-generator theorem is included in the question file for context only.
3. For the stronger claims, compare [Statements.lean](Torus/Statements.lean) with Theorem 1 and Proposition 2 in the paper. [Proofs.lean](Torus/Proofs.lean) connects both to [one construction](Torus.lean).

Both statement files import just one Mathlib module. You can read either without following any local imports. We welcome [corrections and references](https://github.com/vibdev/torus-23/issues), particularly concerning the formulation of the question and any earlier resolution.

## The result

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
./verify.sh
```

[The verification script](verify.sh) downloads the relevant Mathlib cache, checks imports, builds both proofs and runs [Audit.lean](Audit.lean). The audit checks their types and fails if either proof or the underlying construction uses axioms outside `propext`, `Classical.choice` and `Quot.sound`.

## What Lean checks

Start with [Torus.lean](Torus.lean). The theorem has no hypotheses.

```lean
theorem torus23 : ∃ x y : ℝ, Avoidance x y ∧ SharpReturn (x+1/5) (y+1/5)
```

- [Base](Torus/Base.lean) and [Spec](Torus/Spec.lean) define the arithmetic and approximation conditions. [Lift](Torus/Lift.lean) and [Construct](Torus/Construct.lean) produce the sequence. [Limit](Torus/Limit.lean) proves independence of the limiting coordinates together with 1.
- [First](Torus/First.lean) and [Strip](Torus/Strip.lean) prove the three distance tests and square exclusion. [Topology](Torus/Topology.lean), [Translates](Torus/Translates.lean) and [Orbit](Torus/Orbit.lean) establish non-density and the finite-cover obstruction.
- [Exclude](Torus/Exclude.lean) and [Returns](Torus/Returns.lean) give the strict displacement bound. [Approach](Torus/Approach.lean), [Point](Torus/Point.lean) and [Sequence](Torus/Sequence.lean) prove convergence on the torus. [Square](Torus/Square.lean) relates the displacement test to actual square intersections.

Lean chooses sufficiently large exponents satisfying the congruences. The paper uses the least even choices for its numerical appendix. The appendix, Furstenberg’s circle-density theorem, the classification of proper subtori by integral directions and historical priority are outside the formalization.
