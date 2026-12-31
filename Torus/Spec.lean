import Torus.Base

namespace Torus23
def edge (i j : ℕ) (v : V) : ℤ := bit i v - bit j v

structure Cert (s : Seq) : Prop extends Good s where
  start : s.a 0 = 0 ∧ s.b 0 = 0
  update : ∀ i, ∃ R : ℕ, i + 4 ≤ R ∧
    (if i % 2 = 0 then s.a (i+1) = s.a i + R ∧ s.b (i+1) = s.b i
     else s.a (i+1) = s.a i ∧ s.b (i+1) = s.b i + R)
  even : ∀ i, i % 2 = 0 → ∀ v,
    (2:ℤ)^s.a i ∣ s.A i v - edge i (i+1) v
  odd : ∀ i, i % 2 = 1 → ∀ v,
    (3:ℤ)^s.b i ∣ s.A i v - edge i (i+1) v
  fresh : ∀ i v, (if i % 2 = 0 then (2:ℤ)^(s.a (i+1)-s.a i)
    else (3:ℤ)^(s.b (i+1)-s.b i)) ∣ s.A (i+1) v - edge (i+1) i v

structure Witness (x : V → ℝ) (h : ℕ) where
  U : V
  V2 : V
  V3 : V
  diff : U ≠ V2 ∧ U ≠ V3 ∧ V2 ≠ V3
  r : ℕ
  t : ℕ
  hr : 1 ≤ r
  ht : 1 ≤ t
  A : V → ℤ
  c2 : ∀ v, (2:ℤ)^r ∣ A v - ((if U = v then (1:ℤ) else 0) - (if V2 = v then 1 else 0))
  c3 : ∀ v, (3:ℤ)^t ∣ A v - ((if U = v then (1:ℤ) else 0) - (if V3 = v then 1 else 0))
  err : ∀ v, let z := (den r t : ℝ) * (h * x v) - A v
             |z| ≤ 1/4 ∧ (U = v → z ≤ 0) ∧ (U ≠ v → 0 ≤ z)
end Torus23
