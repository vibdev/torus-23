import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Torus23
noncomputable section

abbrev V := Fin 3
def u (i : ℕ) : V := ⟨i % 3, by omega⟩
def bit (i : ℕ) (v : V) : ℤ := if u i = v then 1 else 0
def den (a b : ℕ) : ℕ := 2^a * 3^b

structure Seq where
  a : ℕ → ℕ
  b : ℕ → ℕ
  A : ℕ → V → ℤ

def S (s : Seq) (i : ℕ) := den (s.a i) (s.b i)

structure Good (s : Seq) : Prop where
  init : ∀ v, s.A 0 v = 0
  growth : ∀ i, (i+4) * S s i ≤ S s (i+1)
  step : ∀ i v, s.A (i+1) v * (S s i : ℤ) =
    s.A i v * (S s (i+1) : ℤ) + (bit (i+1) v - bit i v) * (S s i : ℤ)

def approx (s : Seq) (i : ℕ) (v : V) : ℝ := (s.A i v : ℝ) / S s i

def Close (s : Seq) (x : V → ℝ) : Prop :=
  ∀ i v, |x v - approx s i v| ≤ 1 / (S s (i+1) : ℝ) ∧
    (u i = v → x v ≤ approx s i v) ∧ (u i ≠ v → approx s i v ≤ x v)

def Irr (x y : ℝ) : Prop :=
  ∀ m n k : ℤ, (m : ℝ)*x + (n : ℝ)*y = (k : ℝ) → m = 0 ∧ n = 0

def Hit (x y L : ℝ) : Prop :=
  ∃ a b : ℕ, ∃ m n : ℤ, |(den a b : ℝ)*x - m| < L ∧ |(den a b : ℝ)*y - n| < L

theorem den_pos (a b : ℕ) : 0 < den a b := by unfold den; positivity
theorem S_pos (s : Seq) (i : ℕ) : 0 < S s i := den_pos _ _
end
end Torus23
