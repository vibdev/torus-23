import Torus.Spec
import Torus.Lift

namespace Torus23
namespace Construction

private def q (i : ℕ) : ℕ := if i % 2 = 0 then 2 else 3

private theorem period (i : ℕ) : q (i+1+1) = q i := by
  unfold q
  split_ifs <;> omega

-- M belongs to the prime being enlarged, N to the other prime.
private structure Stage (i : ℕ) where
  M : ℕ
  N : ℕ
  A : V → ℤ
  B : ℤ
  large : (q (i+1) : ℤ)^4 ∣ B
  active : ∀ v, (q i : ℤ)^M ∣ A v - edge i (i+1) v
  passive : ∀ v, (q (i+1) : ℤ)^N ∣ A v - (1-B) * edge i (i+2) v

private def Next {i : ℕ} (x : Stage i) (y : Stage (i+1)) : Prop :=
  ∃ R : ℕ, i+4 ≤ R ∧ y.M = x.N ∧ y.N = x.M + R ∧
    ∀ v, y.A v = (q i : ℤ)^R * x.A v + edge (i+1) i v

private theorem advance {i : ℕ} (x : Stage i) : ∃ y, Next x y := by
  have hp : (q (i+1) = 2 ∧ q i = 3) ∨ (q (i+1) = 3 ∧ q i = 2) := by
    unfold q
    split_ifs <;> omega
  obtain ⟨R, hR, h⟩ := lift23 _ _ x.N (i+4) x.B hp x.large
  let B := (q i : ℤ)^R
  refine ⟨⟨x.N, x.M + R, fun v => B * x.A v + edge (i+1) i v, B, ?_, ?_, ?_⟩,
    R, hR, rfl, rfl, fun _ => rfl⟩
  · rw [period]
    exact pow_dvd_pow _ (by omega)
  · intro v
    convert dvd_add (dvd_mul_of_dvd_right (x.passive v) B)
      (dvd_mul_of_dvd_left h (edge i (i+2) v)) using 1
    unfold B edge
    ring
  · intro v
    have cycle : bit (i+1+2) v = bit i v := by
      have hu : u (i+1+2) = u i := by simp only [u, Fin.mk.injEq]; omega
      simp only [bit, hu]
    rw [period, pow_add, mul_comm]
    convert mul_dvd_mul (dvd_refl B) (x.active v) using 1
    unfold edge
    rw [cycle]
    ring

private noncomputable def stages : (i : ℕ) → Stage i
  | 0 => ⟨0, 0, fun _ => 0, 0, dvd_zero _, by simp, by simp⟩
  | i+1 => (advance (stages i)).choose

private theorem transition (i : ℕ) : Next (stages i) (stages (i+1)) :=
  (advance (stages i)).choose_spec

private noncomputable def seq23 : Seq where
  a i := if i % 2 = 0 then (stages i).M else (stages i).N
  b i := if i % 2 = 0 then (stages i).N else (stages i).M
  A i := (stages i).A

private theorem denominator (i : ℕ) :
    S seq23 i = q i ^ (stages i).M * q (i+1) ^ (stages i).N := by
  by_cases hi : i % 2 = 0
  · simp [S, den, seq23, q, hi, show (i+1)%2 ≠ 0 by omega]
  · simp [S, den, seq23, q, hi, show (i+1)%2 = 0 by omega, mul_comm]

private theorem scaled (i : ℕ) :
    ∃ R : ℕ, i+4 ≤ R ∧ S seq23 (i+1) = q i ^ R * S seq23 i ∧
      ∀ v, seq23.A (i+1) v = (q i : ℤ)^R * seq23.A i v + edge (i+1) i v := by
  obtain ⟨R, hR, hM, hN, hA⟩ := transition i
  refine ⟨R, hR, ?_, hA⟩
  rw [denominator, denominator, hM, hN, period, pow_add]
  ring

end Construction

open Construction in
theorem construct23 : ∃ s : Seq, Cert s := by
  refine ⟨seq23, {
    init := fun _ => rfl, growth := ?_, step := ?_, start := ⟨rfl, rfl⟩,
    update := ?_, even := ?_, odd := ?_, fresh := ?_ }⟩
  · intro i
    obtain ⟨R, hR, hS, _⟩ := scaled i
    rw [hS]
    exact Nat.mul_le_mul_right _ (hR.trans (Nat.lt_pow_self
      (show 1 < q i by unfold q; split <;> decide)).le)
  · intro i v
    obtain ⟨R, _, hS, hA⟩ := scaled i
    rw [hS, hA]
    push_cast
    unfold edge
    ring
  · intro i
    obtain ⟨R, hR, hM, hN, _⟩ := transition i
    refine ⟨R, hR, ?_⟩
    by_cases hi : i % 2 = 0
    · simp [seq23, hi, show (i+1)%2 ≠ 0 by omega, hM, hN]
    · simp [seq23, hi, show (i+1)%2 = 0 by omega, hM, hN]
  · intro i hi v
    simpa [seq23, q, hi] using (stages i).active v
  · intro i hi v
    simpa [seq23, q, hi] using (stages i).active v
  · intro i v
    obtain ⟨R, _, _, hN, hA⟩ := transition i
    have hf : (q i : ℤ)^R ∣ (stages (i+1)).A v - edge (i+1) i v := by
      rw [hA, add_sub_cancel_right]
      exact dvd_mul_right _ _
    by_cases hi : i % 2 = 0
    · simpa [seq23, q, hi, show (i+1)%2 ≠ 0 by omega, hN] using hf
    · simpa [seq23, q, hi, show (i+1)%2 = 0 by omega, hN] using hf

end Torus23
