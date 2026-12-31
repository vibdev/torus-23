import Torus.Topology
import Torus.Translates
import Torus.Strip

namespace Torus23
noncomputable section

abbrev Plane := UnitAddCircle × UnitAddCircle

def orbit (x y : ℝ) : Set Plane :=
  Set.range fun p : ℕ × ℕ =>
    ((((den p.1 p.2 : ℝ)*x : ℝ) : UnitAddCircle),
     (((den p.1 p.2 : ℝ)*y : ℝ) : UnitAddCircle))

/-- A translated circle in integral direction (p,q), including a singleton
when both integers vanish. The base point can be any real lift. -/
def line (u v : ℝ) (p q : ℤ) : Set Plane :=
  Set.range fun t : ℝ =>
    (((u + p*t : ℝ) : UnitAddCircle), ((v + q*t : ℝ) : UnitAddCircle))

theorem noLines (x y : ℝ) (hi : Irr x y) (N : ℕ) (u v : Fin N → ℝ) (p q : Fin N → ℤ) :
    ¬ closure (orbit x y) ⊆ ⋃ i, line (u i) (v i) (p i) (q i) := by
  let m := fun i => if p i = 0 then (1:ℤ) else q i
  let n := fun i => -p i
  have hn (i : Fin N) : m i ≠ 0 ∨ n i ≠ 0 := by
    by_cases h : p i = 0 <;> simp [m,n,h]
  obtain ⟨a,ha⟩ := noCover23 x y hi N m n (fun i => m i * u i + n i * v i) hn
  intro hc
  obtain ⟨i,t,ht⟩ := Set.mem_iUnion.mp (hc (subset_closure
    (show _ ∈ orbit x y from ⟨(a,0),rfl⟩)))
  have lift (z w : ℝ) (h : (z : UnitAddCircle) = (w : UnitAddCircle)) :
      ∃ k : ℤ, w - z = k := by
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp
      (show ((w-z : ℝ) : UnitAddCircle) = 0 by rw [AddCircle.coe_sub,h,sub_self])
    rw [zsmul_eq_mul,mul_one] at hk
    exact ⟨k,hk.symm⟩
  have hu := congrArg Prod.fst ht
  have hv := congrArg Prod.snd ht
  simp only [den,pow_zero,mul_one,Nat.cast_pow,Nat.cast_ofNat] at hu hv
  obtain ⟨k,hk⟩ := lift _ _ hu
  obtain ⟨l,hl⟩ := lift _ _ hv
  apply ha i (m i*k+n i*l)
  push_cast
  have hz : (m i : ℝ)*p i + (n i : ℝ)*q i = 0 := by
    by_cases h : p i = 0 <;> simp [m,n,h]
    ring
  linarith only [congrArg (fun z : ℝ => m i * z) hk,
    congrArg (fun z : ℝ => n i * z) hl, congrArg (fun z : ℝ => z*t) hz]

def Near (z : ℝ) : Prop := ∃ k : ℤ, |z-k| ≤ 1/6

theorem tests23 (x : V → ℝ) (hs : x 0 + x 1 + x 2 = 0)
    {h : ℕ} (w : Witness x h) :
    Near (h*x 1) ∨ Near (h*x 2) ∨ Near (h*(x 1+x 2)) := by
  obtain ⟨k,hk,hk'⟩ := strip23 w
  have casesU := (show ∀ u : V, u = 0 ∨ u = 1 ∨ u = 2 by decide) w.U
  rcases casesU with hu | hu | hu <;> rw [hu] at hk hk'
  · refine Or.inr (Or.inr ⟨-k, ?_⟩)
    rw [show x 1 + x 2 = -x 0 by linarith, mul_neg, Int.cast_neg, ← neg_sub', abs_neg,
      abs_of_pos hk]
    exact hk'
  · exact Or.inl ⟨k, by rwa [abs_of_pos hk]⟩
  · exact Or.inr (Or.inl ⟨k, by rwa [abs_of_pos hk]⟩)

end
end Torus23
