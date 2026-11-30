import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Scalar Schur restriction of Lotka–Volterra equations and a three-axis
cycle obtained by eliminating three resident species. -/

namespace Maths.SixSpeciesClassification.SchurCycle
open scoped BigOperators

structure Model (K : Type*) (n : ℕ) where
  A : Fin n → Fin n → K
  r : Fin n → K

namespace Model
variable {K : Type*} [Field K] {n : ℕ}

def growth (s : Model K n) (x : Fin n → K) (i : Fin n) : K :=
  s.r i + ∑ j, s.A i j * x j

def pivot (s : Model K (n+1)) : K := s.A (Fin.last n) (Fin.last n)

def height (s : Model K (n+1)) (x : Fin n → K) : K :=
  -(s.r (Fin.last n) + ∑ j, s.A (Fin.last n) j.castSucc * x j) / s.pivot

def lift (s : Model K (n+1)) (x : Fin n → K) : Fin (n+1) → K :=
  Fin.lastCases (s.height x) x

def reduce (s : Model K (n+1)) : Model K n where
  A i j := s.A i.castSucc j.castSucc -
    (s.A i.castSucc (Fin.last n) / s.pivot) * s.A (Fin.last n) j.castSucc
  r i := s.r i.castSucc - (s.A i.castSucc (Fin.last n) / s.pivot) * s.r (Fin.last n)

/-- The omitted coordinate's per-capita rate vanishes on its graph. -/
theorem growth_last (s : Model K (n+1)) (h : s.pivot ≠ 0) (x : Fin n → K) :
    s.growth (s.lift x) (Fin.last n) = 0 := by
  rw [growth, Fin.sum_univ_castSucc]
  simp only [lift, Fin.lastCases_castSucc, Fin.lastCases_last, height]
  change _ + (_ + s.pivot * _) = 0
  field_simp [h]
  ring

/-- All retained rates on this graph are exactly the Schur-complement rates,
including the invasion rate of any absent species. -/
theorem growth_castSucc (s : Model K (n+1)) (x : Fin n → K) (i : Fin n) :
    s.growth (s.lift x) i.castSucc = s.reduce.growth x i := by
  simp only [growth, Fin.sum_univ_castSucc, lift, Fin.lastCases_castSucc,
    Fin.lastCases_last, height, reduce, sub_mul, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

end Model

/-- The two sign patterns reverse all three predator–prey pairs simultaneously.
Intrinsic rates put the omitted equilibrium graph over the origin at (100,100,100). -/
def six {K : Type*} [Field K] (e : K) : Model K 6 where
  A := ![![-1,0,0,4*e,0,0], ![0,-1,0,0,4*e,0], ![0,0,-1,0,0,-4*e],
         ![-7*e,0,0,-1,0,3], ![0,-7*e,0,-3,-1,0], ![0,0,7*e,0,3,-1]]
  r := ![2-400*e,2-400*e,2+400*e,-200,400,-200]

def three : Model ℚ 3 where
  A := ![![-2,-9,3], ![3,-2,-9], ![-9,3,-2]]
  r := ![2,2,2]

/-- The three eliminated pivots are negative, and the reduced interaction and
intrinsic rates agree entry by entry with the stated three-species model. -/
def ReductionData (e : ℚ) : Prop :=
  (six e).pivot < 0 ∧ (six e).reduce.pivot < 0 ∧ (six e).reduce.reduce.pivot < 0 ∧
  (∀ i j, (six e).reduce.reduce.reduce.A i j = three.A i j) ∧
  (∀ i, (six e).reduce.reduce.reduce.r i = three.r i)

instance (e : ℚ) : Decidable (ReductionData e) := by unfold ReductionData; infer_instance

theorem both_reductions : ReductionData 1 ∧ ReductionData (-1) := by decide +kernel

def axis (k : Fin 3) : Fin 3 → ℚ := fun i => if i = k then 1 else 0

/-- Both signs, equilibrium feasibility, cyclic dominance and the strict
contraction-product inequality determining stability of the axis cycle. -/
def AxisData : Prop :=
  (∀ i, three.growth (fun _ => 1/4) i = 0) ∧
  (∀ k, three.growth (axis k) k = 0 ∧
      three.growth (axis k) (k+1) = 5 ∧ three.growth (axis k) (k+2) = -7) ∧
  (∀ k, three.growth (axis k) (k+1) + three.growth (axis k) (k+2) < 0) ∧
  (∏ k, three.growth (axis k) (k+1)) < ∏ k, -three.growth (axis k) (k+2) ∧
  (∀ k, three.A k k < 0 ∧
    0 < three.A k k * three.A (k+1) (k+1) - three.A k (k+1)*three.A (k+1) k)

instance : Decidable AxisData := by unfold AxisData; infer_instance

theorem axis_data : AxisData := by decide +kernel

/-- Explicit fast resident densities for the full critical graph. -/
noncomputable def residentGraph (e : ℝ) (x : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1, x 2, 100 + e * (-x 0-9*x 1+3*x 2)/4,
    100 + e * (3*x 0-x 1-9*x 2)/4, 100 + e * (9*x 0-3*x 1+x 2)/4]

/-- Each resident growth is zero. Each slow growth equals the specified rock,
paper, scissors model, on the entire real graph. -/
theorem real_graph_rates {e : ℝ} (he : e = 1 ∨ e = -1) (x : Fin 3 → ℝ) :
    ∀ i : Fin 6, (six e).growth (residentGraph e x) i =
      ![2-2*x 0-9*x 1+3*x 2, 2+3*x 0-2*x 1-9*x 2,
        2-9*x 0+3*x 1-2*x 2, 0, 0, 0] i := by
  rcases he with rfl | rfl <;> intro i <;> fin_cases i <;>
    norm_num [six, Model.growth, residentGraph, Fin.sum_univ_succ] <;> ring

/-- On the closed slow box [0,3]³ the three resident densities exceed 90.
This gives room for an open neighbourhood of the boundary connections. -/
theorem real_graph_resident_box {e : ℝ} (he : e = 1 ∨ e = -1)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 3) :
    ∀ j : Fin 3, 90 < residentGraph e x (Fin.natAdd 3 j) := by
  rcases he with rfl | rfl <;> intro j <;> fin_cases j <;>
    norm_num [residentGraph, Fin.natAdd] <;> linarith [hx 0, hx 1, hx 2]

end Maths.SixSpeciesClassification.SchurCycle
