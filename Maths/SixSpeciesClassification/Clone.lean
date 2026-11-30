import Maths.Counterexample.Counterexample

/-! Signed quotient realizations on invariant synchrony subspaces of a finite
Lotka–Volterra system. The projection need not be injective. -/
namespace Maths.SixSpeciesClassification.Clone
open Filter Topology
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def growth {α K : Type*} [Fintype α] [Semiring K] (A : α → α → K) (r x : α → K) (i : α) :=
  r i + ∑ j, A i j * x j

def weightedBlock {K : Type*} [Semiring K] (π : ι → κ) (w : ι → K) (A : ι → ι → K)
    (i : ι) (k : κ) :=
  ∑ j, if π j = k then A i j * w j else 0

def lift (π : ι → κ) (w : ι → ℝ) (y : κ → ℝ) : ι → ℝ := fun i => w i * y (π i)

/-- Positive constant concentration ratios may be used in the invariant
subspace. Matching the weighted block sums preserves every individual rate. -/
theorem growth_lift (π : ι → κ) (w r : ι → ℝ) (s y : κ → ℝ)
    (A : ι → ι → ℝ) (B : κ → κ → ℝ)
    (hr : ∀ i, r i = s (π i)) (hA : ∀ i k, weightedBlock π w A i k = B (π i) k) (i : ι) :
    growth A r (lift π w y) i = growth B s y (π i) := by
  unfold growth
  rw [hr i]
  congr 1
  simp only [← hA i, weightedBlock, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [lift, mul_assoc]

def Solution {α : Type*} [Fintype α] (A : α → α → ℝ) (r : α → ℝ) (x : ℝ → α → ℝ) :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (x t i * growth A r (x t) i) t

/-- A separately supplied, genuinely global quotient solution yields a global
solution of the unreduced system by coordinate replication. -/
theorem solution_lift (π : ι → κ) (w r : ι → ℝ) (s : κ → ℝ)
    (A : ι → ι → ℝ) (B : κ → κ → ℝ)
    (hr : ∀ i, r i = s (π i)) (hA : ∀ i k, weightedBlock π w A i k = B (π i) k)
    {y : ℝ → κ → ℝ} (hy : Solution B s y) :
    Solution A r (fun t => lift π w (y t)) := by
  intro t ht i
  rw [growth_lift π w r s (y t) A B hr hA]
  simpa [lift,mul_assoc] using (hy t ht (π i)).const_mul (w i)

def Permanent {α : Type*} [Fintype α] (A : α → α → ℝ) (r : α → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ → α → ℝ, (∀ i, 0 < x 0 i) → Solution A r x →
    ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      δ-ε ≤ x t i ∧ x t i ≤ 1/δ+ε

theorem permanent_six_iff (A : Maths.Counterexample.Interaction) (r : Maths.Counterexample.State) :
    Permanent A r ↔ Maths.Counterexample.Permanent A r := Iff.rfl

/-- For ordinary coordinate replication, any uniform permanence constant of
the full system is also a uniform permanence constant of the quotient. -/
theorem permanent_descends (π : ι → κ) (hπ : Function.Surjective π)
    (r : ι → ℝ) (s : κ → ℝ) (A : ι → ι → ℝ) (B : κ → κ → ℝ)
    (hr : ∀ i, r i = s (π i)) (hA : ∀ i k, weightedBlock π (fun _ => 1) A i k = B (π i) k) :
    Permanent A r → Permanent B s := by
  rintro ⟨δ, hδ, h⟩
  refine ⟨δ,hδ,?_⟩
  intro y h₀ hy k ε hε
  obtain ⟨i,rfl⟩ := hπ k
  have hs := solution_lift π (fun _ => 1) r s A B hr hA hy
  have hp (j : ι) : 0 < lift π (fun _ => 1) (y 0) j := by simpa [lift] using h₀ (π j)
  simpa [lift] using h _ hp hs i ε hε

/-- A positive equilibrium of the quotient lifts to a positive equilibrium. -/
theorem equilibrium_lift (π : ι → κ) (w r : ι → ℝ) (s y : κ → ℝ)
    (A : ι → ι → ℝ) (B : κ → κ → ℝ) (hw : ∀ i, 0 < w i)
    (hr : ∀ i, r i = s (π i)) (hA : ∀ i k, weightedBlock π w A i k = B (π i) k)
    (hy : ∀ k, 0 < y k ∧ growth B s y k = 0) :
    ∀ i, 0 < lift π w y i ∧ growth A r (lift π w y) i = 0 := by
  intro i
  exact ⟨mul_pos (hw i) (hy _).1, (growth_lift _ _ _ _ _ _ _ hr hA i).trans (hy _).2⟩

namespace M4

/-- Beldiman–Halanay's five-species M4 realization, in their published ordering. -/
def base : Fin 5 → Fin 5 → ℚ := ![
  ![-34553/2500, 0, 150149/2500, 0, 0],
  ![0, -4013/2000000000, 27627/5000, 3567/125, 0],
  ![-26957/25000, 0, -322547/10000000, 58197/6250, 178977/5000000],
  ![0, -986511/10000, 0, -293/625, 0],
  ![0, 0, -574287/1000000, 0, -244137/5000000]]

def rates : Fin 5 → ℚ := ![-131381/100000,-42343/200,-180711/1000,24787/100,68337/200]

def interior : Fin 5 → ℚ := ![
  2387433332568920042804675304906329753/27475155889000817078032042436664440,
  1714281632816132403161431382000000/686878897225020426950801060916611,
  13750212584940661384315441495549870/686878897225020426950801060916611,
  9734671229165988999798426284813725/2747515588900081707803204243666444,
  4644925752007341922327834341970643150/686878897225020426950801060916611]

def projection : Fin 6 → Fin 5 := ![3,4,0,3,1,2]

def full : Fin 6 → Fin 6 → ℚ := ![
  ![base 3 3,0,0,0,base 3 1,0],
  ![0,base 4 4,0,0,0,base 4 2],
  ![0,0,base 0 0,0,0,base 0 2],
  ![0,0,0,base 3 3,base 3 1,0],
  ![0,0,0,base 1 3,base 1 1,base 1 2],
  ![base 2 3,base 2 4,base 2 0,0,0,base 2 2]]

def signs : Fin 6 → Fin 6 → ℤ := ![
  ![-1,0,0,0,-1,0], ![0,-1,0,0,0,-1], ![0,0,-1,0,0,1],
  ![0,0,0,-1,-1,0], ![0,0,0,1,-1,1], ![1,1,-1,0,0,-1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Exact projection, all thirty block equations, full sign pattern, and the
positive equilibrium in both dimensions. -/
theorem realization :
    (∀ k, ∃ i, projection i = k) ∧
    (∀ i k, weightedBlock projection (fun _ => 1) full i k = base (projection i) k) ∧
    (∀ i j, (full i j < 0 ↔ signs i j < 0) ∧ (0 < full i j ↔ 0 < signs i j)) ∧
    (∀ k, 0 < interior k ∧ growth base rates interior k = 0) ∧
    (∀ i, 0 < interior (projection i) ∧
        growth full (rates ∘ projection) (interior ∘ projection) i = 0) := by decide +kernel

/-- The concrete six-species realization can only be permanent if the
published five-species M4 coefficients are permanent. -/
theorem permanent_descends :
    Permanent (fun i j => (full i j : ℝ)) (fun i => (rates (projection i) : ℝ)) →
      Permanent (fun k l => (base k l : ℝ)) (fun k => (rates k : ℝ)) := by
  refine Clone.permanent_descends projection realization.1
    (fun i => (rates (projection i) : ℝ)) (fun k => (rates k : ℝ))
    (fun i j => (full i j : ℝ)) (fun k l => (base k l : ℝ)) (fun _ => rfl) ?_
  intro i k
  have h := congrArg (fun q : ℚ => (q : ℝ)) (realization.2.1 i k)
  simpa [weightedBlock, Rat.cast_sum, apply_ite] using h

end M4

end
end Maths.SixSpeciesClassification.Clone
