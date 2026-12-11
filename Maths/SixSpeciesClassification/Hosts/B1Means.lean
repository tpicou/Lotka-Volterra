import Maths.SixSpeciesClassification.Hosts.B1Localization
import Maths.SixSpeciesClassification.Hosts.B1LongAverage
import Maths.SixSpeciesClassification.ProfileACompactFlow

/-! Physical invariant probabilities for the B1 Lotka–Volterra flow. -/
namespace B1Localization
open Maths.Counterexample Maths.SixSpeciesClassification
open B1Realization ResidentMeanBridge InvariantPhysicalMeans ProfileACompactFlow
open Filter Topology Set MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section

def observable (U : State) (p : Species → ℕ) : CompactBoxFlow.Box U →ᵇ ℝ :=
  ∑ i, (p i : ℝ) • rateFunction A r (populations U) i

theorem observable_apply (U : State) (p : Species → ℕ) (x : CompactBoxFlow.Box U) :
    observable U p x = ∑ i, (p i : ℝ) * affineGrowth A r x.val i := by
  simp [observable, BoundedContinuousFunction.sum_apply,rateFunction_apply,smul_eq_mul,
    populations,BoundedContinuousFunction.mkOfCompact]

def supp (U : State) (z : CompactBoxFlow.Box U) := PopulationSupport.support (fun i => populations U i) z

/-- A positive-mass support actually occurs among the states allowed by H. -/
private theorem exists_cell {U : State} (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    {S : Finset Species} (pos : 0 < weight μ (populations U) S)
    {H : CompactBoxFlow.Box U → Prop} (aeH : ∀ᵐ z ∂(μ : Measure _), H z) :
    ∃ z, supp U z = S ∧ H z := by
  by_contra! no
  have dis : ∀ᵐ z ∂(μ : Measure _), z ∉ (supportPartition (populations U)).cell S := by
    filter_upwards [aeH] with z hz
    exact fun h => no z ((PopulationSupport.cell_eq_support _ _ _).mp h) hz
  have zero := ae_iff.mp dis
  have eq : (μ : Measure _) ((supportPartition (populations U)).cell S) = 0 := by simpa using zero
  simp [weight,eq] at pos

/-- Convert bounds checked at actual tabulated faces into a bound for
every invariant probability carried by the specified exact supports. -/
theorem mean_lower {U : State} (model : CompactBoxFlow.Model (vectorField A r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (H : Finset Species → Prop) (aeH : ∀ᵐ z ∂(μ : Measure _), H (supp U z))
    (p : Species → ℕ) (c : ℝ) (sign : ℝ)
    (bound : ∀ s : Mask, H (members s) → Feasible s →
      c ≤ sign * ∑ i, (p i : ℝ) * affineGrowth A r (face s) i) :
    c ≤ sign * ∫ z, observable U p z ∂(μ : Measure _) := by
  let v := populations U
  let wt := weight μ v
  have dec := invariant_physical_decomposition A r U model μ (fun t ht => inv t ht.1)
  have onCell (S : Finset Species) (positive : 0 < wt S) :
      c ≤ sign * ∑ i, (p i : ℝ) * affineGrowth A r (faceMean μ v S) i := by
    obtain ⟨s,rfl⟩ := members_surjective S
    obtain ⟨z, hS, hz⟩ := exists_cell μ positive aeH
    have ph := dec.2.2.1 (members s) positive
    have eq := physical_face (fun i hi => (ph.1 i hi).2) ph.2
    have valid : Feasible s := by
      intro i hi
      have hp := (ph.1 i hi).1
      rw [eq] at hp
      change 0 < (faceQ s i : ℝ) at hp
      exact_mod_cast hp
    rw [eq]
    exact bound s (hS ▸ hz) valid
  have integral : (∫ z, observable U p z ∂(μ : Measure _)) =
      ∑ S, wt S * ∑ i, (p i : ℝ) * affineGrowth A r (faceMean μ v S) i := by
    simp_rw [observable_apply]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      change (∑ i, (p i : ℝ) * ∫ z, affineGrowth A r (fun j => v j z) i ∂(μ : Measure _)) = _
      simp_rw [growth_reconstruction,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [wt]
      ring
    · intro i _
      exact ((rateFunction A r v i).integrable _).const_mul _
  rw [integral,Finset.mul_sum]
  calc c = ∑ S, wt S * c := by rw [← Finset.sum_mul,show ∑ S, wt S = 1 from dec.2.1,one_mul]
       _ ≤ _ := Finset.sum_le_sum fun S _ => by
         rcases (dec.1 S).eq_or_lt with hz | hp
         · have h : wt S = 0 := hz.symm
           simp [h]
         · calc wt S * c ≤ wt S * (sign * _) := mul_le_mul_of_nonneg_left (onCell S hp) hp.le
                _ = _ := by ring

theorem facet_mean {U : State} (model : CompactBoxFlow.Model (vectorField A r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ) (f : Species) (b : Fin 2)
    (support : ∀ᵐ z ∂(μ : Measure _), f ∉ supp U z ∧ ¬ Rich (supp U z)) :
    1 ≤ ∫ z, observable U (powers f b) z ∂(μ : Measure _) := by
  simpa only [one_mul] using mean_lower model μ inv (fun S => f ∉ S ∧ ¬ Rich S) support (powers f b) 1 1 (by
    intro s hs valid
    rw [one_mul]
    change 1 ≤ ∑ i, (powers f b i : ℝ) * perCapita A r (face s) i
    simp_rw [face_rates]
    exact_mod_cast arithmetic.2.2.2 f b s hs.1 valid hs.2)

theorem terminal_mean {U : State} (model : CompactBoxFlow.Model (vectorField A r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (support : ∀ᵐ z ∂(μ : Measure _), supp U z ≠ Finset.univ ∧ Rich (supp U z)) :
    (∫ z, observable U w z ∂(μ : Measure _)) ≤ -(139/271:ℝ) := by
  have h := mean_lower model μ inv (fun S => S ≠ Finset.univ ∧ Rich S) support w (139/271) (-1) (by
    intro s hs valid
    obtain ⟨k,rfl⟩ := arithmetic.2.2.1 s valid hs.1 hs.2
    change _ ≤ -1 * meanGrowth k
    linarith [terminal_margin k])
  linarith

end
end B1Localization
