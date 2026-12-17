import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite invariant partitions on the original measurable ambient space.
The cells need not be compact, and no ergodicity assumption is used. Exact
preimage invariance is an explicit hypothesis, to be supplied separately
from the population dynamics. Zero-mass components are the zero measure. -/
open MeasureTheory Set Function
open scoped ENNReal BigOperators

namespace Maths.SixSpeciesClassification.InvariantSupportPartition
noncomputable section

variable (X : Type*) (ι : Type*) [MeasurableSpace X]

/-- A finite index type is imposed only by the reconstruction lemmas. -/
structure Partition where
  cell : ι → Set X
  measurable : ∀ k, MeasurableSet (cell k)
  disjoint : Pairwise (Disjoint on cell)
  covers : (⋃ k, cell k) = univ

variable {X ι} (μ : Measure X) (P : Partition X ι)

/-- Normalized restriction, still a measure on the original ambient space. -/
def component (k : ι) : Measure X := (μ (P.cell k))⁻¹ • μ.restrict (P.cell k)

theorem component_eq_zero {k : ι} (hk : μ (P.cell k) = 0) :
    component μ P k = 0 := by
  simp [component, Measure.restrict_eq_zero.mpr hk]

theorem component_ae_mem (k : ι) : ∀ᵐ x ∂component μ P k, x ∈ P.cell k :=
  Measure.ae_smul_measure (ae_restrict_mem (P.measurable k)) _

/-- Any property holding throughout a cell holds almost everywhere for its
component; this includes coordinate positivity and coordinate vanishing. -/
theorem component_ae_of_forall {k : ι} {Q : X → Prop}
    (hQ : ∀ x ∈ P.cell k, Q x) : ∀ᵐ x ∂component μ P k, Q x :=
  (component_ae_mem μ P k).mono hQ

theorem component_preserving {F : X → X} (hF : MeasurePreserving F μ μ)
    (k : ι) (hcell : F ⁻¹' P.cell k = P.cell k) :
    MeasurePreserving F (component μ P k) (component μ P k) := by
  have hr := hF.restrict_preimage (P.measurable k)
  rw [hcell] at hr
  exact hr.smul_measure _

variable [IsFiniteMeasure μ]

theorem component_isProbability {k : ι} (hk : 0 < μ (P.cell k)) :
    IsProbabilityMeasure (component μ P k) := by
  constructor
  simp only [component, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hk.ne' (measure_ne_top μ _)

def cellProbability (k : ι) (hk : 0 < μ (P.cell k)) : ProbabilityMeasure X :=
  ⟨component μ P k, component_isProbability μ P hk⟩

@[simp] theorem coe_cellProbability (k : ι) (hk : 0 < μ (P.cell k)) :
    (cellProbability μ P k hk : Measure X) = component μ P k := rfl

theorem mass_smul_component (k : ι) :
    μ (P.cell k) • component μ P k = μ.restrict (P.cell k) := by
  by_cases hk : μ (P.cell k) = 0
  · simp [hk, Measure.restrict_eq_zero.mpr hk]
  · rw [component, smul_smul, ENNReal.mul_inv_cancel hk (measure_ne_top μ _), one_smul]

omit [IsFiniteMeasure μ] in
theorem integrable_component {f : X → ℝ} (hf : Integrable f μ) (k : ι) :
    Integrable f (component μ P k) := by
  by_cases hk : μ (P.cell k) = 0
  · rw [component_eq_zero μ P hk]
    exact integrable_zero_measure
  · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hk)

variable [Fintype ι]

omit [IsFiniteMeasure μ] in
theorem sum_restrict : (∑ k, μ.restrict (P.cell k)) = μ := by
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion P.disjoint P.measurable, P.covers,
    Measure.restrict_univ]

/-- The original measure is recovered, including its zero-mass cells. -/
theorem measure_reconstruction : (∑ k, μ (P.cell k) • component μ P k) = μ := by
  simp_rw [mass_smul_component]
  exact sum_restrict μ P

theorem integral_reconstruction {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ k, (μ (P.cell k)).toReal * ∫ x, f x ∂component μ P k := by
  have hs := integral_finsetSum_measure
    (s := Finset.univ) (μ := fun k => μ (P.cell k) • component μ P k)
    (fun k _ => (mass_smul_component μ P k).symm ▸ hf.restrict)
  simpa only [measure_reconstruction, integral_smul_measure, smul_eq_mul] using hs

omit [IsFiniteMeasure μ] in
theorem sum_mass : (∑ k, μ (P.cell k)) = μ univ := by
  have h := congrArg (fun ν : Measure X => ν univ) (sum_restrict μ P)
  simpa using h

theorem sum_real_mass : (∑ k, (μ (P.cell k)).toReal) = (μ univ).toReal := by
  rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top μ (P.cell k)), sum_mass]

omit [IsFiniteMeasure μ] [Fintype ι] in
theorem real_mass_nonneg (k : ι) : 0 ≤ (μ (P.cell k)).toReal := ENNReal.toReal_nonneg

omit [Fintype ι] in
theorem real_mass_pos_iff (k : ι) : 0 < (μ (P.cell k)).toReal ↔ 0 < μ (P.cell k) := by
  exact ENNReal.toReal_pos_iff.trans (and_iff_left (measure_lt_top μ _))

omit [IsFiniteMeasure μ] in
theorem sum_real_mass_one [IsProbabilityMeasure μ] :
    (∑ k, (μ (P.cell k)).toReal) = 1 := by
  rw [sum_real_mass, measure_univ, ENNReal.toReal_one]

end
end Maths.SixSpeciesClassification.InvariantSupportPartition
