import Maths.SixSpeciesClassification.ProfileACompactFlow
import Maths.SixSpeciesClassification.ProfileARootRecords

/-! The literal root consumer applied to invariant measures of a constructed
original-coefficient LV flow. The root's sign interpretation and zero mass
outside its scope are explicit hypotheses. Exhaustive reduction of every
relevant boundary measure to one of these roots is not asserted here. -/
namespace Maths.SixSpeciesClassification.ProfileAActualRoot
open Maths.Counterexample Set MeasureTheory
open ProfileACompactFlow ProfileASupportCoverage ProfileARootRecords
open PositiveEquilibriumNormalization
noncomputable section

/-- Under a literal root's semantic signs and support scope, an invariant
probability of the constructed actual flow has some strictly positive
original mean growth rate. Compact dynamics, the population ODE and every
physical resident equation are discharged inside this theorem. -/
theorem invariant_root_escape_positive (root : Fin 4) (B : Interaction) (r q U : State)
    (hB : ProfileARealization.RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, perCapita B r q i = 0) (hescape : RealizesEscapes root B r)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (hout : ∀ S, S ∉ rootCells root → InvariantPhysicalMeans.weight μ (populations U) S = 0) :
    ∃ i, 0 < ∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  by_contra! hrows
  apply physical_root_escape_exclusion root B r q hB hq heq hescape
    (InvariantPhysicalMeans.weight μ (populations U))
    (InvariantPhysicalMeans.faceMean μ (populations U))
    (InvariantPhysicalMeans.weight_nonnegative μ (populations U))
  · rw [InvariantPhysicalMeans.weights_sum_one]
    norm_num
  · exact hout
  · intro mask hm
    apply conditional_mean_physical μ (populations U) model.flow model.continuous model.zero
      hinv B r (populations_nonnegative U)
    · intro i x t ht
      exact populations_ode B r U model i x t ht.1
    · exact hm
  · intro i
    have hg := InvariantPhysicalMeans.growth_reconstruction μ (populations U) B r i
    change (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) =
      ∑ S, InvariantPhysicalMeans.weight μ (populations U) S *
        growth B r (InvariantPhysicalMeans.faceMean μ (populations U) S) i at hg
    rw [← hg]
    exact hrows i

/-- The stronger full strict-bit interpretation implies the smaller set of
escape signs actually used by the root consumer. -/
theorem invariant_root_positive (root : Fin 4) (B : Interaction) (r q U : State)
    (hB : ProfileARealization.RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, perCapita B r q i = 0) (hhigh : RealizesHigh root B r)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (hout : ∀ S, S ∉ rootCells root → InvariantPhysicalMeans.weight μ (populations U) S = 0) :
    ∃ i, 0 < ∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) :=
  invariant_root_escape_positive root B r q U hB hq heq
    (high_implies_escapes root B r hhigh) model μ hinv hout

end
end Maths.SixSpeciesClassification.ProfileAActualRoot
