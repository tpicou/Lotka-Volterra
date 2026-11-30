import Maths.SixSpeciesClassification.InvariantAttractorMass
import Maths.SixSpeciesClassification.ProfileAAmbientResidentCores
import Maths.SixSpeciesClassification.CompactBoxInjective
import Maths.SixSpeciesClassification.ProfileASupportCoverage

/-! Actual invariant support-cell mass is carried by the constructed ambient
resident core. Positive mass then gives a genuine core intersection. -/
namespace Maths.SixSpeciesClassification.ProfileAInvariantCoreMass
open Set Filter Function Topology MeasureTheory
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization ProfileAAmbientResidentCores
open InvariantPhysicalMeans InvariantSupportPartition
noncomputable section

theorem eligible_of_positive_cell (B : Interaction) (r U : State)
    (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (s : Fin 64) (hs : s.val < 63)
    (hmass : 0 < weight μ (ProfileACompactFlow.populations U) (maskFace s.val)) :
    Eligible B r s := by
  have hx := ProfileASupportCoverage.conditional_mean_physical μ (ProfileACompactFlow.populations U)
    model.flow model.continuous model.zero hinv B r (ProfileACompactFlow.populations_nonnegative U)
    (fun i z t ht => ProfileACompactFlow.populations_ode B r U model i z t ht.1) s.val hmass
  have he := physical_eq_formal B r hB s.val _ hx
  change _ = formalFace B r (maskFace s.val) at he
  refine ⟨hs,?_⟩
  intro i hi
  rw [← he]
  exact hx.positive i (by simpa [maskFace] using hi)

theorem conditional_ae_mem_core (B : Interaction) (r U : State)
    (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (family : Data B r U model) (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (s : Fin 64) (hs : s.val < 63)
    (hmass : 0 < weight μ (ProfileACompactFlow.populations U) (maskFace s.val)) :
    ∀ᵐ z ∂component (μ : Measure (CompactBoxFlow.Box U))
      (supportPartition (ProfileACompactFlow.populations U)) (maskFace s.val),
      z ∈ (family s).carrier := by
  let v := ProfileACompactFlow.populations U
  let P := supportPartition v
  let S := maskFace s.val
  have eligible := eligible_of_positive_cell B r U hB model μ hinv s hs hmass
  have hm : 0 < (μ : Measure (CompactBoxFlow.Box U)) (P.cell S) :=
    (real_mass_pos_iff (μ : Measure (CompactBoxFlow.Box U)) P S).mp hmass
  let ν := cellProbability (μ : Measure (CompactBoxFlow.Box U)) P S hm
  have invariant : MeasurePreserving (model.flow 1) ν ν :=
    component_invariant μ v model.flow model.continuous model.zero hinv
      (ProfileAPermanenceCriterion.rates B r U)
      (fun i z t ht => ProfileACompactFlow.populations_ode B r U model i z t ht.1)
      S 1 ⟨zero_le_one,le_rfl⟩
  apply InvariantAttractorMass.ae_mem_of_attraction (ν : Measure (CompactBoxFlow.Box U))
    model.flow model.zero model.add invariant (family s).carrier
    (family s).compact.isClosed ((family s).nonempty_iff.mpr eligible)
  apply component_ae_of_forall (μ : Measure (CompactBoxFlow.Box U)) P
  intro z hz
  have hp := PopulationSupport.population_on_cell (fun i z => v i z)
    (ProfileACompactFlow.populations_nonnegative U) hz
  exact (family s).attracts eligible z ⟨fun i hi => (hp i).1 hi,fun i hi => (hp i).2 hi⟩

theorem positive_cell_meets_core (B : Interaction) (r U : State)
    (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (family : Data B r U model) (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (s : Fin 64) (hs : s.val < 63)
    (hmass : 0 < weight μ (ProfileACompactFlow.populations U) (maskFace s.val))
    (H : Set (CompactBoxFlow.Box U)) (carried : ∀ᵐ z ∂(μ : Measure (CompactBoxFlow.Box U)), z ∈ H) :
    ((family s).carrier ∩ H).Nonempty := by
  let P := supportPartition (ProfileACompactFlow.populations U)
  let S := maskFace s.val
  have hm : 0 < (μ : Measure (CompactBoxFlow.Box U)) (P.cell S) :=
    (real_mass_pos_iff (μ : Measure (CompactBoxFlow.Box U)) P S).mp hmass
  let ν := cellProbability (μ : Measure (CompactBoxFlow.Box U)) P S hm
  have hcore : ∀ᵐ z ∂(ν : Measure (CompactBoxFlow.Box U)), z ∈ (family s).carrier :=
    conditional_ae_mem_core B r U hB model family μ hinv s hs hmass
  have hH : ∀ᵐ z ∂(ν : Measure (CompactBoxFlow.Box U)), z ∈ H :=
    Measure.ae_smul_measure (ae_restrict_of_ae carried) _
  exact (hcore.and hH).exists

/-- In particular, mass carried by a real-time hull yields intersection
with the sampled set itself, by actual finite-time injectivity. -/
theorem positive_cell_meets_sampled_set (B : Interaction) (r U : State)
    (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (family : Data B r U model) (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (s : Fin 64) (hs : s.val < 63)
    (hmass : 0 < weight μ (ProfileACompactFlow.populations U) (maskFace s.val))
    (K : Set (CompactBoxFlow.Box U)) (T : ℝ)
    (carried : ∀ᵐ z ∂(μ : Measure (CompactBoxFlow.Box U)),
      z ∈ image2 model.flow (Icc 0 T) K) : ((family s).carrier ∩ K).Nonempty := by
  apply CompactBoxInjective.model_intersects_interval_hull
    (ProfileACompactFlow.vectorField B r) (ProfileACompactFlow.smooth_vectorField B r)
    U model (family s).carrier K T (family s).invariant
  exact positive_cell_meets_core B r U hB model family μ hinv s hs hmass _ carried

end
end Maths.SixSpeciesClassification.ProfileAInvariantCoreMass
