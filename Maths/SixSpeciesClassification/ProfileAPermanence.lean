import Maths.SixSpeciesClassification.ProfileAChainCriterion
import Maths.SixSpeciesClassification.ProfileAChainCoreDichotomy
import Maths.SixSpeciesClassification.ProfileAInvariantExclusion
import Maths.SixSpeciesClassification.ProfileAInvariantCoreMass
import Maths.SixSpeciesClassification.ProfileAFlowExistence

/-! End-to-end permanence for every real realization of Profile A with a
positive equilibrium. Actual boundary chain limits supply the growth
condition; no escape, coverage, core, or persistence certificate is assumed. -/
namespace Maths.SixSpeciesClassification.ProfileAPermanence
open Set Filter Function Topology MeasureTheory
open Maths.Counterexample (Permanent QualitativelyPermanent)
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores ProfileACompactFlow
  ProfileAPermanenceCriterion ProfileAChainCriterion
noncomputable section

theorem chain_condition (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (vectorField B r) U) :
    ChainCondition B r U model := by
  classical
  obtain ⟨D⟩ := ProfileAAmbientResidentCores.exists_data B r q U hB hq heq hU model
  intro K chain invariant boundary μ hinv carried rows
  have boundaryK (z : CompactBoxFlow.Box U) (hz : z ∈ (K : Set (CompactBoxFlow.Box U))) :
      ∃ i, z.val i = 0 := (value_eq_zero_iff U z).mp (boundary hz)
  have boundaryHull (z : CompactBoxFlow.Box U)
      (hz : z ∈ CompactFlowHull.hull model.flow 1 (K : Set (CompactBoxFlow.Box U))) :
      ∃ i, z.val i = 0 := by
    obtain ⟨t,ht,x,hx,rfl⟩ := hz
    obtain ⟨i,hi⟩ := boundaryK x hx
    exact ⟨i,(CompletePathSupport.flow_zero_iff B r U model i t ht.1 x).mpr hi⟩
  have invariant01 : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ :=
    fun t ht => hinv t ht.1
  have growthRows : ∀ i, (∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0 := rows
  rcases ProfileAChainCoreDichotomy.dichotomy B r q U hB hq heq hU model D
      (K : Set (CompactBoxFlow.Box U)) K.isCompact invariant chain boundaryK with single | good
  · obtain ⟨s,hs⟩ := single
    have coreCarried : ∀ᵐ z ∂(μ : Measure (CompactBoxFlow.Box U)), z ∈ (D s).carrier := by
      filter_upwards [carried] with z hz
      obtain ⟨t,ht,x,hx,rfl⟩ := hz
      exact (D s).invariant t ht.1 ▸ mem_image_of_mem (model.flow t) (hs hx)
    exact ProfileAInvariantExclusion.core_exclusion B r q U hB hq heq model s (D s)
      μ invariant01 coreCarried growthRows
  · have fullZero : InvariantPhysicalMeans.weight μ (populations U) Finset.univ = 0 :=
      InvariantPhysicalMeans.full_weight_zero_of_boundary μ (populations U)
        (carried.mono (fun z hz => boundaryHull z hz))
    apply ProfileAInvariantExclusion.good_exclusion B r q U hB hq heq model μ invariant01
      _ growthRows
    intro S hS
    obtain ⟨s,hs⟩ := ProfileAStateSupport.maskFace_surjective S
    change maskFace s.val = S at hs
    have proper : s.val < 63 := by
      by_contra hn
      have equal : s.val = 63 := by omega
      have full : maskFace s.val = Finset.univ := by rw [equal]; decide
      rw [← hs,full,fullZero] at hS
      exact lt_irrefl _ hS
    have mass : 0 < InvariantPhysicalMeans.weight μ (populations U) (maskFace s.val) := by
      rwa [hs]
    obtain ⟨z,hzCore,hzK⟩ := ProfileAInvariantCoreMass.positive_cell_meets_sampled_set
      B r U hB model D μ invariant01 s proper mass (K : Set (CompactBoxFlow.Box U)) 1 carried
    exact ⟨s.val,good s ⟨z,hzK,hzCore⟩,hs⟩

/-- Every original-coefficient Profile A system with a positive equilibrium
is permanent, with one uniform bound for all positive initial conditions. -/
theorem profile_a_permanent (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) : Permanent B r :=
  permanent_of_chain_conditions B r hB
    (fun U hU model => chain_condition B r q U hB hq heq hU model)

/-- The existing qualitative-permanence definition holds for the entire
canonical Profile A sign class. -/
theorem profile_a_qualitatively_permanent (A : Interaction)
    (hA : RealizesCanonical A) : QualitativelyPermanent A := by
  intro B signs r equilibrium
  obtain ⟨q,hq,heq⟩ := equilibrium
  have hB : RealizesCanonical B := by
    intro i j
    refine ⟨?_,fun h => (signs i j).2.mpr ((hA i j).2.1 h),
      fun h => (signs i j).1.mpr ((hA i j).2.2 h)⟩
    intro h
    have hz := (hA i j).1 h
    have hn : ¬B i j < 0 := fun hb => by
      have ha := (signs i j).1.mp hb
      rw [hz] at ha
      exact lt_irrefl _ ha
    have hp : ¬0 < B i j := fun hb => by
      have ha := (signs i j).2.mp hb
      rw [hz] at ha
      exact lt_irrefl _ ha
    exact le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  exact profile_a_permanent B r q hB hq heq

/-- The permanence statement is nonvacuous: every positive initial state
has a global positive solution, unique at all nonnegative times. -/
theorem profile_a_end_to_end (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
      ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧
        (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t := by
  refine ⟨profile_a_permanent B r q hB hq heq,fun z hz => ?_⟩
  obtain ⟨x,hx0,hx,hpos⟩ := ProfileAFlowExistence.exists_positive_solution B r z hB hz
  refine ⟨x,hx0,hx,hpos,fun y hy0 hy => ?_⟩
  exact ProfileAFlowExistence.solution_unique B r hy hx (hy0.trans hx0.symm)

end
end Maths.SixSpeciesClassification.ProfileAPermanence
