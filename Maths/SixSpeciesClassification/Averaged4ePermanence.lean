import Maths.SixSpeciesClassification.Averaged4eFiniteChecks
import Maths.SixSpeciesClassification.Averaged4eRowExclusion

/-! End-to-end permanence for the canonical averaged sign class
`4e4509620:440500400` in the original population equations. -/
namespace Maths.SixSpeciesClassification.Averaged4ePermanence
open Maths.Counterexample ProfileACompactFlow Set MeasureTheory
open Averaged4eRealization Averaged4eMeasure Averaged4ePlacement
noncomputable section

/-- The actual support of a saturated boundary-chain measure matches a checked
row, with each of that row's invasion inequalities in the original coordinates. -/
theorem boundary_coverage {B : Interaction} (hB : Realizes B) (r q U : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _))
    (saturated : ∀ i, (∫ z, perCapita B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) :
    ∃ R ∈ Averaged4eClauses.atlas, Matches B r (occupied U μ) R := by
  have checks := Averaged4eFiniteChecks.impossible hB q hq
  have conditions : ProfileAResidentPersistence.FaceConditions B r :=
    ⟨Averaged4ePrincipal.original_principal hB,escapes hB r q hq heq (checks .subfaces)⟩
  have d := selection_data hB r U model μ (fun t ht => inv t ht.1) saturated
  obtain ⟨active,graph,membership⟩ := recurrent_graph hB r q U hq heq conditions
    (sinks hB r q hq heq (checks .facet)) hU model K chain step boundary μ
    (inv 1 zero_le_one) carried d
  exact placement hB r q hq heq (checks .root) active graph _ d.nonempty membership d.compensate

/-- A positive equilibrium suffices for permanence of every real realization
of the zero-input averaged pattern. -/
theorem permanent {B : Interaction} (hB : Realizes B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) : Permanent B r := by
  apply permanent_of_cell_coverage hB r q hq heq
  intro U hU model K chain step boundary μ inv carried saturated
  obtain ⟨R,member,fit⟩ := boundary_coverage hB r q U hq heq hU model K chain step boundary μ inv
    carried saturated
  exact Averaged4eRowExclusion.selected_of_row hB r q U hq heq μ
    (selection_data hB r U model μ (fun t ht => inv t ht.1) saturated) R member fit

/-- Permanence together with global existence, strict positivity and forward
uniqueness from each positive initial state. -/
theorem end_to_end {B : Interaction} (hB : Realizes B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) :
    Permanent B r ∧ ∀ z : State, (∀ i, 0 < z i) →
      ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧
        (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t := by
  refine ⟨permanent hB r q hq heq,fun z hz => ?_⟩
  obtain ⟨x,hx0,hx,_⟩ := ProfileAFlowExistence.exists_ranked_solution B r z rank
    (positively_ranked hB) (diagonal_negative hB) (fun i => (hz i).le)
  refine ⟨x,hx0,hx,DissipativeBounds.solution_positive B r x hx (hx0 ▸ hz),fun y hy0 hy => ?_⟩
  exact ProfileAFlowExistence.solution_unique B r hy hx (hy0.trans hx0.symm)

theorem qualitatively_permanent {A : Interaction} (hA : Realizes A) : QualitativelyPermanent A := by
  intro B signs r equilibrium
  obtain ⟨q,hq,heq⟩ := equilibrium
  apply permanent (B := B) _ r q hq heq
  intro i j
  refine ⟨?_,fun h => (signs i j).2.mpr ((hA i j).2.1 h),
    fun h => (signs i j).1.mpr ((hA i j).2.2 h)⟩
  intro h
  have zero := (hA i j).1 h
  have transfer := signs i j
  rw [zero] at transfer
  exact le_antisymm (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.2.mp hb)))
    (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.1.mp hb)))

end
end Maths.SixSpeciesClassification.Averaged4ePermanence
