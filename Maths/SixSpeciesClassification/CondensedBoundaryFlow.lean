import Maths.SixSpeciesClassification.CondensedRelabel
import Maths.SixSpeciesClassification.CondensedEndpointRates

/-! Formulation in terms of the actual, unnormalized six-species system.
The input to the general result is discharged by CondensedFacetInventory. -/
namespace Maths.SixSpeciesClassification
open Set Maths.Counterexample ProfileACompactFlow ProfileAAmbientResidentCores
  CondensedResidentCores
open CompactBoxFlow (Box)
noncomputable section

/-- A single family of cores serves every compact boundary set in the box.
The sampled version also covers sets invariant only under the time-one map. -/
def ResidentDecomposition (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) : Prop :=
  ∃ D : Data B r U model, Endpoints D ∧ EndpointRates D ∧
    ∀ L : Set (Box U), IsCompact L → model.flow 1 '' L = L →
      (∀ x ∈ L, ∃ i, x.val i = 0) → Localization D L

/-- This includes construction of an absorbing model and existence of positive
global solutions. No lower population bound on interior orbits is asserted. -/
structure ResidentBoundaryFlow (B : Interaction) (r : State) : Prop where
  global_positive : ∀ z : State, (∀ i, 0 < z i) →
    ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ ∀ t ≥ 0, ∀ i, 0 < x t i
  absorbing : ∃ U : State, (∀ i, 0 < U i) ∧ ∃ model : CompactBoxFlow.Model (vectorField B r) U,
    ProfileAPermanenceCriterion.Absorbs B r U model ∧ ResidentDecomposition B r U model
  every_box : ∀ U : State, (∀ i, 0 < U i) →
    ∀ model : CompactBoxFlow.Model (vectorField B r) U, ResidentDecomposition B r U model

theorem CondensedCatalogue.Verified.boundary_flow (verified : CondensedCatalogue.Verified
    CondensedCatalogue.keys) (B : Interaction) (member : CondensedCatalogue.Member B)
    (r : State) (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) :
    ResidentBoundaryFlow B r := by
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨hn,admissible,sinks⟩ := verified.facts member r q hq eq
  have principal := principal_of_admissible hn admissible
  have decompose (U : State) (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U) :
      ResidentDecomposition B r U model := by
    obtain ⟨D,ends⟩ := resident_endpoints principal sinks hU model
    exact ⟨D,ends,endpoint_rates principal D,localize sinks D ends⟩
  obtain ⟨rank,hr⟩ := positive_rank_of_admissible hn admissible
  obtain ⟨U,hU,model,absorbs⟩ := exists_ranked_absorbing_model B r rank hr hn
  exact ⟨(admissible_global_bounds hn admissible r).1,
    ⟨U,hU,model,absorbs,decompose U hU model⟩,decompose⟩

end
end Maths.SixSpeciesClassification
