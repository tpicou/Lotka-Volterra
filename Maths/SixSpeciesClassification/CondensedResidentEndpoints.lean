import Maths.SixSpeciesClassification.CondensedBoundaryFlow
import Maths.SixSpeciesClassification.CondensedFacetInventory
import Lean.Util.CollectAxioms

/-! Entry point for the 139 classes, with all finite certificates supplied.
This establishes the boundary decomposition needed for the condensed-growth
argument. It does not exclude growth mixtures within the component. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample

/-- All realizations of all rows, including relabelings, with arbitrary
intrinsic growth rates admitting a strictly positive equilibrium. -/
theorem condensed_resident_endpoints_and_facet_compactness
    (B : Interaction) (member : CondensedCatalogue.Member B) (r : State)
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) :
    ResidentBoundaryFlow B r :=
  CondensedCatalogue.verified.boundary_flow B member r equilibrium

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``CondensedCatalogue.table_checked, ``CondensedCatalogue.verified,
      ``principal_of_admissible, ``CondensedResidentCores.resident_endpoints,
      ``ResidentStrictGain.strict_source, ``CondensedResidentCores.EndpointRates.connection_signs,
      ``FacetIntervalCompactness.compact_interval_on_facet,
      ``CondensedResidentCores.localize, ``CondensedResidentCores.piece_invariant,
      ``condensed_resident_endpoints_and_facet_compactness] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    let report := String.intercalate ", " (axioms.toList.map toString)
    logInfo s!"AUDIT {decl}: [{report}]"

end Maths.SixSpeciesClassification
