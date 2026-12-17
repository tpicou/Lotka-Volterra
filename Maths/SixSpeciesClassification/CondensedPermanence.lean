import Maths.SixSpeciesClassification.CondensedGrowthReduction
import Maths.SixSpeciesClassification.CondensedTemplateResults
import Maths.SixSpeciesClassification.CondensedOrbitCount
import Maths.SixSpeciesClassification.PermanenceEquivalence

/-! End-to-end qualitative permanence for the 139 condensed-growth rows.
The shared predicate includes existence for every strictly positive start
and uniform eventual bounds for every solution of each realization. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample CondensedReturns

theorem condensed_qualitatively_permanent (A : Interaction) (member : CondensedCatalogue.Member A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  (ecological_iff_common A).mp (ecological_of_templates all_template_bounds A member)

/-- Entry point for a canonical pair from the signed class index. -/
theorem CondensedCatalogue.canonical_end_to_end (k : Nat × Nat) (hk : k ∈ CondensedCatalogue.keys)
    (A : Interaction) (signs : CondensedFacetTransport.Realizes k.1 k.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  condensed_qualitatively_permanent A ⟨k,hk,Equiv.refl _,signs⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``CondensedCatalogue.orbit_count, ``failure_local_mixture, ``forced, ``grouped_ring_excludes,
      ``grouped_local_mixture_excludes, ``grouping_checked, ``ring_count, ``template_count,
      ``template_cover, ``transport_ring, ``all_template_bounds, ``ecological_of_templates,
      ``condensed_qualitatively_permanent, ``CondensedCatalogue.canonical_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification
