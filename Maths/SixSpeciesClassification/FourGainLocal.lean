import Maths.SixSpeciesClassification.FourGainCriterion
import Maths.SixSpeciesClassification.FourGainProducts

/-! The local growth argument for 355 records in 81 signed rows. To use
this result for permanence, the two remaining finite refutations must
prove facet control and coverage of actual returns by these records. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.FourGain
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem indexed : batches.map Batch.key = products := by decide +kernel

theorem all_local_exclusions : ∀ e ∈ entries, ExcludesLocal e := by
  apply excludes_of_bounds
  rw [indexed]
  exact products_provide

theorem permanent_of_refutations
    (facets : CondensedCatalogue.Verified (entries.map Entry.key))
    (returns : Verified entries)
    (A : Interaction) (member : ∃ k ∈ entries.map Entry.key, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  permanent_of_local_exclusion facets returns inventory.2.2.2 separated all_local_exclusions A member

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``pair_bound, ``Bounds.cycles, ``Partition.checked, ``Batch.checked,
      ``Batch.excludes, ``inventory, ``separated, ``plans_valid, ``indexed, ``products_provide,
      ``all_local_exclusions, ``permanent_of_local_exclusion, ``permanent_of_refutations] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.FourGain
