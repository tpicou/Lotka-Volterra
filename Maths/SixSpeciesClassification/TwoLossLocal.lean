import Maths.SixSpeciesClassification.TwoLossBridge
import Maths.SixSpeciesClassification.TwoLossProvide

/-! Local growth exclusions for 42 signed classes. Two certificate
families still enter the passage to qualitative permanence. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Maths.Counterexample CondensedFacetTransport

theorem all_local_exclusions : ∀ e ∈ entries, ExcludesLocal e :=
  excludes_of_weights provide_for

theorem permanent_of_refutations
    (facets : CondensedCatalogue.Verified (entries.map Entry.key))
    (returns : Verified entries)
    (A : Interaction) (member : ∃ k ∈ entries.map Entry.key, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  permanent_of_local_exclusion facets returns inventory.2.2.2 separated all_local_exclusions A member

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Partition.checked, ``Partition.excludes, ``Batch.checked, ``inventory,
      ``separated, ``plans_valid, ``plans_placed, ``placement_for, ``excludes_of_weights,
      ``all_local_exclusions, ``permanent_of_refutations] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
