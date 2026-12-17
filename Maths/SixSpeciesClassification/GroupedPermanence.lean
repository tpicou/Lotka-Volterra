import Maths.SixSpeciesClassification.GroupedCriterion
import Maths.SixSpeciesClassification.GroupedArithmetic
import Maths.SixSpeciesClassification.GroupedInventory
import Maths.SixSpeciesClassification.GroupedOrbits

/-! The eight grouped-discriminant classes admit a common four-group proof. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample CondensedFacetTransport

namespace GroupedRows
open CondensedReturns (Entry groupCheck)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem indexed : entries.map Entry.key = keys := by decide +kernel

theorem grouping_checked : groupCheck entries plans rings = true := by decide +kernel

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  rw [← indexed] at member
  exact qualitatively_permanent facets returns inventory.2.2.2 separated
    grouping_checked rings_provide A member

theorem canonical_end_to_end (k : Nat × Nat) (hk : k ∈ keys)
    (A : Interaction) (h : Realizes k.1 k.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  end_to_end A ⟨k,hk,Equiv.refl _,h⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``distinct_orbits, ``indexed, ``inventory, ``facets, ``returns, ``separated,
      ``return_flow_of_row, ``template_bound, ``rings_provide, ``grouping_checked,
      ``qualitatively_permanent, ``end_to_end, ``canonical_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end GroupedRows
end Maths.SixSpeciesClassification
