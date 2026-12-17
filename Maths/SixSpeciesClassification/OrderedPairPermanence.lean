import Maths.SixSpeciesClassification.OrderedPairLocal
import Maths.SixSpeciesClassification.OrderedPairCoverageInventory

/-! Two classes whose valid record scopes overlap. The local proof uses
all compatible scopes for a given root. It does not need separation. -/
namespace Maths.SixSpeciesClassification.OrderedPairCoverage
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys := entries.map Entry.key

theorem identified : keys = [(0x7238b0210,0x221020200),(0x7638b0210,0x221020200)] := by
  rfl

theorem identical : entries = OrderedPair.entries := by rfl

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  OrderedPair.permanent_of_refutations facets returns A member

theorem canonical_end_to_end (k : Nat × Nat) (hk : k ∈ keys)
    (A : Interaction) (h : Realizes k.1 k.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  end_to_end A ⟨k,hk,Equiv.refl _,h⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``identified, ``identical, ``facets, ``returns, ``end_to_end, ``canonical_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.OrderedPairCoverage
