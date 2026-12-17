import Maths.SixSpeciesClassification.PentagonRows
import Maths.SixSpeciesClassification.PentagonCoverageInventory
import Maths.SixSpeciesClassification.InitialCertificateRows

/-! Both refutations for each of the eight signed profiles with a pentagon.
The two independently generated inventories agree definitionally. -/
namespace Maths.SixSpeciesClassification.PentagonCoverage
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def keys := entries.map Entry.key

theorem identical : entries = PentagonRows.entries := by rfl

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  obtain ⟨facet,cycles⟩ := facets.lookup k hk
  apply InitialCertificateRows.transport h cycles
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
  have mem : e ∈ PentagonRows.entries := identical ▸ he
  exact PentagonRows.qualitative_of_refutations mem facet (returns.lookup e he) _ h

theorem canonical_end_to_end (k : Nat × Nat) (hk : k ∈ keys)
    (A : Interaction) (h : Realizes k.1 k.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  end_to_end A ⟨k,hk,Equiv.refl _,h⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``inventory, ``identical, ``facets, ``returns, ``InitialCertificateRows.transport,
      ``end_to_end, ``canonical_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.PentagonCoverage
