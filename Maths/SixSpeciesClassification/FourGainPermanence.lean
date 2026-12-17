import Maths.SixSpeciesClassification.FourGainCoverageInventory
import Maths.SixSpeciesClassification.FourGainLocal

/-! Two concrete sign patterns with multiple possible gains. Membership
in the previous local proof is checked for the entire record list. -/
namespace Maths.SixSpeciesClassification.FourGainCoverage
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def keys := entries.map Entry.key

theorem identified : keys = [(0x7a39a1104,0x3a2000004),(0x663918c20,0x440900400)] := by
  rfl

theorem placed : ∀ e ∈ entries, e ∈ FourGain.entries := by
  have i : 68 < FourGain.entries.length := by rw [FourGain.inventory.1]; decide
  have j : 79 < FourGain.entries.length := by rw [FourGain.inventory.1]; decide
  have eq : entries = [FourGain.entries[68]'i, FourGain.entries[79]'j] := by rfl
  intro e he
  rw [eq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact List.getElem_mem i
  · exact List.getElem_mem j

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  refine permanent_of_local_exclusion facets returns inventory.2.2.2 ?_ ?_ A member
  · exact fun e he => FourGain.separated e (placed e he)
  · exact fun e he => FourGain.all_local_exclusions e (placed e he)

theorem canonical_end_to_end (k : Nat × Nat) (hk : k ∈ keys)
    (A : Interaction) (h : Realizes k.1 k.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  end_to_end A ⟨k,hk,Equiv.refl _,h⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``identified, ``placed, ``facets, ``returns, ``end_to_end, ``canonical_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.FourGainCoverage
