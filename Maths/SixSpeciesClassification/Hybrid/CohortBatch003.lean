import Maths.SixSpeciesClassification.LocalCertificateRows
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6CB0420N4C2C90000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6CB0420N4C2C90000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38A2410N582880010Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38A2410N582880010Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6590420N4C2490000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6590420N4C2490000Return

/-! Generated from batches/003.tsv. Only this batch's pairs of row proofs are imported.
The indices select entire entries, including the packed return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.CohortBatch003
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x6e6cb0420,0x4c2c90000),TwoLossCoverage.Row6E6CB0420N4C2C90000.records⟩,
    ⟨(0x7a38a2410,0x582880010),TwoLossCoverage.Row7A38A2410N582880010.records⟩,
    ⟨(0x7e6590420,0x4c2490000),TwoLossCoverage.Row7E6590420N4C2490000.records⟩ ]

def keys := entries.map Entry.key

def locations : List (Fin 123) := [95, 112, 121]

private def localIndex (i : Fin 123) : Fin LocalCertificateRows.entries.length :=
  ⟨i.val, by rw [LocalCertificateRows.inventory.1]; exact i.isLt⟩

theorem identified :
    entries = locations.map (fun i => LocalCertificateRows.entries.get (localIndex i)) := by
  rfl

theorem placed : ∀ e ∈ entries, e ∈ LocalCertificateRows.entries := by
  rw [identified]
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact List.get_mem LocalCertificateRows.entries (localIndex i)

theorem inventory :
    keys.length = 3 ∧ keys.Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 18 := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6E6CB0420N4C2C90000.excludes_cycle TwoLossCoverage.Row6E6CB0420N4C2C90000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7A38A2410N582880010.excludes_cycle TwoLossCoverage.Row7A38A2410N582880010.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7E6590420N4C2490000.excludes_cycle TwoLossCoverage.Row7E6590420N4C2490000.cycles
    CondensedCatalogue.Verified.nil)))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6E6CB0420N4C2C90000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7A38A2410N582880010.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7E6590420N4C2490000.covered
    CondensedReturns.Verified.nil)))

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  LocalCertificateRows.permanent_of_refutations_for_subset entries placed facets returns A member

theorem canonical_end_to_end (k : Nat × Nat) (hk : k ∈ keys)
    (A : Interaction) (h : Realizes k.1 k.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  end_to_end A ⟨k,hk,Equiv.refl _,h⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``identified, ``placed, ``inventory, ``facets, ``returns, ``end_to_end, ``canonical_end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.CohortBatch003
