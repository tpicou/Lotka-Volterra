import Maths.SixSpeciesClassification.LocalCertificateRows
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E8C21850N4C0421000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E8C21850N4C0421000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21450N541400440Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21450N541400440Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7AB862408N22A020008Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7AB862408N22A020008Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E3883410N682002010Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E3883410N682002010Return

/-! Generated from batches/002.tsv. Only this batch's pairs of row proofs are imported.
The indices select entire entries, including the packed return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.CohortBatch002
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x5e8c21850,0x4c0421000),TwoLossCoverage.Row5E8C21850N4C0421000.records⟩,
    ⟨(0x5e9c21450,0x541400440),TwoLossCoverage.Row5E9C21450N541400440.records⟩,
    ⟨(0x7ab862408,0x22a020008),TwoLossCoverage.Row7AB862408N22A020008.records⟩,
    ⟨(0x7e3883410,0x682002010),TwoLossCoverage.Row7E3883410N682002010.records⟩ ]

def keys := entries.map Entry.key

def locations : List (Fin 123) := [82, 83, 116, 119]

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
    keys.length = 4 ∧ keys.Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 17 := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5E8C21850N4C0421000.excludes_cycle TwoLossCoverage.Row5E8C21850N4C0421000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5E9C21450N541400440.excludes_cycle TwoLossCoverage.Row5E9C21450N541400440.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7AB862408N22A020008.excludes_cycle TwoLossCoverage.Row7AB862408N22A020008.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7E3883410N682002010.excludes_cycle TwoLossCoverage.Row7E3883410N682002010.cycles
    CondensedCatalogue.Verified.nil))))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5E8C21850N4C0421000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5E9C21450N541400440.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7AB862408N22A020008.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7E3883410N682002010.covered
    CondensedReturns.Verified.nil))))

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

end Maths.SixSpeciesClassification.Hybrid.CohortBatch002
