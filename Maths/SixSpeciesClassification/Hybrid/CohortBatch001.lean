import Maths.SixSpeciesClassification.LocalCertificateRows
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E8C21450N540400440Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E8C21450N540400440Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21850N4C1421000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21850N4C1421000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N62C20000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N62C20000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N582400020Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N582400020Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5ECC10804N584400004Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5ECC10804N584400004Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5ED1A0810N125100800Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5ED1A0810N125100800Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928248N640008240Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928248N640008240Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC4B0220N648010200Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC4B0220N648010200Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row76A508420N648008400Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row76A508420N648008400Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row76E988220N36C100200Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row76E988220N36C100200Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A34E2410N582480010Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A34E2410N582480010Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3862410N582800010Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3862410N582800010Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38E2410N582880010Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38E2410N582880010Return

/-! Generated from batches/001.tsv. Only this batch's pairs of row proofs are imported.
The indices select entire entries, including the packed return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.CohortBatch001
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x5e8c21450,0x540400440),TwoLossCoverage.Row5E8C21450N540400440.records⟩,
    ⟨(0x5e9c21850,0x4c1421000),TwoLossCoverage.Row5E9C21850N4C1421000.records⟩,
    ⟨(0x5eac22420,0x62c20000),TwoLossCoverage.Row5EAC22420N62C20000.records⟩,
    ⟨(0x5eac22420,0x582400020),TwoLossCoverage.Row5EAC22420N582400020.records⟩,
    ⟨(0x5ecc10804,0x584400004),TwoLossCoverage.Row5ECC10804N584400004.records⟩,
    ⟨(0x5ed1a0810,0x125100800),TwoLossCoverage.Row5ED1A0810N125100800.records⟩,
    ⟨(0x6e9928248,0x640008240),TwoLossCoverage.Row6E9928248N640008240.records⟩,
    ⟨(0x6ec4b0220,0x648010200),TwoLossCoverage.Row6EC4B0220N648010200.records⟩,
    ⟨(0x76a508420,0x648008400),TwoLossCoverage.Row76A508420N648008400.records⟩,
    ⟨(0x76e988220,0x36c100200),TwoLossCoverage.Row76E988220N36C100200.records⟩,
    ⟨(0x7a34e2410,0x582480010),TwoLossCoverage.Row7A34E2410N582480010.records⟩,
    ⟨(0x7a3862410,0x582800010),TwoLossCoverage.Row7A3862410N582800010.records⟩,
    ⟨(0x7a38e2410,0x582880010),TwoLossCoverage.Row7A38E2410N582880010.records⟩ ]

def keys := entries.map Entry.key

def locations : List (Fin 123) := [81, 84, 87, 89, 91, 92, 97, 102, 107, 108, 109, 110, 113]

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
    keys.length = 13 ∧ keys.Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 66 := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5E8C21450N540400440.excludes_cycle TwoLossCoverage.Row5E8C21450N540400440.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5E9C21850N4C1421000.excludes_cycle TwoLossCoverage.Row5E9C21850N4C1421000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5EAC22420N62C20000.excludes_cycle TwoLossCoverage.Row5EAC22420N62C20000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5EAC22420N582400020.excludes_cycle TwoLossCoverage.Row5EAC22420N582400020.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5ECC10804N584400004.excludes_cycle TwoLossCoverage.Row5ECC10804N584400004.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5ED1A0810N125100800.excludes_cycle TwoLossCoverage.Row5ED1A0810N125100800.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6E9928248N640008240.excludes_cycle TwoLossCoverage.Row6E9928248N640008240.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6EC4B0220N648010200.excludes_cycle TwoLossCoverage.Row6EC4B0220N648010200.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row76A508420N648008400.excludes_cycle TwoLossCoverage.Row76A508420N648008400.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row76E988220N36C100200.excludes_cycle TwoLossCoverage.Row76E988220N36C100200.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7A34E2410N582480010.excludes_cycle TwoLossCoverage.Row7A34E2410N582480010.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7A3862410N582800010.excludes_cycle TwoLossCoverage.Row7A3862410N582800010.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7A38E2410N582880010.excludes_cycle TwoLossCoverage.Row7A38E2410N582880010.cycles
    CondensedCatalogue.Verified.nil)))))))))))))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5E8C21450N540400440.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5E9C21850N4C1421000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5EAC22420N62C20000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5EAC22420N582400020.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5ECC10804N584400004.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5ED1A0810N125100800.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6E9928248N640008240.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6EC4B0220N648010200.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row76A508420N648008400.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row76E988220N36C100200.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7A34E2410N582480010.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7A3862410N582800010.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7A38E2410N582880010.covered
    CondensedReturns.Verified.nil)))))))))))))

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

end Maths.SixSpeciesClassification.Hybrid.CohortBatch001
