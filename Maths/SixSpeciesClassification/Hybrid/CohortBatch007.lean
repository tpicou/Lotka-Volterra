import Maths.SixSpeciesClassification.LocalCertificateRows
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC492820NA4480020Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC492820NA4480020Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4B0820NA8030020Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4B0820NA8030020Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4D2820NA4480020Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4D2820NA4480020Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4ECC52820NA4C00020Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row4ECC52820NA4C00020Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row566968520N166100000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row566968520N166100000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N62C20000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N62C20000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N442422000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N442422000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N502400020Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N502400020Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N62C60000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N62C60000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N442422000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N442422000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21850N480421000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21850N480421000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5A9CB0810N481430000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5A9CB0810N481430000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA462420N62460000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA462420N62460000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA4A1810N4C0421000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA4A1810N4C0421000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N62420000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N62420000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N122500020Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N122500020Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EC552104N54C000100Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row5EC552104N54C000100Return

/-! Generated from batches/007.tsv. Only this batch's pairs of row proofs are imported.
The indices select entire entries, including the packed return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.CohortBatch007
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x4ec492820,0xa4480020),FourSourceCoverage.Row4EC492820NA4480020.records⟩,
    ⟨(0x4ec4b0820,0xa8030020),FourSourceCoverage.Row4EC4B0820NA8030020.records⟩,
    ⟨(0x4ec4d2820,0xa4480020),FourSourceCoverage.Row4EC4D2820NA4480020.records⟩,
    ⟨(0x4ecc52820,0xa4c00020),FourSourceCoverage.Row4ECC52820NA4C00020.records⟩,
    ⟨(0x566968520,0x166100000),FourSourceCoverage.Row566968520N166100000.records⟩,
    ⟨(0x56ac22420,0x62c20000),FourSourceCoverage.Row56AC22420N62C20000.records⟩,
    ⟨(0x56ac22420,0x442422000),FourSourceCoverage.Row56AC22420N442422000.records⟩,
    ⟨(0x56ac22420,0x502400020),FourSourceCoverage.Row56AC22420N502400020.records⟩,
    ⟨(0x56ac62420,0x62c60000),FourSourceCoverage.Row56AC62420N62C60000.records⟩,
    ⟨(0x56ac62420,0x442422000),FourSourceCoverage.Row56AC62420N442422000.records⟩,
    ⟨(0x5a8c21850,0x480421000),FourSourceCoverage.Row5A8C21850N480421000.records⟩,
    ⟨(0x5a9cb0810,0x481430000),FourSourceCoverage.Row5A9CB0810N481430000.records⟩,
    ⟨(0x5ea462420,0x62460000),FourSourceCoverage.Row5EA462420N62460000.records⟩,
    ⟨(0x5ea4a1810,0x4c0421000),FourSourceCoverage.Row5EA4A1810N4C0421000.records⟩,
    ⟨(0x5ea520420,0x62420000),FourSourceCoverage.Row5EA520420N62420000.records⟩,
    ⟨(0x5ea520420,0x122500020),FourSourceCoverage.Row5EA520420N122500020.records⟩,
    ⟨(0x5ec552104,0x54c000100),FourSourceCoverage.Row5EC552104N54C000100.records⟩ ]

def keys := entries.map Entry.key

def locations : List (Fin 123) := [6, 7, 8, 10, 12, 15, 16, 17, 18, 19, 22, 27, 32, 33, 34, 35, 36]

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
    keys.length = 17 ∧ keys.Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 75 := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row4EC492820NA4480020.excludes_cycle FourSourceCoverage.Row4EC492820NA4480020.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row4EC4B0820NA8030020.excludes_cycle FourSourceCoverage.Row4EC4B0820NA8030020.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row4EC4D2820NA4480020.excludes_cycle FourSourceCoverage.Row4EC4D2820NA4480020.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row4ECC52820NA4C00020.excludes_cycle FourSourceCoverage.Row4ECC52820NA4C00020.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row566968520N166100000.excludes_cycle FourSourceCoverage.Row566968520N166100000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row56AC22420N62C20000.excludes_cycle FourSourceCoverage.Row56AC22420N62C20000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row56AC22420N442422000.excludes_cycle FourSourceCoverage.Row56AC22420N442422000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row56AC22420N502400020.excludes_cycle FourSourceCoverage.Row56AC22420N502400020.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row56AC62420N62C60000.excludes_cycle FourSourceCoverage.Row56AC62420N62C60000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row56AC62420N442422000.excludes_cycle FourSourceCoverage.Row56AC62420N442422000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row5A8C21850N480421000.excludes_cycle FourSourceCoverage.Row5A8C21850N480421000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row5A9CB0810N481430000.excludes_cycle FourSourceCoverage.Row5A9CB0810N481430000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row5EA462420N62460000.excludes_cycle FourSourceCoverage.Row5EA462420N62460000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row5EA4A1810N4C0421000.excludes_cycle FourSourceCoverage.Row5EA4A1810N4C0421000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row5EA520420N62420000.excludes_cycle FourSourceCoverage.Row5EA520420N62420000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row5EA520420N122500020.excludes_cycle FourSourceCoverage.Row5EA520420N122500020.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row5EC552104N54C000100.excludes_cycle FourSourceCoverage.Row5EC552104N54C000100.cycles
    CondensedCatalogue.Verified.nil)))))))))))))))))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons FourSourceCoverage.Row4EC492820NA4480020.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row4EC4B0820NA8030020.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row4EC4D2820NA4480020.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row4ECC52820NA4C00020.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row566968520N166100000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row56AC22420N62C20000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row56AC22420N442422000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row56AC22420N502400020.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row56AC62420N62C60000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row56AC62420N442422000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row5A8C21850N480421000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row5A9CB0810N481430000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row5EA462420N62460000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row5EA4A1810N4C0421000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row5EA520420N62420000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row5EA520420N122500020.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row5EC552104N54C000100.covered
    CondensedReturns.Verified.nil)))))))))))))))))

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

end Maths.SixSpeciesClassification.Hybrid.CohortBatch007
