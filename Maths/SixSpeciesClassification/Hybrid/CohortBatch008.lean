import Maths.SixSpeciesClassification.LocalCertificateRows
import Maths.SixSpeciesClassification.FourSourceCoverage.Row663918460N440900400Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row663918460N440900400Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row666898220N224000220Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row666898220N224000220Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row66A909620N26A008000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row66A909620N26A008000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row66A928620N26A008000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row66A928620N26A008000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row6A5910802NA4800002Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row6A5910802NA4800002Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7218A2410N500880010Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7218A2410N500880010Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row723862408N222020008Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row723862408N222020008Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7634E2410N502480010Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7634E2410N502480010Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row766190420N442090000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row766190420N442090000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row766D10420N64800400Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row766D10420N64800400Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7A3862408N222020008Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7A3862408N222020008Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7A69A1104N3A6000004Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7A69A1104N3A6000004Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7AA862208N3AA000008Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7AA862208N3AA000008Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7AB862208N3AA000008Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row7AB862208N3AA000008Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56A520420N62420000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56A520420N62420000Return
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AD20420N62C20000Facet
import Maths.SixSpeciesClassification.FourSourceCoverage.Row56AD20420N62C20000Return

/-! Generated from batches/008.tsv. Only this batch's pairs of row proofs are imported.
The indices select entire entries, including the packed return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.CohortBatch008
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x663918460,0x440900400),FourSourceCoverage.Row663918460N440900400.records⟩,
    ⟨(0x666898220,0x224000220),FourSourceCoverage.Row666898220N224000220.records⟩,
    ⟨(0x66a909620,0x26a008000),FourSourceCoverage.Row66A909620N26A008000.records⟩,
    ⟨(0x66a928620,0x26a008000),FourSourceCoverage.Row66A928620N26A008000.records⟩,
    ⟨(0x6a5910802,0xa4800002),FourSourceCoverage.Row6A5910802NA4800002.records⟩,
    ⟨(0x7218a2410,0x500880010),FourSourceCoverage.Row7218A2410N500880010.records⟩,
    ⟨(0x723862408,0x222020008),FourSourceCoverage.Row723862408N222020008.records⟩,
    ⟨(0x7634e2410,0x502480010),FourSourceCoverage.Row7634E2410N502480010.records⟩,
    ⟨(0x766190420,0x442090000),FourSourceCoverage.Row766190420N442090000.records⟩,
    ⟨(0x766d10420,0x64800400),FourSourceCoverage.Row766D10420N64800400.records⟩,
    ⟨(0x7a3862408,0x222020008),FourSourceCoverage.Row7A3862408N222020008.records⟩,
    ⟨(0x7a69a1104,0x3a6000004),FourSourceCoverage.Row7A69A1104N3A6000004.records⟩,
    ⟨(0x7aa862208,0x3aa000008),FourSourceCoverage.Row7AA862208N3AA000008.records⟩,
    ⟨(0x7ab862208,0x3aa000008),FourSourceCoverage.Row7AB862208N3AA000008.records⟩,
    ⟨(0x56a520420,0x62420000),FourSourceCoverage.Row56A520420N62420000.records⟩,
    ⟨(0x56ad20420,0x62c20000),FourSourceCoverage.Row56AD20420N62C20000.records⟩ ]

def keys := entries.map Entry.key

def locations : List (Fin 123) := [38, 39, 42, 43, 44, 51, 52, 58, 60, 63, 67, 71, 74, 76, 77, 78]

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
    keys.length = 16 ∧ keys.Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 67 := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row663918460N440900400.excludes_cycle FourSourceCoverage.Row663918460N440900400.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row666898220N224000220.excludes_cycle FourSourceCoverage.Row666898220N224000220.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row66A909620N26A008000.excludes_cycle FourSourceCoverage.Row66A909620N26A008000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row66A928620N26A008000.excludes_cycle FourSourceCoverage.Row66A928620N26A008000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row6A5910802NA4800002.excludes_cycle FourSourceCoverage.Row6A5910802NA4800002.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row7218A2410N500880010.excludes_cycle FourSourceCoverage.Row7218A2410N500880010.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row723862408N222020008.excludes_cycle FourSourceCoverage.Row723862408N222020008.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row7634E2410N502480010.excludes_cycle FourSourceCoverage.Row7634E2410N502480010.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row766190420N442090000.excludes_cycle FourSourceCoverage.Row766190420N442090000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row766D10420N64800400.excludes_cycle FourSourceCoverage.Row766D10420N64800400.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row7A3862408N222020008.excludes_cycle FourSourceCoverage.Row7A3862408N222020008.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row7A69A1104N3A6000004.excludes_cycle FourSourceCoverage.Row7A69A1104N3A6000004.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row7AA862208N3AA000008.excludes_cycle FourSourceCoverage.Row7AA862208N3AA000008.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row7AB862208N3AA000008.excludes_cycle FourSourceCoverage.Row7AB862208N3AA000008.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row56A520420N62420000.excludes_cycle FourSourceCoverage.Row56A520420N62420000.cycles
    (CondensedCatalogue.Verified.cons FourSourceCoverage.Row56AD20420N62C20000.excludes_cycle FourSourceCoverage.Row56AD20420N62C20000.cycles
    CondensedCatalogue.Verified.nil))))))))))))))))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons FourSourceCoverage.Row663918460N440900400.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row666898220N224000220.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row66A909620N26A008000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row66A928620N26A008000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row6A5910802NA4800002.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row7218A2410N500880010.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row723862408N222020008.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row7634E2410N502480010.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row766190420N442090000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row766D10420N64800400.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row7A3862408N222020008.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row7A69A1104N3A6000004.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row7AA862208N3AA000008.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row7AB862208N3AA000008.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row56A520420N62420000.covered
    (CondensedReturns.Verified.cons FourSourceCoverage.Row56AD20420N62C20000.covered
    CondensedReturns.Verified.nil))))))))))))))))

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

end Maths.SixSpeciesClassification.Hybrid.CohortBatch008
