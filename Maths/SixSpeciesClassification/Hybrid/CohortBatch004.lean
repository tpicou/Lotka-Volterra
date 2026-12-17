import Maths.SixSpeciesClassification.LocalCertificateRows
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC12420N4C2412000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC12420N4C2412000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22402N582400002Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22402N582400002Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N4C2422000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N4C2422000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EC490804N584400004Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row5EC490804N584400004Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E4470A08N680010008Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E4470A08N680010008Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6910420N4C2810000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6910420N4C2810000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6D10420N4C2C10000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6D10420N4C2C10000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928848N2E9008000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928848N2E9008000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EA928202N680008002Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EA928202N680008002Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC452808N688010008Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC452808N688010008Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC470A08N688010008Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC470A08N688010008Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EE908420N22A008020Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row6EE908420N22A008020Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row766190420N544100400Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row766190420N544100400Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row766590420N544500400Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row766590420N544500400Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row766990420N544900400Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row766990420N544900400Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3883410N682002010Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3883410N682002010Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A78A0404N126800004Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A78A0404N126800004Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A94A8210N708000210Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7A94A8210N708000210Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7AD810808N22C000808Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7AD810808N22C000808Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E34E2410N582480010Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E34E2410N582480010Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6190420N4C2090000Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6190420N4C2090000Return
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7EE410808N688010008Facet
import Maths.SixSpeciesClassification.TwoLossCoverage.Row7EE410808N688010008Return

/-! Generated from batches/004.tsv. Only this batch's pairs of row proofs are imported.
The indices select entire entries, including the packed return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.CohortBatch004
open Maths.Counterexample CondensedFacetTransport CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Entry :=
  [ ⟨(0x5eac12420,0x4c2412000),TwoLossCoverage.Row5EAC12420N4C2412000.records⟩,
    ⟨(0x5eac22402,0x582400002),TwoLossCoverage.Row5EAC22402N582400002.records⟩,
    ⟨(0x5eac22420,0x4c2422000),TwoLossCoverage.Row5EAC22420N4C2422000.records⟩,
    ⟨(0x5ec490804,0x584400004),TwoLossCoverage.Row5EC490804N584400004.records⟩,
    ⟨(0x6e4470a08,0x680010008),TwoLossCoverage.Row6E4470A08N680010008.records⟩,
    ⟨(0x6e6910420,0x4c2810000),TwoLossCoverage.Row6E6910420N4C2810000.records⟩,
    ⟨(0x6e6d10420,0x4c2c10000),TwoLossCoverage.Row6E6D10420N4C2C10000.records⟩,
    ⟨(0x6e9928848,0x2e9008000),TwoLossCoverage.Row6E9928848N2E9008000.records⟩,
    ⟨(0x6ea928202,0x680008002),TwoLossCoverage.Row6EA928202N680008002.records⟩,
    ⟨(0x6ec452808,0x688010008),TwoLossCoverage.Row6EC452808N688010008.records⟩,
    ⟨(0x6ec470a08,0x688010008),TwoLossCoverage.Row6EC470A08N688010008.records⟩,
    ⟨(0x6ee908420,0x22a008020),TwoLossCoverage.Row6EE908420N22A008020.records⟩,
    ⟨(0x766190420,0x544100400),TwoLossCoverage.Row766190420N544100400.records⟩,
    ⟨(0x766590420,0x544500400),TwoLossCoverage.Row766590420N544500400.records⟩,
    ⟨(0x766990420,0x544900400),TwoLossCoverage.Row766990420N544900400.records⟩,
    ⟨(0x7a3883410,0x682002010),TwoLossCoverage.Row7A3883410N682002010.records⟩,
    ⟨(0x7a78a0404,0x126800004),TwoLossCoverage.Row7A78A0404N126800004.records⟩,
    ⟨(0x7a94a8210,0x708000210),TwoLossCoverage.Row7A94A8210N708000210.records⟩,
    ⟨(0x7ad810808,0x22c000808),TwoLossCoverage.Row7AD810808N22C000808.records⟩,
    ⟨(0x7e34e2410,0x582480010),TwoLossCoverage.Row7E34E2410N582480010.records⟩,
    ⟨(0x7e6190420,0x4c2090000),TwoLossCoverage.Row7E6190420N4C2090000.records⟩,
    ⟨(0x7ee410808,0x688010008),TwoLossCoverage.Row7EE410808N688010008.records⟩ ]

def keys := entries.map Entry.key

def locations : List (Fin 123) := [85, 86, 88, 90, 93, 94, 96, 98, 99, 100, 101, 103, 104, 105, 106, 111, 114, 115, 117, 118, 120, 122]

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
    keys.length = 22 ∧ keys.Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 105 := by
  decide +kernel

theorem facets : CondensedCatalogue.Verified (entries.map Entry.key) :=
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5EAC12420N4C2412000.excludes_cycle TwoLossCoverage.Row5EAC12420N4C2412000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5EAC22402N582400002.excludes_cycle TwoLossCoverage.Row5EAC22402N582400002.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5EAC22420N4C2422000.excludes_cycle TwoLossCoverage.Row5EAC22420N4C2422000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row5EC490804N584400004.excludes_cycle TwoLossCoverage.Row5EC490804N584400004.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6E4470A08N680010008.excludes_cycle TwoLossCoverage.Row6E4470A08N680010008.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6E6910420N4C2810000.excludes_cycle TwoLossCoverage.Row6E6910420N4C2810000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6E6D10420N4C2C10000.excludes_cycle TwoLossCoverage.Row6E6D10420N4C2C10000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6E9928848N2E9008000.excludes_cycle TwoLossCoverage.Row6E9928848N2E9008000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6EA928202N680008002.excludes_cycle TwoLossCoverage.Row6EA928202N680008002.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6EC452808N688010008.excludes_cycle TwoLossCoverage.Row6EC452808N688010008.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6EC470A08N688010008.excludes_cycle TwoLossCoverage.Row6EC470A08N688010008.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row6EE908420N22A008020.excludes_cycle TwoLossCoverage.Row6EE908420N22A008020.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row766190420N544100400.excludes_cycle TwoLossCoverage.Row766190420N544100400.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row766590420N544500400.excludes_cycle TwoLossCoverage.Row766590420N544500400.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row766990420N544900400.excludes_cycle TwoLossCoverage.Row766990420N544900400.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7A3883410N682002010.excludes_cycle TwoLossCoverage.Row7A3883410N682002010.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7A78A0404N126800004.excludes_cycle TwoLossCoverage.Row7A78A0404N126800004.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7A94A8210N708000210.excludes_cycle TwoLossCoverage.Row7A94A8210N708000210.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7AD810808N22C000808.excludes_cycle TwoLossCoverage.Row7AD810808N22C000808.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7E34E2410N582480010.excludes_cycle TwoLossCoverage.Row7E34E2410N582480010.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7E6190420N4C2090000.excludes_cycle TwoLossCoverage.Row7E6190420N4C2090000.cycles
    (CondensedCatalogue.Verified.cons TwoLossCoverage.Row7EE410808N688010008.excludes_cycle TwoLossCoverage.Row7EE410808N688010008.cycles
    CondensedCatalogue.Verified.nil))))))))))))))))))))))

theorem returns : CondensedReturns.Verified entries :=
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5EAC12420N4C2412000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5EAC22402N582400002.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5EAC22420N4C2422000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row5EC490804N584400004.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6E4470A08N680010008.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6E6910420N4C2810000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6E6D10420N4C2C10000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6E9928848N2E9008000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6EA928202N680008002.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6EC452808N688010008.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6EC470A08N688010008.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row6EE908420N22A008020.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row766190420N544100400.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row766590420N544500400.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row766990420N544900400.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7A3883410N682002010.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7A78A0404N126800004.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7A94A8210N708000210.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7AD810808N22C000808.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7E34E2410N582480010.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7E6190420N4C2090000.covered
    (CondensedReturns.Verified.cons TwoLossCoverage.Row7EE410808N688010008.covered
    CondensedReturns.Verified.nil))))))))))))))))))))))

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

end Maths.SixSpeciesClassification.Hybrid.CohortBatch004
