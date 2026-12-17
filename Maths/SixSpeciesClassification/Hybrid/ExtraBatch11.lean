import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch11A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch11B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch11
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [1917, 2002, 744, 1110, 1426, 1741]

def keys : List Points.Key :=
  [(0x5ea591104,0x58a000004),
   (0x6a39a1104,0x2a2000004),
   (0x54a918c30,0x440018400),
   (0x2ec522328,0x248000300),
   (0x3a5c18a20,0xc10800),
   (0x3a5c18a24,0xc10800)]

theorem checked : indices.length = 6 ∧ indices.Nodup ∧ keys.length = 6 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows73 : List OptionalPilot.Row :=
  [⟨(0x5ea591104,0x58a000004),0x5ea591104,0x58a000004,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x6a39a1104,0x2a2000004),0x4ea591104,0x48a000004,![0, 1, 2, 3, 5, 4],![0, 1, 2, 3, 5, 4]⟩]

theorem aligned73 : rows73.all (WeakInventory.checked 0x5ea591104 0x58a000004) = true := by
  decide +kernel

theorem resolved73 : Extra.Resolves (rows73.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned73 ExtraHost73.cycles ExtraHost73.weak_refuted

def rows58 : List OptionalPilot.Row :=
  [⟨(0x54a918c30,0x440018400),0x2e8522328,0x248000300,![0, 4, 1, 2, 3, 5],![0, 2, 3, 4, 1, 5]⟩,
   ⟨(0x2ec522328,0x248000300),0x2ec522328,0x248000300,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned58 : rows58.all (WeakInventory.checked 0x2ec522328 0x248000300) = true := by
  decide +kernel

theorem resolved58 : Extra.Resolves (rows58.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned58 ExtraHost58.cycles ExtraHost58.weak_refuted

def rows64 : List OptionalPilot.Row :=
  [⟨(0x3a5c18a20,0xc10800),0x3a5c18a20,0xc10800,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x3a5c18a24,0xc10800),0x3a5c18a24,0xc10800,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned64 : rows64.all (WeakInventory.checked 0x3a5c18a24 0xc10800) = true := by
  decide +kernel

theorem resolved64 : Extra.Resolves (rows64.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned64 ExtraHost64.cycles ExtraHost64.weak_refuted

theorem exact_keys : keys =
    rows73.map OptionalPilot.Row.key ++
    (rows58.map OptionalPilot.Row.key ++
    (rows64.map OptionalPilot.Row.key)) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved73 <|
    Extra.join resolved58 <|
    resolved64

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned73, ``resolved73, ``aligned58, ``resolved58, ``aligned64, ``resolved64, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch11
