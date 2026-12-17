import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch10A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch10B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch10
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [833, 1786, 832, 1776, 445, 449, 1481, 1905]

def keys : List Points.Key :=
  [(0x3a5c12620,0x384000000),
   (0x3a5c52620,0x384000000),
   (0x3a5c12620,0xc10400),
   (0x3a94b0528,0x430400),
   (0x3c5c18c10,0x380410010),
   (0x7c5c18c10,0x780410010),
   (0x4cd8d2820,0x84880020),
   (0x3e34e2410,0x182480010)]

theorem checked : indices.length = 8 ∧ indices.Nodup ∧ keys.length = 8 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows67 : List OptionalPilot.Row :=
  [⟨(0x3a5c12620,0x384000000),0x3a5c12620,0x384000000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x3a5c52620,0x384000000),0x3a5c52620,0x384000000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned67 : rows67.all (WeakInventory.checked 0x3a5c52620 0x384000000) = true := by
  decide +kernel

theorem resolved67 : Extra.Resolves (rows67.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned67 ExtraHost67.cycles ExtraHost67.weak_refuted

def rows65 : List OptionalPilot.Row :=
  [⟨(0x3a5c12620,0xc10400),0x3a94b0520,0x430400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x3a94b0528,0x430400),0x3a94b0528,0x430400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned65 : rows65.all (WeakInventory.checked 0x3a94b0528 0x430400) = true := by
  decide +kernel

theorem resolved65 : Extra.Resolves (rows65.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned65 ExtraHost65.cycles ExtraHost65.weak_refuted

def rows26 : List OptionalPilot.Row :=
  [⟨(0x3c5c18c10,0x380410010),0x3c5c18c10,0x380410010,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x7c5c18c10,0x780410010),0x7c5c18c10,0x780410010,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned26 : rows26.all (WeakInventory.checked 0x7c5c18c10 0x780410010) = true := by
  decide +kernel

theorem resolved26 : Extra.Resolves (rows26.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned26 ExtraHost26.cycles ExtraHost26.weak_refuted

def rows71 : List OptionalPilot.Row :=
  [⟨(0x4cd8d2820,0x84880020),0x3634e2410,0x102480010,![0, 1, 2, 3, 5, 4],![0, 1, 2, 3, 5, 4]⟩,
   ⟨(0x3e34e2410,0x182480010),0x3e34e2410,0x182480010,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned71 : rows71.all (WeakInventory.checked 0x3e34e2410 0x182480010) = true := by
  decide +kernel

theorem resolved71 : Extra.Resolves (rows71.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned71 ExtraHost71.cycles ExtraHost71.weak_refuted

theorem exact_keys : keys =
    rows67.map OptionalPilot.Row.key ++
    (rows65.map OptionalPilot.Row.key ++
    (rows26.map OptionalPilot.Row.key ++
    (rows71.map OptionalPilot.Row.key))) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved67 <|
    Extra.join resolved65 <|
    Extra.join resolved26 <|
    resolved71

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned67, ``resolved67, ``aligned65, ``resolved65, ``aligned26, ``resolved26, ``aligned71, ``resolved71, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch10
