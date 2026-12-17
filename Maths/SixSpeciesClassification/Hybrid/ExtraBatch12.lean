import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch12A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch12B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch12
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [801, 1046, 923, 927, 1782]

def keys : List Points.Key :=
  [(0x78e868420,0x20a028000),
   (0x74d8a8a10,0x209028200),
   (0x5ed190220,0x54c000200),
   (0x7ed190220,0x74c000200),
   (0x366c58520,0x240018400)]

theorem checked : indices.length = 5 ∧ indices.Nodup ∧ keys.length = 5 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows57 : List OptionalPilot.Row :=
  [⟨(0x78e868420,0x20a028000),0x74d8a8810,0x209028000,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩,
   ⟨(0x74d8a8a10,0x209028200),0x74d8a8a10,0x209028200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned57 : rows57.all (WeakInventory.checked 0x74d8a8a10 0x209028200) = true := by
  decide +kernel

theorem resolved57 : Extra.Resolves (rows57.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned57 ExtraHost57.cycles ExtraHost57.weak_refuted

def rows55 : List OptionalPilot.Row :=
  [⟨(0x5ed190220,0x54c000200),0x5ed190220,0x54c000200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x7ed190220,0x74c000200),0x7ed190220,0x74c000200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned55 : rows55.all (WeakInventory.checked 0x7ed190220 0x74c000200) = true := by
  decide +kernel

theorem resolved55 : Extra.Resolves (rows55.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned55 ExtraHost55.cycles ExtraHost55.weak_refuted

def rows82 : List OptionalPilot.Row :=
  [⟨(0x366c58520,0x240018400),0x366c58520,0x240018400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned82 : rows82.all (WeakInventory.checked 0x366c58520 0x240018400) = true := by
  decide +kernel

theorem resolved82 : Extra.Resolves (rows82.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned82 ExtraHost82.cycles ExtraHost82.weak_refuted

theorem exact_keys : keys =
    rows57.map OptionalPilot.Row.key ++
    (rows55.map OptionalPilot.Row.key ++
    (rows82.map OptionalPilot.Row.key)) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved57 <|
    Extra.join resolved55 <|
    resolved82

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned57, ``resolved57, ``aligned55, ``resolved55, ``aligned82, ``resolved82, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch12
