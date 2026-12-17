import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch15A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch15B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch15
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [1771, 1807, 1808]

def keys : List Points.Key :=
  [(0x64e8b0928,0x24e000000),
   (0x569198320,0x548008200),
   (0x769198320,0x748008200)]

theorem checked : indices.length = 3 ∧ indices.Nodup ∧ keys.length = 3 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows80 : List OptionalPilot.Row :=
  [⟨(0x64e8b0928,0x24e000000),0x64e8b0928,0x24e000000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned80 : rows80.all (WeakInventory.checked 0x64e8b0928 0x24e000000) = true := by
  decide +kernel

theorem resolved80 : Extra.Resolves (rows80.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned80 ExtraHost80.cycles ExtraHost80.weak_refuted

def rows69 : List OptionalPilot.Row :=
  [⟨(0x569198320,0x548008200),0x569198320,0x548008200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x769198320,0x748008200),0x769198320,0x748008200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned69 : rows69.all (WeakInventory.checked 0x769198320 0x748008200) = true := by
  decide +kernel

theorem resolved69 : Extra.Resolves (rows69.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned69 ExtraHost69.cycles ExtraHost69.weak_refuted

theorem exact_keys : keys =
    rows80.map OptionalPilot.Row.key ++
    (rows69.map OptionalPilot.Row.key) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved80 <|
    resolved69

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned80, ``resolved80, ``aligned69, ``resolved69, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch15
