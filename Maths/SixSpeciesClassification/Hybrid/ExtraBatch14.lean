import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch14A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch14B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch14
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [517, 1536, 1526, 1978]

def keys : List Points.Key :=
  [(0x6e6528808,0x480500000),
   (0x3e5c98804,0x280018000),
   (0x6ce962420,0x6900020),
   (0x5cb868310,0x9028200)]

theorem checked : indices.length = 4 ∧ indices.Nodup ∧ keys.length = 4 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows61 : List OptionalPilot.Row :=
  [⟨(0x6e6528808,0x480500000),0x3e4c98804,0x280018000,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩,
   ⟨(0x3e5c98804,0x280018000),0x3e5c98804,0x280018000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned61 : rows61.all (WeakInventory.checked 0x3e5c98804 0x280018000) = true := by
  decide +kernel

theorem resolved61 : Extra.Resolves (rows61.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned61 ExtraHost61.cycles ExtraHost61.weak_refuted

def rows78 : List OptionalPilot.Row :=
  [⟨(0x6ce962420,0x6900020),0x6ce962420,0x6900020,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned78 : rows78.all (WeakInventory.checked 0x6ce962420 0x6900020) = true := by
  decide +kernel

theorem resolved78 : Extra.Resolves (rows78.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned78 ExtraHost78.cycles ExtraHost78.weak_refuted

def rows84 : List OptionalPilot.Row :=
  [⟨(0x5cb868310,0x9028200),0x5cb868310,0x9028200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned84 : rows84.all (WeakInventory.checked 0x5cb868310 0x9028200) = true := by
  decide +kernel

theorem resolved84 : Extra.Resolves (rows84.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned84 ExtraHost84.cycles ExtraHost84.weak_refuted

theorem exact_keys : keys =
    rows61.map OptionalPilot.Row.key ++
    (rows78.map OptionalPilot.Row.key ++
    (rows84.map OptionalPilot.Row.key)) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved61 <|
    Extra.join resolved78 <|
    resolved84

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned61, ``resolved61, ``aligned78, ``resolved78, ``aligned84, ``resolved84, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch14
