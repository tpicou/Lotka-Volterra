import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch13A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch13B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch13
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [1148, 1422, 1514]

def keys : List Points.Key :=
  [(0x5e9158c20,0x69008800),
   (0x5e8158c20,0x68008800),
   (0x3a9570910,0x180500010)]

theorem checked : indices.length = 3 ∧ indices.Nodup ∧ keys.length = 3 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows53 : List OptionalPilot.Row :=
  [⟨(0x5e9158c20,0x69008800),0x5e9158c20,0x69008800,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x5e8158c20,0x68008800),0x5e8158c20,0x68008800,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned53 : rows53.all (WeakInventory.checked 0x5e9158c20 0x69008800) = true := by
  decide +kernel

theorem resolved53 : Extra.Resolves (rows53.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned53 ExtraHost53.cycles ExtraHost53.weak_refuted

def rows77 : List OptionalPilot.Row :=
  [⟨(0x3a9570910,0x180500010),0x3a9570910,0x180500010,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned77 : rows77.all (WeakInventory.checked 0x3a9570910 0x180500010) = true := by
  decide +kernel

theorem resolved77 : Extra.Resolves (rows77.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned77 ExtraHost77.cycles ExtraHost77.weak_refuted

theorem exact_keys : keys =
    rows53.map OptionalPilot.Row.key ++
    (rows77.map OptionalPilot.Row.key) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved53 <|
    resolved77

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned53, ``resolved53, ``aligned77, ``resolved77, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch13
