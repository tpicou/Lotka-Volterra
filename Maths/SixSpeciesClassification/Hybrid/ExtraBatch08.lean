import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch08A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch08B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch08
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [1913, 1914, 900, 978, 1047, 2090]

def keys : List Points.Key :=
  [(0x4c6c18328,0x40018200),
   (0x6e8198530,0x440018400),
   (0x6ea518220,0x6a008000),
   (0x6e3518808,0xa3008000),
   (0x6eb928408,0x6c2008000),
   (0x6cc898420,0x40890000)]

theorem checked : indices.length = 6 ∧ indices.Nodup ∧ keys.length = 6 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows72 : List OptionalPilot.Row :=
  [⟨(0x4c6c18328,0x40018200),0x2e8198530,0x40018400,![0, 1, 2, 4, 3, 5],![0, 1, 2, 4, 3, 5]⟩,
   ⟨(0x6e8198530,0x440018400),0x6e8198530,0x440018400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned72 : rows72.all (WeakInventory.checked 0x6e8198530 0x440018400) = true := by
  decide +kernel

theorem resolved72 : Extra.Resolves (rows72.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned72 ExtraHost72.cycles ExtraHost72.weak_refuted

def rows13 : List OptionalPilot.Row :=
  [⟨(0x6ea518220,0x6a008000),0xc8da0b22,0x400b20,![4, 2, 0, 5, 1, 3],![2, 4, 1, 5, 0, 3]⟩,
   ⟨(0x6e3518808,0xa3008000),0xc8da0722,0x400720,![2, 4, 0, 5, 1, 3],![2, 4, 0, 5, 1, 3]⟩,
   ⟨(0x6eb928408,0x6c2008000),0xc8da0f22,0x400f20,![2, 4, 0, 5, 3, 1],![2, 5, 0, 4, 1, 3]⟩,
   ⟨(0x6cc898420,0x40890000),0xc8da0322,0x400320,![4, 2, 0, 1, 5, 3],![2, 3, 1, 5, 0, 4]⟩]

theorem aligned13 : rows13.all (WeakInventory.checked 0xc8da0f22 0x400f20) = true := by
  decide +kernel

theorem resolved13 : Extra.Resolves (rows13.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned13 ExtraHost13.cycles ExtraHost13.weak_refuted

theorem exact_keys : keys =
    rows72.map OptionalPilot.Row.key ++
    (rows13.map OptionalPilot.Row.key) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved72 <|
    resolved13

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned72, ``resolved72, ``aligned13, ``resolved13, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch08
