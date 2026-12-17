import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch06A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch06B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch06
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [164, 796, 837, 839, 841, 4, 5, 103, 105, 1772, 2077, 2140, 2148, 2167]

def keys : List Points.Key :=
  [(0x7cb8b0810,0x838a0000),
   (0x7cb8a8810,0x838a0000),
   (0x7cb898810,0x83880000),
   (0x6c7d22810,0x83822000),
   (0x7c7d22810,0x83822000),
   (0x6ec810820,0xe4800000),
   (0x7ec420820,0xe8020000),
   (0x7a3920810,0x321000800),
   (0x7e3920420,0x322000020),
   (0x3eb512808,0x180500000),
   (0x5ccc0a810,0x18c000000),
   (0x3e9512808,0x180500000),
   (0x3ea512808,0x180500000),
   (0x6c7922408,0x6900000)]

theorem checked : indices.length = 14 ∧ indices.Nodup ∧ keys.length = 14 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows46 : List OptionalPilot.Row :=
  [⟨(0x7cb8b0810,0x838a0000),0x7c7c22810,0x83822000,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x7cb8a8810,0x838a0000),0x7c7922810,0x83822000,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x7cb898810,0x83880000),0x7c7522810,0x83022000,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x6c7d22810,0x83822000),0x6c7d22810,0x83822000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x7c7d22810,0x83822000),0x7c7d22810,0x83822000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned46 : rows46.all (WeakInventory.checked 0x7c7d22810 0x83822000) = true := by
  decide +kernel

theorem resolved46 : Extra.Resolves (rows46.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned46 ExtraHost46.cycles ExtraHost46.weak_refuted

def rows44 : List OptionalPilot.Row :=
  [⟨(0x6ec810820,0xe4800000),0x763820420,0x322000020,![2, 3, 1, 0, 4, 5],![3, 2, 0, 1, 4, 5]⟩,
   ⟨(0x7ec420820,0xe8020000),0x7e3820420,0x322000020,![2, 3, 0, 1, 4, 5],![2, 3, 0, 1, 4, 5]⟩,
   ⟨(0x7a3920810,0x321000800),0x763920420,0x322000020,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩,
   ⟨(0x7e3920420,0x322000020),0x7e3920420,0x322000020,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned44 : rows44.all (WeakInventory.checked 0x7e3920420 0x322000020) = true := by
  decide +kernel

theorem resolved44 : Extra.Resolves (rows44.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned44 ExtraHost44.cycles ExtraHost44.weak_refuted

def rows81 : List OptionalPilot.Row :=
  [⟨(0x3eb512808,0x180500000),0x3eb512808,0x180500000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x5ccc0a810,0x18c000000),0x3e8512808,0x180500000,![0, 1, 2, 4, 3, 5],![0, 1, 2, 4, 3, 5]⟩,
   ⟨(0x3e9512808,0x180500000),0x3e9512808,0x180500000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x3ea512808,0x180500000),0x3ea512808,0x180500000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x6c7922408,0x6900000),0x1eb512808,0x180500000,![0, 1, 2, 3, 5, 4],![0, 1, 2, 3, 5, 4]⟩]

theorem aligned81 : rows81.all (WeakInventory.checked 0x3eb512808 0x180500000) = true := by
  decide +kernel

theorem resolved81 : Extra.Resolves (rows81.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned81 ExtraHost81.cycles ExtraHost81.weak_refuted

theorem exact_keys : keys =
    rows46.map OptionalPilot.Row.key ++
    (rows44.map OptionalPilot.Row.key ++
    (rows81.map OptionalPilot.Row.key)) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved46 <|
    Extra.join resolved44 <|
    resolved81

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned46, ``resolved46, ``aligned44, ``resolved44, ``aligned81, ``resolved81, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch06
