import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch07A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch07B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch07
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [86, 340, 346, 1635, 1637, 1816, 1822, 115, 116, 135, 246]

def keys : List Points.Key :=
  [(0x5e9c30c20,0x4c0430000),
   (0x5e9c30460,0x4c0430000),
   (0x6e5c70c20,0x640010c00),
   (0x4e4509620,0x64100000),
   (0x6cc911620,0x44900000),
   (0x563909a10,0x541100000),
   (0x6e5509620,0x65100000),
   (0x76e420802,0x6a020000),
   (0x7ee810808,0x26c000800),
   (0x7ef810808,0x26d000800),
   (0x7ed420402,0x5c1400000)]

theorem checked : indices.length = 11 ∧ indices.Nodup ∧ keys.length = 11 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows6 : List OptionalPilot.Row :=
  [⟨(0x5e9c30c20,0x4c0430000),0x66e430c30,0x2c000c20,![3, 2, 1, 0, 5, 4],![3, 2, 1, 0, 5, 4]⟩,
   ⟨(0x5e9c30460,0x4c0430000),0x66e428c30,0x2c000c20,![3, 2, 1, 0, 5, 4],![3, 2, 1, 0, 5, 4]⟩,
   ⟨(0x6e5c70c20,0x640010c00),0x66e438c30,0x2c000c20,![3, 1, 0, 2, 5, 4],![2, 1, 3, 0, 5, 4]⟩]

theorem aligned6 : rows6.all (WeakInventory.checked 0x66e438c30 0x2c000c20) = true := by
  decide +kernel

theorem resolved6 : Extra.Resolves (rows6.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned6 ExtraHost6.cycles ExtraHost6.weak_refuted

def rows42 : List OptionalPilot.Row :=
  [⟨(0x4e4509620,0x64100000),0x4e4509620,0x64100000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x6cc911620,0x44900000),0x6e4509620,0x64100000,![0, 1, 2, 4, 3, 5],![0, 1, 2, 4, 3, 5]⟩,
   ⟨(0x563909a10,0x541100000),0x4e5509620,0x65100000,![0, 1, 2, 3, 5, 4],![0, 1, 2, 3, 5, 4]⟩,
   ⟨(0x6e5509620,0x65100000),0x6e5509620,0x65100000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned42 : rows42.all (WeakInventory.checked 0x6e5509620 0x65100000) = true := by
  decide +kernel

theorem resolved42 : Extra.Resolves (rows42.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned42 ExtraHost42.cycles ExtraHost42.weak_refuted

def rows45 : List OptionalPilot.Row :=
  [⟨(0x76e420802,0x6a020000),0x5ee810808,0x6c000800,![0, 3, 1, 2, 4, 5],![0, 2, 3, 1, 4, 5]⟩,
   ⟨(0x7ee810808,0x26c000800),0x7ee810808,0x26c000800,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x7ef810808,0x26d000800),0x7ef810808,0x26d000800,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x7ed420402,0x5c1400000),0x5ef810808,0x6d000800,![0, 3, 2, 1, 5, 4],![0, 3, 2, 1, 5, 4]⟩]

theorem aligned45 : rows45.all (WeakInventory.checked 0x7ef810808 0x26d000800) = true := by
  decide +kernel

theorem resolved45 : Extra.Resolves (rows45.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned45 ExtraHost45.cycles ExtraHost45.weak_refuted

theorem exact_keys : keys =
    rows6.map OptionalPilot.Row.key ++
    (rows42.map OptionalPilot.Row.key ++
    (rows45.map OptionalPilot.Row.key)) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved6 <|
    Extra.join resolved42 <|
    resolved45

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned6, ``resolved6, ``aligned42, ``resolved42, ``aligned45, ``resolved45, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch07
