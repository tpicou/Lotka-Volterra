import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch09A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch09B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch09
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [1521, 1522, 1543, 1545, 1766, 1804, 518, 977]

def keys : List Points.Key :=
  [(0x78b889810,0x83880000),
   (0x7cb84a420,0x43840000),
   (0x787562810,0x83022000),
   (0x7c7562810,0x83022000),
   (0x54bc22a04,0xc20800),
   (0x3e94b0508,0x430400),
   (0x4e5528a20,0x440500800),
   (0x663d12920,0x440c12000)]

theorem checked : indices.length = 8 ∧ indices.Nodup ∧ keys.length = 8 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows12 : List OptionalPilot.Row :=
  [⟨(0x78b889810,0x83880000),0x2049f2a12,0x830a00,![4, 5, 0, 1, 2, 3],![2, 3, 4, 5, 0, 1]⟩,
   ⟨(0x7cb84a420,0x43840000),0x204df2a12,0x830a00,![5, 4, 0, 1, 2, 3],![2, 3, 4, 5, 1, 0]⟩,
   ⟨(0x787562810,0x83022000),0x2049f2a16,0x830a00,![4, 5, 1, 0, 2, 3],![3, 2, 4, 5, 0, 1]⟩,
   ⟨(0x7c7562810,0x83022000),0x204df2a16,0x830a00,![4, 5, 1, 0, 2, 3],![3, 2, 4, 5, 0, 1]⟩]

theorem aligned12 : rows12.all (WeakInventory.checked 0x204df2a16 0x830a00) = true := by
  decide +kernel

theorem resolved12 : Extra.Resolves (rows12.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned12 ExtraHost12.cycles ExtraHost12.weak_refuted

def rows68 : List OptionalPilot.Row :=
  [⟨(0x54bc22a04,0xc20800),0x1e94b0508,0x430400,![0, 1, 3, 2, 5, 4],![0, 1, 3, 2, 5, 4]⟩,
   ⟨(0x3e94b0508,0x430400),0x3e94b0508,0x430400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned68 : rows68.all (WeakInventory.checked 0x3e94b0508 0x430400) = true := by
  decide +kernel

theorem resolved68 : Extra.Resolves (rows68.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned68 ExtraHost68.cycles ExtraHost68.weak_refuted

def rows56 : List OptionalPilot.Row :=
  [⟨(0x4e5528a20,0x440500800),0x663912920,0x440812000,![0, 3, 1, 2, 4, 5],![0, 2, 3, 1, 4, 5]⟩,
   ⟨(0x663d12920,0x440c12000),0x663d12920,0x440c12000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned56 : rows56.all (WeakInventory.checked 0x663d12920 0x440c12000) = true := by
  decide +kernel

theorem resolved56 : Extra.Resolves (rows56.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned56 ExtraHost56.cycles ExtraHost56.weak_refuted

theorem exact_keys : keys =
    rows12.map OptionalPilot.Row.key ++
    (rows68.map OptionalPilot.Row.key ++
    (rows56.map OptionalPilot.Row.key)) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved12 <|
    Extra.join resolved68 <|
    resolved56

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned12, ``resolved12, ``aligned68, ``resolved68, ``aligned56, ``resolved56, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch09
