import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch05A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch05B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch05
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [2217, 2218, 2227, 2228, 524, 870, 1525, 1541, 1146, 1825, 2114, 2151, 1774, 1788, 1847, 1929]

def keys : List Points.Key :=
  [(0x6c7858310,0x205000300),
   (0x1cb468320,0x148000300),
   (0x4e51c9520,0x440100500),
   (0x5cb561310,0x109000300),
   (0x36a5b0420,0x140500400),
   (0x3a5c98810,0x280018010),
   (0x64e962420,0x6900020),
   (0x366c5a420,0x240018400),
   (0x1e9158c20,0x69008800),
   (0x363d12160,0x63802000),
   (0x2c9530920,0x40430800),
   (0x66a189920,0x60100900),
   (0x64c898850,0x810840),
   (0x3691b0308,0x29020200),
   (0x369c0a304,0x29800100),
   (0x74dc0a304,0x740400100)]

theorem checked : indices.length = 16 ∧ indices.Nodup ∧ keys.length = 16 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows7 : List OptionalPilot.Row :=
  [⟨(0x6c7858310,0x205000300),0xcf842b14,0x1840900,![2, 3, 5, 0, 1, 4],![3, 4, 0, 1, 5, 2]⟩,
   ⟨(0x1cb468320,0x148000300),0xcd842b14,0x1840900,![2, 3, 5, 0, 4, 1],![3, 5, 0, 1, 4, 2]⟩,
   ⟨(0x4e51c9520,0x440100500),0x1cd842b14,0x1840900,![2, 3, 0, 4, 5, 1],![2, 5, 0, 1, 3, 4]⟩,
   ⟨(0x5cb561310,0x109000300),0x1cf842b14,0x1840900,![2, 3, 0, 5, 1, 4],![2, 4, 0, 1, 5, 3]⟩]

theorem aligned7 : rows7.all (WeakInventory.checked 0x1cf842b14 0x1840900) = true := by
  decide +kernel

theorem resolved7 : Extra.Resolves (rows7.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned7 ExtraHost7.cycles ExtraHost7.weak_refuted

def rows41 : List OptionalPilot.Row :=
  [⟨(0x36a5b0420,0x140500400),0x366c1a420,0x240018400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x3a5c98810,0x280018010),0x366c58420,0x240018400,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩,
   ⟨(0x64e962420,0x6900020),0x36645a420,0x240018400,![1, 0, 3, 2, 5, 4],![1, 0, 3, 2, 5, 4]⟩,
   ⟨(0x366c5a420,0x240018400),0x366c5a420,0x240018400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned41 : rows41.all (WeakInventory.checked 0x366c5a420 0x240018400) = true := by
  decide +kernel

theorem resolved41 : Extra.Resolves (rows41.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned41 ExtraHost41.cycles ExtraHost41.weak_refuted

def rows70 : List OptionalPilot.Row :=
  [⟨(0x1e9158c20,0x69008800),0x363c12160,0x63802000,![0, 3, 2, 1, 4, 5],![0, 3, 2, 1, 4, 5]⟩,
   ⟨(0x363d12160,0x63802000),0x363d12160,0x63802000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x2c9530920,0x40430800),0x362c12160,0x62802000,![0, 3, 4, 2, 1, 5],![0, 4, 3, 1, 2, 5]⟩,
   ⟨(0x66a189920,0x60100900),0x362d12160,0x62802000,![0, 4, 1, 2, 3, 5],![0, 2, 3, 4, 1, 5]⟩]

theorem aligned70 : rows70.all (WeakInventory.checked 0x363d12160 0x63802000) = true := by
  decide +kernel

theorem resolved70 : Extra.Resolves (rows70.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned70 ExtraHost70.cycles ExtraHost70.weak_refuted

def rows50 : List OptionalPilot.Row :=
  [⟨(0x64c898850,0x810840),0x44dc0a304,0x440400100,![0, 5, 1, 3, 2, 4],![0, 2, 4, 3, 5, 1]⟩,
   ⟨(0x3691b0308,0x29020200),0x54dc0a304,0x540400100,![0, 1, 3, 2, 5, 4],![0, 1, 3, 2, 5, 4]⟩,
   ⟨(0x369c0a304,0x29800100),0x64dc0a304,0x640400100,![0, 1, 2, 3, 5, 4],![0, 1, 2, 3, 5, 4]⟩,
   ⟨(0x74dc0a304,0x740400100),0x74dc0a304,0x740400100,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned50 : rows50.all (WeakInventory.checked 0x74dc0a304 0x740400100) = true := by
  decide +kernel

theorem resolved50 : Extra.Resolves (rows50.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned50 ExtraHost50.cycles ExtraHost50.weak_refuted

theorem exact_keys : keys =
    rows7.map OptionalPilot.Row.key ++
    (rows41.map OptionalPilot.Row.key ++
    (rows70.map OptionalPilot.Row.key ++
    (rows50.map OptionalPilot.Row.key))) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved7 <|
    Extra.join resolved41 <|
    Extra.join resolved70 <|
    resolved50

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned7, ``resolved7, ``aligned41, ``resolved41, ``aligned70, ``resolved70, ``aligned50, ``resolved50, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch05
