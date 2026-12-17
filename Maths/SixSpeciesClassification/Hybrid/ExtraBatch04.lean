import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch04A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch04B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch04
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [429, 431, 852, 853, 883, 884, 885, 886, 1625, 1765, 1784, 1785, 2149, 2175, 1730, 1848, 522, 548, 1524, 1529, 1539, 1744, 1757, 1898, 2031]

def keys : List Points.Key :=
  [(0x3c6c18420,0x340410400),
   (0x7c6c18420,0x740410400),
   (0x5ea148810,0x4c8008000),
   (0x7ea148810,0x6c8008000),
   (0x5aa158808,0x588008008),
   (0x5e9198220,0x548008200),
   (0x7aa158808,0x788008008),
   (0x7e9198220,0x748008200),
   (0x5a990a408,0x20900000),
   (0x1e94b0108,0x430000),
   (0x1cdca8404,0x8028000),
   (0x5cdca8404,0x8028000),
   (0x366c98804,0x200018000),
   (0x3e94b0108,0x430000),
   (0x3aa16860c,0x382008008),
   (0x5894b0318,0x100400310),
   (0x5cdc0a810,0x9008800),
   (0x347c0a420,0x240008400),
   (0x5ce889420,0xa008020),
   (0x387c89810,0x280008010),
   (0x5cec89420,0xa008020),
   (0x1e5d18844,0xd10800),
   (0x1e3ca3602,0xca0400),
   (0x36cc0a148,0x2c800100),
   (0x1c79a8504,0x29a0000)]

theorem checked : indices.length = 25 ∧ indices.Nodup ∧ keys.length = 25 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows35 : List OptionalPilot.Row :=
  [⟨(0x3c6c18420,0x340410400),0x5e8198220,0x548008200,![0, 1, 2, 4, 3, 5],![0, 1, 2, 4, 3, 5]⟩,
   ⟨(0x7c6c18420,0x740410400),0x7e8198220,0x748008200,![0, 1, 2, 4, 3, 5],![0, 1, 2, 4, 3, 5]⟩,
   ⟨(0x5ea148810,0x4c8008000),0x5e9190220,0x548000200,![2, 0, 1, 3, 4, 5],![1, 2, 0, 3, 4, 5]⟩,
   ⟨(0x7ea148810,0x6c8008000),0x7e9190220,0x748000200,![2, 0, 1, 3, 4, 5],![1, 2, 0, 3, 4, 5]⟩,
   ⟨(0x5aa158808,0x588008008),0x569198220,0x548008200,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩,
   ⟨(0x5e9198220,0x548008200),0x5e9198220,0x548008200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x7aa158808,0x788008008),0x769198220,0x748008200,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩,
   ⟨(0x7e9198220,0x748008200),0x7e9198220,0x748008200,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned35 : rows35.all (WeakInventory.checked 0x7e9198220 0x748008200) = true := by
  decide +kernel

theorem resolved35 : Extra.Resolves (rows35.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned35 ExtraHost35.cycles ExtraHost35.weak_refuted

def rows66 : List OptionalPilot.Row :=
  [⟨(0x5a990a408,0x20900000),0x18dca8404,0x8028000,![0, 1, 5, 2, 4, 3],![0, 1, 3, 5, 4, 2]⟩,
   ⟨(0x1e94b0108,0x430000),0x1c9ca8404,0x8028000,![1, 0, 2, 4, 3, 5],![1, 0, 2, 4, 3, 5]⟩,
   ⟨(0x1cdca8404,0x8028000),0x1cdca8404,0x8028000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x5cdca8404,0x8028000),0x5cdca8404,0x8028000,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x366c98804,0x200018000),0x58dca8404,0x8028000,![0, 1, 2, 3, 5, 4],![0, 1, 2, 3, 5, 4]⟩,
   ⟨(0x3e94b0108,0x430000),0x5c9ca8404,0x8028000,![1, 0, 2, 4, 3, 5],![1, 0, 2, 4, 3, 5]⟩]

theorem aligned66 : rows66.all (WeakInventory.checked 0x5cdca8404 0x8028000) = true := by
  decide +kernel

theorem resolved66 : Extra.Resolves (rows66.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned66 ExtraHost66.cycles ExtraHost66.weak_refuted

def rows63 : List OptionalPilot.Row :=
  [⟨(0x3aa16860c,0x382008008),0x3aa16860c,0x382008008,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x5894b0318,0x100400310),0x1aa16860c,0x182008008,![0, 5, 1, 2, 3, 4],![0, 2, 3, 4, 5, 1]⟩]

theorem aligned63 : rows63.all (WeakInventory.checked 0x3aa16860c 0x382008008) = true := by
  decide +kernel

theorem resolved63 : Extra.Resolves (rows63.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned63 ExtraHost63.cycles ExtraHost63.weak_refuted

def rows40 : List OptionalPilot.Row :=
  [⟨(0x5cdc0a810,0x9008800),0x5cec09420,0xa008020,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩,
   ⟨(0x347c0a420,0x240008400),0x1cec09420,0xa008020,![1, 0, 2, 3, 5, 4],![1, 0, 2, 3, 5, 4]⟩,
   ⟨(0x5ce889420,0xa008020),0x5ce889420,0xa008020,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x387c89810,0x280008010),0x1cec89420,0xa008020,![0, 1, 2, 3, 5, 4],![0, 1, 2, 3, 5, 4]⟩,
   ⟨(0x5cec89420,0xa008020),0x5cec89420,0xa008020,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned40 : rows40.all (WeakInventory.checked 0x5cec89420 0xa008020) = true := by
  decide +kernel

theorem resolved40 : Extra.Resolves (rows40.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned40 ExtraHost40.cycles ExtraHost40.weak_refuted

def rows11 : List OptionalPilot.Row :=
  [⟨(0x1e5d18844,0xd10800),0x36c488e24,0x400e20,![2, 0, 3, 1, 4, 5],![1, 3, 0, 2, 4, 5]⟩,
   ⟨(0x1e3ca3602,0xca0400),0x36c488e2c,0x400e20,![2, 3, 0, 1, 4, 5],![2, 3, 0, 1, 4, 5]⟩,
   ⟨(0x36cc0a148,0x2c800100),0x26c488e24,0x400e20,![2, 0, 5, 3, 1, 4],![1, 4, 0, 3, 5, 2]⟩,
   ⟨(0x1c79a8504,0x29a0000),0x26c488e2c,0x400e20,![2, 5, 3, 1, 0, 4],![4, 3, 0, 2, 5, 1]⟩]

theorem aligned11 : rows11.all (WeakInventory.checked 0x36c488e2c 0x400e20) = true := by
  decide +kernel

theorem resolved11 : Extra.Resolves (rows11.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned11 ExtraHost11.cycles ExtraHost11.weak_refuted

theorem exact_keys : keys =
    rows35.map OptionalPilot.Row.key ++
    (rows66.map OptionalPilot.Row.key ++
    (rows63.map OptionalPilot.Row.key ++
    (rows40.map OptionalPilot.Row.key ++
    (rows11.map OptionalPilot.Row.key)))) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved35 <|
    Extra.join resolved66 <|
    Extra.join resolved63 <|
    Extra.join resolved40 <|
    resolved11

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned35, ``resolved35, ``aligned66, ``resolved66, ``aligned63, ``resolved63, ``aligned40, ``resolved40, ``aligned11, ``resolved11, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch04
