import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch02A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch02B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch02
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [82, 87, 90, 253, 254, 338, 343, 350, 351, 352, 440, 442, 1257, 1258, 1259, 1363, 1368, 1372, 1373, 1762, 1763, 1764, 1789, 1811, 1813, 1833, 2166, 516, 974, 976, 1523, 1528, 1535, 1770, 1850, 1851, 2076, 2138, 428, 430, 444, 447, 897, 898, 903, 905, 84, 339, 344, 412, 880, 882, 906, 1064]

def keys : List Points.Key :=
  [(0x5eac30810,0x580400010),
   (0x5cbc30420,0xa020020),
   (0x5ebc30420,0x2a020020),
   (0x6e7c22420,0x26800020),
   (0x6e7c22420,0x640000400),
   (0x5eac12810,0x580400010),
   (0x6e6cb0810,0x680010010),
   (0x6c7cb0810,0x5800800),
   (0x5ebcb0420,0x2a020020),
   (0x5ebcb0420,0x540400400),
   (0x5eac70810,0x580400010),
   (0x5cbcb0420,0xa020020),
   (0x5eb852810,0x29000800),
   (0x6e7c62420,0x26800020),
   (0x6e7c62420,0x640000400),
   (0x5eac52810,0x580400010),
   (0x5eac72810,0x580400010),
   (0x5cbc72810,0x9020800),
   (0x5ebc72810,0x29020800),
   (0x3a4852210,0x24800000),
   (0x364891c08,0x24800800),
   (0x64d8b0908,0x830800),
   (0x3694b0308,0x430200),
   (0x562909610,0x20900400),
   (0x2ecc22148,0x28822000),
   (0x5479a8c04,0x920c00),
   (0x3aa470204,0x430000),
   (0x4e6528808,0x480500000),
   (0x4c5528620,0x440500400),
   (0x4e5528620,0x440500400),
   (0x36644a420,0x240008400),
   (0x366c4a420,0x240008400),
   (0x2e5c98804,0x280018000),
   (0x64e8b0908,0x830800),
   (0x2e6458320,0x240018200),
   (0x4e9998520,0x440018400),
   (0x1ccc0a810,0x18c000000),
   (0x1e9512808,0x180500000),
   (0x346c18420,0x340410400),
   (0x746c18420,0x740410400),
   (0x385c18c10,0x380410010),
   (0x785c18c10,0x780410010),
   (0x34a530620,0x340410400),
   (0x74a530620,0x740410400),
   (0x34a530630,0x340410400),
   (0x74a530630,0x740410400),
   (0x1e9c30c20,0xc0430000),
   (0x1e9c30460,0xc0430000),
   (0x2e5c70c20,0x240010c00),
   (0x363d30c20,0x140d00400),
   (0x363d11c20,0x140d00400),
   (0x363c78c20,0x240038400),
   (0x1e5d18904,0xd10800),
   (0x665d22920,0x440d00100)]

theorem checked : indices.length = 54 ∧ indices.Nodup ∧ keys.length = 54 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows1 : List OptionalPilot.Row :=
  [⟨(0x5eac30810,0x580400010),0x54493a824,0x38820,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x5cbc30420,0xa020020),0x5c491a824,0x18820,![1, 4, 0, 3, 2, 5],![2, 0, 4, 3, 1, 5]⟩,
   ⟨(0x5ebc30420,0x2a020020),0x5c493a824,0x38820,![1, 4, 0, 3, 2, 5],![2, 0, 4, 3, 1, 5]⟩,
   ⟨(0x6e7c22420,0x26800020),0x5c4c3a824,0x38820,![1, 4, 3, 0, 2, 5],![3, 0, 4, 2, 1, 5]⟩,
   ⟨(0x6e7c22420,0x640000400),0x5c493a806,0x38800,![4, 1, 0, 3, 5, 2],![2, 1, 5, 3, 0, 4]⟩,
   ⟨(0x5eac12810,0x580400010),0x544c3a824,0x38820,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x6e6cb0810,0x680010010),0x544d3a824,0x38820,![1, 4, 0, 3, 5, 2],![2, 0, 5, 3, 1, 4]⟩,
   ⟨(0x6c7cb0810,0x5800800),0x5c491a826,0x18820,![4, 1, 3, 0, 2, 5],![3, 1, 4, 2, 0, 5]⟩,
   ⟨(0x5ebcb0420,0x2a020020),0x5c4d3a824,0x38820,![1, 4, 0, 3, 2, 5],![2, 0, 4, 3, 1, 5]⟩,
   ⟨(0x5ebcb0420,0x540400400),0x5c493a826,0x38820,![4, 1, 3, 0, 5, 2],![3, 1, 5, 2, 0, 4]⟩,
   ⟨(0x5eac70810,0x580400010),0x54493a826,0x38820,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x5cbcb0420,0xa020020),0x5c4d1a824,0x18820,![1, 4, 0, 3, 2, 5],![2, 0, 4, 3, 1, 5]⟩,
   ⟨(0x5eb852810,0x29000800),0x5c4c3a806,0x38800,![4, 1, 0, 3, 2, 5],![2, 1, 4, 3, 0, 5]⟩,
   ⟨(0x6e7c62420,0x26800020),0x5c4c3a826,0x38820,![1, 4, 3, 0, 2, 5],![3, 0, 4, 2, 1, 5]⟩,
   ⟨(0x6e7c62420,0x640000400),0x5c4d3a806,0x38800,![4, 1, 0, 3, 5, 2],![2, 1, 5, 3, 0, 4]⟩,
   ⟨(0x5eac52810,0x580400010),0x544c3a826,0x38820,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x5eac72810,0x580400010),0x544d3a826,0x38820,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x5cbc72810,0x9020800),0x5c4d1a826,0x18820,![4, 1, 0, 3, 2, 5],![2, 1, 4, 3, 0, 5]⟩,
   ⟨(0x5ebc72810,0x29020800),0x5c4d3a826,0x38820,![4, 1, 0, 3, 2, 5],![2, 1, 4, 3, 0, 5]⟩]

theorem aligned1 : rows1.all (WeakInventory.checked 0x5c4d3a826 0x38820) = true := by
  decide +kernel

theorem resolved1 : Extra.Resolves (rows1.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned1 ExtraHost1.cycles ExtraHost1.weak_refuted

def rows37 : List OptionalPilot.Row :=
  [⟨(0x3a4852210,0x24800000),0x5430a8c04,0x20c00,![3, 0, 4, 2, 1, 5],![1, 4, 3, 0, 2, 5]⟩,
   ⟨(0x364891c08,0x24800800),0x5438a8c04,0x820c00,![0, 3, 4, 2, 1, 5],![0, 4, 3, 1, 2, 5]⟩,
   ⟨(0x64d8b0908,0x830800),0x5478a8c04,0x820c00,![0, 3, 1, 2, 4, 5],![0, 2, 3, 1, 4, 5]⟩,
   ⟨(0x3694b0308,0x430200),0x5471a8c04,0x120c00,![0, 3, 1, 2, 5, 4],![0, 2, 3, 1, 5, 4]⟩,
   ⟨(0x562909610,0x20900400),0x5431a8c04,0x120c00,![0, 3, 4, 1, 2, 5],![0, 3, 4, 1, 2, 5]⟩,
   ⟨(0x2ecc22148,0x28822000),0x5439a8c04,0x920c00,![0, 4, 1, 2, 3, 5],![0, 2, 3, 4, 1, 5]⟩,
   ⟨(0x5479a8c04,0x920c00),0x5479a8c04,0x920c00,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x3aa470204,0x430000),0x5470a8c04,0x20c00,![3, 0, 1, 2, 5, 4],![1, 2, 3, 0, 5, 4]⟩]

theorem aligned37 : rows37.all (WeakInventory.checked 0x5479a8c04 0x920c00) = true := by
  decide +kernel

theorem resolved37 : Extra.Resolves (rows37.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned37 ExtraHost37.cycles ExtraHost37.weak_refuted

def rows30 : List OptionalPilot.Row :=
  [⟨(0x4e6528808,0x480500000),0x4e9918120,0x440018000,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩,
   ⟨(0x4c5528620,0x440500400),0x4c9918520,0x440018400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x4e5528620,0x440500400),0x4e9918520,0x440018400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x36644a420,0x240008400),0x4c9988520,0x440008400,![0, 2, 1, 4, 3, 5],![0, 2, 1, 4, 3, 5]⟩,
   ⟨(0x366c4a420,0x240008400),0x4e9988520,0x440008400,![0, 2, 1, 4, 3, 5],![0, 2, 1, 4, 3, 5]⟩,
   ⟨(0x2e5c98804,0x280018000),0x4e9998120,0x440018000,![1, 0, 2, 4, 3, 5],![1, 0, 2, 4, 3, 5]⟩,
   ⟨(0x64e8b0908,0x830800),0x4a9998520,0x400018400,![0, 1, 2, 5, 3, 4],![0, 1, 2, 4, 5, 3]⟩,
   ⟨(0x2e6458320,0x240018200),0x4c9998520,0x440018400,![0, 1, 2, 4, 3, 5],![0, 1, 2, 4, 3, 5]⟩,
   ⟨(0x4e9998520,0x440018400),0x4e9998520,0x440018400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x1ccc0a810,0x18c000000),0x4c9918120,0x440018000,![1, 0, 4, 3, 2, 5],![1, 0, 4, 3, 2, 5]⟩,
   ⟨(0x1e9512808,0x180500000),0x4c9998120,0x440018000,![1, 0, 4, 2, 3, 5],![1, 0, 3, 4, 2, 5]⟩]

theorem aligned30 : rows30.all (WeakInventory.checked 0x4e9998520 0x440018400) = true := by
  decide +kernel

theorem resolved30 : Extra.Resolves (rows30.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned30 ExtraHost30.cycles ExtraHost30.weak_refuted

def rows39 : List OptionalPilot.Row :=
  [⟨(0x346c18420,0x340410400),0x34a530420,0x340410400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x746c18420,0x740410400),0x74a530420,0x740410400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x385c18c10,0x380410010),0x34a530430,0x340410400,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩,
   ⟨(0x785c18c10,0x780410010),0x74a530430,0x740410400,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩,
   ⟨(0x34a530620,0x340410400),0x34a530620,0x340410400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x74a530620,0x740410400),0x74a530620,0x740410400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x34a530630,0x340410400),0x34a530630,0x340410400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x74a530630,0x740410400),0x74a530630,0x740410400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

theorem aligned39 : rows39.all (WeakInventory.checked 0x74a530630 0x740410400) = true := by
  decide +kernel

theorem resolved39 : Extra.Resolves (rows39.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned39 ExtraHost39.cycles ExtraHost39.weak_refuted

def rows47 : List OptionalPilot.Row :=
  [⟨(0x1e9c30c20,0xc0430000),0x363c30c20,0x240030400,![0, 3, 2, 1, 4, 5],![0, 3, 2, 1, 4, 5]⟩,
   ⟨(0x1e9c30460,0xc0430000),0x363470c20,0x240030400,![0, 3, 2, 1, 4, 5],![0, 3, 2, 1, 4, 5]⟩,
   ⟨(0x2e5c70c20,0x240010c00),0x363c70c20,0x240030400,![0, 2, 1, 3, 4, 5],![0, 2, 1, 3, 4, 5]⟩,
   ⟨(0x363d30c20,0x140d00400),0x363c38c20,0x240038400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x363d11c20,0x140d00400),0x363478c20,0x240038400,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x363c78c20,0x240038400),0x363c78c20,0x240038400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x1e5d18904,0xd10800),0x323c78c20,0x200038400,![0, 1, 5, 2, 3, 4],![0, 1, 3, 4, 5, 2]⟩,
   ⟨(0x665d22920,0x440d00100),0x362c78c20,0x240038400,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩]

theorem aligned47 : rows47.all (WeakInventory.checked 0x363c78c20 0x240038400) = true := by
  decide +kernel

theorem resolved47 : Extra.Resolves (rows47.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned47 ExtraHost47.cycles ExtraHost47.weak_refuted

theorem exact_keys : keys =
    rows1.map OptionalPilot.Row.key ++
    (rows37.map OptionalPilot.Row.key ++
    (rows30.map OptionalPilot.Row.key ++
    (rows39.map OptionalPilot.Row.key ++
    (rows47.map OptionalPilot.Row.key)))) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved1 <|
    Extra.join resolved37 <|
    Extra.join resolved30 <|
    Extra.join resolved39 <|
    resolved47

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned1, ``resolved1, ``aligned37, ``resolved37, ``aligned30, ``resolved30, ``aligned39, ``resolved39, ``aligned47, ``resolved47, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch02
