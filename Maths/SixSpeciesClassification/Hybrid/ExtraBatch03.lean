import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch03A
import Maths.SixSpeciesClassification.Hybrid.ExtraBatch03B

/-! The exact signed keys are listed in certificate order. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBatch03
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def indices : List (Fin 2230) := [448, 771, 776, 2065, 519, 521, 528, 529, 1476, 1488, 1490, 1492, 1495, 1501, 1502, 1503, 513, 975, 1631, 1828, 1829, 2147, 1643, 1792, 1971, 2146, 2159, 2163, 2199, 2226, 2229]

def keys : List Points.Key :=
  [(0x7494b0c10,0x700400410),
   (0x1ec158a08,0x18c008008),
   (0x3ec158a08,0x38c008008),
   (0x3494b0c10,0x300400410),
   (0x6e6c03420,0x640000400),
   (0x5ea8f0420,0x540000400),
   (0x6e7c03420,0x640000400),
   (0x5eb8f0420,0x540000400),
   (0x5eb883420,0x2a000020),
   (0x5e90d2810,0x580000010),
   (0x6e5c83810,0x680000010),
   (0x5e98d2810,0x580000010),
   (0x6e5ca3810,0x680000010),
   (0x6e7c83810,0x680000010),
   (0x5eb8d2810,0x580000010),
   (0x6e7ca3810,0x680000010),
   (0x1ccc09c20,0x14c000800),
   (0x66a162320,0x268000300),
   (0x1e9511a20,0x140500800),
   (0x2e5458320,0x240018200),
   (0x363991520,0x140900500),
   (0x1ea512808,0x180500000),
   (0x3a5c18320,0xc10000),
   (0x36a530a0c,0x430000),
   (0x364c1260c,0x24800000),
   (0x3684b0508,0x28020000),
   (0x347c62850,0x3822000),
   (0x1e950a260,0xc800a000),
   (0x74790a250,0x20300a000),
   (0x6c7849310,0x205000300),
   (0x7651d2448,0x4000d2000)]

theorem checked : indices.length = 31 ∧ indices.Nodup ∧ keys.length = 31 ∧ keys.Nodup := by
  decide +kernel

theorem representatives : indices.map Points.representative = keys := by
  decide +kernel

theorem same_predicates :
    OptionalLight.Subpattern = Optional.Subpattern ∧
    OptionalLight.checked = Optional.checked ∧
    OptionalLight.Valid = Optional.Valid ∧
    OptionalLight.Refuted = Optional.Refuted := ⟨rfl,rfl,rfl,rfl⟩

def rows52 : List OptionalPilot.Row :=
  [⟨(0x7494b0c10,0x700400410),0x3e8158a08,0x388008008,![0, 4, 1, 2, 3, 5],![0, 2, 3, 4, 1, 5]⟩,
   ⟨(0x1ec158a08,0x18c008008),0x1ec158a08,0x18c008008,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x3ec158a08,0x38c008008),0x3ec158a08,0x38c008008,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x3494b0c10,0x300400410),0x1e8158a08,0x188008008,![0, 4, 1, 2, 3, 5],![0, 2, 3, 4, 1, 5]⟩]

theorem aligned52 : rows52.all (WeakInventory.checked 0x3ec158a08 0x38c008008) = true := by
  decide +kernel

theorem resolved52 : Extra.Resolves (rows52.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned52 ExtraHost52.cycles ExtraHost52.weak_refuted

def rows2 : List OptionalPilot.Row :=
  [⟨(0x6e6c03420,0x640000400),0x1c493a812,0x38800,![4, 1, 0, 3, 5, 2],![2, 1, 5, 3, 0, 4]⟩,
   ⟨(0x5ea8f0420,0x540000400),0x1c493a816,0x38800,![4, 1, 3, 0, 5, 2],![3, 1, 5, 2, 0, 4]⟩,
   ⟨(0x6e7c03420,0x640000400),0x5c493a812,0x38800,![4, 1, 0, 3, 5, 2],![2, 1, 5, 3, 0, 4]⟩,
   ⟨(0x5eb8f0420,0x540000400),0x5c493a816,0x38800,![4, 1, 3, 0, 5, 2],![3, 1, 5, 2, 0, 4]⟩,
   ⟨(0x5eb883420,0x2a000020),0x5c4c3a812,0x38800,![1, 4, 0, 3, 2, 5],![2, 0, 4, 3, 1, 5]⟩,
   ⟨(0x5e90d2810,0x580000010),0x1c4c3a812,0x38800,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x6e5c83810,0x680000010),0x1c4d3a812,0x38800,![1, 4, 0, 3, 5, 2],![2, 0, 5, 3, 1, 4]⟩,
   ⟨(0x5e98d2810,0x580000010),0x1c4c3a816,0x38800,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x6e5ca3810,0x680000010),0x1c4d3a816,0x38800,![1, 4, 0, 3, 5, 2],![2, 0, 5, 3, 1, 4]⟩,
   ⟨(0x6e7c83810,0x680000010),0x5c4d3a812,0x38800,![1, 4, 0, 3, 5, 2],![2, 0, 5, 3, 1, 4]⟩,
   ⟨(0x5eb8d2810,0x580000010),0x5c4c3a816,0x38800,![1, 4, 3, 0, 5, 2],![3, 0, 5, 2, 1, 4]⟩,
   ⟨(0x6e7ca3810,0x680000010),0x5c4d3a816,0x38800,![1, 4, 0, 3, 5, 2],![2, 0, 5, 3, 1, 4]⟩]

theorem aligned2 : rows2.all (WeakInventory.checked 0x5c4d3a816 0x38800) = true := by
  decide +kernel

theorem resolved2 : Extra.Resolves (rows2.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned2 ExtraHost2.cycles ExtraHost2.weak_refuted

def rows43 : List OptionalPilot.Row :=
  [⟨(0x1ccc09c20,0x14c000800),0x362891520,0x140800500,![0, 3, 2, 4, 1, 5],![0, 4, 2, 1, 3, 5]⟩,
   ⟨(0x66a162320,0x268000300),0x362991520,0x140900500,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩,
   ⟨(0x1e9511a20,0x140500800),0x363891520,0x140800500,![0, 3, 2, 1, 4, 5],![0, 3, 2, 1, 4, 5]⟩,
   ⟨(0x2e5458320,0x240018200),0x363191520,0x140100500,![0, 3, 1, 2, 4, 5],![0, 2, 3, 1, 4, 5]⟩,
   ⟨(0x363991520,0x140900500),0x363991520,0x140900500,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x1ea512808,0x180500000),0x363091520,0x140000500,![3, 0, 2, 1, 4, 5],![1, 3, 2, 0, 4, 5]⟩]

theorem aligned43 : rows43.all (WeakInventory.checked 0x363991520 0x140900500) = true := by
  decide +kernel

theorem resolved43 : Extra.Resolves (rows43.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned43 ExtraHost43.cycles ExtraHost43.weak_refuted

def rows8 : List OptionalPilot.Row :=
  [⟨(0x3a5c18320,0xc10000),0x3a9530320,0x430000,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x36a530a0c,0x430000),0x3a9530328,0x430000,![1, 0, 2, 3, 4, 5],![1, 0, 2, 3, 4, 5]⟩,
   ⟨(0x364c1260c,0x24800000),0x1a9530328,0x430000,![0, 1, 5, 3, 2, 4],![0, 1, 4, 3, 5, 2]⟩,
   ⟨(0x3684b0508,0x28020000),0x1a9530320,0x430000,![0, 1, 3, 5, 2, 4],![0, 1, 4, 2, 5, 3]⟩]

theorem aligned8 : rows8.all (WeakInventory.checked 0x3a9530328 0x430000) = true := by
  decide +kernel

theorem resolved8 : Extra.Resolves (rows8.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned8 ExtraHost8.cycles ExtraHost8.weak_refuted

def rows5 : List OptionalPilot.Row :=
  [⟨(0x347c62850,0x3822000),0xcb9a1216,0x18a1000,![1, 5, 2, 4, 3, 0],![5, 0, 2, 4, 3, 1]⟩,
   ⟨(0x1e950a260,0xc800a000),0xcb9a1214,0x18a1000,![1, 5, 2, 0, 4, 3],![3, 0, 2, 5, 4, 1]⟩,
   ⟨(0x74790a250,0x20300a000),0xcf9a1214,0x18a1000,![1, 5, 2, 0, 3, 4],![3, 0, 2, 4, 5, 1]⟩,
   ⟨(0x6c7849310,0x205000300),0xcf9a1212,0x18a1000,![1, 2, 5, 0, 3, 4],![3, 0, 1, 4, 5, 2]⟩,
   ⟨(0x7651d2448,0x4000d2000),0xcf9a1216,0x18a1000,![1, 5, 2, 3, 0, 4],![4, 0, 2, 3, 5, 1]⟩]

theorem aligned5 : rows5.all (WeakInventory.checked 0xcf9a1216 0x18a1000) = true := by
  decide +kernel

theorem resolved5 : Extra.Resolves (rows5.map OptionalPilot.Row.key) :=
  Extra.of_rows aligned5 ExtraHost5.cycles ExtraHost5.weak_refuted

theorem exact_keys : keys =
    rows52.map OptionalPilot.Row.key ++
    (rows2.map OptionalPilot.Row.key ++
    (rows43.map OptionalPilot.Row.key ++
    (rows8.map OptionalPilot.Row.key ++
    (rows5.map OptionalPilot.Row.key)))) := by
  decide +kernel

theorem resolved : Extra.Resolves keys := by
  rw [exact_keys]
  exact Extra.join resolved52 <|
    Extra.join resolved2 <|
    Extra.join resolved43 <|
    Extra.join resolved8 <|
    resolved5

/-- Qualitative permanence for every realization up to simultaneous relabeling. -/
theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``representatives, ``same_predicates, ``aligned52, ``resolved52, ``aligned2, ``resolved2, ``aligned43, ``resolved43, ``aligned8, ``resolved8, ``aligned5, ``resolved5, ``exact_keys, ``resolved, ``end_to_end] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBatch03
