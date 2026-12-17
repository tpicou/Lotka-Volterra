import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge

/-! Optional weak-cycle certificate and signed assignments for step 2. -/
namespace Maths.SixSpeciesClassification.Hybrid.AdaptiveWeak2
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.Optional

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6e51e2104 0x440140100) = true := by
  decide +kernel

optional_cycle_refutation weak_refuted 0x6e51e2104 0x440140100
  (include_str "../../../research/six-species-classification/optional-weak/proofs/6e51e2104-440140100-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/6e51e2104-440140100-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/6e51e2104-440140100-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6e51e2104 0x440140100)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

def rows : List OptionalPilot.Row :=
  [⟨(0x364c10402,0x200010002),0x6a4062104,0x400040100,![3, 0, 1, 4, 2, 5],![1, 2, 4, 0, 3, 5]⟩,
   ⟨(0x3e4c10402,0x280010002),0x6e4062104,0x440040100,![3, 0, 1, 4, 2, 5],![1, 2, 4, 0, 3, 5]⟩,
   ⟨(0x3a2c03410,0x200001400),0x6a40e2104,0x400040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩,
   ⟨(0x3e2c03410,0x240001400),0x6e40e2104,0x440040100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩,
   ⟨(0x3a2c11410,0x200011400),0x6a4162104,0x400140100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩,
   ⟨(0x3e2c11410,0x240011400),0x6e4162104,0x440140100,![0, 1, 3, 4, 2, 5],![0, 1, 4, 2, 3, 5]⟩,
   ⟨(0x58b8a8208,0x109000200),0x6a41e2104,0x400140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩,
   ⟨(0x5cb8a8208,0x149000200),0x6e41e2104,0x440140100,![0, 1, 4, 2, 3, 5],![0, 1, 3, 4, 2, 5]⟩,
   ⟨(0x56a908202,0x400008002),0x6a5062104,0x400040100,![3, 0, 1, 2, 4, 5],![1, 2, 3, 0, 4, 5]⟩,
   ⟨(0x5ec888204,0x500000204),0x6e5062104,0x440040100,![3, 1, 0, 2, 4, 5],![2, 1, 3, 0, 4, 5]⟩,
   ⟨(0x5a9883208,0x400001200),0x6a50e2104,0x400040100,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x5e9883208,0x440001200),0x6e50e2104,0x440040100,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x5a9889208,0x400009200),0x6a5162104,0x400140100,![0, 1, 3, 2, 4, 5],![0, 1, 3, 2, 4, 5]⟩,
   ⟨(0x5ea84a208,0x48000a008),0x6e5162104,0x440140100,![1, 0, 3, 2, 4, 5],![1, 0, 3, 2, 4, 5]⟩,
   ⟨(0x6a51e2104,0x400140100),0x6a51e2104,0x400140100,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x6e51e2104,0x440140100),0x6e51e2104,0x440140100,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

def keys := rows.map OptionalPilot.Row.key

theorem aligned : rows.all (WeakInventory.checked 0x6e51e2104 0x440140100) = true := by
  decide +kernel

theorem resolved : Coverage.Extra.Resolves keys :=
  Coverage.Extra.of_rows aligned cycles weak_refuted

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template, ``aligned, ``resolved] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AdaptiveWeak2
