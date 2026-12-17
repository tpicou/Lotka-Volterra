import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge

/-! Optional weak-cycle certificate and signed assignments for step 4. -/
namespace Maths.SixSpeciesClassification.Hybrid.AdaptiveWeak4
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.Optional

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7e2c11410 0x640011400) = true := by
  decide +kernel

optional_cycle_refutation weak_refuted 0x7e2c11410 0x640011400
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7e2c11410-640011400-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7e2c11410-640011400-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7e2c11410-640011400-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7e2c11410 0x640011400)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

def rows : List OptionalPilot.Row :=
  [⟨(0x764c10402,0x600010002),0x7a2c01410,0x600001400,![2, 0, 1, 3, 4, 5],![1, 2, 0, 3, 4, 5]⟩,
   ⟨(0x7e4c10402,0x680010002),0x7e2c01410,0x640001400,![2, 0, 1, 3, 4, 5],![1, 2, 0, 3, 4, 5]⟩,
   ⟨(0x7a2c11410,0x600011400),0x7a2c11410,0x600011400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩,
   ⟨(0x7e2c11410,0x640011400),0x7e2c11410,0x640011400,![0, 1, 2, 3, 4, 5],![0, 1, 2, 3, 4, 5]⟩]

def keys := rows.map OptionalPilot.Row.key

theorem aligned : rows.all (WeakInventory.checked 0x7e2c11410 0x640011400) = true := by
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

end Maths.SixSpeciesClassification.Hybrid.AdaptiveWeak4
