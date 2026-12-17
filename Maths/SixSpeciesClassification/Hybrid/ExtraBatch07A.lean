import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost6
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x66e438c30 0x2c000c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x66e438c30 0x2c000c20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/66e438c30-2c000c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/66e438c30-2c000c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/66e438c30-2c000c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x66e438c30 0x2c000c20)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraHost6

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost42
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6e5509620 0x65100000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6e5509620 0x65100000
  (include_str "../../../research/six-species-classification/optional-weak/proofs/6e5509620-65100000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/6e5509620-65100000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/6e5509620-65100000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6e5509620 0x65100000)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraHost42
