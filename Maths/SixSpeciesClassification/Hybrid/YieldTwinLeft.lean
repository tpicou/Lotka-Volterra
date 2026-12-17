import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 200 (template 625). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template625
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42c13bf3e 0x20038f3c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42c13bf3e 0x20038f3c
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42c13bf3e-20038f3c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42c13bf3e-20038f3c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42c13bf3e-20038f3c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42c13bf3e 0x20038f3c)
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

end Maths.SixSpeciesClassification.Hybrid.Template625

/-! All signed subpatterns of invasion-ratios.tsv line 136 (template 586). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template586
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2048baf7e 0x810f3e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2048baf7e 0x810f3e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2048baf7e-810f3e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2048baf7e-810f3e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2048baf7e-810f3e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2048baf7e 0x810f3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template586
