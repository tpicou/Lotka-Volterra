import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost7
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1cf842b14 0x1840900) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1cf842b14 0x1840900
  (include_str "../../../research/six-species-classification/optional-weak/proofs/1cf842b14-1840900-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/1cf842b14-1840900-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/1cf842b14-1840900-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1cf842b14 0x1840900)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost7

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost50
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x74dc0a304 0x740400100) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x74dc0a304 0x740400100
  (include_str "../../../research/six-species-classification/optional-weak/proofs/74dc0a304-740400100-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/74dc0a304-740400100-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/74dc0a304-740400100-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x74dc0a304 0x740400100)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost50
