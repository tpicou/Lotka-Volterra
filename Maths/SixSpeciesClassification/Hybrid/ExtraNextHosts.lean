import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost59
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x36c198328 0x34c008200) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x36c198328 0x34c008200
  (include_str "../../../research/six-species-classification/optional-weak/proofs/36c198328-34c008200-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/36c198328-34c008200-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/36c198328-34c008200-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x36c198328 0x34c008200)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost59

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost24
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7e7ca0404 0x167800000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7e7ca0404 0x167800000
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7e7ca0404-167800000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7e7ca0404-167800000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7e7ca0404-167800000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7e7ca0404 0x167800000)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost24

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost3
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3ead2022e 0xc20020) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3ead2022e 0xc20020
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3ead2022e-c20020-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3ead2022e-c20020-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3ead2022e-c20020-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3ead2022e 0xc20020)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost3
