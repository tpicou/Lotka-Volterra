import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 268 (template 655). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template655
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428d7af3c 0x20c38f38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428d7af3c 0x20c38f38
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428d7af3c-20c38f38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428d7af3c-20c38f38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428d7af3c-20c38f38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428d7af3c 0x20c38f38)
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

end Maths.SixSpeciesClassification.Hybrid.Template655

/-! All signed subpatterns of invasion-cover.tsv line 9 (template 56). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template56
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228d3bf3e 0xc38f3c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228d3bf3e 0xc38f3c
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d3bf3e-c38f3c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d3bf3e-c38f3c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d3bf3e-c38f3c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228d3bf3e 0xc38f3c)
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

end Maths.SixSpeciesClassification.Hybrid.Template56

/-! All signed subpatterns of invasion-cover.tsv line 15 (template 62). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template62
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x72f828f3e 0x20820c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x72f828f3e 0x20820c30
  (include_str "../../../research/six-species-classification/optional-weak/proofs/72f828f3e-20820c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/72f828f3e-20820c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/72f828f3e-20820c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x72f828f3e 0x20820c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template62
