import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 126 (template 578). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template578
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c2828f6c 0x820c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c2828f6c 0x820c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2828f6c-820c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2828f6c-820c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2828f6c-820c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c2828f6c 0x820c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template578

/-! All signed subpatterns of invasion-cover.tsv line 81 (template 128). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template128
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x528cb1e34 0x20c20e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x528cb1e34 0x20c20e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/528cb1e34-20c20e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/528cb1e34-20c20e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/528cb1e34-20c20e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x528cb1e34 0x20c20e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template128

/-! All signed subpatterns of invasion-cover.tsv line 57 (template 104). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template104
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5a7928936 0x20028830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5a7928936 0x20028830
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a7928936-20028830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a7928936-20028830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a7928936-20028830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5a7928936 0x20028830)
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

end Maths.SixSpeciesClassification.Hybrid.Template104

/-! All signed subpatterns of invasion-cover.tsv line 198 (template 245). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template245
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46c11af30 0x20018f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46c11af30 0x20018f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46c11af30-20018f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46c11af30-20018f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46c11af30-20018f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46c11af30 0x20018f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template245

/-! All signed subpatterns of invasion-cover.tsv line 301 (template 348). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template348
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x621982f30 0x20800b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x621982f30 0x20800b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/621982f30-20800b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/621982f30-20800b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/621982f30-20800b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x621982f30 0x20800b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template348

/-! All signed subpatterns of invasion-cover.tsv line 252 (template 299). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template299
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x427929c22 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x427929c22 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/427929c22-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/427929c22-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/427929c22-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x427929c22 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template299
