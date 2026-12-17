import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 121 (template 573). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template573
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1c8ca0f64 0x420e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1c8ca0f64 0x420e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8ca0f64-420e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8ca0f64-420e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8ca0f64-420e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1c8ca0f64 0x420e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template573

/-! All signed subpatterns of invasion-ratios.tsv line 99 (template 553). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template553
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xc85a2f60 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xc85a2f60 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/c85a2f60-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c85a2f60-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c85a2f60-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xc85a2f60 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template553

/-! All signed subpatterns of invasion-ratios.tsv line 358 (template 694). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template694
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xc85a2f22 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xc85a2f22 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/c85a2f22-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c85a2f22-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c85a2f22-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xc85a2f22 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template694

/-! All signed subpatterns of invasion-cover.tsv line 269 (template 316). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template316
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x32844a93a 0x400938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x32844a93a 0x400938
  (include_str "../../../research/six-species-classification/optional-weak/final65/32844a93a-400938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/32844a93a-400938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/32844a93a-400938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x32844a93a 0x400938)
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

end Maths.SixSpeciesClassification.Hybrid.Template316
