import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 313 (template 677). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template677
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4adc38832 0x2c000830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4adc38832 0x2c000830
  (include_str "../../../research/six-species-classification/optional-weak/final65/4adc38832-2c000830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4adc38832-2c000830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4adc38832-2c000830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4adc38832 0x2c000830)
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

end Maths.SixSpeciesClassification.Hybrid.Template677

/-! All signed subpatterns of invasion-cover.tsv line 140 (template 187). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template187
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x606c7093a 0x830828) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x606c7093a 0x830828
  (include_str "../../../research/six-species-classification/optional-weak/final65/606c7093a-830828-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/606c7093a-830828-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/606c7093a-830828-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x606c7093a 0x830828)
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

end Maths.SixSpeciesClassification.Hybrid.Template187

/-! All signed subpatterns of invasion-cover.tsv line 203 (template 250). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template250
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54cca8e14 0xc20e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54cca8e14 0xc20e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/54cca8e14-c20e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54cca8e14-c20e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54cca8e14-c20e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54cca8e14 0xc20e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template250

/-! All signed subpatterns of invasion-cover.tsv line 146 (template 193). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template193
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x606c7243c 0x830428) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x606c7243c 0x830428
  (include_str "../../../research/six-species-classification/optional-weak/final65/606c7243c-830428-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/606c7243c-830428-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/606c7243c-830428-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x606c7243c 0x830428)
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

end Maths.SixSpeciesClassification.Hybrid.Template193

/-! All signed subpatterns of invasion-cover.tsv line 327 (template 374). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template374
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x268492f28 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x268492f28 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/268492f28-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268492f28-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268492f28-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x268492f28 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template374

/-! All signed subpatterns of invasion-ratios.tsv line 197 (template 623). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template623
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2e2139720 0x38420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2e2139720 0x38420
  (include_str "../../../research/six-species-classification/optional-weak/final65/2e2139720-38420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2e2139720-38420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2e2139720-38420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2e2139720 0x38420)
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

end Maths.SixSpeciesClassification.Hybrid.Template623
