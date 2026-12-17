import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 68 (template 115). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template115
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x468db8f30 0x20c38e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x468db8f30 0x20c38e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/468db8f30-20c38e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/468db8f30-20c38e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/468db8f30-20c38e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x468db8f30 0x20c38e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template115

/-! All signed subpatterns of invasion-ratios.tsv line 402 (template 730). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template730
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x448d82f38 0xc00f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x448d82f38 0xc00f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d82f38-c00f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d82f38-c00f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d82f38-c00f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x448d82f38 0xc00f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template730

/-! All signed subpatterns of invasion-ratios.tsv line 56 (template 515). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template515
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x626442d68 0x20000d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x626442d68 0x20000d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/626442d68-20000d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626442d68-20000d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626442d68-20000d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x626442d68 0x20000d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template515

/-! All signed subpatterns of invasion-cover.tsv line 227 (template 274). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template274
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22bc22d50 0x28800d10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22bc22d50 0x28800d10
  (include_str "../../../research/six-species-classification/optional-weak/final65/22bc22d50-28800d10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22bc22d50-28800d10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22bc22d50-28800d10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22bc22d50 0x28800d10)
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

end Maths.SixSpeciesClassification.Hybrid.Template274

/-! All signed subpatterns of invasion-cover.tsv line 279 (template 326). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template326
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4ac47083a 0x24400838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4ac47083a 0x24400838
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ac47083a-24400838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ac47083a-24400838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ac47083a-24400838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4ac47083a 0x24400838)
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

end Maths.SixSpeciesClassification.Hybrid.Template326

/-! All signed subpatterns of invasion-cover.tsv line 346 (template 393). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template393
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2684b0f28 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2684b0f28 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/2684b0f28-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2684b0f28-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2684b0f28-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2684b0f28 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template393
