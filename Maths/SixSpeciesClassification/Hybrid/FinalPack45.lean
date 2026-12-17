import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 46 (template 93). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template93
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428d3b07e 0x20c3803e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428d3b07e 0x20c3803e
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d3b07e-20c3803e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d3b07e-20c3803e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d3b07e-20c3803e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428d3b07e 0x20c3803e)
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

end Maths.SixSpeciesClassification.Hybrid.Template93

/-! All signed subpatterns of invasion-ratios.tsv line 389 (template 720). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template720
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e4c18b2e 0xc10820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e4c18b2e 0xc10820
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c18b2e-c10820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c18b2e-c10820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c18b2e-c10820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e4c18b2e 0xc10820)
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

end Maths.SixSpeciesClassification.Hybrid.Template720

/-! All signed subpatterns of invasion-ratios.tsv line 103 (template 557). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template557
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x660d82f60 0x400c00f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x660d82f60 0x400c00f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/660d82f60-400c00f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660d82f60-400c00f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660d82f60-400c00f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x660d82f60 0x400c00f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template557

/-! All signed subpatterns of invasion-cover.tsv line 184 (template 231). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template231
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2440baf2a 0x10f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2440baf2a 0x10f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/2440baf2a-10f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2440baf2a-10f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2440baf2a-10f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2440baf2a 0x10f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template231

/-! All signed subpatterns of invasion-cover.tsv line 340 (template 387). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template387
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44eca8434 0xc20420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44eca8434 0xc20420
  (include_str "../../../research/six-species-classification/optional-weak/final65/44eca8434-c20420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44eca8434-c20420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44eca8434-c20420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44eca8434 0xc20420)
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

end Maths.SixSpeciesClassification.Hybrid.Template387
