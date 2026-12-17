import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 15 (template 484). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template484
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x10147b67e 0x2003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x10147b67e 0x2003e
  (include_str "../../../research/six-species-classification/optional-weak/final65/10147b67e-2003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/10147b67e-2003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/10147b67e-2003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x10147b67e 0x2003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template484

/-! All signed subpatterns of invasion-cover.tsv line 56 (template 103). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template103
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x62e878f28 0x20830c28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x62e878f28 0x20830c28
  (include_str "../../../research/six-species-classification/optional-weak/final65/62e878f28-20830c28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/62e878f28-20830c28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/62e878f28-20830c28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x62e878f28 0x20830c28)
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

end Maths.SixSpeciesClassification.Hybrid.Template103

/-! All signed subpatterns of invasion-cover.tsv line 95 (template 142). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template142
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1e4d38926 0x38820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1e4d38926 0x38820
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e4d38926-38820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e4d38926-38820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e4d38926-38820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1e4d38926 0x38820)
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

end Maths.SixSpeciesClassification.Hybrid.Template142

/-! All signed subpatterns of invasion-ratios.tsv line 304 (template 671). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template671
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x12f0b0e1a 0x24020e10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x12f0b0e1a 0x24020e10
  (include_str "../../../research/six-species-classification/optional-weak/final65/12f0b0e1a-24020e10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12f0b0e1a-24020e10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12f0b0e1a-24020e10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x12f0b0e1a 0x24020e10)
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

end Maths.SixSpeciesClassification.Hybrid.Template671
