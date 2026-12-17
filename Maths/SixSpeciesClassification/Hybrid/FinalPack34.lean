import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 131 (template 178). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template178
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e2839528 0x830420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e2839528 0x830420
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e2839528-830420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e2839528-830420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e2839528-830420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e2839528 0x830420)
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

end Maths.SixSpeciesClassification.Hybrid.Template178

/-! All signed subpatterns of invasion-ratios.tsv line 368 (template 702). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template702
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5e053a826 0x400038820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5e053a826 0x400038820
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e053a826-400038820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e053a826-400038820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e053a826-400038820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5e053a826 0x400038820)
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

end Maths.SixSpeciesClassification.Hybrid.Template702

/-! All signed subpatterns of invasion-ratios.tsv line 78 (template 534). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template534
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22fc02d50 0x28800d10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22fc02d50 0x28800d10
  (include_str "../../../research/six-species-classification/optional-weak/final65/22fc02d50-28800d10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22fc02d50-28800d10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22fc02d50-28800d10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22fc02d50 0x28800d10)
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

end Maths.SixSpeciesClassification.Hybrid.Template534

/-! All signed subpatterns of invasion-cover.tsv line 234 (template 281). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template281
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2440baf60 0x10f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2440baf60 0x10f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/2440baf60-10f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2440baf60-10f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2440baf60-10f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2440baf60 0x10f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template281
