import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-hybrid.tsv line 24 (template 22). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template22
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4aace293a 0x20c00938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4aace293a 0x20c00938
  (include_str "../../../research/six-species-classification/optional-weak/final65/4aace293a-20c00938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4aace293a-20c00938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4aace293a-20c00938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4aace293a 0x20c00938)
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

end Maths.SixSpeciesClassification.Hybrid.Template22

/-! All signed subpatterns of invasion-ratios.tsv line 311 (template 675). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template675
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7ad418832 0x2c000830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7ad418832 0x2c000830
  (include_str "../../../research/six-species-classification/optional-weak/final65/7ad418832-2c000830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7ad418832-2c000830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7ad418832-2c000830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7ad418832 0x2c000830)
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

end Maths.SixSpeciesClassification.Hybrid.Template675

/-! All signed subpatterns of invasion-ratios.tsv line 63 (template 521). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template521
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x28319287c 0x83c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x28319287c 0x83c
  (include_str "../../../research/six-species-classification/optional-weak/final65/28319287c-83c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/28319287c-83c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/28319287c-83c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x28319287c 0x83c)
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

end Maths.SixSpeciesClassification.Hybrid.Template521

/-! All signed subpatterns of invasion-cover.tsv line 275 (template 322). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template322
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a456883a 0x500838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a456883a 0x500838
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a456883a-500838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a456883a-500838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a456883a-500838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a456883a 0x500838)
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

end Maths.SixSpeciesClassification.Hybrid.Template322

/-! All signed subpatterns of invasion-cover.tsv line 159 (template 206). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template206
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4291b813e 0x20038030) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4291b813e 0x20038030
  (include_str "../../../research/six-species-classification/optional-weak/final65/4291b813e-20038030-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4291b813e-20038030-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4291b813e-20038030-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4291b813e 0x20038030)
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

end Maths.SixSpeciesClassification.Hybrid.Template206

/-! All signed subpatterns of invasion-cover.tsv line 267 (template 314). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template314
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x32844293e 0x400938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x32844293e 0x400938
  (include_str "../../../research/six-species-classification/optional-weak/final65/32844293e-400938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/32844293e-400938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/32844293e-400938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x32844293e 0x400938)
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

end Maths.SixSpeciesClassification.Hybrid.Template314
