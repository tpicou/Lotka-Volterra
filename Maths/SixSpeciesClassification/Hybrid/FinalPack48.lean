import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 432 (template 744). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template744
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x76a438c3c 0x28020c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x76a438c3c 0x28020c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/76a438c3c-28020c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/76a438c3c-28020c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/76a438c3c-28020c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x76a438c3c 0x28020c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template744

/-! All signed subpatterns of invasion-cover.tsv line 175 (template 222). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template222
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4a58a0f34 0x20020a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4a58a0f34 0x20020a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a58a0f34-20020a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a58a0f34-20020a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a58a0f34-20020a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4a58a0f34 0x20020a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template222

/-! All signed subpatterns of invasion-cover.tsv line 190 (template 237). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template237
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4e4938c32 0x20038820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4e4938c32 0x20038820
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e4938c32-20038820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e4938c32-20038820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e4938c32-20038820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4e4938c32 0x20038820)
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

end Maths.SixSpeciesClassification.Hybrid.Template237

/-! All signed subpatterns of invasion-ratios.tsv line 50 (template 512). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template512
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4884e2978 0x400938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4884e2978 0x400938
  (include_str "../../../research/six-species-classification/optional-weak/final65/4884e2978-400938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4884e2978-400938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4884e2978-400938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4884e2978 0x400938)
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

end Maths.SixSpeciesClassification.Hybrid.Template512

/-! All signed subpatterns of invasion-cover.tsv line 326 (template 373). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template373
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2448b2f28 0x810f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2448b2f28 0x810f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/2448b2f28-810f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2448b2f28-810f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2448b2f28-810f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2448b2f28 0x810f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template373

/-! All signed subpatterns of invasion-ratios.tsv line 183 (template 613). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template613
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x703139c22 0x28c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x703139c22 0x28c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/703139c22-28c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/703139c22-28c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/703139c22-28c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x703139c22 0x28c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template613
