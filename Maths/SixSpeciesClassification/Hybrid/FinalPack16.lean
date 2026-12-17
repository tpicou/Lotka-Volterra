import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 61 (template 108). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template108
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x72943af30 0x28020930) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x72943af30 0x28020930
  (include_str "../../../research/six-species-classification/optional-weak/final65/72943af30-28020930-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/72943af30-28020930-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/72943af30-28020930-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x72943af30 0x28020930)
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

end Maths.SixSpeciesClassification.Hybrid.Template108

/-! All signed subpatterns of invasion-cover.tsv line 71 (template 118). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template118
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x762c38c3c 0x20820c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x762c38c3c 0x20820c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/762c38c3c-20820c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/762c38c3c-20820c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/762c38c3c-20820c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x762c38c3c 0x20820c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template118

/-! All signed subpatterns of invasion-ratios.tsv line 315 (template 679). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template679
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x429d82b38 0x20c00b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x429d82b38 0x20c00b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/429d82b38-20c00b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429d82b38-20c00b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429d82b38-20c00b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x429d82b38 0x20c00b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template679

/-! All signed subpatterns of invasion-ratios.tsv line 58 (template 517). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template517
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42a1f8d44 0x20038c00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42a1f8d44 0x20038c00
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f8d44-20038c00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f8d44-20038c00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f8d44-20038c00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42a1f8d44 0x20038c00)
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

end Maths.SixSpeciesClassification.Hybrid.Template517

/-! All signed subpatterns of invasion-cover.tsv line 201 (template 248). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template248
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56a0a0f34 0x20020e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56a0a0f34 0x20020e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/56a0a0f34-20020e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56a0a0f34-20020e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56a0a0f34-20020e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56a0a0f34 0x20020e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template248

/-! All signed subpatterns of invasion-ratios.tsv line 118 (template 570). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template570
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56e090e60 0x24000e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56e090e60 0x24000e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/56e090e60-24000e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56e090e60-24000e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56e090e60-24000e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56e090e60 0x24000e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template570
