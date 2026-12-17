import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 23 (template 488). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template488
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x8453b87e 0x1883e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x8453b87e 0x1883e
  (include_str "../../../research/six-species-classification/optional-weak/final65/8453b87e-1883e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/8453b87e-1883e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/8453b87e-1883e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x8453b87e 0x1883e)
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

end Maths.SixSpeciesClassification.Hybrid.Template488

/-! All signed subpatterns of invasion-cover.tsv line 148 (template 195). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template195
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x626c42d38 0x20800d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x626c42d38 0x20800d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/626c42d38-20800d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626c42d38-20800d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626c42d38-20800d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x626c42d38 0x20800d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template195

/-! All signed subpatterns of invasion-ratios.tsv line 72 (template 529). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template529
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6810aaf70 0xb30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6810aaf70 0xb30
  (include_str "../../../research/six-species-classification/optional-weak/final65/6810aaf70-b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6810aaf70-b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6810aaf70-b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6810aaf70 0xb30)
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

end Maths.SixSpeciesClassification.Hybrid.Template529

/-! All signed subpatterns of invasion-cover.tsv line 256 (template 303). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template303
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2629b9520 0x838420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2629b9520 0x838420
  (include_str "../../../research/six-species-classification/optional-weak/final65/2629b9520-838420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2629b9520-838420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2629b9520-838420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2629b9520 0x838420)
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

end Maths.SixSpeciesClassification.Hybrid.Template303

/-! All signed subpatterns of invasion-cover.tsv line 317 (template 364). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template364
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x489938e18 0x838810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x489938e18 0x838810
  (include_str "../../../research/six-species-classification/optional-weak/final65/489938e18-838810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/489938e18-838810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/489938e18-838810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x489938e18 0x838810)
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

end Maths.SixSpeciesClassification.Hybrid.Template364

/-! All signed subpatterns of invasion-cover.tsv line 220 (template 267). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template267
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2048f2d68 0x810d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2048f2d68 0x810d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/2048f2d68-810d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2048f2d68-810d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2048f2d68-810d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2048f2d68 0x810d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template267

/-! All signed subpatterns of invasion-cover.tsv line 287 (template 334). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template334
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x324852f28 0x810d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x324852f28 0x810d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/324852f28-810d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/324852f28-810d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/324852f28-810d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x324852f28 0x810d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template334
