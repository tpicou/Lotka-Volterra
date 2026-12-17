import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 59 (template 106). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template106
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42913af3c 0x20038f30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42913af3c 0x20038f30
  (include_str "../../../research/six-species-classification/optional-weak/final65/42913af3c-20038f30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42913af3c-20038f30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42913af3c-20038f30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42913af3c 0x20038f30)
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

end Maths.SixSpeciesClassification.Hybrid.Template106

/-! All signed subpatterns of invasion-ratios.tsv line 256 (template 651). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template651
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3ac54883a 0x500838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3ac54883a 0x500838
  (include_str "../../../research/six-species-classification/optional-weak/final65/3ac54883a-500838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3ac54883a-500838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3ac54883a-500838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3ac54883a 0x500838)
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

end Maths.SixSpeciesClassification.Hybrid.Template651

/-! All signed subpatterns of invasion-cover.tsv line 208 (template 255). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template255
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x468da8e30 0x20d00e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x468da8e30 0x20d00e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/468da8e30-20d00e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/468da8e30-20d00e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/468da8e30-20d00e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x468da8e30 0x20d00e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template255

/-! All signed subpatterns of invasion-cover.tsv line 160 (template 207). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template207
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4258b0b36 0x20030a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4258b0b36 0x20030a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4258b0b36-20030a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4258b0b36-20030a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4258b0b36-20030a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4258b0b36 0x20030a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template207

/-! All signed subpatterns of invasion-cover.tsv line 335 (template 382). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template382
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46692ac30 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46692ac30 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46692ac30-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46692ac30-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46692ac30-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46692ac30 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template382

/-! All signed subpatterns of invasion-cover.tsv line 272 (template 319). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template319
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x28c46883e 0x40083c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x28c46883e 0x40083c
  (include_str "../../../research/six-species-classification/optional-weak/final65/28c46883e-40083c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/28c46883e-40083c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/28c46883e-40083c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x28c46883e 0x40083c)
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

end Maths.SixSpeciesClassification.Hybrid.Template319

/-! All signed subpatterns of invasion-cover.tsv line 233 (template 280). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template280
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48f930a48 0x830800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48f930a48 0x830800
  (include_str "../../../research/six-species-classification/optional-weak/final65/48f930a48-830800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48f930a48-830800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48f930a48-830800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48f930a48 0x830800)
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

end Maths.SixSpeciesClassification.Hybrid.Template280

/-! All signed subpatterns of invasion-cover.tsv line 331 (template 378). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template378
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44ec2a234 0xc20020) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44ec2a234 0xc20020
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec2a234-c20020-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec2a234-c20020-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec2a234-c20020-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44ec2a234 0xc20020)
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

end Maths.SixSpeciesClassification.Hybrid.Template378
