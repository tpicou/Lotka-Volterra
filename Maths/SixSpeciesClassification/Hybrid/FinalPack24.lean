import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 55 (template 102). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template102
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48ad78a3c 0xc38838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48ad78a3c 0xc38838
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ad78a3c-c38838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ad78a3c-c38838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ad78a3c-c38838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48ad78a3c 0xc38838)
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

end Maths.SixSpeciesClassification.Hybrid.Template102

/-! All signed subpatterns of invasion-cover.tsv line 341 (template 388). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template388
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2629b8528 0x838420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2629b8528 0x838420
  (include_str "../../../research/six-species-classification/optional-weak/final65/2629b8528-838420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2629b8528-838420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2629b8528-838420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2629b8528 0x838420)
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

end Maths.SixSpeciesClassification.Hybrid.Template388

/-! All signed subpatterns of invasion-ratios.tsv line 64 (template 522). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template522
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4838aab70 0xb30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4838aab70 0xb30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4838aab70-b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4838aab70-b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4838aab70-b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4838aab70 0xb30)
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

end Maths.SixSpeciesClassification.Hybrid.Template522

/-! All signed subpatterns of invasion-ratios.tsv line 262 (template 653). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template653
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50ec62a38 0xc20838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50ec62a38 0xc20838
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ec62a38-c20838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ec62a38-c20838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ec62a38-c20838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50ec62a38 0xc20838)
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

end Maths.SixSpeciesClassification.Hybrid.Template653

/-! All signed subpatterns of invasion-cover.tsv line 353 (template 400). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template400
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x466938530 0x20038420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x466938530 0x20038420
  (include_str "../../../research/six-species-classification/optional-weak/final65/466938530-20038420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/466938530-20038420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/466938530-20038420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x466938530 0x20038420)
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

end Maths.SixSpeciesClassification.Hybrid.Template400

/-! All signed subpatterns of invasion-cover.tsv line 222 (template 269). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template269
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x622462d68 0x20000d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x622462d68 0x20000d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/622462d68-20000d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/622462d68-20000d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/622462d68-20000d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x622462d68 0x20000d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template269

/-! All signed subpatterns of invasion-cover.tsv line 245 (template 292). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template292
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50ac20e74 0x8020e30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50ac20e74 0x8020e30
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ac20e74-8020e30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ac20e74-8020e30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ac20e74-8020e30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50ac20e74 0x8020e30)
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

end Maths.SixSpeciesClassification.Hybrid.Template292

/-! All signed subpatterns of invasion-cover.tsv line 351 (template 398). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template398
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x562938c14 0x20028c00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x562938c14 0x20028c00
  (include_str "../../../research/six-species-classification/optional-weak/final65/562938c14-20028c00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/562938c14-20028c00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/562938c14-20028c00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x562938c14 0x20028c00)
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

end Maths.SixSpeciesClassification.Hybrid.Template398
