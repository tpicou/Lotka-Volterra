import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 53 (template 100). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template100
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a29f052e 0x830428) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a29f052e 0x830428
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a29f052e-830428-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a29f052e-830428-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a29f052e-830428-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a29f052e 0x830428)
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

end Maths.SixSpeciesClassification.Hybrid.Template100

/-! All signed subpatterns of invasion-cover.tsv line 210 (template 257). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template257
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x662138c3c 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x662138c3c 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/662138c3c-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/662138c3c-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/662138c3c-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x662138c3c 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template257

/-! All signed subpatterns of invasion-ratios.tsv line 177 (template 607). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template607
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42d12bc12 0x20028c10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42d12bc12 0x20028c10
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d12bc12-20028c10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d12bc12-20028c10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d12bc12-20028c10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42d12bc12 0x20028c10)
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

end Maths.SixSpeciesClassification.Hybrid.Template607

/-! All signed subpatterns of invasion-cover.tsv line 225 (template 272). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template272
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2229f8544 0x838400) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2229f8544 0x838400
  (include_str "../../../research/six-species-classification/optional-weak/final65/2229f8544-838400-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2229f8544-838400-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2229f8544-838400-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2229f8544 0x838400)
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

end Maths.SixSpeciesClassification.Hybrid.Template272

/-! All signed subpatterns of invasion-cover.tsv line 258 (template 305). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template305
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4668b1b20 0x20030a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4668b1b20 0x20030a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4668b1b20-20030a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4668b1b20-20030a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4668b1b20-20030a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4668b1b20 0x20030a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template305

/-! All signed subpatterns of invasion-cover.tsv line 286 (template 333). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template333
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x284872f28 0x810d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x284872f28 0x810d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/284872f28-810d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/284872f28-810d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/284872f28-810d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x284872f28 0x810d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template333

/-! All signed subpatterns of invasion-cover.tsv line 352 (template 399). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template399
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x462938c34 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x462938c34 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/462938c34-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/462938c34-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/462938c34-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x462938c34 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template399
