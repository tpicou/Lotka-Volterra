import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 66 (template 524). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template524
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22f8aaf50 0x800f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22f8aaf50 0x800f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/22f8aaf50-800f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22f8aaf50-800f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22f8aaf50-800f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22f8aaf50 0x800f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template524

/-! All signed subpatterns of invasion-ratios.tsv line 436 (template 746). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template746
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46e138730 0x20038420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46e138730 0x20038420
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e138730-20038420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e138730-20038420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e138730-20038420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46e138730 0x20038420)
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

end Maths.SixSpeciesClassification.Hybrid.Template746

/-! All signed subpatterns of invasion-cover.tsv line 113 (template 160). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template160
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4238aab70 0x20000b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4238aab70 0x20000b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aab70-20000b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aab70-20000b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aab70-20000b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4238aab70 0x20000b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template160

/-! All signed subpatterns of invasion-cover.tsv line 204 (template 251). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template251
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44cca8e34 0xc20e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44cca8e34 0xc20e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cca8e34-c20e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cca8e34-c20e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cca8e34-c20e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44cca8e34 0xc20e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template251

/-! All signed subpatterns of invasion-hybrid.tsv line 29 (template 27). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template27
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x528c5293a 0x20c00938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x528c5293a 0x20c00938
  (include_str "../../../research/six-species-classification/optional-weak/final65/528c5293a-20c00938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/528c5293a-20c00938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/528c5293a-20c00938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x528c5293a 0x20c00938)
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

end Maths.SixSpeciesClassification.Hybrid.Template27

/-! All signed subpatterns of invasion-cover.tsv line 270 (template 317). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template317
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x12846a93a 0x420938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x12846a93a 0x420938
  (include_str "../../../research/six-species-classification/optional-weak/final65/12846a93a-420938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12846a93a-420938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12846a93a-420938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x12846a93a 0x420938)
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

end Maths.SixSpeciesClassification.Hybrid.Template317

/-! All signed subpatterns of invasion-cover.tsv line 216 (template 263). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template263
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42692bc60 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42692bc60 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/42692bc60-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42692bc60-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42692bc60-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42692bc60 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template263

/-! All signed subpatterns of invasion-cover.tsv line 310 (template 357). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template357
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3218b8a34 0x830a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3218b8a34 0x830a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/3218b8a34-830a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3218b8a34-830a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3218b8a34-830a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3218b8a34 0x830a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template357

/-! All signed subpatterns of invasion-ratios.tsv line 181 (template 611). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template611
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1210a9f1a 0x20f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1210a9f1a 0x20f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/1210a9f1a-20f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1210a9f1a-20f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1210a9f1a-20f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1210a9f1a 0x20f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template611
