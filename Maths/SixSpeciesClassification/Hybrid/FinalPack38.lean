import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 161 (template 208). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template208
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x723138c32 0x20028c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x723138c32 0x20028c30
  (include_str "../../../research/six-species-classification/optional-weak/final65/723138c32-20028c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/723138c32-20028c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/723138c32-20028c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x723138c32 0x20028c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template208

/-! All signed subpatterns of invasion-cover.tsv line 96 (template 143). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template143
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6e0138a3e 0x400038830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6e0138a3e 0x400038830
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e0138a3e-400038830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e0138a3e-400038830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e0138a3e-400038830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6e0138a3e 0x400038830)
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

end Maths.SixSpeciesClassification.Hybrid.Template143

/-! All signed subpatterns of invasion-ratios.tsv line 178 (template 608). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template608
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42592bc12 0x20028c10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42592bc12 0x20028c10
  (include_str "../../../research/six-species-classification/optional-weak/final65/42592bc12-20028c10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42592bc12-20028c10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42592bc12-20028c10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42592bc12 0x20028c10)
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

end Maths.SixSpeciesClassification.Hybrid.Template608

/-! All signed subpatterns of invasion-cover.tsv line 219 (template 266). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template266
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x220dc2d68 0xc00d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x220dc2d68 0xc00d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/220dc2d68-c00d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/220dc2d68-c00d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/220dc2d68-c00d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x220dc2d68 0xc00d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template266

/-! All signed subpatterns of invasion-wedge-families.tsv line 12 (template 763). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template763
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1cc912a26 0x10a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1cc912a26 0x10a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/1cc912a26-10a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1cc912a26-10a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1cc912a26-10a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1cc912a26 0x10a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template763

/-! All signed subpatterns of invasion-cover.tsv line 177 (template 224). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template224
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x205cb8f14 0x838a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x205cb8f14 0x838a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/205cb8f14-838a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/205cb8f14-838a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/205cb8f14-838a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x205cb8f14 0x838a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template224
