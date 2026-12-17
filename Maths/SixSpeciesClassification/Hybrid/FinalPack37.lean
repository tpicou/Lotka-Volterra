import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 91 (template 138). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template138
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4291b8d3a 0x20038c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4291b8d3a 0x20038c30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4291b8d3a-20038c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4291b8d3a-20038c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4291b8d3a-20038c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4291b8d3a 0x20038c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template138

/-! All signed subpatterns of invasion-ratios.tsv line 125 (template 577). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template577
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xc8cb8f60 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xc8cb8f60 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8cb8f60-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8cb8f60-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8cb8f60-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xc8cb8f60 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template577

/-! All signed subpatterns of invasion-cover.tsv line 112 (template 159). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template159
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4238aaf50 0x20000f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4238aaf50 0x20000f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aaf50-20000f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aaf50-20000f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aaf50-20000f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4238aaf50 0x20000f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template159

/-! All signed subpatterns of invasion-cover.tsv line 294 (template 341). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template341
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x521498b32 0x20000b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x521498b32 0x20000b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/521498b32-20000b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/521498b32-20000b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/521498b32-20000b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x521498b32 0x20000b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template341

/-! All signed subpatterns of invasion-cover.tsv line 350 (template 397). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template397
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46c4b0e30 0x24400e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46c4b0e30 0x24400e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46c4b0e30-24400e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46c4b0e30-24400e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46c4b0e30-24400e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46c4b0e30 0x24400e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template397

/-! All signed subpatterns of invasion-cover.tsv line 221 (template 268). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template268
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x220cd2d68 0xc00d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x220cd2d68 0xc00d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/220cd2d68-c00d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/220cd2d68-c00d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/220cd2d68-c00d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x220cd2d68 0xc00d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template268
