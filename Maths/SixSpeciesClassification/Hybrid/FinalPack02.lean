import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 87 (template 134). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template134
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4a38aab32 0x20000b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4a38aab32 0x20000b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a38aab32-20000b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a38aab32-20000b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a38aab32-20000b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4a38aab32 0x20000b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template134

/-! All signed subpatterns of invasion-ratios.tsv line 296 (template 663). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template663
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x12f422f36 0x8020f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x12f422f36 0x8020f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/12f422f36-8020f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12f422f36-8020f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12f422f36-8020f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x12f422f36 0x8020f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template663

/-! All signed subpatterns of invasion-ratios.tsv line 117 (template 569). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template569
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56a0a0f64 0x20020e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56a0a0f64 0x20020e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/56a0a0f64-20020e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56a0a0f64-20020e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56a0a0f64-20020e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56a0a0f64 0x20020e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template569

/-! All signed subpatterns of invasion-cover.tsv line 137 (template 184). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template184
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2848f2d2a 0x810d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2848f2d2a 0x810d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/2848f2d2a-810d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2848f2d2a-810d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2848f2d2a-810d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2848f2d2a 0x810d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template184

/-! All signed subpatterns of invasion-ratios.tsv line 48 (template 510). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template510
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42a0e2978 0x20000938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42a0e2978 0x20000938
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a0e2978-20000938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a0e2978-20000938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a0e2978-20000938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42a0e2978 0x20000938)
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

end Maths.SixSpeciesClassification.Hybrid.Template510

/-! All signed subpatterns of invasion-wedge-families.tsv line 10 (template 761). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template761
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e4c99808 0xc10800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e4c99808 0xc10800
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c99808-c10800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c99808-c10800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c99808-c10800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e4c99808 0xc10800)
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

end Maths.SixSpeciesClassification.Hybrid.Template761

/-! All signed subpatterns of invasion-cover.tsv line 282 (template 329). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template329
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42687a42c 0x20038408) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42687a42c 0x20038408
  (include_str "../../../research/six-species-classification/optional-weak/final65/42687a42c-20038408-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42687a42c-20038408-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42687a42c-20038408-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42687a42c 0x20038408)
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

end Maths.SixSpeciesClassification.Hybrid.Template329
