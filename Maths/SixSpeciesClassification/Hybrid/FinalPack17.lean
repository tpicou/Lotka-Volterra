import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 103 (template 150). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template150
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x448db8e38 0xd00e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x448db8e38 0xd00e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/448db8e38-d00e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448db8e38-d00e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448db8e38-d00e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x448db8e38 0xd00e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template150

/-! All signed subpatterns of invasion-ratios.tsv line 67 (template 525). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template525
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22b8baf50 0x800f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22b8baf50 0x800f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/22b8baf50-800f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22b8baf50-800f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22b8baf50-800f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22b8baf50 0x800f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template525

/-! All signed subpatterns of invasion-ratios.tsv line 230 (template 636). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template636
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42d1f2e04 0x20030e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42d1f2e04 0x20030e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d1f2e04-20030e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d1f2e04-20030e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d1f2e04-20030e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42d1f2e04 0x20030e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template636

/-! All signed subpatterns of invasion-cover.tsv line 238 (template 285). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template285
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xec13ac60 0x18c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xec13ac60 0x18c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/ec13ac60-18c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/ec13ac60-18c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/ec13ac60-18c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xec13ac60 0x18c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template285

/-! All signed subpatterns of invasion-ratios.tsv line 260 (template 652). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template652
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48ac62b38 0xc00938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48ac62b38 0xc00938
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ac62b38-c00938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ac62b38-c00938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ac62b38-c00938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48ac62b38 0xc00938)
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

end Maths.SixSpeciesClassification.Hybrid.Template652

/-! All signed subpatterns of invasion-cover.tsv line 183 (template 230). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template230
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a1d20b38 0xc20810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a1d20b38 0xc20810
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a1d20b38-c20810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a1d20b38-c20810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a1d20b38-c20810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a1d20b38 0xc20810)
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

end Maths.SixSpeciesClassification.Hybrid.Template230

/-! All signed subpatterns of invasion-cover.tsv line 228 (template 275). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template275
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42f0b0b44 0x20030a00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42f0b0b44 0x20030a00
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f0b0b44-20030a00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f0b0b44-20030a00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f0b0b44-20030a00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42f0b0b44 0x20030a00)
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

end Maths.SixSpeciesClassification.Hybrid.Template275

/-! All signed subpatterns of invasion-ratios.tsv line 168 (template 598). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template598
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x202d41e36 0x800e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x202d41e36 0x800e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/202d41e36-800e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202d41e36-800e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202d41e36-800e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x202d41e36 0x800e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template598
