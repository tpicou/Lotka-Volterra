import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 27 (template 492). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template492
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228d3b07e 0xc3803e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228d3b07e 0xc3803e
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d3b07e-c3803e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d3b07e-c3803e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d3b07e-c3803e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228d3b07e 0xc3803e)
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

end Maths.SixSpeciesClassification.Hybrid.Template492

/-! All signed subpatterns of invasion-cover.tsv line 143 (template 190). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template190
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x488d7883a 0xd00838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x488d7883a 0xd00838
  (include_str "../../../research/six-species-classification/optional-weak/final65/488d7883a-d00838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/488d7883a-d00838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/488d7883a-d00838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x488d7883a 0xd00838)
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

end Maths.SixSpeciesClassification.Hybrid.Template190

/-! All signed subpatterns of invasion-ratios.tsv line 319 (template 680). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template680
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a183aa34 0x830810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a183aa34 0x830810
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a183aa34-830810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a183aa34-830810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a183aa34-830810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a183aa34 0x830810)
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

end Maths.SixSpeciesClassification.Hybrid.Template680

/-! All signed subpatterns of invasion-hybrid.tsv line 20 (template 18). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template18
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50cca1e2c 0xc20e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50cca1e2c 0xc20e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/50cca1e2c-c20e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50cca1e2c-c20e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50cca1e2c-c20e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50cca1e2c 0xc20e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template18

/-! All signed subpatterns of invasion-cover.tsv line 237 (template 284). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template284
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6c8812f60 0x600000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6c8812f60 0x600000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c8812f60-600000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c8812f60-600000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c8812f60-600000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6c8812f60 0x600000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template284

/-! All signed subpatterns of invasion-cover.tsv line 336 (template 383). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template383
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56050af24 0x400008f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56050af24 0x400008f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/56050af24-400008f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56050af24-400008f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56050af24-400008f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56050af24 0x400008f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template383

/-! All signed subpatterns of invasion-ratios.tsv line 60 (template 519). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template519
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4885f8864 0x438820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4885f8864 0x438820
  (include_str "../../../research/six-species-classification/optional-weak/final65/4885f8864-438820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4885f8864-438820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4885f8864-438820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4885f8864 0x438820)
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

end Maths.SixSpeciesClassification.Hybrid.Template519

/-! All signed subpatterns of invasion-cover.tsv line 262 (template 309). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template309
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x522939c30 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x522939c30 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/522939c30-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/522939c30-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/522939c30-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x522939c30 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template309
