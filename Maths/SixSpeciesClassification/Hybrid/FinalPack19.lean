import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 72 (template 119). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template119
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x422109f7e 0x20008c3e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x422109f7e 0x20008c3e
  (include_str "../../../research/six-species-classification/optional-weak/final65/422109f7e-20008c3e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/422109f7e-20008c3e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/422109f7e-20008c3e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x422109f7e 0x20008c3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template119

/-! All signed subpatterns of invasion-cover.tsv line 166 (template 213). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template213
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42d1b2e0c 0x20030e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42d1b2e0c 0x20030e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d1b2e0c-20030e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d1b2e0c-20030e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d1b2e0c-20030e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42d1b2e0c 0x20030e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template213

/-! All signed subpatterns of invasion-ratios.tsv line 35 (template 499). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template499
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x202d93c6c 0x800c2c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x202d93c6c 0x800c2c
  (include_str "../../../research/six-species-classification/optional-weak/final65/202d93c6c-800c2c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202d93c6c-800c2c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202d93c6c-800c2c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x202d93c6c 0x800c2c)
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

end Maths.SixSpeciesClassification.Hybrid.Template499

/-! All signed subpatterns of invasion-cover.tsv line 167 (template 214). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template214
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x429ca2b38 0x20c00b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x429ca2b38 0x20c00b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/429ca2b38-20c00b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429ca2b38-20c00b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429ca2b38-20c00b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x429ca2b38 0x20c00b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template214

/-! All signed subpatterns of invasion-cover.tsv line 312 (template 359). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template359
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x321ca0b38 0xc20a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x321ca0b38 0xc20a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/321ca0b38-c20a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/321ca0b38-c20a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/321ca0b38-c20a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x321ca0b38 0xc20a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template359

/-! All signed subpatterns of invasion-cover.tsv line 307 (template 354). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template354
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a15a8c34 0x20028830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a15a8c34 0x20028830
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a15a8c34-20028830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a15a8c34-20028830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a15a8c34-20028830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a15a8c34 0x20028830)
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

end Maths.SixSpeciesClassification.Hybrid.Template354

/-! All signed subpatterns of invasion-cover.tsv line 254 (template 301). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template301
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4278b1b10 0x20030a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4278b1b10 0x20030a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/4278b1b10-20030a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4278b1b10-20030a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4278b1b10-20030a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4278b1b10 0x20030a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template301
