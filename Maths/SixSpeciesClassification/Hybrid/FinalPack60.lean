import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 83 (template 130). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template130
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x204c52f3e 0x810f28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x204c52f3e 0x810f28
  (include_str "../../../research/six-species-classification/optional-weak/final65/204c52f3e-810f28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/204c52f3e-810f28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/204c52f3e-810f28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x204c52f3e 0x810f28)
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

end Maths.SixSpeciesClassification.Hybrid.Template130

/-! All signed subpatterns of invasion-cover.tsv line 117 (template 164). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template164
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48fc08b4c 0xc00800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48fc08b4c 0xc00800
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc08b4c-c00800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc08b4c-c00800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc08b4c-c00800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48fc08b4c 0xc00800)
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

end Maths.SixSpeciesClassification.Hybrid.Template164

/-! All signed subpatterns of invasion-cover.tsv line 126 (template 173). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template173
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x424873f0a 0x20030f08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x424873f0a 0x20030f08
  (include_str "../../../research/six-species-classification/optional-weak/final65/424873f0a-20030f08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/424873f0a-20030f08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/424873f0a-20030f08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x424873f0a 0x20030f08)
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

end Maths.SixSpeciesClassification.Hybrid.Template173

/-! All signed subpatterns of invasion-cover.tsv line 129 (template 176). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template176
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2058a1f3a 0x800f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2058a1f3a 0x800f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/2058a1f3a-800f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2058a1f3a-800f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2058a1f3a-800f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2058a1f3a 0x800f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template176

/-! All signed subpatterns of invasion-cover.tsv line 325 (template 372). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template372
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54c0aae14 0x20e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54c0aae14 0x20e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/54c0aae14-20e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54c0aae14-20e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54c0aae14-20e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54c0aae14 0x20e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template372

/-! All signed subpatterns of invasion-cover.tsv line 230 (template 277). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template277
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2815a8d54 0x28810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2815a8d54 0x28810
  (include_str "../../../research/six-species-classification/optional-weak/final65/2815a8d54-28810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2815a8d54-28810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2815a8d54-28810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2815a8d54 0x28810)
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

end Maths.SixSpeciesClassification.Hybrid.Template277

/-! All signed subpatterns of invasion-cover.tsv line 293 (template 340). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template340
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x521098b3a 0x20000b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x521098b3a 0x20000b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/521098b3a-20000b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/521098b3a-20000b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/521098b3a-20000b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x521098b3a 0x20000b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template340

/-! All signed subpatterns of invasion-cover.tsv line 339 (template 386). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template386
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x16a0b0f24 0x30620) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x16a0b0f24 0x30620
  (include_str "../../../research/six-species-classification/optional-weak/final65/16a0b0f24-30620-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/16a0b0f24-30620-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/16a0b0f24-30620-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x16a0b0f24 0x30620)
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

end Maths.SixSpeciesClassification.Hybrid.Template386

/-! All signed subpatterns of invasion-cover.tsv line 311 (template 358). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template358
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3294a0f28 0x420e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3294a0f28 0x420e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/3294a0f28-420e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3294a0f28-420e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3294a0f28-420e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3294a0f28 0x420e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template358
