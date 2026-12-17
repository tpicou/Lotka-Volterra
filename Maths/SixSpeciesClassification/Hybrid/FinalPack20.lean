import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 166 (template 596). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template596
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428d43f3a 0x20c00f38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428d43f3a 0x20c00f38
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d43f3a-20c00f38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d43f3a-20c00f38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d43f3a-20c00f38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428d43f3a 0x20c00f38)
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

end Maths.SixSpeciesClassification.Hybrid.Template596

/-! All signed subpatterns of invasion-ratios.tsv line 45 (template 507). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template507
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6824f2d68 0xd28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6824f2d68 0xd28
  (include_str "../../../research/six-species-classification/optional-weak/final65/6824f2d68-d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6824f2d68-d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6824f2d68-d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6824f2d68 0xd28)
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

end Maths.SixSpeciesClassification.Hybrid.Template507

/-! All signed subpatterns of invasion-wedge-families.tsv line 9 (template 760). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template760
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c453b822 0x38820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c453b822 0x38820
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c453b822-38820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c453b822-38820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c453b822-38820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c453b822 0x38820)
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

end Maths.SixSpeciesClassification.Hybrid.Template760

/-! All signed subpatterns of invasion-hybrid.tsv line 42 (template 40). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template40
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x121d2af34 0x28f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x121d2af34 0x28f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/121d2af34-28f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/121d2af34-28f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/121d2af34-28f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x121d2af34 0x28f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template40

/-! All signed subpatterns of invasion-cover.tsv line 118 (template 165). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template165
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4628aaf60 0x20000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4628aaf60 0x20000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4628aaf60-20000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4628aaf60-20000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4628aaf60-20000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4628aaf60 0x20000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template165

/-! All signed subpatterns of invasion-ratios.tsv line 179 (template 609). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template609
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x221891e3e 0x800e14) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x221891e3e 0x800e14
  (include_str "../../../research/six-species-classification/optional-weak/final65/221891e3e-800e14-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/221891e3e-800e14-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/221891e3e-800e14-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x221891e3e 0x800e14)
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

end Maths.SixSpeciesClassification.Hybrid.Template609

/-! All signed subpatterns of invasion-cover.tsv line 324 (template 371). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template371
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x264192e2c 0x10e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x264192e2c 0x10e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/264192e2c-10e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/264192e2c-10e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/264192e2c-10e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x264192e2c 0x10e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template371

/-! All signed subpatterns of invasion-cover.tsv line 229 (template 276). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template276
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4278b0b44 0x20030a00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4278b0b44 0x20030a00
  (include_str "../../../research/six-species-classification/optional-weak/final65/4278b0b44-20030a00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4278b0b44-20030a00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4278b0b44-20030a00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4278b0b44 0x20030a00)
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

end Maths.SixSpeciesClassification.Hybrid.Template276
