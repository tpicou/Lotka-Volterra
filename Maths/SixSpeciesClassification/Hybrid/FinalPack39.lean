import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 109 (template 562). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template562
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4e011af60 0x400008f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4e011af60 0x400008f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e011af60-400008f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e011af60-400008f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e011af60-400008f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4e011af60 0x400008f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template562

/-! All signed subpatterns of invasion-ratios.tsv line 180 (template 610). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template610
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x425089f3a 0x20000f30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x425089f3a 0x20000f30
  (include_str "../../../research/six-species-classification/optional-weak/final65/425089f3a-20000f30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/425089f3a-20000f30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/425089f3a-20000f30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x425089f3a 0x20000f30)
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

end Maths.SixSpeciesClassification.Hybrid.Template610

/-! All signed subpatterns of invasion-ratios.tsv line 242 (template 642). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template642
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4240faf0a 0x20030f08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4240faf0a 0x20030f08
  (include_str "../../../research/six-species-classification/optional-weak/final65/4240faf0a-20030f08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4240faf0a-20030f08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4240faf0a-20030f08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4240faf0a 0x20030f08)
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

end Maths.SixSpeciesClassification.Hybrid.Template642

/-! All signed subpatterns of invasion-cover.tsv line 304 (template 351). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template351
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7a112ac30 0x20028830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7a112ac30 0x20028830
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a112ac30-20028830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a112ac30-20028830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a112ac30-20028830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7a112ac30 0x20028830)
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

end Maths.SixSpeciesClassification.Hybrid.Template351
