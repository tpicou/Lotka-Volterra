import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-hybrid.tsv line 23 (template 21). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template21
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48ad39a3c 0xc3883c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48ad39a3c 0xc3883c
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ad39a3c-c3883c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ad39a3c-c3883c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48ad39a3c-c3883c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48ad39a3c 0xc3883c)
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

end Maths.SixSpeciesClassification.Hybrid.Template21

/-! All signed subpatterns of invasion-ratios.tsv line 122 (template 574). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template574
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7e00a0f64 0x400020e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7e00a0f64 0x400020e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e00a0f64-400020e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e00a0f64-400020e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e00a0f64-400020e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7e00a0f64 0x400020e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template574

/-! All signed subpatterns of invasion-ratios.tsv line 46 (template 508). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template508
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4260cac7c 0x20000c3c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4260cac7c 0x20000c3c
  (include_str "../../../research/six-species-classification/optional-weak/final65/4260cac7c-20000c3c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4260cac7c-20000c3c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4260cac7c-20000c3c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4260cac7c 0x20000c3c)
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

end Maths.SixSpeciesClassification.Hybrid.Template508

/-! All signed subpatterns of invasion-wedge-families.tsv line 15 (template 766). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template766
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7e013a826 0x400038820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7e013a826 0x400038820
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e013a826-400038820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e013a826-400038820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e013a826-400038820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7e013a826 0x400038820)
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

end Maths.SixSpeciesClassification.Hybrid.Template766

/-! All signed subpatterns of invasion-ratios.tsv line 478 (template 748). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template748
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x268582f28 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x268582f28 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/268582f28-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268582f28-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268582f28-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x268582f28 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template748
