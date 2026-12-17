import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 295 (template 662). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template662
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5a792a836 0x20028830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5a792a836 0x20028830
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a792a836-20028830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a792a836-20028830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a792a836-20028830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5a792a836 0x20028830)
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

end Maths.SixSpeciesClassification.Hybrid.Template662

/-! All signed subpatterns of invasion-cover.tsv line 108 (template 155). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template155
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x662d38c38 0x20828c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x662d38c38 0x20828c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/662d38c38-20828c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/662d38c38-20828c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/662d38c38-20828c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x662d38c38 0x20828c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template155

/-! All signed subpatterns of invasion-cover.tsv line 174 (template 221). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template221
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6a50a0f34 0x20020a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6a50a0f34 0x20020a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a50a0f34-20020a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a50a0f34-20020a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a50a0f34-20020a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6a50a0f34 0x20020a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template221

/-! All signed subpatterns of invasion-cover.tsv line 264 (template 311). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template311
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c2060c3a 0x100000c28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c2060c3a 0x100000c28
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2060c3a-100000c28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2060c3a-100000c28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2060c3a-100000c28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c2060c3a 0x100000c28)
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

end Maths.SixSpeciesClassification.Hybrid.Template311

/-! All signed subpatterns of invasion-cover.tsv line 162 (template 209). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template209
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x523938c32 0x20028c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x523938c32 0x20028c30
  (include_str "../../../research/six-species-classification/optional-weak/final65/523938c32-20028c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/523938c32-20028c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/523938c32-20028c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x523938c32 0x20028c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template209

/-! All signed subpatterns of invasion-wedge-families.tsv line 8 (template 759). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template759
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x602941c3e 0x800c2c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x602941c3e 0x800c2c
  (include_str "../../../research/six-species-classification/optional-weak/final65/602941c3e-800c2c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/602941c3e-800c2c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/602941c3e-800c2c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x602941c3e 0x800c2c)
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

end Maths.SixSpeciesClassification.Hybrid.Template759
