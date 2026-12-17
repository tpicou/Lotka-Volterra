import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 97 (template 144). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template144
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6e0138f2a 0x400038c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6e0138f2a 0x400038c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e0138f2a-400038c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e0138f2a-400038c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e0138f2a-400038c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6e0138f2a 0x400038c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template144

/-! All signed subpatterns of invasion-cover.tsv line 179 (template 226). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template226
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50d8a8e1c 0x820e10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50d8a8e1c 0x820e10
  (include_str "../../../research/six-species-classification/optional-weak/final65/50d8a8e1c-820e10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50d8a8e1c-820e10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50d8a8e1c-820e10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50d8a8e1c 0x820e10)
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

end Maths.SixSpeciesClassification.Hybrid.Template226

/-! All signed subpatterns of invasion-cover.tsv line 285 (template 332). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template332
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x188d7a824 0x438800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x188d7a824 0x438800
  (include_str "../../../research/six-species-classification/optional-weak/final65/188d7a824-438800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/188d7a824-438800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/188d7a824-438800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x188d7a824 0x438800)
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

end Maths.SixSpeciesClassification.Hybrid.Template332

/-! All signed subpatterns of invasion-ratios.tsv line 297 (template 664). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template664
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22bc22d12 0x28800d10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22bc22d12 0x28800d10
  (include_str "../../../research/six-species-classification/optional-weak/final65/22bc22d12-28800d10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22bc22d12-28800d10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22bc22d12-28800d10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22bc22d12 0x28800d10)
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

end Maths.SixSpeciesClassification.Hybrid.Template664

/-! All signed subpatterns of invasion-ratios.tsv line 57 (template 516). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template516
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x284072f68 0x10d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x284072f68 0x10d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/284072f68-10d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/284072f68-10d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/284072f68-10d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x284072f68 0x10d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template516
