import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 34 (template 81). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template81
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x725da0f34 0x20820a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x725da0f34 0x20820a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/725da0f34-20820a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/725da0f34-20820a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/725da0f34-20820a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x725da0f34 0x20820a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template81

/-! All signed subpatterns of invasion-cover.tsv line 94 (template 141). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template141
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7600a0f3e 0x400020e30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7600a0f3e 0x400020e30
  (include_str "../../../research/six-species-classification/optional-weak/final65/7600a0f3e-400020e30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7600a0f3e-400020e30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7600a0f3e-400020e30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7600a0f3e 0x400020e30)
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

end Maths.SixSpeciesClassification.Hybrid.Template141

/-! All signed subpatterns of invasion-ratios.tsv line 481 (template 751). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template751
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1624b0f24 0x30620) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1624b0f24 0x30620
  (include_str "../../../research/six-species-classification/optional-weak/final65/1624b0f24-30620-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1624b0f24-30620-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1624b0f24-30620-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1624b0f24 0x30620)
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

end Maths.SixSpeciesClassification.Hybrid.Template751

/-! All signed subpatterns of invasion-ratios.tsv line 70 (template 527). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template527
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x281192c7c 0x83c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x281192c7c 0x83c
  (include_str "../../../research/six-species-classification/optional-weak/final65/281192c7c-83c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/281192c7c-83c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/281192c7c-83c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x281192c7c 0x83c)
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

end Maths.SixSpeciesClassification.Hybrid.Template527

/-! All signed subpatterns of invasion-ratios.tsv line 112 (template 564). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template564
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1cc912e60 0x10e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1cc912e60 0x10e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/1cc912e60-10e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1cc912e60-10e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1cc912e60-10e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1cc912e60 0x10e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template564
