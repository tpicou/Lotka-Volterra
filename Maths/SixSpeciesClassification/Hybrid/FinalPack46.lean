import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 85 (template 539). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template539
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6c24baf60 0xf20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6c24baf60 0xf20
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c24baf60-f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c24baf60-f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c24baf60-f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6c24baf60 0xf20)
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

end Maths.SixSpeciesClassification.Hybrid.Template539

/-! All signed subpatterns of invasion-cover.tsv line 41 (template 88). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template88
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5c4d38d36 0x38820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5c4d38d36 0x38820
  (include_str "../../../research/six-species-classification/optional-weak/final65/5c4d38d36-38820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5c4d38d36-38820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5c4d38d36-38820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5c4d38d36 0x38820)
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

end Maths.SixSpeciesClassification.Hybrid.Template88

/-! All signed subpatterns of invasion-ratios.tsv line 18 (template 486). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template486
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42407b27e 0x2003003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42407b27e 0x2003003e
  (include_str "../../../research/six-species-classification/optional-weak/final65/42407b27e-2003003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42407b27e-2003003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42407b27e-2003003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42407b27e 0x2003003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template486

/-! All signed subpatterns of invasion-ratios.tsv line 398 (template 726). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template726
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46e08af30 0x20000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46e08af30 0x20000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e08af30-20000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e08af30-20000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e08af30-20000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46e08af30 0x20000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template726

/-! All signed subpatterns of invasion-cover.tsv line 289 (template 336). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template336
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x726850e28 0x24800c28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x726850e28 0x24800c28
  (include_str "../../../research/six-species-classification/optional-weak/final65/726850e28-24800c28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/726850e28-24800c28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/726850e28-24800c28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x726850e28 0x24800c28)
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

end Maths.SixSpeciesClassification.Hybrid.Template336
