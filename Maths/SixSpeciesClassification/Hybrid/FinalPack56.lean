import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 58 (template 105). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template105
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x527928d36 0x20028c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x527928d36 0x20028c30
  (include_str "../../../research/six-species-classification/optional-weak/final65/527928d36-20028c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/527928d36-20028c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/527928d36-20028c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x527928d36 0x20028c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template105

/-! All signed subpatterns of invasion-ratios.tsv line 62 (template 520). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template520
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c108af70 0xb30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c108af70 0xb30
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c108af70-b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c108af70-b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c108af70-b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c108af70 0xb30)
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

end Maths.SixSpeciesClassification.Hybrid.Template520

/-! All signed subpatterns of invasion-cover.tsv line 158 (template 205). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template205
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42792ac16 0x20028c10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42792ac16 0x20028c10
  (include_str "../../../research/six-species-classification/optional-weak/final65/42792ac16-20028c10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42792ac16-20028c10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42792ac16-20028c10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42792ac16 0x20028c10)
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

end Maths.SixSpeciesClassification.Hybrid.Template205

/-! All signed subpatterns of invasion-ratios.tsv line 314 (template 678). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template678
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7a108af30 0x20000b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7a108af30 0x20000b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a108af30-20000b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a108af30-20000b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a108af30-20000b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7a108af30 0x20000b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template678

/-! All signed subpatterns of invasion-cover.tsv line 199 (template 246). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template246
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46491af30 0x20018f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46491af30 0x20018f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46491af30-20018f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46491af30-20018f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46491af30-20018f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46491af30 0x20018f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template246

/-! All signed subpatterns of invasion-cover.tsv line 156 (template 203). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template203
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42c172f0c 0x20030f08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42c172f0c 0x20030f08
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c172f0c-20030f08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c172f0c-20030f08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c172f0c-20030f08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42c172f0c 0x20030f08)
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

end Maths.SixSpeciesClassification.Hybrid.Template203
