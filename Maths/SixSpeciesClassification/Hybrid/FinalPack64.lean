import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 410 (template 734). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template734
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5628a0f34 0x20020e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5628a0f34 0x20020e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/5628a0f34-20020e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5628a0f34-20020e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5628a0f34-20020e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5628a0f34 0x20020e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template734

/-! All signed subpatterns of invasion-cover.tsv line 176 (template 223). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template223
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x60d8b0b1c 0x830a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x60d8b0b1c 0x830a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/60d8b0b1c-830a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/60d8b0b1c-830a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/60d8b0b1c-830a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x60d8b0b1c 0x830a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template223

/-! All signed subpatterns of invasion-ratios.tsv line 37 (template 500). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template500
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x188c83e64 0x400e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x188c83e64 0x400e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/188c83e64-400e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/188c83e64-400e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/188c83e64-400e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x188c83e64 0x400e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template500

/-! All signed subpatterns of invasion-ratios.tsv line 113 (template 565). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template565
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xe453ac60 0x18c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xe453ac60 0x18c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/e453ac60-18c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/e453ac60-18c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/e453ac60-18c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xe453ac60 0x18c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template565

/-! All signed subpatterns of invasion-ratios.tsv line 169 (template 599). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template599
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x202c61e36 0x800e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x202c61e36 0x800e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/202c61e36-800e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202c61e36-800e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202c61e36-800e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x202c61e36 0x800e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template599
