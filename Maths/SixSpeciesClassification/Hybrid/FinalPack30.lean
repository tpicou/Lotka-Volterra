import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 372 (template 706). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template706
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e483aa2e 0x830820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e483aa2e 0x830820
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e483aa2e-830820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e483aa2e-830820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e483aa2e-830820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e483aa2e 0x830820)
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

end Maths.SixSpeciesClassification.Hybrid.Template706

/-! All signed subpatterns of invasion-ratios.tsv line 387 (template 718). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template718
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1c8d38926 0x438820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1c8d38926 0x438820
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d38926-438820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d38926-438820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d38926-438820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1c8d38926 0x438820)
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

end Maths.SixSpeciesClassification.Hybrid.Template718

/-! All signed subpatterns of invasion-ratios.tsv line 232 (template 637). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template637
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50fc62a10 0xc20810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50fc62a10 0xc20810
  (include_str "../../../research/six-species-classification/optional-weak/final65/50fc62a10-c20810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50fc62a10-c20810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50fc62a10-c20810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50fc62a10 0xc20810)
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

end Maths.SixSpeciesClassification.Hybrid.Template637

/-! All signed subpatterns of invasion-cover.tsv line 318 (template 365). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template365
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4e011af22 0x400008f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4e011af22 0x400008f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e011af22-400008f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e011af22-400008f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4e011af22-400008f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4e011af22 0x400008f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template365
