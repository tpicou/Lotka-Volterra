import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 76 (template 123). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template123
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1e4d3b822 0x38820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1e4d3b822 0x38820
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e4d3b822-38820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e4d3b822-38820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e4d3b822-38820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1e4d3b822 0x38820)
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

end Maths.SixSpeciesClassification.Hybrid.Template123

/-! All signed subpatterns of invasion-ratios.tsv line 195 (template 622). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template622
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5e04b9320 0x400038220) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5e04b9320 0x400038220
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e04b9320-400038220-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e04b9320-400038220-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e04b9320-400038220-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5e04b9320 0x400038220)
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

end Maths.SixSpeciesClassification.Hybrid.Template622

/-! All signed subpatterns of invasion-hybrid.tsv line 38 (template 36). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template36
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6215a8136 0x20028030) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6215a8136 0x20028030
  (include_str "../../../research/six-species-classification/optional-weak/final65/6215a8136-20028030-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6215a8136-20028030-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6215a8136-20028030-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6215a8136 0x20028030)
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

end Maths.SixSpeciesClassification.Hybrid.Template36

/-! All signed subpatterns of invasion-ratios.tsv line 479 (template 749). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template749
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46e13a430 0x20038420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46e13a430 0x20038420
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e13a430-20038420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e13a430-20038420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e13a430-20038420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46e13a430 0x20038420)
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

end Maths.SixSpeciesClassification.Hybrid.Template749

/-! All signed subpatterns of invasion-ratios.tsv line 480 (template 750). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template750
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x14a8b8d24 0x38420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x14a8b8d24 0x38420
  (include_str "../../../research/six-species-classification/optional-weak/final65/14a8b8d24-38420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/14a8b8d24-38420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/14a8b8d24-38420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x14a8b8d24 0x38420)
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

end Maths.SixSpeciesClassification.Hybrid.Template750

/-! All signed subpatterns of invasion-cover.tsv line 434 (template 481). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template481
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5448b2a20 0x30a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5448b2a20 0x30a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/5448b2a20-30a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5448b2a20-30a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5448b2a20-30a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5448b2a20 0x30a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template481
