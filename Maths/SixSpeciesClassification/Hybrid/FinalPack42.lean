import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 101 (template 555). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template555
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6e009af60 0x400000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6e009af60 0x400000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e009af60-400000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e009af60-400000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6e009af60-400000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6e009af60 0x400000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template555

/-! All signed subpatterns of invasion-wedge-families.tsv line 14 (template 765). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template765
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7e013a80e 0x400038800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7e013a80e 0x400038800
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e013a80e-400038800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e013a80e-400038800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e013a80e-400038800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7e013a80e 0x400038800)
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

end Maths.SixSpeciesClassification.Hybrid.Template765

/-! All signed subpatterns of invasion-ratios.tsv line 427 (template 741). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template741
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x16e438d24 0x8038420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x16e438d24 0x8038420
  (include_str "../../../research/six-species-classification/optional-weak/final65/16e438d24-8038420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/16e438d24-8038420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/16e438d24-8038420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x16e438d24 0x8038420)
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

end Maths.SixSpeciesClassification.Hybrid.Template741

/-! All signed subpatterns of invasion-ratios.tsv line 170 (template 600). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template600
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42a1f9d08 0x20038c08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42a1f9d08 0x20038c08
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f9d08-20038c08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f9d08-20038c08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f9d08-20038c08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42a1f9d08 0x20038c08)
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

end Maths.SixSpeciesClassification.Hybrid.Template600
