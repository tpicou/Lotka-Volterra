import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 31 (template 78). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template78
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42cc7af38 0x20c30d38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42cc7af38 0x20c30d38
  (include_str "../../../research/six-species-classification/optional-weak/final65/42cc7af38-20c30d38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42cc7af38-20c30d38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42cc7af38-20c30d38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42cc7af38 0x20c30d38)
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

end Maths.SixSpeciesClassification.Hybrid.Template78

/-! All signed subpatterns of invasion-cover.tsv line 18 (template 65). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template65
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42c13af7e 0x20038f3e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42c13af7e 0x20038f3e
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c13af7e-20038f3e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c13af7e-20038f3e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c13af7e-20038f3e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42c13af7e 0x20038f3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template65

/-! All signed subpatterns of invasion-ratios.tsv line 355 (template 691). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template691
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7e008af2e 0x400000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7e008af2e 0x400000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e008af2e-400000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e008af2e-400000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e008af2e-400000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7e008af2e 0x400000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template691

/-! All signed subpatterns of invasion-ratios.tsv line 59 (template 518). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template518
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42a1f8c74 0x20038c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42a1f8c74 0x20038c30
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f8c74-20038c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f8c74-20038c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42a1f8c74-20038c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42a1f8c74 0x20038c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template518

/-! All signed subpatterns of invasion-cover.tsv line 164 (template 211). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template211
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6a10aaf30 0x20000b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6a10aaf30 0x20000b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a10aaf30-20000b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a10aaf30-20000b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a10aaf30-20000b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6a10aaf30 0x20000b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template211

/-! All signed subpatterns of invasion-cover.tsv line 344 (template 391). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template391
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44c890f38 0x810e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44c890f38 0x810e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/44c890f38-810e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44c890f38-810e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44c890f38-810e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44c890f38 0x810e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template391
