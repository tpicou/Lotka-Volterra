import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 119 (template 166). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template166
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1484baf60 0x420f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1484baf60 0x420f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/1484baf60-420f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1484baf60-420f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1484baf60-420f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1484baf60 0x420f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template166

/-! All signed subpatterns of invasion-ratios.tsv line 381 (template 713). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template713
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xc8cb8f22 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xc8cb8f22 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8cb8f22-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8cb8f22-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8cb8f22-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xc8cb8f22 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template713

/-! All signed subpatterns of invasion-cover.tsv line 345 (template 392). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template392
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x24c4a8f28 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x24c4a8f28 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/24c4a8f28-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/24c4a8f28-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/24c4a8f28-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x24c4a8f28 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template392

/-! All signed subpatterns of invasion-cover.tsv line 235 (template 282). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template282
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x148ca2f60 0x420f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x148ca2f60 0x420f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/148ca2f60-420f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/148ca2f60-420f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/148ca2f60-420f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x148ca2f60 0x420f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template282

/-! All signed subpatterns of invasion-cover.tsv line 157 (template 204). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template204
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4238aaf12 0x20000f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4238aaf12 0x20000f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aaf12-20000f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aaf12-20000f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4238aaf12-20000f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4238aaf12 0x20000f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template204

/-! All signed subpatterns of invasion-cover.tsv line 226 (template 273). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template273
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2844f8d50 0x38800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2844f8d50 0x38800
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844f8d50-38800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844f8d50-38800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844f8d50-38800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2844f8d50 0x38800)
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

end Maths.SixSpeciesClassification.Hybrid.Template273
