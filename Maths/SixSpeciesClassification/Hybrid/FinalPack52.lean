import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 189 (template 236). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template236
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4ec138c32 0x20038820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4ec138c32 0x20038820
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ec138c32-20038820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ec138c32-20038820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ec138c32-20038820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4ec138c32 0x20038820)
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

end Maths.SixSpeciesClassification.Hybrid.Template236

/-! All signed subpatterns of invasion-cover.tsv line 253 (template 300). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template300
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42f0b1b10 0x20030a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42f0b1b10 0x20030a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f0b1b10-20030a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f0b1b10-20030a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f0b1b10-20030a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42f0b1b10 0x20030a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template300

/-! All signed subpatterns of invasion-ratios.tsv line 124 (template 576). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template576
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xc8da0f60 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xc8da0f60 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8da0f60-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8da0f60-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c8da0f60-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xc8da0f60 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template576

/-! All signed subpatterns of invasion-cover.tsv line 306 (template 353). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template353
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5a192ac30 0x20028830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5a192ac30 0x20028830
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a192ac30-20028830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a192ac30-20028830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a192ac30-20028830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5a192ac30 0x20028830)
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

end Maths.SixSpeciesClassification.Hybrid.Template353
