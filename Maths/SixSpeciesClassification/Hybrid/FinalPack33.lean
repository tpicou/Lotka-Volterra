import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 384 (template 715). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template715
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7e0138b2e 0x400038820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7e0138b2e 0x400038820
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e0138b2e-400038820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e0138b2e-400038820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7e0138b2e-400038820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7e0138b2e 0x400038820)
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

end Maths.SixSpeciesClassification.Hybrid.Template715

/-! All signed subpatterns of invasion-cover.tsv line 104 (template 151). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template151
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x566928d34 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x566928d34 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/566928d34-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/566928d34-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/566928d34-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x566928d34 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template151

/-! All signed subpatterns of invasion-cover.tsv line 142 (template 189). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template189
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4acd4883a 0x20d00838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4acd4883a 0x20d00838
  (include_str "../../../research/six-species-classification/optional-weak/final65/4acd4883a-20d00838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4acd4883a-20d00838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4acd4883a-20d00838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4acd4883a 0x20d00838)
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

end Maths.SixSpeciesClassification.Hybrid.Template189

/-! All signed subpatterns of invasion-cover.tsv line 239 (template 286). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template286
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46e0b0e60 0x24000e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46e0b0e60 0x24000e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b0e60-24000e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b0e60-24000e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b0e60-24000e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46e0b0e60 0x24000e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template286
