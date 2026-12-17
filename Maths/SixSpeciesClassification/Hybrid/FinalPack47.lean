import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 25 (template 490). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template490
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x424d3b07e 0x2003803e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x424d3b07e 0x2003803e
  (include_str "../../../research/six-species-classification/optional-weak/final65/424d3b07e-2003803e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/424d3b07e-2003803e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/424d3b07e-2003803e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x424d3b07e 0x2003803e)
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

end Maths.SixSpeciesClassification.Hybrid.Template490

/-! All signed subpatterns of invasion-ratios.tsv line 390 (template 721). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template721
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e8c28b2e 0xc20820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e8c28b2e 0xc20820
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e8c28b2e-c20820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e8c28b2e-c20820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e8c28b2e-c20820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e8c28b2e 0xc20820)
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

end Maths.SixSpeciesClassification.Hybrid.Template721

/-! All signed subpatterns of invasion-ratios.tsv line 123 (template 575). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template575
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5e04a0f64 0x400020e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5e04a0f64 0x400020e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e04a0f64-400020e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e04a0f64-400020e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e04a0f64-400020e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5e04a0f64 0x400020e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template575

/-! All signed subpatterns of invasion-cover.tsv line 185 (template 232). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template232
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1c8d3a826 0x438820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1c8d3a826 0x438820
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d3a826-438820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d3a826-438820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d3a826-438820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1c8d3a826 0x438820)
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

end Maths.SixSpeciesClassification.Hybrid.Template232

/-! All signed subpatterns of invasion-ratios.tsv line 388 (template 719). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template719
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5e0538926 0x400038820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5e0538926 0x400038820
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e0538926-400038820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e0538926-400038820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5e0538926-400038820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5e0538926 0x400038820)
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

end Maths.SixSpeciesClassification.Hybrid.Template719
