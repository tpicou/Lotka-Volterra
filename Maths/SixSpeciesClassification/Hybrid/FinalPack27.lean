import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 65 (template 112). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template112
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xe2cbaf22 0xf20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xe2cbaf22 0xf20
  (include_str "../../../research/six-species-classification/optional-weak/final65/e2cbaf22-f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/e2cbaf22-f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/e2cbaf22-f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xe2cbaf22 0xf20)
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

end Maths.SixSpeciesClassification.Hybrid.Template112

/-! All signed subpatterns of invasion-cover.tsv line 107 (template 154). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template154
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56ac30e34 0x20c20c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56ac30e34 0x20c20c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac30e34-20c20c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac30e34-20c20c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac30e34-20c20c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56ac30e34 0x20c20c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template154

/-! All signed subpatterns of invasion-cover.tsv line 106 (template 153). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template153
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x76a420d3c 0x28020c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x76a420d3c 0x28020c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/76a420d3c-28020c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/76a420d3c-28020c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/76a420d3c-28020c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x76a420d3c 0x28020c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template153

/-! All signed subpatterns of invasion-cover.tsv line 151 (template 198). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template198
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50ec6a238 0xc20038) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50ec6a238 0xc20038
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ec6a238-c20038-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ec6a238-c20038-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50ec6a238-c20038-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50ec6a238 0xc20038)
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

end Maths.SixSpeciesClassification.Hybrid.Template198

/-! All signed subpatterns of invasion-ratios.tsv line 110 (template 563). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template563
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c4812f60 0x200010f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c4812f60 0x200010f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c4812f60-200010f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c4812f60-200010f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c4812f60-200010f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c4812f60 0x200010f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template563

/-! All signed subpatterns of invasion-cover.tsv line 191 (template 238). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template238
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46a0aaf30 0x20000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46a0aaf30 0x20000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46a0aaf30-20000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46a0aaf30-20000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46a0aaf30-20000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46a0aaf30 0x20000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template238
