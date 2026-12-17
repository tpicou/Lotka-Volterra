import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 26 (template 73). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template73
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428d41f7e 0x20c0003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428d41f7e 0x20c0003e
  (include_str "../../../research/six-species-classification/optional-weak/compact42/428d41f7e-20c0003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/428d41f7e-20c0003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/428d41f7e-20c0003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428d41f7e 0x20c0003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template73

/-! All signed subpatterns of invasion-cover.tsv line 28 (template 75). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template75
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428d82f7e 0x20c00f3e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428d82f7e 0x20c00f3e
  (include_str "../../../research/six-species-classification/optional-weak/compact42/428d82f7e-20c00f3e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/428d82f7e-20c00f3e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/428d82f7e-20c00f3e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428d82f7e 0x20c00f3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template75

/-! All signed subpatterns of invasion-cover.tsv line 20 (template 67). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template67
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x52dda0f3c 0x20c20e30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x52dda0f3c 0x20c20e30
  (include_str "../../../research/six-species-classification/optional-weak/compact42/52dda0f3c-20c20e30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/52dda0f3c-20c20e30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/52dda0f3c-20c20e30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x52dda0f3c 0x20c20e30)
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

end Maths.SixSpeciesClassification.Hybrid.Template67

/-! All signed subpatterns of invasion-cover.tsv line 22 (template 69). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template69
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x744db0f3c 0x830a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x744db0f3c 0x830a20
  (include_str "../../../research/six-species-classification/optional-weak/compact42/744db0f3c-830a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/744db0f3c-830a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/744db0f3c-830a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x744db0f3c 0x830a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template69

/-! All signed subpatterns of invasion-ratios.tsv line 89 (template 543). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template543
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xe2cbaf60 0xf20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xe2cbaf60 0xf20
  (include_str "../../../research/six-species-classification/optional-weak/compact42/e2cbaf60-f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/e2cbaf60-f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/e2cbaf60-f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xe2cbaf60 0xf20)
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

end Maths.SixSpeciesClassification.Hybrid.Template543

/-! All signed subpatterns of invasion-ratios.tsv line 127 (template 579). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template579
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e2828f6c 0x820c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e2828f6c 0x820c20
  (include_str "../../../research/six-species-classification/optional-weak/compact42/3e2828f6c-820c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/3e2828f6c-820c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/compact42/3e2828f6c-820c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e2828f6c 0x820c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template579
