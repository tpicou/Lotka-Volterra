import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 330 (template 682). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template682
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42ddb0f3c 0x20c30e30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42ddb0f3c 0x20c30e30
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42ddb0f3c-20c30e30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42ddb0f3c-20c30e30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42ddb0f3c-20c30e30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42ddb0f3c 0x20c30e30)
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

end Maths.SixSpeciesClassification.Hybrid.Template682

/-! All signed subpatterns of invasion-ratios.tsv line 131 (template 582). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template582
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x202d92f7e 0x800f3e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x202d92f7e 0x800f3e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/202d92f7e-800f3e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/202d92f7e-800f3e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/202d92f7e-800f3e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x202d92f7e 0x800f3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template582

/-! All signed subpatterns of invasion-ratios.tsv line 267 (template 654). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template654
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228d7af3c 0xc38f38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228d7af3c 0xc38f38
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d7af3c-c38f38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d7af3c-c38f38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d7af3c-c38f38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228d7af3c 0xc38f38)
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

end Maths.SixSpeciesClassification.Hybrid.Template654

/-! All signed subpatterns of invasion-cover.tsv line 29 (template 76). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template76
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x682cf2d3a 0x800d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x682cf2d3a 0x800d28
  (include_str "../../../research/six-species-classification/optional-weak/proofs/682cf2d3a-800d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/682cf2d3a-800d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/682cf2d3a-800d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x682cf2d3a 0x800d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template76

/-! All signed subpatterns of invasion-hybrid.tsv line 25 (template 23). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template23
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x784df283e 0x830828) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x784df283e 0x830828
  (include_str "../../../research/six-species-classification/optional-weak/proofs/784df283e-830828-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/784df283e-830828-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/784df283e-830828-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x784df283e 0x830828)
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

end Maths.SixSpeciesClassification.Hybrid.Template23
