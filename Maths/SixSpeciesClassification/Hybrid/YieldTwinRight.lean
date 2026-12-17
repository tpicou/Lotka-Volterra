import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 93 (template 140). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template140
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a9c28b38 0xc20810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a9c28b38 0xc20810
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3a9c28b38-c20810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3a9c28b38-c20810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3a9c28b38-c20810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a9c28b38 0xc20810)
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

end Maths.SixSpeciesClassification.Hybrid.Template140

/-! All signed subpatterns of invasion-cover.tsv line 82 (template 129). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template129
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22f84253e 0x800538) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22f84253e 0x800538
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f84253e-800538-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f84253e-800538-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f84253e-800538-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22f84253e 0x800538)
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

end Maths.SixSpeciesClassification.Hybrid.Template129

/-! All signed subpatterns of invasion-ratios.tsv line 405 (template 732). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template732
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x66e402d38 0x28000d20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x66e402d38 0x28000d20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/66e402d38-28000d20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/66e402d38-28000d20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/66e402d38-28000d20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x66e402d38 0x28000d20)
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

end Maths.SixSpeciesClassification.Hybrid.Template732

/-! All signed subpatterns of invasion-ratios.tsv line 331 (template 683). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template683
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4259b8b14 0x20038210) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4259b8b14 0x20038210
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4259b8b14-20038210-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4259b8b14-20038210-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4259b8b14-20038210-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4259b8b14 0x20038210)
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

end Maths.SixSpeciesClassification.Hybrid.Template683
