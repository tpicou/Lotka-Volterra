import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 13 (template 60). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template60
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42cdf0f3e 0x20c30e38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42cdf0f3e 0x20c30e38
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42cdf0f3e-20c30e38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42cdf0f3e-20c30e38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42cdf0f3e-20c30e38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42cdf0f3e 0x20c30e38)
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

end Maths.SixSpeciesClassification.Hybrid.Template60

/-! All signed subpatterns of invasion-cover.tsv line 8 (template 55). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template55
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428dbbe3e 0x20c38e3c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428dbbe3e 0x20c38e3c
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428dbbe3e-20c38e3c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428dbbe3e-20c38e3c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428dbbe3e-20c38e3c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428dbbe3e 0x20c38e3c)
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

end Maths.SixSpeciesClassification.Hybrid.Template55

/-! All signed subpatterns of invasion-cover.tsv line 42 (template 89). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template89
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56cda0f34 0x20c20e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56cda0f34 0x20c20e20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/56cda0f34-20c20e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/56cda0f34-20c20e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/56cda0f34-20c20e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56cda0f34 0x20c20e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template89
