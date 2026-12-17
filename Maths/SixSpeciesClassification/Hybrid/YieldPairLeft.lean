import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 24 (template 71). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template71
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x201d51f7e 0x80003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x201d51f7e 0x80003e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/201d51f7e-80003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/201d51f7e-80003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/201d51f7e-80003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x201d51f7e 0x80003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template71

/-! All signed subpatterns of invasion-cover.tsv line 37 (template 84). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template84
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4c2cbaf32 0xf20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4c2cbaf32 0xf20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4c2cbaf32-f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4c2cbaf32-f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4c2cbaf32-f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4c2cbaf32 0xf20)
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

end Maths.SixSpeciesClassification.Hybrid.Template84

/-! All signed subpatterns of invasion-cover.tsv line 33 (template 80). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template80
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x429d3af38 0x20c38f30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x429d3af38 0x20c38f30
  (include_str "../../../research/six-species-classification/optional-weak/proofs/429d3af38-20c38f30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/429d3af38-20c38f30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/429d3af38-20c38f30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x429d3af38 0x20c38f30)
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

end Maths.SixSpeciesClassification.Hybrid.Template80
