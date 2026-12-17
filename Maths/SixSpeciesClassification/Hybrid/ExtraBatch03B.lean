import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost43
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x363991520 0x140900500) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x363991520 0x140900500
  (include_str "../../../research/six-species-classification/optional-weak/proofs/363991520-140900500-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/363991520-140900500-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/363991520-140900500-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x363991520 0x140900500)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost43

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost8
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a9530328 0x430000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a9530328 0x430000
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3a9530328-430000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3a9530328-430000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3a9530328-430000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a9530328 0x430000)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost8

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost5
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xcf9a1216 0x18a1000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xcf9a1216 0x18a1000
  (include_str "../../../research/six-species-classification/optional-weak/proofs/cf9a1216-18a1000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/cf9a1216-18a1000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/cf9a1216-18a1000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xcf9a1216 0x18a1000)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost5
