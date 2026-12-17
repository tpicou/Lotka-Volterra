import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost25
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x747d22850 0x3822000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x747d22850 0x3822000
  (include_str "../../../research/six-species-classification/optional-weak/proofs/747d22850-3822000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/747d22850-3822000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/747d22850-3822000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x747d22850 0x3822000)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost25

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost28
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2e5c72620 0x240010600) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2e5c72620 0x240010600
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2e5c72620-240010600-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2e5c72620-240010600-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2e5c72620-240010600-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2e5c72620 0x240010600)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost28

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost32
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7ea0e8408 0x78a000008) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7ea0e8408 0x78a000008
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7ea0e8408-78a000008-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7ea0e8408-78a000008-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7ea0e8408-78a000008-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7ea0e8408 0x78a000008)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost32
