import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost66
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5cdca8404 0x8028000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5cdca8404 0x8028000
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5cdca8404-8028000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5cdca8404-8028000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5cdca8404-8028000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5cdca8404 0x8028000)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost66

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost63
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3aa16860c 0x382008008) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3aa16860c 0x382008008
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3aa16860c-382008008-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3aa16860c-382008008-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3aa16860c-382008008-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3aa16860c 0x382008008)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost63

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost11
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x36c488e2c 0x400e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x36c488e2c 0x400e20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/36c488e2c-400e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/36c488e2c-400e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/36c488e2c-400e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x36c488e2c 0x400e20)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost11
