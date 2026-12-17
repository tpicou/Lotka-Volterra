import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost37
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5479a8c04 0x920c00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5479a8c04 0x920c00
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5479a8c04-920c00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5479a8c04-920c00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5479a8c04-920c00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5479a8c04 0x920c00)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost37

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost39
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x74a530630 0x740410400) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x74a530630 0x740410400
  (include_str "../../../research/six-species-classification/optional-weak/proofs/74a530630-740410400-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/74a530630-740410400-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/74a530630-740410400-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x74a530630 0x740410400)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost39

namespace Maths.SixSpeciesClassification.Hybrid.ExtraHost47
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x363c78c20 0x240038400) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x363c78c20 0x240038400
  (include_str "../../../research/six-species-classification/optional-weak/proofs/363c78c20-240038400-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/363c78c20-240038400-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/363c78c20-240038400-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x363c78c20 0x240038400)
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

end Maths.SixSpeciesClassification.Hybrid.ExtraHost47
