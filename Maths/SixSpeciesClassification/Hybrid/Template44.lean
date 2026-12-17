import Maths.SixSpeciesClassification.Hybrid.OptionalBlocked

/-! All signed subpatterns of invasion-hybrid.tsv line 46 (template 44). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template44
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.Optional

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c8d20f3e 0xc20820) = true := by
  decide +kernel

optional_blocked_refutation weak_refuted 0x7c8d20f3e 0xc20820
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8d20f3e-c20820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8d20f3e-c20820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8d20f3e-c20820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c8d20f3e 0xc20820)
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

end Maths.SixSpeciesClassification.Hybrid.Template44
