import Maths.SixSpeciesClassification.Hybrid.Optional

/-! All signed subpatterns of invasion-ratios.tsv line 133 (template 584). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template584
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.Optional

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x422cbaf7e 0x20000f3e) = true := by
  decide +kernel

optional_cycle_refutation weak_refuted 0x422cbaf7e 0x20000f3e
  (include_str "../../../research/six-species-classification/optional-compact/584/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-compact/584/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-compact/584/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x422cbaf7e 0x20000f3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template584
