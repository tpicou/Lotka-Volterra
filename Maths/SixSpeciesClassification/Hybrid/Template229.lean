import Maths.SixSpeciesClassification.Hybrid.Optional

/-! All signed subpatterns of invasion-cover.tsv line 182 (template 229). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template229
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.Optional

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x625cb0e30 0x24800a30) = true := by
  decide +kernel

optional_cycle_refutation weak_refuted 0x625cb0e30 0x24800a30
  (include_str "../../../research/six-species-classification/optional-compact/229/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-compact/229/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-compact/229/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x625cb0e30 0x24800a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template229
