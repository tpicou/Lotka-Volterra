import Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1844 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1844
open TraceBlocks

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command Meta in
run_cmd do
  let cnf := include_str "../../../research/six-species-classification/multi/1844.cnf"
  let trace := include_str "../../../research/six-species-classification/multi/1844.lrat"
  let ns ← getCurrNamespace
  liftTermElabM do
    let (_,ctx,_,proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf trace (ns ++ `core)
    addDecl <| Declaration.defnDecl {
      name := ns ++ `input, levelParams := [], type := mkConst ``Sat.Fmla
      value := ctx, hints := ReducibilityHints.regular 1, safety := DefinitionSafety.safe }
    addDecl <| Declaration.thmDecl {
      name := ns ++ `refutation, levelParams := [],
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst (ns ++ `input)) (mkConst ``Sat.Clause.nil)
      value := proof }

noncomputable def raw : Clauses := decode input

theorem impossible (v : Nat → Prop) : ¬ All v raw :=
  fun sat => refutation (AveragedFamilyClauses.valuation v) (TraceBlocks.satisfy sat)

open Lean Elab Command in
run_cmd do
  for decl in #[``refutation,``impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1844
