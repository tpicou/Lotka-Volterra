import Maths.SixSpeciesClassification.AveragedFamilyClauses

/-! The optional point 414 refutation. The parser and proof generator are
mathlib's. The resulting proof has the type "these clauses imply the empty
clause". A separate module must exhibit the interpretation of these exact
inputs for a putative dynamical witness. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace414

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Command Meta in
run_cmd do
  let cnf := include_str "../../../research/six-species-classification/determinant414/opt_inc-core.cnf"
  let trace := include_str "../../../research/six-species-classification/determinant414/opt_inc-core.lrat"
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

theorem impossible (v : Sat.Valuation) : ¬ v.satisfies_fmla input :=
  fun sat => refutation v sat

open Lean Elab Command in
run_cmd do
  for decl in #[``refutation,``impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Trace414
