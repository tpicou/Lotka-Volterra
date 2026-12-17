import Maths.SixSpeciesClassification.Hybrid.Trace1347Cramer

/-! Bind the retained weak-graph block to ten families of rules.
Only the forward successor is permitted. The polarity of each literal and
both directions of membership are checked even for permuted inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace1347
open Maths.Counterexample TraceBlocks
open ProfileAUVWClauses (Rule clause)
open AveragedFamilyClauses (Literal holds)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- The ten rule families and their semantics are common to both templates. -/
abbrev GraphRules := Trace414.GraphRules

/- The input supplies suggestions only. Both the association with the
raw clauses and the whitelist above are checked by the following theorem. -/
open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/determinant1347/weak1347.origins"
  let ty := mkConst ``Nat
  let listTy := mkApp (mkConst ``List [.zero]) ty
  let cons := fun (t x xs : Expr) => mkApp3 (mkConst ``List.cons [.zero]) t x xs
  let nil := fun (t : Expr) => mkApp (mkConst ``List.nil [.zero]) t
  let mut pages := nil listTy
  let mut row := nil ty
  let mut count := 0
  for line in (data.splitOn "\n").reverse do
    let token := line.trimAscii.toString
    if token.isEmpty then continue
    let some n := token.toNat? | throwError "Invalid weak rule number"
    row := cons ty (mkNatLit n) row
    count := count + 1
    if count % 64 == 0 then
      pages := cons listTy row pages
      row := nil ty
  if count % 64 != 0 then pages := cons listTy row pages
  let ns ← getCurrNamespace
  liftTermElabM do
    addDecl <| Declaration.defnDecl {
      name := ns ++ `witnesses, levelParams := [], type := listTy,
      value := mkApp2 (mkConst ``List.flatten [.zero]) ty pages,
      hints := ReducibilityHints.regular 1, safety := DefinitionSafety.safe }

theorem graph_checked : Trace414.matchesRows witnesses weak = true := by decide +kernel

theorem exclude_rules {base : Nat → Prop} {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits MinorDictionary1347.key B)
    (low : Low base B r) (active : WallClauses.Active base B r)
    (g : GraphRules base)
    (rest : All (MinorProducts1347.truth base B r) ProductTrace1347.leftover) : False :=
  exclude_cramer diag fit low active (Trace414.graph_block g witnesses weak graph_checked) rest

open Lean Elab Command in
run_cmd do
  for decl in #[``graph_checked,``exclude_rules] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace1347
