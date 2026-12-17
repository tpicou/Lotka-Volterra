import Maths.SixSpeciesClassification.Hybrid.Trace2028Cramer
import Maths.SixSpeciesClassification.Hybrid.Trace2028Extra

/-! Bind the ordinary weak prefix and the three additional rule families
to the exact input of point 2028. Every selected gain is strict. The
incoming-edge rules use the reverse direction of the ordinary successor
clause. Each of the three small lists of faces covers all six species. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace2028
open Maths.Counterexample TraceBlocks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/- Suggested original rule numbers. The kernel checks the association
with the first 5,278 input rows and the permitted rule families below. -/
open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/determinant2028/weak2028.origins"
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

theorem graph_checked : Trace414.matchesRows witnesses (weak.take 5278) = true := by
  decide +kernel

theorem extra_checked : matchExtra (weak.drop 5278) extra = true := by decide +kernel

theorem weak_sound {base : Nat → Prop} (g : GraphRules base) : All base weak :=
  TraceBlocks.join 5278 (Trace414.graph_block g.1 witnesses _ graph_checked)
    (checked_sound extra_checked (extra_sound g))

theorem exclude_rules {base : Nat → Prop} {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits MinorDictionary2028.key B)
    (low : Low base B r) (active : WallClauses.Active base B r)
    (g : GraphRules base)
    (rest : All (MinorProducts2028.truth base B r) ProductTrace2028.leftover) : False :=
  exclude_cramer diag fit low active (weak_sound g) rest

open Lean Elab Command in
run_cmd do
  for decl in #[``graph_checked,``extra_checked,``weak_sound,``exclude_rules] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace2028
