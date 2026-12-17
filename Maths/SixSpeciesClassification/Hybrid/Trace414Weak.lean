import Maths.SixSpeciesClassification.Hybrid.Trace414Cramer

/-! Bind the retained weak-graph block to ten families of rules.
Only the forward successor is permitted. The polarity of each literal and
both directions of membership are checked even for permuted inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace414
open Maths.Counterexample TraceBlocks
open ProfileAUVWClauses (Rule clause)
open AveragedFamilyClauses (Literal holds)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def permitted : Rule → Bool
  | .sign .. | .physicalPos .. | .physicalIff .. | .full | .invader ..
  | .activeNonempty | .activePhysical .. | .next _ true | .endpoint .. | .edgeSign .. => true
  | _ => false

/-- No permitted rule inspects the profile parameter. -/
def signedRule (r : Rule) : List Literal :=
  (clause .uvw .facet r).map fun l => (l.1.code,l.2)

def GraphRules (v : Nat → Prop) : Prop :=
  ∀ r, permitted r = true → ∃ l ∈ signedRule r, holds v l

def matchesRule (n : Nat) (c : List Literal) : Bool :=
  let r := ProfileAUVWCheckedCNF.ruleOfNat n
  let original := signedRule r
  permitted r && (original == c ||
    (original.all (fun l => c.contains l) && c.all (fun l => original.contains l)))

def matchesRows : List Nat → Clauses → Bool
  | [], [] => true
  | n :: ns, c :: cs => matchesRule n c && matchesRows ns cs
  | _, _ => false

theorem graph_block {v : Nat → Prop} (g : GraphRules v)
    (ns : List Nat) (cs : Clauses) (ok : matchesRows ns cs = true) : All v cs := by
  induction ns generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [All]
    | cons => contradiction
  | cons n ns ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [matchesRows,Bool.and_eq_true] at ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl | later
      · have h := ok.1
        simp only [matchesRule,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
        obtain ⟨l,hl,live⟩ := g _ h.1
        refine ⟨l,?_,live⟩
        rcases h.2 with eq | perm
        · exact eq ▸ hl
        · exact List.contains_iff_mem.mp (List.all_eq_true.mp perm.1 l hl)
      · exact ih cs ok.2 t later

/- The input supplies suggestions only. Both the association with the
raw clauses and the whitelist above are checked by the following theorem. -/
open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/determinant414/weak414.origins"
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

theorem graph_checked : matchesRows witnesses weak = true := by decide +kernel

theorem exclude_rules {base : Nat → Prop} {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits MinorDictionary414.key B)
    (low : Low base B r) (active : WallClauses.Active base B r)
    (g : GraphRules base)
    (rest : All (MinorProducts414.truth base B r) ProductTrace414.leftover) : False :=
  exclude_cramer diag fit low active (graph_block g witnesses weak graph_checked) rest

open Lean Elab Command in
run_cmd do
  for decl in #[``graph_block,``graph_checked,``exclude_rules] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace414
