import Maths.SixSpeciesClassification.ProfileAUVWClauses

/-! Decode individual input-clause witnesses, check that each permitted rule
implies its DIMACS clause, and replay the LRAT proof in the kernel. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF
open ProfileAUVWRealization ProfileAUVWClauses

def ruleOfNat (n : Nat) : Rule :=
  let arg := fun i : Nat => ((n/32) / 8192^i) % 8192
  let face := fun i => Fin.ofNat 64 (arg i)
  let sp := fun i => Fin.ofNat 6 (arg i)
  let bit := fun i => decide (arg i ≠ 0)
  match n % 32 with
  | 0 => .sign (face 0) (sp 1)
  | 1 => .physicalPos (face 0) (sp 1)
  | 2 => .physicalIff (face 0)
  | 3 => .full
  | 4 => .face13
  | 5 => .invader (face 0) (face 1)
  | 6 => .equation (face 0) (if arg 1 < 384 then .single (Fin.ofNat 64 (arg 1/6))
        (Fin.ofNat 6 (arg 1)) else .diff (Fin.ofNat 6 (arg 1 - 384))) (bit 2) (arg 3)
  | 7 => .activeNonempty
  | 8 => .activePhysical (face 0)
  | 9 => .next (face 0) (bit 1)
  | 10 => .endpoint (face 0) (face 1) (bit 2)
  | 11 => .edgeSign (face 0) (face 1) (sp 2) (bit 3)
  | 12 => .choose
  | 13 => .chosenValid (face 0)
  | 14 => .lossWitness (face 0) (sp 1) (bit 2)
  | 15 => .compensation (face 0) (sp 1)
  | 16 => .omit
  | 17 => .facet (sp 0) (face 1)
  | 18 => .outerChoice
  | 19 => .outerPhysical (face 0)
  | 20 => .outerRow (face 0) (sp 1)
  | 21 => .outside (face 0) (face 1)
  | 22 => .badGain (face 0) (sp 1) (bit 2)
  | 23 => .badWeak (bit 0)
  | _ => .outsideRoot (arg 0)

open Lean Elab Meta in
/-- Bind an LRAT refutation to its rule witnesses. The supplied expressions
are the interpretation's leaf, conjunction, derivability and refutation
lemmas, already applied to the selected query. Every emitted declaration
is kernel checked, including the Boolean input-clause comparisons. -/
def buildRefutation (name : Name) (cnf trace origins : TSyntax `term)
    (leafProof andProof predicate contradictionProof : Expr) (decoder : Name := ``ruleOfNat) : Term.TermElabM Unit := do
  let input ← unsafe Term.evalTerm String (mkConst ``String) cnf
  let hints ← unsafe Term.evalTerm String (mkConst ``String) trace
  let source ← unsafe Term.evalTerm String (mkConst ``String) origins
  let codes ← (source.splitOn "\n").filterMapM (fun line => do
    if line.trimAscii.isEmpty then return none
    match line.trimAscii.toString.toNat? with
    | some code => return some code
    | none => throwError "invalid clause witness {line}")
  let codes := codes.toArray
  let (_, ctx, tree, proof) ← Mathlib.Tactic.Sat.fromLRATAux input hints name
  let rec bind (tree : Expr) (start stop fuel : Nat) : Term.TermElabM Expr := do
    let fuel+1 := fuel | throwError "formula is deeper than the witness tree"
    match tree.getAppFn.constName? with
    | some ``Sat.Fmla.one =>
      unless start+1 == stop do throwError "witness count mismatch"
      let some code := codes[start]? | throwError "missing witness"
      let rule := mkApp (mkConst decoder) (mkNatLit code)
      let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      return mkApp3 leafProof rule tree.appArg! yes
    | some ``Sat.Fmla.and =>
      let mid := start + (stop - start) / 2
      let left := tree.appFn!.appArg!
      let right := tree.appArg!
      let l ← bind left start mid fuel
      let r ← bind right mid stop fuel
      let result := mkApp4 andProof left right l r
      if stop-start ≥ 32 && stop-start < 64 then
        let aux := name ++ Name.mkSimple s!"clauses_{start}_{stop}"
        addDecl <| Declaration.thmDecl {
          name := aux, levelParams := [], type := mkApp predicate tree, value := result }
        return mkConst aux
      return result
    | _ => throwError "unexpected formula node"
  let bound ← bind tree 0 codes.size (codes.size.log2+2)
  let finalProof := mkApp3 contradictionProof ctx proof bound
  addDecl <| Declaration.thmDecl {
    name, levelParams := [], type := ← inferType finalProof, value := finalProof }

open Lean Elab Command Meta in
elab "uvw_refutation " n:ident pat:term:max kind:term:max cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let k ← Term.elabTermEnsuringType pat (mkConst ``Relative)
    let q ← Term.elabTermEnsuringType kind (mkConst ``Query)
    let k ← instantiateMVars k
    let q ← instantiateMVars q
    buildRefutation name cnf trace origins (mkApp2 (mkConst ``leaf) k q)
      (mkApp2 (mkConst ``conjunction) k q) (mkApp2 (mkConst ``Derivable) k q)
      (mkApp2 (mkConst ``refute) k q)

end Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF
