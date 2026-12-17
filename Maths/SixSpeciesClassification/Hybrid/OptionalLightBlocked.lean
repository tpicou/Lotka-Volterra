import Maths.SixSpeciesClassification.Hybrid.OptionalLight

/- The replay uses the existing Mathlib LRAT parser, clause builder and
per-inference proof constructor. Following Mario Carneiro's FromLRAT.lean
(Apache 2.0), clauses are proved relative to a single named formula.
Here a balanced conjunction is declared after each block and its projections
replace the full proof terms in the clause table. The semantic leaf checks
below follow ProfileAUVWCheckedCNF.buildRefutation. -/
namespace Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The same formula must be derived from the semantic clause witnesses
and derive the empty clause by the blocked replay. -/
theorem checked_refutation (A N : Nat) (f : Sat.Fmla) (conflict : f.proof Sat.Clause.nil)
    (witnesses : OptionalLight.Sound A N f) : OptionalLight.Refuted A N :=
  OptionalLight.refute A N f conflict witnesses

open Lean Elab Meta
open Std.Internal

private abbrev Table := Std.HashMap Nat Mathlib.Tactic.Sat.Clause

/-- Collect derivations of the actual clauses in [lo, hi). -/
private def pack (ctx : Expr) (db : Table) (lo hi fuel : Nat) : MetaM (Expr × Expr) := do
  let fuel+1 := fuel | throwError "empty or excessively deep proof block"
  unless lo < hi do throwError "empty block"
  if lo+1 == hi then
    let some row := db[lo]? | throwError "missing clause {lo}"
    return (mkApp2 (mkConst ``Sat.Fmla.proof) ctx row.expr, row.proof)
  let mid := lo + (hi-lo)/2
  let (a,x) ← pack ctx db lo mid fuel
  let (b,y) ← pack ctx db mid hi fuel
  return (mkApp2 (mkConst ``And) a b, mkApp4 (mkConst ``And.intro) a b x y)

/-- Replace a clause proof only by a projection of the proved conjunction. -/
private def project (db : Table) (pr : Expr) (lo hi fuel : Nat) : MetaM Table := do
  let fuel+1 := fuel | throwError "excessively deep projection"
  if lo+1 == hi then
    let some row := db[lo]? | throwError "missing clause {lo}"
    return db.insert lo {row with proof := pr}
  let mid := lo + (hi-lo)/2
  let left ← project db (mkProj ``And 0 pr) lo mid fuel
  project left (mkProj ``And 1 pr) mid hi fuel

private def sealBlock (name : Name) (ctx : Expr) (db : Table) (lo hi : Nat) : MetaM Table := do
  let fuel := (hi-lo).log2 + 2
  let (type,value) ← pack ctx db lo hi fuel
  let aux := name ++ Name.mkSimple s!"rup_{lo}_{hi}"
  addDecl <| Declaration.thmDecl { name := aux, levelParams := [], type, value }
  project db (mkConst aux) lo hi fuel

/-- The trimmed inputs have consecutive positive IDs, no deletions, only RUP
hints, and exactly one empty clause at the end. -/
private def replay (name : Name) (input hints : String) (witnesses : Nat) :
    MetaM (Expr × Expr × Expr) := do
  let Parsec.ParseResult.success rest (vars,arr) :=
      Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,input.startPos⟩
    | throwError "parse CNF failed"
  unless rest.2.IsAtEnd do throwError "trailing CNF data"
  unless !arr.isEmpty && arr.size == witnesses do throwError "wrong witness count"
  for row in arr do
    unless !row.isEmpty && row.all (fun z => decide (1 ≤ z.natAbs ∧ z.natAbs ≤ vars)) do
      throwError "invalid input clause"
  let tree := Mathlib.Tactic.Sat.buildConj arr 0 arr.size
  let ctxName ← mkAuxDeclName (name ++ `ctx)
  addDecl <| Declaration.defnDecl {
    name := ctxName
    levelParams := []
    type := mkConst ``Sat.Fmla
    value := tree
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe
  }
  let ctx := mkConst ctxName
  let self := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
  let base := (Mathlib.Tactic.Sat.buildClauses arr ctx 0 arr.size tree self default).2
  let mut db ← sealBlock name ctx base 1 (arr.size+1)
  let Parsec.ParseResult.success rest steps :=
      Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_,hints.startPos⟩
    | throwError "parse LRAT failed"
  unless rest.2.IsAtEnd do throwError "trailing LRAT data"
  if steps.isEmpty then throwError "no LRAT steps"
  let last := arr.size+steps.size
  let mut nextId := arr.size+1
  let mut lo := nextId
  let mut score := 0
  let mut used : Std.HashSet Nat := {}
  for step in steps do
    match step with
    | .del _ => throwError "deletion in trimmed trace"
    | .add i ns pf =>
      unless i == nextId && ns.isEmpty == (i == last) && !pf.isEmpty do
        throwError "unexpected step {i}"
      unless ns.all (fun z => decide (1 ≤ z.natAbs ∧ z.natAbs ≤ vars)) do
        throwError "invalid literal at step {i}"
      for h in pf do
        unless 0 < h ∧ h.toNat < i do throwError "invalid reference at step {i}"
        used := used.insert h.toNat
      let e := Mathlib.Tactic.Sat.buildClause ns
      let proof ← match Mathlib.Tactic.Sat.buildProofStep db ns pf ctx e with
        | .ok pr => pure pr
        | .error msg => throwError "RUP step {i}: {msg}"
      db := db.insert i { lits := ns, expr := e, proof }
      nextId := i+1
      score := score+pf.size
      if score ≥ 4096 ∨ nextId-lo ≥ 512 ∨ i = last then
        db ← sealBlock name ctx db lo nextId
        lo := nextId
        score := 0
  unless used.size == last-1 do throwError "unused input or inference"
  let some result := db[last]? | throwError "missing conclusion"
  unless result.lits.isEmpty do throwError "expected final conflict"
  let declName ← mkAuxDeclName (name ++ `proof)
  addDecl <| Declaration.thmDecl {
    name := declName, levelParams := [],
    type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx (mkConst ``Sat.Clause.nil)
    value := result.proof }
  return (ctx,tree,mkConst declName)

private def readInput (stx : TSyntax `term) : Term.TermElabM String := do
  let e ← Term.elabTermEnsuringType stx (mkConst ``String)
  let .lit (.strVal s) := e.consumeMData | throwError "literal input required"
  return s

private def build (name : Name) (A N : Nat) (cnf trace origins : TSyntax `term) :
    Term.TermElabM Unit := do
  let specialize (c : Name) := mkApp2 (mkConst c) (mkNatLit A) (mkNatLit N)
  let leafProof := specialize ``OptionalLight.leaf
  let andProof := specialize ``OptionalLight.conjunction
  let predicate := specialize ``OptionalLight.Sound
  let contradictionProof := specialize ``checked_refutation
  let decoder := ``AveragedFamilyClauses.decodeCheck
  let input ← readInput cnf
  let hints ← readInput trace
  let source ← readInput origins
  let codes ← (source.splitOn "\n").filterMapM (fun line => do
    if line.trimAscii.isEmpty then return none
    match line.trimAscii.toString.toNat? with
    | some code => return some code
    | none => throwError "invalid clause witness {line}")
  let codes := codes.toArray
  let (ctx, tree, proof) ← replay name input hints codes.size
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

open Lean Elab Command in
elab "optional_light_blocked_refutation " n:ident arcs:num neg:num cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM <| build name arcs.getNat neg.getNat cnf trace origins

open Lean Elab Command in
run_cmd do
  for decl in #[``checked_refutation] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked
