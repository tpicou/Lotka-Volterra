import Lean

open Lean

def countArgs : Expr → Nat
  | .forallE _ _ b _ => 1 + countArgs b
  | _ => 0

def wrapArg (depth : Nat) (ty : Expr) (body : Expr) : Expr :=
  match depth, ty with
  | d+1, .forallE n a b bi => mkLambda n bi a (wrapArg d b body)
  | _, _ => body

def previousStatement (env : Environment) (a b : ConstantInfo) : Bool := Id.run do
  let d := countArgs a.type
  let omitted := d - countArgs b.type
  if omitted < 1 || omitted > 2 then return false
  for skip in [:d] do
    let mut proof := mkConst a.name (a.levelParams.map mkLevelParam)
    for i in [:d] do
      if i < skip || i ≥ skip + omitted then
        proof := mkApp proof (mkBVar (d-i-1))
    let term := wrapArg d a.type proof
    if let .ok inferred := Kernel.check env {} term then
      if Kernel.isDefEqGuarded env {} inferred a.type then return true
  return false

def project (env : Environment) (n : Name) : Bool := Id.run do
  if isPrivateName n || n.isInternal then return false
  let some i := env.getModuleIdxFor? n | return false
  let some m := env.header.modules[i]? | return false
  return (`Maths).isPrefixOf m.module || m.module == `ReadFive || m.module == `ReadFour

def main (args : List String) : IO Unit := do
  let [root, prev, prevReader, new, newReader] := args | throw (IO.userError "missing path")
  let path ← searchPathRef.get
  let load (lib reader : String) : IO Environment := do
    searchPathRef.set (System.FilePath.mk reader :: System.FilePath.mk lib :: path)
    importModules #[{ module := root.toName }] {}
  let before ← load prev prevReader
  let after ← load new newReader
  let mut exactT := 0
  let mut defeqT := 0
  let mut compat := 0
  let mut defs := 0
  let mut failures := 0
  for (n,a) in before.constants.toList do
    unless project before n do continue
    let some b := after.find? n | throw (IO.userError s!"missing {n}")
    if a.type == b.type then exactT := exactT+1
    else if Kernel.isDefEqGuarded after {} a.type b.type then defeqT := defeqT+1
    else if a.isTheorem && b.isTheorem && previousStatement after a b then
      compat := compat+1
      IO.println s!"Old statement proved: {n}"
    else
      IO.println s!"UNMATCHED {n}"
      failures := failures+1
    if let .defnInfo da := a then
      let .defnInfo db := b | throw (IO.userError s!"not a definition {n}")
      if da.value == db.value || Kernel.isDefEqGuarded after {} da.value db.value then
        defs := defs+1
      else
        IO.println s!"DEFINITION {n}"
        failures := failures+1
  for (n,_) in after.constants.toList do
    if project after n && (before.find? n).isNone then
      throw (IO.userError s!"added {n}")
  IO.println s!"{root} types identical {exactT} definitionally equal {defeqT} old statements recovered {compat} definitions matched {defs} failures {failures}"
  if failures != 0 then throw (IO.userError "comparison failed")
