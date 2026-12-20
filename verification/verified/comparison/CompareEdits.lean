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

def sameKind (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _
  | .defnInfo _, .defnInfo _ | .opaqueInfo _, .opaqueInfo _
  | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _
  | .recInfo _, .recInfo _ | .quotInfo _, .quotInfo _ => true
  | _, _ => false

-- The environment records a single origin per name. Two modules can independently
-- emit the same equation theorem. Never substitute one module's copy for another.
def moduleIndex (root : String) (data : ModuleData) : IO (Std.HashMap Name ConstantInfo) := do
  let mut table : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if isPrivateName c.name || c.name.isInternal then continue
    if table.contains c.name then throw (IO.userError s!"duplicate {root}: {c.name}")
    table := table.insert c.name c
  return table

def checkOrigin (env : Environment) (idx : ModuleIdx) (root : String) (shared : NameSet)
    (a b : ConstantInfo) : IO Unit := do
  let n := a.name
  let some owner := env.getModuleIdxFor? n | throw (IO.userError s!"missing origin {root}: {n}")
  let some resolved := env.find? n | throw (IO.userError s!"lost {root}: {n}")
  unless sameKind b resolved && b.levelParams == resolved.levelParams &&
      b.type == resolved.type && b.value? true == resolved.value? true do
    throw (IO.userError s!"local and global declarations differ {root}: {n}")
  -- Check the first owner as well, so changing the order of imports cannot
  -- conceal a different proof in either of the two reference objects.
  if owner != idx || shared.contains n then
    let origin := env.header.modules[owner.toNat]!.module
    let some other := env.header.moduleData[owner.toNat]!.constants.find? (·.name == n)
      | throw (IO.userError s!"missing declaration in {origin}: {n}")
    let (.thmInfo oldThm, .thmInfo newThm, .thmInfo otherThm, .thmInfo resolvedThm) :=
      (a, b, other, resolved) | throw (IO.userError s!"unexpected shared non-theorem {root}: {n}")
    unless oldThm == newThm && newThm == otherThm && newThm == resolvedThm do
      throw (IO.userError s!"shared theorem differs {root}: {n}")
    if owner != idx then
      IO.println s!"Identical shared theorem {n} in {root} and {origin}"

def main (args : List String) : IO Unit := do
  let [base, file] := args | throw (IO.userError "missing directory or inventory")
  let paths ← IO.FS.lines file
  searchPathRef.set (System.FilePath.mk base :: (← searchPathRef.get))
  let mut roots : Array Import := #[]
  let mut rootNames : NameSet := {}
  for line in paths do
    let [n, _] := line.splitOn "\t" | throw (IO.userError "invalid row")
    if rootNames.contains n.toName then throw (IO.userError s!"duplicate module {n}")
    rootNames := rootNames.insert n.toName
    roots := roots.push {module := n.toName}
  if roots.isEmpty then throw (IO.userError "empty inventory")
  let after ← importModules roots {}
  let mut seen : NameSet := {}
  let mut shared : NameSet := {}
  for root in roots do
    let some idx := after.getModuleIdx? root.module | throw (IO.userError s!"missing {root.module}")
    for n in after.header.moduleData[idx.toNat]!.constNames do
      if seen.contains n then shared := shared.insert n
      seen := seen.insert n
  let mut exactT := 0
  let mut defeqT := 0
  let mut compat := 0
  let mut defs := 0
  let mut failures := 0
  for line in paths do
    let [root, prev] := line.splitOn "\t" | throw (IO.userError "invalid row")
    let (old, _) ← readModuleData prev
    let some idx := after.getModuleIdx? root.toName | throw (IO.userError s!"missing {root}")
    let new := after.header.moduleData[idx.toNat]!
    let beforeIndex ← moduleIndex root old
    let afterIndex ← moduleIndex root new
    let mut count := 0
    for a in old.constants do
      let n := a.name
      if isPrivateName n || n.isInternal then continue
      count := count+1
      let some b := afterIndex[n]? | throw (IO.userError s!"lost local declaration {root}: {n}")
      unless a.levelParams == b.levelParams && sameKind a b && a.isUnsafe == b.isUnsafe do
        throw (IO.userError s!"changed declaration {root}: {n}")
      checkOrigin after idx root shared a b
      if a.type == b.type then exactT := exactT+1
      else if Kernel.isDefEqGuarded after {} a.type b.type then
        defeqT := defeqT+1
        IO.println s!"Definitionally equal type: {n}"
      else if a.isTheorem && previousStatement after a b then
        compat := compat+1
        IO.println s!"Old statement proved: {n}"
      else
        IO.println s!"UNMATCHED {n}"
        failures := failures+1
      if let .defnInfo da := a then
        let .defnInfo db := b | throw (IO.userError s!"lost definition {n}")
        if da.value == db.value || Kernel.isDefEqGuarded after {} da.value db.value then
          defs := defs+1
        else
          IO.println s!"DEFINITION {n}"
          failures := failures+1
    unless count == beforeIndex.size && count == afterIndex.size do
      throw (IO.userError s!"declaration count changed {root}")
    IO.println s!"Checked {root} {count}"
  IO.println s!"Modules {roots.size} types identical {exactT} definitionally equal {defeqT} old statements recovered {compat} definitions matched {defs} failures {failures}"
  if failures != 0 then throw (IO.userError "comparison failed")
