import Lean
open Lean

def findThm (m : ModuleData) (n : String) : IO TheoremVal := do
  let some (.thmInfo v) := m.constants.find? (fun c => c.name.toString == n)
    | throw (IO.userError s!"missing theorem {n}")
  return v

def main (args : List String) : IO Unit := do
  let [oldFile, newFile] := args | throw (IO.userError "expected original and candidate")
  let (a, _) ← readModuleData oldFile
  let (b, _) ← readModuleData newFile
  let root := "Maths.SixSpeciesClassification.PerturbedBox.rate_eq"
  let prev ← findThm a root
  let curr ← findThm b root
  let old4 ← findThm a (root ++ "._simp_1_4")
  let old5 ← findThm a (root ++ "._simp_1_5")
  let new4 ← findThm b (root ++ "._simp_1_4")
  IO.println s!"module declarations before={a.constants.size} after={b.constants.size}"
  IO.println s!"rate_eq same type={prev.type == curr.type} same universes={prev.levelParams == curr.levelParams} same raw value={prev.value == curr.value}"
  IO.println s!"old4/new4 same type={old4.type == new4.type} same value={old4.value == new4.value}"
  IO.println s!"old5/new4 same type={old5.type == new4.type} same value={old5.value == new4.value} same universes={old5.levelParams == new4.levelParams}"
  IO.println s!"old4 constants {old4.value.getUsedConstants}"
  IO.println s!"old5 constants {old5.value.getUsedConstants}"
  IO.println s!"new4 constants {new4.value.getUsedConstants}"
  IO.println s!"old rate_eq uses old4={prev.value.getUsedConstants.contains old4.name}, old5={prev.value.getUsedConstants.contains old5.name}"
  IO.println s!"new rate_eq uses new4={curr.value.getUsedConstants.contains new4.name}"
  -- Compare a copy in memory. No declarations are installed or accepted here.
  let mapped := prev.value.replace fun e =>
    match e with
    | .const n us => if n == old5.name then some (.const new4.name us) else none
    | _ => none
  IO.println s!"rate_eq identical after comparing old5 with new4={mapped == curr.value}"
  for d in a.constants do
    if d.type.getUsedConstants.contains old4.name ||
        (d.value? true).any (fun v => v.getUsedConstants.contains old4.name) then
      IO.println s!"old4 referenced by {d.name}"
