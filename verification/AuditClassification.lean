import Maths.SixSpeciesClassification.Hybrid.FinalAssembly
import Lean.Util.CollectAxioms

open Lean Elab Command in
elab "#audit_maths" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut declarations : Nat := 0
  for (name, info) in env.constants.toList do
    let origin := env.getModuleIdxFor? name |>.bind (env.header.modules[·]?)
      |>.map (·.module.toString)
    let fromProjectModule := origin.any fun m =>
      m != "Maths.Audit" && (m == "Maths" || "Maths.".isPrefixOf m || "OAI.".isPrefixOf m)
    if fromProjectModule || "Maths.".isPrefixOf name.toString || "OAI.".isPrefixOf name.toString then
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      declarations := declarations + 1
      if info.isTheorem then
        logInfo m!"AUDIT {name}: {axioms}"
        count := count + 1
  if count == 0 then throwError "No project theorems were audited"
  logInfo m!"AUDIT PASSED: {declarations} declarations, including {count} theorem declarations; standard axioms only."

#audit_maths
