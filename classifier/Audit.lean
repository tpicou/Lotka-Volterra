import DecisionCli
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    let origin := env.getModuleIdxFor? n |>.bind (env.header.modules[·]?) |>.map (·.module)
    if origin == some `DecisionCli then
      let ax ← Lean.collectAxioms n
      unless ax.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
        throwError "Unexpected axiom in {n}: {ax}"
      count := count + 1
      logInfo m!"AUDIT {n}: {ax}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"CHECKED {count} declarations"
