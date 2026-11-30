import Maths.SixSpeciesClassification.Averaged4eClauses

namespace Maths.SixSpeciesClassification.Averaged4eCheckedCNF
open ProfileAUVWClauses (Query)
open ProfileAUVWCheckedCNF (buildRefutation)
open Lean Elab Command Meta in
elab "averaged_refutation " n:ident kind:term:max cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let q ← Term.elabTermEnsuringType kind (mkConst ``Query)
    let q ← instantiateMVars q
    buildRefutation name cnf trace origins (mkApp (mkConst ``Averaged4eClauses.leaf) q)
      (mkApp (mkConst ``Averaged4eClauses.conjunction) q) (mkApp (mkConst ``Averaged4eClauses.Sound) q)
      (mkApp (mkConst ``Averaged4eClauses.refute) q)

end Maths.SixSpeciesClassification.Averaged4eCheckedCNF
