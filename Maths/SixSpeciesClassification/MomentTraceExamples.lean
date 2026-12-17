import Maths.SixSpeciesClassification.MomentTrace00
import Maths.SixSpeciesClassification.MomentTrace03

/-! One case resolved by direct sign propagation and one using
anchor-dependent second laws. These are finite family exclusions. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning

theorem examples :
    Batch0.exclusions.length = 63 ∧ Batch0.remaining = [[]] ∧
    Batch3.exclusions.length = 83 ∧ Batch3.remaining.length = 3 := by decide +kernel

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``lawAt_balanced, ``initial_sound, ``tilt_balanced, ``refutes_sound,
      ``blocked_sound, ``listed_sound, ``Batch0.excludes, ``Batch3.excludes, ``examples] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
