import Maths.SixSpeciesClassification.CatalogueHostFailure
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in #[``Maths.SixSpeciesClassification.obstruction_host_failure,
      ``Maths.SixSpeciesClassification.classification_of_cycle_necessity_and_sufficiency] do
    let axioms ← Lean.collectAxioms declaration
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {declaration}"
    logInfo m!"AUDIT {declaration}: {axioms}"
