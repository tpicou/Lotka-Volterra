import DecisionCli
import Maths.SixSpeciesClassification.Hybrid.FinalAssembly

/-! Link the small decision program to the full six-species proof.
This import is needed only for proving the ecological specification. -/

namespace LVDecision
open Maths.Counterexample Maths.SixSpeciesClassification

theorem accepts_iff (B : GraphDecision.Input) (A : Interaction) (hn : ∀ i, A i i < 0)
    (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    GraphDecision.accepts B = true ↔ EcologicalPermanence A :=
  accepts_iff_of_classification Hybrid.Coverage.FinalAssembly.classification B A hn hs

theorem positive_iff {s : String} {B : GraphDecision.Input}
    (p : parse s = some B) (A : Interaction)
    (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    classify s = some true ↔ EcologicalPermanence A :=
  positive_of_classification Hybrid.Coverage.FinalAssembly.classification p A hs

theorem negative_iff {s : String} {B : GraphDecision.Input}
    (p : parse s = some B) (A : Interaction)
    (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    classify s = some false ↔ ¬EcologicalPermanence A :=
  negative_of_classification Hybrid.Coverage.FinalAssembly.classification p A hs

open Lean Elab Command in
run_cmd do
  for n in #[``accepts_iff, ``positive_iff, ``negative_iff] do
    let ax ← Lean.collectAxioms n
    unless ax.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axiom in {n}: {ax}"
    logInfo m!"AUDIT {n}: {ax}"

end LVDecision
