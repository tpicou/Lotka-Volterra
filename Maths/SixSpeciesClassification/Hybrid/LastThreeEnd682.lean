import Maths.SixSpeciesClassification.Hybrid.LastThreeTests682
import Maths.SixSpeciesClassification.Hybrid.LastThreeArith682

/-! Close both dynamical alternatives for point 682 and transport the
result to every signed subpattern, in every species labeling. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace682
open Maths.Counterexample
open CondensedFacetTransport (signed Realizes)
open MinorDictionary682 (key)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem cycles : GraphDecision.cycleAccepts (signed key.1 key.2) = true := by
  decide +kernel

theorem excludes : WallInput.Required key :=
  required_of_arithmetic arithmetic_sound

theorem end_to_end (A : Interaction)
    (member : ∃ a n, Optional.Subpattern a n key.1 key.2 ∧
      ∃ σ, Realizes a n (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨a,n,sub,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp
    (WallInput.of_subpattern (k := key) sub cycles excludes _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``excludes, ``end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace682
