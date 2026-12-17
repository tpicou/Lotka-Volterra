import Maths.SixSpeciesClassification.Hybrid.AdaptiveSplit
import Maths.SixSpeciesClassification.Hybrid.AdaptiveWeak2
import Maths.SixSpeciesClassification.Hybrid.AdaptiveWeak4

/-! Attach the two optional refutations to the exact twenty-key list. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
open Maths.Counterexample
open CondensedFacetTransport (Realizes)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem adaptive_checked :
    AdaptiveWeak2.keys ++ AdaptiveWeak4.keys = adaptiveRows ∧
    adaptiveRows.length = 20 ∧ adaptiveRows.Nodup := by
  decide +kernel

theorem adaptive_resolved : Resolves adaptiveRows := by
  rw [← adaptive_checked.1]
  exact join AdaptiveWeak2.resolved AdaptiveWeak4.resolved

theorem adaptive_end_to_end (B : Interaction)
    (member : ∃ k ∈ adaptiveRows, ∃ σ, Realizes k.1 k.2 (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ B).mp (adaptive_resolved k hk _ signs)

theorem outside_iff_determinants_and_portfolio :
    (∀ k ∈ outsideAfterForest, Points.PermanentKey k) ↔
      Resolves determinantRows ∧ Resolves portfolioRows :=
  outside_iff_packets.trans
    ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,adaptive_resolved,h.2⟩⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``adaptive_checked, ``adaptive_resolved, ``adaptive_end_to_end,
      ``outside_iff_determinants_and_portfolio] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Extra
