import Maths.SixSpeciesClassification.Hybrid.WallTrioKeys
import Maths.SixSpeciesClassification.Hybrid.Trace1620Conclusion

/-! Qualitative permanence of point 1620 and each of its assigned keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1620
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open WallTrioKeys (keys1620 mask1620 includes1620 assignments1620 cycles1620)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mask_eq : MinorDictionary1620.key = mask1620 := by decide +kernel

theorem excludes : WallOptional.Excludes mask1620 := by
  rw [← mask_eq]
  exact Trace1620.excludes

theorem resolved : Coverage.Extra.Resolves keys1620 :=
  WallTrioKeys.resolveRows (k := mask1620) (rows := WallTrioKeys.rows1620)
    assignments1620 cycles1620 excludes

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 1620) := by
  rw [includes1620.2]
  exact resolved mask1620 includes1620.1

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys1620, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``mask_eq, ``excludes, ``resolved, ``permanent_point,
      ``end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall1620
