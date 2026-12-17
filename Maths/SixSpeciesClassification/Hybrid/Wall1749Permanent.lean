import Maths.SixSpeciesClassification.Hybrid.WallTrioKeys
import Maths.SixSpeciesClassification.Hybrid.Trace1749Conclusion

/-! Qualitative permanence of point 1749 and each of its assigned keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1749
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open WallTrioKeys (keys1749 mask1749 includes1749 assignments1749 cycles1749)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mask_eq : MinorDictionary1749.key = mask1749 := by decide +kernel

theorem excludes : WallOptional.Excludes mask1749 := by
  rw [← mask_eq]
  exact Trace1749.excludes

theorem resolved : Coverage.Extra.Resolves keys1749 :=
  WallTrioKeys.resolveRows (k := mask1749) (rows := WallTrioKeys.rows1749)
    assignments1749 cycles1749 excludes

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 1749) := by
  rw [includes1749.2]
  exact resolved mask1749 includes1749.1

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys1749, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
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

end Maths.SixSpeciesClassification.Hybrid.Wall1749
