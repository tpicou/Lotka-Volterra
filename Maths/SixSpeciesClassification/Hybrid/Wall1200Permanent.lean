import Maths.SixSpeciesClassification.Hybrid.WallDet48Keys
import Maths.SixSpeciesClassification.Hybrid.Trace1200Conclusion

/-! Qualitative permanence of point 1200 and each of its assigned keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1200
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open WallDet48Keys (keys1200 mask1200 includes1200 assignments1200 cycles1200)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mask_eq : MinorDictionary1200.key = mask1200 := by decide +kernel

theorem excludes : WallOptional.Excludes mask1200 := by
  rw [← mask_eq]
  exact Trace1200.excludes

theorem resolved : Coverage.Extra.Resolves keys1200 :=
  WallDet48Keys.resolveRows (k := mask1200) (rows := WallDet48Keys.rows1200)
    assignments1200 cycles1200 excludes

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 1200) := by
  rw [includes1200.2]
  exact resolved mask1200 includes1200.1

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys1200, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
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

end Maths.SixSpeciesClassification.Hybrid.Wall1200
