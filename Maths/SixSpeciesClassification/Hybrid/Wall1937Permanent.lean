import Maths.SixSpeciesClassification.Hybrid.WallDet48Keys
import Maths.SixSpeciesClassification.Hybrid.Trace1937Conclusion

/-! Qualitative permanence of point 1937 and each of its assigned keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1937
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open WallDet48Keys (keys1937 mask1937 includes1937 assignments1937 cycles1937)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mask_eq : MinorDictionary1937.key = mask1937 := by decide +kernel

theorem excludes : WallOptional.Excludes mask1937 := by
  rw [← mask_eq]
  exact Trace1937.excludes

theorem resolved : Coverage.Extra.Resolves keys1937 :=
  WallDet48Keys.resolveRows (k := mask1937) (rows := WallDet48Keys.rows1937)
    assignments1937 cycles1937 excludes

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 1937) := by
  rw [includes1937.2]
  exact resolved mask1937 includes1937.1

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys1937, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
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

end Maths.SixSpeciesClassification.Hybrid.Wall1937
