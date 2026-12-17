import Maths.SixSpeciesClassification.Hybrid.WallTrioKeys
import Maths.SixSpeciesClassification.Hybrid.Trace1191Conclusion

/-! Qualitative permanence of point 1191 and each of its assigned keys. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1191
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open WallTrioKeys (keys1191 mask1191 includes1191 assignments1191 cycles1191)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mask_eq : MinorDictionary1191.key = mask1191 := by decide +kernel

theorem excludes : WallOptional.Excludes mask1191 := by
  rw [← mask_eq]
  exact Trace1191.excludes

theorem resolved : Coverage.Extra.Resolves keys1191 :=
  WallTrioKeys.resolveRows (k := mask1191) (rows := WallTrioKeys.rows1191)
    assignments1191 cycles1191 excludes

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 1191) := by
  rw [includes1191.2]
  exact resolved mask1191 includes1191.1

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys1191, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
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

end Maths.SixSpeciesClassification.Hybrid.Wall1191
