import Maths.SixSpeciesClassification.Hybrid.Point610Local
import Maths.SixSpeciesClassification.Hybrid.Point610Facet
import Maths.SixSpeciesClassification.Hybrid.Point610Return
import Maths.SixSpeciesClassification.Hybrid.CoveragePoints

/-! One exact point of the signed inventory. The two finite refutations
are for this very key, including all ten return records in their original order. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point610Conclusion
open Maths.Counterexample CondensedFacetTransport
open CondensedReturns.MomentElimination.Pruning

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def key : Coverage.Points.Key := (0x66a908420,0x62808000)

theorem identified :
    Coverage.Points.representative 610 = key ∧
    Point610.entry.key = key ∧ Point610.entry.records = Point610Rows.records := by
  refine ⟨?_,rfl,rfl⟩
  decide +kernel

theorem permanent_key : Coverage.Points.PermanentKey key :=
  Point610.permanent_of_refutations Point610Rows.excludes_cycle Point610Rows.covered

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 610) := by
  rw [identified.1]
  exact permanent_key

theorem end_to_end (A : Interaction)
    (member : ∃ σ, Realizes key.1 key.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨σ,signs⟩ := member
  exact InitialCertificateRows.transport (k := key) signs (by decide +kernel)
    (permanent_key (relabel σ A) signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``identified, ``permanent_key, ``permanent_point, ``end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point610Conclusion
