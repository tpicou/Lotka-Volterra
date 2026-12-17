import Maths.SixSpeciesClassification.Hybrid.Joint30Ranks
import Maths.SixSpeciesClassification.Hybrid.Point1809Facet
import Maths.SixSpeciesClassification.Hybrid.Point1809Return

/-! The return refutation and the mask-30 argument share the same four records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point1809Conclusion
open Maths.Counterexample CondensedFacetTransport
open CondensedReturns.MomentElimination.Pruning

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def key : Coverage.Points.Key := (0x4e598a520,0x440100500)

theorem identified :
    Coverage.Points.representative 1809 = key ∧
    Joint30.entry1809.key = key ∧
    Joint30.entry1809.records = Point1809Rows.records :=
  ⟨Joint30.identified1809,rfl,rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 1809) :=
  Joint30.point1809 Point1809Rows.excludes_cycle Point1809Rows.covered

theorem permanent_key : Coverage.Points.PermanentKey key := by
  rw [← identified.1]
  exact permanent_point

theorem end_to_end (A : Interaction)
    (member : ∃ σ, Realizes key.1 key.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨σ,signs⟩ := member
  exact InitialCertificateRows.transport (k := key) signs (by decide +kernel)
    (permanent_key (relabel σ A) signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``identified, ``permanent_point, ``permanent_key, ``end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point1809Conclusion
