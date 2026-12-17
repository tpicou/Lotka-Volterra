import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBEApplications
import Maths.SixSpeciesClassification.Hybrid.Point1783Facet
import Maths.SixSpeciesClassification.Hybrid.Point1783Return

/-! Match the signed representative and the full list of 10 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point1783Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x5cdc68910,0x9028800)

theorem identified :
    Coverage.Points.representative 1783 = key ∧
    ExtraBE.Raw.key .p1783 = key ∧
    ExtraBE.Applications.records .p1783 = Point1783Rows.records :=
  ⟨ExtraBE.Raw.aligned .p1783, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 1783) := by
  rw [identified.1]
  exact ExtraBE.Applications.permanent .p1783 Point1783Rows.excludes_cycle Point1783Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point1783Conclusion
