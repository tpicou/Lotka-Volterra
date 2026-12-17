import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBEApplications
import Maths.SixSpeciesClassification.Hybrid.Point1799Facet
import Maths.SixSpeciesClassification.Hybrid.Point1799Return

/-! Match the signed representative and the full list of 16 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point1799Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x5cbc72a10,0x9020a00)

theorem identified :
    Coverage.Points.representative 1799 = key ∧
    ExtraBE.Raw.key .p1799 = key ∧
    ExtraBE.Applications.records .p1799 = Point1799Rows.records :=
  ⟨ExtraBE.Raw.aligned .p1799, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 1799) := by
  rw [identified.1]
  exact ExtraBE.Applications.permanent .p1799 Point1799Rows.excludes_cycle Point1799Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point1799Conclusion
