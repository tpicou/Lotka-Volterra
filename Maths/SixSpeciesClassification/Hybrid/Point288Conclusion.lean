import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBEApplications
import Maths.SixSpeciesClassification.Hybrid.Point288Facet
import Maths.SixSpeciesClassification.Hybrid.Point288Return

/-! Match the signed representative and the full list of 16 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point288Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x5cdc28c10,0x9028800)

theorem identified :
    Coverage.Points.representative 288 = key ∧
    ExtraBE.Raw.key .p288 = key ∧
    ExtraBE.Applications.records .p288 = Point288Rows.records :=
  ⟨ExtraBE.Raw.aligned .p288, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 288) := by
  rw [identified.1]
  exact ExtraBE.Applications.permanent .p288 Point288Rows.excludes_cycle Point288Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point288Conclusion
