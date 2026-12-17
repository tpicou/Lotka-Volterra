import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBEApplications
import Maths.SixSpeciesClassification.Hybrid.Point249Facet
import Maths.SixSpeciesClassification.Hybrid.Point249Return

/-! Match the signed representative and the full list of 10 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point249Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x5cec28420,0xa028020)

theorem identified :
    Coverage.Points.representative 249 = key ∧
    ExtraBE.Raw.key .p249 = key ∧
    ExtraBE.Applications.records .p249 = Point249Rows.records :=
  ⟨ExtraBE.Raw.aligned .p249, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 249) := by
  rw [identified.1]
  exact ExtraBE.Applications.permanent .p249 Point249Rows.excludes_cycle Point249Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point249Conclusion
