import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBERecords
import Maths.SixSpeciesClassification.Hybrid.Point287Facet
import Maths.SixSpeciesClassification.Hybrid.Point287Return

/-! Match the signed representative and the full list of 11 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point287Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x1cdc28c10,0x9028800)

theorem identified :
    Coverage.Points.representative 287 = key ∧
    ExtraBE.Raw.key .p287 = key ∧
    ExtraBE.Records.records .p287 = Point287Rows.records :=
  ⟨ExtraBE.Raw.aligned .p287, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 287) := by
  rw [identified.1]
  exact ExtraBE.Records.permanent .p287 Point287Rows.excludes_cycle Point287Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point287Conclusion
