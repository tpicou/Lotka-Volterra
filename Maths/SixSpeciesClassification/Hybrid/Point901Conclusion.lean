import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBERecords
import Maths.SixSpeciesClassification.Hybrid.Point901Facet
import Maths.SixSpeciesClassification.Hybrid.Point901Return

/-! Match the signed representative and the full list of 4 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point901Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x1ecd12c20,0xc0412000)

theorem identified :
    Coverage.Points.representative 901 = key ∧
    ExtraBE.Raw.key .p901 = key ∧
    ExtraBE.Records.records .p901 = Point901Rows.records :=
  ⟨ExtraBE.Raw.aligned .p901, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 901) := by
  rw [identified.1]
  exact ExtraBE.Records.permanent .p901 Point901Rows.excludes_cycle Point901Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point901Conclusion
