import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBERecords
import Maths.SixSpeciesClassification.Hybrid.Point432Facet
import Maths.SixSpeciesClassification.Hybrid.Point432Return

/-! Match the signed representative and the full list of 4 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point432Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x346c18c20,0x240018400)

theorem identified :
    Coverage.Points.representative 432 = key ∧
    ExtraBE.Raw.key .p432 = key ∧
    ExtraBE.Records.records .p432 = Point432Rows.records :=
  ⟨ExtraBE.Raw.aligned .p432, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 432) := by
  rw [identified.1]
  exact ExtraBE.Records.permanent .p432 Point432Rows.excludes_cycle Point432Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point432Conclusion
