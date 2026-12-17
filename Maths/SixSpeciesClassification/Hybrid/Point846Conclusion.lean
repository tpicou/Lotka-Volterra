import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.ExtraBEApplications
import Maths.SixSpeciesClassification.Hybrid.Point846Facet
import Maths.SixSpeciesClassification.Hybrid.Point846Return

/-! Match the signed representative and the full list of 12 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point846Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x1cdd12c20,0xc0412000)

theorem identified :
    Coverage.Points.representative 846 = key ∧
    ExtraBE.Raw.key .p846 = key ∧
    ExtraBE.Applications.records .p846 = Point846Rows.records :=
  ⟨ExtraBE.Raw.aligned .p846, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 846) := by
  rw [identified.1]
  exact ExtraBE.Applications.permanent .p846 Point846Rows.excludes_cycle Point846Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point846Conclusion
