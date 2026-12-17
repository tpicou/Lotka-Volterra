import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.CBFinish
import Maths.SixSpeciesClassification.Hybrid.Point523Facet
import Maths.SixSpeciesClassification.Hybrid.Point523Return

/-! Match the signed representative and the full list of 18 return records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point523Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def key : Coverage.Points.Key := (0x2cd9b0810,0x5900800)

theorem identified :
    Coverage.Points.representative 523 = key ∧
    ExtraCB.Raw.key .p523 = key ∧
    ExtraCB.Unions.records .p523 = Point523Rows.records :=
  ⟨ExtraCB.Raw.aligned .p523, rfl, rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 523) := by
  rw [identified.1]
  exact ExtraCB.permanent .p523 Point523Rows.excludes_cycle Point523Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point523Conclusion
