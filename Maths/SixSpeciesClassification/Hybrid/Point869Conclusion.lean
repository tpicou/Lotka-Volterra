import Maths.SixSpeciesClassification.InitialCertificateRows
import Maths.SixSpeciesClassification.Hybrid.Joint60Cover
import Maths.SixSpeciesClassification.Hybrid.CoveragePoints
import Maths.SixSpeciesClassification.Hybrid.Point869Facet
import Maths.SixSpeciesClassification.Hybrid.Point869Return

/-! The return refutation and the occupation-law proof share all seven records. -/
namespace Maths.SixSpeciesClassification.Hybrid.Point869Conclusion
open Maths.Counterexample CondensedFacetTransport

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def key : Coverage.Points.Key := (0x1ceca8420,0xa028020)

theorem identified :
    Coverage.Points.representative 869 = key ∧
    Joint60Raw.key true = key ∧
    Joint60Cover.records true = Point869Rows.records :=
  ⟨by decide +kernel,rfl,rfl⟩

theorem permanent_point :
    Coverage.Points.PermanentKey (Coverage.Points.representative 869) := by
  rw [identified.1]
  exact Joint60Cover.permanent true Point869Rows.excludes_cycle Point869Rows.covered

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

end Maths.SixSpeciesClassification.Hybrid.Point869Conclusion
