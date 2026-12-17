import Maths.SixSpeciesClassification.Hybrid.SumComplete1749
import Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Exclusion for the optional signed template at point 1749.
A positive equilibrium is used only to certify feasibility of the full
face. Its coordinates and the growth vector need no normalization. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace1749
open Maths.Counterexample
open ProfileAFormalFaces (formalFace_unique_of_principal)
noncomputable section

theorem excludes : WallOptional.Excludes MinorDictionary1749.key := by
  intro B r diag fit principal eq weak
  obtain ⟨q,hq,zero⟩ := eq
  have unique := formalFace_unique_of_principal B r principal Finset.univ q
    (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => zero i)
  have full : feasible B r Finset.univ := by
    intro i _
    rw [← unique]
    exact hq i
  obtain ⟨base,low,active,graph⟩ := Trace414.exists_base principal full weak
  exact SumBatch1749.exclude diag fit principal low active graph

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let decl := ``excludes
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace1749
