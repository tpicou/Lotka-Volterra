import Maths.SixSpeciesClassification.Hybrid.EightA368
import Maths.SixSpeciesClassification.Hybrid.EightSign368
import Maths.SixSpeciesClassification.Hybrid.EightFinal368

/-! Eliminate any distribution on the eight masks. The sign split
uses the weighted contribution of mask 44 and includes zero mass. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eight
noncomputable section

theorem excludes368 {d : Data} {δ : ℝ} (r : Law368 d δ) : False := by
  rcases lt_or_ge (d.wC*d.vC) 0 with hc | hc
  · obtain ⟨hv,_,ha⟩ := r.means (r.c_forces hc).1
    obtain ⟨ah,av⟩ := a_bounds368 r ha
    exact r.rule_out_negC hc ha hv ah av
  · have ht := r.nonnegC_T hc
    obtain ⟨hv,hx,ha⟩ := r.means ht
    obtain ⟨ah,av⟩ := a_bounds368 r ha
    exact final_cases368 r ht hv hx ha av ah hc

open Lean Elab Command in
run_cmd do
  for decl in #[``excludes368] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eight
