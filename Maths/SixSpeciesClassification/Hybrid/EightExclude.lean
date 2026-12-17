import Maths.SixSpeciesClassification.Hybrid.EightA
import Maths.SixSpeciesClassification.Hybrid.EightSign
import Maths.SixSpeciesClassification.Hybrid.EightFinal

/-! Eliminate any distribution on the eight masks. The sign split
uses the weighted contribution of mask 44 and includes zero mass. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eight
noncomputable section

theorem excludes {d : Data} (r : Law d) : False := by
  rcases lt_or_ge (d.wC*d.vC) 0 with hc | hc
  · obtain ⟨hv,_,ha⟩ := r.means (r.c_forces hc).1
    obtain ⟨ah,av⟩ := a_bounds r ha
    exact r.rule_out_negC hc ha hv ah av
  · have ht := r.nonnegC_T hc
    obtain ⟨hv,hx,ha⟩ := r.means ht
    obtain ⟨ah,av⟩ := a_bounds r ha
    exact final_cases r ht hv hx ha av ah hc

open Lean Elab Command in
run_cmd do
  for decl in #[``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eight
