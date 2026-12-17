import Maths.SixSpeciesClassification.Hybrid.Opt1702Rules
import Maths.SixSpeciesClassification.Hybrid.Opt1702Weight
import Maths.SixSpeciesClassification.Hybrid.Opt1702Compare
import Maths.SixSpeciesClassification.Hybrid.Opt1702Signs

/-! The eight faces of point 1702 cannot support a saturated mixture. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1702
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

/-- Every possible pattern of positive weights is covered. -/
theorem Faces.impossible (h : Faces p w x) (rev : Reversal p) : False := by
  have f : Facts w (fun m => p.G (x m)) :=
    ⟨h.a1,h.a2,h.a3,h.id1,h.id2,h.id3,h.f1,h.f2,h.f3,h.f4,h.f5,h.f6,h.f7,h.f8⟩
  obtain ⟨hit,a,b,c,d,e,t,g⟩ := signs (h.rules rev) f
  exact h.block hit a b c d e t g f.a3

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1702
