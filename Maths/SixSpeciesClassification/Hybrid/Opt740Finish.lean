import Maths.SixSpeciesClassification.Hybrid.Opt740Rules
import Maths.SixSpeciesClassification.Hybrid.Opt740Weight
import Maths.SixSpeciesClassification.Hybrid.Opt740Compare
import Maths.SixSpeciesClassification.Hybrid.Opt740Signs

/-! The eight faces of point 740 cannot support a saturated mixture. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt740
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

/-- Every possible pattern of positive weights is covered. -/
theorem Faces.impossible (h : Faces p w x) (rev : Reversal p) : False := by
  have f : Facts w (fun m => p.G (x m)) :=
    ⟨h.a1,h.a2,h.id1,h.id2,h.id3,h.f1,h.f2,h.f3,h.f4,h.f5,h.f6,h.f7,h.b1,h.b2,h.b3,h.b4,h.b5⟩
  obtain ⟨hit,a,b,c,d,e,t,g,hit52,g0,g3⟩ := signs (h.rules rev) f
  exact h.block hit a b c d e t g hit52 g0 g3 f.b1 f.b2

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt740
