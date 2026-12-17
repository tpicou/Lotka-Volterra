import Maths.SixSpeciesClassification.Hybrid.Opt1745Rules
import Maths.SixSpeciesClassification.Hybrid.Opt1745Cycle
import Maths.SixSpeciesClassification.Hybrid.Opt1745Weight
import Maths.SixSpeciesClassification.Hybrid.Opt1745Signs

/-! Every support of an allowed nonzero mixture is covered, with no assumptions on zero-weight faces beyond the formal equations. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.impossible (h : Faces p w x) (rev : Reversal p) : False := by
  have f : Facts w (fun m => p.G (x m)) :=
    ⟨h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.f1,h.f2,h.f3,h.f4,h.f5,h.f6,h.f7,h.r,h.t⟩
  obtain ⟨a,b,c,d,e,j,k,l,m,n,q,r,s⟩ := signs (h.rules rev) f
  exact h.block a b c d e j k l m n q r s

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745
