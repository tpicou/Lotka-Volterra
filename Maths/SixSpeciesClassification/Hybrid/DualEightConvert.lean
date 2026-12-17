import Maths.SixSpeciesClassification.Hybrid.DualEightFinish
import Maths.SixSpeciesClassification.Hybrid.DualEightFaces

/-! Derivation of the grouped identities for the eight formal faces.
The two missing-coordinate inequalities used here are row 2 on 48,49
and row 5 on 6,22. Both follow from the corresponding full mean, as
the other six summands vanish in each case. -/
namespace Maths.SixSpeciesClassification.Hybrid.DualEight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.law (h : Faces p w x) : Law (data p w x) := by
  obtain ⟨g0,g1,g2,g3,g4,g5⟩ := h.means
  have low := h.sum_rows 5
  dsimp only [total] at low
  rw [h.res 38 (by decide +kernel) 5 rfl,
    h.res 37 (by decide +kernel) 5 rfl,
    h.res 44 (by decide +kernel) 5 rfl,
    h.res 48 (by decide +kernel) 5 rfl,
    h.res 49 (by decide +kernel) 5 rfl,
    h.res 52 (by decide +kernel) 5 rfl] at low
  change p.g5 (Z w x 6) + p.g5 (Z w x 22) + 0 +
    (0 + 0 + (0 + 0 + 0)) ≤ 0 at low
  rw [Params.g5,Params.g5,
    h.y_A 6 (by decide +kernel) rfl rfl,
    h.off 6 (by decide +kernel) 3 rfl,
    h.off 6 (by decide +kernel) 4 rfl,
    h.off 6 (by decide +kernel) 5 rfl,
    h.y_A 22 (by decide +kernel) rfl rfl,
    h.off 22 (by decide +kernel) 3 rfl,
    h.h_L,
    h.off 22 (by decide +kernel) 5 rfl] at low
  have high := h.sum_rows 2
  dsimp only [total] at high
  rw [h.res 6 (by decide +kernel) 2 rfl,
    h.res 22 (by decide +kernel) 2 rfl,
    h.res 38 (by decide +kernel) 2 rfl,
    h.res 37 (by decide +kernel) 2 rfl,
    h.res 44 (by decide +kernel) 2 rfl,
    h.res 52 (by decide +kernel) 2 rfl] at high
  change 0 + 0 + 0 +
    (0 + 0 + (p.g2 (Z w x 48) + p.g2 (Z w x 49) + 0)) ≤ 0 at high
  rw [Params.g2,Params.g2,
    h.off 48 (by decide +kernel) 0 rfl,
    h.off 48 (by decide +kernel) 1 rfl,
    h.off 48 (by decide +kernel) 2 rfl,
    h.off 48 (by decide +kernel) 3 rfl,
    h.h_D 48 (by decide +kernel) rfl,
    h.off 49 (by decide +kernel) 1 rfl,
    h.off 49 (by decide +kernel) 2 rfl,
    h.off 49 (by decide +kernel) 3 rfl,
    h.h_D 49 (by decide +kernel) rfl] at high
  have t44 : x 44 3 = p.l*x 44 5 := by
    have g : p.g3 (x 44) = 0 := h.resident 44 (by decide +kernel) 3 rfl
    rw [Params.g3] at g
    linarith only [g]
  have b6_2 : p.g2 (Z w x 6) = 0 := h.res 6 (by decide +kernel) 2 rfl
  rw [Params.g2,h.off 6 (by decide +kernel) 0 rfl,
    h.y_A 6 (by decide +kernel) rfl rfl,
    h.off 6 (by decide +kernel) 3 rfl,
    h.off 6 (by decide +kernel) 4 rfl,
    h.off 6 (by decide +kernel) 5 rfl] at b6_2
  have b22_2 : p.g2 (Z w x 22) = 0 := h.res 22 (by decide +kernel) 2 rfl
  rw [Params.g2,h.off 22 (by decide +kernel) 0 rfl,
    h.y_A 22 (by decide +kernel) rfl rfl,
    h.off 22 (by decide +kernel) 3 rfl,
    h.h_L,
    h.off 22 (by decide +kernel) 5 rfl] at b22_2
  have b38_2 : p.g2 (Z w x 38) = 0 := h.res 38 (by decide +kernel) 2 rfl
  rw [Params.g2,h.off 38 (by decide +kernel) 0 rfl,
    h.y_A 38 (by decide +kernel) rfl rfl,
    h.off 38 (by decide +kernel) 3 rfl,
    h.off 38 (by decide +kernel) 4 rfl] at b38_2
  have b38_5 : p.g5 (Z w x 38) = 0 := h.res 38 (by decide +kernel) 5 rfl
  rw [Params.g5,h.y_A 38 (by decide +kernel) rfl rfl,
    h.off 38 (by decide +kernel) 3 rfl,
    h.off 38 (by decide +kernel) 4 rfl] at b38_5
  have b37_0 : p.g0 (Z w x 37) = 0 := h.res 37 (by decide +kernel) 0 rfl
  rw [Params.g0,h.off 37 (by decide +kernel) 3 rfl,
    h.off 37 (by decide +kernel) 4 rfl] at b37_0
  have b37_2 : p.g2 (Z w x 37) = 0 := h.res 37 (by decide +kernel) 2 rfl
  rw [Params.g2,h.off 37 (by decide +kernel) 1 rfl,
    h.off 37 (by decide +kernel) 3 rfl,
    h.off 37 (by decide +kernel) 4 rfl] at b37_2
  have b37_5 : p.g5 (Z w x 37) = 0 := h.res 37 (by decide +kernel) 5 rfl
  rw [Params.g5,h.off 37 (by decide +kernel) 1 rfl,
    h.off 37 (by decide +kernel) 3 rfl,
    h.off 37 (by decide +kernel) 4 rfl] at b37_5
  have b44_2 : p.g2 (x 44) = 0 := h.resident 44 (by decide +kernel) 2 rfl
  rw [Params.g2,h.absent 44 (by decide +kernel) 0 rfl,
    h.absent 44 (by decide +kernel) 1 rfl,
    t44,
    h.absent 44 (by decide +kernel) 4 rfl] at b44_2
  have b44_5 : p.g5 (x 44) = 0 := h.resident 44 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 44 (by decide +kernel) 1 rfl,
    t44,
    h.absent 44 (by decide +kernel) 4 rfl] at b44_5
  have b52_2 : p.g2 (Z w x 52) = 0 := h.res 52 (by decide +kernel) 2 rfl
  rw [Params.g2,h.off 52 (by decide +kernel) 0 rfl,
    h.off 52 (by decide +kernel) 1 rfl,
    h.off 52 (by decide +kernel) 3 rfl,
    h.h_D 52 (by decide +kernel) rfl] at b52_2
  have b52_5 : p.g5 (Z w x 52) = 0 := h.res 52 (by decide +kernel) 5 rfl
  rw [Params.g5,h.off 52 (by decide +kernel) 1 rfl,
    h.off 52 (by decide +kernel) 3 rfl,
    h.h_D 52 (by decide +kernel) rfl] at b52_5
  have b48_5 : p.g5 (Z w x 48) = 0 := h.res 48 (by decide +kernel) 5 rfl
  rw [Params.g5,h.off 48 (by decide +kernel) 1 rfl,
    h.off 48 (by decide +kernel) 2 rfl,
    h.off 48 (by decide +kernel) 3 rfl,
    h.h_D 48 (by decide +kernel) rfl] at b48_5
  have b49_5 : p.g5 (Z w x 49) = 0 := h.res 49 (by decide +kernel) 5 rfl
  rw [Params.g5,h.off 49 (by decide +kernel) 1 rfl,
    h.off 49 (by decide +kernel) 2 rfl,
    h.off 49 (by decide +kernel) 3 rfl,
    h.h_D 49 (by decide +kernel) rfl] at b49_5
  have n6 := h.nn 6 (by decide +kernel)
  have n22 := h.nn 22 (by decide +kernel)
  have n38 := h.nn 38 (by decide +kernel)
  have n37 := h.nn 37 (by decide +kernel)
  have n44 := h.nn 44 (by decide +kernel)
  have n48 := h.nn 48 (by decide +kernel)
  have n49 := h.nn 49 (by decide +kernel)
  have n52 := h.nn 52 (by decide +kernel)
  refine ⟨n6,n22,n38,n37,n44,add_nonneg n48 n49,n52,h.mass,?_,?_,?_,
    h.bound 37 (by decide +kernel) 0 rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    g0,g1,g2,g3,g4,g5⟩
  · intro e
    change w 6+w 22+w 38 = 0 at e
    have a : w 6 = 0 := by linarith only [e,n6,n22,n38]
    have b : w 22 = 0 := by linarith only [e,n6,n22,n38]
    have c : w 38 = 0 := by linarith only [e,n6,n22,n38]
    simp [Data.XA,Data.VA,Data.wL,data,Z,a,b,c]
  · intro e
    change w 37 = 0 at e
    simp [data,Z,e]
  · intro e
    change w 48+w 49 = 0 at e
    have a : w 48 = 0 := by linarith only [e,n48,n49]
    have b : w 49 = 0 := by linarith only [e,n48,n49]
    simp [data,Z,a,b]
  · exact add_le_add le_rfl (h.bound 49 (by decide +kernel) 0 rfl)
  · dsimp only [Data.wL,Data.HL,Params.c,data]
    linarith only [b6_2,b22_2]
  · dsimp only [Data.wL,Data.HL,Params.nA,data]
    rcases p.hr with z|z <;> simp only [z] at low ⊢ <;> linarith only [low]
  · dsimp only [Params.c,data]
    linarith only [b38_2]
  · dsimp only [Data.VA,Data.XA,Data.HA,Data.wA,Data.wL,Data.HL,Params.nA,data]
    rcases p.hr with z|z <;> simp only [z] at low b38_5 ⊢ <;> linarith only [low,b38_5]
  · dsimp only [data]
    linarith only [b37_0]
  · dsimp only [data]
    linarith only [b37_2]
  · dsimp only [data]
    linarith only [b37_5]
  · dsimp only [data]
    linarith only [b44_2]
  · dsimp only [data]
    linarith only [b44_5]
  · dsimp only [Data.wD,Data.JD,data]
    linarith only [high,b52_2]
  · dsimp only [Data.wD,data]
    linarith only [b48_5,b49_5,b52_5]
  · dsimp only [data]
    linarith only [high]
  · dsimp only [data]
    linarith only [b48_5,b49_5]

/-- No saturated nonempty mixture on these eight resident masks. -/
theorem Faces.impossible (h : Faces p w x) : False := excludes h.law

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.law, ``Faces.impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.DualEight
