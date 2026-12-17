import Maths.SixSpeciesClassification.Hybrid.FilteredSignsBridge
import Maths.SixSpeciesClassification.Hybrid.FilteredAvg1723

/-! All mixtures on the seven prescribed faces at 1723. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
noncomputable section
open FilteredSigns
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- The seven formal masks have no nonzero feasible mixture with all six
mean growth rates nonpositive. Other masks are outside this statement. -/
theorem Pool.impossible1723 {p : System} {w : ℕ → ℝ} {x : ℕ → Pop}
    (h : Pool p masks1723 w x) (hp : p.Host1723) : False := by
  have r := h.signs1723 hp
  have w29 : 0 < w 29 := r.au.1
  have g29 : 0 < p.G1 (x 29) := r.au.2
  have l29 : p.G5 (x 29) < 0 := r.av.2
  have w15 : 0 < w 15 := r.bv.1
  have g15 : 0 < p.G5 (x 15) := r.bv.2
  have l15 : p.G4 (x 15) < 0 := r.bw.2
  have w39 : 0 < w 39 := r.cw.1
  have g39 : 0 < p.G4 (x 39) := r.cw.2
  have l39 : p.G3 (x 39) < 0 := r.cx.2
  have w60 : 0 < w 60 := r.ey.1
  have g60 : 0 < p.G0 (x 60) := r.ey.2
  have l60 : p.G1 (x 60) < 0 := r.eu.2
  have r29_0 : p.G0 (x 29) = 0 := h.resident 29 (by decide +kernel) 0 (by decide +kernel)
  have a29_1 : x 29 1 = 1 := h.absent 29 (by decide +kernel) 1 (by decide +kernel)
  have r29_2 : p.G2 (x 29) = 0 := h.resident 29 (by decide +kernel) 2 (by decide +kernel)
  have r29_3 : p.G3 (x 29) = 0 := h.resident 29 (by decide +kernel) 3 (by decide +kernel)
  have r29_4 : p.G4 (x 29) = 0 := h.resident 29 (by decide +kernel) 4 (by decide +kernel)
  have a29_5 : x 29 5 = 1 := h.absent 29 (by decide +kernel) 5 (by decide +kernel)
  have r15_0 : p.G0 (x 15) = 0 := h.resident 15 (by decide +kernel) 0 (by decide +kernel)
  have r15_1 : p.G1 (x 15) = 0 := h.resident 15 (by decide +kernel) 1 (by decide +kernel)
  have r15_2 : p.G2 (x 15) = 0 := h.resident 15 (by decide +kernel) 2 (by decide +kernel)
  have r15_3 : p.G3 (x 15) = 0 := h.resident 15 (by decide +kernel) 3 (by decide +kernel)
  have a15_4 : x 15 4 = 1 := h.absent 15 (by decide +kernel) 4 (by decide +kernel)
  have a15_5 : x 15 5 = 1 := h.absent 15 (by decide +kernel) 5 (by decide +kernel)
  have r39_0 : p.G0 (x 39) = 0 := h.resident 39 (by decide +kernel) 0 (by decide +kernel)
  have r39_1 : p.G1 (x 39) = 0 := h.resident 39 (by decide +kernel) 1 (by decide +kernel)
  have r39_2 : p.G2 (x 39) = 0 := h.resident 39 (by decide +kernel) 2 (by decide +kernel)
  have a39_3 : x 39 3 = 1 := h.absent 39 (by decide +kernel) 3 (by decide +kernel)
  have a39_4 : x 39 4 = 1 := h.absent 39 (by decide +kernel) 4 (by decide +kernel)
  have r39_5 : p.G5 (x 39) = 0 := h.resident 39 (by decide +kernel) 5 (by decide +kernel)
  have a54_0 : x 54 0 = 1 := h.absent 54 (by decide +kernel) 0 (by decide +kernel)
  have r54_1 : p.G1 (x 54) = 0 := h.resident 54 (by decide +kernel) 1 (by decide +kernel)
  have r54_2 : p.G2 (x 54) = 0 := h.resident 54 (by decide +kernel) 2 (by decide +kernel)
  have a54_3 : x 54 3 = 1 := h.absent 54 (by decide +kernel) 3 (by decide +kernel)
  have r54_4 : p.G4 (x 54) = 0 := h.resident 54 (by decide +kernel) 4 (by decide +kernel)
  have r54_5 : p.G5 (x 54) = 0 := h.resident 54 (by decide +kernel) 5 (by decide +kernel)
  have a60_0 : x 60 0 = 1 := h.absent 60 (by decide +kernel) 0 (by decide +kernel)
  have a60_1 : x 60 1 = 1 := h.absent 60 (by decide +kernel) 1 (by decide +kernel)
  have r60_2 : p.G2 (x 60) = 0 := h.resident 60 (by decide +kernel) 2 (by decide +kernel)
  have r60_3 : p.G3 (x 60) = 0 := h.resident 60 (by decide +kernel) 3 (by decide +kernel)
  have r60_4 : p.G4 (x 60) = 0 := h.resident 60 (by decide +kernel) 4 (by decide +kernel)
  have r60_5 : p.G5 (x 60) = 0 := h.resident 60 (by decide +kernel) 5 (by decide +kernel)
  have a50_0 : x 50 0 = 1 := h.absent 50 (by decide +kernel) 0 (by decide +kernel)
  have r50_1 : p.G1 (x 50) = 0 := h.resident 50 (by decide +kernel) 1 (by decide +kernel)
  have a50_2 : x 50 2 = 1 := h.absent 50 (by decide +kernel) 2 (by decide +kernel)
  have a50_3 : x 50 3 = 1 := h.absent 50 (by decide +kernel) 3 (by decide +kernel)
  have r50_4 : p.G4 (x 50) = 0 := h.resident 50 (by decide +kernel) 4 (by decide +kernel)
  have r50_5 : p.G5 (x 50) = 0 := h.resident 50 (by decide +kernel) 5 (by decide +kernel)
  have a58_0 : x 58 0 = 1 := h.absent 58 (by decide +kernel) 0 (by decide +kernel)
  have r58_1 : p.G1 (x 58) = 0 := h.resident 58 (by decide +kernel) 1 (by decide +kernel)
  have a58_2 : x 58 2 = 1 := h.absent 58 (by decide +kernel) 2 (by decide +kernel)
  have r58_3 : p.G3 (x 58) = 0 := h.resident 58 (by decide +kernel) 3 (by decide +kernel)
  have r58_4 : p.G4 (x 58) = 0 := h.resident 58 (by decide +kernel) 4 (by decide +kernel)
  have r58_5 : p.G5 (x 58) = 0 := h.resident 58 (by decide +kernel) 5 (by decide +kernel)
  have f15 : x 15 0 < 1 := h.feasible 15 (by decide +kernel) w15 0 (by decide +kernel)
  have f60 : x 60 5 < 1 := h.feasible 60 (by decide +kernel) w60 5 (by decide +kernel)
  have m0 : w 54*p.G0 (x 54)+w 60*p.G0 (x 60)+w 50*p.G0 (x 50)+w 58*p.G0 (x 58) ≤ 0 := by
    have z := h.mean 0
    change w 29*p.G0 (x 29)+(w 15*p.G0 (x 15)+(w 39*p.G0 (x 39)+(w 54*p.G0 (x 54)+(w 60*p.G0 (x 60)+(w 50*p.G0 (x 50)+(w 58*p.G0 (x 58)+(0))))))) ≤ 0 at z
    rw [r29_0, r15_0, r39_0] at z
    linarith only [z]
  have m1 : w 29*p.G1 (x 29)+w 60*p.G1 (x 60) ≤ 0 := by
    have z := h.mean 1
    change w 29*p.G1 (x 29)+(w 15*p.G1 (x 15)+(w 39*p.G1 (x 39)+(w 54*p.G1 (x 54)+(w 60*p.G1 (x 60)+(w 50*p.G1 (x 50)+(w 58*p.G1 (x 58)+(0))))))) ≤ 0 at z
    rw [r15_1, r39_1, r54_1, r50_1, r58_1] at z
    linarith only [z]
  have m2 : w 50*p.G2 (x 50)+w 58*p.G2 (x 58) ≤ 0 := by
    have z := h.mean 2
    change w 29*p.G2 (x 29)+(w 15*p.G2 (x 15)+(w 39*p.G2 (x 39)+(w 54*p.G2 (x 54)+(w 60*p.G2 (x 60)+(w 50*p.G2 (x 50)+(w 58*p.G2 (x 58)+(0))))))) ≤ 0 at z
    rw [r29_2, r15_2, r39_2, r54_2, r60_2] at z
    linarith only [z]
  have m3 : w 39*p.G3 (x 39)+w 54*p.G3 (x 54)+w 50*p.G3 (x 50) ≤ 0 := by
    have z := h.mean 3
    change w 29*p.G3 (x 29)+(w 15*p.G3 (x 15)+(w 39*p.G3 (x 39)+(w 54*p.G3 (x 54)+(w 60*p.G3 (x 60)+(w 50*p.G3 (x 50)+(w 58*p.G3 (x 58)+(0))))))) ≤ 0 at z
    rw [r29_3, r15_3, r60_3, r58_3] at z
    linarith only [z]
  have m4 : w 15*p.G4 (x 15)+w 39*p.G4 (x 39) ≤ 0 := by
    have z := h.mean 4
    change w 29*p.G4 (x 29)+(w 15*p.G4 (x 15)+(w 39*p.G4 (x 39)+(w 54*p.G4 (x 54)+(w 60*p.G4 (x 60)+(w 50*p.G4 (x 50)+(w 58*p.G4 (x 58)+(0))))))) ≤ 0 at z
    rw [r29_4, r54_4, r60_4, r50_4, r58_4] at z
    linarith only [z]
  have m5 : w 29*p.G5 (x 29)+w 15*p.G5 (x 15) ≤ 0 := by
    have z := h.mean 5
    change w 29*p.G5 (x 29)+(w 15*p.G5 (x 15)+(w 39*p.G5 (x 39)+(w 54*p.G5 (x 54)+(w 60*p.G5 (x 60)+(w 50*p.G5 (x 50)+(w 58*p.G5 (x 58)+(0))))))) ≤ 0 at z
    rw [r39_5, r54_5, r60_5, r50_5, r58_5] at z
    linarith only [z]
  have finish (t : ℝ) (ht : 0 < t) (f54 : x 54 5 < 1)
      (g54 : 0 < p.G3 (x 54)) (l54 : p.G0 (x 54) < 0)
      (u3 : t*p.G3 (x 54) + w 39*p.G3 (x 39) ≤ 0) (u0 : w 60*p.G0 (x 60) + t*p.G0 (x 54) ≤ 0) : False := by
    have h5 : FiveFaces p (x 15) (x 39) (x 54) (x 60) (x 29) :=
      ⟨a15_4, a15_5, a39_3, a39_4, a54_0, a54_3, a60_0, a60_1, a29_1, a29_5,
        r15_0, r15_1, r15_2, r15_3,
        r39_0, r39_1, r39_2, r39_5,
        r54_1, r54_2, r54_4, r54_5,
        r60_2, r60_3, r60_4, r60_5,
        r29_0, r29_2, r29_3, r29_4,
        f15, f54, f60, l15, l39, l54, l60, l29, g60⟩
    exact h5.excludes w15 w39 ht w60 w29 g15 g39 g54 g29
      (by linarith only [m5]) (by linarith only [m4]) u3 u0 (by linarith only [m1])
  have choice : Ordinary p1723 w (fun m => p.G (x m)) ∨ (0 < w 50 ∧ ¬ 0 < w 54) := by
    rcases r.alt with a | b | c
    · exact Or.inl a
    · exact Or.inr ⟨b.fx.1,b.noD⟩
    · exact Or.inr ⟨c.fx.1,c.noD⟩
  rcases choice with a|⟨wb,nd⟩
  · have w54 : 0 < w 54 := a.dx.1
    have nf : w 50 = 0 := le_antisymm (le_of_not_gt a.noF) (h.nn 50 (by decide +kernel))
    have nh : w 58 = 0 := le_antisymm (le_of_not_gt a.noH) (h.nn 58 (by decide +kernel))
    rw [nf] at m3
    rw [nf,nh] at m0
    exact finish (w 54) w54 (h.feasible 54 (by decide +kernel) w54 5 (by decide +kernel))
      a.dx.2 a.dy.2 (by linarith only [m3]) (by linarith only [m0])
  · have zd : w 54 = 0 := le_antisymm (le_of_not_gt nd) (h.nn 54 (by decide +kernel))
    rw [zd] at m3 m0
    have bad : w 50*p.G0 (x 50)+w 58*p.G0 (x 58) < 0 := by
      linarith only [m0,mul_pos w60 g60]
    have posH := h.nn 58 (by decide +kernel)
    have small : 0 < w 58 → x 58 3 < 1 :=
      fun u => h.feasible 58 (by decide +kernel) u 3 (by decide +kernel)
    obtain ⟨fd,gd,ld,t,ht,le0,le1⟩ := p.replace1723 hp
      (x:=x 50) (y:=x 58) (z:=x 54) wb posH
      a50_0 a50_2 a50_3 a58_0 a58_2 a54_0 a54_3
      r50_1 r50_4 r50_5 r58_1 r58_3 r58_4 r58_5 r54_1 r54_2 r54_4 r54_5
      small m2 bad
    rw [r58_3] at le1
    exact finish t ht fd gd ld (by linarith only [m3,le0,le1]) (by linarith only [m0,le0,le1])

open Lean Elab Command in
run_cmd do
  for decl in #[``Pool.impossible1723] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
