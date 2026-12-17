import Maths.SixSpeciesClassification.Hybrid.FilteredSystem
import Maths.SixSpeciesClassification.Hybrid.FilteredVariant1706

/-! Substitute formal face 60 for the weighted pair 56 and 57.
The second face can have zero weight. The first weight is positive. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon.System
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem replace1706 (p : System)
    (h : 0 ≤ p.a ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧ 0 ≤ p.h ∧ 0 ≤ p.l ∧ p.m = 0)
    {x y z : Pop} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (x0 : x 0 = 1) (x1 : x 1 = 1) (x2 : x 2 = 1)
    (y1 : y 1 = 1) (y2 : y 2 = 1)
    (z0 : z 0 = 1) (z1 : z 1 = 1)
    (rx3 : p.G3 x = 0) (rx4 : p.G4 x = 0) (rx5 : p.G5 x = 0)
    (_ry0 : p.G0 y = 0) (ry3 : p.G3 y = 0) (ry4 : p.G4 y = 0) (ry5 : p.G5 y = 0)
    (rz2 : p.G2 z = 0) (rz3 : p.G3 z = 0) (rz4 : p.G4 z = 0) (rz5 : p.G5 z = 0)
    (ifY : 0 < b → y 0 < 1)
    (m2 : a*p.G2 x + b*p.G2 y ≤ 0)
    (m1 : a*p.G1 x + b*p.G1 y < 0) :
    z 5 < 1 ∧ 0 < p.G0 z ∧ p.G1 z < 0 ∧
    ∃ t : ℝ, 0 < t ∧ t*p.G0 z ≤ a*p.G0 x + b*p.G0 y ∧
      t*p.G1 z ≤ a*p.G1 x + b*p.G1 y := by
  obtain ⟨sa,sd,se,sh,sl,sm⟩ := h
  have total := add_pos_of_pos_of_nonneg ha hb
  let v : Pop := fun i => (a*x i+b*y i)/(a+b)
  have mass (i : Fin 6) : (a+b)*v i = a*x i+b*y i :=
    mul_div_cancel₀ _ total.ne'
  have S0 : (a+b)*p.G0 v = a*p.G0 x + b*p.G0 y := by
    unfold G0
    linarith only [mass 0,
      congrArg (fun t : ℝ => p.a*t) (mass 2),
      congrArg (fun t : ℝ => p.d*t) (mass 5)]
  have S1 : (a+b)*p.G1 v = a*p.G1 x + b*p.G1 y := by
    unfold G1
    linarith only [mass 1,
      congrArg (fun t : ℝ => p.f*t) (mass 4),
      congrArg (fun t : ℝ => p.g*t) (mass 5)]
  have S2 : (a+b)*p.G2 v = a*p.G2 x + b*p.G2 y := by
    unfold G2
    linarith only [mass 2,
      congrArg (fun t : ℝ => p.e*t) (mass 0),
      congrArg (fun t : ℝ => p.h*t) (mass 5)]
  have S3 : (a+b)*p.G3 v = a*p.G3 x + b*p.G3 y := by
    unfold G3
    linarith only [mass 3,
      congrArg (fun t : ℝ => p.u*t) (mass 1),
      congrArg (fun t : ℝ => p.v*t) (mass 4)]
  have S4 : (a+b)*p.G4 v = a*p.G4 x + b*p.G4 y := by
    unfold G4
    linarith only [mass 4,
      congrArg (fun t : ℝ => p.l*t) (mass 2),
      congrArg (fun t : ℝ => p.m*t) (mass 0),
      congrArg (fun t : ℝ => p.b*t) (mass 3),
      congrArg (fun t : ℝ => p.c*t) (mass 5)]
  have S5 : (a+b)*p.G5 v = a*p.G5 x + b*p.G5 y := by
    unfold G5
    linarith only [mass 5,
      congrArg (fun t : ℝ => p.r*t) (mass 1),
      congrArg (fun t : ℝ => p.s*t) (mass 3)]
  have v1 : v 1 = 1 := by
    dsimp only [v]
    rw [x1,y1,mul_one,mul_one,div_self total.ne']
  have v2 : v 2 = 1 := by
    dsimp only [v]
    rw [x2,y2,mul_one,mul_one,div_self total.ne']
  have r3 : p.G3 v = 0 := by
    apply mul_left_cancel₀ total.ne'
    rw [S3,rx3,ry3,mul_zero,mul_zero,add_zero,mul_zero]
  have r4 : p.G4 v = 0 := by
    apply mul_left_cancel₀ total.ne'
    rw [S4,rx4,ry4,mul_zero,mul_zero,add_zero,mul_zero]
  have r5 : p.G5 v = 0 := by
    apply mul_left_cancel₀ total.ne'
    rw [S5,rx5,ry5,mul_zero,mul_zero,add_zero,mul_zero]
  have mean : p.G2 v ≤ 0 := by
    apply le_of_mul_le_mul_left _ total
    rw [S2,mul_zero]
    exact m2
  have loss : p.G1 v < 0 := by
    apply lt_of_mul_lt_mul_left _ total.le
    rw [S1,mul_zero]
    exact m1
  have upper : v 0 ≤ 1 := by
    apply le_of_mul_le_mul_left _ total
    rw [mass,x0]
    rcases hb.eq_or_lt with hz|hp
    · rw [← hz]
      simp
    linarith only [mul_le_mul_of_nonneg_left (ifY hp).le hb]
  let q : FilteredVariant1706.Data :=
    ⟨p.a,p.d,p.f,p.g,p.e,p.h,p.u,p.v,p.l,p.b,p.c,p.r,p.s,
     v 0,v 3,v 4,v 5,z 2,z 3,z 4,z 5⟩
  have old0 : p.G0 v = q.old0 := by
    simp only [G0,v2,mul_one,FilteredVariant1706.Data.old0,q]
  have old1 : p.G1 v = q.old1 := by
    simp only [G1,v1,FilteredVariant1706.Data.old1,q]
  have new0 : p.G0 z = q.new0 := by
    simp only [G0,z0,FilteredVariant1706.Data.new0,q]
  have new1 : p.G1 z = q.new1 := by
    simp only [G1,z1,FilteredVariant1706.Data.new1,q]
  have law : FilteredVariant1706.Law q := by
    refine ⟨sa,sd,p.f0,p.g0,se,sh,p.u0,p.v0,sl,p.b0,p.c0,p.r0,p.s0,upper,
      old1 ▸ loss,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change 1 ≤ p.e*v 0+p.h*v 5
      unfold G2 at mean
      rw [v2] at mean
      linarith only [mean]
    · change v 3 = p.u+p.v*v 4
      unfold G3 at r3
      rw [v1] at r3
      linarith only [r3]
    · change v 4 = -p.l-p.b*v 3-p.c*v 5
      unfold G4 at r4
      rw [v2,sm] at r4
      linarith only [r4]
    · change v 5 = p.r+p.s*v 3
      unfold G5 at r5
      rw [v1] at r5
      linarith only [r5]
    · change z 2 = p.e+p.h*z 5
      unfold G2 at rz2
      rw [z0] at rz2
      linarith only [rz2]
    · change z 3 = p.u+p.v*z 4
      unfold G3 at rz3
      rw [z1] at rz3
      linarith only [rz3]
    · change z 4 = -p.l*z 2-p.b*z 3-p.c*z 5
      unfold G4 at rz4
      rw [sm] at rz4
      linarith only [rz4]
    · change z 5 = p.r+p.s*z 3
      unfold G5 at rz5
      rw [z1] at rz5
      linarith only [rz5]
  obtain ⟨_,bound,positive,negative,t,pt,_,first,last⟩ := law.replace
  refine ⟨bound,?_,?_,(a+b)*t,mul_pos total pt,?_,?_⟩
  · rw [new0]
    exact positive
  · rw [new1]
    exact negative
  · rw [mul_assoc,← S0,new0,old0]
    exact mul_le_mul_of_nonneg_left first total.le
  · rw [mul_assoc,← S1,new1,old1]
    exact mul_le_mul_of_nonneg_left last total.le

open Lean Elab Command in
run_cmd do
  for decl in #[``replace1706] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon.System
