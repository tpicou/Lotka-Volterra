import Maths.SixSpeciesClassification.Hybrid.FilteredSystem
import Maths.SixSpeciesClassification.Hybrid.FilteredVariant1723

/-! Substitute formal face 54 for the weighted pair 50 and 58.
The second face can have zero weight. The first weight is positive. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon.System
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem replace1723 (p : System)
    (h : p.a ≤ 0 ∧ p.d = 0 ∧ p.e ≤ 0 ∧ p.h ≤ 0 ∧ p.l ≤ 0 ∧ 0 ≤ p.m)
    {x y z : Pop} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (x0 : x 0 = 1) (x2 : x 2 = 1) (x3 : x 3 = 1)
    (y0 : y 0 = 1) (y2 : y 2 = 1)
    (z0 : z 0 = 1) (z3 : z 3 = 1)
    (rx1 : p.G1 x = 0) (rx4 : p.G4 x = 0) (rx5 : p.G5 x = 0)
    (ry1 : p.G1 y = 0) (ry3 : p.G3 y = 0) (ry4 : p.G4 y = 0) (ry5 : p.G5 y = 0)
    (rz1 : p.G1 z = 0) (rz2 : p.G2 z = 0) (rz4 : p.G4 z = 0) (rz5 : p.G5 z = 0)
    (ifY : 0 < b → y 3 < 1)
    (m2 : a*p.G2 x + b*p.G2 y ≤ 0)
    (m0 : a*p.G0 x + b*p.G0 y < 0) :
    z 5 < 1 ∧ 0 < p.G3 z ∧ p.G0 z < 0 ∧
    ∃ t : ℝ, 0 < t ∧ t*p.G0 z ≤ a*p.G0 x + b*p.G0 y ∧
      t*p.G3 z ≤ a*p.G3 x + b*p.G3 y := by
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
  have v0 : v 0 = 1 := by
    dsimp only [v]
    rw [x0,y0,mul_one,mul_one,div_self total.ne']
  have v2 : v 2 = 1 := by
    dsimp only [v]
    rw [x2,y2,mul_one,mul_one,div_self total.ne']
  have r1 : p.G1 v = 0 := by
    apply mul_left_cancel₀ total.ne'
    rw [S1,rx1,ry1,mul_zero,mul_zero,add_zero,mul_zero]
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
  have loss : p.G0 v < 0 := by
    apply lt_of_mul_lt_mul_left _ total.le
    rw [S0,mul_zero]
    exact m0
  let q : FilteredVariant1723.Data :=
    ⟨-p.a,p.f,p.g,-p.e,-p.h,p.u,p.v,-p.l,p.b,p.c,p.r,p.s,p.m,
     v 1,v 3,v 4,v 5,z 1,z 2,z 4,z 5⟩
  have old0 : p.G0 v = q.old0 := by
    simp only [G0,v0,v2,sd,zero_mul,mul_one,FilteredVariant1723.Data.old0,q]
    ring
  have old3 : p.G3 v = q.old3 := rfl
  have new0 : p.G0 z = q.new0 := by
    simp only [G0,z0,sd,zero_mul,FilteredVariant1723.Data.new0,q]
    ring
  have new3 : p.G3 z = q.new3 := by
    simp only [G3,z3,FilteredVariant1723.Data.new3,q]
  have signs := neg_nonneg.mpr sl
  have avg : 0 < q.x3 ∧ q.x3 ≤ 1 := by
    apply FilteredVariant1723.average (z1 := y 1) (z3 := y 3) (z4 := y 4) (z5 := y 5)
      p.f0 p.g0 p.u0 p.v0 signs p.b0 p.c0 p.r0 p.s0 sm ha hb
    · change (a+b)*v 3 = a+b*y 3
      rw [mass,x3,mul_one]
    intro live
    change y 3 < 1 ∧ y 1 = p.f*y 4-p.g*y 5 ∧ y 3 = p.u*y 1+p.v*y 4 ∧
      y 4 = p.m+(-p.l)-p.b*y 3-p.c*y 5 ∧ y 5 = p.r*y 1+p.s*y 3
    unfold G1 at ry1
    unfold G3 at ry3
    unfold G4 at ry4
    unfold G5 at ry5
    rw [y0,y2] at ry4
    exact ⟨ifY live,by linarith only [ry1],by linarith only [ry3],
      by linarith only [ry4],by linarith only [ry5]⟩
  have law : FilteredVariant1723.Law q := by
    refine ⟨neg_nonneg.mpr sa,p.f0,p.g0,neg_nonneg.mpr se,neg_nonneg.mpr sh,
      p.u0,p.v0,signs,p.b0,p.c0,p.r0,p.s0,sm,avg.1,avg.2,old0 ▸ loss,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change -p.e+1+(-p.h)*v 5 ≤ 0
      unfold G2 at mean
      rw [v0,v2] at mean
      linarith only [mean]
    · change v 1 = p.f*v 4-p.g*v 5
      unfold G1 at r1
      linarith only [r1]
    · change v 4 = p.m+(-p.l)-p.b*v 3-p.c*v 5
      unfold G4 at r4
      rw [v0,v2] at r4
      linarith only [r4]
    · change v 5 = p.r*v 1+p.s*v 3
      unfold G5 at r5
      linarith only [r5]
    · change z 1 = p.f*z 4-p.g*z 5
      unfold G1 at rz1
      linarith only [rz1]
    · change -p.e+z 2+(-p.h)*z 5 = 0
      unfold G2 at rz2
      rw [z0] at rz2
      linarith only [rz2]
    · change z 4 = p.m+(-p.l)*z 2-p.b-p.c*z 5
      unfold G4 at rz4
      rw [z0,z3] at rz4
      linarith only [rz4]
    · change z 5 = p.r*z 1+p.s
      unfold G5 at rz5
      rw [z3] at rz5
      linarith only [rz5]
  obtain ⟨_,bound,positive,negative,t,pt,_,first,last⟩ := law.replace
  refine ⟨bound,?_,?_,(a+b)*t,mul_pos total pt,?_,?_⟩
  · rw [new3]
    exact positive
  · rw [new0]
    exact negative
  · rw [mul_assoc,← S0,new0,old0]
    exact mul_le_mul_of_nonneg_left first total.le
  · rw [mul_assoc,← S3,new3,old3]
    exact mul_le_mul_of_nonneg_left last total.le

open Lean Elab Command in
run_cmd do
  for decl in #[``replace1723] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon.System
