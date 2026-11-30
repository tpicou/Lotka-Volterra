import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_60 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_60 f l x s v := by
  have hid : c95_60 f l x s v=((1+x)*((1+x)*((1+x)*((1+f)*((1+f)*((f*((f*((f*((f*1)+((l*(v*3))+((v*1)+4))))+(3*((l*((l*v^2)+(v*((v*1)+3))))+((v*1)+2)))))+((l*((l*((l*v^3)+(v^2*(3*((v*1)+2)))))+(v*(3*((v*2)+3)))))+((v*3)+4))))+((1+v)*((l*((l*((l*v^3)+(v^2*3)))+(v*3)))+1)))))))) := by
    dsimp only [b11, b13, b14, b15, b2, b3, b4, b7, b83, b9, c0_0, c10_1, c18_1, c19_1, c1_0, c22_1, c23_3, c26_4, c27_4, c30_4, c31_1, c32_3, c36_4, c37_4, c38_4, c40_6, c63_1, c64_1, c65_2, c68_1, c69_1, c70_1, c71_1, c74_2, c76_4, c84_21, c85_2, c86_41, c93_46, c94_46, c95_60]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
