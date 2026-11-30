import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_39 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_39 f l x s v := by
  have hid : c95_39 f l x s v=((1+x)*((1+x)*((1+f)*((1+f)*(f*((f*((f*((f*((1+l)*((l*((1+s)*((1+x)*2)))+((x*(s*2))+((s*2)+1)))))+((l*((l*((l*((1+s)*((1+x)*(v*2))))+(2*((x*((s*((v*4)+3))+((v*2)+3)))+((s*((v*4)+3))+((1+v)*3))))))+(3*((x*(2*((s*((v*1)+2))+1)))+((s*(2*((v*1)+2)))+((v*1)+3))))))+(3*((x*(s*2))+((s*2)+1))))))+((l*((l*((l*(v*((x*(2*((s*((1+v)*2))+((v*1)+2))))+((s*((1+v)*4))+((v*3)+4)))))+((x*(2*((s*((v*((v*3)+8))+3))+((v*4)+3))))+((s*(2*((v*((v*3)+8))+3)))+(3*((v*((v*1)+4))+2))))))+(3*((x*(2*((s*((1+v)*2))+1)))+((s*((1+v)*4))+((v*2)+3))))))+(3*((x*(s*2))+((s*2)+1))))))+((l*((l*((l*((1+v)*(v*((x*(2*((s*(1+v))+1)))+((s*((1+v)*2))+((v*1)+2))))))+((x*(2*((s*((1+v)*((v*3)+1)))+((v*2)+1))))+((s*((1+v)*(2*((v*3)+1))))+((v*((v*3)+6))+2)))))+((x*(2*((s*((v*3)+2))+1)))+((s*(2*((v*3)+2)))+((1+v)*3)))))+((x*(s*2))+((s*2)+1))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b3, b4, b6, b7, b9, c0_0, c10_1, c18_0, c18_1, c19_0, c19_1, c1_0, c22_0, c22_1, c23_1, c23_3, c26_1, c26_4, c27_1, c27_4, c30_1, c30_4, c31_1, c32_1, c32_3, c36_1, c36_4, c37_1, c37_4, c38_1, c38_4, c40_2, c40_6, c41_1, c42_2, c43_2, c44_2, c63_1, c68_1, c69_1, c70_1, c71_1, c74_2, c75_0, c76_1, c76_4, c77_1, c77_4, c78_13, c79_2, c80_2, c81_2, c82_26, c8_0, c95_39]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
