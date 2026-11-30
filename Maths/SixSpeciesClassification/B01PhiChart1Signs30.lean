import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_30 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_30 f l x s v := by
  have hid : c95_30 f l x s v=((1+x)*((1+f)*(f^2*((f*((f*((f*((1+l)*((l*((1+s)*((1+x)*2)))+(s*((x*2)+1)))))+((l*((l*((l*((1+s)*((1+x)*(v*2))))+((x*(2*((s*((v*4)+3))+((v*2)+3))))+((s*((v*7)+6))+((v*5)+6)))))+((x*(6*((s*((v*1)+2))+1)))+((s*((v*4)+9))+((v*1)+6)))))+(s*(3*((x*2)+1))))))+((l*((l*((l*(v*((x*(2*((s*((1+v)*2))+((v*1)+2))))+((s*((1+v)*4))+((v*3)+4)))))+((x*(2*((s*((v*((v*3)+8))+3))+((v*4)+3))))+((s*((v*((v*5)+14))+6))+(2*((v*((v*1)+5))+3))))))+((x*(6*((s*((1+v)*2))+1)))+((s*((v*8)+9))+(2*((v*1)+3))))))+(s*(3*((x*2)+1))))))+((l*((l*((l*((1+v)*(v*((x*(2*((s*(1+v))+1)))+((s*((1+v)*2))+((v*1)+2))))))+((x*(2*((s*((1+v)*((v*3)+1)))+((v*2)+1))))+((s*((1+v)*((v*5)+2)))+((v*((v*2)+5))+2)))))+((x*(2*((s*((v*3)+2))+1)))+((s*((v*4)+3))+((v*1)+2)))))+(s*((x*2)+1))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b28, b29, b3, b4, b6, b7, b9, c0_0, c10_0, c16_0, c17_1, c18_0, c18_1, c19_0, c19_1, c22_0, c22_1, c23_0, c23_2, c26_0, c26_3, c27_0, c27_3, c30_0, c30_3, c39_1, c39_3, c40_1, c40_5, c42_1, c43_1, c44_1, c63_0, c72_1, c73_1, c74_1, c75_0, c76_0, c76_3, c77_0, c77_3, c78_10, c79_1, c80_1, c81_1, c82_20, c8_0, c95_30]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
