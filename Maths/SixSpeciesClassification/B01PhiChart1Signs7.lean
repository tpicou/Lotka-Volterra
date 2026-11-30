import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_7 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_7 f l x s v := by
  have hid : c95_7 f l x s v=((1+x)*((1+f)*(f^2*((f*((f*((f*((1+l)*((l*((l*((1+s)*((1+s)*(1+x))))+((1+s)*((x*(s*2))+((s*2)+1)))))+(s*((x*s)+(1+s))))))+((l*((l*((l*((1+s)*((x*((s*((1+v)*3))+((v*1)+3)))+((s*((1+v)*3))+((v*2)+3)))))+((x*((s*((s*(3*((v*2)+3)))+(4*((v*1)+3))))+3))+((1+s)*((s*(3*((v*2)+3)))+(2*((v*1)+3)))))))+(3*((x*(s*((s*((v*1)+3))+2)))+((1+s)*((s*((v*1)+3))+1))))))+(s*(3*((x*s)+(1+s)))))))+((l*((l*((l*((x*((s*((s*((1+v)*((1+v)*3)))+((1+v)*(2*((v*1)+3)))))+((v*2)+3)))+((1+v)*((1+s)*((s*((1+v)*3))+((v*1)+3))))))+((x*((s*((s*((1+v)*(3*((v*1)+3))))+(4*((v*2)+3))))+3))+((1+s)*((s*((1+v)*(3*((v*1)+3))))+(2*((v*2)+3)))))))+(3*((x*(s*((s*((v*2)+3))+2)))+((1+s)*((s*((v*2)+3))+1))))))+(s*(3*((x*s)+(1+s)))))))+((l*((l*((l*((1+v)*((x*((s*((s*((1+v)*(1+v)))+((1+v)*2)))+1))+((1+v)*((1+s)*((s*(1+v))+1))))))+((x*((s*((s*((1+v)*((1+v)*3)))+((1+v)*4)))+1))+((1+v)*((1+s)*((s*((1+v)*3))+2))))))+((x*(s*((s*((1+v)*3))+2)))+((1+s)*((s*((1+v)*3))+1)))))+(s*((x*s)+(1+s)))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b3, b4, b6, b7, b9, c10_1, c16_0, c17_1, c18_0, c19_0, c1_0, c22_0, c23_1, c26_1, c27_1, c30_1, c39_1, c40_1, c42_1, c43_1, c44_1, c63_1, c72_1, c73_1, c74_1, c75_0, c76_1, c77_1, c78_3, c79_1, c80_1, c81_1, c82_5, c8_0, c95_7]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
