import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_26 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_26 f l x s v := by
  have hid : c95_26 f l x s v=((1+s)*((1+s)*((1+x)*((1+f)*((1+f)*(f*((f*((f*((f*(x*((l*x)+(1+x))))+((l*((x*((x*((v*1)+3))+2))+1))+((1+x)*((x*3)+2)))))+((l*((x*((x*((v*2)+3))+((v*3)+4)))+((1+v)*2)))+((1+x)*((x*3)+((v*1)+4))))))+((1+x)*((l*((1+v)*((x*1)+(1+v))))+((x*1)+((v*1)+2))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b51, b52, b53, b54, b55, b56, b6, b7, b83, b9, c10_1, c16_0, c17_1, c1_0, c24_0, c25_0, c26_2, c27_2, c30_2, c33_0, c34_0, c35_0, c36_2, c37_2, c38_2, c40_3, c41_1, c42_2, c43_2, c44_2, c57_2, c58_3, c5_0, c68_1, c69_1, c70_1, c71_1, c74_2, c75_0, c76_2, c77_2, c78_8, c79_2, c80_2, c81_2, c82_17, c87_1, c88_6, c89_6, c8_0, c90_6, c91_6, c92_6, c93_20, c94_20, c95_26]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
