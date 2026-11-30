import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_25 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_25 f l x s v := by
  have hid : c95_25 f l x s v=((1+s)*((1+s)*((1+x)*((1+f)*((1+f)*((f*((f*((f*((f*((1+x)*x))+((l*(v*x^2))+((1+x)*((x*((v*1)+4))+1)))))+((l*(v*((x*((x*((v*1)+3))+2))+1)))+((1+x)*((x*(3*((v*1)+2)))+((v*2)+3))))))+((l*(v*((x*((x*((v*2)+3))+((v*3)+4)))+((1+v)*2))))+((1+x)*((x*((v*3)+4))+((1+v)*((v*1)+3)))))))+((1+v)*((1+x)*((l*(v*((x*1)+(1+v))))+((x*1)+(1+v))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b51, b52, b53, b54, b55, b56, b6, b7, b83, b9, c10_1, c17_0, c1_0, c24_0, c25_0, c26_2, c27_2, c30_2, c33_0, c34_0, c35_0, c36_2, c37_2, c38_2, c40_3, c57_2, c58_3, c5_0, c63_1, c64_1, c65_2, c68_1, c69_1, c70_1, c71_1, c74_2, c76_2, c84_8, c85_2, c86_17, c87_0, c88_5, c89_5, c90_5, c91_5, c92_5, c93_19, c94_19, c95_25]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
