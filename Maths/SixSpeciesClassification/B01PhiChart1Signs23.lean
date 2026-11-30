import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_23 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_23 f l x s v := by
  have hid : c95_23 f l x s v=((1+s)*((1+s)*((1+x)*((1+f)*((1+f)*((f*((f*((f*((f*(x*((l*((x*2)+1))+((x*3)+2))))+((l*((x*((x*(2*((v*2)+3)))+((v*3)+5)))+1))+(2*((x*((x*((v*1)+5))+((v*1)+5)))+1)))))+((l*((x*((x*((v*((v*2)+9))+6))+((v*((v*2)+11))+7)))+((v*3)+2)))+((x*((x*((v*5)+12))+((v*7)+16)))+((v*2)+5)))))+((1+x)*((l*((x*((v*((v*3)+6))+2))+((v*((v*2)+4))+1)))+((x*(2*((v*2)+3)))+((v*3)+4))))))+((1+v)*((1+x)*((1+x)*((l*v)+1)))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b59, b6, b66, b67, b7, b83, b9, c10_0, c16_0, c17_0, c17_1, c24_0, c25_0, c26_2, c27_2, c30_2, c33_0, c34_0, c35_0, c36_2, c37_2, c38_2, c40_3, c41_0, c42_0, c43_0, c44_0, c5_0, c60_1, c61_1, c62_1, c65_1, c68_0, c69_0, c70_0, c71_0, c72_0, c72_1, c73_0, c73_1, c74_0, c74_1, c75_0, c76_2, c77_2, c78_8, c79_0, c80_0, c81_0, c82_15, c84_8, c85_1, c86_16, c8_0, c93_18, c94_18, c95_23]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
