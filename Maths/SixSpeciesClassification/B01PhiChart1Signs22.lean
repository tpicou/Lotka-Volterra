import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_22 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_22 f l x s v := by
  have hid : c95_22 f l x s v=((1+s)*((1+s)*((1+x)*((1+f)*((1+f)*((f*((f*((f*((f*(x*((x*2)+1)))+((l*(v*(x*((x*2)+1))))+((x*((x*((v*3)+8))+(2*((v*1)+3))))+1))))+((l*(v*((x*((x*(3*((v*1)+2)))+((v*2)+5)))+1)))+((x*((x*((v*((v*1)+9))+12))+((v*((v*1)+9))+12)))+((v*2)+3)))))+((l*(v*((x*((x*((v*((v*1)+6))+6))+((v*((v*1)+7))+7)))+((1+v)*2))))+((x*((x*((v*((v*2)+9))+8))+((v*((v*3)+12))+10)))+((1+v)*((v*1)+3))))))+((1+v)*((1+x)*((l*(v*((x*((v*1)+2))+(1+v))))+((x*((v*1)+2))+(1+v))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b59, b6, b66, b67, b7, b83, b9, c10_0, c17_0, c24_0, c25_0, c26_2, c27_2, c30_2, c33_0, c34_0, c35_0, c36_2, c37_2, c38_2, c40_3, c5_0, c60_0, c61_0, c62_0, c63_0, c64_0, c65_0, c68_0, c69_0, c70_0, c71_0, c72_0, c73_0, c74_0, c76_2, c84_8, c85_0, c86_15, c93_17, c94_17, c95_22]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
