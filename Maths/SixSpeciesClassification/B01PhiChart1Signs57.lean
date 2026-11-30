import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_57 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_57 f l x s v := by
  have hid : c95_57 f l x s v=((1+x)*((1+x)*((1+f)*((f*((f*((f*((f*((f*((x*4)+3))+((l*(v*(3*((x*4)+3))))+(5*((x*((v*1)+4))+((v*1)+3))))))+((l*((l*(v^2*(3*((x*4)+3))))+(v*(3*((x*((v*5)+16))+((v*5)+12))))))+((x*((v*((v*1)+20))+40))+(2*((v*((v*1)+10))+15))))))+((l*((l*((l*(v^3*((x*4)+3)))+(v^2*(3*((x*((v*5)+12))+((v*5)+9))))))+(v*(3*((x*((v*((v*1)+15))+24))+((v*((v*2)+15))+18))))))+((x*((v*((v*3)+30))+40))+(6*((v*((v*1)+5))+5))))))+((l*((l*((l*(v^3*((x*((v*5)+8))+((v*5)+6))))+(v^2*(3*((x*((v*((v*1)+10))+12))+((v*((v*2)+10))+9))))))+(v*(3*((x*((v*((v*2)+15))+16))+((v*((v*4)+15))+12))))))+((x*((v*((v*3)+20))+20))+((v*((v*6)+20))+15)))))+((1+v)*((l*((l*((l*(v^3*((x*((v*1)+4))+((v*2)+3))))+(v^2*(3*((x*((v*1)+4))+((v*2)+3))))))+(v*(3*((x*((v*1)+4))+((v*2)+3))))))+((x*((v*1)+4))+((v*2)+3)))))))) := by
    dsimp only [b11, b13, b14, b15, b2, b3, b4, b59, b66, b67, b7, b83, b9, c0_0, c10_0, c10_1, c17_0, c18_1, c19_1, c1_0, c22_1, c23_2, c23_3, c26_3, c26_4, c27_3, c27_4, c30_3, c30_4, c31_0, c31_1, c32_2, c32_3, c36_3, c36_4, c37_3, c37_4, c38_3, c38_4, c39_2, c40_4, c40_6, c60_0, c61_0, c62_0, c63_0, c63_1, c64_0, c64_1, c65_0, c65_2, c68_0, c68_1, c69_0, c69_1, c70_0, c70_1, c71_0, c71_1, c72_0, c73_0, c74_0, c74_2, c76_3, c76_4, c84_19, c84_21, c85_0, c85_2, c86_39, c93_44, c94_44, c95_57]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
