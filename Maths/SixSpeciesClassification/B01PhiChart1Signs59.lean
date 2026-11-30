import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_59 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_59 f l x s v := by
  have hid : c95_59 f l x s v=((1+x)*((1+x)*((1+f)*(f*((f*((f*((f*((f*((1+l)*((x*1)+2)))+((l*((l*(v*(2*((x*1)+2))))+((x*((v*3)+4))+((v*6)+7))))+((x*4)+7))))+((l*((l*((l*(v^2*((x*1)+2)))+(v*((x*(3*((v*1)+2)))+(2*((v*3)+5))))))+(3*((x*((v*3)+2))+((v*5)+3)))))+(3*((x*2)+3)))))+((l*((l*((l*(v^2*((x*((v*1)+2))+((v*2)+3))))+(v*((x*((1+v)*6))+((v*9)+8)))))+((x*((v*9)+4))+((v*12)+5))))+((x*4)+5))))+((1+x)*((l*((l*((l*((1+v)*v^2))+(v*((v*3)+2))))+((v*3)+1)))+1))))))) := by
    dsimp only [b11, b13, b14, b15, b2, b3, b4, b7, b9, c0_0, c10_1, c16_0, c17_1, c18_1, c19_1, c1_0, c22_1, c23_3, c26_4, c27_4, c30_4, c31_1, c32_3, c36_4, c37_4, c38_4, c39_3, c40_5, c40_6, c41_1, c42_1, c42_2, c43_1, c43_2, c44_1, c44_2, c68_1, c69_1, c70_1, c71_1, c72_1, c73_1, c74_1, c74_2, c75_0, c76_4, c77_4, c78_20, c78_21, c79_1, c79_2, c80_1, c80_2, c81_1, c81_2, c82_40, c8_0, c95_59]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
