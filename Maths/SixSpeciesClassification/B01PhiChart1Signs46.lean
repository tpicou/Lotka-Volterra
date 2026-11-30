import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_46 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_46 f l x s v := by
  have hid : c95_46 f l x s v=((1+s)*((1+x)*((1+f)*((1+f)*(f*((f*((f*((f*((l*((x*((x*2)+4))+1))+((1+x)*((1+x)*2))))+((l*((l*(v*((x*((x*2)+4))+1)))+((x*((x*(2*((v*2)+3)))+(4*((v*2)+3))))+((v*3)+4))))+((1+x)*((1+x)*6)))))+((l*((l*(v*((x*((x*(2*((v*1)+2)))+(4*((v*1)+2))))+((v*1)+3))))+((x*((x*(2*((v*4)+3)))+(4*((v*4)+3))))+((v*7)+5))))+((1+x)*((1+x)*6)))))+((1+x)*((1+x)*(2*((l*((l*((1+v)*v))+((v*2)+1)))+1)))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b6, b7, b83, b9, c0_0, c10_1, c16_0, c17_1, c18_1, c19_1, c1_0, c22_1, c23_3, c24_0, c25_0, c26_2, c26_4, c27_2, c27_4, c30_2, c30_4, c31_1, c32_3, c33_0, c34_0, c35_0, c36_2, c36_4, c37_2, c37_4, c38_2, c38_4, c39_3, c40_3, c40_5, c40_6, c41_1, c42_1, c42_2, c43_1, c43_2, c44_1, c44_2, c46_1, c47_4, c48_4, c49_4, c50_4, c58_5, c5_0, c68_1, c69_1, c70_1, c71_1, c72_1, c73_1, c74_1, c74_2, c75_0, c76_2, c76_4, c77_2, c77_4, c78_15, c78_16, c79_1, c79_2, c80_1, c80_2, c81_1, c81_2, c82_31, c87_1, c88_9, c89_9, c8_0, c90_9, c91_9, c92_9, c93_35, c94_35, c95_46]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
