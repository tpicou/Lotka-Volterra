import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_48 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_48 f l x s v := by
  have hid : c95_48 f l x s v=((1+s)*((1+x)*((1+x)*((1+f)*(f*((f*((f*((f*((f*((l*(x*2))+((x*2)+1)))+((l*((l*(v*(x*2)))+((x*(4*((v*1)+2)))+((v*1)+2))))+(2*((x*4)+3)))))+((l*((l*(v*(2*((x*((v*1)+3))+1))))+(2*((x*((1+v)*6))+((v*4)+3)))))+((x*12)+((v*1)+12)))))+((l*((l*(v*((x*(2*((v*2)+3)))+((v*3)+4))))+((x*(4*((v*3)+2)))+((v*((v*2)+13))+6))))+(2*((x*4)+((v*1)+5))))))+((l*((l*((1+v)*(v*((x*2)+((v*1)+2)))))+(2*((x*((v*2)+1))+((v*((v*1)+3))+1)))))+((x*2)+((v*1)+3))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b51, b52, b53, b54, b55, b56, b6, b7, b83, b9, c0_0, c10_1, c16_0, c17_1, c18_1, c19_1, c1_0, c22_1, c23_3, c24_0, c25_0, c26_2, c26_4, c27_2, c27_4, c30_2, c30_4, c31_1, c32_3, c33_0, c34_0, c35_0, c36_2, c36_4, c37_2, c37_4, c38_2, c38_4, c40_3, c40_6, c41_1, c42_2, c43_2, c44_2, c46_1, c47_5, c48_5, c49_5, c50_5, c57_4, c58_6, c5_0, c68_1, c69_1, c70_1, c71_1, c74_2, c75_0, c76_2, c76_4, c77_2, c77_4, c78_16, c79_2, c80_2, c81_2, c82_32, c87_1, c88_11, c89_11, c8_0, c90_11, c91_11, c92_11, c93_37, c94_37, c95_48]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
