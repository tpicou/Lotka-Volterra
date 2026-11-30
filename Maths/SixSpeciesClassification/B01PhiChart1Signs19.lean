import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_19 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_19 f l x s v := by
  have hid : c95_19 f l x s v=((1+s)*((1+x)*((1+f)*((1+f)*((1+f)*(f*((f*((f*((l*((l*((1+s)*((1+x)*((1+x)*2))))+((1+x)*((x*(2*((s*2)+1)))+((s*4)+3)))))+((x*((x*(s*2))+((s*4)+1)))+(s*2))))+((l*((l*((1+x)*((x*(2*((s*((1+v)*2))+((v*1)+2))))+((s*((1+v)*4))+((v*3)+4)))))+((x*((x*(4*((s*((v*1)+2))+1)))+(2*((s*(4*((v*1)+2)))+((v*1)+5)))))+((s*(4*((v*1)+2)))+((v*1)+6)))))+((x*((x*(s*4))+(2*((s*4)+1))))+((s*4)+1)))))+((1+x)*((l*((l*((1+v)*((x*(2*((s*(1+v))+1)))+((s*((1+v)*2))+((v*1)+2)))))+((x*(2*((s*((1+v)*2))+1)))+((s*((1+v)*4))+((v*2)+3)))))+((x*(s*2))+((s*2)+1))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b3, b4, b45, b6, b7, b83, b9, c10_1, c16_0, c17_1, c18_0, c19_0, c1_0, c22_0, c23_1, c24_0, c25_0, c26_1, c26_2, c27_1, c27_2, c30_1, c30_2, c31_1, c32_1, c33_0, c34_0, c35_0, c36_1, c36_2, c37_1, c37_2, c38_1, c38_2, c39_1, c40_1, c40_2, c40_3, c41_1, c42_1, c42_2, c43_1, c43_2, c44_1, c44_2, c46_0, c47_1, c48_1, c49_1, c50_1, c58_1, c5_0, c63_1, c68_1, c69_1, c70_1, c71_1, c72_1, c73_1, c74_1, c74_2, c75_0, c76_1, c76_2, c77_1, c77_2, c78_6, c78_7, c79_1, c79_2, c80_1, c80_2, c81_1, c81_2, c82_13, c87_1, c88_2, c89_2, c8_0, c90_2, c91_2, c92_2, c93_14, c94_14, c95_19]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
