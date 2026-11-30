import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_47 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_47 f l x s v := by
  have hid : c95_47 f l x s v=((1+s)*((1+x)*((1+x)*((1+f)*((f*((f*((f*((f*((f*((x*2)+1))+((l*(v*((x*4)+1)))+((x*(2*((v*1)+5)))+((v*1)+6)))))+((l*((l*(v^2*(x*2)))+(v*((x*(4*((v*1)+4)))+((v*1)+7)))))+(2*((x*(2*((v*2)+5)))+((v*3)+7))))))+((l*((l*(v^2*(2*((x*((v*1)+3))+1))))+(v*((x*(12*((v*1)+2)))+((v*8)+15)))))+((x*(4*((v*3)+5)))+((v*((v*1)+12))+16)))))+((l*((l*(v^2*((x*(2*((v*2)+3)))+((v*3)+4))))+(v*((x*(4*((v*3)+4)))+((v*((v*2)+13))+13)))))+((x*(2*((v*4)+5)))+((v*((v*2)+10))+9)))))+((1+v)*((l*((l*(v^2*((x*2)+((v*1)+2))))+(v*(2*((x*2)+((v*1)+2))))))+((x*2)+((v*1)+2))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b51, b52, b53, b54, b55, b56, b6, b7, b83, b9, c0_0, c10_1, c17_0, c18_1, c19_1, c1_0, c22_1, c23_3, c24_0, c25_0, c26_2, c26_4, c27_2, c27_4, c30_2, c30_4, c31_1, c32_3, c33_0, c34_0, c35_0, c36_2, c36_4, c37_2, c37_4, c38_2, c38_4, c40_3, c40_6, c41_1, c42_2, c43_2, c44_2, c46_1, c47_5, c48_5, c49_5, c50_5, c57_4, c58_6, c5_0, c63_1, c64_1, c65_2, c68_1, c69_1, c70_1, c71_1, c74_2, c76_2, c76_4, c84_16, c85_2, c86_32, c87_0, c88_10, c89_10, c90_10, c91_10, c92_10, c93_36, c94_36, c95_47]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
