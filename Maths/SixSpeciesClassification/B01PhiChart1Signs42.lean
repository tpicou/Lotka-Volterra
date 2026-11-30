import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_42 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c95_42 f l x s v := by
  have hid : c95_42 f l x s v=((1+s)*((1+x)*((1+f)*(f*((f*((f*((f*((f*((l*((x*((x*2)+5))+2))+((x*((x*2)+6))+3)))+((l*((l*(v*((x*((x*2)+5))+2)))+((x*((x*(4*((v*1)+2)))+((v*14)+19)))+((1+v)*8))))+((x*((x*8)+((v*3)+23)))+(3*((v*1)+4))))))+((l*((l*(v*((x*((x*(2*((v*1)+3)))+(2*((v*4)+7))))+((v*5)+6))))+((x*((x*((1+v)*12))+(3*((v*((v*2)+13))+9))))+((v*((v*6)+23))+12))))+((x*((x*12)+((v*8)+33)))+(2*((v*4)+9))))))+((l*((l*(v*((x*((x*(2*((v*2)+3)))+((v*((v*3)+14))+13)))+((1+v)*(3*((v*1)+2))))))+((x*((x*(4*((v*3)+2)))+((v*((v*10)+36))+17)))+(2*((v*((v*5)+11))+4)))))+((x*((x*8)+(7*((v*1)+3))))+((v*7)+12)))))+((1+x)*((l*((l*((1+v)*(v*(2*((x*1)+(1+v))))))+((x*(2*((v*2)+1)))+((v*((v*4)+7))+2))))+((x*2)+((v*2)+3))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b59, b6, b66, b67, b7, b83, b9, c0_0, c10_0, c16_0, c17_0, c17_1, c18_1, c19_1, c22_1, c23_2, c24_0, c25_0, c26_2, c26_3, c27_2, c27_3, c30_2, c30_3, c31_0, c32_2, c33_0, c34_0, c35_0, c36_2, c36_3, c37_2, c37_3, c38_2, c38_3, c39_2, c39_3, c40_3, c40_4, c40_5, c41_0, c42_0, c42_1, c43_0, c43_1, c44_0, c44_1, c5_0, c60_1, c61_1, c62_1, c65_1, c68_0, c69_0, c70_0, c71_0, c72_0, c72_1, c73_0, c73_1, c74_0, c74_1, c75_0, c76_2, c76_3, c77_2, c77_3, c78_14, c78_15, c79_0, c79_1, c80_0, c80_1, c81_0, c81_1, c82_28, c84_15, c85_1, c86_29, c8_0, c93_32, c94_32, c95_42]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
