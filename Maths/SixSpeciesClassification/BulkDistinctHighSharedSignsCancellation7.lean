import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_20 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_20 f g l u s := by
  have hid : c81_20 f g l u s=((1+s)*((1+f)*((1+f)*((f*((f*((f*((l*((1+s)*((1+u)*((1+u)*(2*((u*1)+2))))))+((u*((u*((u*(s*4))+((s*16)+3)))+(2*((s*11)+2))))+(s*10))))+((g*((l*((u*((u*((u*(3*((s*2)+1)))+(11*((s*2)+1))))+((s*28)+11)))+(2*((s*6)+1))))+((1+u)*(2*((u*((u*(s*2))+((s*4)+1)))+(s*2))))))+((l*((1+s)*((1+u)*((1+u)*(4*((u*2)+3))))))+((u*((u*((u*(3*((s*5)+1)))+((s*56)+13)))+((s*71)+12)))+(s*30))))))+((g*((g*((1+u)*(l*((u*((u*((s*4)+1))+(2*((s*4)+1))))+(s*4)))))+((l*((u*((u*((u*((s*18)+11))+(2*((s*29)+15))))+(8*((s*8)+3))))+(4*((s*6)+1))))+((1+u)*((u*((u*((s*11)+2))+(4*((s*5)+1))))+(s*8))))))+((l*((1+s)*((1+u)*((1+u)*(2*((u*5)+6))))))+((u*((u*((u*(6*((s*3)+1)))+((s*64)+17)))+(4*((s*19)+3))))+(s*30))))))+((1+u)*((g*((g*(l*((u*((u*((s*8)+3))+(2*((s*6)+1))))+(s*4))))+((l*((u*((u*(4*((s*3)+2)))+((s*24)+11)))+(2*((s*6)+1))))+((u*((u*((s*7)+2))+(2*((s*6)+1))))+(s*4)))))+((l*((1+s)*((1+u)*((1+u)*4))))+((u*((u*((s*7)+3))+((s*17)+4)))+(s*10))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b28, b29, b3, b30, b37, b4, b44, b5, b59, b60, b64, b7, b9, c10_0, c10_1, c16_0, c17_0, c17_1, c18_0, c19_0, c19_1, c1_0, c22_0, c22_1, c23_0, c23_1, c23_2, c23_3, c24_0, c25_0, c26_0, c26_1, c26_2, c26_3, c26_4, c27_0, c27_1, c27_2, c27_3, c27_4, c31_0, c31_1, c31_2, c31_3, c31_4, c32_0, c32_1, c33_0, c33_1, c33_2, c33_3, c34_0, c34_1, c34_2, c34_3, c34_4, c35_0, c35_1, c35_2, c35_3, c35_4, c36_0, c36_1, c36_2, c36_3, c36_4, c38_0, c38_1, c39_0, c39_1, c39_2, c39_3, c39_4, c40_0, c40_1, c41_0, c41_1, c42_0, c43_0, c45_0, c46_0, c47_0, c48_1, c49_1, c50_1, c51_1, c52_1, c53_1, c54_1, c55_1, c56_1, c57_1, c58_1, c61_0, c61_1, c61_2, c61_3, c62_0, c62_1, c62_2, c62_3, c63_0, c63_1, c63_2, c63_3, c65_0, c65_1, c65_2, c65_3, c66_0, c66_1, c66_2, c66_3, c67_0, c67_1, c67_2, c67_3, c68_0, c68_1, c69_0, c69_1, c69_2, c69_3, c6_0, c70_0, c70_1, c70_2, c70_3, c70_4, c71_10, c71_11, c71_12, c71_9, c72_0, c72_1, c72_2, c72_3, c73_20, c74_0, c75_0, c76_1, c77_1, c78_1, c79_1, c80_1, c81_20, c8_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
