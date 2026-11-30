import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_23 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_23 f g l u s := by
  have hid : c81_23 f g l u s=((1+s)*((1+u)*((1+f)*((1+f)*((f*((f*((f*((l*((1+s)*((1+u)*((u*1)+2))))+(2*((u*((u*s)+((s*3)+1)))+(s*2)))))+((g*(l*((u*((u*((s*2)+1))+((s*5)+2)))+(s*4))))+(2*((l*((1+s)*((1+u)*((u*2)+3))))+((u*((u*((s*4)+1))+((s*10)+3)))+(s*6)))))))+((g*((l*((u*((u*((s*7)+4))+((s*14)+5)))+(s*8)))+((1+u)*(s*(u*2)))))+((l*((1+s)*((1+u)*((u*5)+6))))+(2*((u*((u*((s*5)+2))+((s*11)+3)))+(s*6)))))))+((1+u)*((g*((g*(s*(u*(l*2))))+((l*((u*((s*5)+3))+(s*4)))+(s*(u*2)))))+(2*((l*((1+s)*(1+u)))+((u*((s*2)+1))+(s*2))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b3, b4, b44, b5, b7, b9, c10_1, c16_0, c17_0, c17_1, c18_0, c19_0, c19_1, c1_0, c22_0, c22_1, c23_2, c23_3, c24_0, c25_0, c26_2, c26_3, c26_4, c27_2, c27_3, c27_4, c31_2, c31_3, c31_4, c32_1, c33_2, c33_3, c34_2, c34_3, c34_4, c35_2, c35_3, c35_4, c36_2, c36_3, c36_4, c39_2, c39_3, c39_4, c40_1, c41_1, c42_1, c43_1, c45_0, c46_1, c47_1, c48_3, c49_3, c50_3, c51_3, c52_3, c53_3, c54_3, c55_4, c56_4, c57_4, c58_4, c61_2, c61_3, c62_2, c62_3, c63_2, c63_3, c65_2, c65_3, c66_2, c66_3, c67_2, c67_3, c68_1, c69_2, c69_3, c6_0, c70_2, c70_3, c70_4, c71_11, c71_12, c72_2, c72_3, c73_23, c74_0, c75_0, c76_4, c77_4, c78_4, c79_4, c80_4, c81_23, c8_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
