import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_49 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_49 f g l u s := by
  have hid : c81_49 f g l u s=((1+s)*((1+u)*((1+f)*((1+f)*((f*((f*((f*((u*((u*4)+13))+10))+((g*((l*((u*((u*3)+12))+10))+((1+u)*((1+u)*4))))+(2*((u*((u*8)+22))+15)))))+((g*((g*(l*((u*((u*3)+8))+4)))+((l*((u*((u*11)+30))+20))+((u*((u*11)+20))+8))))+((u*((u*20)+49))+30))))+((g*((g*(l*((u*((u*7)+12))+4)))+((l*((1+u)*(2*((u*4)+5))))+((u*((u*7)+12))+4))))+((1+u)*(2*((u*4)+5))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b37, b4, b5, b59, b60, b64, b7, b9, c0_0, c10_0, c10_1, c16_0, c17_0, c17_1, c18_1, c19_2, c19_3, c1_0, c22_2, c22_3, c23_4, c23_5, c23_6, c23_7, c24_0, c25_0, c26_4, c26_5, c26_6, c26_7, c26_8, c27_4, c27_5, c27_6, c27_7, c27_8, c31_4, c31_5, c31_6, c31_7, c31_8, c32_0, c32_1, c33_4, c33_5, c33_6, c33_7, c34_4, c34_5, c34_6, c34_7, c34_8, c35_4, c35_5, c35_6, c35_7, c35_8, c36_4, c36_5, c36_6, c36_7, c36_8, c38_2, c38_3, c39_4, c39_5, c39_6, c39_7, c39_8, c40_0, c40_1, c41_0, c41_1, c42_0, c43_0, c45_1, c46_2, c47_2, c48_5, c49_5, c50_5, c51_6, c52_6, c53_6, c54_6, c55_9, c56_9, c57_9, c58_9, c61_0, c61_1, c61_2, c61_3, c62_0, c62_1, c62_2, c62_3, c63_0, c63_1, c63_2, c63_3, c65_0, c65_1, c65_2, c65_3, c66_0, c66_1, c66_2, c66_3, c67_0, c67_1, c67_2, c67_3, c6_0, c70_4, c70_5, c70_6, c70_7, c70_8, c71_23, c71_24, c71_25, c71_26, c72_0, c72_1, c72_2, c72_3, c73_49, c74_0, c75_0, c76_9, c77_9, c78_9, c79_9, c80_9, c81_49, c8_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
