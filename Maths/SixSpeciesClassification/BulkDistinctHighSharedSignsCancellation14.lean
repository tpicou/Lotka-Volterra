import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_52 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_52 f g l u s := by
  have hid : c81_52 f g l u s=((1+s)*((1+u)*((1+u)*((1+f)*((1+f)*((f*((f*((f*(2*((u*1)+2)))+((g*(l*((u*1)+4)))+(4*((u*2)+3)))))+((g*((l*((u*5)+8))+(u*2)))+(2*((u*5)+6)))))+(2*((g*((g*(u*l))+((l*((1+u)*2))+u)))+((1+u)*2))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b5, b7, b9, c0_0, c10_1, c16_0, c17_0, c17_1, c18_1, c19_2, c19_3, c1_0, c22_2, c22_3, c23_6, c23_7, c24_0, c25_0, c26_4, c26_7, c26_8, c27_4, c27_7, c27_8, c31_4, c31_7, c31_8, c32_1, c33_6, c33_7, c34_4, c34_7, c34_8, c35_4, c35_7, c35_8, c36_4, c36_7, c36_8, c39_4, c39_7, c39_8, c40_1, c41_1, c42_1, c43_1, c45_1, c46_3, c47_3, c48_7, c49_7, c50_7, c51_8, c52_8, c53_8, c54_8, c55_12, c56_12, c57_12, c58_12, c61_2, c61_3, c62_2, c62_3, c63_2, c63_3, c65_2, c65_3, c66_2, c66_3, c67_2, c67_3, c6_0, c70_4, c70_7, c70_8, c71_25, c71_26, c72_2, c72_3, c73_52, c74_0, c75_0, c76_12, c77_12, c78_12, c79_12, c80_12, c81_52, c8_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
