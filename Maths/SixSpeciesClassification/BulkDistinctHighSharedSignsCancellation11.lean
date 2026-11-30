import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_48 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_48 f g l u s := by
  have hid : c81_48 f g l u s=((1+s)*((1+u)*((1+f)*((f*((f*((f*((f*((u*((u*2)+7))+6))+((g*((l*((u*((u*3)+13))+12))+((1+u)*((1+u)*2))))+((u*((u*10)+31))+24))))+((g*((g*(l*((l*((u*((u*1)+6))+6))+((u*((u*3)+8))+4))))+((l*(2*((u*((u*7)+23))+18)))+((u*((u*7)+14))+6))))+(3*((u*((u*6)+17))+12)))))+((g*((g*((g*(l^2*((u*((u*1)+4))+2)))+(l*((l*((u*((u*5)+16))+12))+((u*((u*9)+20))+8)))))+((l*((u*((u*19)+53))+36))+(2*((u*((u*4)+8))+3)))))+((u*((u*14)+37))+24))))+((g*((g*((g*(l^2*((u*((u*3)+6))+2)))+(l*(2*((l*((1+u)*((u*2)+3)))+((u*((u*3)+6))+2))))))+((l*((1+u)*(4*((u*2)+3))))+((u*((u*3)+6))+2))))+((1+u)*(2*((u*2)+3)))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b37, b4, b5, b59, b60, b64, b7, b9, c0_0, c10_0, c10_1, c17_0, c18_1, c19_2, c1_0, c22_2, c23_4, c23_6, c24_0, c25_0, c26_4, c26_5, c26_7, c27_4, c27_5, c27_7, c31_4, c31_5, c31_7, c32_0, c32_1, c33_4, c33_6, c34_4, c34_5, c34_7, c35_4, c35_5, c35_7, c36_4, c36_5, c36_7, c38_2, c39_4, c39_5, c39_7, c40_0, c40_1, c41_0, c41_1, c42_0, c43_0, c45_1, c46_2, c47_2, c48_4, c49_4, c50_4, c51_5, c52_5, c53_5, c54_5, c55_8, c56_8, c57_8, c58_8, c61_0, c61_2, c62_0, c62_2, c63_0, c63_2, c65_0, c65_2, c66_0, c66_2, c67_0, c67_2, c6_0, c70_4, c70_5, c70_7, c71_23, c71_25, c72_0, c72_2, c73_48, c74_0, c75_0, c76_8, c77_8, c78_8, c79_8, c80_8, c81_48]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
