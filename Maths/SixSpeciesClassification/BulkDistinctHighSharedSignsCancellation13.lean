import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_51 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_51 f g l u s := by
  have hid : c81_51 f g l u s=((1+s)*((1+u)*((1+u)*((1+f)*((f*((f*((f*((f*((u*1)+2))+((g*(l*((u*1)+4)))+((u*5)+8))))+((g*((g*(l^2*2))+((l*(6*((u*1)+2)))+u)))+(3*((u*3)+4)))))+((g*((g*(l*(2*((l*((u*1)+2))+u))))+((l*(3*((u*3)+4)))+(u*2))))+((u*7)+8))))+((g*((g*((g*(u*l^2))+(l*(2*((l*(1+u))+u)))))+((l*((1+u)*4))+u)))+((1+u)*2))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b3, b4, b5, b7, b9, c0_0, c10_1, c17_0, c18_1, c19_2, c1_0, c22_2, c23_6, c24_0, c25_0, c26_4, c26_7, c27_4, c27_7, c31_4, c31_7, c32_1, c33_6, c34_4, c34_7, c35_4, c35_7, c36_4, c36_7, c39_4, c39_7, c40_1, c41_1, c42_1, c43_1, c45_1, c46_3, c47_3, c48_6, c49_6, c50_6, c51_7, c52_7, c53_7, c54_7, c55_11, c56_11, c57_11, c58_11, c61_2, c62_2, c63_2, c65_2, c66_2, c67_2, c6_0, c70_4, c70_7, c71_25, c72_2, c73_51, c74_0, c75_0, c76_11, c77_11, c78_11, c79_11, c80_11, c81_51]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
