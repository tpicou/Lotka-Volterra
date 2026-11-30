import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c81_22 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c81_22 f g l u s := by
  have hid : c81_22 f g l u s=((1+s)*((1+u)*((1+f)*((f*((f*((f*((f*((l*((1+s)*((1+u)*((u*1)+2))))+((u*((u*s)+((s*3)+1)))+(s*2))))+((g*(l*((l*((1+s)*((u*((u*1)+2))+2)))+((u*((u*((s*2)+1))+((s*5)+2)))+(s*4)))))+((l*((1+s)*((1+u)*((u*5)+8))))+((u*((u*((s*5)+1))+((s*13)+4)))+(s*8))))))+((g*((g*(l^2*((u*((u*(1+s))+((s*2)+1)))+(s*2))))+((l*((l*((1+s)*(2*((u*((u*2)+4))+3))))+((u*((u*((s*9)+5))+((s*19)+7)))+(s*12))))+((1+u)*(s*u)))))+(3*((l*((1+s)*((1+u)*((u*3)+4))))+((u*((u*((s*3)+1))+((s*7)+2)))+(s*4)))))))+((g*((g*(l*((l*((u*((u*((s*4)+3))+((s*7)+3)))+(s*4)))+((1+u)*(s*(u*2))))))+((l*((l*((1+s)*((u*((u*5)+10))+6)))+((u*((u*((s*12)+7))+((s*23)+8)))+(s*12))))+((1+u)*(s*(u*2))))))+((l*((1+s)*((1+u)*((u*7)+8))))+((u*((u*((s*7)+3))+((s*15)+4)))+(s*8))))))+((1+u)*((g*((g*((g*(s*(u*l^2)))+(l*((l*((u*((s*3)+2))+(s*2)))+(s*(u*2))))))+((l*((l*((1+s)*((1+u)*2)))+((u*((s*5)+3))+(s*4))))+(s*u))))+((l*((1+s)*((1+u)*2)))+((u*((s*2)+1))+(s*2))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b3, b4, b44, b5, b7, b9, c10_1, c17_0, c18_0, c19_0, c1_0, c22_0, c23_2, c24_0, c25_0, c26_2, c26_4, c27_2, c27_4, c31_2, c31_4, c32_1, c33_2, c34_2, c34_4, c35_2, c35_4, c36_2, c36_4, c39_2, c39_4, c40_1, c41_1, c42_1, c43_1, c45_0, c46_1, c47_1, c48_2, c49_2, c50_2, c51_2, c52_2, c53_2, c54_2, c55_3, c56_3, c57_3, c58_3, c61_2, c62_2, c63_2, c65_2, c66_2, c67_2, c68_1, c69_2, c6_0, c70_2, c70_4, c71_11, c72_2, c73_22, c74_0, c75_0, c76_3, c77_3, c78_3, c79_3, c80_3, c81_22]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
