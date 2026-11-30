import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c88_84 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_84 f l x s v := by
  have hid : c88_84 f l x s v=((1+s)*((1+x)*((1+x)*((1+x)*((1+f)*((f*((f*((f*((f*((x*((x*6)+7))+2))+((l*(v*((x*((x*12)+13))+3)))+((x*((x*(2*((v*1)+12)))+((v*4)+31)))+(2*((v*1)+5))))))+((l*((l*(v^2*((x*((x*6)+6))+1)))+(v*((x*((x*(4*((v*1)+9)))+(2*((v*4)+23))))+((v*3)+14)))))+((x*((x*(6*((v*1)+6)))+((v*14)+51)))+((v*7)+18)))))+((l*((l*(v^2*((x*((x*(2*((v*1)+6)))+(4*((v*1)+4))))+((v*1)+5))))+(v*((x*((x*(4*((v*2)+9)))+((v*20)+53)))+((v*9)+19)))))+((x*((x*(6*((v*1)+4)))+((v*16)+37)))+(2*((v*4)+7))))))+((l*((l*(v^2*((x*((x*(2*((v*1)+3)))+(2*((v*3)+5))))+((v*3)+4))))+(v*(2*((x*((x*(2*((v*1)+3)))+(2*((v*3)+5))))+((v*3)+4))))))+((x*((x*(2*((v*1)+3)))+(2*((v*3)+5))))+((v*3)+4))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b3, b4, b64, b7, b8, b9, c0_0, c10_0, c10_1, c13_0, c18_0, c19_0, c1_0, c20_1, c21_1, c24_1, c25_2, c25_3, c26_0, c27_0, c28_2, c28_3, c28_4, c29_4, c29_6, c29_8, c32_4, c32_6, c32_8, c33_0, c33_1, c34_2, c34_3, c35_0, c36_0, c37_0, c38_2, c38_3, c38_4, c39_2, c39_3, c39_4, c40_4, c40_6, c40_8, c41_12, c41_6, c41_9, c42_2, c43_12, c43_6, c43_9, c44_0, c45_0, c46_0, c47_0, c48_0, c49_0, c51_1, c52_4, c53_4, c54_4, c55_6, c56_6, c57_6, c58_6, c59_6, c60_6, c61_9, c62_9, c63_9, c65_0, c66_0, c67_0, c68_0, c69_0, c69_1, c6_0, c70_0, c70_2, c71_0, c71_2, c72_0, c72_3, c73_0, c73_3, c76_0, c76_3, c78_4, c78_6, c78_8, c79_36, c79_40, c80_84, c81_0, c82_0, c83_12, c84_15, c85_15, c86_15, c87_15, c88_84]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
