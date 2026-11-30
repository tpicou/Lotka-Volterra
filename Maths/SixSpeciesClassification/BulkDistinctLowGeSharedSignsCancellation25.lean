import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c88_93 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_93 f l x s v := by
  have hid : c88_93 f l x s v=((1+s)*((1+x)*((1+f)*((f*((f*((f*((f*(2*((l*((x*3)+1))+(2*((x*2)+1)))))+((l*((l*(v*(2*((x*3)+1))))+((x*(8*((v*2)+3)))+((v*7)+16))))+((x*44)+35))))+((l*((l*(v*((x*(2*((v*4)+9)))+((v*3)+14))))+(2*((x*(3*((v*12)+5)))+((v*30)+13)))))+(2*((x*42)+((v*2)+39))))))+((l*((l*(v*(2*((x*(2*((v*7)+3)))+((v*13)+6)))))+((x*(12*((v*8)+1)))+((v*((v*8)+93))+12))))+((x*68)+((v*8)+67)))))+(4*((l*((l*(v^2*((x*5)+((v*1)+5))))+(v*(2*((x*5)+((v*1)+5))))))+((x*5)+((v*1)+5)))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b3, b4, b7, b8, b9, c0_0, c10_1, c13_0, c13_1, c17_0, c18_0, c18_1, c19_0, c19_1, c1_0, c20_1, c21_1, c24_1, c25_3, c26_0, c27_0, c28_2, c28_4, c29_4, c29_5, c29_8, c29_9, c32_4, c32_5, c32_8, c32_9, c33_1, c34_3, c35_0, c36_0, c37_0, c38_2, c38_4, c39_2, c39_4, c40_4, c40_5, c40_8, c40_9, c41_12, c41_13, c41_14, c41_6, c41_7, c41_8, c43_12, c43_13, c43_14, c43_6, c43_7, c43_8, c44_1, c45_1, c46_1, c47_2, c47_3, c49_2, c49_3, c51_1, c52_7, c53_7, c54_7, c55_9, c56_9, c57_9, c58_9, c59_9, c5_0, c60_8, c60_9, c61_13, c61_14, c62_13, c62_14, c63_13, c63_14, c68_0, c68_1, c69_1, c6_0, c70_2, c70_3, c71_2, c71_3, c72_3, c72_4, c72_5, c73_3, c73_4, c73_5, c74_2, c74_3, c75_2, c75_3, c76_3, c76_4, c76_5, c78_4, c78_5, c78_8, c78_9, c79_41, c79_42, c79_43, c80_93, c81_0, c81_1, c82_0, c82_1, c83_18, c83_19, c84_23, c85_23, c86_23, c87_23, c88_93]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
