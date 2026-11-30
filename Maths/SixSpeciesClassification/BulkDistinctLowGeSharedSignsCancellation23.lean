import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c88_91 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_91 f l x s v := by
  have hid : c88_91 f l x s v=((1+s)*((1+x)*((1+x)*((1+x)*((1+f)*((f*((f*((f*((f*(2*((l*x)+(2*((x*2)+1)))))+((l*((l*(v*(x*2)))+((x*(2*((v*8)+3)))+((v*5)+2))))+((x*34)+23))))+((l*((l*(v*((x*(4*((v*2)+1)))+((v*1)+2))))+(2*((x*((v*26)+3))+(2*((v*8)+1))))))+(2*((x*27)+(2*((v*1)+11)))))))+((l*((l*(v*(2*((x*((v*9)+1))+((v*6)+1)))))+((x*(2*((v*28)+1)))+((v*((v*8)+47))+2))))+((x*38)+((v*8)+35)))))+(2*((l*((l*(v^2*((x*5)+((v*2)+5))))+(v*(2*((x*5)+((v*2)+5))))))+((x*5)+((v*2)+5)))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b3, b4, b7, b8, b9, c0_0, c10_1, c13_0, c13_1, c17_0, c18_0, c18_1, c19_0, c19_1, c1_0, c20_1, c21_1, c24_1, c25_3, c26_0, c27_0, c28_2, c28_4, c29_4, c29_5, c29_8, c29_9, c32_4, c32_5, c32_8, c32_9, c33_1, c34_3, c35_0, c36_0, c37_0, c38_2, c38_4, c39_2, c39_4, c40_4, c40_5, c40_8, c40_9, c41_12, c41_13, c41_6, c41_7, c43_12, c43_13, c43_6, c43_7, c44_1, c45_1, c46_1, c47_2, c47_3, c49_2, c49_3, c51_1, c52_6, c52_7, c53_6, c53_7, c54_6, c54_7, c55_8, c55_9, c56_8, c56_9, c57_8, c57_9, c58_8, c58_9, c59_8, c59_9, c5_0, c60_8, c60_9, c61_12, c61_13, c62_12, c62_13, c63_12, c63_13, c68_0, c68_1, c69_1, c6_0, c70_2, c70_3, c71_2, c71_3, c72_3, c72_4, c73_3, c73_4, c74_2, c75_2, c76_3, c76_4, c78_4, c78_5, c78_8, c78_9, c79_40, c79_41, c80_91, c81_0, c81_1, c82_0, c82_1, c83_16, c83_17, c84_21, c85_21, c86_21, c87_21, c88_91]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
