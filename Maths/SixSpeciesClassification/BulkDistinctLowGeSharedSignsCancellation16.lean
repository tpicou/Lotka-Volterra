import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c88_50 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_50 f l x s v := by
  have hid : c88_50 f l x s v=((1+s)*((1+s)*((1+x)*((1+f)*((1+f)*((f*((f*((f*(x*((l*((x*3)+1))+((1+x)*6))))+((l*((x*((x*((v*6)+7))+(3*((v*1)+3))))+4))+((1+x)*((x*22)+13)))))+((l*((x*((x*(4*((v*4)+1)))+(2*((v*13)+4))))+((v*13)+4)))+((1+x)*((x*26)+((v*6)+23))))))+((1+x)*(2*((l*(v*((x*5)+((v*3)+5))))+((x*5)+((v*3)+5))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b3, b4, b7, b8, b9, c10_1, c13_0, c13_1, c17_0, c18_0, c18_1, c19_0, c19_1, c1_0, c26_0, c27_0, c28_2, c29_4, c29_5, c32_4, c32_5, c35_0, c36_0, c37_0, c38_2, c39_2, c40_4, c40_5, c41_6, c41_7, c41_8, c43_6, c43_7, c43_8, c44_1, c45_1, c46_1, c47_2, c47_3, c49_2, c49_3, c55_4, c55_5, c56_4, c56_5, c57_4, c57_5, c58_4, c58_5, c59_4, c59_5, c5_0, c60_4, c60_5, c61_6, c61_7, c61_8, c62_6, c62_7, c62_8, c63_6, c63_7, c63_8, c68_0, c68_1, c69_1, c6_0, c70_2, c70_3, c71_2, c71_3, c72_3, c72_4, c72_5, c73_3, c73_4, c73_5, c74_2, c74_3, c75_2, c75_3, c76_3, c76_4, c76_5, c78_4, c78_5, c79_20, c79_21, c79_22, c80_50, c81_0, c81_1, c82_0, c82_1, c83_10, c83_9, c84_12, c85_12, c86_12, c87_12, c88_50]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
