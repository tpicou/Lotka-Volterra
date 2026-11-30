import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c97_87 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_87 f x s v w := by
  have hid : c97_87 f x s v w=((1+w)*((1+v)*((1+s)*(v^2*(f^2*((f*((f*((x*((x*(2*((v*((v*((1+w)*7))+((w*16)+9)))+(w*9))))+((v*((v*((1+w)*19))+(9*((w*5)+3))))+(w*26))))+((v*((v*((1+w)*6))+(5*((w*3)+2))))+(w*8))))+((x*((x*(6*((v*((v*((1+w)*8))+((w*17)+9)))+(w*9))))+((v*((v*((1+w)*79))+(19*((w*9)+5))))+(w*92))))+((v*((v*((1+w)*32))+((w*70)+41)))+(w*38)))))+((1+v)*((1+x)*(6*((x*(6*((v*(1+w))+w)))+(5*((v*(1+w))+w)))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b3, b6, b69, b7, b70, b71, b72, b73, b8, b86, b9, c0_0, c10_0, c10_1, c13_0, c13_1, c17_0, c18_0, c19_1, c1_0, c20_1, c25_2, c26_4, c26_5, c27_0, c28_0, c29_0, c30_4, c30_5, c30_6, c31_10, c31_11, c31_6, c31_7, c31_8, c31_9, c35_10, c35_11, c35_6, c35_7, c35_8, c35_9, c36_0, c36_1, c37_4, c37_5, c38_0, c39_0, c40_0, c41_0, c42_4, c42_5, c42_6, c43_0, c43_1, c44_4, c44_5, c44_6, c45_10, c45_11, c45_6, c45_7, c45_8, c45_9, c46_10, c46_11, c46_12, c46_13, c46_14, c46_15, c46_16, c46_8, c46_9, c47_2, c48_10, c48_11, c48_12, c48_13, c48_14, c48_15, c48_16, c48_8, c48_9, c49_0, c4_0, c50_0, c51_0, c51_1, c52_0, c52_1, c52_2, c52_3, c53_0, c53_1, c53_2, c53_3, c54_0, c54_1, c54_2, c54_3, c55_0, c55_1, c55_2, c55_3, c57_1, c58_5, c59_5, c5_0, c60_9, c61_9, c62_9, c63_9, c64_9, c65_8, c65_9, c66_8, c66_9, c67_8, c67_9, c68_12, c68_13, c74_0, c74_1, c74_2, c74_3, c75_0, c75_1, c75_2, c75_3, c76_0, c76_1, c76_2, c76_3, c77_0, c77_1, c77_2, c77_3, c78_0, c78_1, c78_2, c78_3, c79_0, c79_1, c79_2, c79_3, c80_0, c80_1, c80_2, c80_3, c81_0, c81_1, c81_2, c81_3, c83_10, c83_11, c83_6, c83_7, c83_8, c83_9, c84_48, c84_49, c84_52, c84_53, c85_87, c87_0, c88_0, c88_1, c89_0, c89_1, c90_0, c90_1, c91_0, c91_1, c92_0, c92_1, c93_0, c93_1, c94_0, c94_1, c95_16, c96_16, c97_87]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
