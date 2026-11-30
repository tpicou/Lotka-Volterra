import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c97_91 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_91 f x s v w := by
  have hid : c97_91 f x s v w=((1+w)*((1+v)*((1+s)*((1+x)*((1+x)*(v^2*(f^2*((f*((f*((1+v)*((x*(6*((v*(1+w))+w)))+((v*((1+w)*3))+w))))+((x*((1+v)*(14*((v*(1+w))+w))))+((v*((v*((1+w)*11))+(4*((w*5)+3))))+(w*9)))))+((1+v)*((1+x)*(8*((v*(1+w))+w)))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b3, b6, b7, b8, b86, b9, c0_0, c10_1, c13_0, c13_1, c17_0, c18_0, c19_1, c1_0, c20_1, c25_2, c26_5, c27_0, c28_0, c29_0, c30_4, c30_6, c31_10, c31_11, c31_6, c31_7, c35_10, c35_11, c35_6, c35_7, c36_1, c37_5, c38_0, c39_0, c40_0, c41_0, c42_4, c42_6, c43_0, c43_1, c44_4, c44_6, c45_10, c45_11, c45_6, c45_7, c46_14, c46_15, c46_8, c46_9, c48_14, c48_15, c48_8, c48_9, c4_0, c51_1, c52_2, c52_3, c53_2, c53_3, c54_2, c54_3, c55_2, c55_3, c57_1, c58_6, c58_7, c59_6, c59_7, c5_0, c60_10, c60_11, c61_10, c61_11, c62_10, c62_11, c63_10, c63_11, c64_10, c64_11, c65_10, c66_10, c67_10, c68_14, c68_15, c74_2, c74_3, c75_2, c75_3, c76_2, c76_3, c77_2, c77_3, c78_2, c78_3, c79_2, c79_3, c80_2, c80_3, c81_2, c81_3, c83_10, c83_11, c83_6, c83_7, c84_51, c84_52, c85_91, c87_0, c88_0, c88_1, c89_0, c89_1, c90_0, c90_1, c91_0, c91_1, c92_0, c92_1, c93_0, c93_1, c94_0, c94_1, c95_19, c96_19, c97_91]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
