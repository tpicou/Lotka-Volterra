import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c97_85 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_85 f x s v w := by
  have hid : c97_85 f x s v w=((1+w)*((1+v)*((1+v)*((1+s)*((1+x)*((1+x)*((1+f)*(v^2*(f^2*((f*((x*((x*(6*((v*(1+w))+w)))+((v*((1+w)*7))+(w*6))))+((v*((1+w)*2))+w)))+((1+x)*(2*((x*(3*((v*(1+w))+w)))+(2*((v*(1+w))+w))))))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b3, b6, b69, b7, b70, b71, b72, b73, b8, b86, b9, c0_0, c10_0, c10_1, c13_0, c17_0, c18_0, c19_1, c1_0, c20_1, c25_2, c26_4, c26_5, c27_0, c28_0, c29_0, c30_4, c30_5, c30_6, c31_10, c31_6, c31_8, c35_10, c35_6, c35_8, c36_0, c36_1, c37_4, c37_5, c38_0, c39_0, c40_0, c41_0, c42_4, c42_5, c42_6, c43_0, c44_4, c44_5, c44_6, c45_10, c45_6, c45_8, c46_11, c46_14, c46_8, c48_11, c48_14, c48_8, c4_0, c51_0, c51_1, c52_0, c52_2, c53_0, c53_2, c54_0, c54_2, c55_0, c55_2, c57_1, c58_4, c59_4, c5_0, c60_8, c61_8, c62_8, c63_8, c64_8, c68_11, c74_0, c74_2, c75_0, c75_2, c76_0, c76_2, c77_0, c77_2, c78_0, c78_2, c79_0, c79_2, c80_0, c80_2, c81_0, c81_2, c83_10, c83_6, c83_8, c84_47, c84_51, c85_85, c87_0, c88_0, c89_0, c90_0, c91_0, c92_0, c93_0, c94_0, c95_14, c96_14, c97_85]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
