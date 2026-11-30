import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c97_53 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_53 f x s v w := by
  have hid : c97_53 f x s v w=((1+w)*((1+w)*((1+v)*((1+s)*((1+s)*(v^2*(f^2*((f*((f*((1+v)*(x*((x*(3*((v*(1+w))+w)))+((v*((1+w)*3))+(w*2))))))+((x*((x*((1+v)*(9*((v*(1+w))+w))))+((v*((v*((1+w)*15))+((w*29)+17)))+(w*14))))+(2*((v*((v*((1+w)*3))+(2*((w*3)+2))))+(w*3))))))+((1+v)*((1+x)*((1+x)*(6*((v*(1+w))+w))))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b3, b6, b7, b8, b86, b9, c10_1, c13_0, c13_1, c17_0, c18_0, c1_0, c27_0, c28_0, c29_0, c30_4, c31_6, c31_7, c35_6, c35_7, c38_0, c39_0, c40_0, c41_0, c42_4, c43_0, c43_1, c44_4, c45_6, c45_7, c46_10, c46_8, c46_9, c48_10, c48_8, c48_9, c4_0, c51_1, c52_2, c52_3, c53_2, c53_3, c54_2, c54_3, c55_2, c55_3, c5_0, c60_7, c61_7, c62_7, c63_7, c64_7, c65_6, c65_7, c66_6, c66_7, c67_6, c67_7, c68_10, c68_9, c74_2, c74_3, c75_2, c75_3, c76_2, c76_3, c77_2, c77_3, c78_2, c78_3, c79_2, c79_3, c80_2, c80_3, c81_2, c81_3, c83_6, c83_7, c84_29, c84_30, c85_53, c87_0, c88_0, c88_1, c89_0, c89_1, c90_0, c90_1, c91_0, c91_1, c92_0, c92_1, c93_0, c93_1, c94_0, c94_1, c95_12, c96_12, c97_53]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
