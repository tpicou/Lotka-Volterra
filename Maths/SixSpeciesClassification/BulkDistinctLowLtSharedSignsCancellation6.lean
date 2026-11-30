import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c97_34 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_34 f x s v w := by
  have hid : c97_34 f x s v w=((1+w)*((1+v)*((1+v)*((1+v)*((1+s)*((1+s)*((1+x)*((1+x)*((1+x)*((1+f)*((1+f)*(w*(v*(f*((f*((x*((x*(6*((v*(1+w))+w)))+((v*((1+w)*7))+(w*6))))+(2*((v*(1+w))+w))))+((1+x)*(2*((x*(3*((v*(1+w))+w)))+(2*((v*(1+w))+w)))))))))))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b22, b3, b6, b69, b7, b70, b71, b72, b73, b8, b86, b9, c10_0, c10_1, c13_0, c17_0, c18_0, c1_0, c23_0, c24_0, c25_0, c26_0, c26_2, c27_0, c28_0, c29_0, c30_0, c30_2, c30_4, c31_0, c31_3, c31_6, c35_0, c35_3, c35_6, c36_0, c36_1, c37_0, c37_2, c38_0, c39_0, c40_0, c41_0, c42_0, c42_2, c42_4, c43_0, c44_0, c44_2, c44_4, c45_0, c45_3, c45_6, c46_0, c46_4, c46_8, c48_0, c48_4, c48_8, c4_0, c51_0, c51_1, c52_0, c52_2, c53_0, c53_2, c54_0, c54_2, c55_0, c55_2, c5_0, c60_0, c61_0, c62_0, c63_0, c64_0, c68_0, c74_0, c74_2, c75_0, c75_2, c76_0, c76_2, c77_0, c77_2, c78_0, c78_2, c79_0, c79_2, c80_0, c80_2, c81_0, c81_2, c83_0, c83_3, c83_6, c84_18, c84_23, c85_34, c87_0, c88_0, c89_0, c90_0, c91_0, c92_0, c93_0, c94_0, c95_0, c96_0, c97_34]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
