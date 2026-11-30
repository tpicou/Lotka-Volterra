import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c97_51 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_51 f x s v w := by
  have hid : c97_51 f x s v w=((1+w)*((1+w)*((1+v)*((1+v)*((1+s)*((1+s)*((1+x)*((1+x)*((1+f)*(v^2*(f^2*((f*(x*((x*((v*(1+w))+w))+((1+w)*v))))+((1+x)*((1+x)*((v*(1+w))+w))))))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b3, b6, b7, b8, b86, b9, c10_1, c13_0, c17_0, c18_0, c1_0, c27_0, c28_0, c29_0, c30_4, c31_6, c35_6, c38_0, c39_0, c40_0, c41_0, c42_4, c43_0, c44_4, c45_6, c46_8, c48_8, c4_0, c51_1, c52_2, c53_2, c54_2, c55_2, c5_0, c60_6, c61_6, c62_6, c63_6, c64_6, c68_8, c74_2, c75_2, c76_2, c77_2, c78_2, c79_2, c80_2, c81_2, c83_6, c84_28, c85_51, c87_0, c88_0, c89_0, c90_0, c91_0, c92_0, c93_0, c94_0, c95_10, c96_10, c97_51]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
