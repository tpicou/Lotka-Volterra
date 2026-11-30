import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c97_41 (f x s v w : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<c97_41 f x s v w := by
  have hid : c97_41 f x s v w=((1+w)*((1+v)*((1+v)*((1+s)*((1+x)*((1+x)*((1+f)*(v*(f*((f*((f*((x*((x*(2*((s*((v*((v*((1+w)*((w*4)+1)))+(w*((w*8)+5))))+(w^2*4)))+((1+v)*(w*(4*((v*(1+w))+w)))))))+((s*((v*((v*((1+w)*(3*((w*4)+1))))+(w*(7*((w*3)+2)))))+(w^2*9)))+((v*((v*((1+w)*((w*12)+1)))+(w*((w*21)+13))))+(w^2*9)))))+((s*((v*((v*((1+w)*((w*4)+1)))+(w*((w*8)+5))))+(w^2*4)))+(w*((v*((v*((1+w)*4))+((w*8)+5)))+(w*4))))))+((x*((x*(2*((s*((v*((v*((1+w)*((w*9)+1)))+(w*(2*((w*9)+5)))))+(w^2*9)))+((1+v)*(w*(9*((v*(1+w))+w)))))))+((s*((v*((v*((1+w)*(4*((w*8)+1))))+(w*((w*61)+37))))+(w^2*29)))+((v*((v*((1+w)*((w*32)+1)))+(w*((w*61)+34))))+(w^2*29)))))+((s*((v*((v*((1+w)*(2*((w*7)+1))))+(w*((w*28)+17))))+(w^2*14)))+((v*((v*((1+w)*((w*14)+1)))+(w*(4*((w*7)+4)))))+(w^2*14))))))+((1+v)*((1+s)*((1+x)*((1+x)*(w*(10*((v*(1+w))+w))))))))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b21, b22, b3, b56, b6, b7, b8, b86, b9, c10_1, c13_0, c13_1, c17_0, c18_0, c19_0, c1_0, c20_0, c23_0, c23_1, c24_0, c24_1, c25_0, c25_1, c26_2, c26_3, c27_0, c28_0, c29_0, c30_2, c30_3, c30_4, c31_3, c31_4, c31_6, c31_7, c35_3, c35_4, c35_6, c35_7, c36_1, c37_2, c37_3, c38_0, c39_0, c40_0, c41_0, c42_2, c42_3, c42_4, c43_0, c43_1, c44_2, c44_3, c44_4, c45_3, c45_4, c45_6, c45_7, c46_4, c46_5, c46_8, c46_9, c48_4, c48_5, c48_8, c48_9, c4_0, c51_1, c52_2, c52_3, c53_2, c53_3, c54_2, c54_3, c55_2, c55_3, c57_0, c58_2, c59_2, c5_0, c60_3, c60_4, c61_3, c61_4, c62_3, c62_4, c63_3, c63_4, c64_3, c64_4, c65_3, c66_3, c67_3, c68_4, c68_5, c74_2, c74_3, c75_2, c75_3, c76_2, c76_3, c77_2, c77_3, c78_2, c78_3, c79_2, c79_3, c80_2, c80_3, c81_2, c81_3, c82_1, c83_3, c83_4, c83_6, c83_7, c84_23, c84_24, c85_41, c87_0, c88_0, c88_1, c89_0, c89_1, c90_0, c90_1, c91_0, c91_1, c92_0, c92_1, c93_0, c93_1, c94_0, c94_1, c95_6, c96_6, c97_41]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns
