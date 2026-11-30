import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c88_90 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_90 f l x s v := by
  have hid : c88_90 f l x s v=((1+s)*((1+x)*((1+x)*((1+x)*((1+x)*((1+f)*((f*((f*((f*((f*((x*2)+1))+((l*(v*((x*4)+1)))+((x*8)+5))))+((l*((l*(v^2*(x*2)))+(v*(6*((x*2)+1)))))+((x*12)+((v*1)+9)))))+((l*((l*(v^2*(2*((x*2)+1))))+(v*((x*12)+((v*2)+9)))))+((x*8)+((v*2)+7)))))+((l*((l*(v^2*((x*2)+((v*1)+2))))+(v*(2*((x*2)+((v*1)+2))))))+((x*2)+((v*1)+2)))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b3, b4, b7, b8, b9, c0_0, c10_1, c13_0, c18_0, c19_0, c1_0, c20_1, c21_1, c24_1, c25_3, c26_0, c27_0, c28_2, c28_4, c29_4, c29_8, c32_4, c32_8, c33_1, c34_3, c35_0, c36_0, c37_0, c38_2, c38_4, c39_2, c39_4, c40_4, c40_8, c41_12, c41_6, c43_12, c43_6, c44_1, c45_1, c46_1, c47_2, c49_2, c51_1, c52_6, c53_6, c54_6, c55_8, c56_8, c57_8, c58_8, c59_8, c60_8, c61_12, c62_12, c63_12, c68_0, c69_1, c6_0, c70_2, c71_2, c72_3, c73_3, c76_3, c78_4, c78_8, c79_40, c80_90, c81_0, c82_0, c83_16, c84_20, c85_20, c86_20, c87_20, c88_90]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
