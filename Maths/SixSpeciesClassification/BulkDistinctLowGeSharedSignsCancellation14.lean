import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c88_48 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_48 f l x s v := by
  have hid : c88_48 f l x s v=((1+s)*((1+s)*((1+x)*((1+x)*((1+x)*((1+f)*((1+f)*((f*((f*((f*((1+x)*x))+((l*(v*x^2))+((1+x)*((x*3)+1)))))+((l*(v*((x*((x*2)+2))+1)))+((1+x)*((x*3)+((v*1)+2))))))+((1+x)*((l*(v*((x*1)+(1+v))))+((x*1)+(1+v)))))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b3, b4, b7, b8, b9, c10_1, c13_0, c18_0, c19_0, c1_0, c26_0, c27_0, c28_2, c29_4, c32_4, c35_0, c36_0, c37_0, c38_2, c39_2, c40_4, c41_6, c43_6, c55_4, c56_4, c57_4, c58_4, c59_4, c60_4, c61_6, c62_6, c63_6, c68_0, c69_1, c6_0, c70_2, c71_2, c72_3, c73_3, c76_3, c78_4, c79_20, c80_48, c81_0, c82_0, c83_8, c84_10, c85_10, c86_10, c87_10, c88_48]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
