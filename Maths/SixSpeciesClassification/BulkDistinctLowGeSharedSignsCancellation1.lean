import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c87_4 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c87_4 f l x s v := by
  have hid : c87_4 f l x s v=((1+s)*((1+f)*((f*((f*((f*((l*(1+s))+s))+((l*((l*((1+s)*v))+((s*((v*3)+2))+((v*1)+2))))+(s*((v*1)+2)))))+((l*((l*(v*((s*((v*2)+1))+(1+v))))+((s*((v*((v*2)+4))+1))+((v*2)+1))))+(s*((v*2)+1)))))+(v*((l*((l*(v*((s*(1+v))+1)))+((s*((v*2)+1))+1)))+s))))) := by
    dsimp only [b11, b14, b15, b16, b2, b22, b23, b3, b7, b8, b9, c10_0, c13_1, c17_0, c18_1, c19_1, c1_0, c20_0, c21_0, c24_0, c25_0, c28_0, c29_1, c32_1, c5_0, c60_1, c61_2, c62_2, c63_2, c6_0, c81_1, c82_1, c83_3, c84_4, c85_4, c86_4, c87_4]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
