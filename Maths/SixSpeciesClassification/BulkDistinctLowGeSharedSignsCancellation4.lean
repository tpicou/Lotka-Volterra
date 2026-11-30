import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c87_19 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c87_19 f l x s v := by
  have hid : c87_19 f l x s v=((1+s)*((1+f)*((f*((f*((f*1)+((l*(v*2))+((v*1)+2))))+((l*((l*v^2)+((1+v)*(v*2))))+((v*2)+1))))+(v*((l*((l*v^2)+(v*2)))+1))))) := by
    dsimp only [b11, b14, b15, b16, b2, b3, b7, b8, b9, c0_0, c10_0, c13_1, c17_0, c18_1, c19_1, c1_0, c20_1, c21_1, c24_1, c25_2, c28_3, c29_7, c32_7, c5_0, c60_7, c61_11, c62_11, c63_11, c6_0, c81_1, c82_1, c83_15, c84_19, c85_19, c86_19, c87_19]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
