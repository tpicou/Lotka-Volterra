import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c87_14 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c87_14 f l x s v := by
  have hid : c87_14 f l x s v=((1+s)*((1+s)*((1+f)*((1+f)*((f*((f*1)+((l*v)+(1+v))))+(v*((l*v)+1))))))) := by
    dsimp only [b11, b14, b15, b16, b2, b3, b7, b8, b9, c13_1, c17_0, c18_1, c19_1, c1_0, c26_0, c27_0, c28_2, c29_5, c32_5, c5_0, c60_5, c61_8, c62_8, c63_8, c6_0, c81_1, c82_1, c83_11, c84_14, c85_14, c86_14, c87_14]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
