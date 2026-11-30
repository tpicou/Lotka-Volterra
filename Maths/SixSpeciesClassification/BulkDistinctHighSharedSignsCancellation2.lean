import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c80_5 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0≤c80_5 f g l u s := by
  have hid : c80_5 f g l u s=((1+s)*((1+u)*((1+u)*((1+f)*((1+f)*((1+f)*(s*(u*g)))))))) := by
    dsimp only [b11, b12, b13, b2, b3, b5, b7, b9, c10_1, c16_0, c17_1, c18_0, c19_1, c1_0, c22_1, c23_3, c26_3, c27_3, c31_3, c55_5, c56_5, c57_5, c58_5, c6_0, c74_0, c75_0, c76_5, c77_5, c78_5, c79_5, c80_5, c8_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
