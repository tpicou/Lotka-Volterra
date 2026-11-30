import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c80_13 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c80_13 f g l u s := by
  have hid : c80_13 f g l u s=((1+s)*((1+u)*((1+u)*((1+f)*((1+f)*((1+f)*(u*g))))))) := by
    dsimp only [b11, b12, b13, b2, b3, b5, b7, b9, c0_0, c10_1, c16_0, c17_1, c18_1, c19_3, c1_0, c22_3, c23_7, c26_8, c27_8, c31_8, c55_13, c56_13, c57_13, c58_13, c6_0, c74_0, c75_0, c76_13, c77_13, c78_13, c79_13, c80_13, c8_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
