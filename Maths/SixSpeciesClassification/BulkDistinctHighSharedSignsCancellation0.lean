import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c70_0 (f g l u s : ℝ) (hf:0<f) (hg:0<g) (hl:0<l) (hu:0<u) (hs:0≤s) : 0<c70_0 f g l u s := by
  have hid : c70_0 f g l u s=((f*((l*((1+s)*(1+u)))+s))+((g*(l*((u*(1+s))+s)))+((l*((1+s)*(1+u)))+s))) := by
    dsimp only [b11, b12, b13, b14, b15, b2, b20, b21, b28, b29, b3, b30, b4, b5, b7, b9, c10_0, c17_0, c18_0, c19_0, c22_0, c23_0, c26_0, c27_0, c31_0, c68_0, c69_0, c70_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSharedSigns
