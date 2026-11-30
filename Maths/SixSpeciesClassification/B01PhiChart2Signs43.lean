import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_43 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_43 f x s r m := by
  have hid : c85_43 f x s r m=((1+m)*((1+r)*((1+r)*((1+s)*((1+x)*((1+x)*((r*(1+m))+m))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b3, b5, b7, b8, b9, c0_0, c17_1, c19_1, c21_0, c22_0, c23_2, c24_2, c27_2, c36_1, c37_5, c39_1, c40_1, c41_1, c4_0, c62_0, c63_1, c64_2, c65_15, c66_1, c67_1, c68_29, c69_0, c6_0, c71_1, c72_43, c85_43]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
