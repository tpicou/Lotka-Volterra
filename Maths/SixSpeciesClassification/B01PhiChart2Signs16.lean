import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_16 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_16 f x s r m := by
  have hid : c85_16 f x s r m=((1+m)*((1+r)*((1+r)*((1+s)*((1+x)*((1+x)*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b18, b3, b5, b7, b8, b9, c17_0, c19_0, c21_0, c22_0, c23_2, c24_2, c27_2, c36_0, c37_1, c39_1, c40_1, c41_1, c4_0, c62_0, c63_1, c64_2, c65_6, c66_1, c67_1, c68_11, c69_0, c6_0, c71_1, c72_16, c85_16]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
