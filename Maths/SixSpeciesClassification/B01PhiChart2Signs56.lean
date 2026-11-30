import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_56 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_56 f x s r m := by
  have hid : c85_56 f x s r m=((1+m)*((1+r)*((1+x)*((1+x)*((r*(1+m))+m))))) := by
    dsimp only [b13, b14, b15, b16, b3, b7, b8, b9, c0_0, c10_1, c17_1, c19_1, c1_0, c20_3, c23_4, c24_4, c27_4, c36_1, c37_5, c39_1, c40_1, c41_1, c62_0, c63_1, c64_4, c65_20, c66_1, c67_1, c68_38, c69_0, c6_0, c71_1, c72_56, c85_56]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
