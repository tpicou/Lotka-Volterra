import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_30 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_30 f x s r m := by
  have hid : c85_30 f x s r m=((1+m)*((1+r)*((1+x)*((x*(2*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))+((s*((1+r)*((r*((1+m)*((m*2)+1)))+(m*((m*2)+1)))))+((r*((r*((1+m)*((m*2)+1)))+(m*((m*4)+3))))+(m^2*2))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b18, b25, b26, b3, b5, b7, b8, b9, c0_0, c10_0, c17_0, c17_1, c19_0, c19_1, c20_0, c20_2, c23_0, c23_3, c24_0, c24_3, c27_0, c27_3, c36_0, c36_1, c37_1, c37_5, c39_1, c40_1, c41_1, c62_0, c63_1, c64_0, c64_3, c65_10, c66_1, c67_1, c68_20, c69_0, c6_0, c71_1, c72_30, c85_30]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
