import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_3 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_3 f x s r m := by
  have hid : c85_3 f x s r m=((1+m)*((1+r)*((1+x)*((x*((s*((s*((1+m)*((1+m)*((1+r)*((1+r)*((r*(1+m))+m))))))+((1+m)*((1+r)*(2*((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))+((r*((r*((r*((1+m)*((1+m)*(1+m))))+((1+m)*((1+m)*(m*3)))))+((1+m)*(m^2*3))))+m^3)))+((1+r)*((1+s)*(m*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))))) := by
    dsimp only [b12, b13, b14, b15, b16, b18, b25, b26, b3, b5, b7, b8, b9, c10_0, c17_0, c19_0, c20_0, c23_0, c24_0, c27_0, c36_0, c37_1, c39_1, c40_1, c41_1, c62_0, c63_1, c64_0, c65_1, c66_1, c67_1, c68_2, c69_0, c6_0, c71_1, c72_3, c85_3]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
