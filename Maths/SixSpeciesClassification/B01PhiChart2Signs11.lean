import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_11 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_11 f x s r m := by
  have hid : c85_11 f x s r m=((1+r)*((1+x)*((1+x)*((1+f)*((1+f)*(f*((x*((s*((s*((1+m)*((1+m)*((1+r)*((1+r)*((r*(1+m))+m))))))+((1+m)*((1+r)*(2*((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))+((r*((r*((r*((1+m)*((1+m)*(1+m))))+((1+m)*((1+m)*(m*3)))))+((1+m)*(m^2*3))))+m^3)))+((1+m)*((1+r)*((1+s)*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b18, b2, b3, b5, b7, b70, b73, b74, b8, b9, c10_1, c17_0, c19_0, c1_0, c20_1, c23_1, c24_1, c27_1, c28_1, c29_1, c33_1, c34_1, c35_1, c37_2, c38_1, c39_2, c40_2, c41_2, c55_1, c56_2, c59_1, c60_1, c61_1, c63_2, c64_1, c65_4, c66_2, c67_2, c68_8, c71_0, c72_11, c75_2, c76_8, c83_8, c84_8, c85_11]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
