import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_22 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_22 f x s r m := by
  have hid : c85_22 f x s r m=((1+r)*((1+r)*((1+r)*((1+s)*((1+s)*((1+x)*((1+f)*((f*((f*(x*((x*(2*((r*(1+m))+m)))+((r*(1+m))+m))))+((1+x)*((x*((r*((m*2)+3))+(m*2)))+((r*(1+m))+m)))))+((1+x)*((1+x)*r)))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b2, b3, b5, b57, b58, b7, b70, b73, b74, b8, b9, c10_0, c21_0, c22_0, c23_2, c24_2, c27_2, c30_0, c31_0, c32_0, c33_2, c34_2, c35_2, c37_3, c38_0, c39_0, c40_0, c41_0, c4_0, c53_0, c54_0, c55_0, c56_0, c59_0, c60_0, c61_0, c63_0, c64_2, c65_8, c66_0, c67_0, c68_15, c71_0, c72_22, c75_0, c76_15, c83_17, c84_17, c85_22]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
