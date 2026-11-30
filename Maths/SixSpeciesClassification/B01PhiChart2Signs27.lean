import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_27 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_27 f x s r m := by
  have hid : c85_27 f x s r m=((1+r)*((1+x)*((1+f)*((1+f)*((f*((x*((x*(4*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))+(2*((s*((1+r)*((r*((1+m)*((m*3)+2)))+(m*((m*3)+2)))))+((r*((r*((1+m)*((m*3)+2)))+(m*((m*6)+5))))+(m^2*3))))))+((s*((1+r)*((r*((1+m)*((m*2)+1)))+(m*((m*2)+1)))))+((r*((r*((1+m)*((m*2)+1)))+(m*((m*4)+3))))+(m^2*2)))))+((1+x)*(r*((x*(2*((s*((1+m)*(1+r)))+((r*(1+m))+m))))+((s*((1+r)*((m*2)+1)))+((r*((m*2)+1))+(m*2))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b18, b2, b25, b26, b3, b5, b57, b58, b7, b70, b73, b74, b8, b9, c0_0, c10_0, c17_0, c17_1, c19_0, c19_1, c20_0, c20_2, c23_0, c23_3, c24_0, c24_3, c27_0, c27_3, c28_0, c29_0, c29_2, c33_0, c33_3, c34_0, c34_3, c35_0, c35_3, c37_0, c37_4, c38_0, c39_0, c40_0, c41_0, c53_0, c54_0, c55_0, c56_0, c59_0, c60_0, c61_0, c63_0, c64_0, c64_3, c65_9, c66_0, c67_0, c68_18, c71_0, c72_27, c75_0, c76_18, c83_21, c84_21, c85_27]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
