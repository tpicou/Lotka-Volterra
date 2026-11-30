import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_0 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_0 f x s r m := by
  have hid : c85_0 f x s r m=((1+r)*((1+x)*((1+f)*((1+f)*((f*((x*((x*(2*((s*((s*((1+m)*((1+m)*((1+r)*((1+r)*((r*(1+m))+m))))))+((1+m)*((1+r)*(2*((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))+((r*((r*((r*((1+m)*((1+m)*(1+m))))+((1+m)*((1+m)*(m*3)))))+((1+m)*(m^2*3))))+m^3))))+((s*((s*((1+m)*((1+r)*((1+r)*((r*((1+m)*((m*3)+1)))+(m*((m*3)+1)))))))+((1+r)*(2*((r*((r*((1+m)*((1+m)*((m*3)+1))))+((1+m)*(m*(3*((m*2)+1))))))+(m^2*((m*3)+2)))))))+((r*((r*((r*((1+m)*((1+m)*((m*3)+1))))+((1+m)*(m*((m*9)+5)))))+(m^2*((m*9)+7))))+(m^3*3)))))+((1+r)*((1+s)*(m*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))))+((1+x)*(r*((x*((s*((s*((1+m)*((1+m)*((1+r)*(1+r)))))+((1+m)*((1+r)*(2*((r*(1+m))+m))))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))+((1+r)*((1+s)*(m*((s*((1+m)*(1+r)))+((r*(1+m))+m))))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b18, b2, b25, b26, b3, b5, b57, b58, b7, b70, b73, b74, b8, b9, c10_0, c17_0, c19_0, c20_0, c23_0, c24_0, c27_0, c28_0, c29_0, c33_0, c34_0, c35_0, c37_0, c38_0, c39_0, c40_0, c41_0, c53_0, c54_0, c55_0, c56_0, c59_0, c60_0, c61_0, c63_0, c64_0, c65_0, c66_0, c67_0, c68_0, c71_0, c72_0, c75_0, c76_0, c83_0, c84_0, c85_0]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
