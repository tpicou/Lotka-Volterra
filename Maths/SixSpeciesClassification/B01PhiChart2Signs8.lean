import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_8 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_8 f x s r m := by
  have hid : c85_8 f x s r m=((1+r)*((1+x)*((1+f)*((1+f)*((f*((x*((x*(4*((s*((s*((1+m)*((1+m)*((1+r)*((1+r)*((r*(1+m))+m))))))+((1+m)*((1+r)*(2*((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))))+((r*((r*((r*((1+m)*((1+m)*(1+m))))+((1+m)*((1+m)*(m*3)))))+((1+m)*(m^2*3))))+m^3))))+((s*((s*((1+m)*((1+r)*((1+r)*((r*((1+m)*((m*7)+6)))+(m*((m*7)+6)))))))+((1+r)*((r*((r*((1+m)*((1+m)*(2*((m*7)+6)))))+((1+m)*((m*((m*28)+28))+3))))+(m*((m*((m*14)+16))+3))))))+((r*((r*((r*((1+m)*((1+m)*((m*7)+6))))+((1+m)*((m*((m*21)+22))+3))))+(m*((m*((m*21)+26))+6))))+(m^2*((m*7)+3))))))+((1+r)*((1+s)*((s*((1+m)*((1+r)*((r*((1+m)*((m*3)+2)))+(m*((m*3)+2))))))+((r*((r*((1+m)*((1+m)*((m*3)+2))))+((1+m)*(m*(2*((m*3)+2))))))+(m^2*((m*3)+2))))))))+((1+x)*(r*((x*((s*((s*((1+m)*((1+m)*((1+r)*(1+r)))))+((1+m)*((1+r)*(2*((r*(1+m))+m))))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))+((1+m)*((1+r)*((1+s)*((s*((1+m)*(1+r)))+((r*(1+m))+m))))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b18, b2, b25, b26, b3, b5, b57, b58, b7, b70, b73, b74, b8, b9, c10_0, c10_1, c17_0, c19_0, c1_0, c20_0, c20_1, c23_0, c23_1, c24_0, c24_1, c27_0, c27_1, c28_0, c28_1, c29_0, c29_1, c33_0, c33_1, c34_0, c34_1, c35_0, c35_1, c37_0, c37_2, c38_0, c38_1, c39_0, c39_2, c40_0, c40_2, c41_0, c41_2, c53_0, c54_0, c55_0, c55_1, c56_0, c56_2, c59_0, c59_1, c60_0, c60_1, c61_0, c61_1, c63_0, c63_2, c64_0, c64_1, c65_2, c65_4, c66_0, c66_2, c67_0, c67_2, c68_6, c71_0, c72_8, c75_0, c75_2, c76_6, c83_6, c84_6, c85_8]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
