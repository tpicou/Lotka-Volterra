import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem coeff_13 (f x s r m : ℝ) (hf:0<f) (hx:0<x) (hs:0≤s) (hr:0<r) (hm:0<m) : 0<c85_13 f x s r m := by
  have hid : c85_13 f x s r m=((1+r)*((1+r)*((1+s)*((1+f)*((f*((f*((x*((x*((x*(4*((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))+(2*((s*((1+r)*((r*((1+m)*((m*4)+3)))+(m*((m*4)+3)))))+((r*((r*((1+m)*((m*4)+3)))+(m*((m*8)+7))))+(m^2*4))))))+((s*((1+r)*((r*((1+m)*((m*5)+4)))+(m*((m*5)+4)))))+((r*((r*((1+m)*((m*5)+4)))+(m*((m*10)+9))))+(m^2*5)))))+((s*((1+m)*((1+r)*((r*(1+m))+m))))+((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2))))+((1+x)*((x*((x*(2*((s*((1+m)*((1+r)*((r*((m*2)+3))+(m*2)))))+((r*((r*((1+m)*((m*2)+3)))+(m*((m*4)+5))))+(m^2*2)))))+((s*((1+r)*((r*((m*((m*6)+13))+6))+(m*(2*((m*3)+2))))))+((r*((r*((m*((m*6)+13))+6))+(m*((m*12)+13))))+(m^2*6)))))+((s*((1+r)*((r*((1+m)*((1+m)*2)))+(m*((m*2)+1)))))+(2*((r*((r*((1+m)*(1+m)))+((1+m)*(m*2))))+m^2)))))))+((1+x)*((1+x)*(r*((x*(2*((s*((1+m)*(1+r)))+((r*(1+m))+m))))+((s*((1+r)*((m*2)+1)))+((r*((m*2)+1))+(m*2)))))))))))) := by
    dsimp only [b11, b12, b13, b14, b15, b16, b18, b2, b25, b26, b3, b5, b57, b58, b7, b70, b73, b74, b8, b9, c10_0, c17_0, c19_0, c20_0, c21_0, c22_0, c23_0, c23_2, c24_0, c24_2, c27_0, c27_2, c28_0, c29_0, c30_0, c31_0, c32_0, c33_0, c33_2, c34_0, c34_2, c35_0, c35_2, c37_0, c37_3, c38_0, c39_0, c40_0, c41_0, c4_0, c53_0, c54_0, c55_0, c56_0, c59_0, c60_0, c61_0, c63_0, c64_0, c64_2, c65_5, c66_0, c67_0, c68_9, c71_0, c72_13, c75_0, c76_9, c83_9, c84_9, c85_13]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
