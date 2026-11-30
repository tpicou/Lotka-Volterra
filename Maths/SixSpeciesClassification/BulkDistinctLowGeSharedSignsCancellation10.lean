import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns

open Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem sign_c88_36 (f l x s v : ℝ) (hf:0<f) (hl:0<l) (hx:0<x) (hs:0≤s) (hv:0≤v) : 0<c88_36 f l x s v := by
  have hid : c88_36 f l x s v=((1+s)*((1+x)*((1+x)*((1+x)*((1+f)*((f*((f*((f*((f*((l*((1+s)*((1+x)*((x*2)+1))))+((x*((x*(s*2))+((s*3)+1)))+s)))+((l*((l*((1+s)*(v*((x*((x*2)+2))+1))))+((x*((x*(4*((s*((v*1)+2))+2)))+((s*((v*5)+13))+((v*2)+13))))+((s*((v*2)+5))+((v*1)+5)))))+((x*((x*(s*8))+((s*13)+4)))+((s*5)+1)))))+((l*((l*(v*((x*((x*(2*((s*((v*1)+3))+3)))+((s*(2*((v*1)+4)))+((v*1)+8))))+((1+s)*((v*1)+4)))))+((x*((x*(12*((s*(1+v))+1)))+((s*((v*19)+21))+(7*((v*1)+3)))))+((s*((1+v)*9))+((v*5)+9)))))+((x*((x*(s*12))+((s*((v*1)+21))+6)))+((s*((v*1)+9))+3)))))+((l*((l*(v*((x*((x*(2*((s*((v*2)+3))+3)))+((s*((v*7)+10))+((v*3)+10))))+((s*((v*4)+5))+((v*3)+5)))))+((x*((x*(4*((s*((v*3)+2))+2)))+((s*((v*((v*2)+23))+15))+((v*8)+15))))+((s*((v*((v*2)+12))+7))+((1+v)*7)))))+((x*((x*(s*8))+((s*((v*2)+15))+4)))+((s*((v*2)+7))+3)))))+((1+x)*((l*((l*(v*((x*(2*((s*(1+v))+1)))+((1+v)*((s*((v*1)+2))+2)))))+((x*(2*((s*((v*2)+1))+1)))+((s*((v*((v*2)+5))+2))+((v*3)+2)))))+((x*(s*2))+((s*((v*1)+2))+1)))))))))) := by
    dsimp only [b11, b12, b14, b15, b16, b2, b22, b23, b3, b4, b50, b7, b8, b9, c10_1, c13_0, c18_0, c19_0, c1_0, c20_0, c21_0, c24_0, c25_1, c26_0, c27_0, c28_1, c28_2, c29_2, c29_4, c32_2, c32_4, c33_1, c34_1, c35_0, c36_0, c37_0, c38_1, c38_2, c39_1, c39_2, c40_2, c40_4, c41_3, c41_6, c43_3, c43_6, c44_1, c45_1, c46_1, c47_2, c49_2, c51_0, c52_2, c53_2, c54_2, c55_2, c56_2, c57_2, c58_2, c59_2, c60_2, c61_3, c62_3, c63_3, c68_0, c69_1, c6_0, c70_2, c71_2, c72_3, c73_3, c76_3, c77_1, c78_2, c78_4, c79_16, c80_36, c81_0, c82_0, c83_4, c84_5, c85_5, c86_5, c87_5, c88_36]
    ring
  rw [hid]
  positivity


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns
