import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientComposition4

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n64_eq (a E f x y z s v w : ℝ) : n64 a E f x y z s v w=p64 a E f x y z s v w := by
  unfold n64
  rw [n59_eq, n63_eq]
  simp only [p64, p59, p63, c64_0, c64_1, c64_2, c64_3, c64_4, c64_5, c64_6, c64_7, c64_8, c64_9, c64_10, c64_11]
  ring


theorem n65_eq (a E f x y z s v w : ℝ) : n65 a E f x y z s v w=p65 a E f x y z s v w := by
  unfold n65
  rw [n35_eq, n4_eq]
  simp only [p65, p35, p4, c65_0, c65_1, c65_2, c65_3, c65_4, c65_5, c65_6, c65_7, c65_8, c65_9, c65_10, c65_11]
  ring


theorem n66_eq (a E f x y z s v w : ℝ) : n66 a E f x y z s v w=p66 a E f x y z s v w := by
  unfold n66
  rw [n65_eq]
  simp only [p66, p65, c66_0, c66_1, c66_2, c66_3, c66_4, c66_5, c66_6, c66_7, c66_8, c66_9, c66_10, c66_11]
  ring


theorem n67_eq (a E f x y z s v w : ℝ) : n67 a E f x y z s v w=p67 a E f x y z s v w := by
  unfold n67
  rw [n66_eq]
  simp only [p67, p66, c67_0, c67_1, c67_2, c67_3, c67_4, c67_5, c67_6, c67_7, c67_8, c67_9, c67_10, c67_11]
  ring


theorem n68_eq (a E f x y z s v w : ℝ) : n68 a E f x y z s v w=p68 a E f x y z s v w := by
  unfold n68
  rw [n64_eq, n67_eq]
  simp only [p68, p64, p67, c68_0, c68_1, c68_2, c68_3, c68_4, c68_5, c68_6, c68_7, c68_8, c68_9, c68_10, c68_11, c68_12, c68_13, c68_14, c68_15, c68_16]
  ring


theorem n74_eq (a E f x y z s v w : ℝ) : n74 a E f x y z s v w=p74 a E f x y z s v w := by
  unfold n74
  rw [n10_eq, n13_eq]
  simp only [p74, p10, p13, c74_0, c74_1, c74_2, c74_3]
  ring


theorem n75_eq (a E f x y z s v w : ℝ) : n75 a E f x y z s v w=p75 a E f x y z s v w := by
  unfold n75
  rw [n74_eq]
  simp only [p75, p74, c75_0, c75_1, c75_2, c75_3]
  ring


theorem n76_eq (a E f x y z s v w : ℝ) : n76 a E f x y z s v w=p76 a E f x y z s v w := by
  unfold n76
  rw [n75_eq]
  simp only [p76, p75, c76_0, c76_1, c76_2, c76_3]
  ring


theorem n77_eq (a E f x y z s v w : ℝ) : n77 a E f x y z s v w=p77 a E f x y z s v w := by
  unfold n77
  rw [n76_eq]
  simp only [p77, p76, c77_0, c77_1, c77_2, c77_3]
  ring


theorem n78_eq (a E f x y z s v w : ℝ) : n78 a E f x y z s v w=p78 a E f x y z s v w := by
  unfold n78
  rw [n77_eq]
  simp only [p78, p77, c78_0, c78_1, c78_2, c78_3]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
