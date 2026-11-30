import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientComposition2

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n43_eq (a E f x y z s v w : ℝ) : n43 a E f x y z s v w=p43 a E f x y z s v w := by
  unfold n43
  rw [n13_eq]
  simp only [p43, p13, c43_0, c43_1]
  ring


theorem n44_eq (a E f x y z s v w : ℝ) : n44 a E f x y z s v w=p44 a E f x y z s v w := by
  unfold n44
  rw [n42_eq]
  simp only [p44, p42, c44_0, c44_1, c44_2, c44_3, c44_4, c44_5, c44_6]
  ring


theorem n45_eq (a E f x y z s v w : ℝ) : n45 a E f x y z s v w=p45 a E f x y z s v w := by
  unfold n45
  rw [n31_eq, n44_eq]
  simp only [p45, p31, p44, c45_0, c45_1, c45_2, c45_3, c45_4, c45_5, c45_6, c45_7, c45_8, c45_9, c45_10, c45_11]
  ring


theorem n46_eq (a E f x y z s v w : ℝ) : n46 a E f x y z s v w=p46 a E f x y z s v w := by
  unfold n46
  rw [n43_eq, n45_eq]
  simp only [p46, p43, p45, c46_0, c46_1, c46_2, c46_3, c46_4, c46_5, c46_6, c46_7, c46_8, c46_9, c46_10, c46_11, c46_12, c46_13, c46_14, c46_15, c46_16]
  ring


theorem n47_eq (a E f x y z s v w : ℝ) : n47 a E f x y z s v w=p47 a E f x y z s v w := by
  unfold n47
  rw [n17_eq, n25_eq]
  simp only [p47, p17, p25, c47_0, c47_1, c47_2]
  ring


theorem n48_eq (a E f x y z s v w : ℝ) : n48 a E f x y z s v w=p48 a E f x y z s v w := by
  unfold n48
  rw [n46_eq, n47_eq]
  simp only [p48, p46, p47, c48_0, c48_1, c48_2, c48_3, c48_4, c48_5, c48_6, c48_7, c48_8, c48_9, c48_10, c48_11, c48_12, c48_13, c48_14, c48_15, c48_16]
  ring


theorem n49_eq (a E f x y z s v w : ℝ) : n49 a E f x y z s v w=p49 a E f x y z s v w := by
  unfold n49
  rw [n4_eq]
  simp only [p49, p4, c49_0]
  ring


theorem n50_eq (a E f x y z s v w : ℝ) : n50 a E f x y z s v w=p50 a E f x y z s v w := by
  unfold n50
  rw [n49_eq]
  simp only [p50, p49, c50_0]
  ring


theorem n51_eq (a E f x y z s v w : ℝ) : n51 a E f x y z s v w=p51 a E f x y z s v w := by
  unfold n51
  rw [n10_eq]
  simp only [p51, p10, c51_0, c51_1]
  ring


theorem n52_eq (a E f x y z s v w : ℝ) : n52 a E f x y z s v w=p52 a E f x y z s v w := by
  unfold n52
  rw [n51_eq, n13_eq]
  simp only [p52, p51, p13, c52_0, c52_1, c52_2, c52_3]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
