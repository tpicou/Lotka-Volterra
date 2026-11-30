import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientComposition1

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n33_eq (a E f x y z s v w : ℝ) : n33 a E f x y z s v w=p33 a E f x y z s v w := by
  unfold n33
  rw [n32_eq]
  simp only [p33, p32, c33_0]
  ring


theorem n34_eq (a E f x y z s v w : ℝ) : n34 a E f x y z s v w=p34 a E f x y z s v w := by
  unfold n34
  rw [n33_eq]
  simp only [p34, p33, c34_0]
  ring


theorem n35_eq (a E f x y z s v w : ℝ) : n35 a E f x y z s v w=p35 a E f x y z s v w := by
  unfold n35
  rw [n31_eq, n34_eq]
  simp only [p35, p31, p34, c35_0, c35_1, c35_2, c35_3, c35_4, c35_5, c35_6, c35_7, c35_8, c35_9, c35_10, c35_11]
  ring


theorem n36_eq (a E f x y z s v w : ℝ) : n36 a E f x y z s v w=p36 a E f x y z s v w := by
  unfold n36
  rw [n10_eq]
  simp only [p36, p10, c36_0, c36_1]
  ring


theorem n37_eq (a E f x y z s v w : ℝ) : n37 a E f x y z s v w=p37 a E f x y z s v w := by
  unfold n37
  rw [n36_eq, n25_eq]
  simp only [p37, p36, p25, c37_0, c37_1, c37_2, c37_3, c37_4, c37_5]
  ring


theorem n38_eq (a E f x y z s v w : ℝ) : n38 a E f x y z s v w=p38 a E f x y z s v w := by
  unfold n38
  rw [n5_eq]
  simp only [p38, p5, c38_0]
  ring


theorem n39_eq (a E f x y z s v w : ℝ) : n39 a E f x y z s v w=p39 a E f x y z s v w := by
  unfold n39
  rw [n38_eq, n18_eq]
  simp only [p39, p38, p18, c39_0]
  ring


theorem n40_eq (a E f x y z s v w : ℝ) : n40 a E f x y z s v w=p40 a E f x y z s v w := by
  unfold n40
  rw [n39_eq]
  simp only [p40, p39, c40_0]
  ring


theorem n41_eq (a E f x y z s v w : ℝ) : n41 a E f x y z s v w=p41 a E f x y z s v w := by
  unfold n41
  rw [n40_eq]
  simp only [p41, p40, c41_0]
  ring


theorem n42_eq (a E f x y z s v w : ℝ) : n42 a E f x y z s v w=p42 a E f x y z s v w := by
  unfold n42
  rw [n37_eq, n41_eq]
  simp only [p42, p37, p41, c42_0, c42_1, c42_2, c42_3, c42_4, c42_5, c42_6]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
