import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientComposition1

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n35_eq (a E f l x y z s v : ℝ) : n35 a E f l x y z s v=p35 a E f l x y z s v := by
  unfold n35
  rw [n6_eq]
  simp only [p35, p6, c35_0]
  ring


theorem n36_eq (a E f l x y z s v : ℝ) : n36 a E f l x y z s v=p36 a E f l x y z s v := by
  unfold n36
  rw [n35_eq]
  simp only [p36, p35, c36_0]
  ring


theorem n37_eq (a E f l x y z s v : ℝ) : n37 a E f l x y z s v=p37 a E f l x y z s v := by
  unfold n37
  rw [n36_eq]
  simp only [p37, p36, c37_0]
  ring


theorem n38_eq (a E f l x y z s v : ℝ) : n38 a E f l x y z s v=p38 a E f l x y z s v := by
  unfold n38
  rw [n34_eq, n37_eq]
  simp only [p38, p34, p37, c38_0, c38_1, c38_2, c38_3, c38_4]
  ring


theorem n39_eq (a E f l x y z s v : ℝ) : n39 a E f l x y z s v=p39 a E f l x y z s v := by
  unfold n39
  rw [n38_eq]
  simp only [p39, p38, c39_0, c39_1, c39_2, c39_3, c39_4]
  ring


theorem n40_eq (a E f l x y z s v : ℝ) : n40 a E f l x y z s v=p40 a E f l x y z s v := by
  unfold n40
  rw [n29_eq, n39_eq]
  simp only [p40, p29, p39, c40_0, c40_1, c40_2, c40_3, c40_4, c40_5, c40_6, c40_7, c40_8, c40_9]
  ring


theorem n41_eq (a E f l x y z s v : ℝ) : n41 a E f l x y z s v=p41 a E f l x y z s v := by
  unfold n41
  rw [n13_eq, n40_eq]
  simp only [p41, p13, p40, c41_0, c41_1, c41_2, c41_3, c41_4, c41_5, c41_6, c41_7, c41_8, c41_9, c41_10, c41_11, c41_12, c41_13, c41_14]
  ring


theorem n42_eq (a E f l x y z s v : ℝ) : n42 a E f l x y z s v=p42 a E f l x y z s v := by
  unfold n42
  rw [n19_eq, n24_eq]
  simp only [p42, p19, p24, c42_0, c42_1, c42_2, c42_3]
  ring


theorem n43_eq (a E f l x y z s v : ℝ) : n43 a E f l x y z s v=p43 a E f l x y z s v := by
  unfold n43
  rw [n41_eq, n42_eq]
  simp only [p43, p41, p42, c43_0, c43_1, c43_2, c43_3, c43_4, c43_5, c43_6, c43_7, c43_8, c43_9, c43_10, c43_11, c43_12, c43_13, c43_14]
  ring


theorem n44_eq (a E f l x y z s v : ℝ) : n44 a E f l x y z s v=p44 a E f l x y z s v := by
  unfold n44
  rw [n10_eq]
  simp only [p44, p10, c44_0, c44_1]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
