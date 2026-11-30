import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientComposition1

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n36_eq (a E f g l u z s w : ℝ) : n36 a E f g l u z s w=p36 a E f g l u z s w := by
  unfold n36
  rw [n27_eq, n35_eq]
  simp only [p36, p27, p35, c36_0, c36_1, c36_2, c36_3, c36_4, c36_5, c36_6, c36_7, c36_8]
  ring


theorem n38_eq (a E f g l u z s w : ℝ) : n38 a E f g l u z s w=p38 a E f g l u z s w := by
  unfold n38
  rw [n22_eq]
  simp only [p38, p22, c38_0, c38_1, c38_2, c38_3]
  ring


theorem n39_eq (a E f g l u z s w : ℝ) : n39 a E f g l u z s w=p39 a E f g l u z s w := by
  unfold n39
  rw [n36_eq, n38_eq]
  simp only [p39, p36, p38, c39_0, c39_1, c39_2, c39_3, c39_4, c39_5, c39_6, c39_7, c39_8]
  ring


theorem n40_eq (a E f g l u z s w : ℝ) : n40 a E f g l u z s w=p40 a E f g l u z s w := by
  unfold n40
  rw [n10_eq]
  simp only [p40, p10, c40_0, c40_1]
  ring


theorem n41_eq (a E f g l u z s w : ℝ) : n41 a E f g l u z s w=p41 a E f g l u z s w := by
  unfold n41
  rw [n40_eq]
  simp only [p41, p40, c41_0, c41_1]
  ring


theorem n42_eq (a E f g l u z s w : ℝ) : n42 a E f g l u z s w=p42 a E f g l u z s w := by
  unfold n42
  rw [n41_eq]
  simp only [p42, p41, c42_0, c42_1]
  ring


theorem n43_eq (a E f g l u z s w : ℝ) : n43 a E f g l u z s w=p43 a E f g l u z s w := by
  unfold n43
  rw [n42_eq]
  simp only [p43, p42, c43_0, c43_1]
  ring


theorem n45_eq (a E f g l u z s w : ℝ) : n45 a E f g l u z s w=p45 a E f g l u z s w := by
  unfold n45
  rw [n0_eq]
  simp only [p45, p0, c45_0, c45_1]
  ring


theorem n46_eq (a E f g l u z s w : ℝ) : n46 a E f g l u z s w=p46 a E f g l u z s w := by
  unfold n46
  rw [n45_eq, n43_eq]
  simp only [p46, p45, p43, c46_0, c46_1, c46_2, c46_3]
  ring


theorem n47_eq (a E f g l u z s w : ℝ) : n47 a E f g l u z s w=p47 a E f g l u z s w := by
  unfold n47
  rw [n46_eq]
  simp only [p47, p46, c47_0, c47_1, c47_2, c47_3]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
