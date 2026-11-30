import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientComposition0

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n23_eq (a E f g l u z s w : ℝ) : n23 a E f g l u z s w=p23 a E f g l u z s w := by
  unfold n23
  rw [n10_eq, n22_eq]
  simp only [p23, p10, p22, c23_0, c23_1, c23_2, c23_3, c23_4, c23_5, c23_6, c23_7]
  ring


theorem n24_eq (a E f g l u z s w : ℝ) : n24 a E f g l u z s w=p24 a E f g l u z s w := by
  unfold n24
  rw [n6_eq]
  simp only [p24, p6, c24_0]
  ring


theorem n25_eq (a E f g l u z s w : ℝ) : n25 a E f g l u z s w=p25 a E f g l u z s w := by
  unfold n25
  rw [n24_eq]
  simp only [p25, p24, c25_0]
  ring


theorem n26_eq (a E f g l u z s w : ℝ) : n26 a E f g l u z s w=p26 a E f g l u z s w := by
  unfold n26
  rw [n23_eq, n25_eq]
  simp only [p26, p23, p25, c26_0, c26_1, c26_2, c26_3, c26_4, c26_5, c26_6, c26_7, c26_8]
  ring


theorem n27_eq (a E f g l u z s w : ℝ) : n27 a E f g l u z s w=p27 a E f g l u z s w := by
  unfold n27
  rw [n26_eq]
  simp only [p27, p26, c27_0, c27_1, c27_2, c27_3, c27_4, c27_5, c27_6, c27_7, c27_8]
  ring


theorem n31_eq (a E f g l u z s w : ℝ) : n31 a E f g l u z s w=p31 a E f g l u z s w := by
  unfold n31
  rw [n27_eq]
  simp only [p31, p27, c31_0, c31_1, c31_2, c31_3, c31_4, c31_5, c31_6, c31_7, c31_8]
  ring


theorem n32_eq (a E f g l u z s w : ℝ) : n32 a E f g l u z s w=p32 a E f g l u z s w := by
  unfold n32
  rw [n10_eq]
  simp only [p32, p10, c32_0, c32_1]
  ring


theorem n33_eq (a E f g l u z s w : ℝ) : n33 a E f g l u z s w=p33 a E f g l u z s w := by
  unfold n33
  rw [n32_eq, n22_eq]
  simp only [p33, p32, p22, c33_0, c33_1, c33_2, c33_3, c33_4, c33_5, c33_6, c33_7]
  ring


theorem n34_eq (a E f g l u z s w : ℝ) : n34 a E f g l u z s w=p34 a E f g l u z s w := by
  unfold n34
  rw [n33_eq, n25_eq]
  simp only [p34, p33, p25, c34_0, c34_1, c34_2, c34_3, c34_4, c34_5, c34_6, c34_7, c34_8]
  ring


theorem n35_eq (a E f g l u z s w : ℝ) : n35 a E f g l u z s w=p35 a E f g l u z s w := by
  unfold n35
  rw [n34_eq]
  simp only [p35, p34, c35_0, c35_1, c35_2, c35_3, c35_4, c35_5, c35_6, c35_7, c35_8]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
