import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientComposition3

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n58_eq (a E f g l u z s w : ℝ) : n58 a E f g l u z s w=p58 a E f g l u z s w := by
  unfold n58
  rw [n54_eq, n57_eq]
  simp only [p58, p54, p57, c58_0, c58_1, c58_2, c58_3, c58_4, c58_5, c58_6, c58_7, c58_8, c58_9, c58_10, c58_11, c58_12, c58_13]
  ring


theorem n61_eq (a E f g l u z s w : ℝ) : n61 a E f g l u z s w=p61 a E f g l u z s w := by
  unfold n61
  rw [n10_eq, n17_eq]
  simp only [p61, p10, p17, c61_0, c61_1, c61_2, c61_3]
  ring


theorem n62_eq (a E f g l u z s w : ℝ) : n62 a E f g l u z s w=p62 a E f g l u z s w := by
  unfold n62
  rw [n61_eq]
  simp only [p62, p61, c62_0, c62_1, c62_2, c62_3]
  ring


theorem n63_eq (a E f g l u z s w : ℝ) : n63 a E f g l u z s w=p63 a E f g l u z s w := by
  unfold n63
  rw [n62_eq]
  simp only [p63, p62, c63_0, c63_1, c63_2, c63_3]
  ring


theorem n65_eq (a E f g l u z s w : ℝ) : n65 a E f g l u z s w=p65 a E f g l u z s w := by
  unfold n65
  rw [n41_eq, n17_eq]
  simp only [p65, p41, p17, c65_0, c65_1, c65_2, c65_3]
  ring


theorem n66_eq (a E f g l u z s w : ℝ) : n66 a E f g l u z s w=p66 a E f g l u z s w := by
  unfold n66
  rw [n65_eq]
  simp only [p66, p65, c66_0, c66_1, c66_2, c66_3]
  ring


theorem n67_eq (a E f g l u z s w : ℝ) : n67 a E f g l u z s w=p67 a E f g l u z s w := by
  unfold n67
  rw [n66_eq]
  simp only [p67, p66, c67_0, c67_1, c67_2, c67_3]
  ring


theorem n68_eq (a E f g l u z s w : ℝ) : n68 a E f g l u z s w=p68 a E f g l u z s w := by
  unfold n68
  rw [n10_eq]
  simp only [p68, p10, c68_0, c68_1]
  ring


theorem n69_eq (a E f g l u z s w : ℝ) : n69 a E f g l u z s w=p69 a E f g l u z s w := by
  unfold n69
  rw [n68_eq, n17_eq]
  simp only [p69, p68, p17, c69_0, c69_1, c69_2, c69_3]
  ring


theorem n70_eq (a E f g l u z s w : ℝ) : n70 a E f g l u z s w=p70 a E f g l u z s w := by
  unfold n70
  rw [n69_eq, n31_eq]
  simp only [p70, p69, p31, c70_0, c70_1, c70_2, c70_3, c70_4, c70_5, c70_6, c70_7, c70_8]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
