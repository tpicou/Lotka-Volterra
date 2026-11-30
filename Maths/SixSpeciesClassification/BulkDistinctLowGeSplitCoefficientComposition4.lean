import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientComposition3

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n56_eq (a E f l x y z s v : ℝ) : n56 a E f l x y z s v=p56 a E f l x y z s v := by
  unfold n56
  rw [n55_eq]
  simp only [p56, p55, c56_0, c56_1, c56_2, c56_3, c56_4, c56_5, c56_6, c56_7, c56_8, c56_9]
  ring


theorem n57_eq (a E f l x y z s v : ℝ) : n57 a E f l x y z s v=p57 a E f l x y z s v := by
  unfold n57
  rw [n56_eq]
  simp only [p57, p56, c57_0, c57_1, c57_2, c57_3, c57_4, c57_5, c57_6, c57_7, c57_8, c57_9]
  ring


theorem n58_eq (a E f l x y z s v : ℝ) : n58 a E f l x y z s v=p58 a E f l x y z s v := by
  unfold n58
  rw [n57_eq]
  simp only [p58, p57, c58_0, c58_1, c58_2, c58_3, c58_4, c58_5, c58_6, c58_7, c58_8, c58_9]
  ring


theorem n59_eq (a E f l x y z s v : ℝ) : n59 a E f l x y z s v=p59 a E f l x y z s v := by
  unfold n59
  rw [n54_eq, n58_eq]
  simp only [p59, p54, p58, c59_0, c59_1, c59_2, c59_3, c59_4, c59_5, c59_6, c59_7, c59_8, c59_9]
  ring


theorem n60_eq (a E f l x y z s v : ℝ) : n60 a E f l x y z s v=p60 a E f l x y z s v := by
  unfold n60
  rw [n32_eq]
  simp only [p60, p32, c60_0, c60_1, c60_2, c60_3, c60_4, c60_5, c60_6, c60_7, c60_8, c60_9]
  ring


theorem n61_eq (a E f l x y z s v : ℝ) : n61 a E f l x y z s v=p61 a E f l x y z s v := by
  unfold n61
  rw [n60_eq, n13_eq]
  simp only [p61, p60, p13, c61_0, c61_1, c61_2, c61_3, c61_4, c61_5, c61_6, c61_7, c61_8, c61_9, c61_10, c61_11, c61_12, c61_13, c61_14]
  ring


theorem n62_eq (a E f l x y z s v : ℝ) : n62 a E f l x y z s v=p62 a E f l x y z s v := by
  unfold n62
  rw [n61_eq]
  simp only [p62, p61, c62_0, c62_1, c62_2, c62_3, c62_4, c62_5, c62_6, c62_7, c62_8, c62_9, c62_10, c62_11, c62_12, c62_13, c62_14]
  ring


theorem n63_eq (a E f l x y z s v : ℝ) : n63 a E f l x y z s v=p63 a E f l x y z s v := by
  unfold n63
  rw [n59_eq, n62_eq]
  simp only [p63, p59, p62, c63_0, c63_1, c63_2, c63_3, c63_4, c63_5, c63_6, c63_7, c63_8, c63_9, c63_10, c63_11, c63_12, c63_13, c63_14]
  ring


theorem n65_eq (a E f l x y z s v : ℝ) : n65 a E f l x y z s v=p65 a E f l x y z s v := by
  unfold n65
  rw [n13_eq]
  simp only [p65, p13, c65_0, c65_1]
  ring


theorem n66_eq (a E f l x y z s v : ℝ) : n66 a E f l x y z s v=p66 a E f l x y z s v := by
  unfold n66
  rw [n65_eq, n48_eq]
  simp only [p66, p65, p48, c66_0, c66_1]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
