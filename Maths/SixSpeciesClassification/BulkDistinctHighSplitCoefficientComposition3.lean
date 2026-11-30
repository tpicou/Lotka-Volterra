import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientComposition2

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n48_eq (a E f g l u z s w : ℝ) : n48 a E f g l u z s w=p48 a E f g l u z s w := by
  unfold n48
  rw [n47_eq, n17_eq]
  simp only [p48, p47, p17, c48_0, c48_1, c48_2, c48_3, c48_4, c48_5, c48_6, c48_7]
  ring


theorem n49_eq (a E f g l u z s w : ℝ) : n49 a E f g l u z s w=p49 a E f g l u z s w := by
  unfold n49
  rw [n48_eq]
  simp only [p49, p48, c49_0, c49_1, c49_2, c49_3, c49_4, c49_5, c49_6, c49_7]
  ring


theorem n50_eq (a E f g l u z s w : ℝ) : n50 a E f g l u z s w=p50 a E f g l u z s w := by
  unfold n50
  rw [n49_eq]
  simp only [p50, p49, c50_0, c50_1, c50_2, c50_3, c50_4, c50_5, c50_6, c50_7]
  ring


theorem n51_eq (a E f g l u z s w : ℝ) : n51 a E f g l u z s w=p51 a E f g l u z s w := by
  unfold n51
  rw [n31_eq]
  simp only [p51, p31, c51_0, c51_1, c51_2, c51_3, c51_4, c51_5, c51_6, c51_7, c51_8]
  ring


theorem n52_eq (a E f g l u z s w : ℝ) : n52 a E f g l u z s w=p52 a E f g l u z s w := by
  unfold n52
  rw [n51_eq]
  simp only [p52, p51, c52_0, c52_1, c52_2, c52_3, c52_4, c52_5, c52_6, c52_7, c52_8]
  ring


theorem n53_eq (a E f g l u z s w : ℝ) : n53 a E f g l u z s w=p53 a E f g l u z s w := by
  unfold n53
  rw [n52_eq]
  simp only [p53, p52, c53_0, c53_1, c53_2, c53_3, c53_4, c53_5, c53_6, c53_7, c53_8]
  ring


theorem n54_eq (a E f g l u z s w : ℝ) : n54 a E f g l u z s w=p54 a E f g l u z s w := by
  unfold n54
  rw [n50_eq, n53_eq]
  simp only [p54, p50, p53, c54_0, c54_1, c54_2, c54_3, c54_4, c54_5, c54_6, c54_7, c54_8]
  ring


theorem n55_eq (a E f g l u z s w : ℝ) : n55 a E f g l u z s w=p55 a E f g l u z s w := by
  unfold n55
  rw [n31_eq, n17_eq]
  simp only [p55, p31, p17, c55_0, c55_1, c55_2, c55_3, c55_4, c55_5, c55_6, c55_7, c55_8, c55_9, c55_10, c55_11, c55_12, c55_13]
  ring


theorem n56_eq (a E f g l u z s w : ℝ) : n56 a E f g l u z s w=p56 a E f g l u z s w := by
  unfold n56
  rw [n55_eq]
  simp only [p56, p55, c56_0, c56_1, c56_2, c56_3, c56_4, c56_5, c56_6, c56_7, c56_8, c56_9, c56_10, c56_11, c56_12, c56_13]
  ring


theorem n57_eq (a E f g l u z s w : ℝ) : n57 a E f g l u z s w=p57 a E f g l u z s w := by
  unfold n57
  rw [n56_eq]
  simp only [p57, p56, c57_0, c57_1, c57_2, c57_3, c57_4, c57_5, c57_6, c57_7, c57_8, c57_9, c57_10, c57_11, c57_12, c57_13]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
