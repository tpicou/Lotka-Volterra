import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientComposition3

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n53_eq (a E f x y z s v w : ℝ) : n53 a E f x y z s v w=p53 a E f x y z s v w := by
  unfold n53
  rw [n52_eq, n4_eq]
  simp only [p53, p52, p4, c53_0, c53_1, c53_2, c53_3]
  ring


theorem n54_eq (a E f x y z s v w : ℝ) : n54 a E f x y z s v w=p54 a E f x y z s v w := by
  unfold n54
  rw [n53_eq]
  simp only [p54, p53, c54_0, c54_1, c54_2, c54_3]
  ring


theorem n55_eq (a E f x y z s v w : ℝ) : n55 a E f x y z s v w=p55 a E f x y z s v w := by
  unfold n55
  rw [n50_eq, n54_eq]
  simp only [p55, p50, p54, c55_0, c55_1, c55_2, c55_3]
  ring


theorem n57_eq (a E f x y z s v w : ℝ) : n57 a E f x y z s v w=p57 a E f x y z s v w := by
  unfold n57
  rw [n0_eq]
  simp only [p57, p0, c57_0, c57_1]
  ring


theorem n58_eq (a E f x y z s v w : ℝ) : n58 a E f x y z s v w=p58 a E f x y z s v w := by
  unfold n58
  rw [n57_eq, n55_eq]
  simp only [p58, p57, p55, c58_0, c58_1, c58_2, c58_3, c58_4, c58_5, c58_6, c58_7]
  ring


theorem n59_eq (a E f x y z s v w : ℝ) : n59 a E f x y z s v w=p59 a E f x y z s v w := by
  unfold n59
  rw [n58_eq, n18_eq]
  simp only [p59, p58, p18, c59_0, c59_1, c59_2, c59_3, c59_4, c59_5, c59_6, c59_7]
  ring


theorem n60_eq (a E f x y z s v w : ℝ) : n60 a E f x y z s v w=p60 a E f x y z s v w := by
  unfold n60
  rw [n35_eq]
  simp only [p60, p35, c60_0, c60_1, c60_2, c60_3, c60_4, c60_5, c60_6, c60_7, c60_8, c60_9, c60_10, c60_11]
  ring


theorem n61_eq (a E f x y z s v w : ℝ) : n61 a E f x y z s v w=p61 a E f x y z s v w := by
  unfold n61
  rw [n60_eq]
  simp only [p61, p60, c61_0, c61_1, c61_2, c61_3, c61_4, c61_5, c61_6, c61_7, c61_8, c61_9, c61_10, c61_11]
  ring


theorem n62_eq (a E f x y z s v w : ℝ) : n62 a E f x y z s v w=p62 a E f x y z s v w := by
  unfold n62
  rw [n61_eq]
  simp only [p62, p61, c62_0, c62_1, c62_2, c62_3, c62_4, c62_5, c62_6, c62_7, c62_8, c62_9, c62_10, c62_11]
  ring


theorem n63_eq (a E f x y z s v w : ℝ) : n63 a E f x y z s v w=p63 a E f x y z s v w := by
  unfold n63
  rw [n62_eq]
  simp only [p63, p62, c63_0, c63_1, c63_2, c63_3, c63_4, c63_5, c63_6, c63_7, c63_8, c63_9, c63_10, c63_11]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
