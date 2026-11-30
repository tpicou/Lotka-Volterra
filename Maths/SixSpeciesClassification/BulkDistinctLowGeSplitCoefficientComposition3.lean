import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientComposition2

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n45_eq (a E f l x y z s v : ℝ) : n45 a E f l x y z s v=p45 a E f l x y z s v := by
  unfold n45
  rw [n44_eq]
  simp only [p45, p44, c45_0, c45_1]
  ring


theorem n46_eq (a E f l x y z s v : ℝ) : n46 a E f l x y z s v=p46 a E f l x y z s v := by
  unfold n46
  rw [n45_eq]
  simp only [p46, p45, c46_0, c46_1]
  ring


theorem n47_eq (a E f l x y z s v : ℝ) : n47 a E f l x y z s v=p47 a E f l x y z s v := by
  unfold n47
  rw [n13_eq, n46_eq]
  simp only [p47, p13, p46, c47_0, c47_1, c47_2, c47_3]
  ring


theorem n48_eq (a E f l x y z s v : ℝ) : n48 a E f l x y z s v=p48 a E f l x y z s v := by
  unfold n48
  rw [n19_eq]
  simp only [p48, p19, c48_0, c48_1]
  ring


theorem n49_eq (a E f l x y z s v : ℝ) : n49 a E f l x y z s v=p49 a E f l x y z s v := by
  unfold n49
  rw [n47_eq, n48_eq]
  simp only [p49, p47, p48, c49_0, c49_1, c49_2, c49_3]
  ring


theorem n51_eq (a E f l x y z s v : ℝ) : n51 a E f l x y z s v=p51 a E f l x y z s v := by
  unfold n51
  rw [n0_eq]
  simp only [p51, p0, c51_0, c51_1]
  ring


theorem n52_eq (a E f l x y z s v : ℝ) : n52 a E f l x y z s v=p52 a E f l x y z s v := by
  unfold n52
  rw [n51_eq, n49_eq]
  simp only [p52, p51, p49, c52_0, c52_1, c52_2, c52_3, c52_4, c52_5, c52_6, c52_7]
  ring


theorem n53_eq (a E f l x y z s v : ℝ) : n53 a E f l x y z s v=p53 a E f l x y z s v := by
  unfold n53
  rw [n52_eq]
  simp only [p53, p52, c53_0, c53_1, c53_2, c53_3, c53_4, c53_5, c53_6, c53_7]
  ring


theorem n54_eq (a E f l x y z s v : ℝ) : n54 a E f l x y z s v=p54 a E f l x y z s v := by
  unfold n54
  rw [n53_eq]
  simp only [p54, p53, c54_0, c54_1, c54_2, c54_3, c54_4, c54_5, c54_6, c54_7]
  ring


theorem n55_eq (a E f l x y z s v : ℝ) : n55 a E f l x y z s v=p55 a E f l x y z s v := by
  unfold n55
  rw [n32_eq]
  simp only [p55, p32, c55_0, c55_1, c55_2, c55_3, c55_4, c55_5, c55_6, c55_7, c55_8, c55_9]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
