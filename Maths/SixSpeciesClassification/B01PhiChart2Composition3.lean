import Maths.SixSpeciesClassification.B01PhiChart2Composition2

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n50_eq (a E f x c s g r m : ℝ) : n50 a E f x c s g r m=p50 a E f x c s g r m := by
  unfold n50
  rw [n27_eq]
  simp only [p50, p27, c50_0, c50_1, c50_2, c50_3, c50_4]
  ring


theorem n51_eq (a E f x c s g r m : ℝ) : n51 a E f x c s g r m=p51 a E f x c s g r m := by
  unfold n51
  rw [n45_eq, n50_eq]
  simp only [p51, p45, p50, c51_0, c51_1, c51_2, c51_3, c51_4, c51_5, c51_6]
  ring


theorem n52_eq (a E f x c s g r m : ℝ) : n52 a E f x c s g r m=p52 a E f x c s g r m := by
  unfold n52
  rw [n6_eq]
  simp only [p52, p6, c52_0]
  ring


theorem n53_eq (a E f x c s g r m : ℝ) : n53 a E f x c s g r m=p53 a E f x c s g r m := by
  unfold n53
  rw [n52_eq]
  simp only [p53, p52, c53_0, c53_1]
  ring


theorem n54_eq (a E f x c s g r m : ℝ) : n54 a E f x c s g r m=p54 a E f x c s g r m := by
  unfold n54
  rw [n53_eq]
  simp only [p54, p53, c54_0, c54_1]
  ring


theorem n55_eq (a E f x c s g r m : ℝ) : n55 a E f x c s g r m=p55 a E f x c s g r m := by
  unfold n55
  rw [n10_eq]
  simp only [p55, p10, c55_0, c55_1]
  ring


theorem n56_eq (a E f x c s g r m : ℝ) : n56 a E f x c s g r m=p56 a E f x c s g r m := by
  unfold n56
  rw [n54_eq, n55_eq]
  simp only [p56, p54, p55, c56_0, c56_1, c56_2]
  ring


theorem n59_eq (a E f x c s g r m : ℝ) : n59 a E f x c s g r m=p59 a E f x c s g r m := by
  unfold n59
  rw [n10_eq]
  simp only [p59, p10, c59_0, c59_1]
  ring


theorem n60_eq (a E f x c s g r m : ℝ) : n60 a E f x c s g r m=p60 a E f x c s g r m := by
  unfold n60
  rw [n59_eq]
  simp only [p60, p59, c60_0, c60_1]
  ring


theorem n61_eq (a E f x c s g r m : ℝ) : n61 a E f x c s g r m=p61 a E f x c s g r m := by
  unfold n61
  rw [n60_eq]
  simp only [p61, p60, c61_0, c61_1]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
