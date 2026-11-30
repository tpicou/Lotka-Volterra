import Maths.SixSpeciesClassification.B01PhiChart2Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n0_eq (a E f x c s g r m : ℝ) : n0 a E f x c s g r m=p0 a E f x c s g r m := by
  unfold n0
  simp only [p0, c0_0]
  ring


theorem n1_eq (a E f x c s g r m : ℝ) : n1 a E f x c s g r m=p1 a E f x c s g r m := by
  unfold n1
  simp only [p1, c1_0]
  ring


theorem n4_eq (a E f x c s g r m : ℝ) : n4 a E f x c s g r m=p4 a E f x c s g r m := by
  unfold n4
  simp only [p4, c4_0]
  ring


theorem n6_eq (a E f x c s g r m : ℝ) : n6 a E f x c s g r m=p6 a E f x c s g r m := by
  unfold n6
  simp only [p6, c6_0]
  ring


theorem n10_eq (a E f x c s g r m : ℝ) : n10 a E f x c s g r m=p10 a E f x c s g r m := by
  unfold n10
  rw [n1_eq]
  simp only [p10, p1, c10_0, c10_1]
  ring


theorem n17_eq (a E f x c s g r m : ℝ) : n17 a E f x c s g r m=p17 a E f x c s g r m := by
  unfold n17
  rw [n0_eq]
  simp only [p17, p0, c17_0, c17_1]
  ring


theorem n19_eq (a E f x c s g r m : ℝ) : n19 a E f x c s g r m=p19 a E f x c s g r m := by
  unfold n19
  rw [n17_eq]
  simp only [p19, p17, c19_0, c19_1]
  ring


theorem n20_eq (a E f x c s g r m : ℝ) : n20 a E f x c s g r m=p20 a E f x c s g r m := by
  unfold n20
  rw [n10_eq, n19_eq]
  simp only [p20, p10, p19, c20_0, c20_1, c20_2, c20_3]
  ring


theorem n21_eq (a E f x c s g r m : ℝ) : n21 a E f x c s g r m=p21 a E f x c s g r m := by
  unfold n21
  rw [n4_eq]
  simp only [p21, p4, c21_0]
  ring


theorem n22_eq (a E f x c s g r m : ℝ) : n22 a E f x c s g r m=p22 a E f x c s g r m := by
  unfold n22
  rw [n21_eq]
  simp only [p22, p21, c22_0]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
