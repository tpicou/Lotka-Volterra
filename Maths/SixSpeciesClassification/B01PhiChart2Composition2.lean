import Maths.SixSpeciesClassification.B01PhiChart2Composition1

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n35_eq (a E f x c s g r m : ℝ) : n35 a E f x c s g r m=p35 a E f x c s g r m := by
  unfold n35
  rw [n24_eq, n34_eq]
  simp only [p35, p24, p34, c35_0, c35_1, c35_2, c35_3, c35_4]
  ring


theorem n36_eq (a E f x c s g r m : ℝ) : n36 a E f x c s g r m=p36 a E f x c s g r m := by
  unfold n36
  rw [n6_eq, n19_eq]
  simp only [p36, p6, p19, c36_0, c36_1]
  ring


theorem n37_eq (a E f x c s g r m : ℝ) : n37 a E f x c s g r m=p37 a E f x c s g r m := by
  unfold n37
  rw [n35_eq, n36_eq]
  simp only [p37, p35, p36, c37_0, c37_1, c37_2, c37_3, c37_4, c37_5, c37_6]
  ring


theorem n38_eq (a E f x c s g r m : ℝ) : n38 a E f x c s g r m=p38 a E f x c s g r m := by
  unfold n38
  rw [n10_eq]
  simp only [p38, p10, c38_0, c38_1]
  ring


theorem n39_eq (a E f x c s g r m : ℝ) : n39 a E f x c s g r m=p39 a E f x c s g r m := by
  unfold n39
  rw [n38_eq, n6_eq]
  simp only [p39, p38, p6, c39_0, c39_1, c39_2]
  ring


theorem n40_eq (a E f x c s g r m : ℝ) : n40 a E f x c s g r m=p40 a E f x c s g r m := by
  unfold n40
  rw [n39_eq]
  simp only [p40, p39, c40_0, c40_1, c40_2]
  ring


theorem n41_eq (a E f x c s g r m : ℝ) : n41 a E f x c s g r m=p41 a E f x c s g r m := by
  unfold n41
  rw [n40_eq]
  simp only [p41, p40, c41_0, c41_1, c41_2]
  ring


theorem n43_eq (a E f x c s g r m : ℝ) : n43 a E f x c s g r m=p43 a E f x c s g r m := by
  unfold n43
  rw [n0_eq]
  simp only [p43, p0, c43_0, c43_1]
  ring


theorem n44_eq (a E f x c s g r m : ℝ) : n44 a E f x c s g r m=p44 a E f x c s g r m := by
  unfold n44
  rw [n43_eq, n41_eq]
  simp only [p44, p43, p41, c44_0, c44_1, c44_2, c44_3, c44_4, c44_5]
  ring


theorem n45_eq (a E f x c s g r m : ℝ) : n45 a E f x c s g r m=p45 a E f x c s g r m := by
  unfold n45
  rw [n44_eq]
  simp only [p45, p44, c45_0, c45_1, c45_2, c45_3, c45_4, c45_5]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
