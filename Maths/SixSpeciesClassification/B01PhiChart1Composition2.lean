import Maths.SixSpeciesClassification.B01PhiChart1Composition1

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n35_eq (a E f l x c s v t : ℝ) : n35 a E f l x c s v t=p35 a E f l x c s v t := by
  unfold n35
  rw [n34_eq]
  simp only [p35, p34, c35_0]
  ring


theorem n36_eq (a E f l x c s v t : ℝ) : n36 a E f l x c s v t=p36 a E f l x c s v t := by
  unfold n36
  rw [n32_eq, n35_eq]
  simp only [p36, p32, p35, c36_0, c36_1, c36_2, c36_3, c36_4]
  ring


theorem n37_eq (a E f l x c s v t : ℝ) : n37 a E f l x c s v t=p37 a E f l x c s v t := by
  unfold n37
  rw [n36_eq]
  simp only [p37, p36, c37_0, c37_1, c37_2, c37_3, c37_4]
  ring


theorem n38_eq (a E f l x c s v t : ℝ) : n38 a E f l x c s v t=p38 a E f l x c s v t := by
  unfold n38
  rw [n27_eq, n37_eq]
  simp only [p38, p27, p37, c38_0, c38_1, c38_2, c38_3, c38_4]
  ring


theorem n39_eq (a E f l x c s v t : ℝ) : n39 a E f l x c s v t=p39 a E f l x c s v t := by
  unfold n39
  rw [n17_eq, n22_eq]
  simp only [p39, p17, p22, c39_0, c39_1, c39_2, c39_3]
  ring


theorem n40_eq (a E f l x c s v t : ℝ) : n40 a E f l x c s v t=p40 a E f l x c s v t := by
  unfold n40
  rw [n38_eq, n39_eq]
  simp only [p40, p38, p39, c40_0, c40_1, c40_2, c40_3, c40_4, c40_5, c40_6]
  ring


theorem n41_eq (a E f l x c s v t : ℝ) : n41 a E f l x c s v t=p41 a E f l x c s v t := by
  unfold n41
  rw [n10_eq]
  simp only [p41, p10, c41_0, c41_1]
  ring


theorem n42_eq (a E f l x c s v t : ℝ) : n42 a E f l x c s v t=p42 a E f l x c s v t := by
  unfold n42
  rw [n41_eq, n17_eq]
  simp only [p42, p41, p17, c42_0, c42_1, c42_2]
  ring


theorem n43_eq (a E f l x c s v t : ℝ) : n43 a E f l x c s v t=p43 a E f l x c s v t := by
  unfold n43
  rw [n42_eq]
  simp only [p43, p42, c43_0, c43_1, c43_2]
  ring


theorem n44_eq (a E f l x c s v t : ℝ) : n44 a E f l x c s v t=p44 a E f l x c s v t := by
  unfold n44
  rw [n43_eq]
  simp only [p44, p43, c44_0, c44_1, c44_2]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
