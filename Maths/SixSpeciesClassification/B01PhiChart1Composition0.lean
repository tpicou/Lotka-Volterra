import Maths.SixSpeciesClassification.B01PhiChart1Base

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n0_eq (a E f l x c s v t : ℝ) : n0 a E f l x c s v t=p0 a E f l x c s v t := by
  unfold n0
  simp only [p0, c0_0]
  ring


theorem n1_eq (a E f l x c s v t : ℝ) : n1 a E f l x c s v t=p1 a E f l x c s v t := by
  unfold n1
  simp only [p1, c1_0]
  ring


theorem n5_eq (a E f l x c s v t : ℝ) : n5 a E f l x c s v t=p5 a E f l x c s v t := by
  unfold n5
  simp only [p5, c5_0]
  ring


theorem n8_eq (a E f l x c s v t : ℝ) : n8 a E f l x c s v t=p8 a E f l x c s v t := by
  unfold n8
  simp only [p8, c8_0]
  ring


theorem n10_eq (a E f l x c s v t : ℝ) : n10 a E f l x c s v t=p10 a E f l x c s v t := by
  unfold n10
  rw [n1_eq]
  simp only [p10, p1, c10_0, c10_1]
  ring


theorem n16_eq (a E f l x c s v t : ℝ) : n16 a E f l x c s v t=p16 a E f l x c s v t := by
  unfold n16
  rw [n8_eq]
  simp only [p16, p8, c16_0]
  ring


theorem n17_eq (a E f l x c s v t : ℝ) : n17 a E f l x c s v t=p17 a E f l x c s v t := by
  unfold n17
  rw [n16_eq]
  simp only [p17, p16, c17_0, c17_1]
  ring


theorem n18_eq (a E f l x c s v t : ℝ) : n18 a E f l x c s v t=p18 a E f l x c s v t := by
  unfold n18
  rw [n0_eq]
  simp only [p18, p0, c18_0, c18_1]
  ring


theorem n19_eq (a E f l x c s v t : ℝ) : n19 a E f l x c s v t=p19 a E f l x c s v t := by
  unfold n19
  rw [n18_eq]
  simp only [p19, p18, c19_0, c19_1]
  ring


theorem n22_eq (a E f l x c s v t : ℝ) : n22 a E f l x c s v t=p22 a E f l x c s v t := by
  unfold n22
  rw [n19_eq]
  simp only [p22, p19, c22_0, c22_1]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
