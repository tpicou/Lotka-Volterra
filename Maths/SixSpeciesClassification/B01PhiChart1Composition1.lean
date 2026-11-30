import Maths.SixSpeciesClassification.B01PhiChart1Composition0

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n23_eq (a E f l x c s v t : ℝ) : n23 a E f l x c s v t=p23 a E f l x c s v t := by
  unfold n23
  rw [n10_eq, n22_eq]
  simp only [p23, p10, p22, c23_0, c23_1, c23_2, c23_3]
  ring


theorem n24_eq (a E f l x c s v t : ℝ) : n24 a E f l x c s v t=p24 a E f l x c s v t := by
  unfold n24
  rw [n5_eq]
  simp only [p24, p5, c24_0]
  ring


theorem n25_eq (a E f l x c s v t : ℝ) : n25 a E f l x c s v t=p25 a E f l x c s v t := by
  unfold n25
  rw [n24_eq]
  simp only [p25, p24, c25_0]
  ring


theorem n26_eq (a E f l x c s v t : ℝ) : n26 a E f l x c s v t=p26 a E f l x c s v t := by
  unfold n26
  rw [n23_eq, n25_eq]
  simp only [p26, p23, p25, c26_0, c26_1, c26_2, c26_3, c26_4]
  ring


theorem n27_eq (a E f l x c s v t : ℝ) : n27 a E f l x c s v t=p27 a E f l x c s v t := by
  unfold n27
  rw [n26_eq]
  simp only [p27, p26, c27_0, c27_1, c27_2, c27_3, c27_4]
  ring


theorem n30_eq (a E f l x c s v t : ℝ) : n30 a E f l x c s v t=p30 a E f l x c s v t := by
  unfold n30
  rw [n27_eq]
  simp only [p30, p27, c30_0, c30_1, c30_2, c30_3, c30_4]
  ring


theorem n31_eq (a E f l x c s v t : ℝ) : n31 a E f l x c s v t=p31 a E f l x c s v t := by
  unfold n31
  rw [n10_eq]
  simp only [p31, p10, c31_0, c31_1]
  ring


theorem n32_eq (a E f l x c s v t : ℝ) : n32 a E f l x c s v t=p32 a E f l x c s v t := by
  unfold n32
  rw [n31_eq, n22_eq]
  simp only [p32, p31, p22, c32_0, c32_1, c32_2, c32_3]
  ring


theorem n33_eq (a E f l x c s v t : ℝ) : n33 a E f l x c s v t=p33 a E f l x c s v t := by
  unfold n33
  rw [n5_eq]
  simp only [p33, p5, c33_0]
  ring


theorem n34_eq (a E f l x c s v t : ℝ) : n34 a E f l x c s v t=p34 a E f l x c s v t := by
  unfold n34
  rw [n33_eq]
  simp only [p34, p33, c34_0]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
