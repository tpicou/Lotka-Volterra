import Maths.SixSpeciesClassification.B01PhiChart2Composition0

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n23_eq (a E f x c s g r m : ℝ) : n23 a E f x c s g r m=p23 a E f x c s g r m := by
  unfold n23
  rw [n20_eq, n22_eq]
  simp only [p23, p20, p22, c23_0, c23_1, c23_2, c23_3, c23_4]
  ring


theorem n24_eq (a E f x c s g r m : ℝ) : n24 a E f x c s g r m=p24 a E f x c s g r m := by
  unfold n24
  rw [n23_eq]
  simp only [p24, p23, c24_0, c24_1, c24_2, c24_3, c24_4]
  ring


theorem n27_eq (a E f x c s g r m : ℝ) : n27 a E f x c s g r m=p27 a E f x c s g r m := by
  unfold n27
  rw [n24_eq]
  simp only [p27, p24, c27_0, c27_1, c27_2, c27_3, c27_4]
  ring


theorem n28_eq (a E f x c s g r m : ℝ) : n28 a E f x c s g r m=p28 a E f x c s g r m := by
  unfold n28
  rw [n10_eq]
  simp only [p28, p10, c28_0, c28_1]
  ring


theorem n29_eq (a E f x c s g r m : ℝ) : n29 a E f x c s g r m=p29 a E f x c s g r m := by
  unfold n29
  rw [n28_eq, n19_eq]
  simp only [p29, p28, p19, c29_0, c29_1, c29_2, c29_3]
  ring


theorem n30_eq (a E f x c s g r m : ℝ) : n30 a E f x c s g r m=p30 a E f x c s g r m := by
  unfold n30
  rw [n4_eq]
  simp only [p30, p4, c30_0]
  ring


theorem n31_eq (a E f x c s g r m : ℝ) : n31 a E f x c s g r m=p31 a E f x c s g r m := by
  unfold n31
  rw [n30_eq]
  simp only [p31, p30, c31_0]
  ring


theorem n32_eq (a E f x c s g r m : ℝ) : n32 a E f x c s g r m=p32 a E f x c s g r m := by
  unfold n32
  rw [n31_eq]
  simp only [p32, p31, c32_0]
  ring


theorem n33_eq (a E f x c s g r m : ℝ) : n33 a E f x c s g r m=p33 a E f x c s g r m := by
  unfold n33
  rw [n29_eq, n32_eq]
  simp only [p33, p29, p32, c33_0, c33_1, c33_2, c33_3, c33_4]
  ring


theorem n34_eq (a E f x c s g r m : ℝ) : n34 a E f x c s g r m=p34 a E f x c s g r m := by
  unfold n34
  rw [n33_eq]
  simp only [p34, p33, c34_0, c34_1, c34_2, c34_3, c34_4]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
