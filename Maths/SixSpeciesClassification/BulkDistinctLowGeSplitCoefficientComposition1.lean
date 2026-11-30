import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientComposition0

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n21_eq (a E f l x y z s v : ℝ) : n21 a E f l x y z s v=p21 a E f l x y z s v := by
  unfold n21
  rw [n20_eq]
  simp only [p21, p20, c21_0, c21_1]
  ring


theorem n24_eq (a E f l x y z s v : ℝ) : n24 a E f l x y z s v=p24 a E f l x y z s v := by
  unfold n24
  rw [n21_eq]
  simp only [p24, p21, c24_0, c24_1]
  ring


theorem n25_eq (a E f l x y z s v : ℝ) : n25 a E f l x y z s v=p25 a E f l x y z s v := by
  unfold n25
  rw [n10_eq, n24_eq]
  simp only [p25, p10, p24, c25_0, c25_1, c25_2, c25_3]
  ring


theorem n26_eq (a E f l x y z s v : ℝ) : n26 a E f l x y z s v=p26 a E f l x y z s v := by
  unfold n26
  rw [n6_eq]
  simp only [p26, p6, c26_0]
  ring


theorem n27_eq (a E f l x y z s v : ℝ) : n27 a E f l x y z s v=p27 a E f l x y z s v := by
  unfold n27
  rw [n26_eq]
  simp only [p27, p26, c27_0]
  ring


theorem n28_eq (a E f l x y z s v : ℝ) : n28 a E f l x y z s v=p28 a E f l x y z s v := by
  unfold n28
  rw [n25_eq, n27_eq]
  simp only [p28, p25, p27, c28_0, c28_1, c28_2, c28_3, c28_4]
  ring


theorem n29_eq (a E f l x y z s v : ℝ) : n29 a E f l x y z s v=p29 a E f l x y z s v := by
  unfold n29
  rw [n13_eq, n28_eq]
  simp only [p29, p13, p28, c29_0, c29_1, c29_2, c29_3, c29_4, c29_5, c29_6, c29_7, c29_8, c29_9]
  ring


theorem n32_eq (a E f l x y z s v : ℝ) : n32 a E f l x y z s v=p32 a E f l x y z s v := by
  unfold n32
  rw [n29_eq]
  simp only [p32, p29, c32_0, c32_1, c32_2, c32_3, c32_4, c32_5, c32_6, c32_7, c32_8, c32_9]
  ring


theorem n33_eq (a E f l x y z s v : ℝ) : n33 a E f l x y z s v=p33 a E f l x y z s v := by
  unfold n33
  rw [n10_eq]
  simp only [p33, p10, c33_0, c33_1]
  ring


theorem n34_eq (a E f l x y z s v : ℝ) : n34 a E f l x y z s v=p34 a E f l x y z s v := by
  unfold n34
  rw [n33_eq, n24_eq]
  simp only [p34, p33, p24, c34_0, c34_1, c34_2, c34_3]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
