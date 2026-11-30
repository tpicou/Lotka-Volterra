import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n0_eq (a E f l x y z s v : ℝ) : n0 a E f l x y z s v=p0 a E f l x y z s v := by
  unfold n0
  simp only [p0, c0_0]
  ring


theorem n1_eq (a E f l x y z s v : ℝ) : n1 a E f l x y z s v=p1 a E f l x y z s v := by
  unfold n1
  simp only [p1, c1_0]
  ring


theorem n5_eq (a E f l x y z s v : ℝ) : n5 a E f l x y z s v=p5 a E f l x y z s v := by
  unfold n5
  simp only [p5, c5_0]
  ring


theorem n6_eq (a E f l x y z s v : ℝ) : n6 a E f l x y z s v=p6 a E f l x y z s v := by
  unfold n6
  simp only [p6, c6_0]
  ring


theorem n10_eq (a E f l x y z s v : ℝ) : n10 a E f l x y z s v=p10 a E f l x y z s v := by
  unfold n10
  rw [n1_eq]
  simp only [p10, p1, c10_0, c10_1]
  ring


theorem n13_eq (a E f l x y z s v : ℝ) : n13 a E f l x y z s v=p13 a E f l x y z s v := by
  unfold n13
  rw [n5_eq]
  simp only [p13, p5, c13_0, c13_1]
  ring


theorem n17_eq (a E f l x y z s v : ℝ) : n17 a E f l x y z s v=p17 a E f l x y z s v := by
  unfold n17
  rw [n5_eq]
  simp only [p17, p5, c17_0]
  ring


theorem n18_eq (a E f l x y z s v : ℝ) : n18 a E f l x y z s v=p18 a E f l x y z s v := by
  unfold n18
  rw [n13_eq]
  simp only [p18, p13, c18_0, c18_1]
  ring


theorem n19_eq (a E f l x y z s v : ℝ) : n19 a E f l x y z s v=p19 a E f l x y z s v := by
  unfold n19
  rw [n17_eq, n18_eq]
  simp only [p19, p17, p18, c19_0, c19_1]
  ring


theorem n20_eq (a E f l x y z s v : ℝ) : n20 a E f l x y z s v=p20 a E f l x y z s v := by
  unfold n20
  rw [n0_eq]
  simp only [p20, p0, c20_0, c20_1]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
