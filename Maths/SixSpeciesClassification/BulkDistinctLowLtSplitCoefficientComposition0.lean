import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientBase

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n0_eq (a E f x y z s v w : ℝ) : n0 a E f x y z s v w=p0 a E f x y z s v w := by
  unfold n0
  simp only [p0, c0_0]
  ring


theorem n1_eq (a E f x y z s v w : ℝ) : n1 a E f x y z s v w=p1 a E f x y z s v w := by
  unfold n1
  simp only [p1, c1_0]
  ring


theorem n4_eq (a E f x y z s v w : ℝ) : n4 a E f x y z s v w=p4 a E f x y z s v w := by
  unfold n4
  simp only [p4, c4_0]
  ring


theorem n5_eq (a E f x y z s v w : ℝ) : n5 a E f x y z s v w=p5 a E f x y z s v w := by
  unfold n5
  simp only [p5, c5_0]
  ring


theorem n10_eq (a E f x y z s v w : ℝ) : n10 a E f x y z s v w=p10 a E f x y z s v w := by
  unfold n10
  rw [n1_eq]
  simp only [p10, p1, c10_0, c10_1]
  ring


theorem n13_eq (a E f x y z s v w : ℝ) : n13 a E f x y z s v w=p13 a E f x y z s v w := by
  unfold n13
  rw [n4_eq]
  simp only [p13, p4, c13_0, c13_1]
  ring


theorem n17_eq (a E f x y z s v w : ℝ) : n17 a E f x y z s v w=p17 a E f x y z s v w := by
  unfold n17
  rw [n4_eq]
  simp only [p17, p4, c17_0]
  ring


theorem n18_eq (a E f x y z s v w : ℝ) : n18 a E f x y z s v w=p18 a E f x y z s v w := by
  unfold n18
  rw [n17_eq]
  simp only [p18, p17, c18_0]
  ring


theorem n19_eq (a E f x y z s v w : ℝ) : n19 a E f x y z s v w=p19 a E f x y z s v w := by
  unfold n19
  rw [n0_eq]
  simp only [p19, p0, c19_0, c19_1]
  ring


theorem n20_eq (a E f x y z s v w : ℝ) : n20 a E f x y z s v w=p20 a E f x y z s v w := by
  unfold n20
  rw [n19_eq, n18_eq]
  simp only [p20, p19, p18, c20_0, c20_1]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
