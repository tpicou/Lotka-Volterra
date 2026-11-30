import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientComposition4

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n67_eq (a E f l x y z s v : ℝ) : n67 a E f l x y z s v=p67 a E f l x y z s v := by
  unfold n67
  rw [n66_eq]
  simp only [p67, p66, c67_0, c67_1]
  ring


theorem n68_eq (a E f l x y z s v : ℝ) : n68 a E f l x y z s v=p68 a E f l x y z s v := by
  unfold n68
  rw [n13_eq]
  simp only [p68, p13, c68_0, c68_1]
  ring


theorem n69_eq (a E f l x y z s v : ℝ) : n69 a E f l x y z s v=p69 a E f l x y z s v := by
  unfold n69
  rw [n10_eq]
  simp only [p69, p10, c69_0, c69_1]
  ring


theorem n70_eq (a E f l x y z s v : ℝ) : n70 a E f l x y z s v=p70 a E f l x y z s v := by
  unfold n70
  rw [n69_eq, n13_eq]
  simp only [p70, p69, p13, c70_0, c70_1, c70_2, c70_3]
  ring


theorem n71_eq (a E f l x y z s v : ℝ) : n71 a E f l x y z s v=p71 a E f l x y z s v := by
  unfold n71
  rw [n70_eq, n19_eq]
  simp only [p71, p70, p19, c71_0, c71_1, c71_2, c71_3]
  ring


theorem n72_eq (a E f l x y z s v : ℝ) : n72 a E f l x y z s v=p72 a E f l x y z s v := by
  unfold n72
  rw [n68_eq, n71_eq]
  simp only [p72, p68, p71, c72_0, c72_1, c72_2, c72_3, c72_4, c72_5]
  ring


theorem n73_eq (a E f l x y z s v : ℝ) : n73 a E f l x y z s v=p73 a E f l x y z s v := by
  unfold n73
  rw [n67_eq, n72_eq]
  simp only [p73, p67, p72, c73_0, c73_1, c73_2, c73_3, c73_4, c73_5]
  ring


theorem n74_eq (a E f l x y z s v : ℝ) : n74 a E f l x y z s v=p74 a E f l x y z s v := by
  unfold n74
  rw [n5_eq, n49_eq]
  simp only [p74, p5, p49, c74_0, c74_1, c74_2, c74_3]
  ring


theorem n75_eq (a E f l x y z s v : ℝ) : n75 a E f l x y z s v=p75 a E f l x y z s v := by
  unfold n75
  rw [n74_eq]
  simp only [p75, p74, c75_0, c75_1, c75_2, c75_3]
  ring


theorem n76_eq (a E f l x y z s v : ℝ) : n76 a E f l x y z s v=p76 a E f l x y z s v := by
  unfold n76
  rw [n73_eq, n75_eq]
  simp only [p76, p73, p75, c76_0, c76_1, c76_2, c76_3, c76_4, c76_5]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
