import Maths.SixSpeciesClassification.B01PhiChart1Composition3

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n63_eq (a E f l x c s v t : ℝ) : n63 a E f l x c s v t=p63 a E f l x c s v t := by
  unfold n63
  rw [n10_eq]
  simp only [p63, p10, c63_0, c63_1]
  ring


theorem n64_eq (a E f l x c s v t : ℝ) : n64 a E f l x c s v t=p64 a E f l x c s v t := by
  unfold n64
  rw [n63_eq]
  simp only [p64, p63, c64_0, c64_1]
  ring


theorem n65_eq (a E f l x c s v t : ℝ) : n65 a E f l x c s v t=p65 a E f l x c s v t := by
  unfold n65
  rw [n62_eq, n64_eq]
  simp only [p65, p62, p64, c65_0, c65_1, c65_2]
  ring


theorem n68_eq (a E f l x c s v t : ℝ) : n68 a E f l x c s v t=p68 a E f l x c s v t := by
  unfold n68
  rw [n10_eq]
  simp only [p68, p10, c68_0, c68_1]
  ring


theorem n69_eq (a E f l x c s v t : ℝ) : n69 a E f l x c s v t=p69 a E f l x c s v t := by
  unfold n69
  rw [n68_eq]
  simp only [p69, p68, c69_0, c69_1]
  ring


theorem n70_eq (a E f l x c s v t : ℝ) : n70 a E f l x c s v t=p70 a E f l x c s v t := by
  unfold n70
  rw [n69_eq]
  simp only [p70, p69, c70_0, c70_1]
  ring


theorem n71_eq (a E f l x c s v t : ℝ) : n71 a E f l x c s v t=p71 a E f l x c s v t := by
  unfold n71
  rw [n70_eq]
  simp only [p71, p70, c71_0, c71_1]
  ring


theorem n72_eq (a E f l x c s v t : ℝ) : n72 a E f l x c s v t=p72 a E f l x c s v t := by
  unfold n72
  rw [n17_eq]
  simp only [p72, p17, c72_0, c72_1]
  ring


theorem n73_eq (a E f l x c s v t : ℝ) : n73 a E f l x c s v t=p73 a E f l x c s v t := by
  unfold n73
  rw [n72_eq]
  simp only [p73, p72, c73_0, c73_1]
  ring


theorem n74_eq (a E f l x c s v t : ℝ) : n74 a E f l x c s v t=p74 a E f l x c s v t := by
  unfold n74
  rw [n71_eq, n73_eq]
  simp only [p74, p71, p73, c74_0, c74_1, c74_2]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
