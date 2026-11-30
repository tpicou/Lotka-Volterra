import Maths.SixSpeciesClassification.B01PhiChart1Composition2

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n46_eq (a E f l x c s v t : ℝ) : n46 a E f l x c s v t=p46 a E f l x c s v t := by
  unfold n46
  rw [n0_eq]
  simp only [p46, p0, c46_0, c46_1]
  ring


theorem n47_eq (a E f l x c s v t : ℝ) : n47 a E f l x c s v t=p47 a E f l x c s v t := by
  unfold n47
  rw [n46_eq, n44_eq]
  simp only [p47, p46, p44, c47_0, c47_1, c47_2, c47_3, c47_4, c47_5]
  ring


theorem n48_eq (a E f l x c s v t : ℝ) : n48 a E f l x c s v t=p48 a E f l x c s v t := by
  unfold n48
  rw [n47_eq]
  simp only [p48, p47, c48_0, c48_1, c48_2, c48_3, c48_4, c48_5]
  ring


theorem n49_eq (a E f l x c s v t : ℝ) : n49 a E f l x c s v t=p49 a E f l x c s v t := by
  unfold n49
  rw [n48_eq]
  simp only [p49, p48, c49_0, c49_1, c49_2, c49_3, c49_4, c49_5]
  ring


theorem n50_eq (a E f l x c s v t : ℝ) : n50 a E f l x c s v t=p50 a E f l x c s v t := by
  unfold n50
  rw [n49_eq]
  simp only [p50, p49, c50_0, c50_1, c50_2, c50_3, c50_4, c50_5]
  ring


theorem n57_eq (a E f l x c s v t : ℝ) : n57 a E f l x c s v t=p57 a E f l x c s v t := by
  unfold n57
  rw [n30_eq]
  simp only [p57, p30, c57_0, c57_1, c57_2, c57_3, c57_4]
  ring


theorem n58_eq (a E f l x c s v t : ℝ) : n58 a E f l x c s v t=p58 a E f l x c s v t := by
  unfold n58
  rw [n50_eq, n57_eq]
  simp only [p58, p50, p57, c58_0, c58_1, c58_2, c58_3, c58_4, c58_5, c58_6]
  ring


theorem n60_eq (a E f l x c s v t : ℝ) : n60 a E f l x c s v t=p60 a E f l x c s v t := by
  unfold n60
  rw [n17_eq]
  simp only [p60, p17, c60_0, c60_1]
  ring


theorem n61_eq (a E f l x c s v t : ℝ) : n61 a E f l x c s v t=p61 a E f l x c s v t := by
  unfold n61
  rw [n60_eq]
  simp only [p61, p60, c61_0, c61_1]
  ring


theorem n62_eq (a E f l x c s v t : ℝ) : n62 a E f l x c s v t=p62 a E f l x c s v t := by
  unfold n62
  rw [n61_eq]
  simp only [p62, p61, c62_0, c62_1]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
