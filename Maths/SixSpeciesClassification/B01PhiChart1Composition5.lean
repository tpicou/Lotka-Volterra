import Maths.SixSpeciesClassification.B01PhiChart1Composition4

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n75_eq (a E f l x c s v t : ℝ) : n75 a E f l x c s v t=p75 a E f l x c s v t := by
  unfold n75
  rw [n8_eq]
  simp only [p75, p8, c75_0]
  ring


theorem n76_eq (a E f l x c s v t : ℝ) : n76 a E f l x c s v t=p76 a E f l x c s v t := by
  unfold n76
  rw [n63_eq, n30_eq]
  simp only [p76, p63, p30, c76_0, c76_1, c76_2, c76_3, c76_4]
  ring


theorem n77_eq (a E f l x c s v t : ℝ) : n77 a E f l x c s v t=p77 a E f l x c s v t := by
  unfold n77
  rw [n75_eq, n76_eq]
  simp only [p77, p75, p76, c77_0, c77_1, c77_2, c77_3, c77_4]
  ring


theorem n78_eq (a E f l x c s v t : ℝ) : n78 a E f l x c s v t=p78 a E f l x c s v t := by
  unfold n78
  rw [n77_eq, n40_eq]
  simp only [p78, p77, p40, c78_0, c78_1, c78_2, c78_3, c78_4, c78_5, c78_6, c78_7, c78_8, c78_9, c78_10, c78_11, c78_12, c78_13, c78_14, c78_15, c78_16, c78_17, c78_18, c78_19, c78_20, c78_21]
  ring


theorem n79_eq (a E f l x c s v t : ℝ) : n79 a E f l x c s v t=p79 a E f l x c s v t := by
  unfold n79
  rw [n44_eq]
  simp only [p79, p44, c79_0, c79_1, c79_2]
  ring


theorem n80_eq (a E f l x c s v t : ℝ) : n80 a E f l x c s v t=p80 a E f l x c s v t := by
  unfold n80
  rw [n79_eq]
  simp only [p80, p79, c80_0, c80_1, c80_2]
  ring


theorem n81_eq (a E f l x c s v t : ℝ) : n81 a E f l x c s v t=p81 a E f l x c s v t := by
  unfold n81
  rw [n80_eq, n74_eq]
  simp only [p81, p80, p74, c81_0, c81_1, c81_2]
  ring


theorem n82_eq (a E f l x c s v t : ℝ) : n82 a E f l x c s v t=p82 a E f l x c s v t := by
  unfold n82
  rw [n78_eq, n81_eq]
  simp only [p82, p78, p81, c82_0, c82_1, c82_2, c82_3, c82_4, c82_5, c82_6, c82_7, c82_8, c82_9, c82_10, c82_11, c82_12, c82_13, c82_14, c82_15, c82_16, c82_17, c82_18, c82_19, c82_20, c82_21, c82_22, c82_23, c82_24, c82_25, c82_26, c82_27, c82_28, c82_29, c82_30, c82_31, c82_32, c82_33, c82_34, c82_35, c82_36, c82_37, c82_38, c82_39, c82_40, c82_41]
  ring


theorem n84_eq (a E f l x c s v t : ℝ) : n84 a E f l x c s v t=p84 a E f l x c s v t := by
  unfold n84
  rw [n76_eq, n40_eq]
  simp only [p84, p76, p40, c84_0, c84_1, c84_2, c84_3, c84_4, c84_5, c84_6, c84_7, c84_8, c84_9, c84_10, c84_11, c84_12, c84_13, c84_14, c84_15, c84_16, c84_17, c84_18, c84_19, c84_20, c84_21]
  ring


theorem n85_eq (a E f l x c s v t : ℝ) : n85 a E f l x c s v t=p85 a E f l x c s v t := by
  unfold n85
  rw [n65_eq, n74_eq]
  simp only [p85, p65, p74, c85_0, c85_1, c85_2]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
