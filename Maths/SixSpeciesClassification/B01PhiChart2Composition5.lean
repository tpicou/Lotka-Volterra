import Maths.SixSpeciesClassification.B01PhiChart2Composition4

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n75_eq (a E f x c s g r m : ℝ) : n75 a E f x c s g r m=p75 a E f x c s g r m := by
  unfold n75
  rw [n56_eq, n63_eq]
  simp only [p75, p56, p63, c75_0, c75_1, c75_2]
  ring


theorem n76_eq (a E f x c s g r m : ℝ) : n76 a E f x c s g r m=p76 a E f x c s g r m := by
  unfold n76
  rw [n65_eq, n75_eq]
  simp only [p76, p65, p75, c76_0, c76_1, c76_2, c76_3, c76_4, c76_5, c76_6, c76_7, c76_8, c76_9, c76_10, c76_11, c76_12, c76_13, c76_14, c76_15, c76_16, c76_17, c76_18, c76_19, c76_20, c76_21, c76_22, c76_23, c76_24, c76_25, c76_26, c76_27, c76_28, c76_29, c76_30, c76_31, c76_32, c76_33, c76_34, c76_35, c76_36, c76_37, c76_38, c76_39, c76_40, c76_41]
  ring


theorem n77_eq (a E f x c s g r m : ℝ) : n77 a E f x c s g r m=p77 a E f x c s g r m := by
  unfold n77
  rw [n6_eq, n1_eq]
  simp only [p77, p6, p1, c77_0]
  ring


theorem n78_eq (a E f x c s g r m : ℝ) : n78 a E f x c s g r m=p78 a E f x c s g r m := by
  unfold n78
  rw [n77_eq, n51_eq]
  simp only [p78, p77, p51, c78_0, c78_1, c78_2, c78_3, c78_4, c78_5, c78_6]
  ring


theorem n79_eq (a E f x c s g r m : ℝ) : n79 a E f x c s g r m=p79 a E f x c s g r m := by
  unfold n79
  rw [n78_eq, n4_eq]
  simp only [p79, p78, p4, c79_0, c79_1, c79_2, c79_3, c79_4, c79_5, c79_6]
  ring


theorem n80_eq (a E f x c s g r m : ℝ) : n80 a E f x c s g r m=p80 a E f x c s g r m := by
  unfold n80
  rw [n79_eq]
  simp only [p80, p79, c80_0, c80_1, c80_2, c80_3, c80_4, c80_5, c80_6]
  ring


theorem n81_eq (a E f x c s g r m : ℝ) : n81 a E f x c s g r m=p81 a E f x c s g r m := by
  unfold n81
  rw [n80_eq]
  simp only [p81, p80, c81_0, c81_1, c81_2, c81_3, c81_4, c81_5, c81_6]
  ring


theorem n82_eq (a E f x c s g r m : ℝ) : n82 a E f x c s g r m=p82 a E f x c s g r m := by
  unfold n82
  rw [n81_eq]
  simp only [p82, p81, c82_0, c82_1, c82_2, c82_3, c82_4, c82_5, c82_6]
  ring


theorem n83_eq (a E f x c s g r m : ℝ) : n83 a E f x c s g r m=p83 a E f x c s g r m := by
  unfold n83
  rw [n76_eq, n82_eq]
  simp only [p83, p76, p82, c83_0, c83_1, c83_2, c83_3, c83_4, c83_5, c83_6, c83_7, c83_8, c83_9, c83_10, c83_11, c83_12, c83_13, c83_14, c83_15, c83_16, c83_17, c83_18, c83_19, c83_20, c83_21, c83_22, c83_23, c83_24, c83_25, c83_26, c83_27, c83_28, c83_29, c83_30, c83_31, c83_32, c83_33, c83_34, c83_35, c83_36, c83_37, c83_38, c83_39, c83_40, c83_41, c83_42, c83_43, c83_44, c83_45, c83_46]
  ring


theorem n84_eq (a E f x c s g r m : ℝ) : n84 a E f x c s g r m=p84 a E f x c s g r m := by
  unfold n84
  rw [n83_eq]
  simp only [p84, p83, c84_0, c84_1, c84_2, c84_3, c84_4, c84_5, c84_6, c84_7, c84_8, c84_9, c84_10, c84_11, c84_12, c84_13, c84_14, c84_15, c84_16, c84_17, c84_18, c84_19, c84_20, c84_21, c84_22, c84_23, c84_24, c84_25, c84_26, c84_27, c84_28, c84_29, c84_30, c84_31, c84_32, c84_33, c84_34, c84_35, c84_36, c84_37, c84_38, c84_39, c84_40, c84_41, c84_42, c84_43, c84_44, c84_45, c84_46]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
