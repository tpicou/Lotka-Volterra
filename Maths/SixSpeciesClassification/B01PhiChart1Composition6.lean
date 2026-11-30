import Maths.SixSpeciesClassification.B01PhiChart1Composition5

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n86_eq (a E f l x c s v t : ℝ) : n86 a E f l x c s v t=p86 a E f l x c s v t := by
  unfold n86
  rw [n84_eq, n85_eq]
  simp only [p86, p84, p85, c86_0, c86_1, c86_2, c86_3, c86_4, c86_5, c86_6, c86_7, c86_8, c86_9, c86_10, c86_11, c86_12, c86_13, c86_14, c86_15, c86_16, c86_17, c86_18, c86_19, c86_20, c86_21, c86_22, c86_23, c86_24, c86_25, c86_26, c86_27, c86_28, c86_29, c86_30, c86_31, c86_32, c86_33, c86_34, c86_35, c86_36, c86_37, c86_38, c86_39, c86_40, c86_41]
  ring


theorem n87_eq (a E f l x c s v t : ℝ) : n87 a E f l x c s v t=p87 a E f l x c s v t := by
  unfold n87
  rw [n17_eq, n1_eq]
  simp only [p87, p17, p1, c87_0, c87_1]
  ring


theorem n88_eq (a E f l x c s v t : ℝ) : n88 a E f l x c s v t=p88 a E f l x c s v t := by
  unfold n88
  rw [n87_eq, n58_eq]
  simp only [p88, p87, p58, c88_0, c88_1, c88_2, c88_3, c88_4, c88_5, c88_6, c88_7, c88_8, c88_9, c88_10, c88_11]
  ring


theorem n89_eq (a E f l x c s v t : ℝ) : n89 a E f l x c s v t=p89 a E f l x c s v t := by
  unfold n89
  rw [n88_eq, n5_eq]
  simp only [p89, p88, p5, c89_0, c89_1, c89_2, c89_3, c89_4, c89_5, c89_6, c89_7, c89_8, c89_9, c89_10, c89_11]
  ring


theorem n90_eq (a E f l x c s v t : ℝ) : n90 a E f l x c s v t=p90 a E f l x c s v t := by
  unfold n90
  rw [n89_eq]
  simp only [p90, p89, c90_0, c90_1, c90_2, c90_3, c90_4, c90_5, c90_6, c90_7, c90_8, c90_9, c90_10, c90_11]
  ring


theorem n91_eq (a E f l x c s v t : ℝ) : n91 a E f l x c s v t=p91 a E f l x c s v t := by
  unfold n91
  rw [n90_eq]
  simp only [p91, p90, c91_0, c91_1, c91_2, c91_3, c91_4, c91_5, c91_6, c91_7, c91_8, c91_9, c91_10, c91_11]
  ring


theorem n92_eq (a E f l x c s v t : ℝ) : n92 a E f l x c s v t=p92 a E f l x c s v t := by
  unfold n92
  rw [n91_eq]
  simp only [p92, p91, c92_0, c92_1, c92_2, c92_3, c92_4, c92_5, c92_6, c92_7, c92_8, c92_9, c92_10, c92_11]
  ring


theorem n93_eq (a E f l x c s v t : ℝ) : n93 a E f l x c s v t=p93 a E f l x c s v t := by
  unfold n93
  rw [n86_eq, n92_eq]
  simp only [p93, p86, p92, c93_0, c93_1, c93_2, c93_3, c93_4, c93_5, c93_6, c93_7, c93_8, c93_9, c93_10, c93_11, c93_12, c93_13, c93_14, c93_15, c93_16, c93_17, c93_18, c93_19, c93_20, c93_21, c93_22, c93_23, c93_24, c93_25, c93_26, c93_27, c93_28, c93_29, c93_30, c93_31, c93_32, c93_33, c93_34, c93_35, c93_36, c93_37, c93_38, c93_39, c93_40, c93_41, c93_42, c93_43, c93_44, c93_45, c93_46]
  ring


theorem n94_eq (a E f l x c s v t : ℝ) : n94 a E f l x c s v t=p94 a E f l x c s v t := by
  unfold n94
  rw [n93_eq]
  simp only [p94, p93, c94_0, c94_1, c94_2, c94_3, c94_4, c94_5, c94_6, c94_7, c94_8, c94_9, c94_10, c94_11, c94_12, c94_13, c94_14, c94_15, c94_16, c94_17, c94_18, c94_19, c94_20, c94_21, c94_22, c94_23, c94_24, c94_25, c94_26, c94_27, c94_28, c94_29, c94_30, c94_31, c94_32, c94_33, c94_34, c94_35, c94_36, c94_37, c94_38, c94_39, c94_40, c94_41, c94_42, c94_43, c94_44, c94_45, c94_46]
  ring


theorem n95_eq (a E f l x c s v t : ℝ) : n95 a E f l x c s v t=p95 a E f l x c s v t := by
  unfold n95
  rw [n82_eq, n94_eq]
  simp only [p95, p82, p94, c95_0, c95_1, c95_2, c95_3, c95_4, c95_5, c95_6, c95_7, c95_8, c95_9, c95_10, c95_11, c95_12, c95_13, c95_14, c95_15, c95_16, c95_17, c95_18, c95_19, c95_20, c95_21, c95_22, c95_23, c95_24, c95_25, c95_26, c95_27, c95_28, c95_29, c95_30, c95_31, c95_32, c95_33, c95_34, c95_35, c95_36, c95_37, c95_38, c95_39, c95_40, c95_41, c95_42, c95_43, c95_44, c95_45, c95_46, c95_47, c95_48, c95_49, c95_50, c95_51, c95_52, c95_53, c95_54, c95_55, c95_56, c95_57, c95_58, c95_59, c95_60, c95_61]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
