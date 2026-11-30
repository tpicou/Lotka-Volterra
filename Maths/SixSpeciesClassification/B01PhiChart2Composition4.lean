import Maths.SixSpeciesClassification.B01PhiChart2Composition3

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n62_eq (a E f x c s g r m : ℝ) : n62 a E f x c s g r m=p62 a E f x c s g r m := by
  unfold n62
  rw [n6_eq]
  simp only [p62, p6, c62_0]
  ring


theorem n63_eq (a E f x c s g r m : ℝ) : n63 a E f x c s g r m=p63 a E f x c s g r m := by
  unfold n63
  rw [n61_eq, n62_eq]
  simp only [p63, p61, p62, c63_0, c63_1, c63_2]
  ring


theorem n64_eq (a E f x c s g r m : ℝ) : n64 a E f x c s g r m=p64 a E f x c s g r m := by
  unfold n64
  rw [n10_eq, n27_eq]
  simp only [p64, p10, p27, c64_0, c64_1, c64_2, c64_3, c64_4]
  ring


theorem n65_eq (a E f x c s g r m : ℝ) : n65 a E f x c s g r m=p65 a E f x c s g r m := by
  unfold n65
  rw [n64_eq, n37_eq]
  simp only [p65, p64, p37, c65_0, c65_1, c65_2, c65_3, c65_4, c65_5, c65_6, c65_7, c65_8, c65_9, c65_10, c65_11, c65_12, c65_13, c65_14, c65_15, c65_16, c65_17, c65_18, c65_19, c65_20, c65_21]
  ring


theorem n66_eq (a E f x c s g r m : ℝ) : n66 a E f x c s g r m=p66 a E f x c s g r m := by
  unfold n66
  rw [n41_eq]
  simp only [p66, p41, c66_0, c66_1, c66_2]
  ring


theorem n67_eq (a E f x c s g r m : ℝ) : n67 a E f x c s g r m=p67 a E f x c s g r m := by
  unfold n67
  rw [n66_eq, n63_eq]
  simp only [p67, p66, p63, c67_0, c67_1, c67_2]
  ring


theorem n68_eq (a E f x c s g r m : ℝ) : n68 a E f x c s g r m=p68 a E f x c s g r m := by
  unfold n68
  rw [n65_eq, n67_eq]
  simp only [p68, p65, p67, c68_0, c68_1, c68_2, c68_3, c68_4, c68_5, c68_6, c68_7, c68_8, c68_9, c68_10, c68_11, c68_12, c68_13, c68_14, c68_15, c68_16, c68_17, c68_18, c68_19, c68_20, c68_21, c68_22, c68_23, c68_24, c68_25, c68_26, c68_27, c68_28, c68_29, c68_30, c68_31, c68_32, c68_33, c68_34, c68_35, c68_36, c68_37, c68_38, c68_39, c68_40, c68_41]
  ring


theorem n69_eq (a E f x c s g r m : ℝ) : n69 a E f x c s g r m=p69 a E f x c s g r m := by
  unfold n69
  rw [n6_eq]
  simp only [p69, p6, c69_0]
  ring


theorem n71_eq (a E f x c s g r m : ℝ) : n71 a E f x c s g r m=p71 a E f x c s g r m := by
  unfold n71
  rw [n69_eq]
  simp only [p71, p69, c71_0, c71_1]
  ring


theorem n72_eq (a E f x c s g r m : ℝ) : n72 a E f x c s g r m=p72 a E f x c s g r m := by
  unfold n72
  rw [n68_eq, n71_eq]
  simp only [p72, p68, p71, c72_0, c72_1, c72_2, c72_3, c72_4, c72_5, c72_6, c72_7, c72_8, c72_9, c72_10, c72_11, c72_12, c72_13, c72_14, c72_15, c72_16, c72_17, c72_18, c72_19, c72_20, c72_21, c72_22, c72_23, c72_24, c72_25, c72_26, c72_27, c72_28, c72_29, c72_30, c72_31, c72_32, c72_33, c72_34, c72_35, c72_36, c72_37, c72_38, c72_39, c72_40, c72_41, c72_42, c72_43, c72_44, c72_45, c72_46, c72_47, c72_48, c72_49, c72_50, c72_51, c72_52, c72_53, c72_54, c72_55, c72_56, c72_57, c72_58, c72_59, c72_60, c72_61]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
