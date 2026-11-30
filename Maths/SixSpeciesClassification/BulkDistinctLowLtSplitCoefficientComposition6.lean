import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientComposition5

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n79_eq (a E f x y z s v w : ℝ) : n79 a E f x y z s v w=p79 a E f x y z s v w := by
  unfold n79
  rw [n78_eq, n18_eq]
  simp only [p79, p78, p18, c79_0, c79_1, c79_2, c79_3]
  ring


theorem n80_eq (a E f x y z s v w : ℝ) : n80 a E f x y z s v w=p80 a E f x y z s v w := by
  unfold n80
  rw [n55_eq]
  simp only [p80, p55, c80_0, c80_1, c80_2, c80_3]
  ring


theorem n81_eq (a E f x y z s v w : ℝ) : n81 a E f x y z s v w=p81 a E f x y z s v w := by
  unfold n81
  rw [n79_eq, n80_eq]
  simp only [p81, p79, p80, c81_0, c81_1, c81_2, c81_3]
  ring


theorem n82_eq (a E f x y z s v w : ℝ) : n82 a E f x y z s v w=p82 a E f x y z s v w := by
  unfold n82
  rw [n10_eq, n18_eq]
  simp only [p82, p10, p18, c82_0, c82_1]
  ring


theorem n83_eq (a E f x y z s v w : ℝ) : n83 a E f x y z s v w=p83 a E f x y z s v w := by
  unfold n83
  rw [n82_eq, n35_eq]
  simp only [p83, p82, p35, c83_0, c83_1, c83_2, c83_3, c83_4, c83_5, c83_6, c83_7, c83_8, c83_9, c83_10, c83_11]
  ring


theorem n84_eq (a E f x y z s v w : ℝ) : n84 a E f x y z s v w=p84 a E f x y z s v w := by
  unfold n84
  rw [n83_eq, n48_eq]
  simp only [p84, p83, p48, c84_0, c84_1, c84_2, c84_3, c84_4, c84_5, c84_6, c84_7, c84_8, c84_9, c84_10, c84_11, c84_12, c84_13, c84_14, c84_15, c84_16, c84_17, c84_18, c84_19, c84_20, c84_21, c84_22, c84_23, c84_24, c84_25, c84_26, c84_27, c84_28, c84_29, c84_30, c84_31, c84_32, c84_33, c84_34, c84_35, c84_36, c84_37, c84_38, c84_39, c84_40, c84_41, c84_42, c84_43, c84_44, c84_45, c84_46, c84_47, c84_48, c84_49, c84_50, c84_51, c84_52, c84_53, c84_54, c84_55, c84_56, c84_57, c84_58, c84_59, c84_60, c84_61, c84_62, c84_63, c84_64, c84_65, c84_66]
  ring


theorem n85_eq (a E f x y z s v w : ℝ) : n85 a E f x y z s v w=p85 a E f x y z s v w := by
  unfold n85
  rw [n84_eq, n81_eq]
  simp only [p85, p84, p81, c85_0, c85_1, c85_2, c85_3, c85_4, c85_5, c85_6, c85_7, c85_8, c85_9, c85_10, c85_11, c85_12, c85_13, c85_14, c85_15, c85_16, c85_17, c85_18, c85_19, c85_20, c85_21, c85_22, c85_23, c85_24, c85_25, c85_26, c85_27, c85_28, c85_29, c85_30, c85_31, c85_32, c85_33, c85_34, c85_35, c85_36, c85_37, c85_38, c85_39, c85_40, c85_41, c85_42, c85_43, c85_44, c85_45, c85_46, c85_47, c85_48, c85_49, c85_50, c85_51, c85_52, c85_53, c85_54, c85_55, c85_56, c85_57, c85_58, c85_59, c85_60, c85_61, c85_62, c85_63, c85_64, c85_65, c85_66, c85_67, c85_68, c85_69, c85_70, c85_71, c85_72, c85_73, c85_74, c85_75, c85_76, c85_77, c85_78, c85_79, c85_80, c85_81, c85_82, c85_83, c85_84, c85_85, c85_86, c85_87, c85_88, c85_89, c85_90, c85_91, c85_92, c85_93, c85_94, c85_95, c85_96, c85_97, c85_98, c85_99, c85_100, c85_101, c85_102, c85_103, c85_104, c85_105, c85_106, c85_107, c85_108, c85_109, c85_110, c85_111, c85_112, c85_113, c85_114]
  ring


theorem n87_eq (a E f x y z s v w : ℝ) : n87 a E f x y z s v w=p87 a E f x y z s v w := by
  unfold n87
  rw [n4_eq]
  simp only [p87, p4, c87_0]
  ring


theorem n88_eq (a E f x y z s v w : ℝ) : n88 a E f x y z s v w=p88 a E f x y z s v w := by
  unfold n88
  rw [n87_eq, n13_eq]
  simp only [p88, p87, p13, c88_0, c88_1]
  ring


theorem n89_eq (a E f x y z s v w : ℝ) : n89 a E f x y z s v w=p89 a E f x y z s v w := by
  unfold n89
  rw [n88_eq]
  simp only [p89, p88, c89_0, c89_1]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
