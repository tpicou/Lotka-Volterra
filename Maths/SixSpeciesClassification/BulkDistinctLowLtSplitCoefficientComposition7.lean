import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficientComposition6

namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n90_eq (a E f x y z s v w : ℝ) : n90 a E f x y z s v w=p90 a E f x y z s v w := by
  unfold n90
  rw [n89_eq]
  simp only [p90, p89, c90_0, c90_1]
  ring


theorem n91_eq (a E f x y z s v w : ℝ) : n91 a E f x y z s v w=p91 a E f x y z s v w := by
  unfold n91
  rw [n90_eq]
  simp only [p91, p90, c91_0, c91_1]
  ring


theorem n92_eq (a E f x y z s v w : ℝ) : n92 a E f x y z s v w=p92 a E f x y z s v w := by
  unfold n92
  rw [n91_eq]
  simp only [p92, p91, c92_0, c92_1]
  ring


theorem n93_eq (a E f x y z s v w : ℝ) : n93 a E f x y z s v w=p93 a E f x y z s v w := by
  unfold n93
  rw [n92_eq, n1_eq]
  simp only [p93, p92, p1, c93_0, c93_1]
  ring


theorem n94_eq (a E f x y z s v w : ℝ) : n94 a E f x y z s v w=p94 a E f x y z s v w := by
  unfold n94
  rw [n93_eq, n5_eq]
  simp only [p94, p93, p5, c94_0, c94_1]
  ring


theorem n95_eq (a E f x y z s v w : ℝ) : n95 a E f x y z s v w=p95 a E f x y z s v w := by
  unfold n95
  rw [n94_eq, n68_eq]
  simp only [p95, p94, p68, c95_0, c95_1, c95_2, c95_3, c95_4, c95_5, c95_6, c95_7, c95_8, c95_9, c95_10, c95_11, c95_12, c95_13, c95_14, c95_15, c95_16, c95_17, c95_18, c95_19, c95_20, c95_21]
  ring


theorem n96_eq (a E f x y z s v w : ℝ) : n96 a E f x y z s v w=p96 a E f x y z s v w := by
  unfold n96
  rw [n95_eq]
  simp only [p96, p95, c96_0, c96_1, c96_2, c96_3, c96_4, c96_5, c96_6, c96_7, c96_8, c96_9, c96_10, c96_11, c96_12, c96_13, c96_14, c96_15, c96_16, c96_17, c96_18, c96_19, c96_20, c96_21]
  ring


theorem n97_eq (a E f x y z s v w : ℝ) : n97 a E f x y z s v w=p97 a E f x y z s v w := by
  unfold n97
  rw [n85_eq, n96_eq]
  simp only [p97, p85, p96, c97_0, c97_1, c97_2, c97_3, c97_4, c97_5, c97_6, c97_7, c97_8, c97_9, c97_10, c97_11, c97_12, c97_13, c97_14, c97_15, c97_16, c97_17, c97_18, c97_19, c97_20, c97_21, c97_22, c97_23, c97_24, c97_25, c97_26, c97_27, c97_28, c97_29, c97_30, c97_31, c97_32, c97_33, c97_34, c97_35, c97_36, c97_37, c97_38, c97_39, c97_40, c97_41, c97_42, c97_43, c97_44, c97_45, c97_46, c97_47, c97_48, c97_49, c97_50, c97_51, c97_52, c97_53, c97_54, c97_55, c97_56, c97_57, c97_58, c97_59, c97_60, c97_61, c97_62, c97_63, c97_64, c97_65, c97_66, c97_67, c97_68, c97_69, c97_70, c97_71, c97_72, c97_73, c97_74, c97_75, c97_76, c97_77, c97_78, c97_79, c97_80, c97_81, c97_82, c97_83, c97_84, c97_85, c97_86, c97_87, c97_88, c97_89, c97_90, c97_91, c97_92, c97_93, c97_94, c97_95, c97_96, c97_97, c97_98, c97_99, c97_100, c97_101, c97_102, c97_103, c97_104, c97_105, c97_106, c97_107, c97_108, c97_109, c97_110, c97_111, c97_112, c97_113, c97_114]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
