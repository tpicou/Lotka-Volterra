import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficientComposition6

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n87_eq (a E f l x y z s v : ℝ) : n87 a E f l x y z s v=p87 a E f l x y z s v := by
  unfold n87
  rw [n86_eq]
  simp only [p87, p86, c87_0, c87_1, c87_2, c87_3, c87_4, c87_5, c87_6, c87_7, c87_8, c87_9, c87_10, c87_11, c87_12, c87_13, c87_14, c87_15, c87_16, c87_17, c87_18, c87_19, c87_20, c87_21, c87_22, c87_23, c87_24]
  ring


theorem n88_eq (a E f l x y z s v : ℝ) : n88 a E f l x y z s v=p88 a E f l x y z s v := by
  unfold n88
  rw [n80_eq, n87_eq]
  simp only [p88, p80, p87, c88_0, c88_1, c88_2, c88_3, c88_4, c88_5, c88_6, c88_7, c88_8, c88_9, c88_10, c88_11, c88_12, c88_13, c88_14, c88_15, c88_16, c88_17, c88_18, c88_19, c88_20, c88_21, c88_22, c88_23, c88_24, c88_25, c88_26, c88_27, c88_28, c88_29, c88_30, c88_31, c88_32, c88_33, c88_34, c88_35, c88_36, c88_37, c88_38, c88_39, c88_40, c88_41, c88_42, c88_43, c88_44, c88_45, c88_46, c88_47, c88_48, c88_49, c88_50, c88_51, c88_52, c88_53, c88_54, c88_55, c88_56, c88_57, c88_58, c88_59, c88_60, c88_61, c88_62, c88_63, c88_64, c88_65, c88_66, c88_67, c88_68, c88_69, c88_70, c88_71, c88_72, c88_73, c88_74, c88_75, c88_76, c88_77, c88_78, c88_79, c88_80, c88_81, c88_82, c88_83, c88_84, c88_85, c88_86, c88_87, c88_88, c88_89, c88_90, c88_91, c88_92, c88_93, c88_94, c88_95, c88_96, c88_97, c88_98, c88_99, c88_100, c88_101, c88_102, c88_103, c88_104, c88_105, c88_106, c88_107, c88_108, c88_109, c88_110, c88_111, c88_112, c88_113, c88_114, c88_115, c88_116, c88_117, c88_118, c88_119]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
