import Maths.SixSpeciesClassification.BulkDistinctHighSplitCoefficientComposition5

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n81_eq (a E f g l u z s w : ℝ) : n81 a E f g l u z s w=p81 a E f g l u z s w := by
  unfold n81
  rw [n73_eq, n80_eq]
  simp only [p81, p73, p80, c81_0, c81_1, c81_2, c81_3, c81_4, c81_5, c81_6, c81_7, c81_8, c81_9, c81_10, c81_11, c81_12, c81_13, c81_14, c81_15, c81_16, c81_17, c81_18, c81_19, c81_20, c81_21, c81_22, c81_23, c81_24, c81_25, c81_26, c81_27, c81_28, c81_29, c81_30, c81_31, c81_32, c81_33, c81_34, c81_35, c81_36, c81_37, c81_38, c81_39, c81_40, c81_41, c81_42, c81_43, c81_44, c81_45, c81_46, c81_47, c81_48, c81_49, c81_50, c81_51, c81_52, c81_53, c81_54, c81_55, c81_56, c81_57, c81_58, c81_59, c81_60, c81_61, c81_62, c81_63, c81_64, c81_65, c81_66, c81_67, c81_68, c81_69]
  ring


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
