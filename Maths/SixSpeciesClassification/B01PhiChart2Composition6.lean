import Maths.SixSpeciesClassification.B01PhiChart2Composition5

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem n85_eq (a E f x c s g r m : ℝ) : n85 a E f x c s g r m=p85 a E f x c s g r m := by
  unfold n85
  rw [n72_eq, n84_eq]
  simp only [p85, p72, p84, c85_0, c85_1, c85_2, c85_3, c85_4, c85_5, c85_6, c85_7, c85_8, c85_9, c85_10, c85_11, c85_12, c85_13, c85_14, c85_15, c85_16, c85_17, c85_18, c85_19, c85_20, c85_21, c85_22, c85_23, c85_24, c85_25, c85_26, c85_27, c85_28, c85_29, c85_30, c85_31, c85_32, c85_33, c85_34, c85_35, c85_36, c85_37, c85_38, c85_39, c85_40, c85_41, c85_42, c85_43, c85_44, c85_45, c85_46, c85_47, c85_48, c85_49, c85_50, c85_51, c85_52, c85_53, c85_54, c85_55, c85_56, c85_57, c85_58, c85_59, c85_60, c85_61]
  ring


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
