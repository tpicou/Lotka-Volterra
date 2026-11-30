import Maths.SixSpeciesClassification.ProfileACompensationRules
import Maths.SixSpeciesClassification.NestedFaceInvader
import Maths.SixSpeciesClassification.ProfileAProperGraphCommon

/-! Actual semantics for compensated strict subfaces of a proper physical face. -/
namespace Maths.SixSpeciesClassification.ProfileAProperSubsystemCommon
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
noncomputable section

def valuation (B : Interaction) (r : State) (active : Nat → Prop)
    (outer : Nat) : Sat.Valuation :=
  fun n => if n < 384 then 0 < Rate B r (n / 6) ⟨n % 6, Nat.mod_lt _ (by decide)⟩
  else if n < 768 then Rate B r ((n-384) / 6) ⟨(n-384) % 6, Nat.mod_lt _ (by decide)⟩ < 0
  else if n < 832 then Physical B r (n-768)
  else if n < 895 then active (n-832)
  else if n < 1273 then active ((n-895) / 6) ∧
    Rate B r ((n-895) / 6) ⟨(n-895) % 6, Nat.mod_lt _ (by decide)⟩ < 0
  else if n < 1279 then ProfileACanonical.present outer ⟨(n-1273) % 6, Nat.mod_lt _ (by decide)⟩
  else outer = n-1279

end
end Maths.SixSpeciesClassification.ProfileAProperSubsystemCommon
