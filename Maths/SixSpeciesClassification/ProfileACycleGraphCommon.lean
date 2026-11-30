import Maths.SixSpeciesClassification.ProfileAProperGraphCommon
import Maths.SixSpeciesClassification.ProfileAExtraRoot

/-! Actual semantics for simple-cycle support and escape-sign coverage. -/
namespace Maths.SixSpeciesClassification.ProfileACycleGraphCommon
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
noncomputable section

def Good (B : Interaction) (r : State) (s : Nat) : Prop :=
  ∃ k : Fin 8, ProfileAActualMeans.masks k = s ∧
    0 < Rate B r s (ProfileARootCoverage.escapeSpecies k)

def valuation (B : Interaction) (r : State) (active : Nat → Prop)
    (chosen : Nat → Nat → Prop) : Sat.Valuation :=
  fun n => if n < 384 then 0 < Rate B r (n / 6) ⟨n % 6, Nat.mod_lt _ (by decide)⟩
  else if n < 768 then Rate B r ((n-384) / 6) ⟨(n-384) % 6, Nat.mod_lt _ (by decide)⟩ < 0
  else if n < 832 then Physical B r (n-768)
  else if n < 896 then active (n-832)
  else if n < 4992 then chosen ((n-896) / 64) ((n-896) % 64)
  else active (n-4992) ∧ ¬ Good B r (n-4992)

theorem extra56 (B : Interaction) (r q : State) (hB : RealizesCanonical B)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, growth B r q i = 0)
    (h : Physical B r 56) : 0 < Rate B r 56 1 ∨ 0 < Rate B r 56 2 := by
  apply ProfileAExtraRoot.original_face56_rates_positive B r q
    (formalFace B r (maskFace 56)) hB hq heq
  exact ⟨(fun i hi => formalFace_absent B r _ i (by simpa [maskFace] using hi)),
    (fun i hi => h i (by simpa [maskFace] using hi)),
    (fun i hi => formalFace_resident B r hB _ i (by simpa [maskFace] using hi))⟩

end
end Maths.SixSpeciesClassification.ProfileACycleGraphCommon
