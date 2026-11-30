import Maths.SixSpeciesClassification.ProfileANecessaryGuard
import Maths.SixSpeciesClassification.ProfileANecessaryMass

/-! The actual finite guard deduction consumes the unchanged weights of every
proper physical face. This supplies the strict canonical rate4 loss at43. -/
namespace Maths.SixSpeciesClassification.ProfileANecessaryGuardMass
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
  ProfileAGlobalMixtures SaturatedCompensation
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem negative_four_at43 (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Face → ℝ)
    (hw : ∀ S, 0 ≤ w S)
    (hzero : ∀ S, ¬ ProperPhysical B r S → w S = 0)
    (htotal : 0 < ∑ S, w S)
    (hsaturated : ∀ i, ∑ S, w S * formalRate B r S i ≤ 0) :
    formalRate B r (maskFace 43) 4 < 0 := by
  classical
  have hphysical (S : Face) (hpos : 0 < w S) : ProperPhysical B r S := by
    by_contra h
    rw [hzero S h] at hpos
    exact (lt_irrefl 0) hpos
  have hsurj : ∀ S : Face, ∃ s : Fin 64, maskFace s.val = S := by decide
  have hmask (S : Face) (hS : S ≠ Finset.univ) :
      ∃ s : Nat, s < 63 ∧ maskFace s = S := by
    obtain ⟨s,hs⟩ := hsurj S
    have hne : s.val ≠ 63 := by
      intro h
      apply hS
      rw [← hs,h]
      decide
    exact ⟨s.val,by omega,hs⟩
  apply ProfileANecessaryGuard.negative_four_at43_of_compensation B r q hB hq heq
    (fun s => 0 < w (maskFace s))
  · exact ⟨43,by decide,
      ProfileANecessaryMass.positive_mass43 B r q hB hq heq w hw hzero htotal hsaturated⟩
  · intro s _ hs
    exact (hphysical (maskFace s) hs).2
  · intro s _ i hs hi
    obtain ⟨T,hT,hneg⟩ := exists_negative_of_positive_weighted_rate
      w (fun S => formalRate B r S i) hw (hsaturated i) (maskFace s) hs hi
    obtain ⟨t,ht,he⟩ := hmask T (hphysical T hT).1
    exact ⟨t,ht,by simpa [he] using hT,by simpa [Rate,he] using hneg⟩

end
end Maths.SixSpeciesClassification.ProfileANecessaryGuardMass
