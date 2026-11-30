import Maths.SixSpeciesClassification.ProfileANecessaryFace
import Maths.SixSpeciesClassification.ProfileAGlobalMixtures

/-! The finite actual-coefficient deduction applies to the original weights of
an arbitrary saturated mixture. No restriction to a compensated subfamily is
made: every proper physical support is retained. -/
namespace Maths.SixSpeciesClassification.ProfileANecessaryMass
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
  ProfileAGlobalMixtures SaturatedCompensation
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem maskFace_surjective :
    ∀ S : Face, ∃ s : Fin 64, maskFace s.val = S := by decide

private theorem proper_mask (S : Face) (hS : S ≠ Finset.univ) :
    ∃ s : Nat, s < 63 ∧ maskFace s = S := by
  obtain ⟨s,hs⟩ := maskFace_surjective S
  have hne : s.val ≠ 63 := by
    intro h
    apply hS
    rw [← hs,h]
    decide
  exact ⟨s.val,by omega,hs⟩

theorem positive_mass43 (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Face → ℝ)
    (hw : ∀ S, 0 ≤ w S)
    (hzero : ∀ S, ¬ ProperPhysical B r S → w S = 0)
    (htotal : 0 < ∑ S, w S)
    (hsaturated : ∀ i, ∑ S, w S * formalRate B r S i ≤ 0) :
    0 < w (maskFace 43) := by
  classical
  have hphysical (S : Face) (hpos : 0 < w S) : ProperPhysical B r S := by
    by_contra h
    rw [hzero S h] at hpos
    exact (lt_irrefl 0) hpos
  apply ProfileANecessaryFace.necessary_of_compensation B r q hB hq heq
    (fun s => 0 < w (maskFace s))
  · obtain ⟨S,hS⟩ := exists_positive_weight_of_sum_pos w htotal
    obtain ⟨s,hs,he⟩ := proper_mask S (hphysical S hS).1
    exact ⟨s,hs,by simpa [he] using hS⟩
  · intro s _ hs
    exact (hphysical (maskFace s) hs).2
  · intro s _ i hs hi
    obtain ⟨T,hT,hneg⟩ := exists_negative_of_positive_weighted_rate
      w (fun S => formalRate B r S i) hw (hsaturated i) (maskFace s) hs hi
    obtain ⟨t,ht,he⟩ := proper_mask T (hphysical T hT).1
    exact ⟨t,ht,by simpa [he] using hT,by simpa [Rate,he] using hneg⟩

theorem physical43 (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Face → ℝ)
    (hw : ∀ S, 0 ≤ w S)
    (hzero : ∀ S, ¬ ProperPhysical B r S → w S = 0)
    (htotal : 0 < ∑ S, w S)
    (hsaturated : ∀ i, ∑ S, w S * formalRate B r S i ≤ 0) :
    ProperPhysical B r (maskFace 43) := by
  have hpos := positive_mass43 B r q hB hq heq w hw hzero htotal hsaturated
  by_contra h
  rw [hzero _ h] at hpos
  exact (lt_irrefl 0) hpos

theorem escapes_of_not_physical43 (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (hmissing : ¬ ProperPhysical B r (maskFace 43)) : Escapes B r := by
  intro w hw hzero htotal
  by_contra! hsaturated
  exact hmissing (physical43 B r q hB hq heq w hw hzero htotal hsaturated)

end
end Maths.SixSpeciesClassification.ProfileANecessaryMass
