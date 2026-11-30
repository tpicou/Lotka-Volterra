import Maths.SixSpeciesClassification.ProfileAProperSubsystemBinding
import Maths.SixSpeciesClassification.SaturatedCompensation
import Maths.SixSpeciesClassification.FiniteGrowthSeparation

/-! Common positive resident weights for every feasible proper subsystem.
All coefficients and formal faces belong to the original Profile A system.
Only resident rows are compensated; absent rows are unrestricted. -/
namespace Maths.SixSpeciesClassification.ProfileAProperSubsystemWeights
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
noncomputable section

def BoundaryFace (B : Interaction) (r : State) (outer : Nat) :=
  {T : Face // T ⊂ maskFace outer ∧ ∀ i ∈ T, 0 < formalFace B r T i}

instance (B : Interaction) (r : State) (outer : Nat) :
    Fintype (BoundaryFace B r outer) := by
  classical
  unfold BoundaryFace
  exact Fintype.ofFinite _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem maskFace_surjective :
    ∀ T : Face, ∃ s : Fin 64, maskFace s.val = T := by decide

private theorem proper_mask (B : Interaction) (r : State) (outer : Nat)
    (T : BoundaryFace B r outer) (s : Fin 64) (he : maskFace s.val = T.val) :
    s.val < 63 := by
  have hs := s.isLt
  have hn : s.val ≠ 63 := by
    intro h63
    have hm : maskFace 63 = (Finset.univ : Face) := by decide
    have hfull : T.val = Finset.univ := he.symm.trans (by simpa [h63] using hm)
    have hsub := T.property.1
    rw [hfull] at hsub
    exact hsub.2 (Finset.subset_univ _)
  omega

theorem mixture_escape (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (outer : Nat)
    (houterlo : 0 < outer) (houterhi : outer < 63) (houter : Physical B r outer)
    (w : BoundaryFace B r outer → ℝ) (hw : ∀ T, 0 ≤ w T)
    (htotal : 0 < ∑ T, w T) :
    ∃ i, i ∈ maskFace outer ∧ 0 < ∑ T, w T * formalRate B r T.val i := by
  classical
  by_contra! hsaturated
  let active : Nat → Prop := fun s =>
    ∃ T : BoundaryFace B r outer, maskFace s = T.val ∧ 0 < w T
  apply ProfileAProperSubsystemBinding.no_compensated_strict_subfaces
    B r q hB hq heq outer houterlo houterhi houter active
  · obtain ⟨T,hT⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos w htotal
    obtain ⟨s,he⟩ := maskFace_surjective T.val
    exact ⟨s,proper_mask B r outer T s he,T,he,hT⟩
  · intro s _ hs
    obtain ⟨T,he,hT⟩ := hs
    change ∀ i ∈ maskFace s, 0 < formalFace B r (maskFace s) i
    rw [he]
    exact T.property.2
  · intro s _ hs
    obtain ⟨T,he,hT⟩ := hs
    rw [he]
    exact T.property.1
  · intro s _ i hi hs hg
    obtain ⟨T,he,hT⟩ := hs
    have hgT : 0 < formalRate B r T.val i := by simpa only [Rate,he] using hg
    obtain ⟨U,hU,hgU⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
      w (fun T => formalRate B r T.val i) hw (hsaturated i hi) T hT hgT
    obtain ⟨t,ht⟩ := maskFace_surjective U.val
    refine ⟨t,proper_mask B r outer U t ht,⟨U,ht,hU⟩,?_⟩
    simpa only [Rate,ht] using hgU

theorem positive_resident_weights (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (outer : Nat)
    (houterlo : 0 < outer) (houterhi : outer < 63) (houter : Physical B r outer) :
    ∃ p : maskFace outer → ℝ, (∀ i, 0 < p i) ∧
      ∀ T : BoundaryFace B r outer, 0 < ∑ i, p i * formalRate B r T.val i := by
  apply FiniteGrowthSeparation.positive_weights_of_mixtures
    (fun (T : BoundaryFace B r outer) (i : maskFace outer) => formalRate B r T.val i)
  intro w hw ht
  obtain ⟨i,hi,hg⟩ := mixture_escape B r q hB hq heq outer
    houterlo houterhi houter w hw ht
  exact ⟨⟨i,hi⟩,hg⟩

theorem mixture_escape_all (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (outer : Nat)
    (houterlo : 0 < outer) (houterhi : outer < 63) (houter : Physical B r outer)
    (w : Face → ℝ) (hw : ∀ T, 0 ≤ w T)
    (hzero : ∀ T, ¬ (T ⊂ maskFace outer ∧ ∀ i ∈ T, 0 < formalFace B r T i) → w T = 0)
    (htotal : 0 < ∑ T, w T) :
    ∃ i, i ∈ maskFace outer ∧ 0 < ∑ T, w T * formalRate B r T i := by
  classical
  obtain ⟨p,hp,weights⟩ := positive_resident_weights B r q hB hq heq outer
    houterlo houterhi houter
  have valid (T : Face) (hT : 0 < w T) :
      T ⊂ maskFace outer ∧ ∀ i ∈ T, 0 < formalFace B r T i := by
    by_contra hn
    exact hT.ne' (hzero T hn)
  have nonneg (T : Face) : 0 ≤ w T * (∑ i, p i * formalRate B r T i) := by
    by_cases hT : w T = 0
    · simp [hT]
    · have hTpos : 0 < w T := lt_of_le_of_ne (hw T) (Ne.symm hT)
      exact mul_nonneg (hw T) (weights ⟨T,valid T hTpos⟩).le
  obtain ⟨T,hT⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos w htotal
  have hpos : 0 < ∑ T : Face, w T * (∑ i, p i * formalRate B r T i) := by
    exact Finset.sum_pos' (fun U _ => nonneg U)
      ⟨T,Finset.mem_univ T,mul_pos hT (weights ⟨T,valid T hT⟩)⟩
  have expand : (∑ T : Face, w T * (∑ i, p i * formalRate B r T i)) =
      ∑ i, p i * (∑ T : Face, w T * formalRate B r T i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro U _
    ring
  by_contra! hsaturated
  have hnonpos : (∑ i, p i * (∑ T : Face, w T * formalRate B r T i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hp i).le (hsaturated i i.property)
  rw [expand] at hpos
  exact hpos.not_ge hnonpos

end
end Maths.SixSpeciesClassification.ProfileAProperSubsystemWeights
