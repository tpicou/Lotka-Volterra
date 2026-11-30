import Maths.SixSpeciesClassification.ProfileAAmbientResidentCores
import Maths.SixSpeciesClassification.ProfileACycleGraphCommon
import Maths.SixSpeciesClassification.NestedFaceInvader
import Maths.SixSpeciesClassification.ProfileARootApplication

/-! Actual invariant probabilities carried by one proper resident core,
or by the checked good-face family, cannot have every mean growth nonpositive.
The coverage premises are explicit; no dynamical localization is inferred. -/
namespace Maths.SixSpeciesClassification.ProfileAInvariantExclusion
open Set Filter Function Topology MeasureTheory
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileACompensationRules ProfileAAmbientResidentCores ResidentMeanBridge
  ProfileASupportCoverage ProfileARootCoverage ProfileARootApplication
open ProfileAActualMeans (masks)
open ProfileACycleGraphCommon (Good)
noncomputable section

/-- Ambient invariant resident means are the literal formal population,
even though the ambient box includes every smaller coordinate face. -/
theorem core_integral_eq_formalRate (B : Interaction) (r U : State)
    (hB : RealizesCanonical B)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (D : CoreData B r U model s)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure (CompactBoxFlow.Box U)), z ∈ D.carrier)
    (i : Fin 6) :
    (∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) = formalRate B r (maskFace s.val) i := by
  let v := ProfileACompactFlow.populations U
  have hm := ResidentMeanAE.physical_mean_equilibrium_with_speeds μ model.flow
    model.continuous model.zero hinv B r (fun _ => 1) v (fun j => j ∈ maskFace s.val)
    (by intro j hj; exact zero_lt_one)
    (ProfileACompactFlow.populations_nonnegative U)
    (by
      intro j hj
      filter_upwards [carried] with z hz
      exact (D.exact_support hz).1 j hj)
    (by
      intro j hj
      filter_upwards [carried] with z hz
      exact D.absent z hz j hj)
    (by
      intro j hj z t ht
      simpa only [one_mul] using ProfileACompactFlow.populations_ode B r U model j z t ht.1)
  have mean : meanState μ v = formalFace B r (maskFace s.val) :=
    formalFace_unique B r hB _ _ hm.2 (fun j hj => (hm.1 j hj).2)
  have rate := growth_at_mean μ B r v i
  rw [mean] at rate
  exact rate.symm

/-- A probability carried by one actual proper core has a strict missing
species invader in its literal mean growth vector. -/
theorem core_positive (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (D : CoreData B r U model s)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure (CompactBoxFlow.Box U)), z ∈ D.carrier) :
    ∃ i, i ∉ maskFace s.val ∧
      0 < ∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  obtain ⟨z,hz⟩ := carried.exists
  have eligible := D.nonempty_iff.mp ⟨z,hz⟩
  have proper : (Finset.univ : Face) ≠ maskFace s.val := by
    have check : ∀ s : Fin 64, s.val < 63 → maskFace s.val ≠ Finset.univ := by decide
    exact Ne.symm (check s eligible.1)
  obtain ⟨i,hi,missing,positive⟩ := NestedFaceInvader.nested_face_invader B
    (ProfileAPrincipalMinors.original_principal_positive B hB) r q
    (formalFace B r (maskFace s.val)) Finset.univ (maskFace s.val)
    (Finset.subset_univ _) proper (by intro j hj; exact False.elim (hj (Finset.mem_univ j)))
    (fun j _ => hq j) (fun j _ => heq j)
    (formalFace_absent B r _) (formalFace_resident B r hB _)
  refine ⟨i,missing,?_⟩
  rw [core_integral_eq_formalRate B r U hB model s D μ hinv carried i]
  exact positive

theorem core_exclusion (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (D : CoreData B r U model s)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (carried : ∀ᵐ z ∂(μ : Measure (CompactBoxFlow.Box U)), z ∈ D.carrier)
    (hrows : ∀ i, (∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) : False := by
  obtain ⟨i,hi,positive⟩ := core_positive B r q U hB hq heq model s D μ hinv carried
  exact positive.not_ge (hrows i)

/-- Actual conditional physical means and strict good-face guards supply
the existing compensated mixture contradiction, with every mass retained. -/
theorem good_exclusion (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (coverage : ∀ S, 0 < InvariantPhysicalMeans.weight μ (ProfileACompactFlow.populations U) S →
      ∃ s : Nat, Good B r s ∧ maskFace s = S)
    (hrows : ∀ i, (∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0) : False := by
  let v := ProfileACompactFlow.populations U
  let w := InvariantPhysicalMeans.weight μ v
  let x := InvariantPhysicalMeans.faceMean μ v
  have physical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)) :=
    conditional_mean_physical μ v model.flow model.continuous model.zero hinv B r
      (ProfileACompactFlow.populations_nonnegative U)
      (by intro i z t ht; exact ProfileACompactFlow.populations_ode B r U model i z t ht.1)
  have covered (S : Cell) (hS : 0 < w S) :
      ∃ k : Fin 8, support (masks k) = S ∧ 0 < Rate B r (masks k) (escapeSpecies k) := by
    obtain ⟨s,hs,he⟩ := coverage S hS
    obtain ⟨k,hk,hg⟩ := hs
    exact ⟨k,by rw [hk]; exact he,by rw [hk]; exact hg⟩
  apply physical_escape_exclusion B r q hB hq heq w x
    (InvariantPhysicalMeans.weight_nonnegative μ v)
  · change 0 < ∑ S, InvariantPhysicalMeans.weight μ v S
    rw [InvariantPhysicalMeans.weights_sum_one]
    exact zero_lt_one
  · intro S hnot
    by_contra hn
    have hpos : 0 < w S := lt_of_le_of_ne (InvariantPhysicalMeans.weight_nonnegative μ v S) (Ne.symm hn)
    obtain ⟨k,hk,hg⟩ := covered S hpos
    apply hnot
    rw [← hk]
    exact (by decide : ∀ k : Fin 8, support (masks k) ∈ selectedCells) k
  · exact physical
  · intro k hk
    obtain ⟨l,hl,hg⟩ := covered (support (masks k)) hk
    have hlk : l = k := support_masks_injective hl
    subst l
    have hx := physical (masks k) hk
    have population : x (support (masks k)) = formalFace B r (maskFace (masks k)) := by
      apply formalFace_unique B r hB
      · intro i hi
        exact hx.absent i (by simpa [maskFace] using hi)
      · intro i hi
        exact hx.resident i (by simpa [maskFace] using hi)
    simpa only [Rate,formalRate,← population] using hg
  · intro i
    have mean := InvariantPhysicalMeans.growth_reconstruction μ v B r i
    change (∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U))) =
      ∑ S, w S * growth B r (x S) i at mean
    rw [← mean]
    exact hrows i

theorem good_positive (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)
    (coverage : ∀ S, 0 < InvariantPhysicalMeans.weight μ (ProfileACompactFlow.populations U) S →
      ∃ s : Nat, Good B r s ∧ maskFace s = S) :
    ∃ i, 0 < ∫ z, growth B r z.val i ∂(μ : Measure (CompactBoxFlow.Box U)) := by
  by_contra! hrows
  exact good_exclusion B r q U hB hq heq model μ hinv coverage hrows

end
end Maths.SixSpeciesClassification.ProfileAInvariantExclusion
