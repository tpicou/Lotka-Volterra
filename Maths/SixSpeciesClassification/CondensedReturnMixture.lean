import Maths.SixSpeciesClassification.CondensedReturnFlow
import Maths.SixSpeciesClassification.AdmissibleBoundary
import Maths.SixSpeciesClassification.ProfileAUVWCoverage
import Maths.SixSpeciesClassification.SaturatedCompensation

/-! Exact finite mixtures from a failure of permanence. The invariant
probability need only be carried by the continuous hull of the sampled set.
A positive-mass support yields a recurrent point with that support in the
sampled set itself. This lets us use the *same* record for every endpoint. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileACompactFlow ProfileAAmbientResidentCores
  CondensedResidentCores ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)
open RelayChain.Obstructions (Admissible)
open InvariantPhysicalMeans (weight faceMean)
open CompactBoxFlow (Box)
open Set MeasureTheory
noncomputable section

/-- Support and species indices use the catalogue labels. The population
units, rates and masses are those of the original system. -/
def mixtureRate (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (w : Mask → ℝ)
    (i : Fin 6) : ℝ :=
  ∑ s, w s * formalRate B r (cell ((encode σ).symm s)) (σ i)

structure WeightedFaces (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) where
  w : Mask → ℝ
  nonneg : ∀ s, 0 ≤ w s
  mass : ∑ s, w s = 1
  proper : ∀ s, 0 < w s → cell ((encode σ).symm s) ≠ Finset.univ
  physical : ∀ s, 0 < w s → ProfileACompensationRules.Physical B r ((encode σ).symm s).val
  resident_zero : ∀ s, 0 < w s → ∀ i, resident s i = true →
    formalRate B r (cell ((encode σ).symm s)) (σ i) = 0
  saturated : ∀ i, mixtureRate σ B r w i ≤ 0

structure LocalMixture (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (d : Record)
    extends WeightedFaces σ B r where
  inside : ∀ s, 0 < w s → d.contains s

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r U : State} {e : Entry}
  {model : CompactBoxFlow.Model (vectorField B r) U}

theorem WeightedFaces.compensate (v : WeightedFaces σ B r) (s : Mask)
    (hs : 0 < v.w s) (i : Fin 6) (gain : positive σ B r s i) :
    ∃ t, 0 < v.w t ∧ formalRate B r (cell ((encode σ).symm t)) (σ i) < 0 :=
  SaturatedCompensation.exists_negative_of_positive_weighted_rate v.w
    (fun t => formalRate B r (cell ((encode σ).symm t)) (σ i))
    v.nonneg (v.saturated i) s hs gain

/-- A singleton would have a strictly positive invasion rate, including
when the sole occupied support is the empty face. -/
theorem WeightedFaces.not_singleton (v : WeightedFaces σ B r)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : HasPositiveEquilibrium B r) (a : Mask)
    (only : ∀ s, 0 < v.w s → (encode σ).symm s = a) : False := by
  obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
    (by rw [v.mass]; exact zero_lt_one)
  obtain ⟨q,hq,eq⟩ := equilibrium
  have full : q = formalFace B r Finset.univ := formalFace_unique_of_principal B r
    principal _ _ (by simp) (fun i _ => eq i)
  have sub : cell ((encode σ).symm s) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,v.proper s hs⟩
  obtain ⟨j,_,_,gain⟩ := ProfileAUVWBasis.invader_of_subset B principal r _ _ sub
    (fun i _ => full ▸ hq i)
  obtain ⟨i,rfl⟩ := σ.surjective j
  obtain ⟨t,ht,loss⟩ := v.compensate s hs i gain
  rw [(only t ht).trans (only s hs).symm] at loss
  exact gain.not_ge loss.le

/-- A hit is stronger than membership of a support in a list. It supplies
an actual point of K at which the entire support is present. -/
def Hits (D : Data B r U model) (K : Set (Box U)) (v : WeightedFaces σ B r) : Prop :=
  ∀ s, 0 < v.w s → (cores D K ((encode σ).symm s)).Nonempty

/-- Recover an intersection with the sampled core without assuming the
measure on the full box is carried by K. -/
theorem core_hit_of_weight (D : Data B r U model) (K : Set (Box U))
    (step : model.flow 1 '' K = K) (boundary : ∀ z ∈ K, ∃ i, z.val i = 0)
    (μ : ProbabilityMeasure (Box U)) (inv : MeasurePreserving (model.flow 1) μ μ)
    (carry : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 K)
    (s : Mask) (hw : 0 < weight μ (populations U) (cell s))
    (physical : ProfileACompensationRules.Physical B r s.val) :
    (cores D K s).Nonempty := by
  obtain ⟨z,hz,supp,returns⟩ :=
    ProfileAUVWLocalization.recurrent_point_of_mass B r U model K
      (fun z hz => step ▸ mem_image_of_mem (model.flow 1) hz) μ inv carry (cell s) hw
  have index : ProfileAStateSupport.index U z = s :=
    ProfileAStateSupport.maskFace_injective ((ProfileAStateSupport.index_face U z).trans supp)
  have eligible : Eligible B r (ProfileAStateSupport.index U z) :=
    ⟨(ProfileAStateSupport.boundary_iff U z).mpr (boundary z hz),index ▸ physical⟩
  have inside := ProfileAUVWCoverage.recurrent_mem_core D z eligible returns
  exact ⟨⟨z,hz⟩,show z ∈ (D s).carrier from index ▸ inside⟩

private theorem extract_mixture (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (D : Data B r U model) (K : Set (Box U))
    (step : model.flow 1 '' K = K) (boundary : ∀ z ∈ K, ∃ i, z.val i = 0)
    (u : Box U) (μ : ProbabilityMeasure (Box U))
    (inv : MeasurePreserving (model.flow 1) μ μ)
    (carry : ∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 K)
    (nn : ∀ S, 0 ≤ weight μ (populations U) S)
    (total : ∑ S, weight μ (populations U) S = 1)
    (full : weight μ (populations U) Finset.univ = 0)
    (physical : ∀ S, 0 < weight μ (populations U) S →
      (∀ i ∈ S, 0 < faceMean μ (populations U) S i ∧
        perCapita B r (faceMean μ (populations U) S) i = 0) ∧
      (∀ i ∉ S, faceMean μ (populations U) S i = 0))
    (rates : ∀ i, (∑ S, weight μ (populations U) S *
        perCapita B r (faceMean μ (populations U) S) i) ≤ 0 ∧
      (0 < u.val i → (∑ S, weight μ (populations U) S *
        perCapita B r (faceMean μ (populations U) S) i) = 0)) :
    ∃ v : WeightedFaces σ B r, Hits D K v ∧
      ∀ i, 0 < u.val (σ i) → mixtureRate σ B r v.w i = 0 := by
  let label : Mask ≃ Face := (encode σ).symm.trans cell
  let w (s : Mask) := weight μ (populations U) (label s)
  have unique (S : Face) (hm : 0 < weight μ (populations U) S) :
      faceMean μ (populations U) S = formalFace B r S := by
    obtain ⟨res,abs⟩ := physical S hm
    exact formalFace_unique_of_principal B r principal S _ abs (fun i hi => (res i hi).2)
  have phys (s : Mask) (hs : 0 < w s) :
      ProfileACompensationRules.Physical B r ((encode σ).symm s).val := by
    intro i hi
    change 0 < formalFace B r (label s) i
    rw [← unique _ hs]
    exact ((physical _ hs).1 i hi).1
  have recon (i : Fin 6) : mixtureRate σ B r w i =
      ∑ S, weight μ (populations U) S * perCapita B r (faceMean μ (populations U) S) (σ i) := by
    change (∑ s, weight μ (populations U) (label s) * formalRate B r (label s) (σ i)) = _
    rw [Equiv.sum_comp label (fun S => weight μ (populations U) S * formalRate B r S (σ i))]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : 0 < weight μ (populations U) S
    · rw [unique _ h]; rfl
    · rw [le_antisymm (le_of_not_gt h) (nn S),zero_mul,zero_mul]
  let v : WeightedFaces σ B r := {
    w := w
    nonneg := fun s => nn (label s)
    mass := (Equiv.sum_comp label (weight μ (populations U))).trans total
    proper := by
      intro s hs eq
      change label s = Finset.univ at eq
      exact hs.ne' ((congrArg (weight μ (populations U)) eq).trans full)
    physical := phys
    resident_zero := fun s _ i hi =>
      formalFace_resident_of_principal B r principal _ _ ((mem_display σ s i).mpr hi)
    saturated := fun i => (recon i).trans_le (rates (σ i)).1 }
  exact ⟨v,fun s hs => core_hit_of_weight D K step boundary μ inv carry _ hs (phys s hs),
    fun i hi => (recon i).trans ((rates (σ i)).2 hi)⟩

/-- Choose one sampled set and one record before choosing a second
endpoint. Every positive-mass support of the first mixture supplies an
endpoint at which a new saturated mixture has zero growth on all its
residents. The two mixtures need not have the same positive weights. -/
theorem failure_local_mixture (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (equilibrium : HasPositiveEquilibrium B r) (flow : ReturnFlow e σ B r)
    (collapse : ∀ d ∈ e.records, envelope e σ d = scope σ d)
    (bad : ¬ Permanent B r) :
    ∃ d ∈ e.records, d.agrees (positive σ B r) ∧ ∃ v : LocalMixture σ B r d,
      ∀ s, 0 < v.w s → ∃ t : LocalMixture σ B r d,
        ∀ i, resident s i = true → mixtureRate σ B r t.w i = 0 := by
  obtain ⟨U,hU,model,_,K,chain,step,boundary,measures⟩ :=
    failure_boundary_mixture hn ha r bad
  have principal := principal_of_admissible hn ha
  obtain ⟨D,_,_,decomp⟩ := flow.every_box U hU model
  have loc := (decomp K K.isCompact step boundary).2.2
  obtain ⟨a,⟨x,_⟩,E,shape,all,_⟩ := loc K.nonempty chain
  have at_point (u : K) : ∃ v : WeightedFaces σ B r, Hits D K v ∧
      ∀ i, 0 < u.val.val (σ i) → mixtureRate σ B r v.w i = 0 := by
    have hx : u.val ∈ CompactFlowHull.hull model.flow 1 (K : Set _) :=
      ⟨0,⟨le_rfl,zero_le_one⟩,u.val,u.property,model.zero u.val⟩
    obtain ⟨μ,inv,carry,nn,total,full,phys,rates⟩ := measures u.val hx
    exact extract_mixture principal D K step boundary u.val μ (inv 1 zero_le_one)
      carry nn total full phys rates
  obtain ⟨v,hv,_⟩ := at_point x
  rcases shape with singleton | ⟨d,mem,agree,_,enclosed⟩
  · exfalso
    apply v.not_singleton principal equilibrium a
    intro s hs
    have h := all _ (hv s hs)
    rw [singleton] at h
    exact h
  · rw [collapse d mem] at enclosed
    have inside (m : WeightedFaces σ B r) (hm : Hits D K m) :
        ∀ s, 0 < m.w s → d.contains s := by
      intro s hs
      have h := all _ (hm s hs)
      rw [enclosed] at h
      change d.contains (encode σ ((encode σ).symm s)) at h
      rwa [Equiv.apply_symm_apply] at h
    refine ⟨d,mem,agree,⟨v,inside v hv⟩,?_⟩
    intro s hs
    obtain ⟨z,hz⟩ := hv s hs
    obtain ⟨t,ht,zero⟩ := at_point z
    refine ⟨⟨t,inside t ht⟩,?_⟩
    intro i hi
    apply zero i
    exact ((D ((encode σ).symm s)).exact_support (z := z.val) hz).1 (σ i)
      ((mem_display σ s i).mpr hi)

end
end Maths.SixSpeciesClassification.CondensedReturns
