import Maths.SixSpeciesClassification.ProfileAUVWPrincipal
import Maths.SixSpeciesClassification.ProfileAUVWMixtures
import Maths.SixSpeciesClassification.ProfileAChainCriterion
import Maths.SixSpeciesClassification.ProfileAStateSupport

/-! Pass from invariant probabilities of the original flow to the exact displayed
support laws. The last theorem isolates the outstanding recurrent-support coverage. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWBoundary
open Maths.Counterexample Set MeasureTheory Topology
open ProfileAUVWRealization ProfileAUVWMixtures ProfileACompactFlow
open ProfileAUVWExclusion (Parameters)
open InvariantPhysicalMeans (weight faceMean)
noncomputable section

def cell (k : Relative) : Mask ≃ Finset (Fin 6) :=
  (Equiv.ofBijective (fun s : Mask => ProfileARowCertificates.maskFace s.val)
    ⟨ProfileAStateSupport.maskFace_injective, ProfileAStateSupport.maskFace_surjective⟩).trans
    (permutation k).finsetCongr

theorem cell_mem (k : Relative) (s : Mask) (i : Fin 6) :
    permutation k i ∈ cell k s ↔ resident s i = true := by
  change permutation k i ∈ (ProfileARowCertificates.maskFace s.val).map (permutation k).toEmbedding ↔ _
  simp [ProfileARowCertificates.maskFace,ProfileACanonical.present,resident]

def weights (k : Relative) (U : State) (μ : ProbabilityMeasure (CompactBoxFlow.Box U)) (s : Mask) :=
  weight μ (populations U) (cell k s)

def normalizedMean (k : Relative) (q U : State) (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (s : Mask) : State :=
  PositiveEquilibriumNormalization.coordinates q (faceMean μ (populations U) (cell k s)) ∘ permutation k

section
variable {k : Relative} {B : Interaction} (hB : Realizes k B) (r q U : State)
  (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
  (model : CompactBoxFlow.Model (vectorField B r) U)
  (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
  (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (model.flow t) μ μ)

def law : Law (extract (normalizedDisplay k B q)) where
  w := weights k U μ
  x := normalizedMean k q U μ
  nonneg _ := InvariantPhysicalMeans.weight_nonnegative _ _ _
  present := by
    intro s hs i hi
    obtain ⟨positive,eqz⟩ := ((invariant_physical_decomposition B r U model μ hinv).2.2.1
      (cell k s) hs).1 _ ((cell_mem k s i).mpr hi)
    refine ⟨div_pos positive (hq _),?_⟩
    rw [original_growth hB r q _ hq heq i] at eqz
    exact (mul_eq_zero.mp eqz).resolve_left
      (PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative hB) hq _).ne'
  absent := by
    intro s hs i hi
    have hz := ((invariant_physical_decomposition B r U model μ hinv).2.2.1 (cell k s) hs).2
      (permutation k i) (fun h => by simpa [hi] using (cell_mem k s i).mp h)
    exact (PositiveEquilibriumNormalization.coordinates_zero_iff q _ hq _).mpr hz

include hB hq heq model hinv in
theorem weighted_integral (i : Fin 6) :
    (∫ z, perCapita B r z.val (permutation k i) ∂(μ : Measure (CompactBoxFlow.Box U))) =
      PositiveEquilibriumNormalization.speed B q (permutation k i) *
      ∑ s, weights k U μ s *
        ProfileAUVWExclusion.growth (extract (normalizedDisplay k B q)) (normalizedMean k q U μ s) i := by
  rw [(invariant_physical_decomposition B r U model μ hinv).2.2.2,
    ← Equiv.sum_comp (cell k) (fun S => weight μ (populations U) S *
      perCapita B r (faceMean μ (populations U) S) (permutation k i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [original_growth hB r q _ hq heq]
  dsimp only [normalizedMean, weights]
  ring

end

theorem singleton_excludes {p : Parameters} (hp : ProfileAUVWExclusion.Positive p) (L : Law p)
    (s : Mask) (proper : s ≠ 63) (pos : 0 < L.w s) (only : ∀ t ≠ s, L.w t = 0)
    (sat : ∀ i, ∑ t, L.w t * ProfileAUVWExclusion.growth p (L.x t) i ≤ 0) : False := by
  let A := ProfileAUVWExclusion.matrix p
  let a := ProfileAUVWExclusion.intrinsic p
  have eqn (x : State) (i : Fin 6) : PositiveEquilibriumNormalization.growth A a x i =
      ProfileAUVWExclusion.growth p x i := (ProfileAUVWExclusion.growth_eq_perCapita p x i).symm
  have equilibrium (i : Fin 6) : PositiveEquilibriumNormalization.growth A a (fun _ => 1) i = 0 := by
    simp [PositiveEquilibriumNormalization.growth,a,A,ProfileAUVWExclusion.intrinsic]
  have stationary (i : Fin 6) : L.x s i * PositiveEquilibriumNormalization.growth A a (L.x s) i = 0 := by
    rw [eqn]
    cases h : resident s i with
    | true => simp [(L.present s pos i h).2]
    | false => simp [L.absent s pos i h]
  have finite : ∀ t : Mask, t ≠ 63 → ∃ i, resident t i = false := by decide
  obtain ⟨j,hj⟩ := finite s proper
  obtain ⟨i,_,invades⟩ := ProfileAInvaders.missing_invader_of_principal_positive A
    (ProfileAUVWPrincipal.displayed_principal p hp) a (fun _ => 1) (L.x s) (fun _ => zero_lt_one)
    equilibrium stationary ⟨j,L.absent s pos j hj⟩
  rw [eqn] at invades
  have h := sat i
  rw [Finset.sum_eq_single s (fun t _ ht => by rw [only t ht,zero_mul]) (by simp)] at h
  exact (not_lt_of_ge h) (mul_pos pos invades)

/-- A failure must supply an actual boundary-chain measure whose positive-mass cells
survive both the single-face invader test and all three local mixture theorems. -/
theorem failure_measure {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (fails : ¬ Permanent B r) :
    ∃ (U : State) (_ : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
      (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
      (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
      (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ),
      CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _) ∧
      model.flow 1 '' (K : Set _) = (K : Set _) ∧
      (∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0) ∧
      (∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _)) ∧
      let L := law hB r q U hq heq model μ (fun t ht => inv t ht.1)
      (∑ s, L.w s) = 1 ∧ L.w 63 = 0 ∧
      (∀ i, ∑ s, L.w s * ProfileAUVWExclusion.growth (extract (normalizedDisplay k B q)) (L.x s) i ≤ 0) ∧
      (∃ s t, s ≠ t ∧ 0 < L.w s ∧ 0 < L.w t) ∧
      (∀ route, ¬ Matches L route) := by
  classical
  by_contra hn
  apply fails
  apply ProfileAChainCriterion.ranked_permanent_of_chain_conditions B r (rank k)
    (positively_ranked hB) (diagonal_negative hB)
  intro U hU model K chain fixed boundary μ inv carried rows
  apply hn
  let inv01 := fun (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) => inv t ht.1
  let L := law hB r q U hq heq model μ inv01
  have hp := (normalized_representation hB q hq).1
  have onBoundary (z) (hz : z ∈ (K : Set _)) :=
    (ProfileAChainCriterion.value_eq_zero_iff U z).mp (boundary hz)
  have full : cell k 63 = Finset.univ := by
    ext i
    obtain ⟨j,rfl⟩ := (permutation k).surjective i
    simpa only [Finset.mem_univ,iff_true] using (cell_mem k 63 j).mpr (by revert j; decide)
  have zero : L.w 63 = 0 := by
    change weight μ (populations U) (cell k 63) = 0
    rw [full]
    apply InvariantPhysicalMeans.full_weight_zero_of_boundary
    filter_upwards [carried] with y hy
    obtain ⟨t,ht,z,hz,rfl⟩ := hy
    obtain ⟨i,hi⟩ := onBoundary z hz
    exact ⟨i,(CompletePathSupport.flow_zero_iff B r U model i t ht.1 z).mpr hi⟩
  have total : (∑ s, L.w s) = 1 := by
    change (∑ s, weight μ (populations U) (cell k s)) = 1
    rw [Equiv.sum_comp (cell k)]
    exact InvariantPhysicalMeans.weights_sum_one _ _
  have sat (i : Fin 6) : ∑ s, L.w s *
      ProfileAUVWExclusion.growth (extract (normalizedDisplay k B q)) (L.x s) i ≤ 0 := by
    have h := rows (permutation k i)
    change (∫ z, perCapita B r z.val (permutation k i) ∂(μ : Measure (CompactBoxFlow.Box U))) ≤ 0 at h
    rw [weighted_integral hB r q U hq heq model μ inv01 i] at h
    by_contra! positive
    exact (not_lt_of_ge h) (mul_pos
      (PositiveEquilibriumNormalization.speed_positive B q (diagonal_negative hB) hq _) positive)
  refine ⟨U,hU,model,K,μ,inv,chain,fixed,onBoundary,carried,total,zero,sat,?_,
    fun route hm => matches_excludes hp L route hm sat⟩
  obtain ⟨s,hs⟩ : ∃ s, 0 < L.w s := by
    by_contra! h
    linarith [Finset.sum_nonpos (s := Finset.univ) (fun j _ => h j)]
  by_contra! unique
  have proper : s ≠ 63 := fun eq => (ne_of_gt hs) (eq ▸ zero)
  apply singleton_excludes hp L s proper hs _ sat
  intro t hts
  exact le_antisymm (unique s t hts.symm hs) (L.nonneg t)

end
end Maths.SixSpeciesClassification.ProfileAUVWBoundary
