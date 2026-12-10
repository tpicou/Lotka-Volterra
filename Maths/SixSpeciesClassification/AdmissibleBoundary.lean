import Maths.SixSpeciesClassification.Classification
import Maths.SixSpeciesClassification.ProfileAChainCriterion
import Maths.SixSpeciesClassification.CompletePathSupport
import Maths.SixSpeciesClassification.EndpointBoundaryMeasures

/-! General boundary-measure reduction for any admissible six-species matrix.
Localization to a finite graph of resident communities is a further step. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample RelayChain.Obstructions ProfileACompactFlow
open Set Filter Topology TopologicalSpace MeasureTheory InvariantPhysicalMeans
open scoped BoundedContinuousFunction

/-- Common positive invasion weights on the physical proper faces imply
permanence for any cycle-admissible six-species realization. The box, its
flow and its absorbing property are constructed from the coefficients. -/
theorem admissible_permanent_of_face_weights {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r p : State) (hp : ∀ i, 0 < p i)
    (faces : FaceWeightedBoundary.FaceWeights B r p) : Permanent B r := by
  obtain ⟨rank,hr⟩ := positive_rank_of_admissible hn ha
  obtain ⟨U,_,model,absorbs⟩ := exists_ranked_absorbing_model B r rank hr hn
  obtain ⟨d,hd,bounds⟩ := ProfileARealWeights.bounds_of_absorbing_face_weights B r U p
    model absorbs hp faces
  apply (permanent_iff_eventual_box B r).mpr
  refine ⟨d,max (d+1) (Finset.univ.sup' Finset.univ_nonempty U),hd,
    lt_of_lt_of_le (by linarith : d < d+1) (le_max_left _ _),fun x init sol => ?_⟩
  filter_upwards [bounds x init sol] with t ht i
  exact ⟨(ht i).1,(ht i).2.trans ((Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _))⟩

/-- Failure of the eventual box produces positive orbits whose entire tails
stay in arbitrarily small sublevels of the population product. -/
private theorem small_orbit {B : Interaction} {r U : State}
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (absorb : ProfileAPermanenceCriterion.Absorbs B r U model) (bad : ¬ Permanent B r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z : CompactBoxFlow.Box U, (∀ i, 0 < z.val i) ∧
      ∀ t ≥ 0, ProfileAChainCriterion.value U (model.flow t z) ≤ ε := by
  classical
  let V := ProfileAChainCriterion.value U
  let p := fun _ : Fin 6 => (1:ℝ)
  let G : CompactBoxFlow.Box U →ᵇ ℝ := ∑ i, ProfileAPermanenceCriterion.rates B r U i
  have hp (i : Fin 6) : 0 < p i := zero_lt_one
  have nn := RealMonomialPersistence.value_nonnegative p (populations U) (populations_nonnegative U)
  by_contra! no
  have weak (z : CompactBoxFlow.Box U) (h : 0 < V z) : ∃ t ≥ 0, ε < V (model.flow t z) := by
    apply no z
    intro i
    exact (z.property.1 i).lt_of_ne' (fun zero => h.ne'
      ((ProfileAChainCriterion.value_eq_zero_iff U z).mpr ⟨i,zero⟩))
  let m := Real.exp (-‖G‖)
  have loss (z) (s : ℝ) (hs : s ∈ Icc 0 1) : m * V z ≤ V (model.flow s z) := by
    have evolve := RealMonomialPersistence.evolution model.flow model.continuous model.zero p
      (populations U) (ProfileAPermanenceCriterion.rates B r U) (populations_nonnegative U)
      (populations_ode B r U model) s hs.1 z
    have integral := BoundaryRepulsion.orbit_integral_lower model.flow
      (fun x => model.continuous.comp (continuous_id.prodMk continuous_const)) G z hs.1 hs.2
    have factor : m ≤ Real.exp (∫ t in (0:ℝ)..s, G (model.flow t z)) := by
      apply Real.exp_le_exp.mpr
      simpa only [mul_one] using integral
    change m * RealMonomialPersistence.value p (populations U) z ≤ _
    rw [mul_comm, show V (model.flow s z) = _ from evolve]
    apply mul_le_mul_of_nonneg_left _ (nn z)
    simpa [G,p] using factor
  obtain ⟨η,hη,uniform⟩ := CompactPersistence.flow_persistence_of_weak model.flow
    model.continuous model.zero model.add V
    (RealMonomialPersistence.continuous_value p hp _) hε (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg G))) loss weak
  obtain ⟨d,hd,coords⟩ := RealMonomialPersistence.coordinates_of_value p hp (populations U)
    (populations_nonnegative U) hη
  apply bad
  apply (permanent_iff_eventual_box B r).mpr
  let hi := max (d+1) (Finset.univ.sup' Finset.univ_nonempty U)
  refine ⟨d,hi,hd,lt_of_lt_of_le (by linarith : d < d+1) (le_max_left _ _),
    fun x init sol => ?_⟩
  obtain ⟨a,_,z,hz,tail⟩ := absorb x init sol
  obtain ⟨L,hL⟩ := eventually_atTop.mp (uniform z (RealMonomialPersistence.value_positive p _ z hz))
  apply eventually_atTop.mpr
  refine ⟨a+max L 0, fun t ht i => ?_⟩
  have near := hL (t-a) (by linarith [le_max_left L 0])
  have eq := tail (t-a) (by linarith [le_max_right L 0])
  rw [add_sub_cancel] at eq
  rw [eq]
  exact ⟨coords _ near i, ((model.flow (t-a) z).property.2 i).trans
    ((Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _))⟩

/-- A failing realization gives an actual flow-invariant boundary probability.
Its exact-support masses form a probability vector, its positive-mass faces
have strictly positive resident equilibria, and the mixture of invasion rates
is nonpositive simultaneously in all six rows. -/
theorem failure_boundary_mixture {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State) (bad : ¬ Permanent B r) :
    ∃ U : State, (∀ i, 0 < U i) ∧ ∃ model : CompactBoxFlow.Model (vectorField B r) U,
      ProfileAPermanenceCriterion.Absorbs B r U model ∧
      ∃ K : NonemptyCompacts (CompactBoxFlow.Box U),
        CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _) ∧
        model.flow 1 '' (K : Set _) = (K : Set _) ∧ (∀ z ∈ K, ∃ i, z.val i = 0) ∧
        ∀ u ∈ CompactFlowHull.hull model.flow 1 (K : Set _),
        ∃ μ : ProbabilityMeasure (CompactBoxFlow.Box U),
          (∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ) ∧
          (∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _)) ∧
          (∀ S, 0 ≤ weight μ (populations U) S) ∧ (∑ S, weight μ (populations U) S = 1) ∧
          weight μ (populations U) Finset.univ = 0 ∧
          (∀ S, 0 < weight μ (populations U) S →
            (∀ i ∈ S, 0 < faceMean μ (populations U) S i ∧
              perCapita B r (faceMean μ (populations U) S) i = 0) ∧
            (∀ i ∉ S, faceMean μ (populations U) S i = 0)) ∧
          ∀ i, (∑ S, weight μ (populations U) S * perCapita B r (faceMean μ (populations U) S) i) ≤ 0 ∧
            (0 < u.val i → (∑ S, weight μ (populations U) S * perCapita B r (faceMean μ (populations U) S) i) = 0) := by
  classical
  obtain ⟨rank, hr⟩ := positive_rank_of_admissible hn ha
  obtain ⟨U,hU,model,absorb⟩ := exists_ranked_absorbing_model B r rank hr hn
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  choose z hz stay using fun n => small_orbit model absorb bad (ε n) (by dsimp [ε]; positivity)
  have positive (n t) (ht : 0 ≤ t) (i : Fin 6) : 0 < (model.flow t (z n)).val i :=
    ((model.flow t (z n)).property.1 i).lt_of_ne' (fun zero =>
      (hz n i).ne' ((CompletePathSupport.flow_zero_iff B r U model i t ht (z n)).mp zero))
  obtain ⟨K,chain,invar,bound,measures⟩ := EndpointBoundaryMeasures.of_small_orbits model.flow
    model.continuous model.zero model.add (populations U) (ProfileAPermanenceCriterion.rates B r U)
    (populations_ode B r U model) (ProfileAChainCriterion.value U)
    (RealMonomialPersistence.continuous_value _ (fun _ => zero_lt_one) _)
    (RealMonomialPersistence.value_nonnegative _ _ (populations_nonnegative U))
    z ε tendsto_one_div_add_atTop_nhds_zero_nat positive stay
  have boundary (z) (hz : z ∈ K) : ∃ i, z.val i = 0 :=
    (ProfileAChainCriterion.value_eq_zero_iff U z).mp (bound hz)
  refine ⟨U,hU,model,absorb,K,chain,invar,boundary,?_⟩
  rintro _ ⟨t,ht,w,hw,rfl⟩
  obtain ⟨μ,hμ,carry,rates⟩ := measures w hw
  have aeBoundary : ∀ᵐ z ∂(μ : Measure _), ∃ i, populations U i z = 0 := by
    filter_upwards [carry] with z hz
    obtain ⟨t,ht,w,hw,rfl⟩ := hz
    obtain ⟨i,zero⟩ := boundary w hw
    exact ⟨i,(CompletePathSupport.flow_zero_iff B r U model i t ht.1 w).mpr zero⟩
  obtain ⟨nonneg,total,residents,mixture⟩ := invariant_physical_decomposition B r U model μ
    (fun t ht => hμ t ht.1)
  refine ⟨μ,hμ,carry,nonneg,total,
    full_weight_zero_of_boundary μ _ aeBoundary,residents,fun i => ?_⟩
  rw [← mixture]
  refine ⟨(rates i).1, fun present => (rates i).2 ?_⟩
  exact (w.property.1 i).lt_of_ne' (fun zero => present.ne'
    ((CompletePathSupport.flow_zero_iff B r U model i t ht.1 w).mpr zero))

/-- Finite data obtained from one of the boundary measures. A certificate
that excludes every such mixture proves permanence of the realization. -/
theorem failure_face_weights {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State) (bad : ¬ Permanent B r) :
    ∃ (w : Finset (Fin 6) → ℝ) (x : Finset (Fin 6) → State),
      (∀ S, 0 ≤ w S) ∧ ((∑ S, w S) = 1) ∧ w Finset.univ = 0 ∧
      (∀ S, 0 < w S →
        (∀ i ∈ S, 0 < x S i ∧ perCapita B r (x S) i = 0) ∧ (∀ i ∉ S, x S i = 0)) ∧
      ∀ i, (∑ S, w S * perCapita B r (x S) i) ≤ 0 := by
  obtain ⟨U,_,model,_,K,_,_,_,measures⟩ := failure_boundary_mixture hn ha r bad
  obtain ⟨v,hv⟩ := K.nonempty
  have hull : v ∈ CompactFlowHull.hull model.flow 1 (K : Set _) :=
    ⟨0,⟨le_rfl,zero_le_one⟩,v,hv,model.zero v⟩
  obtain ⟨μ,_,_,nonneg,total,empty,residents,means⟩ := measures v hull
  exact ⟨_,_,nonneg,total,empty,residents,fun i => (means i).1⟩

end Maths.SixSpeciesClassification
