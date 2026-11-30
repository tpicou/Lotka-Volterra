import Maths.SixSpeciesClassification.ProfileAUVWAtlas
import Maths.SixSpeciesClassification.ProfileAUVWLocalization
import Maths.SixSpeciesClassification.ProfileAChainCoreDichotomy

/-! Boundary coverage for the seven nonempty Profile A specializations.
All flow, cell and growth quantities refer to the original real realization. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWCoverage
open Maths.Counterexample Set MeasureTheory ProfileACompactFlow
open ProfileAUVWRealization ProfileAUVWMixtures ProfileAUVWBoundary
open ProfileAUVWRootChecks ProfileAUVWAtlas
open ProfileAUVWLocalization ProfileAFormalFaces Filter Topology
noncomputable section

/-- A root contains every positive-mass cell and its recorded growth signs
hold there. Zero-mass cells impose no conditions on the actual flow. -/
def Covered {p : ProfileAUVWExclusion.Parameters} (k : Relative) (L : Law p) : Prop :=
  ∃ R ∈ atlas k,
    (∀ s, 0 < L.w s → s ∈ R.vertices) ∧
    (∀ i s, 0 < L.w s → s ∈ R.gains i → 0 < ProfileAUVWExclusion.growth p (L.x s) i) ∧
    (R.nonpositive35 = true → 0 < L.w 35 → ProfileAUVWExclusion.growth p (L.x 35) 2 ≤ 0)

theorem covered_excludes {p : ProfileAUVWExclusion.Parameters} (hp : ProfileAUVWExclusion.Positive p)
    {k : Relative} {L : Law p} (covered : Covered k L) (pos : ∃ s, 0 < L.w s)
    (sat : ∀ i, ∑ s, L.w s * ProfileAUVWExclusion.growth p (L.x s) i ≤ 0) : False := by
  classical
  obtain ⟨R,hr,sub,gain,weak⟩ := covered
  let a := Finset.univ.filter (fun s => 0 < L.w s)
  have active (s) : s ∈ a ↔ 0 < L.w s := by simp [a]
  obtain ⟨t,ht⟩ := pos
  exact excludes hp k R hr L a active ⟨t,(active t).mpr ht⟩ (fun _ hs => sub _ ((active _).mp hs))
    (fun i s hs => gain i s ((active s).mp hs)) (fun h hs => weak h ((active _).mp hs)) sat

/-- The open coverage obligation. It suffices to localize a measure after
the single-support and unguarded local exclusions have already been applied. -/
def BoundaryCoverage {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) : Prop :=
  ∀ (U : State) (_ : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ),
    CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _) →
    model.flow 1 '' (K : Set _) = (K : Set _) →
    (∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0) →
    (∀ᵐ z ∂(μ : Measure _), z ∈ CompactFlowHull.hull model.flow 1 (K : Set _)) →
    let L := law hB r q U hq heq model μ (fun t ht => inv t ht.1)
    (∑ s, L.w s) = 1 → L.w 63 = 0 →
    (∀ i, ∑ s, L.w s * ProfileAUVWExclusion.growth (extract (normalizedDisplay k B q)) (L.x s) i ≤ 0) →
    (∃ s t, s ≠ t ∧ 0 < L.w s ∧ 0 < L.w t) → (∀ route, ¬ Matches L route) → Covered k L

/-- A finite selection in the displayed labels. Its members must have
recurrent witnesses in the same sampled set and physical formal faces in
the original coordinates. Every positive rate needs a negative compensator
in the same selection. -/
def RecurrentSelection {k : Relative} (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (K : Set (CompactBoxFlow.Box U)) (a : Selection) : Prop :=
  (∀ s ∈ a, ∃ z ∈ K, ProfileAStateSupport.support U z = cell k s ∧
    MapClusterPt z atTop (fun n : ℕ => (model.flow 1)^[n] z)) ∧
  (∀ s ∈ a, ∀ i ∈ cell k s, 0 < formalFace B r (cell k s) i) ∧
  ∀ s ∈ a, ∀ i, 0 < formalRate B r (cell k s) i →
    ∃ t ∈ a, formalRate B r (cell k t) i < 0

/-- A time-one recurrent point with physical support belongs to the resident
core attracting that support. The sampled set need only contain the point. -/
theorem recurrent_mem_core {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (vectorField B r) U}
    (D : ProfileAAmbientResidentCores.Data B r U model) (z : CompactBoxFlow.Box U)
    (eligible : ProfileAAmbientResidentCores.Eligible B r (ProfileAStateSupport.index U z))
    (returns : MapClusterPt z atTop (fun n : ℕ => (model.flow 1)^[n] z)) :
    z ∈ (D (ProfileAStateSupport.index U z)).carrier := by
  let C := D (ProfileAStateSupport.index U z)
  have realTime := CompletePathApproach.tendsto_nhdsSet_of_open _ _ _
    (C.attracts eligible z (ProfileAStateSupport.exact_support U z))
  have samples : Tendsto (fun n : ℕ => (model.flow 1)^[n] z) atTop (𝓝ˢ C.carrier) := by
    simpa only [CompactFlowHull.iterate_step model.flow model.zero model.add zero_le_one,
      mul_one,Function.comp_def] using realTime.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  by_contra outside
  have disj : Disjoint (𝓝 z) (𝓝ˢ C.carrier) :=
    disjoint_nhds_nhdsSet.mpr (by simpa only [C.compact.isClosed.closure_eq] using outside)
  exact (clusterPt_iff_not_disjoint.mp returns) (disj.mono_right samples)

/-- An active set of physical supports with incoming and outgoing weak
edges, in original species labels. -/
def TwoSided (B : Interaction) (r : State) (active : Nat → Prop) : Prop :=
  (∀ n, active n → n < 63) ∧
  (∀ n, active n → ProfileACompensationRules.Physical B r n) ∧
  (∀ n, active n → ∃ m, active m ∧ ProfileAProperGraphCommon.WeakEdge B r n m) ∧
  (∀ n, active n → ∃ m, active m ∧ ProfileAProperGraphCommon.WeakEdge B r m n)

theorem two_sided_of_endpoints {k : Relative} {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (vectorField B r) U}
    (D : ProfileAAmbientResidentCores.Data B r U model)
    (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U))
    (chain : CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _))
    (step : model.flow 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0)
    (endpoints : ∀ (p : ℝ → CompactBoxFlow.Box U),
      (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) → p 0 ∈ (K : Set _) →
      ∃ a b : Fin 64, Tendsto p atBot (𝓝ˢ (D a).carrier) ∧ Tendsto p atTop (𝓝ˢ (D b).carrier) ∧
        (a = b → p 0 ∈ (D a).carrier) ∧
        (a ≠ b → ProfileAProperGraphCommon.WeakEdge B r a.val b.val))
    {a : Selection} (size : 3 ≤ a.card) (sel : RecurrentSelection (k := k) B r U model K a) :
    ∃ active, TwoSided B r active ∧ ∀ s ∈ a, ∃ t : Fin 64,
      ProfileARowCertificates.maskFace t.val = cell k s ∧ active t.val := by
  classical
  rcases ProfileAChainCoreDichotomy.single_or_two_sided B r U model D
    K K.isCompact step chain endpoints with ⟨t,only⟩ | ⟨active,bounded,physical,next,prev,hit⟩
  · have sub : a ⊆ {(cell k).symm (ProfileARowCertificates.maskFace t.val)} := by
      intro s hs
      obtain ⟨z,hz,support,_⟩ := sel.1 s hs
      have e := ProfileAStateSupport.index_face U z
      rw [ProfileAStateSupport.core_index D t (only hz),support] at e
      exact Finset.mem_singleton.mpr ((Equiv.eq_symm_apply _).mpr e.symm)
    have bound := Finset.card_le_card sub
    simp only [Finset.card_singleton] at bound
    omega
  · refine ⟨active,⟨bounded,physical,next,prev⟩,?_⟩
    intro s hs
    obtain ⟨z,hz,supp,returns⟩ := sel.1 s hs
    let t := ProfileAStateSupport.index U z
    have eq : ProfileARowCertificates.maskFace t.val = cell k s :=
      (ProfileAStateSupport.index_face U z).trans supp
    have eligible : ProfileAAmbientResidentCores.Eligible B r t := by
      refine ⟨(ProfileAStateSupport.boundary_iff U z).mpr (boundary z hz),?_⟩
      unfold ProfileACompensationRules.Physical
      rw [eq]
      exact sel.2.1 s hs
    exact ⟨t,eq,hit t ⟨z,hz,recurrent_mem_core D z eligible returns⟩⟩

/-- It suffices to place the recurrent, sign-compensated selections inside
roots. All signs in this premise are evaluated at original formal faces. -/
theorem boundary_coverage_of_recurrent_selections {k : Relative} {B : Interaction}
    (hB : Realizes k B) (r q : State) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, perCapita B r q i = 0)
    (roots : ∀ (U : State) (_ : ∀ i, 0 < U i)
      (model : CompactBoxFlow.Model (vectorField B r) U)
      (K : TopologicalSpace.NonemptyCompacts (CompactBoxFlow.Box U)),
      CompactChainLimits.InternallyChainTransitive (model.flow 1) (K : Set _) →
      model.flow 1 '' (K : Set _) = (K : Set _) →
      (∀ z ∈ (K : Set (CompactBoxFlow.Box U)), ∃ i, z.val i = 0) →
      ∀ a : Selection, 63 ∉ a → 3 ≤ a.card →
      (∀ route, fits a route = false) → RecurrentSelection (k := k) B r U model K a →
      ∃ R ∈ atlas k, a ⊆ R.vertices ∧
        (∀ i, ∀ s ∈ a, s ∈ R.gains i → 0 < formalRate B r (cell k s) (permutation k i)) ∧
        (R.nonpositive35 = true → 35 ∈ a → formalRate B r (cell k 35) (permutation k 2) ≤ 0)) :
    BoundaryCoverage hB r q hq heq := by
  classical
  intro U hU model K μ inv chain step boundary carried
  let inv01 := fun (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) => inv t ht.1
  intro L _ full sat multi localTests
  let a := Finset.univ.filter (fun s => 0 < L.w s)
  have active (s) : s ∈ a ↔ 0 < L.w s := by simp [a]
  have rate (s) (hs : s ∈ a) (i : Fin 6) := formalRate_eq hB r q U hq heq model μ
    inv01 s ((active s).mp hs) i
  have speed (i : Fin 6) := PositiveEquilibriumNormalization.speed_positive B q
    (diagonal_negative hB) hq (permutation k i)
  have selection : RecurrentSelection (k := k) B r U model K a := by
    refine ⟨fun s hs => recurrent_point_of_mass B r U model K (fun z hz => step ▸
      mem_image_of_mem (model.flow 1) hz) μ (inv 1 zero_le_one) carried _ ((active s).mp hs), ?_, ?_⟩
    · intro s hs i hi
      have hm : 0 < weights k U μ s := (active s).mp hs
      rw [← faceMean_eq_formalFace hB r U model μ inv01 _ hm]
      exact (((invariant_physical_decomposition B r U model μ inv01).2.2.1 _ hm).1 i hi).1
    · intro s hs i
      obtain ⟨j,rfl⟩ := (permutation k).surjective i
      rw [rate s hs j, mul_pos_iff_of_pos_left (speed j)]
      intro gain
      obtain ⟨t,ht,loss⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
        L.w _ L.nonneg (sat j) s ((active s).mp hs) gain
      have hta := (active t).mpr ht
      exact ⟨t,hta,rate t hta j ▸ mul_neg_of_pos_of_neg (speed j) loss⟩
  obtain ⟨s,t,hst,hs,ht⟩ := multi
  obtain ⟨u,hus,hut,hu⟩ := third_face_of_saturation
    (normalized_representation hB q hq).1 L hst hs ht sat
  have triple : ({s,t,u} : Selection) ⊆ a := by
    simp [Finset.insert_subset_iff, (active s).mpr hs, (active t).mpr ht, (active u).mpr hu]
  have size : 3 ≤ a.card := by
    simpa [hst,hus.symm,hut.symm] using Finset.card_le_card triple
  obtain ⟨R,hR,sub,gain,weak⟩ := roots U hU model K chain step boundary a
    (fun h => (ne_of_gt ((active _).mp h)) full) size (fun route =>
      Bool.eq_false_iff.mpr (fun h => localTests route (matches_of_fits L a active route h))) selection
  refine ⟨R,hR,fun s hs => sub ((active s).mpr hs),?_,?_⟩
  · intro i s hs hg
    have h := gain i s ((active s).mpr hs) hg
    rwa [rate s ((active s).mpr hs) i, mul_pos_iff_of_pos_left (speed i)] at h
  · intro flag hs
    have h := weak flag ((active _).mpr hs)
    rw [rate 35 ((active _).mpr hs) 2] at h
    exact le_of_not_gt (fun pos => (not_lt_of_ge h) (mul_pos (speed 2) pos))

/-- The full-graph finite obligation. Coordinates of the graph use the
original species labels. The atlas uses the displayed labels. -/
def GraphPlacement (k : Relative) (B : Interaction) (r : State) : Prop :=
  ∀ (active : Nat → Prop), TwoSided B r active → ∀ a : Selection, a.Nonempty →
    (∀ s ∈ a, ∃ t : Fin 64, ProfileARowCertificates.maskFace t.val = cell k s ∧ active t.val) →
    (∀ s ∈ a, ∀ i, 0 < formalRate B r (cell k s) i → ∃ t ∈ a, formalRate B r (cell k t) i < 0) →
    ∃ R ∈ atlas k, a ⊆ R.vertices ∧
      (∀ i, ∀ s ∈ a, s ∈ R.gains i → 0 < formalRate B r (cell k s) (permutation k i)) ∧
      (R.nonpositive35 = true → 35 ∈ a → formalRate B r (cell k 35) (permutation k 2) ≤ 0)

/-- Construct the resident cores and their actual complete-path connections
from the proper-face and facet conditions. Only finite algebraic and graph
obligations remain for each sign matrix. -/
theorem boundary_coverage_of_finite_checks {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (escape : ∀ outer : Nat, 0 < outer → outer < 63 → ProfileACompensationRules.Physical B r outer →
      RelativeFacePersistence.RelativeEscapes B r (ProfileARowCertificates.maskFace outer))
    (sinks : ProfileAProperGraphCommon.FacetSinks B r) (placement : GraphPlacement k B r) :
    BoundaryCoverage hB r q hq heq := by
  have conditions : ProfileAResidentPersistence.FaceConditions B r :=
    ⟨ProfileAUVWPrincipal.original_principal hB,escape⟩
  apply boundary_coverage_of_recurrent_selections hB r q hq heq
  intro U hU model K chain step boundary a _ size _ sel
  obtain ⟨D⟩ := ProfileAAmbientResidentCores.exists_data_of_face_conditions B r U conditions hU model
  obtain ⟨active,graph,cells⟩ := two_sided_of_endpoints D K chain step boundary (by
    intro p complete start
    obtain ⟨s,t,past,future⟩ := ProfileABoundaryEndpoints.exists_endpoints_of_face_conditions
      B r U conditions sinks hU model D p complete (boundary _ start)
    exact ⟨s,t,past,future,ProfileAAmbientConnections.connection_of_face_conditions
      B r U conditions hU model D p complete s t past future⟩) size sel
  exact placement active graph a (Finset.card_pos.mp (by omega)) cells sel.2.2

theorem permanent_of_boundary_coverage {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (coverage : BoundaryCoverage hB r q hq heq) : Permanent B r := by
  by_contra fails
  obtain ⟨U,hU,model,K,μ,inv,chain,fixed,boundary,carried,total,full,sat,multi,localTests⟩ :=
    failure_measure hB r q hq heq fails
  have covered := coverage U hU model K μ inv chain fixed boundary carried total full sat multi localTests
  obtain ⟨s,_,_,hs,_⟩ := multi
  exact covered_excludes (normalized_representation hB q hq).1 covered ⟨s,hs⟩ sat

end
end Maths.SixSpeciesClassification.ProfileAUVWCoverage
