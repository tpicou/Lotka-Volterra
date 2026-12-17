import Maths.SixSpeciesClassification.CondensedResidentCores
import Maths.SixSpeciesClassification.FacetIntervalCompactness

/-! The connecting graph on a compact invariant boundary set uses actual
complete trajectories. Sampling at time one is used only to prove the
compactness and chain assertions. On a set invariant at all times the
one-step flow hull equals the set itself. -/
namespace Maths.SixSpeciesClassification.CondensedResidentCores
open Set Filter Function Topology MeasureTheory
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores ProfileAProperGraphCommon
  CompactChainLimits FiniteEndpointLocalization
open CondensedBoundaryLocalization (interval unique_endpoint)
open CompactBoxFlow (Box)
noncomputable section

variable {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U}

def Joins (D : Data B r U model) (L : Set (Box U)) (x : L) (a b : Fin 64) : Prop :=
  ∃ p : ℝ → Box U, Continuous p ∧ p 0 = x.val ∧
    (∀ t, p t ∈ CompactFlowHull.hull model.flow 1 L) ∧
    (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) ∧
    Tendsto p atBot (𝓝ˢ (D a).carrier) ∧ Tendsto p atTop (𝓝ˢ (D b).carrier)

def connection (D : Data B r U model) (L : Set (Box U)) (a b : Fin 64) : Prop :=
  a ≠ b ∧ ∃ x : L, Joins D L x a b

/-- Each point of an interval joins two supports in the specified component
of the actual graph. The predecessor set uniquely labels a component. -/
def piece (D : Data B r U model) (L : Set (Box U)) (c : Finset (Fin 64)) : Set L :=
  {x | ∃ a b, CondensedBoundaryLocalization.predecessors (connection D L) a = c ∧
    CondensedBoundaryLocalization.predecessors (connection D L) b = c ∧ Joins D L x a b}

/-- If the boundary set is invariant in continuous time, the chosen paths
never leave it, even between integer samples. -/
theorem hull_eq {L : Set (Box U)} (inv : ∀ t ≥ 0, model.flow t '' L = L) :
    CompactFlowHull.hull model.flow 1 L = L := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,z,hz,rfl⟩
    exact inv t ht.1 ▸ mem_image_of_mem (model.flow t) hz
  · exact fun x hx => ⟨0,⟨le_rfl,zero_le_one⟩,x,hx,model.zero x⟩

/-- The compact sets on the facets are invariant at every real time for
a continuously invariant boundary set. -/
theorem piece_invariant (D : Data B r U model) (L : Set (Box U))
    (inv : ∀ t ≥ 0, model.flow t '' L = L) (k : Fin 6) (c : Finset (Fin 64))
    (t : ℝ) (ht : 0 ≤ t) :
    model.flow t '' (Subtype.val '' (facet L k ∩ piece D L c)) =
      Subtype.val '' (facet L k ∩ piece D L c) := by
  have through (x : L) (hx : x ∈ facet L k ∩ piece D L c) :
      ∃ p : ℝ → Box U, p 0 = x.val ∧ (∀ u, model.flow t (p u) = p (u+t)) ∧
        ∀ u, p u ∈ Subtype.val '' (facet L k ∩ piece D L c) := by
    obtain ⟨hk,a,b,ha,hb,p,hp,h0,hH,complete,past,future⟩ := hx
    refine ⟨p,h0,fun u => complete u t ht,?_⟩
    intro u
    have member : p u ∈ L := hull_eq inv ▸ hH u
    refine ⟨⟨p u,member⟩,⟨?_,a,b,ha,hb,fun s => p (u+s),?_,?_,?_,?_,?_,?_⟩,rfl⟩
    · exact (CompletePathSupport.path_zero_iff B r U model p complete k u 0).mpr (by rw [h0]; exact hk)
    · exact hp.comp (continuous_const.add continuous_id)
    · exact congrArg p (add_zero u)
    · exact fun s => hH (u+s)
    · intro s v hv
      rw [complete _ _ hv,add_assoc]
    · apply past.comp (f := fun s => u + s)
      exact tendsto_atBot.2 fun z => (eventually_le_atBot (z-u)).mono fun s hs => by linarith
    · apply future.comp (f := fun s => u + s)
      exact tendsto_atTop.2 fun z => (eventually_ge_atTop (z-u)).mono fun s hs => by linarith
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨p,h0,step,inside⟩ := through x hx
    rw [← h0,step]
    exact inside _
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,h0,step,inside⟩ := through x hx
    exact ⟨p (-t),inside _,by rw [step,neg_add_cancel,h0]⟩

structure Localization (D : Data B r U model) (L : Set (Box U)) : Prop where
  paths : ∀ x : L, ∃ a b, Joins D L x a b
  same : ∀ x : L, ∀ a, Joins D L x a a → x ∈ cores D L a
  signs : ∀ a b, connection D L a b → WeakEdge B r a.val b.val
  compact : ∀ k c, IsCompact (facet L k ∩ piece D L c)
  fixed : ∀ k c, model.flow 1 '' (Subtype.val '' (facet L k ∩ piece D L c)) =
    Subtype.val '' (facet L k ∩ piece D L c)
  component : L.Nonempty → InternallyChainTransitive (model.flow 1) L →
    ∃ i, (cores D L i).Nonempty ∧ ∀ j, (cores D L j).Nonempty →
      Relation.ReflTransGen (connection D L) i j ∧ Relation.ReflTransGen (connection D L) j i
  carried : ∀ [MeasurableSpace L] [OpensMeasurableSpace L]
    (μ : Measure L) [IsFiniteMeasure μ] (f : L → L),
    (∀ x, (f x).val = model.flow 1 x.val) → MeasurePreserving f μ μ →
    ∀ᵐ x ∂μ, ∃ a, x ∈ cores D L a

theorem localize (sinks : FacetSinks B r) (D : Data B r U model) (endpoints : Endpoints D)
    (L : Set (Box U)) (compact : IsCompact L) (invariant : model.flow 1 '' L = L)
    (boundary : ∀ x ∈ L, ∃ i, x.val i = 0) : Localization D L := by
  classical
  let : CompactSpace L := isCompact_iff_compactSpace.mp compact
  have smooth := ProfileACompactFlow.smooth_vectorField B r
  obtain ⟨e,represents⟩ := CompactInvariantModel.model_restricted_homeomorph
    (ProfileACompactFlow.vectorField B r) smooth U model L compact 1 zero_le_one invariant
  let M := cores D L
  have compactM (s : Fin 64) : IsCompact (M s) :=
    ((D s).compact.isClosed.preimage continuous_subtype_val).isCompact
  have separateM : Pairwise (fun s t => Disjoint (M s) (M t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro z hs ht
    exact Set.disjoint_left.mp (ProfileAStateSupport.cores_pairwise_disjoint D hst) hs ht
  have injective := CompactBoxInjective.time_injective
    (ProfileACompactFlow.vectorField B r) smooth U model 1 zero_le_one
  have invariantM (s : Fin 64) : e '' M s = M s := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change (e z).val ∈ (D s).carrier
      rw [represents]
      exact (D s).invariant 1 zero_le_one ▸ mem_image_of_mem (model.flow 1) hz
    · intro z hz
      have hz' : z.val ∈ model.flow 1 '' (D s).carrier := by
        rw [(D s).invariant 1 zero_le_one]
        exact hz
      obtain ⟨y,hy,hey⟩ := hz'
      have cancel : model.flow 1 (e.symm z).val = z.val := by
        rw [← represents,e.apply_symm_apply]
      have equal : (e.symm z).val = y := injective (cancel.trans hey.symm)
      refine ⟨e.symm z,?_,e.apply_symm_apply z⟩
      change (e.symm z).val ∈ (D s).carrier
      rwa [equal]
  have samples (x : L) (a b) (j : Joins D L x a b) :
      Approaches e.symm x (M a) ∧ Approaches e x (M b) := by
    obtain ⟨p,_,hp0,_,complete,past,future⟩ := j
    have sampled (n : ℕ) := CompletePathSamples.model_samples
      (ProfileACompactFlow.vectorField B r) smooth U model L e represents p complete x hp0 n
    have samplePast : Tendsto (fun n : ℕ => (e.symm^[n] x).val) atTop (𝓝ˢ (D a).carrier) := by
      have h := past.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_def,fun n => (sampled n).2] using h
    have sampleFuture : Tendsto (fun n : ℕ => (e^[n] x).val) atTop (𝓝ˢ (D b).carrier) := by
      have h := future.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,fun n => (sampled n).1] using h

    exact ⟨CompactCoreApproach.subtype_approaches L e.symm x _ samplePast,
      CompactCoreApproach.subtype_approaches L e x _ sampleFuture⟩
  have existsEnds (x : L) : ∃ a b, Joins D L x a b ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → WeakEdge B r a.val b.val) := by
    let H := CompactFlowHull.hull model.flow 1 L
    have invariantH : ∀ t ≥ 0, model.flow t '' H = H :=
      CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one invariant
    have hxH : x.val ∈ H := ⟨0,⟨le_rfl,zero_le_one⟩,x.val,x.property,model.zero x.val⟩
    obtain ⟨p,hp,hp0,hpH,complete⟩ := CompactInvariantModel.model_complete_path
      (ProfileACompactFlow.vectorField B r) smooth U model H invariantH x.val hxH
    obtain ⟨a,b,past,future,same,diff⟩ := endpoints p complete (hp0 ▸ boundary _ x.property)
    refine ⟨a,b,⟨p,hp,hp0,hpH,complete,past,future⟩,?_,diff⟩
    intro eq
    have h := same eq
    rwa [hp0] at h
  have identify (x : L) (a b) (u : Approaches e.symm x (M a)) (v : Approaches e x (M b)) :
      Joins D L x a b ∧ (a = b → x ∈ M a) ∧ (a ≠ b → WeakEdge B r a.val b.val) := by
    obtain ⟨i,j,h,rest⟩ := existsEnds x
    obtain ⟨p,q⟩ := samples x i j h
    obtain rfl := unique_endpoint compactM separateM u p
    obtain rfl := unique_endpoint compactM separateM v q
    exact ⟨h,rest⟩
  have signs (a b) (h : connection D L a b) : WeakEdge B r a.val b.val := by
    obtain ⟨diff,x,hx⟩ := h
    obtain ⟨u,v⟩ := samples x a b hx
    exact (identify x a b u v).2.2 diff
  have ends (x : L) : ∃ a b, Approaches e.symm x (M a) ∧ Approaches e x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → connection D L a b) := by
    obtain ⟨a,b,h,same,_⟩ := existsEnds x
    obtain ⟨u,v⟩ := samples x a b h
    exact ⟨a,b,u,v,same,fun d => ⟨d,x,h⟩⟩
  have coincide (c) : piece D L c = interval e e.symm M (connection D L) c := by
    ext x
    constructor
    · rintro ⟨a,b,ha,hb,j⟩
      exact ⟨a,b,ha,hb,samples x a b j⟩
    · rintro ⟨a,b,ha,hb,u,v⟩
      exact ⟨a,b,ha,hb,(identify x a b u v).1⟩
  have preserve (k) (x : L) : e x ∈ facet L k ↔ x ∈ facet L k := by
    change (e x).val.val k = 0 ↔ x.val.val k = 0
    rw [represents]
    exact CompletePathSupport.flow_zero_iff B r U model k 1 zero_le_one x.val
  have localCompact (k c) : IsCompact (facet L k ∩ interval e e.symm M (connection D L) c) := by
    obtain ⟨rank,hr⟩ := facet_rank sinks D L k
    refine FacetIntervalCompactness.compact_interval_on_facet e M compactM separateM
      invariantM (connection D L) (facet L k) ?_ (fun x => (preserve k x).mpr) ?_
      (fun x _ => ends x) rank (fun i j hi hj h => hr i j hi hj (signs i j h)) c
    · exact isClosed_eq ((continuous_apply k).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · intro x hx
      exact (preserve k (e.symm x)).mp (by rwa [e.apply_symm_apply])
  refine ⟨?_,?_,signs,fun k c => by rw [coincide]; exact localCompact k c,?_,?_,?_⟩
  · intro x
    obtain ⟨a,b,h,_⟩ := existsEnds x
    exact ⟨a,b,h⟩
  · intro x a h
    obtain ⟨u,v⟩ := samples x a a h
    exact (identify x a a u v).2.1 rfl
  · intro k c
    rw [coincide]
    have h := CondensedBoundaryLocalization.interval_invariant (e : L → L) e.symm
      e.symm_apply_apply e.apply_symm_apply M (connection D L) c
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,⟨hx,hj⟩,rfl⟩,rfl⟩
      exact ⟨e x,⟨(preserve k x).mpr hx,h ▸ mem_image_of_mem e hj⟩,represents x⟩
    · rintro _ ⟨x,⟨hx,hj⟩,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (show x ∈ e '' interval e e.symm M (connection D L) c by rwa [h])
      exact ⟨y.val,⟨y,⟨(preserve k y).mp hx,hy⟩,rfl⟩,(represents y).symm⟩
  · intro inhabited chain
    let : Nonempty L := inhabited.to_subtype
    have keepL : MapsTo (model.flow 1) L L := by
      intro x hx
      exact invariant ▸ mem_image_of_mem (model.flow 1) hx
    have chainL : InternallyChainTransitive e univ := by
      have h := CompactInvariantModel.restrict_internal_chain_transitive (model.flow 1) L keepL chain
      have equal : (fun z : L => (⟨model.flow 1 z.val,keepL z.property⟩ : L)) = e := by
        funext z
        apply Subtype.ext
        exact (represents z).symm
      rwa [equal] at h
    exact CondensedBoundaryLocalization.resident_supports_in_one_component e e.symm
      e.continuous e.symm.continuous e.symm_apply_apply e.apply_symm_apply M compactM
      separateM invariantM (connection D L) (by
        intro x
        obtain ⟨a,b,u,v,_,d⟩ := ends x
        exact ⟨a,b,u,v,d⟩) (facet L) (fun x => boundary x.val x.property) localCompact chainL
  · intro _ _ μ _ f hf inv
    have ident : f = e := funext fun x => Subtype.ext ((hf x).trans (represents x).symm)
    subst f
    apply CondensedBoundaryLocalization.ae_mem_resident_cores μ e inv M
      (fun i => (compactM i).isClosed)
    intro x
    obtain ⟨a,b,_,v,_⟩ := ends x
    exact ⟨b,v⟩

end
end Maths.SixSpeciesClassification.CondensedResidentCores
