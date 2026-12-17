import Maths.SixSpeciesClassification.FiniteEndpointLocalization
import Mathlib.Data.Finset.Max
import Mathlib.Dynamics.Ergodic.Conservative

/-! Localization in the strongly connected components of a finite endpoint graph.
The phase space is the compact chain-transitive boundary set under study.
Compactness of the connecting intervals on the individual facets is an explicit
hypothesis. The edge relation may contain additional transitions. -/

namespace Maths.SixSpeciesClassification.CondensedBoundaryLocalization

open Set Filter Function Topology
open FiniteEndpointLocalization (Approaches)
open CompactChainLimits (InternallyChainTransitive)

variable {X ι φ : Type*}

/-- The vertices from which a directed path reaches `i`, including `i` itself. -/
noncomputable def predecessors [Fintype ι] (edge : ι → ι → Prop) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => Relation.ReflTransGen edge j i)

@[simp] theorem mem_predecessors [Fintype ι] {edge : ι → ι → Prop} {i j : ι} :
    j ∈ predecessors edge i ↔ Relation.ReflTransGen edge j i := by
  classical
  simp [predecessors]

theorem same_component [Fintype ι] {edge : ι → ι → Prop} {i j : ι} :
    predecessors edge i = predecessors edge j ↔
      Relation.ReflTransGen edge i j ∧ Relation.ReflTransGen edge j i := by
  constructor
  · intro eq
    have hi : i ∈ predecessors edge i := mem_predecessors.mpr .refl
    have hj : j ∈ predecessors edge j := mem_predecessors.mpr .refl
    exact ⟨mem_predecessors.mp (eq ▸ hi), mem_predecessors.mp (eq.symm ▸ hj)⟩
  · rintro ⟨forward, backward⟩
    ext k
    simp only [mem_predecessors]
    exact ⟨fun path => path.trans forward, fun path => path.trans backward⟩

section Dynamics

variable [MetricSpace X] [Fintype ι]

/-- Points whose past and future resident endpoints belong to the component
with predecessor set `c`. This includes the connecting orbits. -/
def interval (f g : X → X) (M : ι → Set X) (edge : ι → ι → Prop) (c : Finset ι) : Set X :=
  {x | ∃ i j, predecessors edge i = c ∧ predecessors edge j = c ∧
    Approaches g x (M i) ∧ Approaches f x (M j)}

private theorem approaches_step (f : X → X) (x : X) (S : Set X) :
    Approaches f (f x) S ↔ Approaches f x S := by
  constructor
  · intro h O hO hS
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h O hO hS)
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact (Function.iterate_succ_apply f n x) ▸ hN n (by omega)
  · intro h O hO hS
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h O hO hS)
    exact eventually_atTop.2 ⟨N, fun n hn => by
      rw [← Function.iterate_succ_apply]
      exact hN (n+1) (by omega)⟩

omit [Fintype ι] in
theorem unique_endpoint {f : X → X} {x : X} {M : ι → Set X}
    (compact : ∀ i, IsCompact (M i)) (separate : Pairwise (fun i j => Disjoint (M i) (M j)))
    {i j : ι} (hi : Approaches f x (M i)) (hj : Approaches f x (M j)) : i = j := by
  by_contra h
  obtain ⟨U,V,openU,openV,hU,hV,disj⟩ :=
    normal_separation (compact i).isClosed (compact j).isClosed (separate h)
  obtain ⟨n, hn, hn'⟩ := ((hi U openU hU).and (hj V openV hV)).exists
  exact Set.disjoint_left.mp disj hn hn'

theorem interval_invariant (f g : X → X) (left : LeftInverse g f)
    (right : RightInverse g f) (M : ι → Set X) (edge : ι → ι → Prop) (c : Finset ι) :
    f '' interval f g M edge c = interval f g M edge c := by
  have step (x : X) : f x ∈ interval f g M edge c ↔ x ∈ interval f g M edge c := by
    have past (i : ι) : Approaches g (f x) (M i) ↔ Approaches g x (M i) := by
      simpa only [left x] using (approaches_step g (f x) (M i)).symm
    constructor
    · rintro ⟨a,b,ha,hb,p,q⟩
      exact ⟨a,b,ha,hb,(past a).1 p,(approaches_step f x _).1 q⟩
    · rintro ⟨a,b,ha,hb,p,q⟩
      exact ⟨a,b,ha,hb,(past a).2 p,(approaches_step f x _).2 q⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (step y).2 hy
  · intro hx
    exact ⟨g x,(step (g x)).1 (by simpa only [right x] using hx),right x⟩

private theorem resident_subset_interval (f g : X → X) (left : LeftInverse g f)
    (M : ι → Set X) (invariant : ∀ i, f '' M i = M i) (edge : ι → ι → Prop) (i : ι) :
    M i ⊆ interval f g M edge (predecessors edge i) := by
  intro x hx
  have forward : MapsTo f (M i) (M i) := fun y hy =>
    invariant i ▸ mem_image_of_mem f hy
  have backward : MapsTo g (M i) (M i) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (show y ∈ f '' M i by rwa [invariant])
    simpa only [left z] using hz
  have approaches (u : X → X) (h : MapsTo u (M i) (M i)) : Approaches u x (M i) :=
    fun _ _ sub => Eventually.of_forall (fun n => sub (h.iterate n hx))
  exact ⟨i,i,rfl,rfl,approaches g backward,approaches f forward⟩

private theorem approaches_mono (f : X → X) (x : X) {S T : Set X}
    (h : Approaches f x S) (sub : S ⊆ T) : Approaches f x T :=
  fun O hO hT => h O hO (sub.trans hT)

/-- If the resident endpoints exist and their component intervals on each facet
are compact, all resident sets meeting this chain-transitive space belong to
one strongly connected component of the endpoint graph. -/
theorem resident_supports_in_one_component [CompactSpace X] [Nonempty X] [Fintype φ]
    (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (left : LeftInverse g f) (right : RightInverse g f)
    (M : ι → Set X) (compact : ∀ i, IsCompact (M i))
    (separate : Pairwise (fun i j => Disjoint (M i) (M j)))
    (invariant : ∀ i, f '' M i = M i) (edge : ι → ι → Prop)
    (endpoints : ∀ x, ∃ a b, Approaches g x (M a) ∧ Approaches f x (M b) ∧
      (a ≠ b → edge a b))
    (facet : φ → Set X) (cover : ∀ x, ∃ k, x ∈ facet k)
    (localCompact : ∀ k c, IsCompact (facet k ∩ interval f g M edge c))
    (chain : InternallyChainTransitive f univ) :
    ∃ i, (M i).Nonempty ∧ ∀ j, (M j).Nonempty →
      Relation.ReflTransGen edge i j ∧ Relation.ReflTransGen edge j i := by
  classical
  let B := interval f g M edge
  have inside := resident_subset_interval f g left M invariant edge
  have compactB (c) : IsCompact (B c) := by
    have eq : B c = ⋃ k, facet k ∩ B c := by
      ext x
      constructor
      · intro hx
        obtain ⟨k,hk⟩ := cover x
        exact mem_iUnion.mpr ⟨k,hk,hx⟩
      · intro hx
        obtain ⟨k,hk⟩ := mem_iUnion.mp hx
        exact hk.2
    rw [eq]
    exact isCompact_iUnion (fun k => localCompact k c)
  have separateB : Pairwise (fun c d => Disjoint (B c) (B d)) := by
    intro c d ne
    apply Set.disjoint_left.mpr
    rintro x ⟨a,b,ha,_,pa,_⟩ ⟨a',b',ha',_,pa',_⟩
    have eq := unique_endpoint compact separate pa pa'
    exact ne (ha.symm.trans ((congrArg (predecessors edge) eq).trans ha'))
  have endB (x) : ∃ c d, Approaches g x (B c) ∧ Approaches f x (B d) ∧
      (c = d → x ∈ B c) ∧ (c ≠ d → c ⊂ d) := by
    obtain ⟨a,b,p,q,step⟩ := endpoints x
    refine ⟨_,_,approaches_mono g x p (inside a),approaches_mono f x q (inside b),?_,?_⟩
    · intro eq
      exact ⟨a,b,rfl,eq.symm,p,q⟩
    · intro ne
      have e := step (fun h => ne (congrArg (predecessors edge) h))
      apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨fun i hi => mem_predecessors.mpr ((mem_predecessors.mp hi).tail e),ne⟩
  obtain ⟨a,_,p,_,_⟩ := endpoints (Classical.choice ‹Nonempty X›)
  have ha : (M a).Nonempty := by
    by_contra h
    have empty := Set.not_nonempty_iff_eq_empty.mp h
    obtain ⟨_,impossible⟩ := (p ∅ isOpen_empty (by rw [empty])).exists
    exact impossible
  let used := Finset.univ.filter (fun c => (B c).Nonempty)
  have used_iff (c) : c ∈ used ↔ (B c).Nonempty := by simp [used]
  have nonempty : used.Nonempty := ⟨_, (used_iff _).2 (ha.mono (inside a))⟩
  obtain ⟨c,hc,maximal⟩ := used.exists_max_image Finset.card nonempty
  have whole : B c = univ := FiniteEndpointLocalization.whole_core_of_sink f g hf hg left right
    B compactB separateB (interval_invariant f g left right M edge) (· ⊂ ·) endB chain c
    ((used_iff c).1 hc) (fun d hd lt => (maximal d ((used_iff d).2 hd)).not_gt (Finset.card_lt_card lt))
  have label (i) (hi : (M i).Nonempty) : predecessors edge i = c := by
    by_contra ne
    obtain ⟨x,hx⟩ := hi
    exact Set.disjoint_left.mp (separateB ne) (inside i hx) (whole ▸ mem_univ x)
  exact ⟨a,ha,fun j hj => same_component.mp ((label a ha).trans (label j hj).symm)⟩

end Dynamics

/-- Once every orbit approaches a closed resident core in forward time, every
invariant finite measure is carried by the resident cores. In particular the
connecting orbits outside the cores have zero mass. -/
theorem ae_mem_resident_cores [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] (f : X → X) (inv : MeasureTheory.MeasurePreserving f μ μ)
    (M : ι → Set X) (closed : ∀ i, IsClosed (M i))
    (endpoints : ∀ x, ∃ i, Approaches f x (M i)) :
    ∀ᵐ x ∂μ, ∃ i, x ∈ M i := by
  apply inv.conservative.ae_frequently_mem_of_mem_nhds.mono
  intro x recurrent
  obtain ⟨i, tends⟩ := endpoints x
  refine ⟨i, ?_⟩
  by_contra outside
  obtain ⟨U, V, openU, openV, hx, hM, sep⟩ := normal_separation
    (isClosed_singleton (X := X) (x := x)) (closed i) (disjoint_singleton_left.mpr outside)
  have returns := recurrent U (openU.mem_nhds (hx (mem_singleton x)))
  obtain ⟨n, hu, hv⟩ := (returns.and_eventually (tends V openV hM)).exists
  exact Set.disjoint_left.mp sep hu hv

/-- The condensed-growth checker fixes one cycle record and closes its scope
under overlapping records compatible with that root. For a vertex in the root
scope, it suffices to cover edges on paths returning to that vertex. The records
need only agree with the fixed root. -/
theorem mem_envelope_of_mutual_reachability {ρ : Type*}
    (edge : ι → ι → Prop) (scope : ρ → Set ι) (compatible : ρ → ρ → Prop)
    (root : ρ) (E : Set ι) (contains : scope root ⊆ E)
    (closed : ∀ r, compatible root r → (scope r ∩ E).Nonempty → scope r ⊆ E)
    {s t : ι} (hs : s ∈ scope root)
    (records : ∀ a b, Relation.ReflTransGen edge s a → edge a b → Relation.ReflTransGen edge b s →
      ∃ r, compatible root r ∧ a ∈ scope r ∧ b ∈ scope r)
    (forward : Relation.ReflTransGen edge s t)
    (back : Relation.ReflTransGen edge t s) : t ∈ E := by
  induction forward with
  | refl => exact contains hs
  | @tail a b prev last ih =>
    have returnA : Relation.ReflTransGen edge a s :=
      (Relation.ReflTransGen.single last).trans back
    obtain ⟨r, ok, hrA, hrB⟩ := records a b prev last back
    exact closed r ok ⟨a, hrA, ih returnA⟩ hrB

/-- A root record containing any occurring resident support bounds all the
resident mass of every invariant probability, for the same envelope. The
component hypothesis is the conclusion of `resident_supports_in_one_component`.
Record coverage is required only on returning paths through that support. -/
theorem ae_mem_resident_envelope [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Type*}
    (f : X → X) (M : ι → Set X) (closedM : ∀ i, IsClosed (M i))
    (endpoints : ∀ x, ∃ i, Approaches f x (M i)) (edge : ι → ι → Prop)
    (component : ∃ i, (M i).Nonempty ∧ ∀ j, (M j).Nonempty →
      Relation.ReflTransGen edge i j ∧ Relation.ReflTransGen edge j i)
    (scope : ρ → Set ι) (compatible : ρ → ρ → Prop) (root : ρ) (E : Set ι)
    (contains : scope root ⊆ E)
    (closedE : ∀ r, compatible root r → (scope r ∩ E).Nonempty → scope r ⊆ E)
    {s : ι} (hs : s ∈ scope root) (occurs : (M s).Nonempty)
    (records : ∀ a b, Relation.ReflTransGen edge s a → edge a b → Relation.ReflTransGen edge b s →
      ∃ r, compatible root r ∧ a ∈ scope r ∧ b ∈ scope r)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (inv : MeasureTheory.MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∃ i ∈ E, x ∈ M i := by
  obtain ⟨v, _, mutually⟩ := component
  obtain ⟨toRoot, fromRoot⟩ := mutually s occurs
  apply (ae_mem_resident_cores μ f inv M closedM endpoints).mono
  rintro x ⟨i, hi⟩
  obtain ⟨toI, fromI⟩ := mutually i ⟨x, hi⟩
  exact ⟨i, mem_envelope_of_mutual_reachability edge scope compatible root E contains
    closedE hs records (fromRoot.trans toI) (fromI.trans toRoot), hi⟩

#print axioms resident_supports_in_one_component
#print axioms ae_mem_resident_cores
#print axioms mem_envelope_of_mutual_reachability
#print axioms ae_mem_resident_envelope

end Maths.SixSpeciesClassification.CondensedBoundaryLocalization
