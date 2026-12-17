import Maths.SixSpeciesClassification.CondensedBoundaryLocalization

/-! Compactness of connecting intervals on an acyclic coordinate facet.
The first-exit argument keeps all extracted connections in the closure of
the specified family of orbits. -/

namespace Maths.SixSpeciesClassification.FacetIntervalCompactness

open Set Filter Function Topology
open FiniteEndpointLocalization (Approaches)
open CondensedBoundaryLocalization (predecessors interval)

variable {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]

/-- A core accumulated by trajectories which end at other cores has an
outgoing connection in the closure of those trajectories. -/
theorem outgoing_of_accumulation (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (left : LeftInverse g f) (M : ι → Set X) (compact : ∀ i, IsCompact (M i))
    (separate : Pairwise (fun i j => Disjoint (M i) (M j)))
    (invariant : ∀ i, MapsTo f (M i) (M i)) (edge : ι → ι → Prop)
    (S : Set X) (keep : MapsTo f S S)
    (ends : ∀ x ∈ closure S, ∃ a b, Approaches g x (M a) ∧ Approaches f x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b))
    (i : ι) (meet : (M i ∩ closure S).Nonempty)
    (away : ∀ x ∈ S, ∃ b ≠ i, Approaches f x (M b)) :
    ∃ j ≠ i, edge i j ∧ (M j ∩ closure S).Nonempty := by
  classical
  let O := ⋂ j : ι, ⋂ (_ : j ≠ i), (M j)ᶜ
  have openO : IsOpen O := isOpen_iInter_of_finite (fun j =>
    isOpen_iInter_of_finite (fun _ => (compact j).isClosed.isOpen_compl))
  have inside : M i ⊆ O := by
    intro x hx
    exact mem_iInter.mpr (fun j => mem_iInter.mpr (fun ne =>
      Set.disjoint_left.mp (separate ne.symm) hx))
  obtain ⟨C, hC, near, sub⟩ := exists_compact_between (compact i) openO inside
  have other (j : ι) (hj : j ≠ i) : M j ⊆ Cᶜ := by
    intro x hx hxc
    exact mem_iInter.mp (mem_iInter.mp (sub hxc) j) hj hx
  let D (n : ℕ) := closure S ∩ (f ⁻¹' interior C)ᶜ ∩
    {x : X | ∀ k ≤ n, g^[k] x ∈ C}
  have closedD (n : ℕ) : IsClosed (D n) := by
    apply (isClosed_closure.inter (isOpen_interior.preimage hf).isClosed_compl).inter
    convert isClosed_iInter (fun k : ℕ => isClosed_iInter (fun _ : k ≤ n =>
      hC.isClosed.preimage (hg.iterate k))) using 1
    ext; simp
  have nonempty (n : ℕ) : (D n).Nonempty := by
    let V := ⋂ j : Fin (n+1), (f^[j.val]) ⁻¹' interior C
    obtain ⟨z, hz, hzS⟩ := meet
    have openV : IsOpen V := isOpen_iInter_of_finite (fun j => isOpen_interior.preimage (hf.iterate j.val))
    have hzV : z ∈ V := mem_iInter.mpr (fun j => near ((invariant i).iterate j.val hz))
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff.mp hzS V openV hzV
    obtain ⟨b, diff, towards⟩ := away y hy
    obtain ⟨k, hk⟩ := (towards Cᶜ hC.isClosed.isOpen_compl (other b diff)).exists
    have escapes : ∃ k : ℕ, f^[k] y ∉ interior C := ⟨k,fun h => hk (interior_subset h)⟩
    let m := Nat.find escapes
    have leaves : f^[m] y ∉ interior C := Nat.find_spec escapes
    have early (j : ℕ) (hj : j < m) : f^[j] y ∈ interior C := by
      by_contra no
      exact (Nat.find_min escapes hj) no
    have hn : n < m := by
      by_contra! le
      exact leaves (mem_iInter.mp hyV (⟨m,by omega⟩ : Fin (n+1)))
    let w := f^[m-1] y
    refine ⟨w, ⟨subset_closure (keep.iterate (m-1) hy), ?_⟩, ?_⟩
    · change f w ∉ interior C
      simpa only [w, ← iterate_succ_apply', show (m-1).succ = m by omega] using leaves
    · intro k hk
      have eq : m-1 = k + (m-1-k) := by omega
      have undo : g^[k] w = f^[m-1-k] y := by
        dsimp only [w]
        conv_lhs => rw [eq,iterate_add_apply]
        exact left.iterate k _
      rw [undo]
      exact interior_subset (early _ (by omega))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
    (fun n x hx => ⟨hx.1, fun k hk => hx.2 k (hk.trans (Nat.le_succ n))⟩)
    nonempty ((closedD 0).isCompact) closedD
  have xS := (mem_iInter.mp hx 0).1.1
  obtain ⟨a,b,p,q,same,step⟩ := ends x xS
  have eq : a = i := by
    by_contra ne
    obtain ⟨k,hk⟩ := (p Cᶜ hC.isClosed.isOpen_compl (other a ne)).exists
    exact hk ((mem_iInter.mp hx k).2 k le_rfl)
  subst a
  have ne : i ≠ b := fun h => (mem_iInter.mp hx 0).1.2 (near (invariant i (same h)))
  refine ⟨b,ne.symm,step ne,?_⟩
  by_contra no
  have outside : M b ⊆ (closure S)ᶜ := fun y hy hS => no ⟨y,hy,hS⟩
  obtain ⟨k,hk⟩ := (q _ isClosed_closure.isOpen_compl outside).exists
  exact hk ((keep.closure hf).iterate k xS)

private theorem reaches_label {α : Type*} [LinearOrder α] (rank : ι → α)
    (met want : ι → Prop) (edge : ι → ι → Prop)
    (next : ∀ i, met i → ¬ want i → ∃ j, edge i j ∧ met j ∧ rank i < rank j) :
    ∀ i, met i → ∃ j, want j ∧ Relation.ReflTransGen edge i j := by
  classical
  intro a ha
  by_contra fail
  let bad := Finset.univ.filter (fun i => met i ∧ ¬ ∃ j, want j ∧ Relation.ReflTransGen edge i j)
  have mem (i) : i ∈ bad ↔ met i ∧ ¬ ∃ j, want j ∧ Relation.ReflTransGen edge i j := by simp [bad]
  obtain ⟨i,hi,maximal⟩ := bad.exists_max_image rank ⟨a,(mem a).2 ⟨ha,fail⟩⟩
  obtain ⟨hit,blocked⟩ := (mem i).1 hi
  obtain ⟨j,edgeIJ,hj,up⟩ := next i hit (fun h => blocked ⟨i,h,.refl⟩)
  apply (maximal j ((mem j).2 ⟨hj,?_⟩)).not_gt up
  rintro ⟨k,hk,path⟩
  exact blocked ⟨k,hk,path.head edgeIJ⟩

omit [CompactSpace X] in
private theorem approaches_meets_closure (f : X → X) (hf : Continuous f) (S : Set X)
    (keep : MapsTo f S S) {x : X} (hx : x ∈ closure S) {M : Set X} (towards : Approaches f x M) :
    (M ∩ closure S).Nonempty := by
  by_contra no
  have outside : M ⊆ (closure S)ᶜ := fun y hy hS => no ⟨y,hy,hS⟩
  obtain ⟨k,hk⟩ := (towards _ isClosed_closure.isOpen_compl outside).exists
  exact hk ((keep.closure hf).iterate k hx)

/-- A component of the whole boundary graph cuts out a compact connecting
interval on a closed invariant facet. Only edges within the facet have to
respect its ranking. Other paths between two facet vertices may leave it. -/
theorem compact_interval_on_facet (e : X ≃ₜ X) (M : ι → Set X)
    (compact : ∀ i, IsCompact (M i)) (separate : Pairwise (fun i j => Disjoint (M i) (M j)))
    (invariant : ∀ i, e '' M i = M i) (edge : ι → ι → Prop) (F : Set X) (closedF : IsClosed F)
    (forwardF : MapsTo e F F) (backwardF : MapsTo e.symm F F)
    (ends : ∀ x ∈ F, ∃ a b, Approaches e.symm x (M a) ∧ Approaches e x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b))
    (rank : ι → ℕ) (ordered : ∀ i j, (M i ∩ F).Nonempty → (M j ∩ F).Nonempty →
      edge i j → rank i < rank j) (c : Finset ι) :
    IsCompact (F ∩ interval e e.symm M edge c) := by
  classical
  let S := F ∩ interval e e.symm M edge c
  let met := fun i => (M i ∩ closure S).Nonempty
  let want := fun i => predecessors edge i = c
  have inF : closure S ⊆ F := closure_minimal inter_subset_left closedF
  have eqI := CondensedBoundaryLocalization.interval_invariant (e : X → X) e.symm
    e.symm_apply_apply e.apply_symm_apply M edge c
  have keep : MapsTo e S S := fun x hx => ⟨forwardF hx.1,eqI ▸ mem_image_of_mem e hx.2⟩
  have back : MapsTo e.symm S S := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := (show x ∈ e '' interval e e.symm M edge c by rw [eqI]; exact hx.2)
    exact ⟨backwardF hx.1,by simpa only [← eq,e.symm_apply_apply] using hy⟩
  have fM (i) : MapsTo e (M i) (M i) := fun _ hx => invariant i ▸ mem_image_of_mem e hx
  have gM (i) : MapsTo e.symm (M i) (M i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (show x ∈ e '' M i by rwa [invariant])
    simpa using hy
  have facetHit (i) (hi : met i) : (M i ∩ F).Nonempty := hi.mono (inter_subset_inter_right _ inF)
  have out := reaches_label rank met want edge (by
    intro i hi no
    obtain ⟨j,_,step,hj⟩ := outgoing_of_accumulation e e.symm e.continuous e.symm.continuous
      e.symm_apply_apply M compact separate fM edge S keep (fun x hx => ends x (inF hx)) i hi (by
        rintro x ⟨_,a,b,_,hb,_,q⟩
        exact ⟨b,fun eq => no (eq ▸ hb),q⟩)
    exact ⟨j,step,hj,ordered i j (facetHit i hi) (facetHit j hj) step⟩)
  have inc := reaches_label (fun i => OrderDual.toDual (rank i)) met want (fun i j => edge j i) (by
    intro i hi no
    obtain ⟨j,_,step,hj⟩ := outgoing_of_accumulation e.symm e e.symm.continuous e.continuous
      e.apply_symm_apply M compact separate gM (fun i j => edge j i) S back (by
        intro x hx
        obtain ⟨a,b,p,q,same,step⟩ := ends x (inF hx)
        exact ⟨b,a,q,p,by rintro rfl; exact same rfl,fun ne => step ne.symm⟩) i hi (by
        rintro x ⟨_,a,b,ha,_,p,_⟩
        exact ⟨a,fun eq => no (eq ▸ ha),p⟩)
    exact ⟨j,step,hj,ordered j i (facetHit j hj) (facetHit i hi) step⟩)
  have label (i) (hi : met i) : want i := by
    obtain ⟨j,hj,ij⟩ := out i hi
    obtain ⟨k,hk,ik⟩ := inc i hi
    have ki : Relation.ReflTransGen edge k i := by
      clear hk
      induction ik with
      | refl => exact .refl
      | tail _ h ih => exact ih.head h
    have jk := (CondensedBoundaryLocalization.same_component.mp (hj.trans hk.symm)).1
    exact (CondensedBoundaryLocalization.same_component.mpr ⟨ij.trans jk,ki⟩).trans hk
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨a,b,p,q,_,_⟩ := ends x (inF hx)
  exact ⟨inF hx,a,b,label a (approaches_meets_closure _ e.symm.continuous S back hx p),
    label b (approaches_meets_closure _ e.continuous S keep hx q),p,q⟩

end Maths.SixSpeciesClassification.FacetIntervalCompactness
