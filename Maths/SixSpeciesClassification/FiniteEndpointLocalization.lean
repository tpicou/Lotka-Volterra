import Maths.SixSpeciesClassification.CompactCoreBranches
import Maths.SixSpeciesClassification.CompactChainInverse

/-! Finite localization after individual orbit endpoints have been proved.
Unlike measure-cover arguments, this theorem explicitly uses actual past
and future endpoints of every point and excludes nonconstant homoclinics.
No acyclic or cyclic graph coverage is assumed to follow from measures. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.FiniteEndpointLocalization
open CompactChainLimits
noncomputable section
variable {X ι : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]

def Approaches (f : X → X) (x : X) (M : Set X) : Prop :=
  ∀ O, IsOpen O → M ⊆ O → ∀ᶠ n : ℕ in atTop, f^[n] x ∈ O

omit [CompactSpace X] in
private theorem nonempty_of_approaches (f : X → X) (x : X) (M : Set X)
    (h : Approaches f x M) : M.Nonempty := by
  by_contra hn
  have he : M = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨n,hn⟩ := (h ∅ isOpen_empty (by rw [he])).exists
  exact hn

theorem outgoing (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (inverse : LeftInverse g f) (inverse' : RightInverse g f)
    (M : ι → Set X) (compact : ∀ i, IsCompact (M i))
    (separate : Pairwise (fun i j => Disjoint (M i) (M j)))
    (invariant : ∀ i, f '' M i = M i) (edge : ι → ι → Prop)
    (endpoints : ∀ x, ∃ a b, Approaches g x (M a) ∧ Approaches f x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b))
    (chain : InternallyChainTransitive f univ)
    (i : ι) (nonempty : (M i).Nonempty) (outside : ∃ x, x ∉ M i) :
    ∃ j, edge i j ∧ i ≠ j ∧ (M j).Nonempty := by
  classical
  let O := ⋂ j : ι, ⋂ (_ : j ≠ i), (M j)ᶜ
  have hO : IsOpen O := isOpen_iInter_of_finite (fun j =>
    isOpen_iInter_of_finite (fun _ => (compact j).isClosed.isOpen_compl))
  have hMiO : M i ⊆ O := by
    intro x hx
    apply mem_iInter.mpr
    intro j
    apply mem_iInter.mpr
    intro hji hxj
    exact Set.disjoint_left.mp (separate (Ne.symm hji)) hx hxj
  obtain ⟨C,hC,hMiC,hCO⟩ := exists_compact_between (compact i) hO hMiO
  obtain ⟨x,hx,past⟩ := CompactCoreBranches.exists_backward_branch f g hf hg inverse inverse'
    (M i) C hC hMiC (invariant i) nonempty chain outside
  obtain ⟨a,b,ha,hb,homoclinic,connection⟩ := endpoints x
  have hai : a = i := by
    by_contra hne
    have hMC : M a ⊆ Cᶜ := by
      intro z hz hzc
      exact mem_iInter.mp (mem_iInter.mp (hCO hzc) a) hne hz
    obtain ⟨n,hn⟩ := (ha Cᶜ hC.isClosed.isOpen_compl hMC).exists
    exact hn (past n)
  subst a
  have hne : i ≠ b := fun h => hx (homoclinic h)
  exact ⟨b,connection hne,hne,nonempty_of_approaches f x (M b) hb⟩

theorem incoming (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (inverse : LeftInverse g f) (inverse' : RightInverse g f)
    (M : ι → Set X) (compact : ∀ i, IsCompact (M i))
    (separate : Pairwise (fun i j => Disjoint (M i) (M j)))
    (invariant : ∀ i, f '' M i = M i) (edge : ι → ι → Prop)
    (endpoints : ∀ x, ∃ a b, Approaches g x (M a) ∧ Approaches f x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b))
    (chain : InternallyChainTransitive f univ)
    (i : ι) (nonempty : (M i).Nonempty) (outside : ∃ x, x ∉ M i) :
    ∃ j, edge j i ∧ i ≠ j ∧ (M j).Nonempty := by
  have invg (i : ι) : g '' M i = M i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (invariant i).symm ▸ hx
      rw [inverse y]
      exact hy
    · intro x hx
      exact ⟨f x,invariant i ▸ mem_image_of_mem f hx,inverse x⟩
  apply outgoing g f hg hf inverse' inverse M compact separate invg
    (fun a b => edge b a) ?_
    (CompactChainInverse.inverse_internal_chain_transitive f g hg inverse univ chain)
    i nonempty outside
  intro x
  obtain ⟨a,b,ha,hb,homoclinic,connection⟩ := endpoints x
  refine ⟨b,a,hb,ha,?_,fun h => connection (Ne.symm h)⟩
  intro h
  subst b
  exact homoclinic rfl

/-- A terminal nonempty core in an acyclic endpoint graph fills the whole
chain-transitive space. The finite actual graph supplies the terminal core. -/
theorem whole_core_of_sink (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (inverse : LeftInverse g f) (inverse' : RightInverse g f)
    (M : ι → Set X) (compact : ∀ i, IsCompact (M i))
    (separate : Pairwise (fun i j => Disjoint (M i) (M j)))
    (invariant : ∀ i, f '' M i = M i) (edge : ι → ι → Prop)
    (endpoints : ∀ x, ∃ a b, Approaches g x (M a) ∧ Approaches f x (M b) ∧
      (a = b → x ∈ M a) ∧ (a ≠ b → edge a b))
    (chain : InternallyChainTransitive f univ)
    (i : ι) (nonempty : (M i).Nonempty)
    (sink : ∀ j, (M j).Nonempty → ¬ edge i j) : M i = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨j,hij,hne,hj⟩ := outgoing f g hf hg inverse inverse' M compact separate
    invariant edge endpoints chain i nonempty ⟨x,hx⟩
  exact sink j hj hij

end
end Maths.SixSpeciesClassification.FiniteEndpointLocalization
