import Maths.SixSpeciesClassification.TerminalTrappingCore
import Maths.SixSpeciesClassification.CompactChainTrapping

/-! Extraction of a complete backward branch from an internally chain
transitive compact space. The dynamical space is the invariant limit set
itself, so the extracted point remains in that set. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompactCoreBranches
open CompactChainLimits
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Unless the whole chain-transitive space lies in M, every compact
neighborhood of M contains the entire past of some point outside M.
The inverse map is supplied only on this compact invariant space. -/
theorem exists_backward_branch (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (inverse : LeftInverse g f) (inverse' : RightInverse g f) (M C : Set X)
    (hC : IsCompact C) (hMC : M ⊆ interior C) (hM : f '' M = M)
    (hne : M.Nonempty) (chain : InternallyChainTransitive f univ)
    (outside : ∃ x : X, x ∉ M) :
    ∃ x : X, x ∉ M ∧ ∀ n : ℕ, g^[n] x ∈ C := by
  by_contra! none
  have past : ∀ x, (∀ n : ℕ, g^[n] x ∈ C) → x ∈ M := by
    intro x hx
    by_contra hno
    obtain ⟨n,hn⟩ := none x hno
    exact hn (hx n)
  obtain ⟨K,hK,hMK,hKC,keep,eqM,N,hN,trap⟩ :=
    TerminalTrappingCore.exists_core f g hf hg inverse hC hMC hM past
  have all := CompactChainTrapping.subset_attractor_of_iterate_trapping f hf K M univ
    hK N hN trap (fun _ hx => interior_subset (hMK hx)) hM chain
    (by simpa using hne) (by
      ext x
      constructor
      · intro _; trivial
      · intro _
        exact ⟨g x,mem_univ _,inverse' x⟩)
  obtain ⟨x,hx⟩ := outside
  exact hx (eqM ▸ all (mem_univ x))

end
end Maths.SixSpeciesClassification.CompactCoreBranches
