import Maths.SixSpeciesClassification.BoundaryRepulsion

/-! Past visits to the basin of a forward trapping set force membership
in its nested-image attractor. A global inverse map is optional. -/
open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.BackwardEntry
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- The basic statement requires only exact cancellation along the supplied
backward sequence. No compactness, closedness, or ambient inverse is needed. -/
theorem mem_of_backward_entry (f : X → X) (hf : Continuous f) {C : Set X}
    (keep : MapsTo f C C) (x y : X) (back : ℕ → X)
    (cancel : ∀ n, f^[n] (back n) = x)
    (ψ : ℕ → ℕ) (unbounded : Tendsto ψ atTop atTop)
    (returns : Tendsto (fun n => back (ψ n)) atTop (𝓝 y))
    (k : ℕ) (entry : f^[k] y ∈ interior C) :
    x ∈ ⋂ n : ℕ, (f^[n]) '' C := by
  have enters : ∀ᶠ n : ℕ in atTop, f^[k] (back (ψ n)) ∈ C :=
    ((hf.iterate k).continuousAt.tendsto.comp returns).eventually
      (mem_of_superset (isOpen_interior.mem_nhds entry) interior_subset)
  apply mem_iInter.mpr
  intro N
  obtain ⟨n,hn,he⟩ := ((unbounded.eventually (eventually_ge_atTop (k+N))).and enters).exists
  let z := f^[k] (back (ψ n))
  refine ⟨f^[ψ n-k-N] z,keep.iterate (ψ n-k-N) he,?_⟩
  dsimp [z]
  rw [← iterate_add_apply,← iterate_add_apply]
  have count : N+(ψ n-k-N)+k = ψ n := by omega
  rw [count]
  exact cancel (ψ n)

/-- The familiar inverse-map version is a corollary. Only a left inverse
identity `f (g z) = z` is required; continuity of the inverse is unnecessary. -/
theorem mem_of_inverse_return (f g : X → X) (hf : Continuous f)
    (inverse : Function.LeftInverse f g) {C : Set X} (keep : MapsTo f C C)
    (x y : X) (ψ : ℕ → ℕ) (unbounded : Tendsto ψ atTop atTop)
    (returns : Tendsto (fun n => g^[ψ n] x) atTop (𝓝 y))
    (k : ℕ) (entry : f^[k] y ∈ interior C) :
    x ∈ ⋂ n : ℕ, (f^[n]) '' C :=
  mem_of_backward_entry f hf keep x y (fun n => g^[n] x)
    (fun n => inverse.iterate n x) ψ unbounded returns k entry

end
end Maths.SixSpeciesClassification.BackwardEntry
