import Maths.SixSpeciesClassification.CompactTrappingAttractor

/-! Compact invariant subsets of a trapping basin lie in its nested-image
attractor. Pointwise entry is upgraded using a directed open cover. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompactTrappingMaximality
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem invariant_subset (f : X → X) (hf : Continuous f) {K A : Set X}
    (trap : f '' K ⊆ interior K) (compact : IsCompact A)
    (invariant : f '' A = A)
    (enters : ∀ x ∈ A, ∃ n : ℕ, f^[n] x ∈ K) :
    A ⊆ CompactTrappingAttractor.attractor f K := by
  have keep : MapsTo f (interior K) (interior K) :=
    fun _ hx => trap ⟨_,interior_subset hx,rfl⟩
  have mono : Monotone (fun n : ℕ => (f^[n]) ⁻¹' interior K) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change f^[n+1] x ∈ interior K
    rw [iterate_succ_apply']
    exact keep hx
  have cover : A ⊆ ⋃ n : ℕ, (f^[n]) ⁻¹' interior K := by
    intro x hx
    obtain ⟨n,hn⟩ := enters x hx
    apply mem_iUnion.mpr
    refine ⟨n+1,?_⟩
    change f^[n+1] x ∈ interior K
    rw [iterate_succ_apply']
    exact trap ⟨_,hn,rfl⟩
  obtain ⟨n,hn⟩ := compact.elim_directed_cover
    (fun n : ℕ => (f^[n]) ⁻¹' interior K)
    (fun n => isOpen_interior.preimage (hf.iterate n)) cover mono.directed_le
  have image_eq (n : ℕ) : (f^[n]) '' A = A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show f^[n+1] = f ∘ f^[n] from iterate_succ' f n,image_comp,ih,invariant]
  apply CompactTrappingAttractor.maximal f ?_ invariant
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (image_eq n).symm ▸ hx
  exact interior_subset (hn hy)

omit [TopologicalSpace X] in
/-- Arbitrarily remote visits to the trapping core along a backwards
orbit already place its current point in the nested-image attractor. -/
theorem mem_of_arbitrarily_remote (f : X → X) {K : Set X}
    (keep : MapsTo f K K) (x : X)
    (past : ∀ n : ℕ, ∃ m ≥ n, ∃ y ∈ K, f^[m] y = x) :
    x ∈ CompactTrappingAttractor.attractor f K := by
  apply mem_iInter.mpr
  intro n
  obtain ⟨m,hm,y,hy,hx⟩ := past n
  refine ⟨f^[m-n] y,keep.iterate (m-n) hy,?_⟩
  rw [← iterate_add_apply,Nat.add_sub_of_le hm]
  exact hx

end
end Maths.SixSpeciesClassification.CompactTrappingMaximality
