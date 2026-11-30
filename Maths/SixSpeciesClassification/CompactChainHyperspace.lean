import Maths.SixSpeciesClassification.CompactChainLimits
import Mathlib.Topology.MetricSpace.Closeds

/-! Compact limits of actual internally chain-transitive sets. All convergence
and boundary localization conclusions are proved, not supplied as certificates. -/
namespace Maths.SixSpeciesClassification.CompactChainHyperspace
open Set Filter Function Topology TopologicalSpace
open CompactChainLimits
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem internal_chain_transitive_of_tendsto (f : X → X) (hf : Continuous f)
    (A : ℕ → NonemptyCompacts X) (K : NonemptyCompacts X)
    (hA : ∀ n, InternallyChainTransitive f (A n : Set X))
    (hlim : Tendsto A atTop (𝓝 K)) :
    InternallyChainTransitive f (K : Set X) := by
  apply internal_chain_transitive_of_approximation f hf
  intro δ hδ
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp hlim) δ hδ).exists
  refine ⟨(A n : Set X),hA n,?_,?_⟩
  · intro x hx
    exact Metric.exists_dist_lt_of_hausdorffDist_lt hx
      (by simpa only [NonemptyCompacts.dist_eq,Metric.hausdorffDist_comm] using hn)
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty (A n).nonempty
        K.isCompact.isBounded (A n).isCompact.isBounded)
  · intro a ha
    obtain ⟨x,hx,hax⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha hn
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (A n).nonempty K.nonempty
        (A n).isCompact.isBounded K.isCompact.isBounded)
    exact ⟨x,hx,by simpa only [dist_comm] using hax⟩

omit [CompactSpace X] in
theorem image_eq_of_tendsto (f : X → X) (hf : Continuous f)
    (A : ℕ → NonemptyCompacts X) (K : NonemptyCompacts X)
    (hinv : ∀ n, f '' (A n : Set X) = (A n : Set X))
    (hlim : Tendsto A atTop (𝓝 K)) : f '' (K : Set X) = (K : Set X) := by
  have heq (n : ℕ) : (A n).map f hf = A n := NonemptyCompacts.ext (hinv n)
  have himage := hf.nonemptyCompacts_map.continuousAt.tendsto.comp hlim
  have hsame : Tendsto (fun n => (A n).map f hf) atTop (𝓝 K) := by
    simpa only [heq] using hlim
  have h := tendsto_nhds_unique himage hsame
  exact congrArg (fun L : NonemptyCompacts X => (L : Set X)) h

omit [CompactSpace X] in
theorem subset_zero_of_tendsto (V : X → ℝ) (hV : Continuous V)
    (nonneg : ∀ x, 0 ≤ V x) (A : ℕ → NonemptyCompacts X)
    (K : NonemptyCompacts X) (ε : ℕ → ℝ)
    (small : Tendsto ε atTop (𝓝 0))
    (near : ∀ n x, x ∈ (A n : Set X) → V x ≤ ε n)
    (hlim : Tendsto A atTop (𝓝 K)) : (K : Set X) ⊆ {x | V x = 0} := by
  intro x hx
  apply le_antisymm _ (nonneg x)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have eventual : ∀ᶠ n in atTop, (A n : Set X) ⊆ {y | V y ≤ δ} := by
    filter_upwards [small.eventually (gt_mem_nhds hδ)] with n hn
    exact fun y hy => (near n y hy).trans hn.le
  have hclosed := NonemptyCompacts.isClosed_subsets_of_isClosed
    (isClosed_le hV continuous_const : IsClosed {y : X | V y ≤ δ})
  have hmem := hclosed.mem_of_tendsto hlim eventual
  simpa using hmem hx

/-- A convergent subsequence of shrinking boundary chain sets retains actual
invariance and internal chain transitivity, and lies entirely on the boundary. -/
theorem exists_boundary_chain_limit (f : X → X) (hf : Continuous f)
    (V : X → ℝ) (hV : Continuous V) (nonneg : ∀ x, 0 ≤ V x)
    (A : ℕ → NonemptyCompacts X) (ε : ℕ → ℝ)
    (hA : ∀ n, InternallyChainTransitive f (A n : Set X))
    (hinv : ∀ n, f '' (A n : Set X) = (A n : Set X))
    (small : Tendsto ε atTop (𝓝 0))
    (near : ∀ n x, x ∈ (A n : Set X) → V x ≤ ε n) :
    ∃ K : NonemptyCompacts X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (A ∘ φ) atTop (𝓝 K) ∧
      InternallyChainTransitive f (K : Set X) ∧
      f '' (K : Set X) = (K : Set X) ∧ (K : Set X) ⊆ {x | V x = 0} := by
  obtain ⟨K,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq A
  refine ⟨K,φ,hφ,hlim,?_,?_,?_⟩
  · exact internal_chain_transitive_of_tendsto f hf (A ∘ φ) K (fun n => hA (φ n)) hlim
  · exact image_eq_of_tendsto f hf (A ∘ φ) K (fun n => hinv (φ n)) hlim
  · exact subset_zero_of_tendsto V hV nonneg (A ∘ φ) K (ε ∘ φ)
      (small.comp hφ.tendsto_atTop) (fun n x hx => near (φ n) x hx) hlim

end
end Maths.SixSpeciesClassification.CompactChainHyperspace
