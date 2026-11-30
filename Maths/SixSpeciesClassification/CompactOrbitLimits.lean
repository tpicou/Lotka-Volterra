import Maths.SixSpeciesClassification.CompactChainHyperspace

/-! Full sampled invariance and boundary bounds for actual orbit limits. -/
namespace Maths.SixSpeciesClassification.CompactOrbitLimits
open Set Filter Function Topology TopologicalSpace
open CompactChainLimits CompactChainHyperspace
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

def omega (f : X → X) (z : X) : NonemptyCompacts X :=
  ⟨⟨omegaLimit atTop (fun n : ℕ => f^[n]) {z},
    (isClosed_omegaLimit atTop (fun n : ℕ => f^[n]) {z}).isCompact⟩,
    nonempty_omegaLimit atTop (fun n : ℕ => f^[n]) {z} (singleton_nonempty z)⟩

theorem omega_image_eq (f : X → X) (hf : Continuous f) (z : X) :
    f '' (omega f z : Set X) = (omega f z : Set X) := by
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    have hcluster := (mem_omegaLimit_singleton_iff_mapClusterPt
      atTop (fun n : ℕ => f^[n]) z y).mp hy
    apply (mem_omegaLimit_singleton_iff_mapClusterPt
      atTop (fun n : ℕ => f^[n]) z (f y)).mpr
    apply MapClusterPt.of_comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,iterate_succ_apply'] using hcluster.continuousAt_comp hf.continuousAt
  · intro y hy
    have hcluster := (mem_omegaLimit_singleton_iff_mapClusterPt
      atTop (fun n : ℕ => f^[n]) z y).mp hy
    obtain ⟨φ,hφ,harrival⟩ := hcluster.tendsto_subseq
    obtain ⟨x,ψ,hψ,hpre⟩ := CompactSpace.tendsto_subseq (fun n => (f^[φ n-1]) z)
    have hindices : Tendsto (fun n => φ (ψ n)-1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro N
      filter_upwards [((hφ.tendsto_atTop.comp hψ.tendsto_atTop).eventually
        (eventually_ge_atTop (N+1)))] with n hn
      change N+1 ≤ φ (ψ n) at hn
      omega
    have hx : x ∈ (omega f z : Set X) := by
      apply (mem_omegaLimit_singleton_iff_mapClusterPt
        atTop (fun n : ℕ => f^[n]) z x).mpr
      exact MapClusterPt.of_comp hindices hpre.mapClusterPt
    refine ⟨x,hx,?_⟩
    apply tendsto_nhds_unique (hf.continuousAt.tendsto.comp hpre)
    apply Tendsto.congr' _ (harrival.comp hψ.tendsto_atTop)
    filter_upwards [((hφ.tendsto_atTop.comp hψ.tendsto_atTop).eventually
      (eventually_ge_atTop 1))] with n hn
    change 1 ≤ φ (ψ n) at hn
    change (f^[φ (ψ n)]) z = f ((f^[φ (ψ n)-1]) z)
    rw [← iterate_succ_apply' f (φ (ψ n)-1) z,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]

theorem omega_sublevel (f : X → X) (z : X) (V : X → ℝ)
    (hV : Continuous V) (ε : ℝ) (near : ∀ n, V ((f^[n]) z) ≤ ε) :
    (omega f z : Set X) ⊆ {x | V x ≤ ε} := by
  intro x hx
  exact (isClosed_le hV continuous_const).mem_of_mapClusterPt
    ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ => f^[n]) z x).mp hx)
    (Eventually.of_forall near)

/-- Shrinking sublevel orbits produce a compact invariant internally chain-
transitive boundary set, by taking limits of their actual omega-limit sets. -/
theorem exists_boundary_limit_of_orbits (f : X → X) (hf : Continuous f)
    (V : X → ℝ) (hV : Continuous V) (nonneg : ∀ x, 0 ≤ V x)
    (z : ℕ → X) (ε : ℕ → ℝ) (small : Tendsto ε atTop (𝓝 0))
    (near : ∀ n k, V ((f^[k]) (z n)) ≤ ε n) :
    ∃ K : NonemptyCompacts X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => omega f (z (φ n))) atTop (𝓝 K) ∧
      InternallyChainTransitive f (K : Set X) ∧
      f '' (K : Set X) = (K : Set X) ∧ (K : Set X) ⊆ {x | V x = 0} := by
  exact exists_boundary_chain_limit f hf V hV nonneg (fun n => omega f (z n)) ε
    (fun n => omega_internal_chain_transitive f hf (z n))
    (fun n => omega_image_eq f hf (z n)) small
    (fun n => omega_sublevel f (z n) V hV (ε n) (near n))

end
end Maths.SixSpeciesClassification.CompactOrbitLimits
