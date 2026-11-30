import Maths.SixSpeciesClassification.CompactChainLimits

/-! Transport of internal chains and actual complete-orbit closure invariance. -/
namespace Maths.SixSpeciesClassification.CompactChainImage
open Set Filter Function Topology
noncomputable section

theorem isometric_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → X) (g : Y → Y) (e : X → Y) (he : Isometry e)
    (semiconj : ∀ x, e (f x) = g (e x)) (K : Set X)
    (chain : CompactChainLimits.InternallyChainTransitive f K) :
    CompactChainLimits.InternallyChainTransitive g (e '' K) := by
  intro ε hε x hx y hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  obtain ⟨n,hn,p,hp0,hpn,hpK,hstep⟩ := chain ε hε a ha b hb
  refine ⟨n,hn,e ∘ p,by simp only [comp_apply,hp0],by simp only [comp_apply,hpn],?_,?_⟩
  · intro k hk
    exact ⟨p k,hpK k hk,rfl⟩
  · intro k hk
    simpa only [comp_apply,← semiconj,he.dist_eq] using hstep k hk

theorem complete_orbit_closure_invariant {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X]
    (F : ℝ → X → X) (hspace : ∀ t ≥ 0, Continuous (F t))
    (p : ℝ → X) (complete : ∀ t s, 0 ≤ s → F s (p t) = p (t+s))
    (t : ℝ) (ht : 0 ≤ t) : F t '' closure (range p) = closure (range p) := by
  have keep : MapsTo (F t) (range p) (range p) := by
    rintro _ ⟨s,rfl⟩
    exact ⟨s+t,(complete s t ht).symm⟩
  apply Subset.antisymm
  · exact (keep.closure (hspace t ht)).image_subset
  · apply closure_minimal
    · rintro _ ⟨s,rfl⟩
      refine ⟨p (s-t),subset_closure (mem_range_self _),?_⟩
      simpa only [sub_add_cancel] using complete (s-t) t ht
    · exact (isClosed_closure.isCompact.image (hspace t ht)).isClosed

end
end Maths.SixSpeciesClassification.CompactChainImage
