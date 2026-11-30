import Maths.SixSpeciesClassification.CompactChainLimits

/-! Internal chain transitivity reverses under a continuous left inverse.
Every link of the original finite chain is retained in reverse order. -/
namespace Maths.SixSpeciesClassification.CompactChainInverse
open Set Filter Function Topology
open CompactChainLimits
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem inverse_internal_chain_transitive (f g : X → X) (hg : Continuous g)
    (inverse : LeftInverse g f) (Q : Set X) (hQ : InternallyChainTransitive f Q) :
    InternallyChainTransitive g Q := by
  intro ε hε x hx y hy
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) ε hε
  obtain ⟨n,hn,p,hp0,hpn,hpQ,hpstep⟩ := hQ δ hδ y hy x hx
  let q : ℕ → X := fun k => p (n-k)
  refine ⟨n,hn,q,by simpa [q] using hpn,by simpa [q] using hp0,?_,?_⟩
  · intro k hk
    exact hpQ (n-k) (Nat.sub_le n k)
  · intro k hk
    have hj : n-(k+1) < n := by omega
    have heq : (n-(k+1))+1 = n-k := by omega
    have hstep := hpstep (n-(k+1)) hj
    have hdist : dist (p (n-k)) (f (p (n-(k+1)))) < δ := by
      simpa only [heq,dist_comm] using hstep
    have h := huniform hdist
    rw [inverse (p (n-(k+1)))] at h
    exact h

end
end Maths.SixSpeciesClassification.CompactChainInverse
