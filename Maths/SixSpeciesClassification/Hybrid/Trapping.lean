import Maths.SixSpeciesClassification.CompactChainTrapping
import Maths.SixSpeciesClassification.CompactPersistence

/-! A trapping region for an iterate separates a forward invariant zero
set from a positive point, even if the chain is for the original map. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Set Function Filter Topology

/-- Appending exact steps at the zero end of the chain lets the chain
length be a multiple of N. No inverse for f is required. -/
theorem chain_avoids_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (hf : Continuous f) (V : X → ℝ) (hV : Continuous V)
    (zero : ∀ x, V x = 0 → V (f x) = 0)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (hm1 : m ≤ 1)
    (loss : ∀ x, m * V x ≤ V (f x))
    (escape : ∀ x, 0 < V x → ∃ n : ℕ, d < V (f^[n] x))
    (K : Set X) (keep : MapsTo f K K)
    (chain : CompactChainLimits.InternallyChainTransitive f K)
    (hit : ∃ z ∈ K, 0 < V z) : ∀ z ∈ K, V z ≠ 0 := by
  obtain ⟨η,hη,N,hN,trap,entry⟩ :=
    CompactPersistence.trapping_iterate_of_weak f V hf hV hd hm hm1 loss escape
  let A := {z | η ≤ V z}
  have compact : IsCompact A := (isClosed_le continuous_const hV).isCompact
  have inside : (f^[N]) '' A ⊆ interior A := by
    have sub : {x | η < V x} ⊆ A := by
      intro x h
      exact (show η < V x from h).le
    refine Set.Subset.trans ?_ (interior_maximal sub (isOpen_lt continuous_const hV))
    rintro _ ⟨x,hx,rfl⟩
    exact trap x hx
  obtain ⟨δ,hδ,track⟩ := CompactChainTrapping.tracking_trapped_blocks f hf A compact N inside
  obtain ⟨x,hx,hpos⟩ := hit
  obtain ⟨j,hj⟩ := entry x hpos
  have start : (f^[N])^[j] x ∈ K := ((keep.iterate N).iterate j) hx
  intro y hy hy0
  obtain ⟨n,_,p,hp0,hpn,_,steps⟩ := chain δ hδ _ start y hy
  let q := fun k : ℕ => if k ≤ n then p k else f^[k-n] y
  have tail (k : ℕ) (hk : n ≤ k) : q k = f^[k-n] y := by
    rcases hk.eq_or_lt with rfl | gt
    · simp [q,hpn]
    · exact ite_eq_right (not_le.mpr gt)
  have jumps (k : ℕ) (_ : k < n*N) : dist (f (q k)) (q (k+1)) < δ := by
    by_cases h : k < n
    · have h1 : k+1 ≤ n := h
      simpa only [q, ite_eq_left h.le, ite_eq_left h1] using steps k h
    · have h' := le_of_not_gt h
      rw [tail k h',tail (k+1) (by omega),show k+1-n = k-n+1 by omega,
          iterate_succ_apply',dist_self]
      exact hδ
  have startA : q 0 ∈ A := by
    rw [show q 0 = (f^[N])^[j] x by simp [q,hp0]]
    exact hj j le_rfl
  have finished : η ≤ V (q (n*N)) := track q n startA jumps
  have vanishes (k : ℕ) : V (f^[k] y) = 0 := by
    induction k with
    | zero => exact hy0
    | succ k ih => rw [iterate_succ_apply']; exact zero _ ih
  rw [tail (n*N) (Nat.le_mul_of_pos_right n hN),vanishes] at finished
  exact hη.not_ge finished

end Maths.SixSpeciesClassification.Hybrid
