import Maths.SixSpeciesClassification.CompactChainLimits
import Maths.SixSpeciesClassification.CompactTrappingAttractor
import Mathlib.Topology.MetricSpace.Thickening

/-! Finite approximate-orbit tracking for an eventually strict trapping
region. Internal chain transitivity is used only for the original map. -/
namespace Maths.SixSpeciesClassification.CompactChainTrapping
open Set Filter Function Topology
open CompactChainLimits
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem finite_tracking (f : X → X) (hf : Continuous f) (N : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ p : ℕ → X,
      (∀ k < N, dist (f (p k)) (p (k+1)) < δ) →
      dist (f^[N] (p 0)) (p N) < ε := by
  induction N generalizing ε with
  | zero =>
    exact ⟨1,zero_lt_one,fun p _ => by simpa using hε⟩
  | succ N ih =>
    obtain ⟨θ,hθ,huniform⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by linarith)
    obtain ⟨δ,hδ,track⟩ := ih θ hθ
    refine ⟨min δ (ε/2),lt_min hδ (by linarith),fun p hp => ?_⟩
    have hclose := track p (fun k hk =>
      (hp k (Nat.lt_succ_of_lt hk)).trans_le (min_le_left _ _))
    have hfirst := huniform hclose
    have hlast := (hp N (Nat.lt_succ_self N)).trans_le (min_le_right δ (ε/2))
    rw [iterate_succ_apply']
    have htri := dist_triangle (f (f^[N] (p 0))) (f (p N)) (p (N+1))
    linarith

theorem tracking_trapped_blocks (f : X → X) (hf : Continuous f)
    (A : Set X) (hA : IsCompact A) (N : ℕ)
    (trap : (f^[N]) '' A ⊆ interior A) :
    ∃ δ > 0, ∀ p : ℕ → X, ∀ m : ℕ, p 0 ∈ A →
      (∀ k < m*N, dist (f (p k)) (p (k+1)) < δ) → p (m*N) ∈ A := by
  obtain ⟨ε,hε,hnear⟩ := (hA.image (hf.iterate N)).exists_thickening_subset_open
    isOpen_interior trap
  obtain ⟨δ,hδ,track⟩ := finite_tracking f hf N ε hε
  refine ⟨δ,hδ,fun p m hstart hsteps => ?_⟩
  have blocks : ∀ j ≤ m, p (j*N) ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa using hstart
    | succ j ih =>
      intro hj
      have hbase := ih (Nat.le_trans (Nat.le_succ j) hj)
      have hclose := track (fun k => p (j*N+k)) (by
        intro k hk
        have hind : j*N+k < m*N := by
          have hle : (j+1)*N ≤ m*N := Nat.mul_le_mul_right N hj
          simp only [Nat.add_mul,one_mul] at hle
          omega
        simpa only [Nat.add_assoc] using hsteps (j*N+k) hind)
      apply interior_subset (hnear ?_)
      apply Metric.mem_thickening_iff.mpr
      refine ⟨f^[N] (p (j*N)),⟨p (j*N),hbase,rfl⟩,?_⟩
      simpa only [Nat.add_zero,Nat.add_mul,one_mul,dist_comm] using hclose
  exact blocks m le_rfl

/-- An internally chain-transitive set meeting a fully invariant subset of
an iterate-trapping region lies in that region. The true prefix used below
is not asserted to lie in Q; block tracking needs no such assertion. -/
theorem subset_of_iterate_trapping (f : X → X) (hf : Continuous f)
    (A M Q : Set X) (hA : IsCompact A) (N : ℕ) (hN : 0 < N)
    (trap : (f^[N]) '' A ⊆ interior A) (hMA : M ⊆ A)
    (invariantM : f '' M = M) (hQ : InternallyChainTransitive f Q)
    (meet : (Q ∩ M).Nonempty) : Q ⊆ A := by
  have iterates (k : ℕ) : (f^[k]) '' M = M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show f^[k+1] = f ∘ f^[k] from iterate_succ' f k,image_comp,ih,invariantM]
  obtain ⟨δ,hδ,blocks⟩ := tracking_trapped_blocks f hf A hA N trap
  obtain ⟨x,hxQ,hxM⟩ := meet
  intro y hy
  obtain ⟨n,hn,p,hp0,hpn,hpK,hpstep⟩ := hQ δ hδ x hxQ y hy
  let a := N - n % N
  let m := n / N + 1
  have total : m*N = a+n := by
    dsimp [m,a]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n/N) N]
    have hdiv := Nat.mod_add_div n N
    have hrem := Nat.mod_lt n hN
    omega
  have hpre : x ∈ (f^[a]) '' M := by rwa [iterates]
  obtain ⟨u,hu,hux⟩ := hpre
  let w : ℕ → X := fun k => if k ≤ a then f^[k] u else p (k-a)
  have wzero : w 0 = u := by simp [w]
  have wlast : w (m*N) = y := by
    rw [total]
    simp [w,show ¬a+n ≤ a by omega,hpn]
  have steps (k : ℕ) (hk : k < m*N) : dist (f (w k)) (w (k+1)) < δ := by
    by_cases hka : k < a
    · have hk1 : k+1 ≤ a := by omega
      simp only [w,ite_eq_left hka.le,ite_eq_left hk1,iterate_succ_apply',dist_self]
      exact hδ
    · by_cases heq : k = a
      · subst k
        have ha1 : ¬a+1 ≤ a := by omega
        have hh := hpstep 0 hn
        simpa only [w,ite_eq_left le_rfl,ite_eq_right ha1,hux,Nat.add_sub_cancel_left,
          Nat.zero_add,hp0] using hh
      · have hk0 : ¬k ≤ a := by omega
        have hk1 : ¬k+1 ≤ a := by omega
        have hkn : k-a < n := by rw [total] at hk; omega
        have hsub : k+1-a = (k-a)+1 := by omega
        simpa only [w,ite_eq_right hk0,ite_eq_right hk1,hsub] using hpstep (k-a) hkn
  have hend := blocks w m (by rw [wzero]; exact hMA hu) steps
  rwa [wlast] at hend

theorem subset_attractor_of_iterate_trapping (f : X → X) (hf : Continuous f)
    (A M Q : Set X) (hA : IsCompact A) (N : ℕ) (hN : 0 < N)
    (trap : (f^[N]) '' A ⊆ interior A) (hMA : M ⊆ A)
    (invariantM : f '' M = M) (hQ : InternallyChainTransitive f Q)
    (meet : (Q ∩ M).Nonempty) (invariantQ : f '' Q = Q) :
    Q ⊆ CompactTrappingAttractor.attractor f A :=
  CompactTrappingAttractor.maximal f
    (subset_of_iterate_trapping f hf A M Q hA N hN trap hMA invariantM hQ meet) invariantQ

/-- For a one-step strict trapping region, meeting the region itself is
enough; no invariant subset M is needed. -/
theorem subset_of_strict_trapping (f : X → X) (hf : Continuous f)
    (A Q : Set X) (hA : IsCompact A) (trap : f '' A ⊆ interior A)
    (hQ : InternallyChainTransitive f Q) (meet : (Q ∩ A).Nonempty) : Q ⊆ A := by
  obtain ⟨δ,hδ,blocks⟩ := tracking_trapped_blocks f hf A hA 1 (by simpa using trap)
  obtain ⟨x,hxQ,hxA⟩ := meet
  intro y hy
  obtain ⟨n,hn,p,hp0,hpn,hpK,hpstep⟩ := hQ δ hδ x hxQ y hy
  have hend := blocks p n (hp0 ▸ hxA) (by simpa only [mul_one] using hpstep)
  simpa only [mul_one,hpn] using hend

theorem subset_attractor_of_strict_trapping (f : X → X) (hf : Continuous f)
    (A Q : Set X) (hA : IsCompact A) (trap : f '' A ⊆ interior A)
    (hQ : InternallyChainTransitive f Q) (meet : (Q ∩ A).Nonempty)
    (invariantQ : f '' Q = Q) : Q ⊆ CompactTrappingAttractor.attractor f A :=
  CompactTrappingAttractor.maximal f
    (subset_of_strict_trapping f hf A Q hA trap hQ meet) invariantQ

end
end Maths.SixSpeciesClassification.CompactChainTrapping
