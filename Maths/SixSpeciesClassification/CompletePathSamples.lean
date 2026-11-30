import Maths.SixSpeciesClassification.CompactBoxInjective

/-! Integer samples of an actual complete path agree with the restricted
homeomorphism and its inverse. Ambient negative-time maps are not assumed. -/

open Set Function

namespace Maths.SixSpeciesClassification.CompletePathSamples
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem forward_samples (f : X → X) (K : Set X) (e : K ≃ₜ K)
    (represents : ∀ z : K, (e z).val = f z.val)
    (path : ℝ → X) (step : ∀ t, f (path t) = path (t+1))
    (x : K) (initial : path 0 = x.val) (n : ℕ) :
    path (n : ℝ) = (e^[n] x).val := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,← step,ih,iterate_succ_apply',represents]

theorem backward_samples (f : X → X) (injective : Injective f)
    (K : Set X) (e : K ≃ₜ K)
    (represents : ∀ z : K, (e z).val = f z.val)
    (path : ℝ → X) (step : ∀ t, f (path t) = path (t+1))
    (x : K) (initial : path 0 = x.val) (n : ℕ) :
    path (-(n : ℝ)) = (e.symm^[n] x).val := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    apply injective
    rw [step,show -((n+1:ℕ):ℝ)+1 = -(n:ℝ) by push_cast; ring,ih]
    rw [iterate_succ_apply',← represents,e.apply_symm_apply]

theorem integer_samples_mem (f : X → X) (injective : Injective f)
    (K : Set X) (e : K ≃ₜ K)
    (represents : ∀ z : K, (e z).val = f z.val)
    (path : ℝ → X) (step : ∀ t, f (path t) = path (t+1))
    (x : K) (initial : path 0 = x.val) (n : ℕ) :
    path (n : ℝ) ∈ K ∧ path (-(n : ℝ)) ∈ K := by
  rw [forward_samples f K e represents path step x initial n,
    backward_samples f injective K e represents path step x initial n]
  exact ⟨(e^[n] x).property,(e.symm^[n] x).property⟩

theorem model_samples (f : CompactBoxFlow.State → CompactBoxFlow.State)
    (hf : ContDiff ℝ 1 f) (U : CompactBoxFlow.State)
    (model : CompactBoxFlow.Model f U) (K : Set (CompactBoxFlow.Box U))
    (e : K ≃ₜ K) (represents : ∀ z : K, (e z).val = model.flow 1 z.val)
    (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (x : K) (initial : path 0 = x.val) (n : ℕ) :
    path (n : ℝ) = (e^[n] x).val ∧ path (-(n : ℝ)) = (e.symm^[n] x).val := by
  have step : ∀ t, model.flow 1 (path t) = path (t+1) := fun t => complete t 1 zero_le_one
  exact ⟨forward_samples (model.flow 1) K e represents path step x initial n,
    backward_samples (model.flow 1) (CompactBoxInjective.time_injective f hf U model 1 zero_le_one)
      K e represents path step x initial n⟩

end
end Maths.SixSpeciesClassification.CompletePathSamples
