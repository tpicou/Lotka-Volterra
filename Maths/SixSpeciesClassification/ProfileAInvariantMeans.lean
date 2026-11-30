import Maths.SixSpeciesClassification.ProfileAMatrix
import Maths.SixSpeciesClassification.ResidentMeanBridge

/-! Actual invariant compact resident populations instantiate the profile A
matrix exclusion. The eight resident domains may be different. Unselected
faces need no physical or dynamical assumptions. Constructing these compact
resident settings from every relevant boundary measure remains separate. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.ProfileAInvariantMeans
open ProfileAExclusion
open ProfileAMatrix
noncomputable section

structure FlowData (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  measure : ProbabilityMeasure X
  flow : ℝ → X → X
  populations : Fin 6 → X →ᵇ ℝ

def FlowData.mean {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (d : FlowData X) : State := ResidentMeanBridge.meanState d.measure d.populations

def IsFaceFlow {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (p : Parameters) (speed : State) (mask : ℕ) (d : FlowData X) : Prop :=
  Continuous (Function.uncurry d.flow) ∧
  (∀ x, d.flow 0 x=x) ∧
  (∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (d.flow t) d.measure d.measure) ∧
  (∀ i, Present mask i → 0 < speed i) ∧
  (∀ i, Present mask i → ∀ x, 0 < d.populations i x) ∧
  (∀ i, ¬ Present mask i → ∀ x, d.populations i x=0) ∧
  (∀ i, Present mask i → ∀ x, ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun s => d.populations i (d.flow s x))
      (d.populations i (d.flow t x)*(speed i*growth p (fun j => d.populations j (d.flow t x)) i)) t)

/-- The mean of a valid invariant resident distribution is an actual physical
face equilibrium of the literal interaction matrix. -/
theorem mean_is_physical {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (p : Parameters) (speed : State) (mask : ℕ) (d : FlowData X) (hd : IsFaceFlow p speed mask d) :
    FacePhysical p mask d.mean := by
  obtain ⟨hF,h0,hinv,hspeed,hresident,habsent,hode⟩ := hd
  have hmean := ResidentMeanBridge.physical_mean_equilibrium_with_speeds d.measure d.flow hF h0 hinv
    (matrix p) (intrinsic p) speed d.populations (Present mask) hspeed hresident habsent (by
      intro i hi x t ht
      simpa only [ResidentMeanBridge.affineGrowth, growth_eq_perCapita] using hode i hi x t ht)
  refine ⟨hmean.2, fun i hi => (hmean.1 i hi).1, ?_⟩
  intro i hi
  rw [growth_eq_perCapita]
  exact (hmean.1 i hi).2

/-- All growth coordinates, including absent-species rates, agree between
the invariant population distribution and its actual mean. -/
theorem mean_growth {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : Parameters) (d : FlowData X) (i : Fin 6) :
    (∫ x, growth p (fun j => d.populations j x) i ∂(d.measure : Measure X)) =
      growth p d.mean i := by
  simp only [growth_eq_perCapita, FlowData.mean, ResidentMeanBridge.meanState]
  exact ResidentMean.affine_growth_mean d.measure (intrinsic p i) (matrix p i) d.populations

def meanRate {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (p : Parameters) (speed : State) (d : FlowData X) (i : Fin 6) : ℝ :=
  ∫ x, speed i*growth p (fun j => d.populations j x) i ∂(d.measure : Measure X)

/-- The actual per-capita mean retains its species speed. -/
theorem meanRate_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : Parameters) (speed : State) (d : FlowData X) (i : Fin 6) :
    meanRate p speed d i = speed i*growth p d.mean i := by
  rw [meanRate, integral_const_mul, mean_growth]

def masks : Fin 8 → ℕ := ![7,15,23,27,57,44,45,46]

def occupancy (s t : Weights) : Fin 8 → ℝ := ![s.s,s.t,s.u,1,1,t.s,t.t,t.u]

variable {X : Fin 8 → Type*} [∀ k, MetricSpace (X k)] [∀ k, SecondCountableTopology (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)] [∀ k, CompactSpace (X k)]

/-- Construct the literal matrix's mixture using only occupied-face flow
assumptions. The two fixed faces always have occupancy one. -/
def mixtureOfFlows (p : Parameters) (speed : State) (s t : Weights) (d : ∀ k, FlowData (X k))
    (hvalid : ∀ k, 0 < occupancy s t k → IsFaceFlow p speed (masks k) (d k)) : Mixture p where
  sources := s
  terminals := t
  x7 := (d 0).mean
  x15 := (d 1).mean
  x23 := (d 2).mean
  x27 := (d 3).mean
  x57 := (d 4).mean
  x44 := (d 5).mean
  x45 := (d 6).mean
  x46 := (d 7).mean
  physical7 := fun h => mean_is_physical p speed 7 (d 0) (hvalid 0 (by simpa [occupancy] using h))
  physical15 := fun h => mean_is_physical p speed 15 (d 1) (hvalid 1 (by simpa [occupancy] using h))
  physical23 := fun h => mean_is_physical p speed 23 (d 2) (hvalid 2 (by simpa [occupancy] using h))
  physical27 := mean_is_physical p speed 27 (d 3) (hvalid 3 (by norm_num [occupancy]))
  physical57 := mean_is_physical p speed 57 (d 4) (hvalid 4 (by norm_num [occupancy]))
  physical44 := fun h => mean_is_physical p speed 44 (d 5) (hvalid 5 (by simpa [occupancy] using h))
  physical45 := fun h => mean_is_physical p speed 45 (d 6) (hvalid 6 (by simpa [occupancy] using h))
  physical46 := fun h => mean_is_physical p speed 46 (d 7) (hvalid 7 (by simpa [occupancy] using h))

/-- No saturated mixture of these actual invariant resident means exists.
This composes the ODE/invariance-to-face theorem, literal matrix data
construction, and the already kernel-checked local exclusion. -/
theorem invariant_means_exclusion (p : Parameters) (hp : Positive p)
    (speed : State) (s t : Weights) (d : ∀ k, FlowData (X k))
    (hvalid : ∀ k, 0 < occupancy s t k → IsFaceFlow p speed (masks k) (d k))
    (alpha beta gamma eta : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma) (he : 0 < eta)
    (hrows : ∀ i, alpha*growth p (blend s (d 0).mean (d 1).mean (d 2).mean) i +
      beta*growth p (d 3).mean i +
      gamma*growth p (blend t (d 5).mean (d 6).mean (d 7).mean) i +
      eta*growth p (d 4).mean i ≤ 0) : False := by
  let mixture := mixtureOfFlows p speed s t d hvalid
  apply ProfileAMatrix.exclusion p hp mixture
  exact {
    alpha := alpha, beta := beta, gamma := gamma, eta := eta,
    alpha_pos := ha, beta_pos := hb, gamma_pos := hc, eta_pos := he, rows := hrows }

/-- Saturation is excluded for the integrals of the actual per-capita rates,
with common positive species speeds. The normalized rate inequalities are
derived in the proof rather than assumed after an unproved row scaling. -/
theorem invariant_actual_rates_exclusion (p : Parameters) (hp : Positive p)
    (speed : State) (hspeed : ∀ i, 0 < speed i)
    (s t : Weights) (d : ∀ k, FlowData (X k))
    (hvalid : ∀ k, 0 < occupancy s t k → IsFaceFlow p speed (masks k) (d k))
    (alpha beta gamma eta : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma) (he : 0 < eta)
    (hrows : ∀ i, alpha*(s.s*meanRate p speed (d 0) i+s.t*meanRate p speed (d 1) i+
        s.u*meanRate p speed (d 2) i)+beta*meanRate p speed (d 3) i+
      gamma*(t.s*meanRate p speed (d 5) i+t.t*meanRate p speed (d 6) i+
        t.u*meanRate p speed (d 7) i)+eta*meanRate p speed (d 4) i ≤ 0) : False := by
  apply invariant_means_exclusion p hp speed s t d hvalid alpha beta gamma eta ha hb hc he
  intro i
  have hi := hrows i
  simp only [meanRate_eq] at hi
  have heq : speed i*(alpha*growth p (blend s (d 0).mean (d 1).mean (d 2).mean) i+
      beta*growth p (d 3).mean i+
      gamma*growth p (blend t (d 5).mean (d 6).mean (d 7).mean) i+
      eta*growth p (d 4).mean i) =
      alpha*(s.s*(speed i*growth p (d 0).mean i)+s.t*(speed i*growth p (d 1).mean i)+
        s.u*(speed i*growth p (d 2).mean i))+beta*(speed i*growth p (d 3).mean i)+
      gamma*(t.s*(speed i*growth p (d 5).mean i)+t.t*(speed i*growth p (d 6).mean i)+
        t.u*(speed i*growth p (d 7).mean i))+eta*(speed i*growth p (d 4).mean i) := by
    rw [growth_blend, growth_blend]
    ring
  rw [← heq] at hi
  by_contra hn
  have hpositive := mul_pos (hspeed i) (lt_of_not_ge hn)
  linarith only [hi, hpositive]

end
end Maths.SixSpeciesClassification.ProfileAInvariantMeans
