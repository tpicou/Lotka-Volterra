import Maths.SixSpeciesClassification.ProfileARealization
import Maths.SixSpeciesClassification.ProfileAInvariantMeans
import Maths.SixSpeciesClassification.ResidentMeanAE

/-! The arbitrary-coefficient profile A exclusion applied to actual invariant
probability measures. Resident positivity and absence hold almost everywhere;
the compact ambient domains may include smaller faces. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.ProfileAActualMeans
open ProfileARealization PositiveEquilibriumNormalization
open ProfileAInvariantMeans (FlowData)
open ProfileACanonical (present)
noncomputable section

/-- Original population equations on a coordinate-pure invariant probability.
The whole compact domain has nonnegative populations, but resident positivity
and absent zero coordinates need hold only almost everywhere. -/
def IsFaceFlow {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (B : Interaction) (r : State) (mask : ℕ) (d : FlowData X) : Prop :=
  Continuous (Function.uncurry d.flow) ∧
  (∀ x, d.flow 0 x=x) ∧
  (∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (d.flow t) d.measure d.measure) ∧
  (∀ i x, 0 ≤ d.populations i x) ∧
  (∀ i, present mask i → ∀ᵐ x ∂(d.measure : Measure X), 0 < d.populations i x) ∧
  (∀ i, ¬ present mask i → ∀ᵐ x ∂(d.measure : Measure X), d.populations i x=0) ∧
  (∀ i, present mask i → ∀ x, ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun s => d.populations i (d.flow s x))
      (d.populations i (d.flow t x)*growth B r (fun j => d.populations j (d.flow t x)) i) t)

/-- Actual invariant resident means satisfy the original matrix's physical
face equations without an integrable logarithm or a uniform lower bound. -/
theorem mean_is_physical {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (B : Interaction) (r : State) (mask : ℕ) (d : FlowData X) (hd : IsFaceFlow B r mask d) :
    FacePhysical B r mask d.mean := by
  obtain ⟨hF,h0,hinv,hnonneg,hresident,habsent,hode⟩ := hd
  have hm := ResidentMeanAE.physical_mean_equilibrium_with_speeds d.measure d.flow hF h0 hinv
    B r (fun _ => 1) d.populations (present mask) (by intro i hi; norm_num)
    hnonneg hresident habsent (by
      intro i hi x t ht
      simpa only [one_mul, ResidentMeanBridge.affineGrowth, growth] using hode i hi x t ht)
  exact ⟨hm.2, fun i hi => (hm.1 i hi).1, fun i hi => (hm.1 i hi).2⟩

def meanRate {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (B : Interaction) (r : State) (d : FlowData X) (i : Fin 6) : ℝ :=
  ∫ x, growth B r (fun j => d.populations j x) i ∂(d.measure : Measure X)

/-- Every original growth integral equals original growth at the mean,
including the missing-species rates used in saturation. -/
theorem meanRate_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (B : Interaction) (r : State) (d : FlowData X) (i : Fin 6) :
    meanRate B r d i = growth B r d.mean i :=
  ResidentMean.affine_growth_mean d.measure (r i) (B i) d.populations

theorem growth_blend (B : Interaction) (r : State) (w : ProfileAMatrix.Weights)
    (x y z : State) (i : Fin 6) :
    growth B r (ProfileAMatrix.blend w x y z) i =
      w.s*growth B r x i+w.t*growth B r y i+w.u*growth B r z i := by
  have h := ResidentMeanBridge.growth_at_finite_mean B r
    (![w.s,w.t,w.u] : Fin 3 → ℝ) (![x,y,z] : Fin 3 → State)
    (by simpa [Fin.sum_univ_succ,add_assoc] using w.normalized) i
  simpa [ResidentMeanBridge.affineGrowth,growth,ProfileAMatrix.blend,
    Fin.sum_univ_succ,add_assoc] using h

def masks : Fin 8 → ℕ := ![49,57,51,43,46,28,60,29]

def occupancy (s t : ProfileAMatrix.Weights) : Fin 8 → ℝ :=
  ![s.s,s.t,s.u,1,1,t.s,t.t,t.u]

variable {X : Fin 8 → Type*} [∀ k, MetricSpace (X k)] [∀ k, SecondCountableTopology (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)] [∀ k, CompactSpace (X k)]

/-- Means on eight possibly different ambient domains instantiate the
original-coefficient mixture. Unoccupied alternatives need no flow hypotheses. -/
def mixtureOfFlows (B : Interaction) (r : State) (s t : ProfileAMatrix.Weights)
    (d : ∀ k, FlowData (X k))
    (hvalid : ∀ k, 0 < occupancy s t k → IsFaceFlow B r (masks k) (d k)) : Mixture B r where
  sources := s
  terminals := t
  x49 := (d 0).mean
  x57 := (d 1).mean
  x51 := (d 2).mean
  x43 := (d 3).mean
  x46 := (d 4).mean
  x28 := (d 5).mean
  x60 := (d 6).mean
  x29 := (d 7).mean
  physical49 := fun h => mean_is_physical B r 49 (d 0) (hvalid 0 (by simpa [occupancy] using h))
  physical57 := fun h => mean_is_physical B r 57 (d 1) (hvalid 1 (by simpa [occupancy] using h))
  physical51 := fun h => mean_is_physical B r 51 (d 2) (hvalid 2 (by simpa [occupancy] using h))
  physical43 := mean_is_physical B r 43 (d 3) (hvalid 3 (by norm_num [occupancy]))
  physical46 := mean_is_physical B r 46 (d 4) (hvalid 4 (by norm_num [occupancy]))
  physical28 := fun h => mean_is_physical B r 28 (d 5) (hvalid 5 (by simpa [occupancy] using h))
  physical60 := fun h => mean_is_physical B r 60 (d 6) (hvalid 6 (by simpa [occupancy] using h))
  physical29 := fun h => mean_is_physical B r 29 (d 7) (hvalid 7 (by simpa [occupancy] using h))

/-- Arbitrary compatible coefficients exclude these almost-everywhere
resident mean mixtures, using the actual original growth rows. -/
theorem invariant_means_exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (s t : ProfileAMatrix.Weights) (d : ∀ k, FlowData (X k))
    (hvalid : ∀ k, 0 < occupancy s t k → IsFaceFlow B r (masks k) (d k))
    (alpha beta gamma eta : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma) (he : 0 < eta)
    (hrows : ∀ i, alpha*growth B r (ProfileAMatrix.blend s (d 0).mean (d 1).mean (d 2).mean) i+
      beta*growth B r (d 3).mean i+
      gamma*growth B r (ProfileAMatrix.blend t (d 5).mean (d 6).mean (d 7).mean) i+
      eta*growth B r (d 4).mean i ≤ 0) : False := by
  let v := mixtureOfFlows B r s t d hvalid
  apply ProfileARealization.exclusion B r q hB hq heq v
  exact {
    alpha := alpha, beta := beta, gamma := gamma, eta := eta,
    alpha_pos := ha, beta_pos := hb, gamma_pos := hc, eta_pos := he, rows := hrows }

/-- The final local contradiction starts with six nonpositive weighted
integrals of the actual original per-capita rates. No mean equilibrium or
normalized scalar resident identity is supplied as a hypothesis. -/
theorem invariant_actual_rates_exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (s t : ProfileAMatrix.Weights) (d : ∀ k, FlowData (X k))
    (hvalid : ∀ k, 0 < occupancy s t k → IsFaceFlow B r (masks k) (d k))
    (alpha beta gamma eta : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma) (he : 0 < eta)
    (hrows : ∀ i, alpha*(s.s*meanRate B r (d 0) i+s.t*meanRate B r (d 1) i+
        s.u*meanRate B r (d 2) i)+beta*meanRate B r (d 3) i+
      gamma*(t.s*meanRate B r (d 5) i+t.t*meanRate B r (d 6) i+
        t.u*meanRate B r (d 7) i)+eta*meanRate B r (d 4) i ≤ 0) : False := by
  apply invariant_means_exclusion B r q hB hq heq s t d hvalid alpha beta gamma eta ha hb hc he
  intro i
  simpa only [meanRate_eq,growth_blend] using hrows i

#print axioms mean_is_physical
#print axioms meanRate_eq
#print axioms invariant_means_exclusion
#print axioms invariant_actual_rates_exclusion
end
end Maths.SixSpeciesClassification.ProfileAActualMeans
