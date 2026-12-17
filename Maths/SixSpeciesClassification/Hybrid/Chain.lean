import Maths.SixSpeciesClassification.Hybrid.Dynamics

/-! A saturated measure on a chain hull forces the prefix throughout
the hull. The same proof works on the original box and on closed faces. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Maths.Counterexample
open Set Filter Function Topology MeasureTheory
open ResidentMeanBridge InvariantPhysicalMeans
open scoped BoundedContinuousFunction
noncomputable section

namespace Phase
variable {B : Interaction} {r : State} {X : Type*} [MetricSpace X] [CompactSpace X]
    (D : Phase B r X)

abbrev variablesOnPrefix (i : chosen B r) : X →ᵇ ℝ := D.v i.val
abbrev ratesOnPrefix (i : chosen B r) : X →ᵇ ℝ := rateFunction B r D.v i.val
def sumRate : X →ᵇ ℝ := ∑ i, D.ratesOnPrefix i

omit [CompactSpace X] in
theorem evolve (t : ℝ) (ht : 0 ≤ t) (x : X) :
    D.product (D.F t x) =
      D.product x * Real.exp (∫ s in (0:ℝ)..t, D.sumRate (D.F s x)) := by
  have h (y : X) : D.sumRate y = ∑ i, (1:ℝ) * D.ratesOnPrefix i y := by
    simp [sumRate]
  simpa only [product,h,variablesOnPrefix] using
    RealMonomialPersistence.evolution D.F D.continuous D.zero
      (fun _ : chosen B r => 1) D.variablesOnPrefix D.ratesOnPrefix
      (fun i => D.nn i.val) (fun i => D.ode i.val) t ht x

omit [CompactSpace X] in
theorem zero_iff (t : ℝ) (ht : 0 ≤ t) (x : X) :
    D.product (D.F t x) = 0 ↔ D.product x = 0 := by
  rw [D.evolve t ht x,mul_eq_zero,or_iff_left (Real.exp_pos _).ne']

variable [MeasurableSpace X] [BorelSpace X]

/-- A chain on the zero set of the product cannot carry a law
saturated on the prefix alone. The empty product is one. -/
theorem exclude_prefix (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) :
    CompactChainPersistence.ExcludesSaturation D.F D.product D.ratesOnPrefix := by
  intro K _ _ boundary μ inv carry saturated
  obtain ⟨z,⟨t,ht,y,hy,rfl⟩,positive⟩ := D.hit principal μ inv _ carry
    (fun i hi => saturated ⟨i,hi⟩)
  exact positive.ne' ((D.zero_iff t ht.1 y).mpr (boundary hy))

/-- Uniform persistence of the prefix requires only initial positivity
on the prefix. Off-prefix residents can be missing, even forever. -/
theorem eventual_product (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) :
    ∃ d > (0:ℝ), ∀ x, 0 < D.product x →
      ∀ᶠ t : ℝ in atTop, d ≤ D.product (D.F t x) := by
  let p := fun _ : chosen B r => (1 : ℝ)
  have initial (x : X) (pos : 0 < D.product x) (i : chosen B r) :
      0 < D.variablesOnPrefix i x := by
    exact (D.nn i.val x).lt_of_ne' fun h => pos.ne' ((D.product_zero x).mpr ⟨i,h⟩)
  exact CompactChainPersistence.flow_persistence D.F D.continuous D.zero D.add
    D.variablesOnPrefix D.ratesOnPrefix (fun i => D.ode i.val)
    D.product (RealMonomialPersistence.continuous_value p (fun _ => zero_lt_one) D.variablesOnPrefix)
    (RealMonomialPersistence.value_nonnegative p D.variablesOnPrefix (fun i => D.nn i.val))
    initial D.sumRate D.evolve (D.exclude_prefix principal)

/-- Even a single point in the hull with positive prefix excludes
all chain states missing a prefix species. -/
theorem chain_contains (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (K : Set X) (chain : CompactChainLimits.InternallyChainTransitive (D.F 1) K)
    (keep : MapsTo (D.F 1) K K)
    (hit : ∃ z ∈ CompactFlowHull.hull D.F 1 K, 0 < D.product z) :
    ∀ z ∈ CompactFlowHull.hull D.F 1 K, ∀ i ∈ chosen B r, 0 < D.v i z := by
  obtain ⟨d,hd,event⟩ := D.eventual_product principal
  have escape (x) (hx : 0 < D.product x) : ∃ n : ℕ, d/2 < D.product ((D.F 1)^[n] x) := by
    obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually (event x hx)).exists
    refine ⟨n,?_⟩
    rw [CompactFlowHull.iterate_step D.F D.zero D.add zero_le_one,mul_one]
    exact (half_lt_self hd).trans_le hn
  let m := Real.exp (-‖D.sumRate‖)
  have product_nn : ∀ x, 0 ≤ D.product x :=
    RealMonomialPersistence.value_nonnegative (fun _ : chosen B r => 1)
      D.variablesOnPrefix (fun i => D.nn i.val)
  have loss (x : X) : m * D.product x ≤ D.product (D.F 1 x) := by
    rw [D.evolve 1 zero_le_one x,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (product_nn x)
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using BoundaryRepulsion.orbit_integral_lower D.F
      (fun y => D.continuous.comp (continuous_id.prodMk continuous_const))
      D.sumRate x zero_le_one le_rfl
  have start : ∃ z ∈ K, 0 < D.product z := by
    obtain ⟨_,⟨t,ht,y,hy,rfl⟩,pos⟩ := hit
    exact ⟨y,hy,(product_nn y).lt_of_ne'
      (fun h => pos.ne' ((D.zero_iff t ht.1 y).mpr h))⟩
  have alive := chain_avoids_zero (D.F 1) (D.continuous.comp (continuous_const.prodMk continuous_id))
    D.product (RealMonomialPersistence.continuous_value (fun _ : chosen B r => 1)
      (fun _ => zero_lt_one) D.variablesOnPrefix)
    (fun z => (D.zero_iff 1 zero_le_one z).mpr) (half_pos hd)
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg D.sumRate)))
    loss escape K keep chain start
  rintro _ ⟨t,ht,y,hy,rfl⟩ i hi
  apply (D.nn i _).lt_of_ne'
  intro zero
  exact alive y hy ((D.zero_iff t ht.1 y).mp
    ((D.product_zero _).mpr ⟨⟨i,hi⟩,zero⟩))

/-- The form used for a boundary chain on the compact face of residents I.
The initial point with positive prefix is derived from saturation. -/
theorem prefix_on_hull (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (I : Face) (sub : chosen B r ⊆ I)
    (K : Set X) (chain : CompactChainLimits.InternallyChainTransitive (D.F 1) K)
    (fixed : D.F 1 '' K = K)
    (μ : ProbabilityMeasure X) (inv : ∀ t ≥ 0, MeasurePreserving (D.F t) μ μ)
    (carry : ∀ᵐ z ∂(μ : Measure X), z ∈ CompactFlowHull.hull D.F 1 K)
    (sat : ∀ i ∈ I, (∫ z, rateFunction B r D.v i z ∂(μ : Measure X)) ≤ 0) :
    ∀ z ∈ CompactFlowHull.hull D.F 1 K, ∀ i ∈ chosen B r, 0 < D.v i z :=
  D.chain_contains principal K chain
    (fun _ h => fixed ▸ mem_image_of_mem _ h)
    (D.hit principal μ inv _ carry (fun i hi => sat i (sub hi)))

end Phase
end
end Maths.SixSpeciesClassification.Hybrid
