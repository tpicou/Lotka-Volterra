import Maths.SixSpeciesClassification.FaceWeightedBoundary
import Maths.LotkaVolterraObstructions.BoxFlow

/-! Persistence of selected populations under a finite equilibrium test.
The other species are retained in the equations and in the invariant-measure
decomposition. No sign is required for their invasion rates. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.LotkaVolterraRelayReduction.SelectivePersistence

open Maths.SixSpeciesClassification ResidentMeanBridge InvariantPhysicalMeans
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At every physical equilibrium missing at least one selected coordinate,
the selected species have strictly positive weighted per-capita growth. -/
def FaceWeights (B : ι → ι → ℝ) (r : ι → ℝ) (S : Finset ι) (p : S → ℝ) : Prop :=
  ∀ T : Finset ι, ¬ S ⊆ T → ∀ u : ι → ℝ,
    (∀ i ∈ T, 0 < u i ∧ affineGrowth B r u i = 0) →
    (∀ i ∉ T, u i = 0) → 0 < ∑ i : S, p i * affineGrowth B r u i

/-- The corresponding finite test on a compact invariant domain. Pinned
coordinates outside `allowed` vanish everywhere, while the populations in
`guaranteed` are strictly positive everywhere on that domain. -/
def RestrictedFaceWeights (B : ι → ι → ℝ) (r : ι → ℝ) (allowed guaranteed S : Finset ι)
    (p : S → ℝ) : Prop :=
  ∀ T : Finset ι, T ⊆ allowed → guaranteed ⊆ T → ¬ S ⊆ T → ∀ u : ι → ℝ,
    (∀ i ∈ T, 0 < u i ∧ affineGrowth B r u i = 0) →
    (∀ i ∉ T, u i = 0) → 0 < ∑ i : S, p i * affineGrowth B r u i

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X]

/-- Conditioning on all exact supports retains the full population equations,
while the boundary event refers only to the targeted coordinates. -/
theorem positive_boundary_mean (B : ι → ι → ℝ) (r : ι → ℝ) (allowed guaranteed S : Finset ι)
    (p : S → ℝ) (faces : RestrictedFaceWeights B r allowed guaranteed S p) (v : ι → X →ᵇ ℝ)
    (outside : ∀ i ∉ allowed, ∀ x, v i x = 0) (present : ∀ i ∈ guaranteed, ∀ x, 0 < v i x)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (μ : ProbabilityMeasure X)
    (inv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (hn : ∀ i x, 0 ≤ v i x)
    (ode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t)
    (boundary : ∀ᵐ x ∂(μ : Measure X), ∃ i : S, v i x = 0) :
    0 < ∫ x, ∑ i : S, p i * affineGrowth B r (fun j => v j x) i ∂(μ : Measure X) := by
  let mass := weight μ v
  have hg (T : Finset ι) (hT : 0 < mass T) :
      0 < ∑ i : S, p i * affineGrowth B r (faceMean μ v T) i := by
    have missing : ¬ S ⊆ T := by
      intro sub
      have hz : (μ : Measure X) ((supportPartition v).cell T) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [boundary] with x hx
        obtain ⟨i, hi⟩ := hx
        exact fun h => ((h i).mp (sub i.property)).ne' hi
      have hmass : mass T = 0 := by simp [mass, weight, hz]
      exact hT.ne' hmass
    obtain ⟨resident,absent⟩ := physical_face_mean μ v F hF h0 inv B r (fun _ => 1)
      (fun _ => zero_lt_one) hn (by simpa only [one_mul] using ode) T hT
    have cell : ((supportPartition v).cell T).Nonempty := by
      by_contra! empty
      simp [mass,weight,empty] at hT
    obtain ⟨x,hx⟩ := cell
    have inBounds : T ⊆ allowed := by
      intro i hi
      by_contra off
      exact ((hx i).mp hi).ne' (outside i off x)
    exact faces T inBounds (fun i hi => (hx i).mpr (present i hi x)) missing _ resident absent
  have integ (i : S) : Integrable (fun x => p i * affineGrowth B r (fun j => v j x) i)
      (μ : Measure X) := by
    simpa only [rateFunction_apply] using
      ((rateFunction B r v i).integrable (μ : Measure X)).const_mul (p i)
  rw [integral_finsetSum _ (fun i _ => integ i)]
  simp_rw [integral_const_mul, growth_reconstruction μ v B r, Finset.mul_sum]
  rw [Finset.sum_comm]
  have eq (T : Finset ι) :
      (∑ i : S, p i * (weight μ v T * affineGrowth B r (faceMean μ v T) i)) =
        mass T * ∑ i : S, p i * affineGrowth B r (faceMean μ v T) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [mass]; ring)
  simp_rw [eq]
  have some : ∃ T, 0 < mass T := by
    by_contra! h
    have zero : ∑ T, mass T ≤ 0 := Finset.sum_nonpos (fun T _ => h T)
    have total : ∑ T, mass T = 1 := weights_sum_one μ v
    linarith
  obtain ⟨T,hT⟩ := some
  apply Finset.sum_pos' _ ⟨T, Finset.mem_univ _, mul_pos hT (hg T hT)⟩
  intro J _
  rcases (weight_nonnegative μ v J).eq_or_lt with hJ | hJ
  · change 0 ≤ mass J * _
    rw [show mass J = 0 from hJ.symm,zero_mul]
  · exact (mul_pos hJ (hg J hJ)).le

/-- Any compact actual LV semiflow is uniformly persistent in all selected
coordinates from starts positive on those coordinates, if the finite
equilibrium test succeeds. Nonselected coordinates can start on their boundary. -/
theorem restricted_persistence (B : ι → ι → ℝ) (r : ι → ℝ) (allowed guaranteed S : Finset ι)
    (hS : S.Nonempty) (p : S → ℝ) (hp : ∀ i, 0 < p i)
    (faces : RestrictedFaceWeights B r allowed guaranteed S p) (v : ι → X →ᵇ ℝ)
    (outside : ∀ i ∉ allowed, ∀ x, v i x = 0) (present : ∀ i ∈ guaranteed, ∀ x, 0 < v i x)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (hn : ∀ i x, 0 ≤ v i x)
    (ode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t) :
    ∃ d > (0:ℝ), ∀ x, (∀ i ∈ S, 0 < v i x) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ v i (F t x) := by
  let : Nonempty S := hS.to_subtype
  let u : S → X →ᵇ ℝ := fun i => v i
  let g : S → X →ᵇ ℝ := fun i => rateFunction B r v i
  let V := RealMonomialPersistence.value p u
  let G : X →ᵇ ℝ := ∑ i : S, p i • g i
  have hG (x : X) : G x = ∑ i : S, p i * affineGrowth B r (fun j => v j x) i := by simp [G,g]
  have evolve (t : ℝ) (ht : 0 ≤ t) (x : X) :
      V (F t x) = V x * Real.exp (∫ s in (0:ℝ)..t, G (F s x)) := by
    simpa only [V,hG,g,rateFunction_apply] using
      RealMonomialPersistence.evolution F hF h0 p u g (fun i => hn i)
        (fun i x t ht => by simpa only [u,g,rateFunction_apply] using ode (i : ι) x t ht) t ht x
  let keep := BoundaryRepulsion.zero_preserved F V G evolve
  let Y := {x // V x = 0}
  let H := BoundaryRepulsion.zeroFlow F V keep
  have hV : Continuous V := RealMonomialPersistence.continuous_value p hp u
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isClosed_eq hV continuous_const).isCompact
  let w : ι → Y →ᵇ ℝ := fun i => (v i).compContinuous ⟨Subtype.val,continuous_subtype_val⟩
  have wval (i : ι) (x : Y) : w i x = v i x.val := rfl
  have Hcont : Continuous (Function.uncurry H) := BoundaryRepulsion.zeroFlow_continuous F V keep hF
  have H0 (x : Y) : H 0 x = x := by
    apply Subtype.ext
    change F (max 0 0) x.val = x.val
    simpa using h0 x.val
  have hodeH (i : ι) (x : Y) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun s => w i (H s x))
        (w i (H t x) * affineGrowth B r (fun j => w j (H t x)) i) t := by
    have heq : (fun s => w i (H s x)) =ᶠ[𝓝 t] (fun s => v i (F s x.val)) := by
      filter_upwards [eventually_gt_nhds ht.1] with s hs
      change v i (F (max s 0) x.val) = v i (F s x.val)
      rw [max_eq_left hs.le]
    have hd := (ode i x.val t ht.1).congr_of_eventuallyEq heq
    simpa only [wval,H,BoundaryRepulsion.zeroFlow,
      max_eq_left ht.1.le] using hd
  obtain ⟨η,hη,product⟩ := BoundaryRepulsion.flow_persistence_of_boundary_means
    F hF h0 hadd V hV (RealMonomialPersistence.value_nonnegative p u (fun i => hn i)) G evolve (by
      intro μ inv
      have boundary : ∀ᵐ x ∂(μ : Measure Y), ∃ i : S, w i x = 0 := by
        exact Filter.Eventually.of_forall (fun x =>
          (RealMonomialPersistence.value_eq_zero_iff p hp u (fun i => hn i) x.val).mp x.property)
      have hm := positive_boundary_mean B r allowed guaranteed S p faces w
        (fun i hi x => outside i hi x.val) (fun i hi x => present i hi x.val)
        H Hcont H0 μ (fun t ht => inv t ht.1)
        (fun i x => hn i x.val) hodeH boundary
      change 0 < ∫ x, G x.val ∂(μ : Measure Y)
      simp_rw [hG]
      exact hm)
  obtain ⟨d,hd,coords⟩ := RealMonomialPersistence.coordinates_of_value p hp u (fun i => hn i) hη
  refine ⟨d,hd,fun x hx => ?_⟩
  filter_upwards [product x (RealMonomialPersistence.value_positive p u x
    (fun i => hx i i.property))] with t ht i hi
  exact coords _ ht ⟨i,hi⟩

/-- Selected persistence with no a priori restrictions on the other coordinates. -/
theorem persistence (B : ι → ι → ℝ) (r : ι → ℝ) (S : Finset ι) (hS : S.Nonempty)
    (p : S → ℝ) (hp : ∀ i, 0 < p i) (faces : FaceWeights B r S p) (v : ι → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (hn : ∀ i x, 0 ≤ v i x)
    (ode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t) :
    ∃ d > (0:ℝ), ∀ x, (∀ i ∈ S, 0 < v i x) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ v i (F t x) :=
  restricted_persistence B r Finset.univ ∅ S hS p hp (fun T _ _ => faces T) v
    (by simp) (by simp) F hF h0 hadd hn ode

/-- The selected-face criterion on a concrete compact rectangular LV semiflow.
The scaled matrix and growth vector may include arbitrary positive row speeds. -/
theorem box_persistence (B : ι → ι → ℝ) (r U : ι → ℝ) (S : Finset ι) (hS : S.Nonempty)
    (p : S → ℝ) (hp : ∀ i, 0 < p i) (faces : FaceWeights B r S p)
    (model : RelayChain.BoxFlow.Model (fun x i => x i * affineGrowth B r x i) U) :
    ∃ d > (0:ℝ), ∀ z : RelayChain.BoxFlow.Box U, (∀ i ∈ S, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ (model.flow t z).val i := by
  let v : ι → RelayChain.BoxFlow.Box U →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z => z.val i, (continuous_apply i).comp continuous_subtype_val⟩
  exact persistence B r S hS p hp faces v model.flow model.continuous model.zero model.add
    (fun i z => z.property.1 i)
    (fun i z t ht => hasDerivAt_pi.mp (model.deriv z t ht) i)

/-- Test only equilibria on an invariant coordinate face `allowed`. A zero
upper cap pins the other coordinates to zero on the actual compact box. -/
theorem box_face_persistence (B : ι → ι → ℝ) (r U : ι → ℝ) (allowed S : Finset ι)
    (pinned : ∀ i ∉ allowed, U i = 0) (hS : S.Nonempty)
    (p : S → ℝ) (hp : ∀ i, 0 < p i)
    (faces : ∀ T : Finset ι, T ⊆ allowed → ¬ S ⊆ T → ∀ u : ι → ℝ,
      (∀ i ∈ T, 0 < u i ∧ affineGrowth B r u i = 0) → (∀ i ∉ T, u i = 0) →
      0 < ∑ i : S, p i * affineGrowth B r u i)
    (model : RelayChain.BoxFlow.Model (fun x i => x i * affineGrowth B r x i) U) :
    ∃ d > (0:ℝ), ∀ z : RelayChain.BoxFlow.Box U, (∀ i ∈ S, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ (model.flow t z).val i := by
  let v : ι → RelayChain.BoxFlow.Box U →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z => z.val i, (continuous_apply i).comp continuous_subtype_val⟩
  exact restricted_persistence B r allowed ∅ S hS p hp (fun T sub _ => faces T sub) v
    (fun i hi z => le_antisymm ((z.property.2 i).trans_eq (pinned i hi)) (z.property.1 i))
    (by simp) model.flow model.continuous model.zero model.add (fun i z => z.property.1 i)
    (fun i z t ht => hasDerivAt_pi.mp (model.deriv z t ht) i)

end
end Maths.LotkaVolterraRelayReduction.SelectivePersistence
