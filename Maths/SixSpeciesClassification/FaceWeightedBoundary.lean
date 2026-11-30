import Maths.SixSpeciesClassification.InvariantPhysicalMeans
import Maths.SixSpeciesClassification.RealMonomialPersistence

/-! Common positive weights on all physical proper faces give a positive
actual invariant boundary mean, then a uniform finite growth block.
The input is an algebraic face certificate, not a dynamical conclusion. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.FaceWeightedBoundary
noncomputable section
open ResidentMeanBridge InvariantPhysicalMeans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every physical proper face has strictly positive weighted growth. -/
def FaceWeights (B : ι → ι → ℝ) (r p : ι → ℝ) : Prop :=
  ∀ S : Finset ι, S ≠ Finset.univ → ∀ x : ι → ℝ,
    (∀ i ∈ S, 0 < x i ∧ affineGrowth B r x i = 0) →
    (∀ i ∉ S, x i = 0) → 0 < ∑ i, p i * affineGrowth B r x i

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X]

/-- The support-cell decomposition derives positivity of the same weighted
observable for every actual invariant boundary probability. -/
theorem positive_mean_of_face_weights (B : ι → ι → ℝ) (r p : ι → ℝ)
    (faces : FaceWeights B r p) (v : ι → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (μ : ProbabilityMeasure X)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (hn : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t)
    (hboundary : ∀ᵐ x ∂(μ : Measure X), ∃ i, v i x = 0) :
    0 < ∫ x, ∑ i, p i * affineGrowth B r (fun j => v j x) i ∂(μ : Measure X) := by
  let w := weight μ v
  have hw (S : Finset ι) : 0 ≤ w S := weight_nonnegative μ v S
  have hall : ∑ S, w S = 1 := weights_sum_one μ v
  have hfull : w Finset.univ = 0 := full_weight_zero_of_boundary μ v hboundary
  have physical (S : Finset ι) (hS : 0 < w S) :=
    physical_face_mean μ v F hF h0 hinv B r (fun _ => 1) (fun _ => zero_lt_one) hn
      (by simpa only [one_mul] using hode) S hS
  have hgrowth (S : Finset ι) (hS : 0 < w S) :
      0 < ∑ i, p i * affineGrowth B r (faceMean μ v S) i := by
    have hproper : S ≠ Finset.univ := by intro heq; rw [heq,hfull] at hS; exact hS.false
    exact faces S hproper _ (physical S hS).1 (physical S hS).2
  have hi (i : ι) : Integrable (fun x => p i * affineGrowth B r (fun j => v j x) i)
      (μ : Measure X) := by
    simpa only [rateFunction_apply] using
      ((rateFunction B r v i).integrable (μ : Measure X)).const_mul (p i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul, growth_reconstruction μ v B r]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have heq (S : Finset ι) :
      (∑ i, p i * (weight μ v S * affineGrowth B r (faceMean μ v S) i)) =
        w S * ∑ i, p i * affineGrowth B r (faceMean μ v S) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    ring
  simp_rw [heq]
  have hex : ∃ S, 0 < w S := by
    by_contra! h
    have hzero : ∑ S, w S ≤ 0 := Finset.sum_nonpos (fun S _ => h S)
    linarith
  obtain ⟨S,hS⟩ := hex
  apply Finset.sum_pos' _ ⟨S,Finset.mem_univ _,mul_pos hS (hgrowth S hS)⟩
  intro J _
  rcases (hw J).eq_or_lt with hJ | hJ
  · rw [← hJ,zero_mul]
  · exact (mul_pos hJ (hgrowth J hJ)).le

/-- A common algebraic face certificate gives one finite weighted growth
block on the entire boundary of the actual compact semiflow. -/
theorem exists_boundary_block (B : ι → ι → ℝ) (r p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (faces : FaceWeights B r p) (v : ι → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (hn : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t) :
    ∃ T > (0:ℝ), ∀ x, (∃ i, v i x = 0) →
      0 < ∫ s in (0:ℝ)..T, ∑ i, p i * affineGrowth B r (fun j => v j (F s x)) i := by
  let V := RealMonomialPersistence.value p v
  let g := rateFunction B r v
  let G : X →ᵇ ℝ := ∑ i, p i • g i
  have hG (x : X) : G x = ∑ i, p i * affineGrowth B r (fun j => v j x) i := by
    simp [G,g]
  have evolve (t : ℝ) (ht : 0 ≤ t) (x : X) :
      V (F t x) = V x * Real.exp (∫ s in (0:ℝ)..t, G (F s x)) := by
    simpa only [V,hG,g,rateFunction_apply] using
      RealMonomialPersistence.evolution F hF h0 p v g hn
        (by simpa only [g,rateFunction_apply] using hode) t ht x
  let keep := BoundaryRepulsion.zero_preserved F V G evolve
  let Y := {x // V x = 0}
  let H := BoundaryRepulsion.zeroFlow F V keep
  have hV : Continuous V := RealMonomialPersistence.continuous_value p hp v
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isClosed_eq hV continuous_const).isCompact
  let w : ι → Y →ᵇ ℝ := fun i => (v i).compContinuous ⟨Subtype.val,continuous_subtype_val⟩
  let K : Y →ᵇ ℝ := G.compContinuous ⟨Subtype.val,continuous_subtype_val⟩
  have hH : Continuous (Function.uncurry H) := BoundaryRepulsion.zeroFlow_continuous F V keep hF
  have hH0 (x : Y) : H 0 x = x := by
    apply Subtype.ext
    change F (max 0 0) x.val = x.val
    simpa using h0 x.val
  have hHadd := BoundaryRepulsion.zeroFlow_add F V keep hadd
  have wval (i : ι) (x : Y) : w i x = v i x.val := rfl
  have hodeH (i : ι) (x : Y) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun s => w i (H s x))
        (w i (H t x) * affineGrowth B r (fun j => w j (H t x)) i) t := by
    have heq : (fun s => w i (H s x)) =ᶠ[𝓝 t] (fun s => v i (F s x.val)) := by
      filter_upwards [eventually_gt_nhds ht.1] with s hs
      change v i (F (max s 0) x.val) = v i (F s x.val)
      rw [max_eq_left hs.le]
    have hd := (hode i x.val t ht.1).congr_of_eventuallyEq heq
    simpa only [wval,H,BoundaryRepulsion.zeroFlow,max_eq_left ht.1.le] using hd
  have mean (μ : ProbabilityMeasure Y)
      (hinv : ∀ t ≥ 0, MeasurePreserving (H t) μ μ) :
      0 < ∫ x, K x ∂(μ : Measure Y) := by
    have hboundary : ∀ᵐ x ∂(μ : Measure Y), ∃ i, w i x = 0 := by
      apply Filter.Eventually.of_forall
      intro x
      exact (RealMonomialPersistence.value_eq_zero_iff p hp v hn x.val).mp x.property
    have h := positive_mean_of_face_weights B r p faces w H hH hH0 μ
      (fun t ht => hinv t ht.1) (fun i x => hn i x.val) hodeH hboundary
    change 0 < ∫ x, G x.val ∂(μ : Measure Y)
    simp_rw [hG]
    exact h
  obtain ⟨T,hT,hblock⟩ := BoundaryRepulsion.exists_positive_block H
    (fun x => hH.comp (continuous_id.prodMk continuous_const))
    (fun t _ => hH.comp (continuous_const.prodMk continuous_id)) hHadd K 0 mean
  refine ⟨T,hT,fun x hx => ?_⟩
  have hz : V x = 0 := (RealMonomialPersistence.value_eq_zero_iff p hp v hn x).mpr hx
  have h := hblock ⟨x,hz⟩
  have heq : (∫ s in (0:ℝ)..T, K (H s ⟨x,hz⟩)) =
      ∫ s in (0:ℝ)..T, ∑ i, p i * affineGrowth B r (fun j => v j (F s x)) i := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT.le] at hs
    change G (F (max s 0) x) = _
    rw [max_eq_left hs.1,hG]
  rwa [heq] at h

end
end Maths.SixSpeciesClassification.FaceWeightedBoundary
