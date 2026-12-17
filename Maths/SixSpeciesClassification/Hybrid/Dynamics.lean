import Maths.SixSpeciesClassification.Hybrid.Edges
import Maths.SixSpeciesClassification.Hybrid.Trapping
import Maths.SixSpeciesClassification.AdmissibleBoundary
import Maths.SixSpeciesClassification.ProfileAUVWBasis

/-! Moving a strict-invasion prefix from support weights to whole chain
components. The sampled chain may live on a closed coordinate face.
All coordinates, even those identically zero, retain their original
Lotka–Volterra equations. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Maths.Counterexample
open Set Filter Function Topology MeasureTheory
open ResidentMeanBridge InvariantPhysicalMeans
open ProfileAFormalFaces (formalFace formalRate formalFace_unique_of_principal)
open scoped BoundedContinuousFunction
noncomputable section

abbrev chosen (B : Interaction) (r : State) : Face :=
  prefixAt (feasible B r) (rate B r) 6

/-- A saturated average cannot give positive mass to a face missing
any prefix species. Only the coordinates of the final prefix are tested. -/
theorem mass_contains (f : Face → Prop) (g : Face → Species → ℝ)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S)
    (viable : ∀ S, 0 < w S → f S)
    (res : ∀ S, 0 < w S → ∀ i ∈ S, g S i = 0)
    (saturated : ∀ i ∈ prefixAt f g 6, (∑ S, w S * g S i) ≤ 0) :
    ∀ S, 0 < w S → prefixAt f g 6 ⊆ S := by
  let P : Face → Prop := fun U =>
    U ⊆ prefixAt f g 6 → ∀ S, 0 < w S → U ⊆ S
  have start : P ∅ := fun _ _ _ => Finset.empty_subset _
  have adjoin (U : Face) (i : Species) (prev : P U) (_ : i ∉ U)
      (strict : Invades f g U i) : P (insert i U) := by
    intro inc S pos
    have sub : U ⊆ prefixAt f g 6 := fun _ hj => inc (Finset.mem_insert.mpr (Or.inr hj))
    have old := prev sub
    apply Finset.insert_subset_iff.mpr
    refine ⟨?_,old S pos⟩
    by_contra absent
    have each (T : Face) : 0 ≤ w T * g T i := by
      by_cases h : 0 < w T
      · by_cases hi : i ∈ T
        · rw [res T h i hi,mul_zero]
        · exact (mul_pos h (strict T (old T h) hi (viable T h))).le
      · rw [le_antisymm (le_of_not_gt h) (nn T),zero_mul]
    have gain := mul_pos pos (strict S (old S pos) absent (viable S pos))
    have bound := Finset.single_le_sum (f := fun T => w T * g T i)
      (fun T _ => each T) (Finset.mem_univ S)
    exact (saturated i (inc (Finset.mem_insert_self i U))).not_gt (gain.trans_le bound)
  exact prefix_induction f g P start adjoin 6 (fun _ h => h)

/-- A compact phase on which all six coordinate equations hold. Examples
are the ambient box and any of its closed coordinate faces. -/
structure Phase (B : Interaction) (r : State) (X : Type*) [MetricSpace X] where
  F : ℝ → X → X
  v : Species → X →ᵇ ℝ
  continuous : Continuous (uncurry F)
  zero : ∀ x, F 0 x = x
  add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x
  nn : ∀ i x, 0 ≤ v i x
  ode : ∀ i x t, 0 < t → HasDerivAt (fun u => v i (F u x))
    (v i (F t x) * rateFunction B r v i (F t x)) t

namespace Phase
variable {B : Interaction} {r : State} {X : Type*} [MetricSpace X] [CompactSpace X]
  (D : Phase B r X) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))

def product (z : X) : ℝ :=
  RealMonomialPersistence.value (fun _ : chosen B r => 1)
    (fun i => D.v i.val) z

omit [CompactSpace X] in
theorem product_zero (z : X) :
    D.product z = 0 ↔ ∃ i : chosen B r, D.v i.val z = 0 :=
  RealMonomialPersistence.value_eq_zero_iff (fun _ : chosen B r => 1)
    (fun _ => zero_lt_one) (fun i => D.v i.val) (fun i => D.nn i.val) z

variable [MeasurableSpace X] [BorelSpace X]
include principal
/-- A measure on H with all chosen mean rates nonpositive has a
point of H with every chosen species present at once. -/
theorem hit (μ : ProbabilityMeasure X)
    (inv : ∀ t ≥ 0, MeasurePreserving (D.F t) μ μ)
    (H : Set X) (carry : ∀ᵐ z ∂(μ : Measure X), z ∈ H)
    (sat : ∀ i ∈ chosen B r,
      (∫ z, rateFunction B r D.v i z ∂(μ : Measure X)) ≤ 0) :
    ∃ z ∈ H, 0 < D.product z := by
  classical
  let w := weight μ D.v
  obtain ⟨nn,total,res,means⟩ := finite_physical_mean_decomposition
    μ D.v D.F D.continuous D.zero (fun t ht => inv t ht.1)
    B r (fun _ => 1) (fun _ => zero_lt_one) D.nn
    (fun i x t ht => by simpa only [one_mul,rateFunction_apply] using D.ode i x t ht.1)
  have eq (S : Face) (h : 0 < w S) : faceMean μ D.v S = formalFace B r S :=
    formalFace_unique_of_principal B r principal S _ (res S h).2
      (fun i hi => ((res S h).1 i hi).2)
  have viable (S : Face) (h : 0 < w S) : feasible B r S := by
    intro i hi
    rw [← eq S h]
    exact ((res S h).1 i hi).1
  have resident (S : Face) (h : 0 < w S) (i : Species) (hi : i ∈ S) :
      formalRate B r S i = 0 := by
    unfold formalRate
    rw [← eq S h]
    exact ((res S h).1 i hi).2
  have nonpos (i : Species) (hi : i ∈ chosen B r) :
      (∑ S, w S * formalRate B r S i) ≤ 0 := by
    have recombine := means i
    simp only [one_mul] at recombine
    have avg := sat i hi
    simp only [rateFunction_apply] at avg
    rw [recombine] at avg
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) avg
    intro S _
    by_cases h : 0 < w S
    · rw [eq S h]
      rfl
    · have hz : weight μ D.v S = 0 := le_antisymm (le_of_not_gt h) (nn S)
      simp only [w,hz,zero_mul]
  have all := mass_contains (feasible B r) (formalRate B r) w nn viable resident nonpos
  by_contra none
  have zero (S : Face) : weight μ D.v S = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (nn S)
    have noCell : (μ : Measure X) ((supportPartition D.v).cell S) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [carry] with z hz
      intro cell
      apply none
      exact ⟨z,hz,RealMonomialPersistence.value_positive
        (fun _ : chosen B r => 1) (fun i => D.v i.val) z
        (fun i => (cell i.val).mp (all S h i.property))⟩
    exact h.ne' (by simp [weight,noCell])
  simp only [zero,Finset.sum_const_zero,zero_ne_one] at total

/-- A law concentrated on a single proper subface cannot be saturated on
an outer face with strictly positive formal equilibrium. This applies
to a face flow and to the full box with the same rate convention. -/
theorem no_saturated_core (I S : Face) (sub : S ⊂ I) (outer : feasible B r I)
    (μ : ProbabilityMeasure X)
    (inv : ∀ t ≥ 0, MeasurePreserving (D.F t) μ μ)
    (sat : ∀ i ∈ I, (∫ z, rateFunction B r D.v i z ∂(μ : Measure X)) ≤ 0)
    (exactAE : ∀ᵐ z ∂(μ : Measure X), (∀ i ∈ S, 0 < D.v i z) ∧
      (∀ i ∉ S, D.v i z = 0)) : False := by
  obtain ⟨res,abs⟩ := ResidentMeanAE.physical_mean_equilibrium_with_speeds μ D.F
    D.continuous D.zero (fun t ht => inv t ht.1) B r (fun _ => 1) D.v (fun i => i ∈ S)
    (fun _ _ => zero_lt_one) D.nn
    (fun i hi => exactAE.mono (fun _ h => h.1 i hi))
    (fun i hi => exactAE.mono (fun _ h => h.2 i hi))
    (fun i _ z t ht => by simpa only [one_mul,rateFunction_apply] using D.ode i z t ht.1)
  have eq := formalFace_unique_of_principal B r principal S (meanState μ D.v)
    abs (fun i hi => (res i hi).2)
  obtain ⟨i,hi,_,pos⟩ := ProfileAUVWBasis.invader_of_subset B principal r S I sub outer
  have identity := growth_at_mean μ B r D.v i
  rw [eq] at identity
  apply (sat i hi).not_gt
  rw [← identity]
  exact pos

end Phase
end
end Maths.SixSpeciesClassification.Hybrid
