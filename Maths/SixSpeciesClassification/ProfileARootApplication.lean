import Maths.SixSpeciesClassification.ProfileARootCoverage

/-! Compose the proved root-local escape closure with physical means of an
actual invariant probability. Global root coverage and derivation of the
strict escape guards remain explicit separate obligations. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.ProfileARootApplication
open ProfileASupportCoverage ProfileARootCoverage
open ProfileARealization PositiveEquilibriumNormalization
open ProfileAActualMeans (masks)
noncomputable section

theorem selected_cells_image : selectedCells =
    (Finset.univ : Finset (Fin 8)).image (fun k => support (masks k)) := by decide

theorem support_masks_injective : Function.Injective (fun k : Fin 8 => support (masks k)) := by
  decide

/-- The finite support reconstruction is also exactly the eight-face sum,
in the label order used by the proved escape-closure theorem. -/
theorem eight_sum (w : Cell → ℝ) (f : Cell → ℝ)
    (hout : ∀ S, S ∉ selectedCells → w S = 0) :
    ∑ S, w S*f S = ∑ k : Fin 8, w (support (masks k))*f (support (masks k)) := by
  rw [supported_sum w f hout]
  simp [Fin.sum_univ_succ, masks, add_assoc]

/-- The strict escape guards force the formerly explicit positive block
masses and local-family choice. All row inequalities are actual original
coefficient growth rows at physical face populations. -/
theorem physical_escape_exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Cell → ℝ) (x : Cell → State)
    (hw : ∀ S, 0 ≤ w S) (hweight : 0 < ∑ S, w S)
    (hout : ∀ S, S ∉ selectedCells → w S = 0)
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)))
    (hescape : ∀ k : Fin 8, 0 < w (support (masks k)) →
      0 < growth B r (x (support (masks k))) (escapeSpecies k))
    (hrows : ∀ i, ∑ S, w S*growth B r (x S) i ≤ 0) : False := by
  classical
  let w8 := fun k : Fin 8 => w (support (masks k))
  let g8 := fun k : Fin 8 => growth B r (x (support (masks k)))
  have hsum8 : 0 < ∑ k, w8 k := by
    have hs := eight_sum w (fun _ => 1) hout
    simp only [mul_one] at hs
    rw [hs] at hweight
    exact hweight
  have hrows8 : ∀ i, ∑ k, w8 k*g8 k i ≤ 0 := by
    intro i
    have hr := hrows i
    rw [eight_sum w (fun S => growth B r (x S) i) hout] at hr
    exact hr
  let family := (Finset.univ.filter (fun k => 0 < w8 k)).image masks
  have hfamily : family ∈ ProfileACanonical.canonicalFamilies :=
    saturated_local_family w8 g8 (fun k => hw _) hsum8
      (fun k hk i hi => (hphysical (masks k) hk).resident i hi) hescape hrows8
  apply physical_family_exclusion B r q hB hq heq family hfamily w x hw
  · intro mask hm
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hk).2
  · intro S hnot
    by_cases hS : S ∈ selectedCells
    · by_cases hp : 0 < w S
      · rw [selected_cells_image] at hS
        obtain ⟨k,_,heq⟩ := Finset.mem_image.mp hS
        have hk : 0 < w8 k := by simpa only [w8,heq] using hp
        have hm : masks k ∈ family :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩, rfl⟩
        exact False.elim (hnot (masks k) hm heq.symm)
      · exact le_antisymm (le_of_not_gt hp) (hw S)
    · exact hout S hS
  · exact hphysical
  · exact hrows

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- For a single actual invariant probability the support partition,
physical means, strict escape guards and saturated rows now compose without
separately supplied block masses or a manually chosen local family. -/
theorem invariant_escape_exclusion (μ : ProbabilityMeasure X) (v : Fin 6 → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : Interaction) (r q : State) (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hnonneg : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x)*growth B r (fun j => v j (F t x)) i) t)
    (hout : ∀ S, S ∉ selectedCells → InvariantPhysicalMeans.weight μ v S = 0)
    (hescape : ∀ k : Fin 8, 0 < InvariantPhysicalMeans.weight μ v (support (masks k)) →
      0 < growth B r (InvariantPhysicalMeans.faceMean μ v (support (masks k))) (escapeSpecies k))
    (hrows : ∀ i, (∫ x, growth B r (fun j => v j x) i ∂(μ : Measure X)) ≤ 0) : False := by
  apply physical_escape_exclusion B r q hB hq heq
    (InvariantPhysicalMeans.weight μ v) (InvariantPhysicalMeans.faceMean μ v)
    (InvariantPhysicalMeans.weight_nonnegative μ v)
    (by rw [InvariantPhysicalMeans.weights_sum_one]; norm_num) hout
    (conditional_mean_physical μ v F hF h0 hinv B r hnonneg hode) hescape
  intro i
  have hr := hrows i
  change (∫ x, ResidentMeanBridge.affineGrowth B r (fun j => v j x) i ∂(μ : Measure X)) ≤ 0 at hr
  rw [InvariantPhysicalMeans.growth_reconstruction] at hr
  exact hr

#print axioms physical_escape_exclusion
#print axioms invariant_escape_exclusion
end
end Maths.SixSpeciesClassification.ProfileARootApplication
