import Maths.LotkaVolterraObstructions.BoundarySupports
import Maths.SixSpeciesClassification.InvariantPhysicalMeans

/-! A uniform bound on actual transverse growth under every stationary law
of a compact protected boundary family. Exact support conditioning allows
a stationary law to give positive mass to several different faces. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace RelayChain.BoundaryMeasures
open Family BoundarySupports
open Maths.SixSpeciesClassification
open ResidentMeanBridge InvariantSupportPartition InvariantPhysicalMeans
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X] {m : ℕ}

private abbrev B (m : ℕ) (i j : Species m) : ℝ := interaction i j
private abbrev r (m : ℕ) (i : Species m) : ℝ := intrinsic m i

private theorem affine_rate (x : State m) (i : Species m) :
    affineGrowth (B m) (r m) x i = rate x i := (rate_matrix x i).symm

/-- The normalized conditional population mean of each positive-mass cell
is exactly one of the four lifted nodes. -/
theorem mean_on_protected_cell (μ : ProbabilityMeasure X) (v : Species m → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (ode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (field (fun j => v j (F t x)) i) t)
    (hn : ∀ i x, 0 ≤ v i x) (hone : ∀ x, 0 < v (.inl 0) x)
    (hz : ∀ j x, 0 < v (.inr j) x)
    (hR : ∀ x, 0 < v (.inl 1) x + v (.inl 2) x)
    (hS : ∀ x, 0 < v (.inl 2) x + v (.inl 3) x + v (.inl 4) x)
    (bd : ∀ x, ∃ i, v i x = 0)
    (S : Finset (Species m)) (hpos : 0 < weight μ v S) :
    ∃ k, faceMean μ v S = node m k := by
  obtain ⟨hp,ha⟩ := physical_face_mean μ v F hF h0 hinv (B m) (r m) (fun _ => 1)
    (fun _ => zero_lt_one) hn (by simpa only [one_mul, affine_rate, field] using ode) S hpos
  have hmass : 0 < (μ : Measure X) ((supportPartition v).cell S) :=
    (real_mass_pos_iff (μ : Measure X) (supportPartition v) S).mp hpos
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hmass.ne'
  have n (i : Species m) : 0 ≤ faceMean μ v S i := by
    by_cases hi : i ∈ S
    · exact (hp i hi).1.le
    · exact (ha i hi).ge
  have p (i : Species m) (h : 0 < v i x) := (hp i ((hx i).mpr h)).1
  have e (i : Species m) : field (faceMean μ v S) i = 0 := by
    unfold field
    by_cases hi : i ∈ S
    · rw [← affine_rate, (hp i hi).2, mul_zero]
    · rw [ha i hi, zero_mul]
  apply protected_boundary_equilibrium _ n (p _ (hone x)) (fun j => p _ (hz j x)) _ _ _ e
  · rcases lt_or_ge 0 (v (.inl 1) x) with h | h
    · linarith only [p _ h, n (.inl 2)]
    · have h' : 0 < v (.inl 2) x := by linarith only [hR x,h]
      linarith only [p _ h', n (.inl 1)]
  · rcases lt_or_ge 0 (v (.inl 2) x) with h | h
    · linarith only [p _ h, n (.inl 3), n (.inl 4)]
    rcases lt_or_ge 0 (v (.inl 3) x) with h' | h'
    · linarith only [p _ h', n (.inl 2), n (.inl 4)]
    · have h'' : 0 < v (.inl 4) x := by linarith only [h,h',hS x]
      linarith only [p _ h'', n (.inl 2), n (.inl 3)]
  · obtain ⟨i,hi⟩ := bd x
    exact ⟨i, ha i (fun hmem => ((hx i).mp hmem).ne' hi)⟩

/-- Every invariant boundary probability has integrated transverse growth
at most -1/3, including mixtures between distinct supports and every relay length. -/
theorem mean_margin (μ : ProbabilityMeasure X) (v : Species m → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (ode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (field (fun j => v j (F t x)) i) t)
    (hn : ∀ i x, 0 ≤ v i x) (hone : ∀ x, 0 < v (.inl 0) x)
    (hz : ∀ j x, 0 < v (.inr j) x)
    (hR : ∀ x, 0 < v (.inl 1) x + v (.inl 2) x)
    (hS : ∀ x, 0 < v (.inl 2) x + v (.inl 3) x + v (.inl 4) x)
    (bd : ∀ x, ∃ i, v i x = 0) :
    (∫ x, transverse (fun i => v i x) ∂(μ : Measure X)) ≤ -1/3 := by
  have hint (i : Species m) : Integrable (fun x => rate (fun j => v j x) i) (μ : Measure X) := by
    have h := (rateFunction (B m) (r m) v i).integrable (μ : Measure X)
    change Integrable (fun x => rateFunction (B m) (r m) v i x) _ at h
    simpa only [rateFunction_apply, affine_rate] using h
  have hrec (i : Species m) := growth_reconstruction μ v (B m) (r m) i
  simp only [affine_rate] at hrec
  have hmix : (∫ x, transverse (fun i => v i x) ∂(μ : Measure X)) =
      ∑ S, weight μ v S * transverse (faceMean μ v S) := by
    unfold transverse
    rw [integral_finsetSum _ (fun j _ => (hint (.inl (invader j))).mul_const (weights j))]
    simp_rw [integral_mul_const, hrec, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hmix]
  calc
    _ ≤ ∑ S, weight μ v S * (-1/3) := by
      apply Finset.sum_le_sum
      intro S _
      rcases (weight_nonnegative μ v S).eq_or_lt with hw | hw
      · simp [← hw]
      · obtain ⟨k,hk⟩ := mean_on_protected_cell μ v F hF h0 hinv ode hn hone hz hR hS bd S hw
        apply mul_le_mul_of_nonneg_left _ hw.le
        rw [hk]
        change (∑ j, characteristic m k j * weights j) ≤ _
        rw [attraction_margins]
        fin_cases k <;> norm_num
    _ = _ := by rw [← Finset.sum_mul, weights_sum_one, one_mul]

end
end RelayChain.BoundaryMeasures

#print axioms RelayChain.BoundaryMeasures.mean_on_protected_cell
#print axioms RelayChain.BoundaryMeasures.mean_margin
