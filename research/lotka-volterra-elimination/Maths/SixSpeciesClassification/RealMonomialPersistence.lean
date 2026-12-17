import Maths.SixSpeciesClassification.BoundaryRepulsion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Positive real weights suffice for the actual population product and
the compact repeller theorem, including zero initial coordinates. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.RealMonomialPersistence
noncomputable section

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

def value (p : ι → ℝ) (v : ι → X →ᵇ ℝ) (x : X) : ℝ :=
  ∏ i, (v i x) ^ p i

theorem continuous_value (p : ι → ℝ) (hp : ∀ i, 0 < p i) (v : ι → X →ᵇ ℝ) :
    Continuous (value p v) :=
  continuous_finsetProd _ (fun i _ =>
    (Real.continuous_rpow_const (hp i).le).comp (v i).continuous)

theorem value_nonnegative (p : ι → ℝ) (v : ι → X →ᵇ ℝ)
    (hn : ∀ i x, 0 ≤ v i x) (x : X) : 0 ≤ value p v x :=
  Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hn i x) _)

theorem value_positive (p : ι → ℝ) (v : ι → X →ᵇ ℝ) (x : X)
    (hx : ∀ i, 0 < v i x) : 0 < value p v x :=
  Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hx i) _)

theorem value_eq_zero_iff (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (v : ι → X →ᵇ ℝ) (hn : ∀ i x, 0 ≤ v i x) (x : X) :
    value p v x = 0 ↔ ∃ i, v i x = 0 := by
  classical
  simp only [value, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  exact exists_congr (fun i => Real.rpow_eq_zero (hn i x) (hp i).ne')

/-- The scalar ODE gives the exact real-weighted population multiplier;
nonnegative initial values include all boundary states. -/
theorem evolution (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x) (p : ι → ℝ) (v g : ι → X →ᵇ ℝ)
    (hn : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t)
    (t : ℝ) (ht : 0 ≤ t) (x : X) :
    value p v (F t x) = value p v x *
      Real.exp (∫ s in (0:ℝ)..t, ∑ i, p i * g i (F s x)) := by
  have path (i : ι) : Continuous fun s => v i (F s x) :=
    (v i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
  have rate (i : ι) : Continuous fun s => g i (F s x) :=
    (g i).continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
  have hi (i : ι) : IntervalIntegrable (fun s => p i * g i (F s x)) volume 0 t :=
    (continuous_const.mul (rate i)).intervalIntegrable ..
  rw [value, value, intervalIntegral.integral_finsetSum (fun i _ => hi i),
    Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have he := TerminalTrap.coordinate_evolution (fun s => v i (F s x))
    (fun s => g i (F s x)) (path i) (rate i) ht (fun s hs => hode i x s hs.1)
  rw [h0] at he
  rw [he, Real.mul_rpow (hn i x) (Real.exp_pos _).le,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    intervalIntegral.integral_const_mul, mul_comm (p i)]

variable [CompactSpace X]

/-- A positive block on the zero boundary yields a uniform eventual
lower bound for the real weighted product. -/
theorem persistence_of_boundary_block (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (v g : ι → X →ᵇ ℝ)
    (hn : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * g i (F t x)) t)
    {T : ℝ} (hT : 0 < T)
    (block : ∀ x, (∃ i, v i x = 0) →
      0 < ∫ s in (0:ℝ)..T, ∑ i, p i * g i (F s x)) :
    ∃ δ > (0:ℝ), ∀ x, (∀ i, 0 < v i x) →
      ∀ᶠ t : ℝ in atTop, δ ≤ value p v (F t x) := by
  let G : X →ᵇ ℝ := ∑ i, p i • g i
  have hG (x : X) : G x = ∑ i, p i * g i x := by simp [G]
  obtain ⟨δ,hδ,hbound⟩ := BoundaryRepulsion.flow_persistence_of_boundary_block
    F hF h0 hadd (value p v) (continuous_value p hp v) (value_nonnegative p v hn) G
    (by intro t ht x; simpa only [hG] using evolution F hF h0 p v g hn hode t ht x)
    hT (by intro x hx; simpa only [hG] using block x ((value_eq_zero_iff p hp v hn x).mp hx))
  exact ⟨δ,hδ,fun x hx => hbound x (value_positive p v x hx)⟩

/-- Compactness turns a positive product lower bound into a common
strictly positive coordinate lower bound. -/
theorem coordinates_of_value [Nonempty ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (v : ι → X →ᵇ ℝ) (hn : ∀ i x, 0 ≤ v i x) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ x, η ≤ value p v x → ∀ i, δ ≤ v i x := by
  classical
  have hc : IsCompact {x | η ≤ value p v x} :=
    (isClosed_le continuous_const (continuous_value p hp v)).isCompact
  have hpos (i : ι) (x : X) (hx : η ≤ value p v x) : 0 < v i x := by
    apply lt_of_le_of_ne (hn i x)
    intro heq
    have hz := (value_eq_zero_iff p hp v hn x).mpr ⟨i,heq.symm⟩
    linarith
  choose d hd hbound using fun i => hc.exists_forall_le' (v i).continuous.continuousOn
    (a := (0:ℝ)) (fun x hx => hpos i x hx)
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hd i)
  exact ⟨δ,hδ,fun x hx i => (Finset.inf'_le d (Finset.mem_univ i)).trans (hbound i x hx)⟩

end
end Maths.SixSpeciesClassification.RealMonomialPersistence
