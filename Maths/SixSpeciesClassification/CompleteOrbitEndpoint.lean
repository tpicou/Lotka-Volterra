import Maths.SixSpeciesClassification.LocalBoundaryRepulsion

/-! Weak endpoint growth signs for complete bounded trajectories.

The backward statement needs only a complete trajectory, not a globally
invertible semiflow. Resident sets and their endpoint limits are inputs;
this module does not construct a Morse decomposition. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.CompleteOrbitEndpoint
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A negative finite growth block on a compact set prevents a bounded
complete trajectory with positive abundance from approaching it in the
past. This is the weak gained-rate direction of an invasion-graph edge. -/
theorem not_tendsto_backward_of_negative_block
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F))
    (V : X → ℝ) (hV : Continuous V) (g : X →ᵇ ℝ)
    (evolve : ∀ t ≥ 0, ∀ x, V (F t x) = V x *
      Real.exp (∫ s in (0:ℝ)..t, g (F s x)))
    {M : Set X} (hM : IsCompact M) {T : ℝ} (hT : 0 < T)
    (block : ∀ z ∈ M, (∫ t in (0:ℝ)..T, g (F t z)) < 0)
    (path : ℝ → X) (complete : ∀ t, F T (path t) = path (t+T))
    (positive : ∀ t, 0 < V (path t)) :
    ¬ Tendsto path atBot (𝓝ˢ M) := by
  intro approach
  let a := fun z => Real.exp (-(∫ t in (0:ℝ)..T, g (F t z)))
  have ha : Continuous a := Real.continuous_exp.comp
    (BoundaryRepulsion.continuous_orbit_integral F hF g g.continuous hT.le).neg
  have expand : ∀ z ∈ M, 1 < a z := by
    intro z hz
    exact Real.one_lt_exp_iff.mpr (neg_pos.mpr (block z hz))
  obtain ⟨c,hc,hbound⟩ := hM.exists_forall_le' ha.continuousOn expand
  let q := (c+1)/2
  have hq : 1 < q := by dsimp [q]; linarith
  have near : {z | q < a z} ∈ 𝓝ˢ M :=
    (isOpen_lt continuous_const ha).mem_nhdsSet.mpr (by
      intro z hz
      have := hbound z hz
      change q < a z
      dsimp [q]
      linarith)
  let times := fun n : ℕ => -((n:ℝ)*T)
  have ht : Tendsto times atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  have ht_succ : Tendsto (fun n : ℕ => times (n+1)) atTop atBot :=
    ht.comp (tendsto_add_atTop_nat 1)
  have relation (n : ℕ) :
      V (path (times (n+1))) = a (path (times (n+1))) * V (path (times n)) := by
    have time_eq : times (n+1)+T = times n := by
      dsimp [times]
      push_cast
      ring
    have ev := evolve T hT.le (path (times (n+1)))
    rw [complete, time_eq] at ev
    rw [ev]
    dsimp [a]
    rw [← mul_assoc, mul_comm (Real.exp _) (V _), mul_assoc,
      ← Real.exp_add]
    simp
  obtain ⟨C,hC⟩ := (isCompact_range hV).bddAbove
  apply LocalBoundaryRepulsion.bounded_sequence_no_eventual_expansion
    (fun n => V (path (times n))) (fun n => positive _)
    ⟨C,fun n => hC (mem_range_self _)⟩ hq
  filter_upwards [(approach.comp ht_succ).eventually near] with n hn
  rw [relation]
  exact mul_le_mul_of_nonneg_right hn.le (positive _).le

end
end Maths.SixSpeciesClassification.CompleteOrbitEndpoint
