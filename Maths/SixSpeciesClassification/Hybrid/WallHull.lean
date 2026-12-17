import Maths.SixSpeciesClassification.Hybrid.WallCore
import Maths.SixSpeciesClassification.CondensedBoundaryLocalization

/-! An invariant law can be carried by the one-step flow hull rather
than by the sampled chain. Recurrence first locates a hull point in an
ambient carrier. Advancing to the next sample shows that the same
carrier is occupied on the sampled set. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallHull

open Maths.Counterexample Set Filter Function Topology MeasureTheory
open CompactBoxFlow (Box)
open ProfileACompactFlow (vectorField)
open ProfileAAmbientConnections (Patch)

noncomputable section

variable {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (vectorField B r) U}

/-- The map π may, for instance, forget the wall and face restrictions.
Only the time-one map on Y needs to be measure preserving. -/
theorem ae_occupied (D : Patch B r U model) (A : Set (Box U))
    (fixed : model.flow 1 '' A = A)
    (endpoints : ∀ p : ℝ → Box U,
      (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) → p 0 ∈ A →
      ∃ a b : Fin 64, Tendsto p atBot (𝓝ˢ (D.carrier a)) ∧
        Tendsto p atTop (𝓝ˢ (D.carrier b)))
    {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (π : Y → Box U) (hπ : Continuous π)
    (f : Y → Y) (step : ∀ y, π (f y) = model.flow 1 (π y))
    (μ : Measure Y) [IsFiniteMeasure μ] (inv : MeasurePreserving f μ μ)
    (carry : ∀ᵐ y ∂μ, π y ∈ CompactFlowHull.hull model.flow 1 A) :
    ∀ᵐ y ∂μ, ∃ b : Fin 64, π y ∈ D.carrier b ∧ (A ∩ D.carrier b).Nonempty := by
  let H := CompactFlowHull.hull model.flow 1 A
  have invH : ∀ s ≥ 0, model.flow s '' H = H :=
    CompactFlowHull.invariant model.flow model.zero model.add zero_lt_one fixed
  filter_upwards [carry, inv.conservative.ae_frequently_mem_of_mem_nhds] with y hy recurrent
  obtain ⟨t,ht,x,hx,hxy⟩ := hy
  have hxH : x ∈ H := ⟨0,⟨le_rfl,zero_le_one⟩,x,hx,model.zero x⟩
  obtain ⟨p,_,hp,_,complete⟩ := CompactInvariantModel.model_complete_path
    (vectorField B r) (ProfileACompactFlow.smooth_vectorField B r) U model H invH x hxH
  obtain ⟨_,b,_,future⟩ := endpoints p complete (by rwa [hp])
  have samples (n : ℕ) : π (f^[n] y) = p (t+(n:ℝ)) := by
    induction n with
    | zero =>
      change π y = p (t+((0 : ℕ) : ℝ))
      rw [Nat.cast_zero,add_zero,← hxy,← hp,complete 0 t ht.1,zero_add]
    | succ n ih =>
      rw [iterate_succ_apply',step,ih,complete _ 1 zero_le_one,Nat.cast_succ,add_assoc]
  have shift : Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c : ℝ))]
      with n hn using hn.trans (le_add_of_nonneg_left ht.1)
  have here : π y ∈ D.carrier b := by
    by_contra outside
    obtain ⟨V,Z,hV,hZ,hyV,hbZ,sep⟩ := normal_separation
      (isClosed_singleton (X := Box U) (x := π y)) (D.compact b).isClosed
      (disjoint_singleton_left.mpr outside)
    have returns := recurrent (π ⁻¹' V)
      ((hV.preimage hπ).mem_nhds (show y ∈ π ⁻¹' V from hyV (mem_singleton (π y))))
    have tends := (future.comp shift).eventually (hZ.mem_nhdsSet.mpr hbZ)
    obtain ⟨n,hu,hv⟩ := (returns.and_eventually tends).exists
    have visit : π (f^[n] y) ∈ V := hu
    rw [samples n] at visit
    exact Set.disjoint_left.mp sep visit hv
  have remain : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have atSample : model.flow (1-t) (π y) ∈ D.carrier b :=
    D.invariant b _ remain ▸ mem_image_of_mem (model.flow (1-t)) here
  rw [← hxy,model.add _ remain _ ht.1,show t+(1-t) = 1 by linarith] at atSample
  exact ⟨b,here,model.flow 1 x,fixed ▸ mem_image_of_mem (model.flow 1) hx,atSample⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let axs ← Lean.collectAxioms ``ae_occupied
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in ae_occupied"
  logInfo s!"AUDIT ae_occupied: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallHull
