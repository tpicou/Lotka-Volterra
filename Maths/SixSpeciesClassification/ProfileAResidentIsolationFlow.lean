import Maths.SixSpeciesClassification.ProfileAResidentIsolation
import Maths.SixSpeciesClassification.ProfileACompactFlow

/-! Apply actual resident-tube isolation directly to complete paths of the
constructed compact box model. No globally invertible flow is assumed. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.ProfileAResidentIsolationFlow
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ActualCorrectedProduct
noncomputable section

/-- The complete-path relation transports the positive-time model ODE to
every real time, by starting one unit earlier. -/
theorem complete_path_ode (B : Interaction) (r upper : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper)
    (path : ℝ → CompactBoxFlow.Box upper)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s)) :
    CompleteLV B r (fun t => (path t).val) := by
  intro i t
  let base := path (t-1)
  have timepos : 0 < t-(t-1) := by linarith
  have current : model.flow (t-(t-1)) base = path t := by
    rw [show base = path (t-1) from rfl,complete _ _ timepos.le]
    congr 1
    ring
  have near : (fun s => (path s).val) =ᶠ[𝓝 t]
      (fun s => (model.flow (s-(t-1)) base).val) := by
    filter_upwards [eventually_gt_nhds (show t-1<t by linarith)] with s hs
    rw [show base = path (t-1) from rfl,complete _ _ (by linarith : 0 ≤ s-(t-1))]
    congr 2
    ring
  have shift : HasDerivAt (fun s : ℝ => s-(t-1)) (1:ℝ) t :=
    (hasDerivAt_id t).sub_const (t-1)
  have deriv := (model.deriv base (t-(t-1)) timepos).scomp t shift
  have actual : HasDerivAt (fun s => (path s).val)
      (ProfileACompactFlow.vectorField B r (path t).val) t := by
    apply (HasDerivAt.congr_of_eventuallyEq _ near)
    simpa only [Function.comp_def,one_smul,current] using deriv
  exact hasDerivAt_pi.mp actual i

/-- Complete paths of the actual compact model trapped in a uniformly
resident, sufficiently narrow outsider tube have no outsiders at any time.
The cap is chosen before the resident floor and before the model/box. -/
theorem exists_model_tube (B : Interaction) (r : State)
    (hB : RealizesCanonical B) (I : Face) :
    ∃ ε > (0:ℝ), ∀ d : ℝ, 0 < d → ∀ upper : State,
      ∀ model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) upper,
      ∀ path : ℝ → CompactBoxFlow.Box upper,
      (∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s)) →
      (∀ t j, j ∈ I → d ≤ (path t).val j) →
      (∀ t k, k ∉ I → (path t).val k ≤ ε) →
      ∀ t k, k ∉ I → (path t).val k = 0 := by
  obtain ⟨ε,hε,isolate⟩ := ProfileAResidentIsolation.exists_isolating_tube B r hB I
  refine ⟨ε,hε,fun d hd upper model path complete floor cap => ?_⟩
  exact isolate d hd upper (fun t => (path t).val)
    (complete_path_ode B r upper model path complete)
    (fun t i => ⟨(path t).property.1 i,(path t).property.2 i⟩) floor cap

end
end Maths.SixSpeciesClassification.ProfileAResidentIsolationFlow
