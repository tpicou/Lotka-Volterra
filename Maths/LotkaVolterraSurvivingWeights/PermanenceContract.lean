import Maths.LotkaVolterraSurvivingWeights.JansenPermanence
import Maths.LotkaVolterra.ForwardSolutions

namespace Maths.LotkaVolterraRelayReduction.JansenPermanence
open Set Filter
open Maths.SixSpeciesClassification.ResidentMeanBridge
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The paper's Jansen hypotheses give the common permanence conclusion.
The supplied classical solution need only be differentiable for positive
times. Its extension has the same forward values and the initial tangent. -/
theorem jansen_common (A : I → I → ℝ) (r w : I → ℝ) (hn : ∀ i, 0 ≤ w i)
    (inv : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
      (∀ i, x i * affineGrowth A r x i = 0) → 0 < ∑ i, w i * affineGrowth A r x i)
    (global : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → ∃ x, Trajectory A r x ∧ x 0 = y)
    (M : ℝ) (hM : 0 ≤ M)
    (bounded : ∀ x, Trajectory A r x → (∀ i, 0 ≤ x 0 i) → ∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ M) :
    Maths.LotkaVolterra.Permanent A r := by
  obtain ⟨C,hC,pos,contains,absorbs⟩ := jansen A r w hn inv global M hM bounded
  obtain ⟨x,_,_,event⟩ := contains (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨t,ht⟩ := event.exists
  choose a ha least using fun i : I => hC.exists_isMinOn (show C.Nonempty from ⟨x t,ht⟩)
    (continuous_apply i).continuousOn
  obtain ⟨l,u,hl,hu,box⟩ := Maths.LotkaVolterra.common_box (fun i => a i i) (fun _ => M)
    (fun i => pos (ha i) i)
  refine ⟨?_,l,u,hl,hu,?_⟩
  · intro z hz
    obtain ⟨v,sol,v0⟩ := global z (fun i => (hz i).le)
    obtain ⟨y,ys,agree⟩ := Maths.LotkaVolterra.extend_forward sol.1
      (fun t ht => hasDerivAt_pi.mp (sol.2 t ht))
    have y0 := (agree 0 le_rfl).trans v0
    exact ⟨y,y0,ys,fun _ ht i => Maths.LotkaVolterra.solution_positive ys (y0 ▸ hz) ht i⟩
  · intro y hy sol
    have tr : Trajectory A r y := ⟨fun t ht => (hasDerivAt_pi.mpr (sol t ht)).continuousAt.continuousWithinAt,
      fun t ht => hasDerivAt_pi.mpr (sol t ht.le)⟩
    filter_upwards [absorbs y tr hy,bounded y tr (fun i => (hy i).le)] with t inC upper i
    exact ⟨(box i).1.trans (least i inC),(upper i).trans (box i).2⟩

end Maths.LotkaVolterraRelayReduction.JansenPermanence
