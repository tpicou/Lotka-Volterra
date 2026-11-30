import Maths.SixSpeciesClassification.LocalBoundaryRepulsion
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A strict multiplicative Lyapunov function on a compact tube excludes
positive complete trajectories confined to that tube. This is the
analytic ingredient for zero-invasion-rate resident-set isolation. -/

open Set Filter Topology

namespace Maths.SixSpeciesClassification.CompactStrictDecay
noncomputable section

/-- If the multiplicative rate is strictly negative wherever the
abundance is positive, no positive complete trajectory can stay in the
compact phase space. No global inverse flow is assumed. -/
theorem no_complete_positive_path {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (V g : X → ℝ) (hV : Continuous V) (hg : Continuous g)
    (strict : ∀ x, 0 < V x → g x < 0)
    (path : ℝ → X) (positive : ∀ t, 0 < V (path t))
    (ode : ∀ t, HasDerivAt (fun s => V (path s)) (V (path t) * g (path t)) t) :
    False := by
  let w := fun t => V (path t)
  have anti : Antitone w := antitone_of_hasDerivAt_nonpos ode
    (fun t => (mul_neg_of_pos_of_neg (positive t) (strict _ (positive t))).le)
  have hK : IsCompact {x | w 0 ≤ V x} := (isClosed_le continuous_const hV).isCompact
  obtain ⟨a,ha,hbound⟩ := hK.exists_forall_le' hg.neg.continuousOn
    (a := (0:ℝ)) (fun x hx => neg_pos.mpr (strict x ((positive 0).trans_le hx)))
  have past (t : ℝ) (ht : t ≤ 0) : w 0 ≤ w t := anti ht
  have rate_bound (t : ℝ) (ht : t ≤ 0) : g (path t) ≤ -a := by
    have h := hbound (path t) (past t ht)
    change a ≤ -(g (path t)) at h
    linarith
  have derivative_bound (t : ℝ) (ht : t ≤ 0) : deriv w t ≤ -a * w 0 := by
    rw [(ode t).deriv]
    have hrate := rate_bound t ht
    have hw := past t ht
    have hp := positive t
    change 0 < w t at hp
    change w t * g (path t) ≤ -a * w 0
    nlinarith
  obtain ⟨C,hC⟩ := (isCompact_range hV).bddAbove
  have hC0 : w 0 ≤ C := hC (mem_range_self _)
  let t := -((C-w 0+1)/(a*w 0))
  have hden : 0 < a*w 0 := mul_pos ha (positive 0)
  have ht : t ≤ 0 := neg_nonpos.mpr (div_nonneg (by linarith) hden.le)
  have estimate := (convex_Iic (0:ℝ)).image_sub_le_mul_sub_of_deriv_le
    (fun s _ => (ode s).continuousAt.continuousWithinAt)
    (fun s _ => (ode s).differentiableAt.differentiableWithinAt)
    (fun s hs => derivative_bound s
      ((interior_subset : interior (Iic (0:ℝ)) ⊆ Iic 0) hs)) t ht 0 (by simp) ht
  have hCt : w t ≤ C := hC (mem_range_self _)
  have identity : (-a*w 0)*(0-t) = -(C-w 0+1) := by
    have hw0 : w 0 ≠ 0 := (positive 0).ne'
    dsimp [t]
    field_simp [ha.ne', hw0]
    ring
  rw [identity] at estimate
  change w 0-w t ≤ -(C-w 0+1) at estimate
  linarith

end
end Maths.SixSpeciesClassification.CompactStrictDecay
