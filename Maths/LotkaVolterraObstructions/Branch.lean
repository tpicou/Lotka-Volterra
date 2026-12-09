import Maths.LotkaVolterraObstructions.ThreeCore
import Maths.LotkaVolterraObstructions.Connections
import Maths.LotkaVolterraObstructions.BackwardLimit

namespace RelayChain.Branch
open Family ThreeCore Set Filter Metric Topology
noncomputable section

/-- Every bounded resident solution on the negative half-line that stays
uniformly away from the other coordinate hyperplanes is the equilibrium at zero. -/
def ResidentRigid {m : ℕ} (a : State m) (s : Finset (Species m)) : Prop :=
  ∀ y : ℝ → State m, (∀ t, HasDerivAt y (field (y t)) t) →
    (∃ U : State m, ∀ t ≤ 0, y t ∈ Icc 0 U) →
    (∀ t ≤ 0, ∀ i ∈ s, y t i = 0) →
    (∀ t ≤ 0, ∀ i, a i / 2 ≤ y t i) → y 0 = a

theorem complete_deriv {m : ℕ} {x : ℝ → Orthant m}
    (rel : ∀ t, ∀ s ≥ 0, x (t+s) = flow s (x t)) (t : ℝ) :
    HasDerivAt (fun s => (x s).val) (field (x t).val) t := by
  have eqn (u : ℝ) (hu : t-1 < u) : (x u).val = (flow (u-(t-1)) (x (t-1))).val := by
    rw [← rel _ _ (by linarith)]
    congr 2
    ring
  have shift := (hasDerivAt_id t).sub_const (t-1)
  have hd := (flow_deriv (x (t-1)) (show 0 < t-(t-1) by linarith)).scomp t shift
  rw [eqn t (by linarith)]
  apply (by simpa only [one_smul,Function.comp_def,id_eq] using hd : HasDerivAt (fun u => (flow (u-(t-1)) (x (t-1))).val) _ t).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show t-1 < t by linarith)] with u hu using eqn u hu

theorem fixed {m : ℕ} (a : Orthant m) (ha : field a.val = 0) (t : ℝ) (ht : 0 ≤ t) : flow t a = a := by
  apply Subtype.ext
  rw [flow_val ht]
  exact BoxFlow.forward_unique field (smooth_field m) (orbit_sol a) (y := fun _ => a.val)
    (fun s _ => by rw [ha]; exact hasDerivAt_const s _) (orbit_zero a) ht

theorem upper_mono {m : ℕ} {b B : ℝ} (h : b ≤ B) : upper m b ≤ upper m B := by
  intro i
  cases i with
  | inl j => fin_cases j <;> norm_num [upper,lift,boxCore] <;> linarith
  | inr j => norm_num [upper,lift,boxCore]; linarith

end
end RelayChain.Branch
