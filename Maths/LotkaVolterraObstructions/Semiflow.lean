import Maths.LotkaVolterraObstructions.FamilyFlow

/-! The jointly continuous forward semiflow of the actual arbitrary-length
relay family, including the semigroup law and invariance of each support.
The local continuous-dependence proof follows the public six-species GlobalFlow. -/
namespace RelayChain.Family
open Set Filter Topology
noncomputable section

abbrev Orthant (m : ℕ) := {z : State m // 0 ≤ z}
variable {m : ℕ}

def orbit (z : Orthant m) : ℝ → State m := Classical.choose (global_solution z.val z.2)

theorem orbit_zero (z : Orthant m) : orbit z 0 = z.val :=
  (Classical.choose_spec (global_solution z.val z.2)).1

theorem orbit_sol (z : Orthant m) : Solution (orbit z) :=
  (Classical.choose_spec (global_solution z.val z.2)).2.1

theorem orbit_box (z : Orthant m) {t : ℝ} (ht : 0 ≤ t) :
    orbit z t ∈ Icc 0 (upper m (max 3 ‖z.val‖)) :=
  (Classical.choose_spec (global_solution z.val z.2)).2.2.1 t ht

/-- On negative inputs use time zero. The semiflow law concerns nonnegative time. -/
def flow (t : ℝ) (z : Orthant m) : Orthant m :=
  ⟨orbit z (max 0 t), (orbit_box z (le_max_left ..)).1⟩

theorem flow_val {t : ℝ} (ht : 0 ≤ t) (z : Orthant m) :
    (flow t z).val = orbit z t := by simp [flow, max_eq_right ht]

@[simp] theorem flow_zero (z : Orthant m) : flow 0 z = z := by
  exact Subtype.ext ((flow_val le_rfl z).trans (orbit_zero z))

theorem flow_deriv (z : Orthant m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (flow s z).val) (field (flow t z).val) t := by
  rw [flow_val ht.le]
  apply ((orbit_sol z) t ht.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using flow_val hs.le z

theorem flow_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : Orthant m) :
    flow (s+t) z = flow t (flow s z) := by
  let x := fun u => orbit z (s+u)
  have hx : Solution x := by
    intro u hu
    have shift : HasDerivAt (fun v : ℝ => s+v) 1 u := by
      simpa using (hasDerivAt_id u).const_add s
    simpa [x, Function.comp_def] using
      (((orbit_sol z) (s+u) (add_nonneg hs hu)).scomp u shift)
  apply Subtype.ext
  rw [flow_val (add_nonneg hs ht),flow_val ht]
  apply BoxFlow.forward_unique field (smooth_field m) (x := x) hx (orbit_sol _) _ ht
  simp [x, orbit_zero, flow_val hs]

theorem flow_support (z : Orthant m) (t : ℝ) (ht : 0 ≤ t) (i : Species m) :
    ((flow t z).val i = 0 ↔ z.val i = 0) ∧ (0 < (flow t z).val i ↔ 0 < z.val i) := by
  rw [flow_val ht]
  simpa only [orbit_zero] using support (orbit_sol z) i ht

theorem continuous_flow : Continuous (fun p : ℝ × Orthant m => flow p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro p
  let B := 4 + ‖p.2.val‖
  have hB : 3 ≤ B := by dsimp [B]; linarith [norm_nonneg p.2.val]
  let Z := {z : Orthant m | ‖z.val‖ < B}
  let T := |p.1| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hb (z : Orthant m) (hz : z ∈ Z) : z.val ∈ Icc 0 (upper m B) :=
    ⟨z.2, fun i => (show z.val i ≤ ‖z.val i‖ from le_abs_self _).trans
      ((norm_le_pi_norm _ _).trans (le_trans (le_of_lt hz) (upper_ge hB m i)))⟩
  obtain ⟨ψ,K,hψ,hLip⟩ := BoxFlow.box_solutions field (smooth_field m) (upper m B)
    (fun i => (by linarith : 0 ≤ B).trans (upper_ge hB m i))
    (fun y _ i hi => by simp [field, hi]) (upper_inward hB)
  have eqn (z : Orthant m) (hz : z ∈ Z) (t : ℝ) :
      (flow t z).val = ψ z.val (max 0 t) :=
    BoxFlow.forward_unique field (smooth_field m) (orbit_sol z) (hψ _ (hb z hz)).2.1
      ((orbit_zero z).trans (hψ _ (hb z hz)).1.symm) (le_max_left ..)
  let C := Real.toNNReal (Real.exp (K*T))
  have hc : ContinuousOn (fun p : ℝ × Orthant m => (flow p.1 p.2).val) (Iio T ×ˢ Z) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ C
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      rw [eqn z hz t, eqn w hw t]
      have hmax : max 0 t ≤ T := max_le hT.le (le_of_lt ht)
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax K.coe_nonneg)
      dsimp [C]
      rw [max_eq_left (Real.exp_pos _).le, mul_comm]
      exact (hLip z.val w.val (max 0 t) (le_max_left ..)).trans
        (mul_le_mul_of_nonneg_left he dist_nonneg)
    · intro z _ t _
      have hd := orbit_sol z (max 0 t) (le_max_left ..)
      exact (hd.continuousAt.comp (continuousAt_const.max continuousAt_id)).continuousWithinAt
  apply hc.continuousAt
  apply (isOpen_Iio.prod (isOpen_lt continuous_subtype_val.norm continuous_const)).mem_nhds
  exact ⟨by change p.1 < |p.1| + 1; linarith [le_abs_self p.1],
    by change ‖p.2.val‖ < 4+‖p.2.val‖; linarith⟩

end
end RelayChain.Family

#print axioms RelayChain.Family.continuous_flow
#print axioms RelayChain.Family.flow_add
