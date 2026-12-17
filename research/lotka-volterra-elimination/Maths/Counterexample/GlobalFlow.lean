import Maths.Counterexample.Trajectories
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue

/-! Global forward existence and finite-time dependence for the six-species system.
Globally truncate the field to a rectangular box, solve that bounded Lipschitz
equation on arbitrarily large intervals, then use scalar boundary estimates in
each coordinate to remove the truncation on the whole forward half-line. -/
namespace Maths.Counterexample
open Set Filter Metric Topology
open scoped NNReal
noncomputable section

private theorem bounded_lipschitz_trajectory (F : State → State) (K L : ℝ≥0)
    (hk : LipschitzWith K F) (hL : ∀ u, ‖F u‖ ≤ L) (z : State) :
    ∃ x : ℝ → State, x 0 = z ∧ ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t := by
  have single (T : ℝ) (hT : 0 < T) :
      ∃ y : ℝ → State, y 0 = z ∧ ∀ t ∈ Ioo (-1) T, HasDerivAt y (F (y t)) t := by
    let o : Icc (-1 : ℝ) T := ⟨0, by constructor <;> linarith⟩
    let a : ℝ≥0 := L * Real.toNNReal (max T 1)
    have hp : IsPicardLindelof (fun _ => F) o z a 0 L K := by
      constructor
      · exact fun _ _ => hk.lipschitzOnWith
      · exact fun _ _ => continuousOn_const
      · exact fun _ _ u _ => hL u
      · simp [o,a,Real.toNNReal_of_nonneg (le_trans zero_le_one (le_max_right T 1))]
    obtain ⟨y, hy, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y, hy, fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  let T (t : ℝ) := |t| + 1
  have hT (t : ℝ) : 0 < T t := by dsimp [T]; positivity
  choose y hy hd using fun t => single (T t) (hT t)
  let x := fun t => y t t
  have eqn (s t : ℝ) (hs : s ∈ Ioo (-1) (T t)) : x s = y t s := by
    let b := min (T s) (T t)
    have ht : (0 : ℝ) ∈ Ioo (-1) b := ⟨by norm_num, lt_min (hT s) (hT t)⟩
    have h1 : s < T s := by dsimp [T]; linarith [le_abs_self s]
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => Set.univ)
      (fun _ _ => hk.lipschitzOnWith) ht
      (fun u hu => ⟨hd s u ⟨hu.1,hu.2.trans_le (min_le_left ..)⟩, trivial⟩)
      (fun u hu => ⟨hd t u ⟨hu.1,hu.2.trans_le (min_le_right ..)⟩, trivial⟩)
      ((hy s).trans (hy t).symm) ⟨hs.1,lt_min h1 hs.2⟩
  refine ⟨x, hy 0, fun t ht => ?_⟩
  have h : t ∈ Ioo (-1) (T t) := by
    exact ⟨by linarith, by dsimp [T]; linarith [le_abs_self t]⟩
  have he : x =ᶠ[𝓝 t] y t := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs using eqn s t hs
  exact (hd t t h).congr_of_eventuallyEq he

def upperBox (B : ℝ) : State := ![21*B,16*B,B,B,201*B,200*B]
def clamp (U x : State) : State := fun i => max 0 (min (U i) (x i))

private theorem upper_box (B : ℝ) (hB : 4 ≤ B) (i : Fin 6) : B ≤ upperBox B i := by
  fin_cases i <;> norm_num [upperBox] <;> linarith

private theorem clamp_mem {U : State} (hU : 0 ≤ U) (x : State) :
    clamp U x ∈ Icc 0 U := by
  exact ⟨fun i => le_max_left .., fun i => max_le (hU i) (min_le_left ..)⟩

private theorem clamp_eq {x U : State} (h : x ∈ Icc 0 U) : clamp U x = x := by
  funext i
  exact (congrArg (max 0) (min_eq_right (h.2 i))).trans (max_eq_right (h.1 i))

private theorem clamp_lipschitz (U : State) : LipschitzWith 1 (clamp U) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  have h : LipschitzWith 1 (fun u : ℝ => max 0 (min (U i) u)) :=
    (LipschitzWith.id.const_min _).const_max _
  exact (by simpa only [clamp, NNReal.coe_one, one_mul] using h.dist_le_mul (x i) (y i) :
    dist (clamp U x i) (clamp U y i) ≤ dist (x i) (y i)) |>.trans (dist_le_pi_dist x y i)

private theorem inward_top {B : ℝ} (hB : 4 ≤ B) {y : State}
    (hy : y ∈ Icc 0 (upperBox B)) (i : Fin 6) (hi : y i = upperBox B i) :
    field y i ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (hy.1 i)
  have b1 := hy.2 0
  have b2 := hy.2 1
  have b3 := hy.2 2
  have b4 := hy.2 3
  have b6 := hy.2 5
  have n1 : 0 ≤ y 0 := hy.1 0
  have n5 : 0 ≤ y 4 := hy.1 4
  fin_cases i <;> norm_num [growth, upperBox] at * <;> linarith

/-- A differentiable scalar trajectory cannot climb past a level if its
derivative is nonpositive everywhere above that level. -/
private theorem scalar_barrier {u du : ℝ → ℝ} {c : ℝ}
    (hd : ∀ s, 0 ≤ s → HasDerivAt u (du s) s) (h0 : u 0 ≤ c)
    (hn : ∀ s, 0 ≤ s → c ≤ u s → du s ≤ 0) (t : ℝ) (ht : 0 ≤ t) : u t ≤ c := by
  by_contra! h
  let ε := (u t - c)/(2*(t+1))
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by linarith)
  have hf := image_le_of_deriv_right_lt_deriv_boundary (f := u) (f' := du) (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt)
    (B := fun s => c + ε*s) (B' := fun _ => ε)
    (by simpa using h0)
    (fun s => by simpa using ((hasDerivAt_id s).const_mul ε).const_add c)
    (fun s hs heq => lt_of_le_of_lt (hn s hs.1 (by rw [heq]; nlinarith [mul_nonneg he.le hs.1])) he)
    (x := t) ⟨ht, le_rfl⟩
  have hid : ε*(2*(t+1)) = u t-c := by dsimp [ε]; field_simp
  linarith

theorem box_flow (B : ℝ) (hB : 4 ≤ B) :
    ∃ flow : State → ℝ → State, ∃ K : ℝ≥0,
      (∀ z ∈ Icc 0 (upperBox B), flow z 0 = z ∧ ForwardSolution (flow z) ∧
        ∀ t, 0 ≤ t → flow z t ∈ Icc 0 (upperBox B)) ∧
      ∀ z w t, 0 ≤ t → dist (flow z t) (flow w t) ≤ dist z w * Real.exp (K*t) := by
  let U := upperBox B
  have hU : (0 : State) ≤ U := fun i => by
    change (0:ℝ) ≤ upperBox B i
    linarith [upper_box B hB i]
  let F := fun y => field (clamp U y)
  obtain ⟨K,hK⟩ := smooth_field.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc (0 : State) U) isCompact_Icc
  have hLip : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hK.dist_le_mul _ (clamp_mem hU x) _ (clamp_mem hU y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using (clamp_lipschitz U).dist_le_mul x y) K.coe_nonneg)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : State) U) smooth_field.continuous.continuousOn
  choose flow h0 hd using fun z => bounded_lipschitz_trajectory F K (Real.toNNReal M) hLip
    (fun y => (hM _ (clamp_mem hU y)).trans (Real.le_coe_toNNReal _)) z
  have coord (z : State) (i : Fin 6) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => flow z s i) (F (flow z t) i) t :=
    (ContinuousLinearMap.proj i : State →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd z t ht)
  have box (z : State) (hz : z ∈ Icc 0 U) (t : ℝ) (ht : 0 ≤ t) : flow z t ∈ Icc 0 U := by
    constructor
    · intro i
      have a : -(flow z t i) ≤ 0 := scalar_barrier (c := 0)
        (fun s hs => (coord z i s hs).neg) (by
          change -(flow z 0 i) ≤ 0
          rw [h0]
          exact neg_nonpos.mpr (hz.1 i))
        (fun s _ hs => by
          change 0 ≤ -(flow z s i) at hs
          have h : clamp U (flow z s) i = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
          simp [F,field,h]) t ht
      change (0:ℝ) ≤ flow z t i
      linarith
    · intro i
      apply scalar_barrier (coord z i) (by rw [h0]; exact hz.2 i) _ t ht
      intro s _ hs
      apply inward_top hB (clamp_mem hU _) i
      exact (congrArg (max 0) (min_eq_left hs)).trans (max_eq_right (hU i))
  refine ⟨flow,K,⟨fun z hz => ⟨h0 z, ?_, box z hz⟩, ?_⟩⟩
  · intro t ht i
    simpa [F,clamp_eq (box z hz t ht)] using coord z i t ht
  · intro z w t ht
    have h := dist_le_of_trajectories_ODE (v := fun _ => F) (a := 0) (b := t)
      (fun _ => hLip) (fun s hs => (hd z s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd z s hs.1).hasDerivWithinAt)
      (fun s hs => (hd w s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd w s hs.1).hasDerivWithinAt)
      (show dist (flow z 0) (flow w 0) ≤ dist z w by rw [h0,h0]) t ⟨ht,le_rfl⟩
    simpa using h

theorem global_forward_solution (z : State) (hz : 0 ≤ z) :
    ∃ x : ℝ → State, x 0 = z ∧ ForwardSolution x := by
  let B := max 4 ‖z‖
  have hB : 4 ≤ B := le_max_left ..
  obtain ⟨flow,_,h,_⟩ := box_flow B hB
  have hsub : z ≤ upperBox B := fun i => calc
    z i ≤ ‖z i‖ := le_abs_self _
    _ ≤ ‖z‖ := norm_le_pi_norm _ _
    _ ≤ B := le_max_right ..
    _ ≤ upperBox B i := upper_box B hB i
  exact ⟨flow z,(h z ⟨hz,hsub⟩).1,(h z ⟨hz,hsub⟩).2.1⟩

theorem forward_unique {x y : ℝ → State} (hx : ForwardSolution x)
    (hy : ForwardSolution y) (h0 : x 0 = y 0) {T : ℝ} (hT : 0 ≤ T) : x T = y T := by
  have xc : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hasDerivAt_pi.mpr (hx t ht.1)).continuousAt.continuousWithinAt
  have yc : ContinuousOn y (Icc 0 T) :=
    fun t ht => (hasDerivAt_pi.mpr (hy t ht.1)).continuousAt.continuousWithinAt
  let S := (x '' Icc 0 T) ∪ (y '' Icc 0 T)
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn xc).union
    (isCompact_Icc.image_of_continuousOn yc)
  obtain ⟨K,hK⟩ := smooth_field.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field) (s := fun _ => S)
    (fun _ _ => hK) xc (fun t ht => (hasDerivAt_pi.mpr (hx t ht.1)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)
    yc (fun t ht => (hasDerivAt_pi.mpr (hy t ht.1)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩) h0 ⟨hT, le_rfl⟩

abbrev Orthant := {z : State // ∀ i, 0 ≤ z i}

def globalOrbit (z : Orthant) : ℝ → State := Classical.choose (global_forward_solution z z.2)

theorem globalOrbit_spec (z : Orthant) : globalOrbit z 0 = z.val ∧ ForwardSolution (globalOrbit z) :=
  Classical.choose_spec (global_forward_solution z z.2)

/-- Real-time extension of the forward semiflow by its value at time zero
on negative inputs. -/
def orthantFlow (t : ℝ) (z : Orthant) : Orthant :=
  ⟨globalOrbit z (max 0 t), fun i => by
    have hs := forward_support (globalOrbit_spec z).2 i (le_max_left 0 t)
    rw [(globalOrbit_spec z).1] at hs
    rcases (z.2 i).eq_or_lt with he | hp
    · exact (hs.1.mpr he.symm).ge
    · exact (hs.2.mpr hp).le⟩

@[simp] theorem orthantFlow_zero (z : Orthant) : orthantFlow 0 z = z := by
  apply Subtype.ext
  simpa [orthantFlow] using (globalOrbit_spec z).1

theorem orthantFlow_coe {t : ℝ} (ht : 0 ≤ t) (z : Orthant) :
    (orthantFlow t z : State) = globalOrbit z t := by simp [orthantFlow,max_eq_right ht]

theorem orthantFlow_deriv {t : ℝ} (ht : 0 < t) (z : Orthant) :
    HasDerivAt (fun s => (orthantFlow s z : State)) (field (orthantFlow t z)) t := by
  rw [orthantFlow_coe ht.le]
  apply (hasDerivAt_pi.mpr ((globalOrbit_spec z).2 t ht.le)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using orthantFlow_coe hs.le z

theorem orthantFlow_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : Orthant) :
    orthantFlow (s+t) z = orthantFlow t (orthantFlow s z) := by
  let x := fun u => globalOrbit z (s+u)
  have hx : ForwardSolution x := by
    intro u hu i
    simpa [x,Function.comp_def] using (((globalOrbit_spec z).2 (s+u) (add_nonneg hs hu) i).comp u
      ((hasDerivAt_id u).const_add s))
  apply Subtype.ext
  rw [orthantFlow_coe (add_nonneg hs ht),orthantFlow_coe ht]
  apply forward_unique (x := x) hx (globalOrbit_spec _).2 _ ht
  simp [x,(globalOrbit_spec _).1,orthantFlow_coe hs]

theorem continuous_orthantFlow : Continuous (fun p : ℝ × Orthant => orthantFlow p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro p
  let B := 5 + ‖(p.2 : State)‖
  have hB : 4 ≤ B := by dsimp [B]; linarith [norm_nonneg (p.2 : State)]
  let Z := {z : Orthant | ‖(z : State)‖ < B}
  let T := |p.1| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hb (z : Orthant) (hz : z ∈ Z) : (z.val : State) ∈ Icc 0 (upperBox B) :=
    ⟨z.2,fun i => (show z.val i ≤ ‖z.val i‖ from le_abs_self _).trans
      ((norm_le_pi_norm _ _).trans (le_trans (le_of_lt hz) (upper_box B hB i)))⟩
  obtain ⟨flow,K,hflow,hLip⟩ := box_flow B hB
  have eqn (z : Orthant) (hz : z ∈ Z) (t : ℝ) :
      (orthantFlow t z : State) = flow z (max 0 t) :=
    forward_unique (globalOrbit_spec z).2 (hflow _ (hb z hz)).2.1
      ((globalOrbit_spec z).1.trans (hflow _ (hb z hz)).1.symm) (le_max_left ..)
  let C := Real.toNNReal (Real.exp (K*T))
  have hc : ContinuousOn (fun p : ℝ × Orthant => (orthantFlow p.1 p.2 : State)) (Iio T ×ˢ Z) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ C
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      rw [eqn z hz t, eqn w hw t]
      have hL := hLip z w (max 0 t) (le_max_left ..)
      have hmax : max 0 t ≤ T := max_le hT.le (le_of_lt ht)
      have he : Real.exp (K * max 0 t) ≤ Real.exp (K*T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax K.coe_nonneg)
      dsimp [C]
      rw [max_eq_left (Real.exp_pos _).le, mul_comm]
      exact hL.trans (mul_le_mul_of_nonneg_left he dist_nonneg)
    · intro z _ t _
      have hd := hasDerivAt_pi.mpr ((globalOrbit_spec z).2 (max 0 t) (le_max_left ..))
      exact (hd.continuousAt.comp (continuousAt_const.max continuousAt_id)).continuousWithinAt
  apply hc.continuousAt
  have ho : IsOpen (Iio T ×ˢ Z) := isOpen_Iio.prod
    (isOpen_lt continuous_subtype_val.norm continuous_const)
  apply ho.mem_nhds
  exact ⟨by change p.1 < |p.1| + 1; linarith [le_abs_self p.1],
    by change ‖p.2.val‖ < 5+‖p.2.val‖; linarith⟩

end
end Maths.Counterexample
