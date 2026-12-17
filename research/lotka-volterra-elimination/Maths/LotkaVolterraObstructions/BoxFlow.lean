import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Compact invariant boxes for a smooth vector field on any finite set of
coordinates. Generalized from Maths/SixSpeciesClassification/CompactBoxFlow.lean
at 7260b21. The construction produces the forward trajectories, uniqueness,
and continuous dependence from the two inward-pointing box conditions. -/

namespace RelayChain.BoxFlow
open Set Filter Metric Topology Function
open scoped NNReal
noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "State" => (ι → ℝ)
abbrev Box (U : State) := {x : State // x ∈ Icc 0 U}

def ForwardSolution (f : State → State) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t

private theorem bounded_lipschitz_trajectory (F : State → State) (K L : ℝ≥0)
    (hk : LipschitzWith K F) (hL : ∀ u, ‖F u‖ ≤ L) (z : State) :
    ∃ x : ℝ → State, x 0 = z ∧ ForwardSolution F x := by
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

private def clamp (U x : State) : State := fun i => max 0 (min (U i) (x i))

omit [Fintype ι] in
private theorem clamp_mem {U : State} (hU : 0 ≤ U) (x : State) :
    clamp U x ∈ Icc 0 U :=
  ⟨fun _ => le_max_left .., fun i => max_le (hU i) (min_le_left ..)⟩

omit [Fintype ι] in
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

theorem scalar_barrier {u du : ℝ → ℝ} {c : ℝ}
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

/-- Arbitrarily long actual forward solutions exist in an inward box,
with a common exponential initial-condition estimate. -/
theorem box_solutions (f : State → State) (hf : ContDiff ℝ 1 f) (U : State)
    (hU : 0 ≤ U)
    (lower : ∀ y ∈ Icc 0 U, ∀ i, y i = 0 → f y i = 0)
    (upper : ∀ y ∈ Icc 0 U, ∀ i, y i = U i → f y i ≤ 0) :
    ∃ flow : State → ℝ → State, ∃ K : ℝ≥0,
      (∀ z ∈ Icc 0 U, flow z 0 = z ∧ ForwardSolution f (flow z) ∧
        ∀ t, 0 ≤ t → flow z t ∈ Icc 0 U) ∧
      ∀ z w t, 0 ≤ t → dist (flow z t) (flow w t) ≤ dist z w * Real.exp (K*t) := by
  let F := fun y => f (clamp U y)
  obtain ⟨K,hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc (0 : State) U) isCompact_Icc
  have hLip : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hK.dist_le_mul _ (clamp_mem hU x) _ (clamp_mem hU y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using (clamp_lipschitz U).dist_le_mul x y) K.coe_nonneg)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : State) U) hf.continuous.continuousOn
  choose flow h0 hd using fun z => bounded_lipschitz_trajectory F K (Real.toNNReal M) hLip
    (fun y => (hM _ (clamp_mem hU y)).trans (Real.le_coe_toNNReal _)) z
  have coord (z : State) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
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
          change -(f (clamp U (flow z s)) i) ≤ 0
          rw [lower _ (clamp_mem hU _) i h]
          norm_num) t ht
      change (0:ℝ) ≤ flow z t i
      linarith
    · intro i
      apply scalar_barrier (coord z i) (by rw [h0]; exact hz.2 i) _ t ht
      intro s _ hs
      apply upper _ (clamp_mem hU _) i
      exact (congrArg (max 0) (min_eq_left hs)).trans (max_eq_right (hU i))
  refine ⟨flow,K,⟨fun z hz => ⟨h0 z, ?_, box z hz⟩, ?_⟩⟩
  · intro t ht
    simpa [F,clamp_eq (box z hz t ht)] using hd z t ht
  · intro z w t ht
    have h := dist_le_of_trajectories_ODE (v := fun _ => F) (a := 0) (b := t)
      (fun _ => hLip) (fun s hs => (hd z s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd z s hs.1).hasDerivWithinAt)
      (fun s hs => (hd w s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd w s hs.1).hasDerivWithinAt)
      (show dist (flow z 0) (flow w 0) ≤ dist z w by rw [h0,h0]) t ⟨ht,le_rfl⟩
    simpa using h

/-- Smooth-field uniqueness on each finite interval. Supplied trajectories
need not be assumed confined to a particular box. -/
theorem forward_unique (f : State → State) (hf : ContDiff ℝ 1 f)
    {x y : ℝ → State} (hx : ForwardSolution f x) (hy : ForwardSolution f y)
    (h0 : x 0 = y 0) {T : ℝ} (hT : 0 ≤ T) : x T = y T := by
  have xc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht.1).continuousAt.continuousWithinAt
  have yc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht.1).continuousAt.continuousWithinAt
  let S := (x '' Icc 0 T) ∪ (y '' Icc 0 T)
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn xc).union
    (isCompact_Icc.image_of_continuousOn yc)
  obtain ⟨K,hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hK) xc (fun t ht => (hx t ht.1).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)
    yc (fun t ht => (hy t ht.1).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩) h0 ⟨hT, le_rfl⟩

/-- A constructed compact semiflow, carrying the actual vector field and
agreement with arbitrary classical forward solutions. -/
structure Model (f : State → State) (U : State) where
  flow : ℝ → Box U → Box U
  continuous : Continuous (Function.uncurry flow)
  zero : ∀ x, flow 0 x = x
  add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, flow s (flow t x) = flow (t+s) x
  deriv : ∀ x, ∀ t > 0, HasDerivAt (fun s => (flow s x).val) (f (flow t x).val) t
  agrees : ∀ x : ℝ → State, ForwardSolution f x → ∀ z : Box U, x 0 = z.val →
    ∀ t ≥ 0, x t = (flow t z).val

/-- The compact dynamical setting is constructed from the smooth field
and the two elementary coordinate-face inequalities. -/
theorem exists_model (f : State → State) (hf : ContDiff ℝ 1 f) (U : State)
    (hU : 0 ≤ U)
    (lower : ∀ y ∈ Icc 0 U, ∀ i, y i = 0 → f y i = 0)
    (upper : ∀ y ∈ Icc 0 U, ∀ i, y i = U i → f y i ≤ 0) :
    Nonempty (Model f U) := by
  obtain ⟨flow,K,hflow,hLip⟩ := box_solutions f hf U hU lower upper
  let F : ℝ → Box U → Box U := fun t z =>
    ⟨flow z.val (max 0 t), (hflow z.val z.property).2.2 _ (le_max_left ..)⟩
  have Fval (t : ℝ) (ht : 0 ≤ t) (z : Box U) : (F t z).val = flow z.val t := by
    simp [F,max_eq_right ht]
  have F0 (z : Box U) : F 0 z = z := by
    apply Subtype.ext
    simpa [F] using (hflow z.val z.property).1
  have Fa (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) (z : Box U) :
      F s (F t z) = F (t+s) z := by
    apply Subtype.ext
    rw [Fval s hs, Fval _ (add_nonneg ht hs)]
    symm
    apply forward_unique f hf (x := fun u => flow z.val (t+u))
      (fun u hu => by
        have hshift : HasDerivAt (fun v : ℝ => t+v) 1 u := by
          simpa using (hasDerivAt_id u).const_add t
        simpa [Function.comp_def] using ((hflow z.val z.property).2.1 (t+u) (add_nonneg ht hu)).scomp u hshift)
      (hflow (F t z).val (F t z).property).2.1 _ hs
    rw [add_zero, (hflow (F t z).val (F t z).property).1, Fval t ht]
  have Fd (z : Box U) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => (F s z).val) (f (F t z).val) t := by
    rw [Fval t ht.le]
    apply ((hflow z.val z.property).2.1 t ht.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs using Fval s hs.le z
  have Fc : Continuous (Function.uncurry F) := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    let T := |p.1|+1
    have hT : 0 < T := by dsimp [T]; positivity
    let C := Real.toNNReal (Real.exp (K*T))
    have hc : ContinuousOn (fun p : ℝ × Box U => (F p.1 p.2).val) (Iio T ×ˢ univ) := by
      apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ C
      · intro t ht
        apply LipschitzOnWith.of_dist_le_mul
        intro z hz w hw
        have hL := hLip z.val w.val (max 0 t) (le_max_left ..)
        have hmax : max 0 t ≤ T := max_le hT.le (le_of_lt ht)
        have he : Real.exp (K * max 0 t) ≤ Real.exp (K*T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax K.coe_nonneg)
        dsimp [C,F]
        rw [max_eq_left (Real.exp_pos _).le, mul_comm]
        exact hL.trans (mul_le_mul_of_nonneg_left he dist_nonneg)
      · intro z _ t _
        have hd := (hflow z.val z.property).2.1 (max 0 t) (le_max_left ..)
        exact (hd.continuousAt.comp (continuousAt_const.max continuousAt_id)).continuousWithinAt
    apply hc.continuousAt
    apply (isOpen_Iio.prod isOpen_univ).mem_nhds
    exact ⟨by change p.1 < |p.1|+1; linarith [le_abs_self p.1],mem_univ _⟩
  refine ⟨⟨F,Fc,F0,Fa,Fd,?_⟩⟩
  intro x hx z hz t ht
  rw [Fval t ht]
  exact forward_unique f hf hx (hflow z.val z.property).2.1
    (hz.trans (hflow z.val z.property).1.symm) ht

end
end RelayChain.BoxFlow
