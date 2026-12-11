import Maths.SixSpeciesClassification.Hosts.C1Passage

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology
noncomputable section

def logRatio (z : State) := Real.log (z 3) - Real.log (z 0)

private def nodeGrowth (b : Bool) (i : Fin 6) := perCapita A r (point (mask b)) i
private def correction (H : Interaction) (b : Bool) (s : ℝ) (j : Fin 6) :=
  2 * |coefficientsAt H b s j| / nodeGrowth b j

private def potential (H : Interaction) (b : Bool) (s sign : ℝ) (x : State) :=
  sign * (∑ k, weightsAt H b s k * Real.log (x (resident b k))) +
  ∑ j, correction H b s j * x j

private theorem potential_cont (H : Interaction) (b : Bool) (sign : ℝ) :
    ContinuousAt (fun v : ℝ × State => potential H b v.1 sign v.2) (0,point (mask b)) := by
  have fstc : Tendsto (Prod.fst : ℝ × State → ℝ) (𝓝 ((0:ℝ),point (mask b))) (𝓝 0) :=
    continuous_fst.continuousAt
  apply ContinuousAt.add
  · apply ContinuousAt.const_mul
    apply tendsto_finsetSum
    intro k _
    have wc : ContinuousAt (fun v : ℝ × State => weightsAt H b v.1 k) (0,point (mask b)) :=
      ((continuous_apply k).continuousAt.comp (weights_continuous H b)).tendsto.comp fstc
    have xc := ((continuous_apply (resident b k)).comp (continuous_snd (X:=ℝ) (Y:=State))).continuousAt
      (x:=((0:ℝ),point (mask b)))
    exact wc.mul (xc.log (Rat.cast_pos.mpr ((node_data b).2.2.1 k)).ne')
  · apply tendsto_finsetSum
    intro j _
    have c : ContinuousAt (fun v : ℝ × State => coefficientsAt H b v.1 j) (0,point (mask b)) :=
      (coefficients_continuous H b j).tendsto.comp fstc
    exact ((c.abs.const_mul 2).div_const _).mul (((continuous_apply j).comp continuous_snd).continuousAt)

theorem interval_barrier {u du : ℝ → ℝ} {a t c : ℝ} (atime : a ≤ t)
    (hd : ∀ v ∈ Icc a t, HasDerivAt u (du v) v) (h0 : u a ≤ c)
    (inward : ∀ v ∈ Icc a t, c ≤ u v → du v ≤ 0) : u t ≤ c := by
  by_contra! h
  let ε := (u t - c)/(2*(t-a+1))
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by linarith)
  have hf := image_le_of_deriv_right_lt_deriv_boundary (f:=u) (f':=du) (a:=a) (b:=t)
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v ⟨hv.1,hv.2.le⟩).hasDerivWithinAt)
    (B:=fun v => c + ε*(v-a)) (B':=fun _ => ε)
    (by simpa using h0) (fun v => by simpa using (((hasDerivAt_id v).sub_const a).const_mul ε).const_add c)
    (fun v hv eq => lt_of_le_of_lt (inward v ⟨hv.1,hv.2.le⟩ (by rw [eq]; nlinarith [mul_nonneg he.le (sub_nonneg.mpr hv.1)])) he)
    (x:=t) ⟨atime,le_rfl⟩
  have id : ε*(2*(t-a+1)) = u t-c := by dsimp [ε]; exact div_mul_cancel₀ _ (by linarith)
  linarith

private theorem passage_sign (H : Interaction) (b : Bool) (s sign C : ℝ) (hs : 0 ≤ s)
    (orient : sign = 1 ∨ sign = -1)
    (decomp : (∀ k, coefficientsAt H b s (resident b k) = 0) ∧ ∀ z, residual H b z =
        (∑ k, weightsAt H b s k * perCapita (matrix H s) (rates H s) z (resident b k)) +
        ∑ j, coefficientsAt H b s j * z j)
    (x : ℝ → State) (sol : Solution (matrix H s) (rates H s) x)
    (pos : ∀ t ≥ 0, ∀ i, 0 < x t i) {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (bounded : ∀ v ∈ Icc a t, |potential H b s sign (x v)| ≤ C)
    (margin : ∀ v ∈ Icc a t, ∀ j, ¬ present b j →
      1 / 2 < perCapita (matrix H s) (rates H s) (x v) j / nodeGrowth b j) :
    sign * logRatio (x t) ≤ |logRatio (x a)| + 2*s*C := by
  let f := fun v j => perCapita (matrix H s) (rates H s) (x v) j
  let w := fun v => sign * logRatio (x v) - s * potential H b s sign (x v)
  let dp := fun v => sign * (∑ k, weightsAt H b s k * f v (resident b k)) +
    ∑ j, correction H b s j * (x v j * f v j)
  let dw := fun v => sign * (f v 3 - f v 0) - s * dp v
  have logd (v) (v0 : 0 ≤ v) (i) : HasDerivAt (fun u => Real.log (x u i)) (f v i) v := by
    convert (sol v v0 i).log (pos v v0 i).ne' using 1
    dsimp [f]
    field_simp [(pos v v0 i).ne']
  have wd (v) (v0 : 0 ≤ v) : HasDerivAt w (dw v) v := by
    have dr := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ =>
      (logd v v0 (resident b k)).const_mul (weightsAt H b s k))
    have dx := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
      (sol v v0 j).const_mul (correction H b s j))
    exact (((logd v v0 3).sub (logd v v0 0)).const_mul sign).sub (((dr.const_mul sign).add dx).const_mul s)
  have oriented (v) (hv : v ∈ Icc a t) (big : 0 ≤ sign * logRatio (x v)) : dw v ≤ 0 := by
    have rest : sign * (A 0 0 * (x v 3 - x v 0)) ≤ 0 := by
      have d : A 0 0 < 0 := by unfold A; exact_mod_cast (node_data b).2.2.2.2
      rcases orient with rfl | rfl
      · simp [logRatio] at big
        have cmp := (Real.log_le_log_iff (pos v (ha.trans hv.1) 0) (pos v (ha.trans hv.1) 3)).mp big
        simpa using mul_nonpos_of_nonpos_of_nonneg d.le (sub_nonneg.mpr cmp)
      · simp [logRatio] at big
        have cmp := (Real.log_le_log_iff (pos v (ha.trans hv.1) 3) (pos v (ha.trans hv.1) 0)).mp big
        simp only [neg_one_mul,neg_nonpos]
        exact mul_nonneg_of_nonpos_of_nonpos d.le (sub_nonpos.mpr cmp)
    have coeff (j) : sign * coefficientsAt H b s j ≤ correction H b s j * f v j := by
      have below : sign * coefficientsAt H b s j ≤ |coefficientsAt H b s j| := by
        rcases orient with rfl | rfl <;> simp [neg_le_abs,le_abs_self]
      apply below.trans
      by_cases hj : present b j
      · obtain ⟨k,rfl⟩ := hj
        simp [correction,decomp.1 k]
      · have m := (margin v hv j hj).le
        have h := mul_le_mul_of_nonneg_left m (abs_nonneg (coefficientsAt H b s j))
        dsimp [correction,f]

        linarith only [h,show 2 * |coefficientsAt H b s j| / nodeGrowth b j *
          perCapita (matrix H s) (rates H s) (x v) j =
          2 * (|coefficientsAt H b s j| * (perCapita (matrix H s) (rates H s) (x v) j / nodeGrowth b j)) by ring]
    have sum : sign * (∑ j, coefficientsAt H b s j * x v j) ≤
        ∑ j, correction H b s j * (x v j * f v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_assoc,mul_comm (f v j) (x v j)] using
        mul_le_mul_of_nonneg_right (coeff j) (pos v (ha.trans hv.1) j).le
    dsimp only [dw,dp]
    change sign * (perCapita (matrix H s) (rates H s) (x v) 3 -
      perCapita (matrix H s) (rates H s) (x v) 0) - _ ≤ 0
    rw [ratio_rate H s b, decomp.2]
    dsimp only [f] at *
    linarith only [rest,mul_le_mul_of_nonneg_left sum hs]
  let bound := |logRatio (x a)| + s*C
  have ab (v) (hv : v ∈ Icc a t) := abs_le.mp (bounded v hv)
  have start : w a ≤ bound := by
    have u : sign * logRatio (x a) ≤ |logRatio (x a)| := by rcases orient with rfl | rfl <;> simp [neg_le_abs,le_abs_self]
    dsimp [w,bound]
    linarith only [u,mul_le_mul_of_nonneg_left (ab a ⟨le_rfl,ht⟩).1 hs]
  have final := interval_barrier ht (fun v hv => wd v (ha.trans hv.1)) start (fun v hv high =>
    oriented v hv (by dsimp [w,bound] at high; linarith only [high,abs_nonneg (logRatio (x a)),mul_le_mul_of_nonneg_left (ab v hv).1 hs]))
  dsimp [w,bound] at final
  linarith only [final,mul_le_mul_of_nonneg_left (ab t ⟨ht,le_rfl⟩).2 hs]

/-- No matter how long a positive trajectory spends near either absent-clone node,
its log ratio can grow in absolute value by at most a constant times the filling
parameter. The neighborhood and constant work for all sufficiently small fillings. -/
theorem node_passage_bound (H : Interaction) (b : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 (point (mask b)),
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (x : ℝ → State), Solution (matrix H s) (rates H s) x →
        (∀ i, 0 < x 0 i) → ∀ a t : ℝ, 0 ≤ a → a ≤ t → (∀ v ∈ Icc a t, x v ∈ U) →
        |logRatio (x t)| ≤ |logRatio (x a)| + C*s := by
  let z := point (mask b)
  let C := |potential H b 0 1 z| + |potential H b 0 (-1) z| + 1
  have cp : 0 < C := by dsimp [C]; positivity
  have above (sign : ℝ) (o : sign = 1 ∨ sign = -1) : |potential H b 0 sign z| < C := by
    rcases o with rfl | rfl <;> dsimp [C] <;> linarith [abs_nonneg (potential H b 0 1 z),abs_nonneg (potential H b 0 (-1) z)]
  have bounds (sign : ℝ) (o : sign = 1 ∨ sign = -1) :
      ∀ᶠ v : ℝ × State in 𝓝 (0,z), |potential H b v.1 sign v.2| < C :=
    (potential_cont H b sign).abs.eventually (gt_mem_nhds (above sign o))
  have margins : ∀ᶠ v : ℝ × State in 𝓝 (0,z), ∀ j, ¬ present b j →
      1 / 2 < perCapita (matrix H v.1) (rates H v.1) v.2 j / nodeGrowth b j := by
    apply eventually_all.mpr
    intro j
    by_cases h : present b j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have nz : nodeGrowth b j ≠ 0 := by
      rw [nodeGrowth,growth_point]
      exact Rat.cast_ne_zero.mpr (((node_data b).2.1 j h).2)
    have c : Continuous (fun v : ℝ × State =>
        perCapita (matrix H v.1) (rates H v.1) v.2 j / nodeGrowth b j) := by
      unfold perCapita matrix rates
      fun_prop
    have near : (1/2:ℝ) < perCapita (matrix H 0) (rates H 0) z j / nodeGrowth b j := by
      rw [node_rates]
      change (1/2:ℝ) < nodeGrowth b j / nodeGrowth b j
      rw [div_self nz]; norm_num
    filter_upwards [c.continuousAt (x:=(0,z)) |>.eventually (lt_mem_nhds near)] with v hv _ using hv
  have good := (bounds 1 (Or.inl rfl)).and ((bounds (-1) (Or.inr rfl)).and margins)
  obtain ⟨S,hS,U,hU,inc⟩ := mem_nhds_prod_iff.mp good
  refine ⟨2*C,by positivity,U,hU,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hS,(resident_decomposition H b).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with s sin dec hs
  intro x sol x0 a t ha ht inside
  have pos := DissipativeBounds.solution_positive _ _ _ sol x0
  have props (v) (hv : v ∈ Icc a t) := inc (show (s,x v) ∈ S ×ˢ U from ⟨sin,inside v hv⟩)
  have up := passage_sign H b s 1 C (le_of_lt hs) (Or.inl rfl) dec x sol pos ha ht
    (fun v hv => (props v hv).1.le) (fun v hv => (props v hv).2.2)
  have low := passage_sign H b s (-1) C (le_of_lt hs) (Or.inr rfl) dec x sol pos ha ht
    (fun v hv => (props v hv).2.1.le) (fun v hv => (props v hv).2.2)
  rw [abs_le]
  constructor <;> linarith

#print axioms node_passage_bound
end
end C1Hosts
