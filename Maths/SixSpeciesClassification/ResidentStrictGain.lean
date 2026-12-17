import Maths.SixSpeciesClassification.ResidentCoreConnection

/-! Strict source invasion for an actual incoming species. A corrected
product for the zero-rate outsiders is multiplied by an exponential in
the corrected populations of the positive-rate outsiders. The resulting
function cannot increase on a past tail, yet would approach zero there. -/
namespace Maths.SixSpeciesClassification.ResidentStrictGain
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ActualCorrectedProduct CorrectedGrowth ResidentCoreEndpoint ResidentCoreConnection
open CompactBoxFlow (Box)
noncomputable section

private theorem past_contradiction (F G : ℝ → ℝ)
    (pos : ∀ t, 0 < F t) (deriv : ∀ t, HasDerivAt F (F t * G t) t)
    (nonpos : ∀ᶠ t in atBot, G t ≤ 0) (limit : Tendsto F atBot (𝓝 0)) : False := by
  obtain ⟨T,hT⟩ := eventually_atBot.mp nonpos
  have mono : AntitoneOn F (Iic T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
      (fun s _ => (deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (deriv s).hasDerivWithinAt)
    exact fun s hs => mul_nonpos_of_nonneg_of_nonpos (pos s).le
      (hT s (show s ∈ Iic T from interior_subset hs))
  obtain ⟨t,ht,small⟩ := ((eventually_le_atBot T).and (limit.eventually (gt_mem_nhds (pos T)))).exists
  exact (mono ht (le_refl T) ht).not_gt small

private def factor (B : Interaction) (I : Face) (k : Fin 6) (x : State) : ℝ :=
  Real.exp (∑ j : I, residentCoefficient B I k j * Real.log (x j))

private theorem factor_continuous (B : Interaction) (I : Face) (k : Fin 6)
    {U : State} (z : Box U) (res : ∀ j ∈ I, 0 < z.val j) :
    ContinuousAt (fun y : Box U => factor B I k y.val) z := by
  unfold factor
  apply Real.continuous_exp.continuousAt.comp
  apply tendsto_finsetSum
  intro j _
  exact continuousAt_const.mul ((((continuous_apply (j : Fin 6)).comp
    continuous_subtype_val).continuousAt).log (res j j.property).ne')

private theorem weighted_rate (B : Interaction) (r : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (I Z : Face)
    (p : Z → ℝ) (zero : ∀ i : Z, formalRate B r I i = 0) (x : State) :
    (∑ i : Z, p i * correctedRate B r I i x) =
    ∑ k ∈ Finset.univ \ I,
      (∑ i : Z, p i * (∑ l, B i l * OutsiderWeights.correctedColumn B I k l)) * x k := by
  simp_rw [corrected_rate_of_principal B r hB I _ x,zero,zero_add]
  simp_rw [← coefficient_eq_column]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- On a past tail, a multiple of the corrected derivative dominates
any fixed multiple of the population of a positive-rate outsider. -/
private theorem dominates (B : Interaction) (r U : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B)) (I : Face)
    (M : Set (Box U)) (hM : IsCompact M)
    (resident : ∀ z ∈ M, ∀ i ∈ I, 0 < z.val i) (absent : ∀ z ∈ M, ∀ i ∉ I, z.val i = 0)
    (path : ℝ → Box U) (past : Tendsto path atBot (𝓝ˢ M)) (k : Fin 6)
    (gain : 0 < formalRate B r I k) (a : ℝ) :
    ∃ c : ℝ, ∀ᶠ t in atBot, a * (path t).val k ≤
      c * (population B I k (path t).val * correctedRate B r I k (path t).val) := by
  let g (z : Box U) := factor B I k z.val * correctedRate B r I k z.val
  have hg (z : Box U) (hz : z ∈ M) : ContinuousAt g z := by
    apply (factor_continuous B I k z (resident z hz)).mul
    apply Continuous.continuousAt
    have rate_cont (i : Fin 6) : Continuous (fun y : Box U => growth B r y.val i) :=
      continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul
        ((continuous_apply j).comp continuous_subtype_val))
    exact (rate_cont k).add (continuous_finsetSum _ fun j _ => continuous_const.mul (rate_cont j))
  have positive (z : Box U) (hz : z ∈ M) : 0 < g z := by
    apply mul_pos (Real.exp_pos _)
    rw [corrected_rate_of_principal B r hB,Finset.sum_eq_zero,add_zero]
    · exact gain
    · intro j hj
      rw [absent z hz j (Finset.mem_sdiff.mp hj).2,mul_zero]
  obtain ⟨d,hd,below⟩ := hM.exists_forall_le' (fun z hz => (hg z hz).continuousWithinAt) positive
  let c := (|a| + 1) / d
  have hc : 0 < c := div_pos (by positivity) hd
  refine ⟨c,?_⟩
  have near : {z : Box U | a < c * g z} ∈ 𝓝ˢ M := by
    apply mem_nhdsSet_iff_forall.mpr
    intro z hz
    have lt : a < c * g z := calc
      a < |a| + 1 := by linarith [le_abs_self a]
      _ = c * d := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ c * g z := mul_le_mul_of_nonneg_left (below z hz) hc.le
    exact (continuousAt_const.mul (hg z hz)).eventually (lt_mem_nhds lt)
  filter_upwards [past.eventually near] with t ht
  have bound := mul_le_mul_of_nonneg_right (show a < c * g (path t) from ht).le
    (show 0 ≤ (path t).val k from (path t).property.1 k)
  change a * (path t).val k ≤
    c * ((path t).val k * factor B I k (path t).val * correctedRate B r I k (path t).val)
  unfold g at bound
  linarith only [bound]

/-- No present outsider can have zero invasion rate at a past resident
endpoint. The upper bound on resident populations is the box bound, and
their uniform positive floor is needed only on the limiting core. -/
theorem strict_source (B : Interaction) (r U : State)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (I : Face) (M : Set (Box U)) (hM : IsCompact M)
    (keep : ∀ t ≥ 0, MapsTo (model.flow t) M M)
    (resident : ∀ z ∈ M, ∀ i ∈ I, 0 < z.val i)
    (absent : ∀ z ∈ M, ∀ i ∉ I, z.val i = 0)
    (path : ℝ → Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (past : Tendsto path atBot (𝓝ˢ M))
    (j : Fin 6) (hj : j ∉ I) (init : 0 < (path 0).val j) : 0 < formalRate B r I j := by
  classical
  let x (t : ℝ) := (path t).val
  have ode : CompleteLV B r x := ProfileAResidentIsolationFlow.complete_path_ode B r U model path complete
  have nn (t : ℝ) (i : Fin 6) : 0 ≤ x t i := (path t).property.1 i
  have residents (t : ℝ) (i : Fin 6) (hi : i ∈ I) : 0 < x t i :=
    positive_of_resident_limit B r U model path complete past i (fun z hz => resident z hz i hi) t
  have lower (i : Fin 6) (h : 0 < x 0 i) : 0 ≤ formalRate B r I i :=
    backward_rate_nonnegative_of_principal B r U hB model I M hM keep resident absent path
      complete past i h
  by_contra fail
  let Z := Finset.univ.filter (fun i => i ∉ I ∧ 0 < x 0 i ∧ formalRate B r I i = 0)
  have mem (i : Fin 6) : i ∈ Z ↔ i ∉ I ∧ 0 < x 0 i ∧ formalRate B r I i = 0 := by simp [Z]
  let j₀ : Z := ⟨j,(mem j).mpr ⟨hj,init,le_antisymm (le_of_not_gt fail) (lower j init)⟩⟩
  have disj : Disjoint I Z := Finset.disjoint_left.mpr fun i hi hz => ((mem i).mp hz).1 hi
  obtain ⟨p,hp,negative⟩ := OutsiderWeights.exists_negative_outsider_weights_of_principal B hB I Z disj
  let A (k : Fin 6) := ∑ i : Z, p i * (∑ l, B i l * OutsiderWeights.correctedColumn B I k l)
  let V (k : Fin 6) (t : ℝ) := population B I k (x t)
  let g (k : Fin 6) (t : ℝ) := correctedRate B r I k (x t)
  have dv (k : Fin 6) (t : ℝ) : HasDerivAt (V k) (V k t * g k t) t :=
    population_derivative B r I x ode residents k t
  have positive (i : Z) (t : ℝ) : 0 < V i t := population_positive B I i _
    (coordinate_positive B r x ode nn i ((mem i).mp i.property).2.1 t)
  have vanish (k : Fin 6) (hk : k ∉ I) : Tendsto (V k) atBot (𝓝 0) := by
    intro O hO
    apply past (U := {z : Box U | population B I k z.val ∈ O})
    apply mem_nhdsSet_iff_forall.mpr
    intro z hz
    have cont : ContinuousAt (fun y : Box U => population B I k y.val) z :=
      ((continuous_apply k).comp continuous_subtype_val).continuousAt.mul
        (factor_continuous B I k z (resident z hz))
    have target : O ∈ 𝓝 (population B I k z.val) := by
      rw [(population_zero_iff B I k z.val).mpr (absent z hz k hk)]
      exact hO
    exact cont target
  have control (k : Fin 6) : ∃ c : ℝ, ∀ᶠ t in atBot, k ∉ I →
      A k * x t k ≤ c * (V k t * g k t) := by
    by_cases hk : k ∈ I
    · exact ⟨0,Eventually.of_forall fun _ h => (h hk).elim⟩
    by_cases present : 0 < x 0 k
    · rcases (lower k present).eq_or_lt with zero | gain
      · have nonpos : A k < 0 := negative ⟨k,(mem k).mpr ⟨hk,present,zero.symm⟩⟩
        exact ⟨0,Eventually.of_forall fun t _ => by
          rw [zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg nonpos.le (nn t k)⟩
      · obtain ⟨c,cap⟩ := dominates B r U hB I M hM resident absent path past k gain (A k)
        exact ⟨c,cap.mono fun _ h _ => h⟩
    · have initial := le_antisymm (le_of_not_gt present) (nn 0 k)
      exact ⟨0,Eventually.of_forall fun t _ => by
        rw [(coordinate_zero_iff B r x ode k t 0).mpr initial,mul_zero,zero_mul]⟩
  choose c hc using control
  let S := Finset.univ \ I
  let W (t : ℝ) := product p (fun i => V i t)
  let D (t : ℝ) := ∑ k ∈ S, c k * V k t
  let R (t : ℝ) := ∑ i : Z, p i * g i t
  let H (t : ℝ) := ∑ k ∈ S, c k * (V k t * g k t)
  have upper : ∀ᶠ t in atBot, R t - H t ≤ 0 := by
    filter_upwards [eventually_all.mpr hc] with t caps
    apply sub_nonpos.mpr
    have rate : R t = ∑ k ∈ S, A k * x t k := weighted_rate B r hB I Z p
      (fun i => ((mem i).mp i.property).2.2) (x t)
    rw [rate]
    exact Finset.sum_le_sum fun k hk => caps k (Finset.mem_sdiff.mp hk).2
  have decay : Tendsto W atBot (𝓝 0) := by
    have zero : (∏ i : Z, (0 : ℝ) ^ p i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (Real.zero_rpow (hp j₀).ne')
    rw [← zero]
    exact tendsto_finsetProd _ fun i _ =>
      ((Real.continuous_rpow_const (hp i).le).tendsto 0).comp
        (vanish i ((mem i).mp i.property).1)
  have loss : Tendsto D atBot (𝓝 0) := by
    have h : Tendsto D atBot (𝓝 (∑ k ∈ S, c k * 0)) :=
      tendsto_finsetSum _ fun k hk =>
        tendsto_const_nhds.mul (vanish k (Finset.mem_sdiff.mp hk).2)
    simpa only [mul_zero,Finset.sum_const_zero] using h
  apply past_contradiction (fun t => W t * Real.exp (-D t)) (fun t => R t - H t)
  · exact fun t => mul_pos (Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (positive i t) _))
      (Real.exp_pos _)
  · intro t
    have dW : HasDerivAt W (W t * R t) t :=
      product_derivative p (fun i => V i) (fun i => g i) positive (fun i => dv i) t
    have dD : HasDerivAt D (H t) t := HasDerivAt.fun_sum (fun k _ => (dv k t).const_mul (c k))
    convert dW.mul dD.neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  · exact upper
  · have h := decay.mul (Real.continuous_exp.continuousAt.tendsto.comp loss.neg)
    rw [zero_mul] at h
    exact h

end
end Maths.SixSpeciesClassification.ResidentStrictGain
