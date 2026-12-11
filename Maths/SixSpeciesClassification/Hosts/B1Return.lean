import Maths.SixSpeciesClassification.Hosts.B1Persistence
import Maths.SixSpeciesClassification.Hosts.B1Scores

/-! A strict return with negative transverse growth for the actual B1 boundary flow. -/
namespace B1Localization
open Maths.Counterexample Maths.SixSpeciesClassification B1Realization ProfileACompactFlow
open Set Filter Topology Function MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000

private theorem sampled_scores {U : State} (m : Flow U) :
    ∃ B > (0:ℝ), ∀ f, ∃ η > (0:ℝ), ∀ n : ℕ, ∀ x ∈ facet U f,
      min η (2^n * localScore f x) ≤ localScore f ((m.flow B)^[n] x) := by
  have blocks := Filter.eventually_all.mpr (fun f : Species =>
    Filter.eventually_all.mpr (fun b : Fin 2 => local_blocks m f b))
  obtain ⟨B,hlarge,h⟩ := ((eventually_gt_atTop (4:ℝ)).and blocks).exists
  have hB : 0 < B := by linarith
  refine ⟨B,hB,fun f => ?_⟩
  let g (b : Fin 2) (x : Box U) := Real.exp (∫ t in (0:ℝ)..B, observable U (powers f b) (m.flow t x))
  have gc (b : Fin 2) : Continuous (g b) := Real.continuous_exp.comp
    (BoundaryRepulsion.continuous_orbit_integral m.flow m.continuous _ (observable U (powers f b)).continuous hB.le)
  let lo (x : Box U) := min (g 0 x) (g 1 x)
  apply chart_iterates (compact_facet U f) (m.flow B) (maps_facet m hB.le f) (localScore f) lo
    (local_cont f) ((gc 0).min (gc 1)) (fun x _ => local_nn f x)
    (fun x _ => lt_min (Real.exp_pos _) (Real.exp_pos _))
  · intro x hx hv
    have z : score x = 0 := le_antisymm (le_of_not_gt (fun pos =>
      (lt_irrefl (0:ℝ)) (hv ▸ (local_pos f x hx).mpr pos))) (score_nn x)
    have grow (b : Fin 2) : 2 < g b x := by
      dsimp [g]
      have := Real.add_one_le_exp (∫ t in (0:ℝ)..B, observable U (powers f b) (m.flow t x))
      linarith [h f b x hx z]
    exact lt_min (grow 0) (grow 1)
  · intro x _
    unfold localScore
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [monomial_flow m _ B hB.le]
    have low : lo x ≤ g b x := by fin_cases b <;> first | exact min_le_left _ _ | exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_right low (monomial_nn _ _)).trans_eq (mul_comm _ _)

private theorem terminal_blocks {U : State} (m : Flow U) (f : Species) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ facet U f, (∀ t ∈ Icc (0:ℝ) T, c ≤ score (m.flow t x)) →
      (∫ t in (0:ℝ)..T, observable U w (m.flow t x)) < -(139/400:ℝ)*T := by
  let marker : Box U →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => x.val f + max (c - score x) 0,
      ((continuous_apply f).comp continuous_subtype_val).add ((continuous_const.sub score_cont).max continuous_const)⟩
  have block := long_average m.flow m.continuous m.add marker (-(observable U w))
    (fun x => add_nonneg (x.property.1 f) (le_max_right _ _)) (139/400) (by
      intro μ inv hz
      have upper := terminal_mean m μ inv (by
        filter_upwards [hz] with x h
        change x.val f + max (c - score x) 0 = 0 at h
        have nn : 0 ≤ x.val f := x.property.1 f
        have m0 := le_max_right (c-score x) (0:ℝ)
        have m1 := le_max_left (c-score x) (0:ℝ)
        refine ⟨fun full => ?_, (score_pos x).mp (by linarith)⟩
        have mem : f ∈ supp U x := full ▸ Finset.mem_univ f
        linarith [(supp_mem x f).mp mem])
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg]
      linarith)
  filter_upwards [block] with T hT
  intro x hx keep
  have neg := hT x (by
    intro s hs
    change (m.flow s x).val f + max (c - score (m.flow s x)) 0 = 0
    rw [show (m.flow s x).val f = 0 from maps_facet m hs.1 f hx,
        max_eq_right (sub_nonpos.mpr (keep s hs)),zero_add])
  simp only [BoundedContinuousFunction.coe_neg,Pi.neg_apply,intervalIntegral.integral_neg] at neg
  linarith

/-- The same neighborhood and time work on every boundary facet.
The starting threshold can be required to lie below any prescribed a0. -/
theorem boundary_return {U : State} (m : Flow U) (a0 : ℝ) (h0 : 0 < a0) :
    ∃ a > (0:ℝ), a < a0 ∧ ∃ T > (0:ℝ), ∀ f x, x ∈ facet U f → a ≤ score x →
      a < score (m.flow T x) ∧
      (∫ t in (0:ℝ)..T, observable U w (m.flow t x)) < -(139/400:ℝ)*T := by
  obtain ⟨B,hB,gr⟩ := sampled_scores m
  have times (n : ℕ) (x : Box U) : (m.flow B)^[n] x = m.flow (n*B) x := by
    induction n with
    | zero => simp [m.zero]
    | succ n ih =>
      rw [iterate_succ_apply',ih,m.add _ hB.le _ (by positivity),Nat.cast_succ,add_mul,one_mul]
  obtain ⟨a,ha,ha0,b,hb,late⟩ := boundary_buffers (facet U) (compact_facet U)
    (m.flow B) (maps_facet m hB.le) score score_cont localScore local_cont
    (fun f x hx => local_pos f x hx) gr a0 h0
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp late
  have every {f x} (hx : x ∈ facet U f) (hi : a ≤ score x) (j : ℕ) :
      b ≤ score (m.flow (j*B) x) := by
    rw [← times]
    exact (hn0 n0 le_rfl f x hx hi).2 j
  let J : Set (ℝ × Box U) := Icc 0 B ×ˢ {x | b ≤ score x}
  have compact : IsCompact J := isCompact_Icc.prod (isClosed_le continuous_const score_cont).isCompact
  let sweep (u : ℝ × Box U) : ℝ := score (m.flow u.1 u.2)
  have contSweep : Continuous sweep := score_cont.comp m.continuous
  have posSweep (u : ℝ × Box U) (hu : u ∈ J) : 0 < sweep u := by
    obtain ⟨⟨ht,_⟩,hd⟩ : u.1 ∈ Icc 0 B ∧ b ≤ score u.2 := hu
    exact (score_pos _).mpr ((supp_flow m ht u.2).symm ▸ (score_pos _).mp (hb.trans_le hd))
  obtain ⟨c,hc,seg⟩ := compact.exists_forall_le' contSweep.continuousOn posSweep
  have alltime {f x} (hx : x ∈ facet U f) (hi : a ≤ score x) {s : ℝ} (hs : 0 ≤ s) :
      c ≤ score (m.flow s x) := by
    let j := ⌊s/B⌋₊
    have lo : (j:ℝ)*B ≤ s := (le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg hs hB.le))
    have high : s < ((j:ℝ)+1)*B := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one _)
    have off : s-j*B ∈ Icc (0:ℝ) B := ⟨by linarith,by linarith⟩
    have h := seg (s-j*B,m.flow (j*B) x) ⟨off,every hx hi j⟩
    change c ≤ score (m.flow (s-j*B) (m.flow (j*B) x)) at h
    rw [m.add _ off.1 _ (by positivity),add_sub_cancel] at h
    exact h
  have hbks := Filter.eventually_all.mpr (fun f : Species => terminal_blocks m f c hc)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)*B) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hB
  obtain ⟨n,hn,positive,integrals⟩ := (late.and ((lim.eventually_gt_atTop 0).and (lim.eventually hbks))).exists
  refine ⟨a,ha,ha0,n*B,positive,fun f x hx hi => ⟨?_,integrals f x hx (fun t ht => alltime hx hi ht.1)⟩⟩
  rw [← times]
  exact (hn f x hx hi).1

end
end B1Localization
