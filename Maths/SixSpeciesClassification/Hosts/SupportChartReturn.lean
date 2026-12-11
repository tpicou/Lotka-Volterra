import Maths.SixSpeciesClassification.Hosts.SupportChartData
import Maths.SixSpeciesClassification.ContractingWindows
import Maths.SixSpeciesClassification.Hosts.B1LongAverage
import Maths.SixSpeciesClassification.Hosts.B1Persistence

/-! Localization of invariant support means and trapping in the full six-species systems.
The active coordinate facets form the zero set of the contracting monomial. -/
namespace SupportCharts
open Maths.Counterexample Maths.SixSpeciesClassification
open ResidentMeanBridge InvariantPhysicalMeans ProfileACompactFlow
open Filter Topology Set MeasureTheory Function
open B1Localization (long_average chart_iterates boundary_buffers)
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000
variable {n k : ℕ} {L : Layout n k} (F : Witness L)

def observable (U : State) (p : Species → ℕ) : CompactBoxFlow.Box U →ᵇ ℝ :=
  ∑ i, (p i : ℝ) • rateFunction F.A F.r (populations U) i

theorem observable_apply (U : State) (p : Species → ℕ) (x : CompactBoxFlow.Box U) :
    observable F U p x = ∑ i, (p i : ℝ) * affineGrowth F.A F.r x.val i := by
  simp [observable, BoundedContinuousFunction.sum_apply,rateFunction_apply,smul_eq_mul,
    populations,BoundedContinuousFunction.mkOfCompact]

def supp (U : State) (z : CompactBoxFlow.Box U) := PopulationSupport.support (fun i => populations U i) z

/-- A support cell of positive measure meets any set of full measure. -/
private theorem exists_cell {U : State} (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    {S : Finset Species} (pos : 0 < weight μ (populations U) S)
    {H : CompactBoxFlow.Box U → Prop} (aeH : ∀ᵐ z ∂(μ : Measure _), H z) :
    ∃ z, supp U z = S ∧ H z := by
  by_contra! no
  have dis : ∀ᵐ z ∂(μ : Measure _), z ∉ (supportPartition (populations U)).cell S := by
    filter_upwards [aeH] with z hz
    exact fun h => no z ((PopulationSupport.cell_eq_support _ _ _).mp h) hz
  have zero := ae_iff.mp dis
  have eq : (μ : Measure _) ((supportPartition (populations U)).cell S) = 0 := by simpa using zero
  simp [weight,eq] at pos

/-- Convert bounds checked at actual tabulated faces into a bound for
every invariant probability carried by the specified exact supports. -/
theorem mean_lower {U : State} (model : CompactBoxFlow.Model (vectorField F.A F.r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (H : Finset Species → Prop) (aeH : ∀ᵐ z ∂(μ : Measure _), H (supp U z))
    (p : Species → ℕ) (c : ℝ) (sign : ℝ)
    (bound : ∀ s : Mask, H (members s) → Feasible (F.face s) s →
      c ≤ sign * ∑ i, (p i : ℝ) * affineGrowth F.A F.r (F.face s) i) :
    c ≤ sign * ∫ z, observable F U p z ∂(μ : Measure _) := by
  let v := populations U
  let wt := weight μ v
  have dec := invariant_physical_decomposition F.A F.r U model μ (fun t ht => inv t ht.1)
  have onCell (S : Finset Species) (positive : 0 < wt S) :
      c ≤ sign * ∑ i, (p i : ℝ) * affineGrowth F.A F.r (faceMean μ v S) i := by
    obtain ⟨s,rfl⟩ := members_surjective S
    obtain ⟨z, hS, hz⟩ := exists_cell μ positive aeH
    have ph := dec.2.2.1 (members s) positive
    have eq := F.uniqueFace (fun i hi => (ph.1 i hi).2) ph.2
    have valid : Feasible (F.face s) s := fun i hi => eq ▸ (ph.1 i hi).1
    rw [eq]
    exact bound s (hS ▸ hz) valid
  have integral : (∫ z, observable F U p z ∂(μ : Measure _)) =
      ∑ S, wt S * ∑ i, (p i : ℝ) * affineGrowth F.A F.r (faceMean μ v S) i := by
    simp_rw [observable_apply]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      change (∑ i, (p i : ℝ) * ∫ z, affineGrowth F.A F.r (fun j => v j z) i ∂(μ : Measure _)) = _
      simp_rw [growth_reconstruction,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro i _
      dsimp [wt]
      ring
    · intro i _
      exact ((rateFunction F.A F.r v i).integrable _).const_mul _
  rw [integral,Finset.mul_sum]
  calc c = ∑ S, wt S * c := by rw [← Finset.sum_mul,show ∑ S, wt S = 1 from dec.2.1,one_mul]
       _ ≤ _ := Finset.sum_le_sum fun S _ => by
         rcases (dec.1 S).eq_or_lt with hz | hp
         · have h : wt S = 0 := hz.symm
           simp [h]
         · calc wt S * c ≤ wt S * (sign * _) := mul_le_mul_of_nonneg_left (onCell S hp) hp.le
                _ = _ := by ring

theorem facet_mean {U : State} (model : CompactBoxFlow.Model (vectorField F.A F.r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ) (f : Fin (n + 1)) (b : Fin 2)
    (support : ∀ᵐ z ∂(μ : Measure _), L.active f ∉ supp U z ∧ ¬ L.Rich (supp U z)) :
    1 ≤ ∫ z, observable F U (F.powers f b) z ∂(μ : Measure _) := by
  simpa only [one_mul] using mean_lower F model μ inv (fun S => L.active f ∉ S ∧ ¬ L.Rich S) support (F.powers f b) 1 1 (by
    intro s hs valid
    simpa only [one_mul] using F.expansion f b s hs.1 valid hs.2)

theorem terminal_mean {U : State} (model : CompactBoxFlow.Model (vectorField F.A F.r) U)
    (μ : ProbabilityMeasure (CompactBoxFlow.Box U))
    (inv : ∀ t ≥ 0, MeasurePreserving (model.flow t) μ μ)
    (support : ∀ᵐ z ∂(μ : Measure _), supp U z ≠ Finset.univ ∧ L.Rich (supp U z)) :
    (∫ z, observable F U F.w z ∂(μ : Measure _)) ≤ -(1:ℝ) := by
  have h := mean_lower F model μ inv (fun S => S ≠ Finset.univ ∧ L.Rich S) support F.w 1 (-1) (by
    intro s hs valid
    linarith [F.contraction s valid hs.1 hs.2])
  linarith


abbrev Box (U : State) := CompactBoxFlow.Box U
abbrev Flow (U : State) := CompactBoxFlow.Model (vectorField F.A F.r) U

def monomial {U : State} (p : Species → ℕ) (x : Box U) : ℝ := ∏ i, x.val i ^ p i
theorem monomial_cont {U : State} (p : Species → ℕ) : Continuous (monomial (U:=U) p) :=
  continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow _
theorem monomial_nn {U : State} (p : Species → ℕ) (x : Box U) : 0 ≤ monomial p x :=
  Finset.prod_nonneg fun i _ => pow_nonneg (x.property.1 i) _
theorem supp_mem {U : State} (x : Box U) (i : Species) : i ∈ supp U x ↔ 0 < x.val i :=
  PopulationSupport.mem_support _ _ _
theorem monomial_pos {U : State} (p : Species → ℕ) (x : Box U) :
    0 < monomial p x ↔ ∀ i, 0 < p i → i ∈ supp U x := by
  constructor
  · intro h i hi
    rw [supp_mem]
    by_contra! low
    have zero := le_antisymm low (x.property.1 i)
    have vanish : monomial p x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero,hi.ne'])
    linarith
  · intro h
    apply Finset.prod_pos
    intro i _
    by_cases zero : p i = 0
    · simp [zero]
    · exact pow_pos ((supp_mem x i).mp (h i (Nat.pos_of_ne_zero zero))) _

def indicator (s : Mask) (i : Species) : ℕ := if i ∈ members s then 1 else 0
def score {U : State} (x : Box U) : ℝ := ∑ k, monomial (indicator (L.node k)) x
def localScore {U : State} (f : Fin (n + 1)) (x : Box U) : ℝ := ∑ b, monomial (F.powers f b) x
theorem score_cont {U : State} : Continuous (score (L := L) (U:=U)) :=
  continuous_finsetSum _ fun k _ => monomial_cont (indicator (L.node k))
theorem local_cont {U : State} (f : Fin (n + 1)) : Continuous (localScore F (U:=U) f) :=
  continuous_finsetSum _ fun b _ => monomial_cont (F.powers f b)
theorem score_nn {U : State} (x : Box U) : 0 ≤ score (L := L) x := Finset.sum_nonneg fun _ _ => monomial_nn _ _
theorem local_nn {U : State} (f : Fin (n + 1)) (x : Box U) : 0 ≤ localScore F f x :=
  Finset.sum_nonneg fun _ _ => monomial_nn _ _
theorem score_pos {U : State} (x : Box U) : 0 < score (L := L) x ↔ L.Rich (supp U x) := by
  rw [score, Finset.sum_pos_iff_of_nonneg (fun k _ => monomial_nn _ _)]
  simp only [Finset.mem_univ,true_and,monomial_pos,indicator]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun i hi => h i (by simp [hi])⟩
  · rintro ⟨k,h⟩
    refine ⟨k,fun i hi => h ?_⟩
    by_contra miss
    simp [miss] at hi
theorem local_pos {U : State} (f : Fin (n + 1)) (x : Box U) (zero : x.val (L.active f) = 0) :
    0 < localScore F f x ↔ 0 < score (L := L) x := by
  obtain ⟨s,hs⟩ := members_surjective (supp U x)
  have miss : L.active f ∉ members s := by rw [hs,supp_mem,zero]; simp
  rw [score_pos,← hs,(F.chart f s miss),localScore,
    Finset.sum_pos_iff_of_nonneg (fun b _ => monomial_nn _ _)]
  simp only [Finset.mem_univ,true_and,monomial_pos,hs]

theorem monomial_flow {U : State} (m : Flow F U) (p : Species → ℕ) (T : ℝ) (ht : 0 ≤ T) (x : Box U) :
    monomial p (m.flow T x) = monomial p x * Real.exp (∫ t in (0:ℝ)..T, observable F U p (m.flow t x)) := by
  have path : Continuous (fun t => m.flow t x) := m.continuous.comp (continuous_id.prodMk continuous_const)
  have h := TerminalTrap.monomial_evolution p (fun i t => populations U i (m.flow t x))
    (fun i t => rateFunction F.A F.r (populations U) i (m.flow t x))
    (fun i => (populations U i).continuous.comp path)
    (fun i => (rateFunction F.A F.r (populations U) i).continuous.comp path) ht
    (fun i t h => populations_ode F.A F.r U m i x t h.1)
  simpa only [m.zero,observable_apply,rateFunction_apply,monomial,populations,
    BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk] using h

theorem supp_flow {U : State} (m : Flow F U) {t : ℝ} (ht : 0 ≤ t) (x : Box U) :
    supp U (m.flow t x) = supp U x := by
  ext i
  rw [supp_mem,supp_mem]
  have h := monomial_flow F m (fun j => if j = i then 1 else 0) t ht x
  simp [monomial,Finset.prod_ite_eq'] at h
  rw [h,mul_pos_iff_of_pos_right (Real.exp_pos _)]

def facet (U : State) (f : Fin (n + 1)) := {x : Box U | x.val (L.active f) = 0}
theorem compact_facet (U : State) (f : Fin (n + 1)) : IsCompact ((facet (L := L)) U f) :=
  (isClosed_eq ((continuous_apply (L.active f)).comp continuous_subtype_val) continuous_const).isCompact
theorem maps_facet {U : State} (m : Flow F U) {t : ℝ} (ht : 0 ≤ t) (f : Fin (n + 1)) :
    MapsTo (m.flow t) ((facet (L := L)) U f) ((facet (L := L)) U f) := by
  intro x hx
  change (m.flow t x).val (L.active f) = 0
  apply le_antisymm _ ((m.flow t x).property.1 (L.active f))
  apply le_of_not_gt
  change ¬ 0 < (m.flow t x).val (L.active f)
  rw [← supp_mem,supp_flow F m ht,supp_mem]
  exact (show x.val (L.active f) = 0 from hx).not_gt

theorem local_blocks {U : State} (m : Flow F U) (f : Fin (n + 1)) (b : Fin 2) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ (facet (L := L)) U f, (score (L := L)) x = 0 →
       T/2 < ∫ t in (0:ℝ)..T, observable F U (F.powers f b) (m.flow t x) := by
  let marker : Box U →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => x.val (L.active f) + (score (L := L)) x, ((continuous_apply (L.active f)).comp continuous_subtype_val).add (score_cont (L := L))⟩
  have h := long_average m.flow m.continuous m.add marker (observable F U (F.powers f b))
    (fun x => add_nonneg (x.property.1 (L.active f)) ((score_nn (L := L)) x)) (1/2) (by
      intro μ inv hz
      apply lt_of_lt_of_le (by norm_num : (1/2:ℝ)<1)
      apply facet_mean F m μ inv f b
      filter_upwards [hz] with x h
      change x.val (L.active f) + (score (L := L)) x = 0 at h
      have a : 0 ≤ x.val (L.active f) := x.property.1 (L.active f)
      have d := (score_nn (L := L)) x
      constructor
      · rw [supp_mem]; linarith
      · rw [← (score_pos (L := L))]; linarith)
  filter_upwards [h] with T hT
  intro x hx hd
  rw [show T/2 = (1/2:ℝ)*T by ring]
  apply hT x
  intro t ht
  change (m.flow t x).val (L.active f) + (score (L := L)) (m.flow t x) = 0
  have z : (m.flow t x).val (L.active f) = 0 := maps_facet F m ht.1 f hx
  rw [z,zero_add]
  apply le_antisymm _ ((score_nn (L := L)) _)
  apply le_of_not_gt
  rw [score_pos,supp_flow F m ht.1,← (score_pos (L := L)),hd]
  exact lt_irrefl _


private theorem sampled_scores {U : State} (m : Flow F U) :
    ∃ B > (0:ℝ), ∀ f, ∃ η > (0:ℝ), ∀ n : ℕ, ∀ x ∈ (facet (L := L)) U f,
      min η (2^n * localScore F f x) ≤ localScore F f ((m.flow B)^[n] x) := by
  have blocks := Filter.eventually_all.mpr (fun f : Fin (n + 1) =>
    Filter.eventually_all.mpr (fun b : Fin 2 => local_blocks F m f b))
  obtain ⟨B,hlarge,h⟩ := ((eventually_gt_atTop (4:ℝ)).and blocks).exists
  have hB : 0 < B := by linarith
  refine ⟨B,hB,fun f => ?_⟩
  let g (b : Fin 2) (x : Box U) := Real.exp (∫ t in (0:ℝ)..B, observable F U (F.powers f b) (m.flow t x))
  have gc (b : Fin 2) : Continuous (g b) := Real.continuous_exp.comp
    (BoundaryRepulsion.continuous_orbit_integral m.flow m.continuous _ (observable F U (F.powers f b)).continuous hB.le)
  let lo (x : Box U) := min (g 0 x) (g 1 x)
  apply chart_iterates ((compact_facet (L := L)) U f) (m.flow B) (maps_facet F m hB.le f) (localScore F f) lo
    (local_cont F f) ((gc 0).min (gc 1)) (fun x _ => local_nn F f x)
    (fun x _ => lt_min (Real.exp_pos _) (Real.exp_pos _))
  · intro x hx hv
    have z : (score (L := L)) x = 0 := le_antisymm (le_of_not_gt (fun pos =>
      (lt_irrefl (0:ℝ)) (hv ▸ (local_pos F f x hx).mpr pos))) ((score_nn (L := L)) x)
    have grow (b : Fin 2) : 2 < g b x := by
      dsimp [g]
      have := Real.add_one_le_exp (∫ t in (0:ℝ)..B, observable F U (F.powers f b) (m.flow t x))
      linarith [h f b x hx z]
    exact lt_min (grow 0) (grow 1)
  · intro x _
    unfold localScore
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [monomial_flow F m _ B hB.le]
    have low : lo x ≤ g b x := by fin_cases b <;> first | exact min_le_left _ _ | exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_right low (monomial_nn _ _)).trans_eq (mul_comm _ _)

private theorem terminal_blocks {U : State} (m : Flow F U) (f : Fin (n + 1)) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ (facet (L := L)) U f, (∀ t ∈ Icc (0:ℝ) T, c ≤ score (L := L) (m.flow t x)) →
      (∫ t in (0:ℝ)..T, observable F U F.w (m.flow t x)) < -(1/2:ℝ)*T := by
  let marker : Box U →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => x.val (L.active f) + max (c - (score (L := L)) x) 0,
      ((continuous_apply (L.active f)).comp continuous_subtype_val).add ((continuous_const.sub (score_cont (L := L))).max continuous_const)⟩
  have block := long_average m.flow m.continuous m.add marker (-(observable F U F.w))
    (fun x => add_nonneg (x.property.1 (L.active f)) (le_max_right _ _)) (1/2) (by
      intro μ inv hz
      have upper := terminal_mean F m μ inv (by
        filter_upwards [hz] with x h
        change x.val (L.active f) + max (c - (score (L := L)) x) 0 = 0 at h
        have nn : 0 ≤ x.val (L.active f) := x.property.1 (L.active f)
        have m0 := le_max_right (c-(score (L := L)) x) (0:ℝ)
        have m1 := le_max_left (c-(score (L := L)) x) (0:ℝ)
        refine ⟨fun full => ?_, ((score_pos (L := L)) x).mp (by linarith)⟩
        have mem : L.active f ∈ supp U x := full ▸ Finset.mem_univ (L.active f)
        linarith [(supp_mem x (L.active f)).mp mem])
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg]
      linarith)
  filter_upwards [block] with T hT
  intro x hx keep
  have neg := hT x (by
    intro s hs
    change (m.flow s x).val (L.active f) + max (c - (score (L := L)) (m.flow s x)) 0 = 0
    rw [show (m.flow s x).val (L.active f) = 0 from maps_facet F m hs.1 f hx,
        max_eq_right (sub_nonpos.mpr (keep s hs)),zero_add])
  simp only [BoundedContinuousFunction.coe_neg,Pi.neg_apply,intervalIntegral.integral_neg] at neg
  linarith

/-- The same neighborhood and time work on every active coordinate (facet (L := L)).
The starting threshold can be required to lie below any prescribed a0. -/
theorem boundary_return {U : State} (m : Flow F U) (a0 : ℝ) (h0 : 0 < a0) :
    ∃ a > (0:ℝ), a < a0 ∧ ∃ T > (0:ℝ), ∀ f x, x ∈ (facet (L := L)) U f → a ≤ score (L := L) x →
      a < score (L := L) (m.flow T x) ∧
      (∫ t in (0:ℝ)..T, observable F U F.w (m.flow t x)) < -(1/2:ℝ)*T := by
  obtain ⟨B,hB,gr⟩ := sampled_scores F m
  have times (n : ℕ) (x : Box U) : (m.flow B)^[n] x = m.flow (n*B) x := by
    induction n with
    | zero => simp [m.zero]
    | succ n ih =>
      rw [iterate_succ_apply',ih,m.add _ hB.le _ (by positivity),Nat.cast_succ,add_mul,one_mul]
  obtain ⟨a,ha,ha0,b,hb,late⟩ := boundary_buffers ((facet (L := L)) U) ((compact_facet (L := L)) U)
    (m.flow B) (maps_facet F m hB.le) (score (L := L)) (score_cont (L := L)) (localScore F) (local_cont F)
    (fun f x hx => local_pos F f x hx) gr a0 h0
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp late
  have every {f x} (hx : x ∈ (facet (L := L)) U f) (hi : a ≤ score (L := L) x) (j : ℕ) :
      b ≤ score (L := L) (m.flow (j*B) x) := by
    rw [← times]
    exact (hn0 n0 le_rfl f x hx hi).2 j
  let J : Set (ℝ × Box U) := Icc 0 B ×ˢ {x | b ≤ score (L := L) x}
  have compact : IsCompact J := isCompact_Icc.prod (isClosed_le continuous_const (score_cont (L := L))).isCompact
  let sweep (u : ℝ × Box U) : ℝ := score (L := L) (m.flow u.1 u.2)
  have contSweep : Continuous sweep := (score_cont (L := L)).comp m.continuous
  have posSweep (u : ℝ × Box U) (hu : u ∈ J) : 0 < sweep u := by
    obtain ⟨⟨ht,_⟩,hd⟩ : u.1 ∈ Icc 0 B ∧ b ≤ score (L := L) u.2 := hu
    exact ((score_pos (L := L)) _).mpr ((supp_flow F m ht u.2).symm ▸ ((score_pos (L := L)) _).mp (hb.trans_le hd))
  obtain ⟨c,hc,seg⟩ := compact.exists_forall_le' contSweep.continuousOn posSweep
  have alltime {f x} (hx : x ∈ (facet (L := L)) U f) (hi : a ≤ score (L := L) x) {s : ℝ} (hs : 0 ≤ s) :
      c ≤ score (L := L) (m.flow s x) := by
    let j := ⌊s/B⌋₊
    have lo : (j:ℝ)*B ≤ s := (le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg hs hB.le))
    have high : s < ((j:ℝ)+1)*B := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one _)
    have off : s-j*B ∈ Icc (0:ℝ) B := ⟨by linarith,by linarith⟩
    have h := seg (s-j*B,m.flow (j*B) x) ⟨off,every hx hi j⟩
    change c ≤ score (L := L) (m.flow (s-j*B) (m.flow (j*B) x)) at h
    rw [m.add _ off.1 _ (by positivity),add_sub_cancel] at h
    exact h
  have hbks := Filter.eventually_all.mpr (fun f : Fin (n + 1) => terminal_blocks F m f c hc)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)*B) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hB
  obtain ⟨n,hn,positive,integrals⟩ := (late.and ((lim.eventually_gt_atTop 0).and (lim.eventually hbks))).exists
  refine ⟨a,ha,ha0,n*B,positive,fun f x hx hi => ⟨?_,integrals f x hx (fun t ht => alltime hx hi ht.1)⟩⟩
  rw [← times]
  exact (hn f x hx hi).1


theorem actual_box :
    ∃ U : State, (∀ i, 1 ≤ U i) ∧ (∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita F.A F.r x i < 0) ∧
      Nonempty (Flow F U) := by
  obtain ⟨U,hu,wall⟩ := DissipativeBox.exists_inward_box F.A F.r (fun _ => 1) F.rank F.ranked F.diagonal
  have strict : ∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita F.A F.r x i < 0 :=
    fun x hx i eq => (wall x (fun j => ⟨hx.1 j,hx.2 j⟩) i eq).trans_lt (by norm_num)
  refine ⟨U,fun i => (hu i).2,strict, CompactBoxFlow.exists_model _ (smooth_vectorField F.A F.r) U
    (fun i => (hu i).1.le) ?_ ?_⟩
  · intro x _ i eq
    simp [vectorField,eq]
  · intro x hx i eq
    exact mul_nonpos_of_nonneg_of_nonpos (hx.1 i) (strict x hx i eq).le

private def line {U : State} (hu : ∀ i, 1 ≤ U i) (t : ℝ) : Box U :=
  ⟨fun i => if i = L.active 0 then max 0 (min 1 t) else 1, by
    constructor
    · intro i; change 0 ≤ if i = L.active 0 then max 0 (min 1 t) else 1
      split_ifs <;> first | exact le_max_left _ _ | exact zero_le_one
    · intro i; change (if i = L.active 0 then max 0 (min 1 t) else 1) ≤ U i
      split_ifs
      · exact (max_le zero_le_one (min_le_left _ _)).trans (hu _)
      · exact hu _⟩

private theorem line_cont {U : State} (hu : ∀ i, 1 ≤ U i) : Continuous ((line (L := L)) hu) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases h : i = L.active 0 <;> simp [h] <;> fun_prop

private theorem product_zero {U : State} (x : Box U) :
    monomial F.w x = 0 ↔ ∃ f, x ∈ (facet (L := L)) U f := by
  have weights (f) := (F.weights (L.active f)).2 ⟨f,rfl⟩
  have active (i) := (F.weights i).1
  constructor
  · intro h
    by_contra! no
    have pos : 0 < monomial F.w x := (monomial_pos F.w x).mpr fun i hi => by
      obtain ⟨f,rfl⟩ := active i hi
      exact (supp_mem x _).mpr (lt_of_le_of_ne (x.property.1 _) (Ne.symm (no f)))
    linarith
  · rintro ⟨f,hf⟩
    exact Finset.prod_eq_zero (Finset.mem_univ (L.active f)) (by
      change x.val (L.active f) ^ F.w (L.active f) = 0
      rw [show x.val (L.active f) = 0 from hf,zero_pow (weights f).ne'])

/-- The time-T image of the whole compact strip lies in its relative interior. -/
theorem rich_strict_strip {U : State} (hu : ∀ i, 1 ≤ U i) (m : Flow F U) :
    ∃ (K : Set (Box U)) (T : ℝ), IsCompact K ∧ 0 < T ∧
      (∃ y ∈ K, ∀ i, 0 < y.val i) ∧ (∀ y ∈ K, 0 < score (L:=L) y) ∧ ∀ y ∈ K,
      m.flow T y ∈ _root_.interior K ∧
        (∫ t in (0:ℝ)..T, observable F U F.w (m.flow t y)) < -(1/2:ℝ)*T := by
  let z := (line (L := L)) hu 0
  have rich : 0 < score (L := L) z := by
    apply ((score_pos (L := L)) z).mpr
    obtain ⟨j,miss⟩ := F.start
    refine ⟨j,fun i hi => (supp_mem z i).mpr ?_⟩
    have ne : i ≠ L.active 0 := fun eq => miss (eq ▸ hi)
    simp [z,line,ne]
  obtain ⟨a,ha,small,T,hT,ret⟩ := boundary_return F m ((score (L := L)) z) rich
  let K := {x : Box U | a ≤ score (L := L) x}
  let W (x : Box U) := ∫ t in (0:ℝ)..T, observable F U F.w (m.flow t x)
  have hcW : Continuous W := BoundaryRepulsion.continuous_orbit_integral _ m.continuous _
    (observable F U F.w).continuous hT.le
  let O := {x : Box U | a < score (L := L) (m.flow T x)} ∩ {x | W x < -(1/2:ℝ)*T}
  have op : IsOpen O := (isOpen_lt continuous_const
    ((score_cont (L := L)).comp (m.continuous.comp (continuous_const.prodMk continuous_id)))).inter
    (isOpen_lt hcW continuous_const)
  obtain ⟨δ,hδ,strip⟩ := TerminalTrap.compact_sublevel (N:=K)
    (isClosed_le continuous_const (score_cont (L := L))).isCompact op (monomial_cont F.w)
    (fun x _ => monomial_nn F.w x) (by
      intro x hx hzero
      obtain ⟨f,hf⟩ := (product_zero F x).mp hzero
      exact ret f x hf hx)
  let stripSet := {x : Box U | a ≤ score (L := L) x ∧ monomial F.w x ≤ δ}
  have start : ∃ y ∈ stripSet, ∀ i, 0 < y.val i := by
    have pz : monomial F.w z = 0 := (product_zero F z).mpr ⟨0, by simp [z,line,facet]⟩
    have near := (((score_cont (L := L)).comp ((line_cont (L := L)) hu)).continuousAt (x:=0)).eventually
      (lt_mem_nhds (show a < score (L := L) ((line (L := L)) hu 0) from small))
    have nearP := ((monomial_cont F.w).comp ((line_cont (L := L)) hu)).continuousAt (x:=0) |>.eventually
      (gt_mem_nhds (show monomial F.w ((line (L := L)) hu 0) < δ from pz.trans_lt hδ))
    have lim : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn,hp⟩ := (lim.eventually (near.and nearP)).exists
    let y := (line (L := L)) hu (1/((n:ℝ)+1))
    refine ⟨y,⟨hn.le,hp.le⟩,?_⟩
    intro i
    dsimp [y,line]
    split_ifs
    · exact lt_of_lt_of_le (lt_min zero_lt_one (by positivity)) (le_max_right _ _)
    · norm_num
  have closed : IsClosed stripSet := (isClosed_le continuous_const (score_cont (L := L))).inter
    (isClosed_le (monomial_cont F.w) continuous_const)
  refine ⟨stripSet,T,closed.isCompact,hT,start,fun y (hy : y ∈ stripSet) => ha.trans_le hy.1,?_⟩
  intro y hy
  obtain ⟨high,neg⟩ := strip y hy.1 hy.2
  change W y < -(1/2:ℝ)*T at neg
  refine ⟨?_,neg⟩
  let inner := {x : Box U | a < score (L := L) x} ∩ {x | monomial F.w x < δ}
  have opInner : IsOpen inner := (isOpen_lt continuous_const (score_cont (L := L))).inter
    (isOpen_lt (monomial_cont F.w) continuous_const)
  apply interior_maximal (show inner ⊆ stripSet from fun _ hx => ⟨hx.1.le,hx.2.le⟩) opInner
  refine ⟨high,?_⟩
  change monomial F.w (m.flow T y) < δ
  rw [monomial_flow F m F.w T hT.le]
  by_cases zero : monomial F.w y = 0
  · simpa [zero] using hδ
  · apply lt_of_lt_of_le _ hy.2
    apply mul_lt_of_lt_one_right (lt_of_le_of_ne (monomial_nn _ _) (Ne.symm zero))
    exact Real.exp_lt_one_iff.mpr (neg.trans (mul_neg_of_neg_of_pos (by norm_num) hT))


theorem strict_strip {U : State} (hu : ∀ i, 1 ≤ U i) (m : Flow F U) :
    ∃ (L : Set (Box U)) (T : ℝ), IsCompact L ∧ 0 < T ∧
      (∃ y ∈ L, ∀ i, 0 < y.val i) ∧ ∀ y ∈ L,
      m.flow T y ∈ _root_.interior L ∧
        (∫ t in (0:ℝ)..T, observable F U F.w (m.flow t y)) < -(1/2:ℝ)*T := by
  obtain ⟨K,T,cK,hT,start,_,ret⟩ := rich_strict_strip F hu m
  exact ⟨K,T,cK,hT,start,ret⟩

end
end SupportCharts
