import Maths.LotkaVolterraSurvivingWeights.SchurWeightLP
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Jansen's LV criterion for classical trajectories on the full orthant. -/
open Set Filter Function Topology
open scoped BoundedContinuousFunction
namespace Maths.LotkaVolterraRelayReduction.JansenPermanence
open Maths.SixSpeciesClassification ResidentMeanBridge SchurWeights RelayChain.BoxFlow
noncomputable section
variable {I E : Type*} [Fintype I] [DecidableEq I]

def field (A : I → I → ℝ) (r y : I → ℝ) (i : I) := y i * affineGrowth A r y i

/-- A classical trajectory on the forward half-line. Values at negative times
have no role, and no differentiability assumption at the endpoint is needed. -/
def Trajectory (A : I → I → ℝ) (r : I → ℝ) (x : ℝ → I → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t > 0, HasDerivAt x (field A r (x t)) t

omit [DecidableEq I] in
private theorem coordinate_factor {A : I → I → ℝ} {r : I → ℝ} {x : ℝ → I → ℝ}
    (sol : Trajectory A r x) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c > (0:ℝ), x t i = x 0 i * c := by
  let y := fun s : ℝ => x (max s 0)
  have path : Continuous y := sol.1.comp_continuous (continuous_id.max continuous_const)
    (fun s => le_max_right s 0)
  have growth : Continuous (fun s => affineGrowth A r (y s) i) :=
    continuous_const.add (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul ((continuous_apply j).comp path)))
  have ev := TerminalTrap.coordinate_evolution (fun s => y s i)
    (fun s => affineGrowth A r (y s) i) ((continuous_apply i).comp path) growth ht (by
      intro u hu
      have same : (fun s => y s i) =ᶠ[𝓝 u] (fun s => x s i) := by
        filter_upwards [eventually_gt_nhds hu.1] with s hs using by simp [y, max_eq_left hs.le]
      simpa only [y, max_eq_left hu.1.le, field] using
        ((hasDerivAt_pi.mp (sol.2 u hu.1) i).congr_of_eventuallyEq same))
  exact ⟨_,Real.exp_pos _,by simpa only [y, max_eq_left ht, max_self] using ev⟩

/-- A smooth auxiliary field agrees with LV below M and is tangent at M+1. -/
private def cutoff (A : I → I → ℝ) (r : I → ℝ) (M : ℝ) (y : I → ℝ) (i : I) :=
  Real.smoothTransition (M+1-y i) * field A r y i

omit [DecidableEq I] in
private theorem cutoff_eq {A : I → I → ℝ} {r : I → ℝ} {M : ℝ} {y : I → ℝ}
    (hy : ∀ i, y i ≤ M) : cutoff A r M y = field A r y := by
  ext i
  simp [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ M+1-y i by linarith [hy i])]

/-- A single lower bound works for every trajectory whose tail lies below M,
even if the time of entry depends on the trajectory. The auxiliary box flow
and its invariant compact subset are constructed from the coefficients. -/
theorem bounded_tails (A : I → I → ℝ) (r : I → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (S : Finset I) (hS : S.Nonempty) (p : S → ℝ) (hp : ∀ i, 0 < p i)
    (faces : SelectivePersistence.FaceWeights A r S p) :
    ∃ d > (0:ℝ), ∀ x : ℝ → I → ℝ, Trajectory A r x → (∀ i, 0 ≤ x 0 i) →
      (∀ i ∈ S, 0 < x 0 i) → (∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ M) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ x t i ∧ x t i ≤ M := by
  let U := fun _ : I => M+1
  have smooth : ContDiff ℝ 1 (cutoff A r M) := by
    apply contDiff_pi.mpr
    intro i
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ i))).mul
      ((contDiff_apply ℝ ℝ i).mul (contDiff_const.add (ContDiff.sum
        (fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)))))
  obtain ⟨D⟩ := exists_model (cutoff A r M) smooth U (fun i => by dsimp [U]; linarith)
    (fun y _ i hi => by simp [cutoff,field,hi])
    (fun y _ i hi => by simp [cutoff,hi,U])
  let core : Set (Box U) := {z | ∀ t ≥ 0, ∀ i, (D.flow t z).val i ≤ M}
  have closed : IsClosed core := by
    simp only [core, Set.ofPred_forall]
    exact isClosed_iInter (fun t => isClosed_iInter (fun _ => isClosed_iInter (fun i =>
      isClosed_le ((continuous_apply i).comp (continuous_subtype_val.comp
        (D.continuous.comp (continuous_const.prodMk continuous_id)))) continuous_const)))
  let : CompactSpace (Box U) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace core := isCompact_iff_compactSpace.mp closed.isCompact
  let F (t : ℝ) (z : core) : core :=
    ⟨D.flow (max t 0) z.val, fun u hu i => by
      rw [D.add _ hu _ (le_max_right _ _)]
      exact z.property _ (add_nonneg (le_max_right _ _) hu) i⟩
  let v : I → core →ᵇ ℝ := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨fun z => z.val.val i, (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  have hF : Continuous (uncurry F) := by
    apply Continuous.subtype_mk
    exact D.continuous.comp ((continuous_fst.max continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have h0 (z : core) : F 0 z = z := Subtype.ext (by simp [F,D.zero])
  have hadd (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) (z : core) :
      F s (F t z) = F (t+s) z := by
    apply Subtype.ext
    simp only [F, max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg ht hs)]
    exact D.add _ hs _ ht _
  have ode (i : I) (z : core) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => v i (F s z)) (v i (F t z) * affineGrowth A r (fun j => v j (F t z)) i) t := by
    have same : (fun s => v i (F s z)) =ᶠ[𝓝 t] (fun s => (D.flow s z.val).val i) := by
      filter_upwards [eventually_gt_nhds ht] with s hs using by simp [v,F,max_eq_left hs.le]
    have deriv := D.deriv z.val t ht
    rw [cutoff_eq (z.property t ht.le)] at deriv
    convert (hasDerivAt_pi.mp deriv i).congr_of_eventuallyEq same using 1
    change (D.flow (max t 0) z.val).val i * affineGrowth A r (D.flow (max t 0) z.val).val i = _
    rw [max_eq_left ht.le]
    rfl
  obtain ⟨d,hd,lower⟩ := SelectivePersistence.persistence A r S hS p hp faces
    v F hF h0 hadd (fun i z => z.val.property.1 i) ode
  refine ⟨d,hd,fun x sol nonneg pos bounded => ?_⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp bounded
  let t₀ := max a 1
  have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have physical (t : ℝ) (ht : 0 ≤ t) (i : I) : 0 ≤ x t i := by
    obtain ⟨c,hc,he⟩ := coordinate_factor sol i ht
    rw [he]; exact mul_nonneg (nonneg i) hc.le
  let y : Box U := ⟨x t₀, physical _ ht₀.le, fun i =>
    (ha _ (le_max_left _ _) i).trans (by dsimp [U]; linarith)⟩
  have shifted : ForwardSolution (cutoff A r M) (fun s => x (t₀+s)) := by
    intro s hs
    rw [cutoff_eq (fun i => ha _ ((le_max_left a 1).trans (le_add_of_nonneg_right hs)) i)]
    have move : HasDerivAt (fun u : ℝ => t₀+u) 1 s := by simpa using (hasDerivAt_id s).const_add t₀
    simpa [Function.comp_def] using (sol.2 _ (add_pos_of_pos_of_nonneg ht₀ hs)).scomp s move
  have agrees := D.agrees _ shifted y (by simp [y])
  let yc : core := ⟨y, fun t ht i => by
    rw [← agrees t ht]; exact ha _ ((le_max_left a 1).trans (le_add_of_nonneg_right ht)) i⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (lower yc (by
    intro i hi
    obtain ⟨c,hc,he⟩ := coordinate_factor sol i ht₀.le
    change 0 < x t₀ i
    rw [he]; exact mul_pos (pos i hi) hc))
  apply eventually_atTop.mpr
  refine ⟨t₀ + max b 0, fun t ht i hi => ?_⟩
  have hs : 0 ≤ t-t₀ := by linarith [le_max_right b 0]
  have hbt : b ≤ t-t₀ := by linarith [le_max_left b 0]
  have low := hb (t-t₀) hbt i hi
  change d ≤ (D.flow (max (t-t₀) 0) y).val i at low
  rw [max_eq_left hs, ← agrees _ hs, add_sub_cancel _ _] at low
  exact ⟨low, ha _ (by dsimp [t₀] at *; linarith [le_max_left a 1]) i⟩

/-- Fixed-point inequalities imply the exact-support form used by persistence. -/
theorem faceWeights_of_certificate (A : I → I → ℝ) (r : I → ℝ) (S : Finset I)
    (w : I → ℝ) (outside : ∀ i ∉ S, w i = 0)
    (cert : Certificate (affineGrowth A r) S w) :
    SelectivePersistence.FaceWeights A r S (fun i => w i) := by
  classical
  intro T missing x hr hz
  obtain ⟨k,hk,hkt⟩ := Finset.not_subset.mp missing
  have hn (i : I) : 0 ≤ x i := by
    by_cases hi : i ∈ T
    · exact (hr i hi).1.le
    · simp [hz i hi]
  have eq (i : I) : x i * affineGrowth A r x i = 0 := by
    by_cases hi : i ∈ T
    · simp [(hr i hi).2]
    · simp [hz i hi]
  have h := cert x hn ⟨k,hk,hz k hkt⟩ eq
  rw [Finset.sum_coe_sort S (fun i => w i * affineGrowth A r x i),
    Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [outside i hi])]
  exact h

/-- Persistence after deletion from the signed source equations and a tail
bound for the trajectories under consideration. -/
theorem schur_persistence (B : Blocks I E) (S : Finset I) (hS : S.Nonempty)
    (w : I → ℝ) (pos : ∀ i ∈ S, 0 < w i) (outside : ∀ i ∉ S, w i = 0)
    (scores : ∀ x z, B.Signed S x z → 0 < ∑ i, w i * B.kept x z i)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ d > (0:ℝ), ∀ x : ℝ → I → ℝ, Trajectory B.reducedA B.reducedR x →
      (∀ i, 0 ≤ x 0 i) → (∀ i ∈ S, 0 < x 0 i) → (∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ M) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ x t i ∧ x t i ≤ M :=
  bounded_tails _ _ M hM S hS _ (fun i => pos i i.property)
    (faceWeights_of_certificate _ _ S w outside ((B.certificate_iff_signed S w).2 scores))

/-- The finite systems give uniform persistence of the selected species on
every reduced trajectory with a common eventual upper bound. -/
theorem schur_persistence_of_LP [Fintype E] (B : Blocks I E) (S : Finset I) (hS : S.Nonempty)
    (w : I → ℝ) (pos : ∀ i ∈ S, 0 < w i) (outside : ∀ i ∉ S, w i = 0)
    (U : Finset (I ⊕ E)) (targets : ∀ i ∈ S, Sum.inl i ∈ U) (v : E → ℝ)
    (source : Certificate B.sourceRate U (Sum.elim w v))
    (tests : ∀ T : Finset I, ¬ S ⊆ T → ∀ a : E, ¬ ∃ c X Z, B.BadLP T a w c X Z)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ d > (0:ℝ), ∀ x : ℝ → I → ℝ, Trajectory B.reducedA B.reducedR x →
      (∀ i, 0 ≤ x 0 i) → (∀ i ∈ S, 0 < x 0 i) → (∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ M) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ x t i ∧ x t i ≤ M :=
  schur_persistence B S hS w pos outside ((B.certificate_iff_signed S w).1
    ((B.survives_iff_LP_infeasible S w U targets v source).2 tests)) M hM

/-- No deletion and all species selected. Under uniform ultimate boundedness,
every positive LV trajectory eventually stays in the same interior rectangle. -/
theorem jansen_bounds [Nonempty I] (A : I → I → ℝ) (r w : I → ℝ) (pos : ∀ i, 0 < w i)
    (invasion : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
      (∀ i, x i * affineGrowth A r x i = 0) → 0 < ∑ i, w i * affineGrowth A r x i)
    (M : ℝ) (hM : 0 ≤ M)
    (bounded : ∀ x, Trajectory A r x → (∀ i, 0 ≤ x 0 i) → ∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ M) :
    ∃ d > (0:ℝ), ∀ x, Trajectory A r x → (∀ i, 0 < x 0 i) →
      ∀ᶠ t : ℝ in atTop, ∀ i, d ≤ x t i ∧ x t i ≤ M := by
  let B := noDeletion A r
  have cert : Certificate (affineGrowth B.reducedA B.reducedR) Finset.univ w := by
    simp only [B, noDeletion_A, noDeletion_r]
    exact fun x hn ⟨i,_,hi⟩ eq => invasion x hn ⟨i,hi⟩ eq
  obtain ⟨d,hd,h⟩ := schur_persistence B Finset.univ Finset.univ_nonempty w
    (fun i _ => pos i) (by simp) ((B.certificate_iff_signed _ _).1 cert) M hM
  refine ⟨d,hd,fun x sol hx => ?_⟩
  have nonneg (i : I) := (hx i).le
  simpa only [Finset.mem_univ, forall_const] using h x
    (by simpa only [B,noDeletion_A,noDeletion_r] using sol)
    nonneg (fun i _ => hx i) (bounded x sol nonneg)

omit [DecidableEq I] in
/-- On a bounded boundary equilibrium set, a common positive perturbation
of the weights preserves every strict invasion inequality. -/
theorem perturb_boundary_weights [Nonempty I] (A : I → I → ℝ) (r w : I → ℝ)
    (invasion : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
      (∀ i, x i * affineGrowth A r x i = 0) → 0 < ∑ i, w i * affineGrowth A r x i)
    (M : ℝ) (hM : 0 ≤ M) (bound : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) →
      (∀ i, x i * affineGrowth A r x i = 0) → ∀ i, x i ≤ M) :
    ∃ ε > (0:ℝ), ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
      (∀ i, x i * affineGrowth A r x i = 0) → 0 < ∑ i, (w i + ε) * affineGrowth A r x i := by
  let boundary : Set (I → ℝ) := {x | ∃ i, x i = 0}
  let fixed : Set (I → ℝ) := {x | ∀ i, x i * affineGrowth A r x i = 0}
  let C := (Icc (0 : I → ℝ) (fun _ => M) ∩ boundary) ∩ fixed
  have cg (i : I) : Continuous (fun x => affineGrowth A r x i) :=
    continuous_const.add (continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j)))
  have cb : IsClosed boundary := by
    simp only [boundary, Set.ofPred_exists]
    exact isClosed_iUnion_of_finite (fun i => isClosed_eq (continuous_apply i) continuous_const)
  have cf : IsClosed fixed := by
    simp only [fixed, Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_eq ((continuous_apply i).mul (cg i)) continuous_const)
  have compact : IsCompact C := (isCompact_Icc.inter_right cb).inter_right cf
  have nonempty : C.Nonempty :=
    ⟨0, ⟨⟨le_rfl,fun _ => hM⟩, ⟨Classical.arbitrary I,rfl⟩⟩, fun _ => zero_mul _⟩
  let score := fun x => ∑ i, w i * affineGrowth A r x i
  let slope := fun x => ∑ i, affineGrowth A r x i
  let ratio := fun x => score x / (1 + |slope x|)
  have cs : Continuous score := continuous_finsetSum _ (fun i _ => continuous_const.mul (cg i))
  have cl : Continuous slope := continuous_finsetSum _ (fun i _ => cg i)
  have denom (x) : 0 < 1 + |slope x| := by positivity
  have cr : Continuous ratio := cs.div (continuous_const.add cl.abs) (fun x => (denom x).ne')
  obtain ⟨y,hy,least⟩ := compact.exists_isMinOn nonempty cr.continuousOn
  have eps : 0 < ratio y := div_pos (invasion y hy.1.1.1 hy.1.2 hy.2) (denom y)
  refine ⟨ratio y,eps,fun x hn hb he => ?_⟩
  have hx : x ∈ C := ⟨⟨⟨hn,bound x hn he⟩,hb⟩,he⟩
  have margin : ratio y * (1 + |slope x|) ≤ score x :=
    (le_div_iff₀ (denom x)).mp (least hx)
  have control := mul_nonneg eps.le (show 0 ≤ |slope x| + slope x by linarith [neg_abs_le (slope x)])
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  change 0 < score x + ratio y * slope x
  nlinarith

/-- Whole-orthant form of Jansen's sufficient condition. Uniform boundedness
of the global orbits includes a forward trajectory through each initial state.
The conclusion exhibits a single compact interior absorbing set. -/
theorem jansen [Nonempty I] (A : I → I → ℝ) (r w : I → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (invasion : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
      (∀ i, x i * affineGrowth A r x i = 0) → 0 < ∑ i, w i * affineGrowth A r x i)
    (global : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → ∃ x, Trajectory A r x ∧ x 0 = y)
    (M : ℝ) (hM : 0 ≤ M)
    (bounded : ∀ x, Trajectory A r x → (∀ i, 0 ≤ x 0 i) → ∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ M) :
    ∃ C : Set (I → ℝ), IsCompact C ∧ C ⊆ {y | ∀ i, 0 < y i} ∧
      (∀ y : I → ℝ, (∀ i, 0 < y i) → ∃ x, Trajectory A r x ∧ x 0 = y ∧
        ∀ᶠ t : ℝ in atTop, x t ∈ C) ∧
      ∀ x, Trajectory A r x → (∀ i, 0 < x 0 i) → ∀ᶠ t : ℝ in atTop, x t ∈ C := by
  have fixed_bound (y : I → ℝ) (hn : ∀ i, 0 ≤ y i) (he : ∀ i, y i * affineGrowth A r y i = 0) :
      ∀ i, y i ≤ M := by
    have rest : field A r y = 0 := funext he
    have sol : Trajectory A r (fun _ => y) :=
      ⟨continuousOn_const, fun t _ => by rw [rest]; exact hasDerivAt_const t y⟩
    obtain ⟨_,upper⟩ := (bounded _ sol hn).exists
    exact upper
  obtain ⟨ε,hε,strict⟩ := perturb_boundary_weights A r w invasion M hM fixed_bound
  obtain ⟨d,hd,tail⟩ := jansen_bounds A r (fun i => w i + ε)
    (fun i => add_pos_of_nonneg_of_pos (nonneg i) hε) strict M hM bounded
  let C := Icc (fun _ : I => d) (fun _ => M)
  have absorb (x) (sol : Trajectory A r x) (positive : ∀ i, 0 < x 0 i) :
      ∀ᶠ t : ℝ in atTop, x t ∈ C := by
    filter_upwards [tail x sol positive] with t h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  refine ⟨C,isCompact_Icc,fun y hy i => hd.trans_le (hy.1 i),?_,absorb⟩
  intro y hy
  obtain ⟨x,sol,start⟩ := global y (fun i => (hy i).le)
  exact ⟨x,sol,start,absorb x sol (by simpa only [start] using hy)⟩

end
end Maths.LotkaVolterraRelayReduction.JansenPermanence
