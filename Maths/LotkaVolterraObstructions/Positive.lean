import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Convergence of a diagonally stable Lotka–Volterra system to a saturated
equilibrium, in arbitrary finite dimension. The scalar dissipation estimate
and coordinate entropy calculus follow the public six-species proof in
Maths/Counterexample/Connections.lean, commit 7260b21. -/

namespace RelayChain.Positive

open Set Filter Topology
noncomputable section

private theorem increment_le {u d : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (d t) t)
    (hd : ∀ t ∈ Icc a b, d t ≤ c) : u b - u a ≤ c*(b-a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  rw [(hu t (interior_subset ht)).deriv]
  exact hd t (interior_subset ht)

/-- A version of the dissipation argument needing no measure theory. A positive
excursion of `D` has a minimum rightward duration if its derivative is bounded
below. Late excursions would force a fixed further drop of the nonnegative
energy `E`, contradicting its infimum. -/
theorem dissipation_tendsto_zero
    {E D e d : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (e t) t)
    (hD : ∀ t, 0 ≤ t → HasDerivAt D (d t) t)
    (hEn : ∀ t, 0 ≤ t → 0 ≤ E t) (hDn : ∀ t, 0 ≤ t → 0 ≤ D t)
    (hed : ∀ t, 0 ≤ t → e t ≤ -D t)
    (hdd : ∀ t, 0 ≤ t → -M ≤ d t) : Tendsto D atTop (𝓝 0) := by
  let S := E '' Ici 0
  have hS : S.Nonempty := ⟨E 0, 0, (show (0:ℝ) ≤ 0 from le_rfl), rfl⟩
  have hb : BddBelow S := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hEn t ht⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε/(2*M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδeq : M*δ = ε/2 := by dsimp [δ]; field_simp
  obtain ⟨_, ⟨T, hT, rfl⟩, hlow⟩ := exists_lt_of_csInf_lt hS
    (show sInf S < sInf S + (ε/2)*δ by nlinarith)
  refine ⟨T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans hT ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hDn t ht0)]
  by_contra! hhigh
  have hdec := increment_le (u := E) (c := 0) ht
    (fun s hs => hE s (le_trans hT hs.1))
    (fun s hs => le_trans (hed s (le_trans hT hs.1)) (neg_nonpos.mpr (hDn s (le_trans hT hs.1))))
  have hkeep (s : ℝ) (hs : s ∈ Icc t (t+δ)) : ε/2 ≤ D s := by
    have hill := increment_le (u := fun z => -D z) (d := fun z => -d z) (c := M) hs.1
      (fun z hz => (hD z (le_trans ht0 hz.1)).neg)
      (fun z hz => by linarith [hdd z (le_trans ht0 hz.1)])
    have hwidth := mul_le_mul_of_nonneg_left (show s-t ≤ δ by linarith [hs.2]) hM.le
    linarith
  have hstep := increment_le (u := E) (c := -(ε/2)) (a := t) (b := t+δ) (by linarith)
    (fun s hs => hE s (le_trans ht0 hs.1))
    (fun s hs => le_trans (hed s (le_trans ht0 hs.1)) (neg_le_neg (hkeep s hs)))
  have hfloor : sInf S ≤ E (t+δ) := csInf_le hb ⟨t+δ, by exact add_nonneg ht0 hδ.le, rfl⟩
  linarith

/-- Relative entropy of one positive coordinate. -/
def coordinateEntropy (a u : ℝ) := u - a - a*(Real.log u - Real.log a)

theorem coordinateEntropy_nonneg {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 ≤ coordinateEntropy a u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu ha)
  rw [Real.log_div hu.ne' ha.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha.le
  have hcancel : a * (u/a-1) = u-a := by field_simp
  unfold coordinateEntropy
  linarith

theorem coordinateEntropy_derivative {y : ℝ → ℝ} {a f t : ℝ}
    (hy : HasDerivAt y (y t * f) t) (hp : 0 < y t) :
    HasDerivAt (fun s => coordinateEntropy a (y s)) ((y t-a)*f) t := by
  have hl : HasDerivAt (fun s => Real.log (y s)) f t := by
    simpa [hp.ne'] using hy.log hp.ne'
  convert (hy.sub_const a).sub ((hl.sub_const (Real.log a)).const_mul a) using 1 <;>
    first | rfl | ring



/-- A global linear bound holds throughout the positive orthant, including
when the target coordinate is zero. -/
private theorem bound_of_entropy {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) :
    u ≤ 2 * coordinateEntropy a u + 2*a := by
  rcases eq_or_lt_of_le ha with he | h
  · subst a
    simp only [coordinateEntropy, sub_zero, zero_mul, mul_zero, add_zero]
    linarith
  have h2 := mul_nonneg (by positivity : 0 ≤ 2*Real.sqrt a)
    (coordinateEntropy_nonneg (Real.sqrt_pos.2 h) (Real.sqrt_pos.2 hu))
  unfold coordinateEntropy at h2 ⊢
  rw [Real.log_sqrt hu.le, Real.log_sqrt ha] at h2
  have h3 : (Real.sqrt u - Real.sqrt a)^2 ≤ u-a-(Real.sqrt a)^2*(Real.log u-Real.log a) := by
    nlinarith only [h2, Real.sq_sqrt hu.le, Real.sq_sqrt ha]
  rw [Real.sq_sqrt ha] at h3
  nlinarith only [h3, sq_nonneg (Real.sqrt u - 2 * Real.sqrt a), Real.sq_sqrt hu.le,
    Real.sq_sqrt ha]

variable {ι : Type*} [Fintype ι]

def growth (B : ι → ι → ℝ) (r y : ι → ℝ) (i : ι) : ℝ :=
  r i + ∑ j, B i j * y j

def quadratic (B : ι → ι → ℝ) (d v : ι → ℝ) : ℝ :=
  ∑ i, d i * v i * ∑ j, B i j * v j

/-- Quantitative form of strict diagonal stability. -/
def Coercive (B : ι → ι → ℝ) (d : ι → ℝ) (c : ℝ) : Prop :=
  ∀ v : ι → ℝ, quadratic B d v ≤ -c * ∑ i, (v i)^2

/-- Strict negativity of the diagonal quadratic form supplies a single
coercivity constant for the entire finite-dimensional space. -/
theorem coercive_of_strict {B : ι → ι → ℝ} {d : ι → ℝ}
    (hneg : ∀ v : ι → ℝ, v ≠ 0 → quadratic B d v < 0) :
    ∃ c > 0, Coercive B d c := by
  classical
  let sq (v : ι → ℝ) := ∑ i, (v i)^2
  let K := {v : ι → ℝ | sq v = 1}
  have zeroSq : sq 0 = 0 := by simp [sq]
  have posSq {v : ι → ℝ} (hv : v ≠ 0) : 0 < sq v := by
    by_contra! hn
    apply hv
    funext i
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => (v j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change (v i)^2 ≤ sq v at hi
    change v i = 0
    nlinarith
  have compact : IsCompact K := by
    apply isCompact_Icc.of_isClosed_subset (s := Icc (fun _ : ι => (-1:ℝ)) (fun _ => 1))
    · apply isClosed_eq _ continuous_const
      dsimp [sq]
      fun_prop
    · intro v hv
      have each (i : ι) : (v i)^2 ≤ 1 := by
        calc
          (v i)^2 ≤ sq v := Finset.single_le_sum (s := Finset.univ)
            (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
          _ = 1 := hv
      exact ⟨fun i => by nlinarith [each i], fun i => by nlinarith [each i]⟩
  have normalized {v : ι → ℝ} (hv : v ≠ 0) :
      (fun i => v i / Real.sqrt (sq v)) ∈ K := by
    have h := posSq hv
    change (∑ i, (v i / Real.sqrt (sq v))^2) = 1
    simp only [div_pow, Real.sq_sqrt h.le, ← Finset.sum_div]
    exact div_self h.ne'
  by_cases nonempty : K.Nonempty
  · obtain ⟨v, hv, hmin⟩ := compact.exists_isMinOn nonempty (f := fun w => -quadratic B d w)
      (by unfold quadratic; fun_prop)
    have vne : v ≠ 0 := by
      rintro rfl
      change sq 0 = 1 at hv
      linarith
    refine ⟨-quadratic B d v, neg_pos.mpr (hneg v vne), fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw, quadratic]
    let R := Real.sqrt (sq w)
    have sqR : R^2 = sq w := Real.sq_sqrt (posSq hw).le
    have hsum (i : ι) : (∑ j, B i j * (w j / R)) = (∑ j, B i j * w j) / R := by
      simp [mul_div_assoc, Finset.sum_div]
    have rescale : quadratic B d (fun i => w i / R) = quadratic B d w / R^2 := by
      unfold quadratic
      conv_rhs => rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsum i]
      ring
    have h := hmin (normalized hw)
    change -quadratic B d v ≤ -quadratic B d (fun i => w i / R) at h
    rw [rescale, sqR, ← neg_div] at h
    have hm := (le_div_iff₀ (posSq hw)).mp h
    change quadratic B d w ≤ -(-quadratic B d v) * sq w
    linarith
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv, quadratic]
    exact (nonempty ⟨_, normalized hv⟩).elim

def energy (d a y : ι → ℝ) : ℝ := ∑ i, d i * coordinateEntropy (a i) (y i)

def drift (B : ι → ι → ℝ) (r d a y : ι → ℝ) : ℝ :=
  ∑ i, d i * (y i - a i) * growth B r y i

private theorem energyTerm_nonneg {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) :
    0 ≤ coordinateEntropy a u := by
  rcases eq_or_lt_of_le ha with he | h
  · subst a
    simpa [coordinateEntropy] using hu.le
  exact coordinateEntropy_nonneg h hu

theorem drift_le {B : ι → ι → ℝ} {r d a y : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hy : ∀ i, 0 ≤ y i) (hsat : ∀ i, growth B r a i ≤ 0)
    (heq : ∀ i, a i * growth B r a i = 0) :
    drift B r d a y ≤ quadratic B d (y-a) := by
  apply Finset.sum_le_sum
  intro i _
  have rate : growth B r y i =
      growth B r a i + ∑ j, B i j * (y j-a j) := by
    simp only [growth, mul_sub, Finset.sum_sub_distrib]
    ring
  have rem : d i * ((y i - a i) * growth B r a i) ≤ 0 := by
    rw [sub_mul, heq, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hd i)
      (mul_nonpos_of_nonneg_of_nonpos (hy i) (hsat i))
  simp only [Pi.sub_apply]
  rw [rate, mul_add, mul_assoc (d i) (y i - a i)]
  linarith

private theorem energy_trajectory {B : ι → ι → ℝ} {r d a : ι → ℝ} {x : ℝ → ι → ℝ}
    {t : ℝ} (hp : ∀ i, 0 < x t i)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x t i * growth B r (x t) i) t) :
    HasDerivAt (fun s => energy d a (x s)) (drift B r d a (x t)) t := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa [mul_assoc] using (coordinateEntropy_derivative (a := a i) (hx i) (hp i)).const_mul (d i)

/-- Every positive forward solution converges to any saturated equilibrium
for which the interaction matrix has a strict quantitative diagonal certificate.
No boundedness, invasion margin, or prior convergence is assumed. -/
theorem saturated_convergence {B : ι → ι → ℝ} {r d a : ι → ℝ} {c : ℝ}
    (hd : ∀ i, 0 < d i) (hc : 0 < c) (hcert : Coercive B d c)
    (ha : ∀ i, 0 ≤ a i) (hsat : ∀ i, growth B r a i ≤ 0)
    (heq : ∀ i, a i * growth B r a i = 0) {x : ℝ → ι → ℝ}
    (hp : ∀ t ≥ 0, ∀ i, 0 < x t i)
    (hx : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => x s i)
      (x t i * growth B r (x t) i) t) : Tendsto x atTop (𝓝 a) := by
  classical
  let E (t : ℝ) := energy d a (x t)
  let e (t : ℝ) := drift B r d a (x t)
  have hder (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (e t) t :=
    energy_trajectory (hp t ht) (hx t ht)
  have hnon (t : ℝ) (ht : 0 ≤ t) (i : ι) :
      0 ≤ d i * coordinateEntropy (a i) (x t i) :=
    mul_nonneg (hd i).le (energyTerm_nonneg (ha i) (hp t ht i))
  have hEn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ E t := Finset.sum_nonneg (fun i _ => hnon t ht i)
  have hdrop (t : ℝ) (ht : 0 ≤ t) :
      e t ≤ -c * ∑ i, (x t i-a i)^2 :=
    (drift_le (fun i => (hd i).le) (fun i => (hp t ht i).le) hsat heq).trans (hcert _)
  have hmax (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0 := by
    have h := increment_le (a := 0) (b := t) (c := 0) ht
      (fun s hs => hder s hs.1)
      (fun s hs => (hdrop s hs.1).trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hc.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    linarith
  let U (i : ι) := 2 * (E 0 / d i) + 2*a i
  have box (t : ℝ) (ht : 0 ≤ t) : x t ∈ Icc (0 : ι → ℝ) U := by
    refine ⟨fun i => (hp t ht i).le, fun i => ?_⟩
    have term := (Finset.single_le_sum (s := Finset.univ)
      (fun j _ => hnon t ht j) (Finset.mem_univ i)).trans (hmax t ht)
    have cap : coordinateEntropy (a i) (x t i) ≤ E 0 / d i :=
      (le_div_iff₀ (hd i)).mpr (by simpa [mul_comm] using term)
    exact (bound_of_entropy (ha i) (hp t ht i)).trans (by dsimp [U]; linarith)
  rw [tendsto_pi_nhds]
  intro i
  let D (t : ℝ) := c*(x t i-a i)^2
  let slope (y : ι → ℝ) := c*(2*(y i-a i)*(y i*growth B r y i))
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (slope (x t)) t := by
    convert (((hx t ht i).sub_const (a i)).pow 2).const_mul c using 1
    dsimp [slope]
    ring
  have cont : Continuous slope := by
    dsimp [slope, growth]
    fun_prop
  obtain ⟨m,hm⟩ := (isCompact_Icc.image cont : IsCompact (slope '' Icc 0 U)).bddBelow
  have hlim : Tendsto D atTop (𝓝 0) := by
    apply dissipation_tendsto_zero (M := max 1 (-m))
      (lt_of_lt_of_le zero_lt_one (le_max_left ..)) hder hD hEn
      (fun t _ => mul_nonneg hc.le (sq_nonneg _))
    · intro t ht
      have hs := Finset.single_le_sum (s := Finset.univ) (f := fun j => (x t j-a j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact (hdrop t ht).trans (by dsimp [D]; nlinarith [mul_le_mul_of_nonneg_left hs hc.le])
    · intro t ht
      have h := hm (Set.mem_image_of_mem slope (box t ht))
      linarith [le_max_right (1 : ℝ) (-m)]
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨T,hT⟩ := hlim (c*ε^2) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have h := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ D t from mul_nonneg hc.le (sq_nonneg _))] at h
  have sq : (x t i-a i)^2 < ε^2 := (mul_lt_mul_iff_right₀ hc).mp h
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

open Metric MeasureTheory
open scoped NNReal

private theorem bounded_lipschitz_trajectory (F : (ι → ℝ) → (ι → ℝ)) (K L : ℝ≥0)
    (hk : LipschitzWith K F) (hL : ∀ u, ‖F u‖ ≤ L) (z : (ι → ℝ)) :
    ∃ x : ℝ → (ι → ℝ), x 0 = z ∧ ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t := by
  have single (T : ℝ) (hT : 0 < T) :
      ∃ y : ℝ → (ι → ℝ), y 0 = z ∧ ∀ t ∈ Ioo (-1) T, HasDerivAt y (F (y t)) t := by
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



private def clip (U x : ι → ℝ) (i : ι) : ℝ := max (-U i) (min (U i) (x i))

private theorem clip_lipschitz (U : (ι → ℝ)) : LipschitzWith 1 (clip U) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  have h : LipschitzWith 1 (fun u : ℝ => max (-U i) (min (U i) u)) :=
    (LipschitzWith.id.const_min _).const_max _
  exact (by simpa only [clip, NNReal.coe_one, one_mul] using h.dist_le_mul (x i) (y i) :
    dist (clip U x i) (clip U y i) ≤ dist (x i) (y i)) |>.trans (dist_le_pi_dist x y i)



/-- Globally solve a bounded, Lipschitz cut-off of the actual LV field.
Its scalar factor equals one inside the prescribed ball and is nonnegative everywhere. -/
private theorem cutoff_solution (B : ι → ι → ℝ) (r z : ι → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ (x : ℝ → ι → ℝ) (q : (ι → ℝ) → ℝ), x 0 = z ∧ Continuous q ∧
      (∀ v, 0 ≤ q v) ∧ (∀ v, ‖v‖ ≤ R → q v = 1) ∧
      ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => x s i)
        (x t i * (q (x t) * growth B r (x t) i)) t := by
  let U : ι → ℝ := fun _ => R+1
  let P (v : ι → ℝ) (i : ι) := v i * growth B r v i
  let q (v : ι → ℝ) := max 0 (min 1 (R+1-‖v‖))
  have hq0 (v) : 0 ≤ q v := le_max_left ..
  have hq1 (v) : q v ≤ 1 := max_le zero_le_one (min_le_left ..)
  have qlip : LipschitzWith 1 q := by
    have h : LipschitzWith 1 (fun v : ι → ℝ => R+1-‖v‖) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      have diff : R+1-‖u‖-(R+1-‖v‖) = -(‖u‖-‖v‖) := by ring
      rw [diff, abs_neg, dist_eq_norm]
      exact abs_norm_sub_norm_le u v
    exact (h.const_min 1).const_max 0
  have pc : ContDiff ℝ 1 P := by
    apply contDiff_pi.mpr
    intro i
    dsimp [P, growth]
    fun_prop
  have clipbox (v : ι → ℝ) : clip U v ∈ Icc (-U) U :=
    ⟨fun i => le_max_left .., fun i => max_le (by dsimp [U]; linarith) (min_le_left ..)⟩
  obtain ⟨K,hK⟩ := pc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc (-U) U) isCompact_Icc
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-U) U) pc.continuous.continuousOn
  let M' : ℝ≥0 := Real.toNNReal M
  let G (v : ι → ℝ) := P (clip U v)
  let F (v : ι → ℝ) := q v • G v
  have bound (v) : ‖G v‖ ≤ M' := (hM _ (clipbox v)).trans (Real.le_coe_toNNReal _)
  have glip (x y) : dist (G x) (G y) ≤ K * dist x y :=
    (hK.dist_le_mul _ (clipbox x) _ (clipbox y)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one,one_mul] using (clip_lipschitz U).dist_le_mul x y) K.coe_nonneg)
  have flip : LipschitzWith (K+M') F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (F x) (F y) ≤ dist (q x • G x) (q x • G y) + dist (q x • G y) (q y • G y) :=
        dist_triangle _ _ _
      _ = |q x| * dist (G x) (G y) + dist (q x) (q y) * ‖G y‖ := by
        simp only [dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (K * dist x y) + dist x y * M' := by
        gcongr
        · simpa [abs_of_nonneg (hq0 x)] using hq1 x
        · exact glip x y
        · simpa using qlip.dist_le_mul x y
        · exact bound y
      _ = _ := by simp [add_mul, mul_comm]
  have fb (v) : ‖F v‖ ≤ M' := by
    change ‖q v • G v‖ ≤ M'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq0 v)]
    simpa using mul_le_mul (hq1 v) (bound v) (norm_nonneg _) zero_le_one
  obtain ⟨x, h0, hx⟩ := bounded_lipschitz_trajectory F (K+M') M' flip fb z
  refine ⟨x,q,h0,qlip.continuous,hq0,?_,?_⟩
  · intro v h
    dsimp [q]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro t ht i
    have hi : HasDerivAt (fun s => x s i) (F (x t) i) t :=
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hx t ht)
    convert hi using 1
    change x t i * (q (x t) * growth B r (x t) i) = q (x t) * P (clip U (x t)) i
    by_cases off : R+1 ≤ ‖x t‖
    · have hz : q (x t) = 0 := max_eq_left ((min_le_right ..).trans (by linarith))
      simp [hz]
    · have he : clip U (x t) = x t := by
        funext j
        have h := (norm_le_pi_norm (x t) j).trans (le_of_not_ge off)
        rw [Real.norm_eq_abs, abs_le] at h
        exact (congrArg (max (-U j)) (min_eq_right h.2)).trans (max_eq_right h.1)
      rw [he]
      dsimp [P]
      ring

/-- A coordinate initially positive stays positive for a multiplicative
equation with continuous per-capita rate, on any forward solution. -/
private theorem coordinate_positive {y rate : ℝ → ℝ} (h0 : 0 < y 0)
    (hr : ContinuousOn rate (Ici 0))
    (hd : ∀ t ≥ 0, HasDerivAt y (y t * rate t) t) {t : ℝ} (ht : 0 ≤ t) :
    0 < y t := by
  let g (s : ℝ) := rate (max 0 s)
  have hg : Continuous g := hr.comp_continuous (continuous_const.max continuous_id)
    (fun s => show (0:ℝ) ≤ max 0 s from le_max_left ..)
  let v (s : ℝ) := Real.exp (-(∫ u in (0:ℝ)..s, g u))
  have hv (s : ℝ) : HasDerivAt v (-g s * v s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa [v, mul_comm] using hi.neg.exp
  have hh (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun u => y u * v u) 0 s := by
    convert (hd s hs).mul (hv s) using 1
    simp only [g,max_eq_right hs]
    ring
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun u => y u * v u) (fun s hs => (hh s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hh s hs.1).hasDerivWithinAt) t ⟨ht,le_rfl⟩
  have he : y t * v t = y 0 := by simpa [v] using h
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp (he.symm ▸ h0)

/-- The positive initial-value problem has a global positive solution.
The cut-off is removed using its entropy estimate. Saturation allows the
chosen equilibrium to lie on the boundary. -/
theorem global_solution {B : ι → ι → ℝ} {r d a : ι → ℝ} {c : ℝ}
    (hd : ∀ i, 0 < d i) (hc : 0 < c) (hcert : Coercive B d c)
    (ha : ∀ i, 0 ≤ a i) (hsat : ∀ i, growth B r a i ≤ 0)
    (heq : ∀ i, a i * growth B r a i = 0) (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ x : ℝ → ι → ℝ, x 0 = z ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => x s i) (x t i * growth B r (x t) i) t := by
  classical
  let U (i : ι) := 2*(energy d a z / d i)+2*a i
  obtain ⟨x, q, h0, hqc, hqn, hqone, hx⟩ := cutoff_solution B r z ‖U‖ (norm_nonneg _)
  have xc : ContinuousOn x (Ici 0) := fun s hs =>
    (continuousAt_pi.mpr (fun i => (hx s hs i).continuousAt)).continuousWithinAt
  have hp (t : ℝ) (ht : 0 ≤ t) (i : ι) : 0 < x t i := by
    apply coordinate_positive (rate := fun s => q (x s) * growth B r (x s) i)
      (by simpa [h0] using hz i) _ (fun s hs => hx s hs i) ht
    exact ((hqc.mul (show Continuous (fun v => growth B r v i) by dsimp [growth]; fun_prop)).comp_continuousOn xc)
  have dE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => energy d a (x s))
      (q (x t) * drift B r d a (x t)) t := by
    unfold energy drift
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    convert (coordinateEntropy_derivative (a := a i) (hx t ht i) (hp t ht i)).const_mul (d i) using 1
    ring
  have cap (t : ℝ) (ht : 0 ≤ t) : energy d a (x t) ≤ energy d a z := by
    have h := increment_le (a := 0) (b := t) (c := 0) ht (fun s hs => dE s hs.1) (by
      intro s hs
      apply mul_nonpos_of_nonneg_of_nonpos (hqn _)
      exact (drift_le (fun i => (hd i).le) (fun i => (hp s hs.1 i).le) hsat heq).trans
        ((hcert _).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
    rw [h0] at h
    linarith
  refine ⟨x,h0,hp,fun t ht i => ?_⟩
  have inside : ‖x t‖ ≤ ‖U‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    have single := (Finset.single_le_sum (s := Finset.univ) (f := fun k => d k * coordinateEntropy (a k) (x t k))
      (fun k _ => mul_nonneg (hd k).le (energyTerm_nonneg (ha k) (hp t ht k))) (Finset.mem_univ j)).trans (cap t ht)
    have term : coordinateEntropy (a j) (x t j) ≤ energy d a z / d j :=
      (le_div_iff₀ (hd j)).mpr (by simpa only [mul_comm] using single)
    have hbound : x t j ≤ U j := (bound_of_entropy (ha j) (hp t ht j)).trans (by dsimp [U]; linarith)
    rw [Real.norm_eq_abs,abs_of_pos (hp t ht j)]
    exact hbound.trans ((le_abs_self _).trans (norm_le_pi_norm U j))
  simpa only [hqone _ inside, one_mul] using hx t ht i


/-- The ODE statement is coordinatewise and includes the initial time. -/
def Solution (B : ι → ι → ℝ) (r : ι → ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => x s i) (x t i * growth B r (x t) i) t

theorem forward_unique {B : ι → ι → ℝ} {r : ι → ℝ} {x y : ℝ → ι → ℝ}
    (hx : Solution B r x) (hy : Solution B r y) (h0 : x 0 = y 0)
    {T : ℝ} (hT : 0 ≤ T) : x T = y T := by
  let field (v : ι → ℝ) (i : ι) := v i * growth B r v i
  have smooth : ContDiff ℝ 1 field := by
    apply contDiff_pi.mpr
    intro i
    dsimp [field,growth]
    fun_prop
  have xc : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hasDerivAt_pi.mpr (hx t ht.1)).continuousAt.continuousWithinAt
  have yc : ContinuousOn y (Icc 0 T) :=
    fun t ht => (hasDerivAt_pi.mpr (hy t ht.1)).continuousAt.continuousWithinAt
  let S := (x '' Icc 0 T) ∪ (y '' Icc 0 T)
  have compact : IsCompact S := (isCompact_Icc.image_of_continuousOn xc).union
    (isCompact_Icc.image_of_continuousOn yc)
  obtain ⟨K,hK⟩ := smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field) (s := fun _ => S)
    (fun _ _ => hK) xc (fun t ht => (hasDerivAt_pi.mpr (hx t ht.1)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)
    yc (fun t ht => (hasDerivAt_pi.mpr (hy t ht.1)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩) h0 ⟨hT, le_rfl⟩

/-- Diagonal stability alone supplies the quantitative constant and a unique
positive global solution from each positive initial state. A saturated target
can have zero coordinates. -/
theorem global_attraction {B : ι → ι → ℝ} {r d a : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hneg : ∀ v : ι → ℝ, v ≠ 0 → quadratic B d v < 0)
    (ha : ∀ i, 0 ≤ a i) (hsat : ∀ i, growth B r a i ≤ 0)
    (heq : ∀ i, a i * growth B r a i = 0) (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ x, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      Tendsto x atTop (𝓝 a) ∧
      ∀ y, y 0 = z → Solution B r y → EqOn y x (Ici 0) := by
  obtain ⟨c,hc,hcert⟩ := coercive_of_strict hneg
  obtain ⟨x,x0,xpos,xode⟩ := global_solution hd hc hcert ha hsat heq z hz
  exact ⟨x,x0,xode,xpos,saturated_convergence hd hc hcert ha hsat heq xpos xode,
    fun _ y0 yode _ ht => forward_unique yode xode (y0.trans x0.symm) ht⟩

/-- The absorbing box depends only on the positive equilibrium, uniformly over
positive initial states of the specified realization. -/
theorem positive_equilibrium_permanence {B : ι → ι → ℝ} {r d a : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hneg : ∀ v : ι → ℝ, v ≠ 0 → quadratic B d v < 0)
    (ha : ∀ i, 0 < a i) (heq : ∀ i, growth B r a i = 0)
    (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ x, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧ Tendsto x atTop (𝓝 a) ∧
      (∀ᶠ t in atTop, ∀ i, a i/2 < x t i ∧ x t i < 2*a i) ∧
      ∀ y, y 0 = z → Solution B r y → EqOn y x (Ici 0) := by
  obtain ⟨x,x0,xode,xpos,lim,uniq⟩ := global_attraction hd hneg (fun i => (ha i).le)
    (fun i => (heq i).le) (fun i => by rw [heq, mul_zero]) z hz
  refine ⟨x,x0,xode,xpos,lim,?_,uniq⟩
  rw [Filter.eventually_all]
  intro i
  have hi := tendsto_pi_nhds.mp lim i
  exact (hi.eventually_const_lt (by linarith [ha i] : a i/2 < a i)).and
    (hi.eventually_lt_const (by linarith [ha i] : a i < 2*a i))

end
end RelayChain.Positive

#print axioms RelayChain.Positive.global_attraction
#print axioms RelayChain.Positive.positive_equilibrium_permanence
