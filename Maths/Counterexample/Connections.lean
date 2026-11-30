import Maths.Counterexample.Trajectories
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Convergence estimates on the connecting face on which species 3 is absent.
Mathematical species labels are one-based, while components of `State` are zero-based.
-/

namespace Maths.Counterexample

noncomputable section

open Set Filter Topology

/-- Relative interior of the connecting face 12456. -/
def InHardFace (z : State) : Prop := z 2 = 0 ∧ ∀ i, i ≠ 2 → 0 < z i

theorem antitone_forward {u d : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (d t) t)
    (hd : ∀ t, 0 ≤ t → d t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : u t ≤ u 0 := by
  have h : AntitoneOn u (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs => (hu s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hu s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => hd s (interior_subset hs))
  exact h (show (0:ℝ) ≤ 0 from le_rfl) ht ht

/-- Scalar comparison using the integrating factor exp(t). -/
private theorem upper_of_deriv_add_le {y d : ℝ → ℝ} {K : ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (d t) t)
    (hd : ∀ t, 0 ≤ t → d t + y t ≤ K) (h0 : y 0 ≤ K) :
    ∀ t, 0 ≤ t → y t ≤ K := by
  intro t ht
  have h := antitone_forward
    (u := fun s => Real.exp s * (y s - K))
    (d := fun s => Real.exp s * (y s - K) + Real.exp s * (d s - 0))
    (fun s hs => (Real.hasDerivAt_exp s).mul ((hy s hs).sub (hasDerivAt_const s K)))
    (fun s hs => by
      have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
        (show y s - K + d s ≤ 0 by linarith [hd s hs])
      linarith)
    ht
  rw [Real.exp_zero, one_mul] at h
  by_contra! hlt
  have hp := mul_pos (Real.exp_pos t) (sub_pos.mpr hlt)
  linarith

theorem logistic_upper {y d : ℝ → ℝ} (a : ℝ)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (d t) t)
    (hd : ∀ t, 0 ≤ t → d t ≤ y t * (a - y t)) :
    ∃ B : ℝ, ∀ t, 0 ≤ t → y t ≤ B := by
  refine ⟨max (y 0) ((a+1)^2/4), upper_of_deriv_add_le hy ?_ (le_max_left ..)⟩
  intro t ht
  apply le_trans _ (le_max_right ..)
  nlinarith [hd t ht, sq_nonneg (2*y t - (a+1))]

/-- Positivity and the triangular logistic estimates on the hard face give the
upper bounds needed to turn the logarithmic identity into extinction of species 4. -/
theorem hard_face_bounds {x : ℝ → State} (hx : ForwardSolution x)
    (hf : ∀ t, 0 ≤ t → InHardFace (x t)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 0 ≤ t →
      (x t 0)⁻¹ ≤ B ∧ x t 1 ≤ B ∧ x t 4 ≤ B ∧ x t 5 ≤ B ∧ x t 0 ≤ B := by
  have ode (i : Fin 6) (t : ℝ) (ht : 0 ≤ t) := hx t ht i
  have pos (i : Fin 6) (hi : i ≠ 2) (t : ℝ) (ht : 0 ≤ t) := (hf t ht).2 i hi
  obtain ⟨b4, h4⟩ := logistic_upper (y := fun t => x t 3) 1 (ode 3) (by
    intro t ht
    norm_num [field, growth]
    nlinarith [mul_pos (pos 3 (by decide) t ht) (pos 4 (by decide) t ht)])
  obtain ⟨b2, h2⟩ := logistic_upper (y := fun t => x t 1) (3+12*b4) (ode 1) (by
    intro t ht
    norm_num [field, growth]
    nlinarith [mul_nonneg (pos 1 (by decide) t ht).le (sub_nonneg.mpr (h4 t ht)),
      mul_pos (pos 0 (by decide) t ht) (pos 1 (by decide) t ht), sq_nonneg (x t 1)])
  obtain ⟨b6, h6⟩ := logistic_upper (y := fun t => x t 5) (1+12*b2) (ode 5) (by
    intro t ht
    norm_num [field, growth]
    nlinarith [mul_nonneg (pos 5 (by decide) t ht).le (sub_nonneg.mpr (h2 t ht))])
  obtain ⟨b5, h5⟩ := logistic_upper (y := fun t => x t 4) b6 (ode 4) (by
    intro t ht
    norm_num [field, growth]
    nlinarith [mul_nonneg (pos 4 (by decide) t ht).le (sub_nonneg.mpr (h6 t ht)),
      pos 4 (by decide) t ht])
  obtain ⟨b1, h1⟩ := logistic_upper (y := fun t => x t 0) (1+b2) (ode 0) (by
    intro t ht
    norm_num [field, growth, (hf t ht).1]
    nlinarith [mul_nonneg (pos 0 (by decide) t ht).le (sub_nonneg.mpr (h2 t ht))])
  let m := max ((x 0 0)⁻¹) 1
  have hi : ∀ t, 0 ≤ t → (x t 0)⁻¹ ≤ m := by
    apply upper_of_deriv_add_le (y := fun t => (x t 0)⁻¹)
      (fun t ht => (ode 0 t ht).inv (pos 0 (by decide) t ht).ne')
    · intro t ht
      apply le_trans _ (le_max_right ..)
      have hp := pos 0 (by decide) t ht
      norm_num [field, growth, (hf t ht).1]
      field_simp
      nlinarith [mul_pos hp (pos 1 (by decide) t ht)]
    · exact le_max_left ..
  refine ⟨max 1 (max m (max b2 (max b5 (max b6 b1)))), lt_of_lt_of_le zero_lt_one
    (le_max_left ..), ?_⟩
  intro t ht
  exact ⟨by grind [hi t ht], by grind [h2 t ht], by grind [h5 t ht],
    by grind [h6 t ht], by grind [h1 t ht]⟩

/-- Logarithm of the weighted population product, written as a sum for differentiation. -/
def logBalance (z : State) : ℝ :=
  144 * Real.log (z 0) - 72 * Real.log (z 1) + Real.log (z 3) -
    24 * Real.log (z 4) - 24 * Real.log (z 5)

theorem hard_face_log_derivative {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hx : ForwardSolution x) (hf : InHardFace (x t)) :
    HasDerivAt (fun s => logBalance (x s)) (-23 - 865 * x t 3) t := by
  have hl (i : Fin 6) (hi : i ≠ 2) :
      HasDerivAt (fun s => Real.log (x s i)) (growth (x t) i) t := by
    simpa [field, (hf.2 i hi).ne'] using (hx t ht i).log (hf.2 i hi).ne'
  rw [← hard_face_cancellation (x t) hf.1]
  exact (((((hl 0 (by decide)).const_mul 144).sub
    ((hl 1 (by decide)).const_mul 72)).add (hl 3 (by decide))).sub
    ((hl 4 (by decide)).const_mul 24)).sub ((hl 5 (by decide)).const_mul 24)

theorem hard_face_species_four_decay {x : ℝ → State} (hx : ForwardSolution x)
    (hf : ∀ t, 0 ≤ t → InHardFace (x t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → x t 3 ≤ C * Real.exp (-23*t) := by
  obtain ⟨B, hB, hb⟩ := hard_face_bounds hx hf
  let K := logBalance (x 0) + 264 * Real.log B
  refine ⟨Real.exp K, Real.exp_pos _, ?_⟩
  intro t ht
  have hd := antitone_forward (u := fun s => logBalance (x s) + 23*s)
    (d := fun s => (-23-865*x s 3) + 23*1)
    (fun s hs => (hard_face_log_derivative hs hx (hf s hs)).add ((hasDerivAt_id s).const_mul 23))
    (fun s hs => by linarith [(hf s hs).2 3 (by decide)]) ht
  obtain ⟨hi,h2,h5,h6,_⟩ := hb t ht
  have pos (i : Fin 6) (hi : i ≠ 2) := (hf t ht).2 i hi
  have hi' := Real.log_le_log (inv_pos.mpr (pos 0 (by decide))) hi
  rw [Real.log_inv] at hi'
  have estimate : Real.log (x t 3) ≤ K+(-23*t) := by
    dsimp [K]
    change logBalance (x t) + 23 * t ≤ logBalance (x 0) + 23 * 0 at hd
    unfold logBalance at hd ⊢
    linarith [Real.log_le_log (pos 1 (by decide)) h2, Real.log_le_log (pos 4 (by decide)) h5,
      Real.log_le_log (pos 5 (by decide)) h6]
  simpa [Real.exp_log (pos 3 (by decide)), Real.exp_add] using Real.exp_le_exp.mpr estimate

theorem hard_face_species_four_tendsto_zero {x : ℝ → State} (hx : ForwardSolution x)
    (hf : ∀ t, 0 ≤ t → InHardFace (x t)) :
    Tendsto (fun t => x t 3) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hard_face_species_four_decay hx hf
  have hm : Tendsto (fun t : ℝ => -23*t) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop (-b/23)] with t ht
    linarith
  have he := (Real.tendsto_exp_atBot.comp hm).const_mul C
  apply squeeze_zero' _ _ (by simpa [Function.comp_def] using he)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using ((hf t ht).2 3 (by decide)).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (by simpa [neg_mul] using hC t ht)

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
  have hδeq : M*δ = ε/2 := by dsimp [δ]; field_simp <;> ring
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

def hardEnergy (z : State) : ℝ :=
  coordinateEntropy (5/4) (z 0) + (1/2)*coordinateEntropy (1/4) (z 1)
  + (1/144)*coordinateEntropy 1 (z 4) + (1/144)*coordinateEntropy 4 (z 5)

def hardEnergyRate (z : State) : ℝ :=
  (z 0-5/4)*growth z 0 + (1/2)*((z 1-1/4)*growth z 1)
  + (1/144)*((z 4-1)*growth z 4) + (1/144)*((z 5-4)*growth z 5)

def hardDeviation (z : State) : State := ![z 0-5/4, z 1-1/4, 0, 0, z 4-1, z 5-4]

theorem hardEnergy_derivative {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hx : ForwardSolution x) (hf : InHardFace (x t)) :
    HasDerivAt (fun s => hardEnergy (x s)) (hardEnergyRate (x t)) t := by
  have hc (i : Fin 6) (hi : i ≠ 2) (a : ℝ) :=
    coordinateEntropy_derivative (a := a) (hx t ht i) (hf.2 i hi)
  exact ((((hc 0 (by decide) (5/4)).add ((hc 1 (by decide) (1/4)).const_mul (1/2))).add
    ((hc 4 (by decide) 1).const_mul (1/144))).add ((hc 5 (by decide) 4).const_mul (1/144)))

theorem hardEnergy_nonneg {z : State} (hz : InHardFace z) : 0 ≤ hardEnergy z := by
  unfold hardEnergy
  linarith only [coordinateEntropy_nonneg (by norm_num : (0:ℝ)<5/4) (hz.2 0 (by decide)),
    coordinateEntropy_nonneg (by norm_num : (0:ℝ)<1/4) (hz.2 1 (by decide)),
    coordinateEntropy_nonneg (by norm_num : (0:ℝ)<1) (hz.2 4 (by decide)),
    coordinateEntropy_nonneg (by norm_num : (0:ℝ)<4) (hz.2 5 (by decide))]

/-- The forcing from species 4 is the sole error in the Lyapunov dissipation inequality. -/
theorem hardEnergy_dissipates (z : State) (h3 : z 2 = 0) :
    hardEnergyRate z ≤ -(∑ i, (hardDeviation z i)^2)/2000 + 6*(z 1-1/4)*z 3 := by
  have h := vl_12356 (hardDeviation z) (by rfl)
  have hId : hardEnergyRate z = -dissipation weights12356 (hardDeviation z) +
      6*(z 1-1/4)*z 3 := by
    norm_num [hardEnergyRate, dissipation, weights12356, hardDeviation,
      growth, witnessA, Fin.sum_univ_succ, h3] <;> ring
  linarith

theorem continuous_field_component (i : Fin 6) :
    Continuous (fun z : State => field z i) := by
  fin_cases i <;> simp [field, growth] <;> fun_prop

/-- Every forward solution in the relative interior of face 12456 converges to
the target equilibrium 1256. Neither boundedness nor convergence is a hypothesis. -/
theorem hard_face_converges {x : ℝ → State} (hx : ForwardSolution x)
    (hf : ∀ t, 0 ≤ t → InHardFace (x t)) :
    Tendsto x atTop (𝓝 (cycleNode 3)) := by
  obtain ⟨C, hC, hDecay⟩ := hard_face_species_four_decay hx hf
  obtain ⟨B, hB, hBounds⟩ := hard_face_bounds hx hf
  let U : State := fun _ => max B C
  have hbox (t : ℝ) (ht : 0 ≤ t) : x t ∈ Icc (0 : State) U := by
    obtain ⟨_, hb2, hb5, hb6, hb1⟩ := hBounds t ht
    have h4 : x t 3 ≤ C := calc
      _ ≤ C * Real.exp (-23*t) := hDecay t ht
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hC.le
      _ = _ := mul_one C
    constructor
    · intro i
      by_cases hi : i = 2
      · simpa [hi, (hf t ht).1]
      · exact ((hf t ht).2 i hi).le
    · intro i
      change x t i ≤ max B C
      fin_cases i
      · exact hb1.trans (le_max_left ..)
      · exact hb2.trans (le_max_left ..)
      · simpa [(hf t ht).1] using hB.le.trans (le_max_left B C)
      · exact h4.trans (le_max_right ..)
      · exact hb5.trans (le_max_left ..)
      · exact hb6.trans (le_max_left ..)
  rw [tendsto_pi_nhds]
  intro i
  by_cases h3 : i = 2
  · subst i
    have h : (fun t => x t 2) =ᶠ[atTop] fun _ => (0:ℝ) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (hf t ht).1
    exact tendsto_const_nhds.congr' h.symm
  by_cases h4 : i = 3
  · subst i
    exact hard_face_species_four_tendsto_zero hx hf
  let a := cycleNode 3 i
  have hdev (z : State) : hardDeviation z i = z i-a := by
    fin_cases i <;> norm_num [hardDeviation, a, cycleNode] at *
  let D := fun t => (x t i-a)^2/2000
  let slope := fun z : State => (2*(z i-a)*field z i)/2000
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (slope (x t)) t := by
    convert (((hx t ht i).sub_const a).pow 2).div_const 2000 using 1 <;>
      first | rfl | dsimp [slope]; ring
  have hsc : Continuous slope := by
    dsimp [slope]
    exact (((continuous_const.mul ((continuous_apply i).sub continuous_const)).mul (continuous_field_component i)).div_const _)
  obtain ⟨m, hm⟩ := (isCompact_Icc.image hsc : IsCompact (slope '' Icc 0 U)).bddBelow
  let K := 6*B*C
  let E := fun t => hardEnergy (x t) + K/23*Real.exp (-23*t)
  let e := fun t => hardEnergyRate (x t) - K*Real.exp (-23*t)
  have hE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (e t) t := by
    have he := ((((hasDerivAt_id t).const_mul (-23:ℝ)).exp).const_mul (K/23))
    convert (hardEnergy_derivative ht hx (hf t ht)).add he using 1 <;>
      first | rfl | dsimp [e]; ring
  have hED (t : ℝ) (ht : 0 ≤ t) : e t ≤ -D t := by
    have hs := hardEnergy_dissipates (x t) (hf t ht).1
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => (hardDeviation (x t) j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hdev] at hi
    have hpos := (hf t ht).2 3 (by decide)
    have hx2 := (hBounds t ht).2.1
    have hforce : 6*(x t 1-1/4)*x t 3 ≤ 6*B*(C*Real.exp (-23*t)) :=
      (mul_le_mul_of_nonneg_right (by linarith : 6*(x t 1-1/4) ≤ 6*B) hpos.le).trans
        (mul_le_mul_of_nonneg_left (hDecay t ht) (by positivity))
    dsimp [e, D, K]
    linarith
  have hlim : Tendsto D atTop (𝓝 0) :=
    dissipation_tendsto_zero (M := max 1 (-m)) (lt_of_lt_of_le zero_lt_one (le_max_left ..))
      hE hD (fun t ht => by
        dsimp [E, K]
        exact add_nonneg (hardEnergy_nonneg (hf t ht)) (by positivity))
      (fun t _ => by dsimp [D]; positivity) hED
      (fun t ht => by
        have h := hm (Set.mem_image_of_mem slope (hbox t ht))
        linarith [le_max_right (1:ℝ) (-m)])
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hlim (ε^2/2000) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have h := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ D t by dsimp [D]; positivity)] at h
  change (x t i-a)^2/2000 < ε^2/2000 at h
  change dist (x t i) a < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-- The face condition on a forward solution follows from its initial state. -/
theorem hard_face_from_initial {x : ℝ → State} (hx : ForwardSolution x)
    (h0 : InHardFace (x 0)) : Tendsto x atTop (𝓝 (cycleNode 3)) := by
  apply hard_face_converges hx
  intro t ht
  exact ⟨(forward_support hx 2 ht).1.mpr h0.1,
    fun i hi => (forward_support hx i ht).2.mpr (h0.2 i hi)⟩

end
end Maths.Counterexample
