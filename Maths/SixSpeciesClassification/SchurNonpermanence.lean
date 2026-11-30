import Maths.SixSpeciesClassification.SchurTube
import Maths.SixSpeciesClassification.SchurFlowTools
import Maths.Counterexample.Counterexample

/-! End-to-end nonpermanence of both nine-interaction sign patterns. -/

namespace Maths.SixSpeciesClassification.SchurNonpermanence
open Set Filter Topology
open SchurCycle SchurTrap SchurTube SchurFlowTools
noncomputable section

def g (e : ℝ) (z : FullState) (i : Fin 6) : ℝ := speed i * (six e).growth z i

def logShare (u : SchurTrap.State) : ℝ :=
  Real.log (u 0) + Real.log (u 1) + Real.log (u 2) - 3*Real.log (mass u)

theorem logShare_eq (u : SchurTrap.State) (hp : ∀ i, 0 < u i) :
    logShare u = Real.log (shareProduct u) := by
  have hs : 0 < mass u := by dsimp [mass]; linarith [hp 0, hp 1, hp 2]
  unfold logShare shareProduct
  rw [Real.log_div (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)).ne' (pow_ne_zero _ hs.ne'),
    Real.log_mul (mul_pos (hp 0) (hp 1)).ne' (hp 2).ne',
    Real.log_mul (hp 0).ne' (hp 1).ne', Real.log_pow]
  norm_num

def barriers (e : ℝ) (z : FullState) : Fin 9 → ℝ :=
  let u := slow z
  let E := errors e z
  ![1/2-mass u, mass u-2, logShare u-Real.log (1/54),
    E 0-width, -E 0-width, E 1-width, -E 1-width, E 2-width, -E 2-width]

private theorem slow_pos {z : FullState} (h : ∀ i, 0 < z i) : ∀ j, 0 < slow z j := by
  intro j; fin_cases j <;> exact h _

structure Bounds (e : ℝ) (z : FullState) : Prop where
  low : 1/2 ≤ mass (slow z)
  high : mass (slow z) ≤ 2
  share : shareProduct (slow z) ≤ 1/54
  err : ∀ i, |errors e z i| ≤ width

private theorem bounds_of_barriers {e : ℝ} {z : FullState} (hz : ∀ i, 0 < z i)
    (h : ∀ i, barriers e z i ≤ 0) : Bounds e z := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  simp only [barriers, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_nonpos] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [logShare_eq _ (slow_pos hz)] at h2
    apply (Real.log_le_log_iff _ (by norm_num : (0:ℝ) < 1/54)).mp h2
    have hu := slow_pos hz
    have hs : 0 < mass (slow z) := by linarith
    exact div_pos (mul_pos (mul_pos (hu 0) (hu 1)) (hu 2)) (pow_pos hs 3)
  · intro i
    apply abs_le.mpr
    fin_cases i
    · exact ⟨show -width ≤ errors e z 0 by linarith, h3⟩
    · exact ⟨show -width ≤ errors e z 1 by linarith, h5⟩
    · exact ⟨show -width ≤ errors e z 2 by linarith, h7⟩

private theorem density_box {e : ℝ} {z : FullState} (hz : ∀ i, 0 < z i) (h : Bounds e z) :
    ∀ i, 0 ≤ slow z i ∧ slow z i ≤ 2 := by
  have hp := slow_pos hz
  have hh := h.high
  unfold mass at hh
  intro i; constructor
  · exact (hp i).le
  · fin_cases i <;> dsimp <;> linarith [hp 0, hp 1, hp 2]

private theorem box_uncaps {e : ℝ} (he : e = 1 ∨ e = -1) {z : FullState}
    (hz : ∀ i, 0 < z i) (h : Bounds e z) : (fun j => min (z j) 200) = z := by
  have hs := density_box hz h
  have hw := (tube_bounds he _ _ hs h.err).1
  have hr := state_reconstruction e z
  funext i
  apply min_eq_left
  have hh := congrFun hr i
  fin_cases i <;> norm_num [combine] at hh ⊢ <;> first
    | linarith [(hs 0).2] | linarith [(hs 1).2] | linarith [(hs 2).2]
    | linarith [(hw 0).2] | linarith [(hw 1).2] | linarith [(hw 2).2]

private theorem initial_barriers {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∀ i, barriers e (initial e) i < 0 := by
  obtain ⟨hp, hm, hshare, herr⟩ := initial_strict he
  have hl : logShare (slow (initial e)) < Real.log (1/54) := by
    rw [logShare_eq _ (slow_pos hp), hshare]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  intro i
  fin_cases i
  · change 1/2 - mass (slow (initial e)) < 0
    rw [hm]; norm_num
  · change mass (slow (initial e)) - 2 < 0
    rw [hm]; norm_num
  · exact sub_neg.mpr hl
  all_goals norm_num [barriers, herr, width]

def slopeVector (e : ℝ) (z : FullState) : Fin 9 → ℝ :=
  let u := slow z
  let E := errors e z
  let d := perturb e E
  let du := velocity u d
  let dw := fastVelocity (resident e u E) E
  let v := errorVelocity e du dw
  ![-mass du, mass du, logSlope u d, v 0, -v 0, v 1, -v 1, v 2, -v 2]

private theorem slopes_inward {e : ℝ} (he : e = 1 ∨ e = -1) {z : FullState}
    (hz : ∀ i, 0 < z i) (h : Bounds e z) :
    ∀ i, barriers e z i = 0 → slopeVector e z i < 0 := by
  have hu := density_box hz h
  have hn := fun i => (hu i).1
  have walls := fast_walls he (slow z) (errors e z) hu h.err
  have hd := (tube_bounds he (slow z) (errors e z) hu h.err).2
  have hmass := mass_walls _ _ hn hd
  have hlog := robust_log_contraction _ _ hn h.low h.share hd
  intro i; fin_cases i <;> intro hb <;>
    norm_num [barriers, slopeVector, sub_eq_zero] at hb ⊢
  · exact hmass.1 hb.symm
  · exact hmass.2 hb
  · linarith
  · exact (walls 0).1 hb
  · exact (walls 0).2 (by linarith)
  · exact (walls 1).1 hb
  · exact (walls 1).2 (by linarith)
  · exact (walls 2).1 hb
  · exact (walls 2).2 (by linarith)

private theorem barrier_derivatives {e : ℝ} (he : e = 1 ∨ e = -1) (x : ℝ → FullState)
    (hp : ∀ t i, 0 < x t i) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => x s i) (x t i * g e (x t) i) t) :
    ∀ i, HasDerivAt (fun s => barriers e (x s) i) (slopeVector e (x t) i) t := by
  let u := fun s => slow (x s)
  let E := errors e (x t)
  let d := perturb e E
  let du := velocity (u t) d
  let dw := fastVelocity (resident e (u t) E) E
  have hf := full_field he (u t) E
  change ∀ i, speed i * combine (u t) (resident e (u t) E) i *
      (six e).growth (combine (u t) (resident e (u t) E)) i = combine du dw i at hf
  have hr : combine (u t) (resident e (u t) E) = x t := state_reconstruction _ _
  rw [hr] at hf
  have hdx (i) : HasDerivAt (fun s => x s i) (combine du dw i) t := by
    rw [← hf i]
    convert hd i using 1
    dsimp [g]; ring
  have hu (i) : HasDerivAt (fun s => u s i) (du i) t := by
    fin_cases i <;> first | exact hdx 0 | exact hdx 1 | exact hdx 2
  have hm : HasDerivAt (fun s => mass (u s)) (mass du) t := ((hu 0).add (hu 1)).add (hu 2)
  have hlog : HasDerivAt (fun s => logShare (u s)) (logSlope (u t) d) t :=
    log_hasDerivAt u d t (slow_pos (hp t)) hu
  have e0 : HasDerivAt (fun s => errors e (x s) 0) (errorVelocity e du dw 0) t := by
    convert ((hdx 3).sub_const 100).sub
      (((((hu 0).neg.sub ((hu 1).const_mul 9)).add ((hu 2).const_mul 3)).const_mul e).div_const 4) using 1 <;> rfl
  have e1 : HasDerivAt (fun s => errors e (x s) 1) (errorVelocity e du dw 1) t := by
    convert (hdx 4).sub ((((hu 1).const_mul (7*e)).const_sub 400).sub ((hdx 3).const_mul 3)) using 1
    · rfl
    · dsimp [combine, errorVelocity]; ring
  have e2 : HasDerivAt (fun s => errors e (x s) 2) (errorVelocity e du dw 2) t := by
    convert (hdx 5).sub ((((hu 2).const_mul (7*e)).const_add (-200)).add ((hdx 4).const_mul 3)) using 1
    · funext s; dsimp [errors, u, slow]
    · dsimp [combine, errorVelocity]; ring
  intro i; fin_cases i <;> first
    | exact hm.const_sub (1/2)
    | exact hm.sub_const 2
    | exact hlog.sub_const (Real.log (1/54))
    | exact e0.sub_const width
    | exact e0.neg.sub_const width
    | exact e1.sub_const width
    | exact e1.neg.sub_const width
    | exact e2.sub_const width
    | exact e2.neg.sub_const width

private theorem barrier_continuousAt {e t : ℝ} {x : ℝ → FullState}
    (hc : ContinuousAt x t) (hp : ∀ i, 0 < x t i) (i : Fin 9) :
    ContinuousAt (fun s => barriers e (x s) i) t := by
  have h (j : Fin 6) : ContinuousAt (fun s => x s j) t := (continuousAt_pi.mp hc) j
  have hS : 0 < x t 0 + x t 1 + x t 2 := by linarith [hp 0, hp 1, hp 2]
  fin_cases i <;> dsimp [barriers, logShare, slow, errors, mass] <;>
    fun_prop (disch := first | exact hS.ne' | exact (hp _).ne')

/-- A globally defined positive solution of the actual six equations stays
in the trap and its slow composition decays at a uniform logarithmic rate. -/
theorem decaying_solution {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ x : ℝ → FullState, x 0 = initial e ∧ (∀ t i, 0 < x t i) ∧
    (∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (x t i * g e (x t) i) t) ∧
    ∀ t, 0 ≤ t → Bounds e (x t) ∧
      logShare (slow (x t)) + t/800 ≤ logShare (slow (initial e)) := by
  have hg : ContDiff ℝ 1 (g e) := by
    apply contDiff_pi.mpr
    intro i
    unfold g Model.growth
    fun_prop
  obtain ⟨x, h0, hp, hcap⟩ := capped_positive_flow (g e) hg (initial e) (initial_strict he).1
  have hder (t : ℝ) (ht : 0 ≤ t) (hb : Bounds e (x t)) (i : Fin 6) :
      HasDerivAt (fun s => x s i) (x t i * g e (x t) i) t := by
    simpa only [box_uncaps he (hp t) hb] using hcap t ht i
  have strict := strict_barriers (fun i t => barriers e (x t) i)
    (fun i t ht => (barrier_continuousAt
      (continuousAt_pi.mpr (fun j => (hcap t ht j).continuousAt)) (hp t) i).continuousWithinAt)
    (by simpa only [h0] using initial_barriers he)
    (fun t ht hh i hi => by
      have hb := bounds_of_barriers (hp t) hh
      exact ⟨_, slopes_inward he (hp t) hb i hi,
        barrier_derivatives he x hp t (hder t ht.le hb) i⟩)
  have hb t (ht : 0 ≤ t) := bounds_of_barriers (hp t) (fun i => (strict t ht i).le)
  have hactual t (ht : 0 ≤ t) := hder t ht (hb t ht)
  let F := fun t => logShare (slow (x t)) + t/800
  have hF (t : ℝ) (ht : 0 ≤ t) : ∃ d ≤ 0, HasDerivAt F d t := by
    let G := logSlope (slow (x t)) (perturb e (errors e (x t)))
    have hL : HasDerivAt (fun s => logShare (slow (x s))) G t := by
      have h := (barrier_derivatives he x hp t (hactual t ht) 2).add_const (Real.log (1/54))
      simpa [barriers, slopeVector, G] using h
    have hR := hb t ht
    have hu := density_box (hp t) hR
    have hd := (tube_bounds he _ _ hu hR.err).2
    refine ⟨G+1/800, ?_, hL.add ((hasDerivAt_id t).div_const 800)⟩
    have hle : G ≤ -(1/800) := robust_log_contraction _ _ (fun i => (hu i).1) hR.low hR.share hd
    linarith
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro t ht; obtain ⟨d, _, h⟩ := hF t ht; exact h.continuousAt.continuousWithinAt
    · intro t ht; obtain ⟨d, _, h⟩ := hF t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht; obtain ⟨d, hd, h⟩ := hF t (interior_subset ht); rwa [h.deriv]
  refine ⟨x, h0, hp, hactual, fun t ht => ⟨hb t ht, ?_⟩⟩
  simpa [F,h0] using hanti (a := 0) (b := t) (by simp) ht ht

def scaledA (e : ℝ) : Maths.Counterexample.Interaction := fun i j => speed i * (six e).A i j
def scaledR (e : ℝ) : FullState := fun i => speed i * (six e).r i

theorem scaled_growth (e : ℝ) (z : FullState) (i : Fin 6) :
    Maths.Counterexample.perCapita (scaledA e) (scaledR e) z i = g e z i := by
  simp only [Maths.Counterexample.perCapita, scaledA, scaledR, g, Model.growth,
    mul_assoc, ← Finset.mul_sum, mul_add]

/-- The least slow-species abundance on an actual global positive solution
converges to zero. -/
theorem approaches_boundary {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ x : ℝ → FullState, x 0 = initial e ∧ (∀ t i, 0 < x t i) ∧
      (∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i)
        (x t i * Maths.Counterexample.perCapita (scaledA e) (scaledR e) (x t) i) t) ∧
      Tendsto (fun t => min (x t 0) (min (x t 1) (x t 2))) atTop (𝓝 0) := by
  obtain ⟨x, x0, xpos, hd, trap⟩ := decaying_solution he
  refine ⟨x, x0, xpos, fun t ht i => by simpa only [scaled_growth] using hd t ht i, ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun t => ha.trans (lt_min (xpos t 0) (lt_min (xpos t 1) (xpos t 2)))
  intro δ hδ
  let lo := 3*Real.log δ - 3*Real.log 2
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (800*(logShare (slow (initial e))-lo)+1)] with t ht ht'
  by_contra! bad
  obtain ⟨h0,h1,h2⟩ := (le_min_iff.mp bad).imp_right le_min_iff.mp
  have hb := (trap t ht).1
  have hmass : 0 < mass (slow (x t)) := by linarith [hb.low]
  have hhi := Real.log_le_log hmass hb.high
  have hll : lo ≤ logShare (slow (x t)) := by
    dsimp [lo,logShare]
    change _ ≤ Real.log (x t 0) + Real.log (x t 1) + Real.log (x t 2) - _
    linarith [Real.log_le_log hδ h0, Real.log_le_log hδ h1, Real.log_le_log hδ h2]
  linarith [(trap t ht).2]

theorem not_permanent {e : ℝ} (he : e = 1 ∨ e = -1) :
    ¬ Maths.Counterexample.Permanent (scaledA e) (scaledR e) := by
  obtain ⟨x, _, hp, hd, hlim⟩ := approaches_boundary he
  rintro ⟨δ, hδ, hall⟩
  have per := hall x (hp 0) hd
  have hlow : ∀ᶠ t : ℝ in atTop, ∀ i, δ/2 ≤ x t i := Filter.eventually_all.mpr (fun i =>
    (per i (δ/2) (by positivity)).mono fun t hh => by linarith [hh.1])
  obtain ⟨t, hlow', hsmall⟩ := (hlow.and ((tendsto_order.mp hlim).2 (δ/2) (by positivity))).exists
  exact hsmall.not_ge (le_min (hlow' 0) (le_min (hlow' 1) (hlow' 2)))

/-- Both nine-arc sign patterns fail qualitative permanence in the repository's
original definition, with explicit equilibria and globally positive solutions. -/
theorem not_qualitatively_permanent {e : ℝ} (he : e = 1 ∨ e = -1) :
    ¬ Maths.Counterexample.QualitativelyPermanent (six e).A := by
  intro h
  apply not_permanent he
  apply h
  · intro i j
    have hs : 0 < speed i := by fin_cases i <;> norm_num [speed]
    simp [scaledA, mul_neg_iff, hs, not_lt_of_ge hs.le]
  · let z := residentGraph e (fun _ => 1/4)
    refine ⟨z, ?_, ?_⟩
    · rcases he with rfl | rfl <;> intro i <;> fin_cases i <;> norm_num [z, residentGraph]
    · intro i
      rw [scaled_growth]
      dsimp only [g, z]
      rw [real_graph_rates he (fun _ => 1/4) i]
      fin_cases i <;> norm_num

theorem both_not_qualitatively_permanent :
    ¬ Maths.Counterexample.QualitativelyPermanent (six (1:ℝ)).A ∧
    ¬ Maths.Counterexample.QualitativelyPermanent (six (-1:ℝ)).A :=
  ⟨not_qualitatively_permanent (Or.inl rfl), not_qualitatively_permanent (Or.inr rfl)⟩

end
end Maths.SixSpeciesClassification.SchurNonpermanence
