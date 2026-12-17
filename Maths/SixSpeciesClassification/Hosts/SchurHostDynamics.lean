import Maths.SixSpeciesClassification.Hosts.SchurHostTube

/-! The strict tube inequalities along solutions of the perturbed equations. -/
namespace SchurHosts
open Maths.SixSpeciesClassification SchurTrap SchurTube SchurCycle SchurNonpermanence PerturbedBox
open Set Filter Topology
noncomputable section

def equilibrium (e : ℝ) := residentGraph e (fun _ => 1/4)

theorem equilibrium_spec {e : ℝ} (he : e = 1 ∨ e = -1) :
    (∀ i, 0 < equilibrium e i) ∧ ∀ i, Maths.Counterexample.perCapita
      (scaledA e) (scaledR e) (equilibrium e) i = 0 := by
  constructor
  · rcases he with rfl | rfl <;> intro i <;> fin_cases i <;> norm_num [equilibrium,residentGraph]
  · intro i
    rw [scaled_growth]
    dsimp only [g,equilibrium]
    rw [real_graph_rates he (fun _ => 1/4) i]
    fin_cases i <;> norm_num

private theorem slow_positive {z : FullState} (h : ∀ i, 0 < z i) : ∀ j, 0 < slow z j := by
  intro j; fin_cases j <;> exact h _

private theorem tube_membership {e : ℝ} {z : FullState} (hp : ∀ i, 0 < z i)
    (hb : ∀ i, barriers e z i ≤ 0) : coordinates e z ∈ K ∧ mass (slow z) ≤ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  have h5 := hb 5
  have h6 := hb 6
  have h7 := hb 7
  have h8 := hb 8
  simp only [barriers,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,sub_nonpos]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hs := slow_positive hp
  have hm : 0 < mass (slow z) := lt_of_lt_of_le (by norm_num) h0
  rw [logShare_eq _ hs] at h2
  have share := (Real.log_le_log_iff (div_pos (mul_pos (mul_pos (hs 0) (hs 1)) (hs 2)) (pow_pos hm 3))
    (by norm_num : (0:ℝ)<1/54)).mp h2
  refine ⟨⟨⟨⟨fun i => (hs i).le,?_⟩,⟨?_,?_⟩⟩,h0,?_⟩,h1⟩
  · intro i
    change slow z i ≤ 2
    unfold mass at h1
    fin_cases i <;> dsimp <;> linarith [hs 0,hs 1,hs 2]
  · intro i
    change -width ≤ errors e z i
    fin_cases i <;> dsimp <;> linarith
  · intro i
    change errors e z i ≤ width
    fin_cases i <;> first | exact h3 | exact h5 | exact h7
  · have hh := (div_le_iff₀ (pow_pos hm 3)).mp share
    change slow z 0 * slow z 1 * slow z 2 ≤ (mass (slow z))^3/54
    linarith

private theorem starts_inside {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∀ i, barriers e (initial e) i < 0 := by
  obtain ⟨hp,hm,hs,hE⟩ := initial_strict he
  have hl : logShare (slow (initial e)) < Real.log (1/54) := by
    rw [logShare_eq _ (slow_positive hp),hs]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  intro i
  fin_cases i <;> norm_num [barriers,hm,hE,width]
  linarith

private theorem active_level {e : ℝ} {z : FullState} (i : Fin 9)
    (h : barriers e z i = 0) : level (coordinates e z) i = 0 := by
  fin_cases i <;> first | exact h | rfl

private theorem barrier_cont {e t : ℝ} {x : ℝ → FullState}
    (hc : ContinuousAt x t) (hp : ∀ i, 0 < x t i) (i : Fin 9) :
    ContinuousAt (fun s => barriers e (x s) i) t := by
  have h (j : Fin 6) : ContinuousAt (fun s => x s j) t := continuousAt_pi.mp hc j
  have hS : 0 < x t 0 + x t 1 + x t 2 := by linarith [hp 0,hp 1,hp 2]
  fin_cases i <;> dsimp [barriers,logShare,slow,errors,mass] <;>
    fun_prop (disch := first | exact hS.ne' | exact (hp _).ne')

/-- The displayed velocities include the per-capita forcing on every slow
and fast species. This identity also holds on the coordinate faces. -/
private theorem forced_field {e : ℝ} (he : e = 1 ∨ e = -1) (z c : FullState) (i : Fin 6) :
    z i * (g e z i + c i) =
      combine (du e (coordinates e z) c) (dw e (coordinates e z) c) i := by
  let p := coordinates e z
  let W := resident e p.1 p.2
  have orig := full_field he p.1 p.2 i
  change speed i * (combine p.1 W i) * (six e).growth (combine p.1 W) i = _ at orig
  have eq : combine p.1 W = z := stateAt_coordinates e z
  rw [eq] at orig
  have split : z i * g e z i = combine (velocity p.1 (perturb e p.2)) (fastVelocity W p.2) i := by
    rw [← orig]; dsimp [g]; ring
  rw [mul_add,split]
  have coordinate := congrFun eq i
  change _ = combine (du e p c) (dw e p c) i
  fin_cases i <;> dsimp [du,dw,combine,velocity,slow,fast] at coordinate ⊢ <;>
    dsimp [W] at * <;> rw [← coordinate] <;> ring

private theorem barrier_deriv {e : ℝ} (he : e = 1 ∨ e = -1) (x : ℝ → FullState)
    (t : ℝ) (c : FullState) (hp : ∀ i, 0 < x t i) (low : 1/2 ≤ mass (slow (x t)))
    (hd : ∀ i, HasDerivAt (fun s => x s i) (x t i * (g e (x t) i + c i)) t) :
    ∀ i, HasDerivAt (fun s => barriers e (x s) i) (slope e (coordinates e (x t)) c i) t := by
  let p := coordinates e (x t)
  let u := fun s => slow (x s)
  let v := du e p c
  let w' := dw e p c
  have dx (i) : HasDerivAt (fun s => x s i) (combine v w' i) t := forced_field he _ c i ▸ hd i
  have hslow (i) : HasDerivAt (fun s => u s i) (v i) t := by
    fin_cases i <;> first | exact dx 0 | exact dx 1 | exact dx 2
  have hm : HasDerivAt (fun s => mass (u s)) (mass v) t :=
    ((hslow 0).add (hslow 1)).add (hslow 2)
  have hlog : HasDerivAt (fun s => logShare (u s)) (slope e p c 2) t := by
    rw [slope_log e p c low]
    exact log_hasDerivAt u _ t (slow_positive hp) hslow
  have e0 : HasDerivAt (fun s => errors e (x s) 0) (errorVelocity e v w' 0) t := by
    convert ((dx 3).sub_const 100).sub
      (((((hslow 0).neg.sub ((hslow 1).const_mul 9)).add ((hslow 2).const_mul 3)).const_mul e).div_const 4) using 1 <;> rfl
  have e1 : HasDerivAt (fun s => errors e (x s) 1) (errorVelocity e v w' 1) t := by
    convert (dx 4).sub ((((hslow 1).const_mul (7*e)).const_sub 400).sub ((dx 3).const_mul 3)) using 1
    · rfl
    · dsimp [combine,errorVelocity]; ring
  have e2 : HasDerivAt (fun s => errors e (x s) 2) (errorVelocity e v w' 2) t := by
    convert (dx 5).sub ((((hslow 2).const_mul (7*e)).const_add (-200)).add ((dx 4).const_mul 3)) using 1
    · funext s; dsimp [errors,u,slow]
    · dsimp [combine,errorVelocity]; ring
  intro i; fin_cases i <;> first
    | exact hm.const_sub (1/2) | exact hm.sub_const 2 | exact hlog.sub_const (Real.log (1/54))
    | exact e0.sub_const width | exact e0.neg.sub_const width
    | exact e1.sub_const width | exact e1.neg.sub_const width
    | exact e2.sub_const width | exact e2.neg.sub_const width

/-- For either orientation and every fixed interaction direction, all
sufficiently small equilibrium-preserving perturbations fail permanence. -/
theorem perturbed_failure {e : ℝ} (he : e = 1 ∨ e = -1) (D : Maths.Counterexample.Interaction) :
    ∀ᶠ s : ℝ in 𝓝 0, ¬ Maths.LotkaVolterra.Permanent (matrix (scaledA e) D s)
      (intrinsicAt (scaledR e) (equilibrium e) D s) := by
  let q := equilibrium e
  filter_upwards [robust_tube he D q] with s good
  rintro ⟨global,lo,hi,hlo,_,bounds⟩
  obtain ⟨x,x0,sol,pos⟩ := global (initial e) (initial_strict he).1
  let c := fun t => displacement D q s (x t)
  let p := fun t => coordinates e (x t)
  have hd (t : ℝ) (ht : 0 ≤ t) (i : Fin 6) : HasDerivAt (fun a => x a i)
      (x t i * (g e (x t) i + c t i)) t := by
    have h := sol t ht i
    change HasDerivAt _ (_ * rate (scaledA e) D (scaledR e) q s _ i) t at h
    rwa [rate_eq,scaled_growth] at h
  have safe (t : ℝ) (hk : p t ∈ K) (i : Fin 9) (wall : level (p t) i = 0) :
      slope e (p t) (c t) i < ceiling i := by
    simpa only [p,stateAt_coordinates,c] using good (p t) hk i wall
  have strict := SchurFlowTools.strict_barriers (fun i t => barriers e (x t) i)
    (fun i t ht => (barrier_cont (continuousAt_pi.mpr (fun j => (sol t ht j).continuousAt))
      (pos t ht) i).continuousWithinAt)
    (by simpa only [x0] using starts_inside he)
    (fun t ht hb i hh => by
      have hk := (tube_membership (pos t ht.le) hb).1
      have neg := safe t hk i (active_level i hh)
      have lim : ceiling i ≤ 0 := by unfold ceiling; split <;> norm_num
      exact ⟨_,neg.trans_le lim,barrier_deriv he x t (c t) (pos t ht.le) hk.2.1 (hd t ht.le) i⟩)
  have inside (t : ℝ) (ht : 0 ≤ t) := tube_membership (pos t ht) (fun i => (strict t ht i).le)
  let F := fun t => logShare (slow (x t)) + t/1600
  have hF (t : ℝ) (ht : 0 ≤ t) : ∃ d ≤ 0, HasDerivAt F d t := by
    have hk := (inside t ht).1
    have h := (barrier_deriv he x t (c t) (pos t ht) hk.2.1 (hd t ht) 2).add_const (Real.log (1/54))
    have hlog : HasDerivAt (fun a => logShare (slow (x a))) (slope e (p t) (c t) 2) t := by
      simpa only [barriers,Matrix.cons_val,sub_add_cancel] using h
    have neg : slope e (p t) (c t) 2 < -(1/1600) := safe t hk 2 rfl
    exact ⟨_,by linarith, hlog.add ((hasDerivAt_id t).div_const 1600)⟩
  have anti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro t ht; obtain ⟨_,_,h⟩ := hF t ht; exact h.continuousAt.continuousWithinAt
    · intro t ht; obtain ⟨_,_,h⟩ := hF t (interior_subset ht); exact h.differentiableAt.differentiableWithinAt
    · intro t ht; obtain ⟨_,hn,h⟩ := hF t (interior_subset ht); rwa [h.deriv]
  let lower := 3*Real.log lo - 3*Real.log 2
  obtain ⟨t,hb,ht,large⟩ := ((bounds x (pos 0 le_rfl) sol).and
    ((eventually_ge_atTop (0:ℝ)).and
      (eventually_ge_atTop (1600*(logShare (slow (initial e))-lower)+1)))).exists
  have upper := (inside t ht).2
  have ml := (inside t ht).1.2.1
  have hlogM : Real.log (mass (slow (x t))) ≤ Real.log 2 :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ml) upper
  have lb : lower ≤ logShare (slow (x t)) := by
    change 3*Real.log lo - 3*Real.log 2 ≤ Real.log (x t 0) + Real.log (x t 1) +
      Real.log (x t 2) - 3*Real.log (mass (slow (x t)))
    linarith [Real.log_le_log hlo (hb 0).1,Real.log_le_log hlo (hb 1).1,Real.log_le_log hlo (hb 2).1]
  have decrease := anti (a:=0) (b:=t) (by simp) ht ht
  simp only [F,x0,zero_div,add_zero] at decrease
  linarith

end
end SchurHosts
