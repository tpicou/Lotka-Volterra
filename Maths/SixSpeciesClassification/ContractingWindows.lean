import Maths.LotkaVolterra.ForwardSolutions

namespace Maths.SixSpeciesClassification.ContractingWindows
open Set Filter Topology Maths.LotkaVolterra MeasureTheory
noncomputable section
variable {I : Type*} [Fintype I]

def window (A : I → I → ℝ) (r : I → ℝ) (w : I → ℕ) (x : ℝ → I → ℝ) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, ∑ i, (w i : ℝ) * growth A r (x t) i

private theorem multiplier {A : I → I → ℝ} {r : I → ℝ} {x : ℝ → I → ℝ}
    (sol : Solution A r x) (w : I → ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∏ i, x T i ^ w i) = (∏ i, x 0 i ^ w i) * Real.exp (window A r w x T) := by
  let y := fun s : ℝ => x (max s 0)
  have xc : ContinuousOn x (Ici 0) := fun s hs =>
    (hasDerivAt_pi.mpr (sol s hs)).continuousAt.continuousWithinAt
  have yc : Continuous y := xc.comp_continuous (continuous_id.max continuous_const)
    (fun s => show 0 ≤ max s 0 from le_max_right s 0)
  have h := TerminalTrap.monomial_evolution w (fun i t => y t i)
    (fun i t => growth A r (y t) i) (fun i => (continuous_apply i).comp yc)
    (fun i => by unfold growth; fun_prop) hT (by
      intro i t ht
      have same : (fun u => y u i) =ᶠ[𝓝 t] (fun u => x u i) := by
        filter_upwards [eventually_gt_nhds ht.1] with s hs using by simp [y,max_eq_left hs.le]
      simpa only [y,max_eq_left ht.1.le] using (sol t ht.1.le i).congr_of_eventuallyEq same)
  have eq : window A r w y T = window A r w x T := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp [y,max_eq_left ht.1]
  change _ = _ * Real.exp (window A r w y T) at h
  rw [eq] at h
  simpa only [y,max_eq_left hT,max_self] using h

/-- Repeated finite-time returns with uniformly negative integrated weighted
growth contradict the common eventual lower bound for positive trajectories. -/
theorem not_permanent {A : I → I → ℝ} {r : I → ℝ} (w : I → ℕ)
    (N : Set (I → ℝ)) (start : ∃ z ∈ N, ∀ i, 0 < z i)
    {T c : ℝ} (hT : 0 < T) (hc : c < 0)
    (step : ∀ x, Solution A r x → x 0 ∈ N → (∀ i, 0 < x 0 i) →
      x T ∈ N ∧ window A r w x T ≤ c) : ¬ Permanent A r := by
  rintro ⟨global,lo,hi,hlo,_,box⟩
  obtain ⟨z,hz,hp⟩ := start
  obtain ⟨x,x0,sol,pos⟩ := global z hp
  let P := fun t => ∏ i, x t i ^ w i
  have iter (n : ℕ) : x (n*T) ∈ N ∧ P (n*T) ≤ Real.exp c ^ n * P 0 := by
    induction n with
    | zero => simpa [x0] using hz
    | succ n ih =>
      let a : ℝ := n*T
      have ha : 0 ≤ a := by dsimp [a]; positivity
      let y := fun t => x (a+t)
      have ys : Solution A r y := fun t ht i => by
        simpa [y,Function.comp_def] using (sol (a+t) (add_nonneg ha ht) i).comp t
          ((hasDerivAt_id t).const_add a)
      obtain ⟨ret,neg⟩ := step y ys (by simpa [y,a] using ih.1) (by simpa [y] using pos a ha)
      have m := multiplier ys w hT.le
      have val : P (a+T) ≤ Real.exp c * P a := by
        change (∏ i, y T i ^ w i) ≤ _
        rw [m,mul_comm]
        simp only [y,add_zero]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr neg)
          (Finset.prod_nonneg fun i _ => pow_nonneg (pos a ha i).le _)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ⟨ret,val.trans (by
        calc Real.exp c * P a ≤ Real.exp c * (Real.exp c ^ n * P 0) :=
               mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
             _ = _ := by ring)⟩
  have tends : Tendsto (fun n : ℕ => (n:ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  have small : Tendsto (fun n : ℕ => Real.exp c ^ n * P 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos c).le
      (Real.exp_lt_one_iff.mpr hc)).mul_const (P 0)
  have lower : 0 < ∏ i, lo ^ w i := Finset.prod_pos fun i _ => pow_pos hlo _
  obtain ⟨n,hn,hb⟩ := ((small.eventually_lt_const lower).and
    (tends.eventually (box x (by simpa [x0] using hp) sol))).exists
  exact hn.not_ge ((Finset.prod_le_prod₀ (fun i _ => pow_nonneg hlo.le (w i))
    (fun i _ => pow_le_pow_left₀ hlo.le (hb i).1 (w i))).trans (iter n).2)

end
end Maths.SixSpeciesClassification.ContractingWindows
