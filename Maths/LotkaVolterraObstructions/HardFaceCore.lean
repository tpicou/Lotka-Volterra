import Maths.LotkaVolterraObstructions.HardFace
import Maths.LotkaVolterraObstructions.Positive

/-! Convergence of the two coupled core populations on the face x₃ = 0.
The relay chain enters their two equations only through x₄, whose forcing
was bounded from the original equations in HardFace. -/
namespace RelayChain.HardFace

open Family Set Filter
open scoped Topology
noncomputable section

/-- The limiting two-population subsystem has a diagonal entropy with weights
1 and 1/2. The x₁,x₂ cross terms cancel exactly and the remaining forcing is linear in x₄. -/
private theorem core_drift {m : ℕ} (z : State m) (hz : z (.inl 2) = 0) :
    (z (.inl 0)-5/4)*rate z (.inl 0) + (1/2)*(z (.inl 1)-1/4)*rate z (.inl 1) =
      -((z (.inl 0)-5/4)^2+(z (.inl 1)-1/4)^2) + 6*(z (.inl 1)-1/4)*z (.inl 3) := by
  norm_num [rate,coreRates,hz]
  ring

private theorem limit_of_square_bound {u D : ℝ → ℝ} {a : ℝ}
    (hD : Tendsto D atTop (𝓝 0)) (hbound : ∀ t, (u t-a)^2 ≤ D t) :
    Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop] at hD ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hD (ε^2) (sq_pos_of_pos hε)
  refine ⟨T, fun t ht => ?_⟩
  have h := hT t ht
  rw [Real.dist_eq,sub_zero] at h
  rw [Real.dist_eq,abs_lt]
  have hh : (u t - a)^2 < ε^2 := (hbound t).trans_lt ((le_abs_self (D t)).trans_lt h)
  exact abs_lt_of_sq_lt_sq' hh hε.le

/-- All relative-interior solutions on the hard face converge in core
coordinates 1 and 2 to the corresponding values of the fourth cycle node. -/
theorem core_convergence {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : Interior (x 0)) :
    Tendsto (fun t => x t (.inl 0)) atTop (𝓝 (5/4 : ℝ)) ∧
    Tendsto (fun t => x t (.inl 1)) atTop (𝓝 (1/4 : ℝ)) := by
  obtain ⟨⟨C,hC,hdec⟩,_,_⟩ := fourth_extinction hx h₀
  let U := Family.upper m (max 3 ‖x 0‖)
  let B := max 1 ‖U‖
  let K := 6*B*C
  let D := fun t => (x t (.inl 0)-5/4)^2 + (x t (.inl 1)-1/4)^2
  let slope := fun z : State m =>
    2*(z (.inl 0)-5/4)*field z (.inl 0)+2*(z (.inl 1)-1/4)*field z (.inl 1)
  let entropy := fun z : State m =>
    Positive.coordinateEntropy (5/4) (z (.inl 0))
      + (1/2)*Positive.coordinateEntropy (1/4) (z (.inl 1))
  let energy := fun t => entropy (x t) + (K/23)*Real.exp (-23*t)
  let energyRate := fun t => (x t (.inl 0)-5/4)*rate (x t) (.inl 0)
    + (1/2)*(x t (.inl 1)-1/4)*rate (x t) (.inl 1) - K*Real.exp (-23*t)
  have hB : 0 ≤ B := (norm_nonneg U).trans (le_max_right ..)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have coord (i : Species m) (t : ℝ) (ht : 0 ≤ t) := hasDerivAt_pi.mp (hx t ht) i
  have pos (i : Fin 5) (hi : i ≠ 2) (t : ℝ) (ht : 0 ≤ t) : 0 < x t (.inl i) :=
    (interior_forward hx h₀ ht).2 _ (by simpa using hi)
  have dD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (slope (x t)) t := by
    convert (((coord (.inl 0) t ht).sub_const (5/4)).pow 2).add
      (((coord (.inl 1) t ht).sub_const (1/4)).pow 2) using 1
    dsimp [slope]
    ring
  have dE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt energy (energyRate t) t := by
    have hu := Positive.coordinateEntropy_derivative (a := (5/4 : ℝ))
      (f := rate (x t) (.inl 0)) (coord (.inl 0) t ht) (pos 0 (by decide) t ht)
    have hv := Positive.coordinateEntropy_derivative (a := (1/4 : ℝ))
      (f := rate (x t) (.inl 1)) (coord (.inl 1) t ht) (pos 1 (by decide) t ht)
    have hg := (((hasDerivAt_id t).const_mul (-23 : ℝ)).exp).const_mul (K/23)
    convert (hu.add (hv.const_mul (1/2))).add hg using 1 <;> first | rfl | dsimp [energyRate]; ring
  have epos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ energy t := by
    have hu := Positive.coordinateEntropy_nonneg (by norm_num : (0:ℝ) < 5/4) (pos 0 (by decide) t ht)
    have hv := Positive.coordinateEntropy_nonneg (by norm_num : (0:ℝ) < 1/4) (pos 1 (by decide) t ht)
    dsimp [energy, entropy]
    positivity
  have diss (t : ℝ) (ht : 0 ≤ t) : energyRate t ≤ -D t := by
    have hb := (solution_mem_box hx h₀ ht).2 (.inl 1)
    have hb' : x t (.inl 1) ≤ B := hb.trans (((le_abs_self _).trans
      (norm_le_pi_norm U (.inl 1))).trans (le_max_right ..))
    have hp := (pos 3 (by decide) t ht).le
    have hf : 6*(x t (.inl 1)-1/4)*x t (.inl 3) ≤ K*Real.exp (-23*t) := calc
      _ ≤ (6*B)*x t (.inl 3) := mul_le_mul_of_nonneg_right (by linarith) hp
      _ ≤ (6*B)*(C*Real.exp (-23*t)) := mul_le_mul_of_nonneg_left (hdec t ht) (by positivity)
      _ = _ := by dsimp [K]; ring
    dsimp only [energyRate,D]
    rw [core_drift _ (interior_forward hx h₀ ht).1]
    linarith
  have hc (i : Species m) : Continuous (fun z : State m => field z i) :=
    (continuous_apply i).comp (smooth_field m).continuous
  have continuous_slope : Continuous slope := by dsimp [slope]; fun_prop
  obtain ⟨lb, hlb⟩ := (isCompact_Icc.image continuous_slope : IsCompact (slope '' Icc 0 U)).bddBelow
  have lim : Tendsto D atTop (𝓝 0) := Positive.dissipation_tendsto_zero
    (M := max 1 (-lb)) (lt_of_lt_of_le zero_lt_one (le_max_left ..)) dE dD
    epos (fun t _ => by dsimp [D]; positivity) diss (fun t ht => by
      have h := hlb (Set.mem_image_of_mem slope (solution_mem_box hx h₀ ht))
      linarith [le_max_right (1:ℝ) (-lb)])
  exact ⟨limit_of_square_bound lim (fun t => by dsimp [D]; nlinarith [sq_nonneg (x t (.inl 1)-1/4)]),
    limit_of_square_bound lim (fun t => by dsimp [D]; nlinarith [sq_nonneg (x t (.inl 0)-5/4)])⟩

end
end RelayChain.HardFace

#print axioms RelayChain.HardFace.core_convergence
