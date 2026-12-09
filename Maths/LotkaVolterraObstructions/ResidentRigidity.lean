import Maths.LotkaVolterraObstructions.Positive
/-! Positive resident trajectories that stay uniformly inside a bounded face
for all past times are rigid when the resident interaction is diagonally stable. -/

namespace RelayChain.ResidentRigidity
open Set Filter Topology
open _root_.RelayChain.Positive
noncomputable section
variable {V : Type*} [Fintype V]

private theorem entropy_upper {a u : ℝ} (ha : 0 < a) (hu : a/2 ≤ u) :
    coordinateEntropy a u ≤ 2/a*(u-a)^2 := by
  have hp : 0 < u := lt_of_lt_of_le (half_pos ha) hu
  have h := Real.log_le_sub_one_of_pos (div_pos ha hp)
  rw [Real.log_div ha.ne' hp.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_left h ha.le
  have h₂ : coordinateEntropy a u ≤ (u-a)^2/u := by
    unfold coordinateEntropy
    field_simp [hp.ne'] at h₁ ⊢
    nlinarith
  apply h₂.trans
  rw [div_le_iff₀ hp]
  field_simp [ha.ne']
  nlinarith [mul_nonneg (sq_nonneg (u-a)) (show 0 ≤ 2*u-a by linarith)]

private theorem entropy_positive {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hne : u ≠ a) :
    0 < coordinateEntropy a u := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hu ha)
    (show u/a ≠ 1 by intro h; apply hne; exact (div_eq_one_iff_eq ha.ne').mp h)
  rw [Real.log_div hu.ne' ha.ne'] at h
  have h' := mul_lt_mul_of_pos_left h ha
  field_simp [ha.ne'] at h'
  unfold coordinateEntropy
  nlinarith

/-- A bounded past orbit in the half-equilibrium box is constant at time zero. -/
theorem rigid {B : V → V → ℝ} {r d a U : V → ℝ} {c : ℝ}
    (hd : ∀ i, 0 < d i) (hc : 0 < c) (hcert : Coercive B d c)
    (ha : ∀ i, 0 < a i) (heq : ∀ i, growth B r a i = 0)
    {x : ℝ → V → ℝ} (bound : ∀ t ≤ 0, ∀ i, a i/2 ≤ x t i ∧ x t i ≤ U i)
    (ode : ∀ t ≤ 0, ∀ i, HasDerivAt (fun s => x s i) (x t i * growth B r (x t) i) t) :
    x 0 = a := by
  classical
  let E (t : ℝ) := energy d a (x t)
  let e (t : ℝ) := drift B r d a (x t)
  let H (i : V) := 2*d i/a i
  let C := 1 + ∑ i, H i
  have hH (i : V) : 0 ≤ H i := by dsimp [H]; positivity [hd i,ha i]
  have hC : 0 < C := by dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hH i)]
  let k := c/C
  have hk : 0 < k := div_pos hc hC
  have hkC : k*C = c := div_mul_cancel₀ _ hC.ne'
  have hp (t : ℝ) (ht : t ≤ 0) (i : V) := lt_of_lt_of_le (half_pos (ha i)) (bound t ht i).1
  have derivE (t : ℝ) (ht : t ≤ 0) : HasDerivAt E (e t) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa [mul_assoc] using (coordinateEntropy_derivative (a := a i) (ode t ht i) (hp t ht i)).const_mul (d i)
  have major (t : ℝ) (ht : t ≤ 0) : E t ≤ C*∑ i, (x t i-a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have one := Finset.single_le_sum (s := Finset.univ) (fun j _ => hH j) (Finset.mem_univ i)
    have leC : H i ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ d i * (2/a i*(x t i-a i)^2) := mul_le_mul_of_nonneg_left
        (entropy_upper (ha i) (bound t ht i).1) (hd i).le
      _ = H i*(x t i-a i)^2 := by dsimp [H]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right leC (sq_nonneg _)
  let cap := C * ∑ i, (|U i|+|a i|)^2
  have upperE (t : ℝ) (ht : t ≤ 0) : E t ≤ cap := by
    apply (major t ht).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Finset.sum_le_sum
    intro i _
    have h := (bound t ht i).2.trans (le_abs_self (U i))
    have hb : |x t i-a i| ≤ |U i|+|a i| := by
      rw [abs_le]
      constructor <;> linarith only [h, hp t ht i, le_abs_self (a i),neg_abs_le (a i),abs_nonneg (U i)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have diss (t : ℝ) (ht : t ≤ 0) : e t ≤ -k * E t := by
    have h₁ := (drift_le (fun i => (hd i).le) (fun i => (hp t ht i).le)
      (fun i => (heq i).le) (fun i => by rw [heq i,mul_zero])).trans (hcert _)
    have h₂ := mul_le_mul_of_nonneg_left (major t ht) hk.le
    rw [← mul_assoc, hkC] at h₂
    change e t ≤ -c*∑ i, (x t i-a i)^2 at h₁
    linarith
  let W := fun t => Real.exp (k*t)*E t
  have dw (t : ℝ) (ht : t ≤ 0) :
      HasDerivAt W (Real.exp (k*t) * (k*E t+e t)) t := by
    convert (((hasDerivAt_id t).const_mul k).exp.mul (derivE t ht)) using 1 <;> first | rfl | dsimp [W,id]; ring
  have ant : AntitoneOn W (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic _)
    (fun t ht => (dw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dw t (mem_Iic.mp (interior_subset ht))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' : t ≤ 0 := mem_Iic.mp (interior_subset ht)
      rw [(dw t ht').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [diss t ht']))
  have lim : Tendsto (fun t : ℝ => Real.exp (k*t)*cap) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hk).mpr tendsto_id)).mul_const cap
  have low : E 0 ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    have h : W 0 ≤ W t := ant (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
    simpa [W] using h.trans (mul_le_mul_of_nonneg_left (upperE t ht) (Real.exp_pos _).le)
  funext i
  by_contra ne
  have hterm := Finset.single_le_sum (s := Finset.univ) (fun j _ =>
    mul_nonneg (hd j).le (coordinateEntropy_nonneg (ha j) (hp 0 le_rfl j))) (Finset.mem_univ i)
  have hpos := mul_pos (hd i) (entropy_positive (ha i) (hp 0 le_rfl i) ne)
  exact (not_lt_of_ge (hterm.trans low)) hpos

end
end RelayChain.ResidentRigidity

#print axioms RelayChain.ResidentRigidity.rigid
