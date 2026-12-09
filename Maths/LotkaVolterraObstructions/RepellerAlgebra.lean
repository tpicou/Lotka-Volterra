import Maths.LotkaVolterraObstructions.FamilyFlow

/-! Polynomial inequalities protecting the interior trajectories against two
boundary faces. The derivative identities also hold on coordinate hyperplanes. -/
namespace RelayChain.Family
open Set Filter Topology
noncomputable section
variable {m : ℕ}

def numOne (z : State m) : ℝ := z (.inl 1) + z (.inl 0)*z (.inl 2)
def denOne (z : State m) : ℝ := z (.inl 0)^2
def numTwo (z : State m) : ℝ :=
  z (.inl 2)^4*z (.inl 0)^4 + z (.inl 3)*z (.inl 0)^6*z (.inl 1) +
    z (.inl 4)*(∏ j : Fin m, z (.inr j))*z (.inl 1)^4
def denTwo (z : State m) : ℝ := z (.inl 0)^6*z (.inl 1)

theorem differentiable_numOne : Differentiable ℝ (@numOne m) := by unfold numOne; fun_prop
theorem differentiable_denOne : Differentiable ℝ (@denOne m) := by unfold denOne; fun_prop
theorem differentiable_numTwo : Differentiable ℝ (@numTwo m) := by unfold numTwo; fun_prop
theorem differentiable_denTwo : Differentiable ℝ (@denTwo m) := by unfold denTwo; fun_prop
theorem continuous_numOne : Continuous (@numOne m) := differentiable_numOne.continuous
theorem continuous_denOne : Continuous (@denOne m) := differentiable_denOne.continuous
theorem continuous_numTwo : Continuous (@numTwo m) := differentiable_numTwo.continuous
theorem continuous_denTwo : Continuous (@denTwo m) := differentiable_denTwo.continuous

private def PerCapitaDeriv (f : ℝ → ℝ) (r t : ℝ) := HasDerivAt f (f t*r) t

private theorem pc_mul {f g : ℝ → ℝ} {r s t : ℝ} (hf : PerCapitaDeriv f r t)
    (hg : PerCapitaDeriv g s t) : PerCapitaDeriv (fun v => f v * g v) (r+s) t := by
  unfold PerCapitaDeriv at *
  convert hf.mul hg using 1
  ring

private theorem pc_pow {f : ℝ → ℝ} {r t : ℝ} (hf : PerCapitaDeriv f r t) (n : ℕ) :
    PerCapitaDeriv (fun v => f v ^ n) (n*r) t := by
  induction n with
  | zero => simpa [PerCapitaDeriv] using hasDerivAt_const t (1:ℝ)
  | succ n ih =>
    convert pc_mul ih hf using 2 <;> simp [pow_succ, add_mul]

private theorem pc_prod {ι : Type*} [DecidableEq ι] {f : ι → ℝ → ℝ} {r : ι → ℝ} {t : ℝ}
    (s : Finset ι) (hf : ∀ i, PerCapitaDeriv (f i) (r i) t) :
    PerCapitaDeriv (fun u => ∏ i ∈ s, f i u) (∑ i ∈ s, r i) t := by
  induction s using Finset.induction_on with
  | empty => simpa [PerCapitaDeriv] using hasDerivAt_const t (1:ℝ)
  | insert i s hi ih => simpa [hi] using pc_mul (hf i) ih

private theorem positive_weighted_two {p q a b : ℝ}
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (s0 : 0 < p+q) (a0 : 0 < a) (b0 : 0 < b) :
    0 < p*a + q*b := by
  rcases eq_or_lt_of_le p0 with h | h
  · subst p; simpa using mul_pos (by simpa using s0) b0
  · exact add_pos_of_pos_of_nonneg (mul_pos h a0) (mul_nonneg q0 b0.le)

private theorem positive_weighted_three {p q w a b c : ℝ}
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (w0 : 0 ≤ w) (s0 : 0 < p+q+w)
    (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) : 0 < p*a+q*b+w*c := by
  by_cases h : 0 < p+q
  · exact add_pos_of_pos_of_nonneg (positive_weighted_two p0 q0 h a0 b0) (mul_nonneg w0 c0.le)
  · have hw : 0 < w := by linarith
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg p0 a0.le) (mul_nonneg q0 b0.le))
      (mul_pos hw c0)

theorem crossing_one {x : ℝ → State m} {t d : ℝ}
    (hx : Solution x) (ht : 0 ≤ t) (hn : 0 ≤ x t)
    (hU : 0 < numOne (x t)) (heq : numOne (x t) = d*denOne (x t))
    (hsmall : x t (.inl 1)+x t (.inl 2) < 1/8) :
    ∃ g > 0, HasDerivAt (fun s => numOne (x s)-d*denOne (x s)) g t := by
  let X (j : Fin 5) (s : ℝ) := x s (.inl j)
  let f (j : Fin 5) := rate (x t) (.inl j)
  have hX (j : Fin 5) : PerCapitaDeriv (X j) (f j) t := hasDerivAt_pi.mp (hx t ht) (.inl j)
  have n (i : Fin 5) : 0 ≤ X i t := hn (.inl i)
  have nn (i : Fin 5) : 0 ≤ x t (.inl i) := hn (.inl i)
  have ha : 0 < f 1 - 2*f 0 := by
    dsimp [f,rate,coreRates]; linarith only [hsmall, nn 3]
  have hb : 0 < (f 0+f 2) - 2*f 0 := by
    dsimp [f,rate,coreRates]; linarith only [hsmall, nn 1, nn 2]
  let p := X 1 t
  let q := X 0 t * X 2 t
  let b := denOne (x t)
  change 0 < p + q at hU
  change p + q = d*b at heq
  refine ⟨p*(f 1-2*f 0)+q*((f 0+f 2)-2*f 0),
    positive_weighted_two (n 1) (mul_nonneg (n 0) (n 2)) hU ha hb, ?_⟩
  have hP : HasDerivAt (X 1) (p*f 1) t := hX 1
  have hQ : HasDerivAt (fun s => X 0 s * X 2 s) (q*(f 0 + f 2)) t := pc_mul (hX 0) (hX 2)
  have hB : HasDerivAt (fun s => (X 0 s)^2) (b*(2*f 0)) t := by
    exact pc_pow (hX 0) 2
  convert (hP.add hQ).sub (hB.const_mul d) using 1
  · rfl
  · linear_combination -(2*f 0) * heq

theorem crossing_two {x : ℝ → State m} {t d : ℝ}
    (hx : Solution x) (ht : 0 ≤ t) (hn : 0 ≤ x t)
    (hU : 0 < numTwo (x t)) (heq : numTwo (x t) = d*denTwo (x t))
    (hsmall : x t (.inl 2)+x t (.inl 3)+x t (.inl 4) < 1/100) :
    ∃ g > 0, HasDerivAt (fun s => numTwo (x s)-d*denTwo (x s)) g t := by
  let X (j : Fin 5) (s : ℝ) := x s (.inl j)
  let f (j : Fin 5) := rate (x t) (.inl j)
  let Z (s : ℝ) := ∏ j : Fin m, x s (.inr j)
  let G := ∑ j : Fin m, rate (x t) (.inr j)
  have hX (j : Fin 5) : PerCapitaDeriv (X j) (f j) t := hasDerivAt_pi.mp (hx t ht) (.inl j)
  have n (j : Fin 5) : 0 ≤ X j t := hn (.inl j)
  have hZ : PerCapitaDeriv Z G t :=
    pc_prod (f := fun j s => x s (.inr j)) Finset.univ
      (fun j => hasDerivAt_pi.mp (hx t ht) (.inr j))
  have z0 : 0 ≤ Z t := Finset.prod_nonneg fun j _ => hn (.inr j)
  let p := X 2 t^4 * X 0 t^4
  let b := denTwo (x t)
  let q := X 3 t * X 0 t^6 * X 1 t
  let w := X 4 t * Z t * X 1 t^4
  let D := 6*f 0+f 1
  let P := 4*f 2+4*f 0
  let Q := f 3+6*f 0+f 1
  let W := f 4+G+4*f 1
  have cancel : f 4 + G = -2+12*x t (.inl 1)-x t (.inl 4) := effectiveRate (x t)
  have nn (i : Fin 5) : 0 ≤ x t (.inl i) := hn (.inl i)
  have posP : 0 < P-D := by
    dsimp [P,D,f,rate,coreRates]
    linarith only [hsmall, nn 2, nn 3, nn 4]
  have posQ : 0 < Q-D := by
    dsimp [Q,D,f,rate,coreRates]
    linarith only [hsmall, nn 2, nn 3, nn 4]
  have posW : 0 < W-D := by
    dsimp only [W,D]
    rw [cancel]
    dsimp [f,rate,coreRates]
    linarith only [hsmall, nn 2, nn 3, nn 4]
  change 0 < p+q+w at hU
  change p+q+w = d*b at heq
  refine ⟨p*(P-D)+q*(Q-D)+w*(W-D),
    positive_weighted_three (mul_nonneg (pow_nonneg (n 2) _) (pow_nonneg (n 0) _))
      (mul_nonneg (mul_nonneg (n 3) (pow_nonneg (n 0) _)) (n 1))
      (mul_nonneg (mul_nonneg (n 4) z0) (pow_nonneg (n 1) _)) hU posP posQ posW, ?_⟩
  have hP : PerCapitaDeriv (fun s => X 2 s^4 * X 0 s^4) P t := pc_mul (pc_pow (hX 2) 4) (pc_pow (hX 0) 4)
  have hB : PerCapitaDeriv (fun s => X 0 s^6 * X 1 s) D t := pc_mul (pc_pow (hX 0) 6) (hX 1)
  have hQ : PerCapitaDeriv (fun s => X 3 s * X 0 s^6 * X 1 s) Q t :=
    pc_mul (pc_mul (hX 3) (pc_pow (hX 0) 6)) (hX 1)
  have hW : PerCapitaDeriv (fun s => X 4 s * Z s * X 1 s^4) W t :=
    pc_mul (pc_mul (hX 4) hZ) (pc_pow (hX 1) 4)
  have hp' : HasDerivAt _ (p*P) t := hP
  have hq' : HasDerivAt _ (q*Q) t := hQ
  have hw' : HasDerivAt _ (w*W) t := hW
  have hb' : HasDerivAt _ (b*D) t := hB
  convert ((hp'.add hq').add hw').sub (hb'.const_mul d) using 1
  · rfl
  · linear_combination -D * heq

end
end RelayChain.Family
#print axioms RelayChain.Family.crossing_one
#print axioms RelayChain.Family.crossing_two
