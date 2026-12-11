import Maths.SixSpeciesClassification.Hosts.C1Passage

/-! A monotone logarithmic coordinate between the two absent-clone nodes.
The exterior species have no positive equilibrium on the clone-free face;
an exact row combination gives a uniform lower bound on the speed of passage. -/
namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology
noncomputable section

def weightQ : Fin 6 → ℚ := ![0,
  -45560181372583200000/579878790454380265927,242425124051124000000/579878790454380265927,
  0,-1/4013,-31073618397219600000/579878790454380265927]

theorem weight_bounds : weightQ 0 = 0 ∧ weightQ 3 = 0 ∧ weightQ 1 < 0 ∧ weightQ 5 < 0 ∧
    0 < weightQ 2 ∧ weightQ 2 < 1 ∧ weightQ 4 < 0 ∧ -weightQ 4 < 1 := by decide +kernel

private def baseDrift : ℚ := ∑ i, weightQ i * rateQ i
private def columnQ (j : Fin 6) := ∑ i, weightQ i * baseQ i j

private theorem phase_data :
    0 < baseDrift ∧ weightQ 0 = 0 ∧ weightQ 3 = 0 ∧ 0 < weightQ 2 ∧ weightQ 4 < 0 ∧
    ∀ j, j ≠ 0 → j ≠ 3 → columnQ j = if j = 4 then 1 else 0 := by decide +kernel

def phase (x : State) := ∑ i, (weightQ i : ℝ) * Real.log (x i)
def speed (H : Interaction) (s : ℝ) (x : State) :=
  ∑ i, (weightQ i : ℝ) * perCapita (matrix H s) (rates H s) x i

private theorem speed_zero (H : Interaction) (x : State) : speed H 0 x =
    (baseDrift : ℝ) + x 4 + (columnQ 0 : ℝ)*x 0 + (columnQ 3 : ℝ)*x 3 := by
  have form (j : Fin 6) : (columnQ j : ℝ) =
      (if j = 0 then (columnQ 0 : ℝ) else 0) + (if j = 3 then (columnQ 3 : ℝ) else 0) +
      (if j = 4 then 1 else 0) := by
    by_cases a : j = 0
    · subst j; norm_num
    by_cases b : j = 3
    · subst j; norm_num
    rw [phase_data.2.2.2.2.2 j a b]
    split_ifs <;> norm_num
  have col (j : Fin 6) : (∑ i, (weightQ i : ℝ) * A i j) = (columnQ j : ℝ) := by
    simp [columnQ,A,Rat.cast_sum]
  unfold speed
  simp only [perCapita,matrix,rates,zero_mul,add_zero,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  simp_rw [← Finset.sum_mul,col]
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => congrArg (fun v : ℝ => v * x j) (form j))
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul] at sum
  simp at sum
  rw [sum]
  simp [baseDrift,r,Rat.cast_sum]
  ring

/-- The phase increases at a uniform positive speed whenever both clones are
small. The other four populations may range throughout the whole bounded box. -/
theorem positive_flight_speed (H : Interaction) (M : ℝ) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ x : State,
      (∀ j, 0 ≤ x j ∧ x j ≤ M) → x 0 ≤ ε → x 3 ≤ ε → κ ≤ speed H s x := by
  let c : ℝ := baseDrift
  have hc : 0 < c := Rat.cast_pos.mpr phase_data.1
  let m := |(columnQ 0 : ℝ)| + |(columnQ 3 : ℝ)| + 1
  have hm : 0 < m := by dsimp [m]; positivity
  let ε := c / (4*m)
  have he : 0 < ε := div_pos hc (by positivity)
  have prod : ε*(4*m) = c := div_mul_cancel₀ _ (by positivity)
  let K := Icc (0:State) (fun _ => M) ∩ {x : State | x 0 ≤ ε} ∩ {x : State | x 3 ≤ ε}
  have ck : IsCompact K :=
    (isCompact_Icc.inter_right (isClosed_le (continuous_apply 0) continuous_const)).inter_right
      (isClosed_le (continuous_apply 3) continuous_const)
  have cont : Continuous (fun p : ℝ × State => speed H p.1 p.2) := by
    unfold speed perCapita matrix rates; fun_prop
  have step := PerturbedBox.uniform_open (p:=(0:ℝ)) ck (isOpen_lt (continuous_const (y:=c/2)) cont) (by
    intro x hx
    change c/2 < speed H 0 x
    rw [speed_zero]
    have bound (i : Fin 6) (small : x i ≤ ε) : -|(columnQ i : ℝ)| * ε ≤ (columnQ i : ℝ) * x i := by
      calc
        _ ≤ -|(columnQ i : ℝ)| * x i := mul_le_mul_of_nonpos_left small (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le _) (hx.1.1.1 i)
    have one := bound 0 hx.1.2
    have two := bound 3 hx.2
    change c/2 < c + _ + _ + _
    dsimp only [m] at prod
    have nn : 0 ≤ x 4 := hx.1.1.1 4
    linarith only [one,two,prod,he,hc,nn])
  refine ⟨ε,c/2,he,half_pos hc,?_⟩
  filter_upwards [step] with s hs x box u v
  exact (hs x ⟨⟨⟨fun i => (box i).1,fun i => (box i).2⟩,u⟩,v⟩).le

/-- On actual positive trajectories the affine speed is the derivative of
the logarithmic phase. -/
theorem phase_derivative (H : Interaction) (s : ℝ) (x : ℝ → State)
    (sol : Solution (matrix H s) (rates H s) x) (pos : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun v => phase (x v)) (speed H s (x t)) t := by
  have hp := DissipativeBounds.solution_positive _ _ _ sol pos t ht
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  convert (sol t ht i).log (hp i).ne' using 1
  field_simp [(hp i).ne']

/-- A connecting flight with both clones small cannot linger in a compact
subset of the interior of the four-species face. Its duration has one bound
for every sufficiently small signed filling and every positive trajectory. -/
theorem bounded_middle_flight (H : Interaction) {m M : ℝ} (hm : 0 < m) :
    ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ (x : ℝ → State),
      Solution (matrix H s) (rates H s) x → (∀ i, 0 < x 0 i) → ∀ a t : ℝ, 0 ≤ a → a ≤ t →
      (∀ v ∈ Icc a t, (∀ i, x v i ≤ M) ∧ x v 0 ≤ ε ∧ x v 3 ≤ ε ∧
        ∀ i, i ≠ 0 → i ≠ 3 → m ≤ x v i) → t-a ≤ T := by
  obtain ⟨ε,κ,he,hk,fast⟩ := positive_flight_speed H M
  let D := |Real.log m| + |Real.log M| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let C := ∑ i, |(weightQ i : ℝ)| * D
  have hc : 0 ≤ C := Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) hD.le)
  have bound (z : State) (upper : ∀ i, z i ≤ M) (low : ∀ i : Fin 6, i ≠ 0 → i ≠ 3 → m ≤ z i) :
      |phase z| ≤ C := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    by_cases a : i = 0
    · subst i; simp [phase_data.2.1]
    by_cases b : i = 3
    · subst i; simp [phase_data.2.2.1]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have v := low i a b
    have lo := Real.log_le_log hm v
    have hi := Real.log_le_log (hm.trans_le v) (upper i)
    dsimp [D]; rw [abs_le]
    constructor <;> linarith only [lo,hi,abs_nonneg (Real.log m),abs_nonneg (Real.log M),
      neg_abs_le (Real.log m),le_abs_self (Real.log M)]
  refine ⟨ε,(2*C+1)/κ,he,by positivity,?_⟩
  filter_upwards [fast] with s vel x sol x0 a t ha ht stay
  have pos := DissipativeBounds.solution_positive _ _ _ sol x0
  let g := fun v => phase (x v) - κ*v
  have gd (v) (hv : v ∈ Icc a t) : HasDerivAt g (speed H s (x v)-κ) v := by
    have line : HasDerivAt (fun y : ℝ => κ*y) κ v := by simpa using (hasDerivAt_id v).const_mul κ
    exact (phase_derivative H s x sol x0 (ha.trans hv.1)).sub line
  have mono : MonotoneOn g (Icc a t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t)
      (fun v hv => (gd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (gd v (interior_subset hv)).hasDerivWithinAt)
    intro v h
    have hv := interior_subset h
    obtain ⟨upper,u,b,_⟩ := stay v hv
    apply sub_nonneg.mpr
    exact vel (x v) (fun i => ⟨(pos v (ha.trans hv.1) i).le,upper i⟩) u b
  have Δ := mono ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have va := stay a ⟨le_rfl,ht⟩
  have vt := stay t ⟨ht,le_rfl⟩
  have lo := (abs_le.mp (bound _ va.1 va.2.2.2)).1
  have hi := (abs_le.mp (bound _ vt.1 vt.2.2.2)).2
  apply (le_div_iff₀ hk).mpr
  dsimp only [g] at Δ
  linarith

#print axioms positive_flight_speed
#print axioms bounded_middle_flight
end
end C1Hosts
