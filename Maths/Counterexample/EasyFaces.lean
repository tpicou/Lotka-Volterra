import Maths.Counterexample.Connections
import Maths.Counterexample.GlobalFlow

/-! Forward convergence on the three diagonally stable connecting faces. -/
namespace Maths.Counterexample

open Set Filter Topology
noncomputable section

/-- The positive components of d index the face. -/
def RelintFace (d x : State) : Prop :=
  ∀ i, 0 ≤ x i ∧ (0 < x i ↔ 0 < d i)

/-- The inhibitory edges may be dropped successively to give a compact box
for every nonnegative forward trajectory of the full six-dimensional system. -/
theorem forward_box {x : ℝ → State} (hx : ForwardSolution x)
    (hn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) :
    ∃ U : State, ∀ t, 0 ≤ t → x t ∈ Icc (0 : State) U := by
  have ode (i : Fin 6) (t : ℝ) (ht : 0 ≤ t) := hx t ht i
  obtain ⟨b3,h3⟩ := logistic_upper (y := fun t => x t 2) 3 (ode 2) (by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hn t ht 2)
    change 3-x t 0-x t 2 ≤ 3-x t 2
    linarith [hn t ht 0])
  obtain ⟨b4,h4⟩ := logistic_upper (y := fun t => x t 3) 1 (ode 3) (by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hn t ht 3)
    change 1-x t 3-24*x t 4 ≤ 1-x t 3
    linarith [hn t ht 4])
  obtain ⟨b2,h2⟩ := logistic_upper (y := fun t => x t 1) (3+12*b4) (ode 1) (by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hn t ht 1)
    change 3-2*x t 0-2*x t 1+12*x t 3 ≤ 3+12*b4-x t 1
    linarith [hn t ht 0, hn t ht 1,h4 t ht])
  obtain ⟨b6,h6⟩ := logistic_upper (y := fun t => x t 5) (1+12*b2) (ode 5) (by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hn t ht 5)
    change 1+12*x t 1-x t 5 ≤ 1+12*b2-x t 5
    linarith [h2 t ht])
  obtain ⟨b5,h5⟩ := logistic_upper (y := fun t => x t 4) b6 (ode 4) (by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hn t ht 4)
    change -3-x t 4+x t 5 ≤ b6-x t 4
    linarith [h6 t ht])
  obtain ⟨b1,h1⟩ := logistic_upper (y := fun t => x t 0) (1+b2+2*b3) (ode 0) (by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hn t ht 0)
    change 1-x t 0+x t 1+2*x t 2 ≤ 1+b2+2*b3-x t 0
    linarith [h2 t ht, h3 t ht])
  refine ⟨![b1,b2,b3,b4,b5,b6], fun t ht => ⟨hn t ht, ?_⟩⟩
  intro i
  fin_cases i
  · exact h1 t ht
  · exact h2 t ht
  · exact h3 t ht
  · exact h4 t ht
  · exact h5 t ht
  · exact h6 t ht

private theorem entropy_convergence {x : ℝ → State} (hx : ForwardSolution x) (d z : State)
    (hf : ∀ t, 0 ≤ t → RelintFace d (x t))
    (hd : ∀ i, 0 ≤ d i)
    (hz : ∀ i, 0 ≤ z i ∧ (0 < z i → 0 < d i))
    (hvl : ∀ y, RelintFace d y →
      entropyDrift d y z ≤ -((∑ i, (y-z) i ^ 2)/2000)) :
    Tendsto x atTop (𝓝 z) := by
  obtain ⟨U,hbox⟩ := forward_box hx (fun t ht i => (hf t ht i).1)
  let E := fun t => ∑ i, d i * coordinateEntropy (z i) (x t i)
  let e := fun t => entropyDrift d (x t) z
  have hE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (e t) t := by
    unfold E e entropyDrift
    apply HasDerivAt.fun_sum
    intro i _
    by_cases hi : z i = 0
    · simpa [hi, coordinateEntropy, field, mul_assoc] using (hx t ht i).const_mul (d i)
    · have hpos := (hf t ht i).2.mpr ((hz i).2 (lt_of_le_of_ne (hz i).1 (Ne.symm hi)))
      simpa [mul_assoc] using (coordinateEntropy_derivative (a := z i) (hx t ht i) hpos).const_mul (d i)
  have hEn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ E t := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hd i)
    by_cases hi : z i = 0
    · simpa [hi, coordinateEntropy] using (hf t ht i).1
    · have hpos := lt_of_le_of_ne (hz i).1 (Ne.symm hi)
      exact coordinateEntropy_nonneg hpos ((hf t ht i).2.mpr ((hz i).2 hpos))
  rw [tendsto_pi_nhds]
  intro i
  let D := fun t => (x t i-z i)^2 / 2000
  let slope := fun y : State => (2 * (y i-z i) * field y i) / 2000
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (slope (x t)) t := by
    convert (((hx t ht i).sub_const (z i)).pow 2).div_const 2000 using 1 <;>
      first | rfl | dsimp [slope]; ring
  have hsc : Continuous slope := by
    dsimp [slope]
    exact ((continuous_const.mul ((continuous_apply i).sub continuous_const)).mul
      (continuous_field_component i)).div_const _
  obtain ⟨m,hm⟩ := (isCompact_Icc.image hsc : IsCompact (slope '' Icc 0 U)).bddBelow
  have hlim : Tendsto D atTop (𝓝 0) := by
    apply dissipation_tendsto_zero (M := max 1 (-m))
      (lt_of_lt_of_le zero_lt_one (le_max_left ..)) hE hD hEn (fun t _ => by dsimp [D]; positivity)
    · intro t ht
      have hs := Finset.single_le_sum (s := Finset.univ) (f := fun j => ((x t-z) j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h := hvl (x t) (hf t ht)
      change (x t i - z i)^2 ≤ _ at hs
      dsimp [e,D]
      linarith
    · intro t ht
      have h := hm (Set.mem_image_of_mem slope (hbox t ht))
      linarith [le_max_right (1 : ℝ) (-m)]
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hlim (ε^2/2000) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have h := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ D t by dsimp [D]; positivity)] at h
  change (x t i-z i)^2/2000 < ε^2/2000 at h
  change dist (x t i) (z i) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

private theorem face_zero {d y : State} (hy : RelintFace d y) (i : Fin 6) (hi : d i = 0) :
    y i = 0 := by
  have h : ¬ 0 < y i := fun hp => by simpa [hi] using (hy i).2.mp hp
  exact le_antisymm (le_of_not_gt h) (hy i).1

theorem face1346_converges {x : ℝ → State} (hx : ForwardSolution x)
    (hf : ∀ t, 0 ≤ t → RelintFace weights1346 (x t)) : Tendsto x atTop (𝓝 (cycleNode 1)) := by
  apply entropy_convergence hx weights1346 _ hf
  · intro i; fin_cases i <;> norm_num [weights1346]
  · intro i; fin_cases i <;> norm_num [cycleNode, weights1346]
  · intro y hy
    exact drift_1346 y (face_zero hy 1 rfl) (face_zero hy 4 rfl)

theorem face12346_converges {x : ℝ → State} (hx : ForwardSolution x)
    (hf : ∀ t, 0 ≤ t → RelintFace weights12346 (x t)) : Tendsto x atTop (𝓝 (cycleNode 2)) := by
  apply entropy_convergence hx weights12346 _ hf
  · intro i; fin_cases i <;> norm_num [weights12346]
  · intro i; fin_cases i <;> norm_num [cycleNode, weights12346]
  · intro y hy
    exact drift_12346 y (face_zero hy 4 rfl) (hy 2).1

theorem face12356_converges {x : ℝ → State} (hx : ForwardSolution x)
    (hf : ∀ t, 0 ≤ t → RelintFace weights12356 (x t)) : Tendsto x atTop (𝓝 (cycleNode 0)) := by
  apply entropy_convergence hx weights12356 _ hf
  · intro i; fin_cases i <;> norm_num [weights12356]
  · intro i; fin_cases i <;> norm_num [cycleNode, weights12356]
  · intro y hy
    exact drift_12356 y (face_zero hy 3 rfl) (hy 1).1 (hy 4).1

/-- Initial face membership propagates along any forward solution. -/
theorem relint_preserved {x : ℝ → State} (hx : ForwardSolution x) {d : State}
    (hz : RelintFace d (x 0)) {t : ℝ} (ht : 0 ≤ t) : RelintFace d (x t) := by
  intro i
  have hs := forward_support hx i ht
  refine ⟨?_,hs.2.trans (hz i).2⟩
  rcases (hz i).1.eq_or_lt with h | h
  · exact le_of_eq (hs.1.mpr h.symm).symm
  · exact (hs.2.mpr h).le

private theorem face_solution_from_initial (d z : State) (y : State) (hy : RelintFace d y)
    (hc : ∀ x : ℝ → State, ForwardSolution x → (∀ t, 0 ≤ t → RelintFace d (x t)) →
      Tendsto x atTop (𝓝 z)) :
    ∃ x : ℝ → State, x 0 = y ∧ ForwardSolution x ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨x,h0,hx⟩ := global_forward_solution y (fun i => (hy i).1)
  exact ⟨x,h0,hx,hc x hx (fun _ ht => relint_preserved hx (h0.symm ▸ hy) ht)⟩

theorem face1346_initial_solution (y : State) (hy : RelintFace weights1346 y) :
    ∃ x : ℝ → State, x 0 = y ∧ ForwardSolution x ∧ Tendsto x atTop (𝓝 (cycleNode 1)) :=
  face_solution_from_initial _ _ y hy (fun _ => face1346_converges)

theorem face12346_initial_solution (y : State) (hy : RelintFace weights12346 y) :
    ∃ x : ℝ → State, x 0 = y ∧ ForwardSolution x ∧ Tendsto x atTop (𝓝 (cycleNode 2)) :=
  face_solution_from_initial _ _ y hy (fun _ => face12346_converges)

theorem face12356_initial_solution (y : State) (hy : RelintFace weights12356 y) :
    ∃ x : ℝ → State, x 0 = y ∧ ForwardSolution x ∧ Tendsto x atTop (𝓝 (cycleNode 0)) :=
  face_solution_from_initial _ _ y hy (fun _ => face12356_converges)

end
end Maths.Counterexample
