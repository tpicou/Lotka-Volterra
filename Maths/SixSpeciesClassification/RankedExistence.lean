import Maths.SixSpeciesClassification.Triangular

/-! Global forward solutions constructed successively by a logistic integral. -/

open Set Filter Topology MeasureTheory

namespace Maths.SixSpeciesClassification
open Maths.Counterexample
noncomputable section

private theorem forced_logistic {a : ℝ → ℝ} (ha : Continuous a)
    {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ∃ y : ℝ → ℝ, y 0 = u ∧ ∀ t, 0 ≤ t → 0 < y t ∧
      HasDerivAt y (y t * (a t - b*y t)) t := by
  let E (t : ℝ) := Real.exp (∫ s in (0 : ℝ)..t, a s)
  have hE (t : ℝ) : HasDerivAt E (E t * a t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).exp
  have hc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  let D (t : ℝ) := 1 + b*u*(∫ s in (0 : ℝ)..t, E s)
  have hD (t : ℝ) : HasDerivAt D (b*u*E t) t := by
    exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (b*u)).const_add 1
  refine ⟨fun t => u*E t/D t, by simp [E,D], ?_⟩
  intro t ht
  have hpos : 0 < D t := by
    have hi : 0 ≤ ∫ s in (0 : ℝ)..t, E s :=
      intervalIntegral.integral_nonneg ht (fun s _ => (Real.exp_pos _).le)
    dsimp [D]
    positivity
  refine ⟨div_pos (mul_pos hu (Real.exp_pos _)) hpos, ?_⟩
  convert ((hE t).const_mul u).div (hD t) hpos.ne' using 1
  field_simp [hpos.ne']

private def PartialSolution (B : Interaction) (r init : State) (rank : Fin 6 → ℕ)
    (n : ℕ) (x : ℝ → State) : Prop :=
  ∀ i, rank i < n → x 0 i = init i ∧ ∀ t, 0 ≤ t → 0 < x t i ∧
    HasDerivAt (fun s => x s i) (x t i * perCapita B r (x t) i) t

private theorem extend_level {B : Interaction} {r init : State} {rank : Fin 6 → ℕ}
    (hs : RankedSupport B rank) (hn : ∀ i, B i i < 0) (h₀ : ∀ i, 0 < init i)
    {n : ℕ} {x : ℝ → State} (hx : PartialSolution B r init rank n x) :
    ∃ X, PartialSolution B r init rank (n+1) X := by
  let a (i : Fin 6) (t : ℝ) := r i + ∑ j, if rank j < n then B i j * x (max 0 t) j else 0
  have hac (i : Fin 6) : Continuous (a i) := by
    apply Continuous.const_add
    apply continuous_finsetSum
    intro j _
    by_cases hj : rank j < n
    · simp only [ite_eq_left hj]
      have hcont : ContinuousOn (fun t => x t j) (Ici 0) :=
        fun t ht => ((hx j hj).2 t ht).2.continuousAt.continuousWithinAt
      exact (hcont.comp_continuous (continuous_const.max continuous_id)
        (fun t => le_max_left 0 t)).const_mul _
    · simpa only [ite_eq_right hj] using (continuous_const (X := ℝ) (y := (0 : ℝ)))
  choose y hy₀ hy using fun i => forced_logistic (hac i) (neg_pos.mpr (hn i)) (h₀ i)
  let X (t : ℝ) (i : Fin 6) := if rank i < n then x t i else y i t
  have hkeep (i : Fin 6) (hr : rank i < n) (t : ℝ) :
      perCapita B r (X t) i = perCapita B r (x t) i := by
    apply congrArg (r i + ·)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : rank j < n
    · simp [X,hj]
    · have hb : B i j = 0 := by
        by_contra h
        have hji : j ≠ i := fun he => hj (he ▸ hr)
        exact hj ((hs i j hji h).trans hr)
      simp [hb]
  have hnew (i : Fin 6) (hr : rank i = n) (t : ℝ) (ht : 0 ≤ t) :
      perCapita B r (X t) i = a i t + B i i*y i t := by
    have he (j : Fin 6) : B i j*X t j =
        (if rank j < n then B i j*x (max 0 t) j else 0) +
        (if j=i then B i i*y i t else 0) := by
      by_cases hji : j = i
      · subst j
        simp [X,hr]
      by_cases hj : rank j < n
      · simp [X,hj,hji,max_eq_right ht]
      · have hb : B i j = 0 := by
          by_contra h
          exact hj (hr ▸ hs i j hji h)
        simp [hb,hj,hji]
    unfold perCapita
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp [a,add_assoc]
  refine ⟨X, ?_⟩
  intro i hi
  by_cases hr : rank i < n
  · refine ⟨by simpa [X,hr] using (hx i hr).1, ?_⟩
    intro t ht
    obtain ⟨hp,hd⟩ := (hx i hr).2 t ht
    rw [hkeep i hr]
    simpa only [X,ite_eq_left hr] using And.intro hp hd
  · have heq : rank i = n := by omega
    refine ⟨by simpa [X,hr] using hy₀ i, ?_⟩
    intro t ht
    rw [hnew i heq t ht]
    simpa only [X,ite_eq_right hr,neg_mul,sub_neg_eq_add] using hy i t ht

/-- Every strictly positive initial state yields a global positive forward
trajectory. This existence theorem requires only a ranked support and negative
self-interactions, and is independent of equilibrium compatibility. -/
theorem ranked_global_solution {B : Interaction} {rank : Fin 6 → ℕ}
    (hs : RankedSupport B rank) (hn : ∀ i, B i i < 0) (r init : State)
    (h₀ : ∀ i, 0 < init i) :
    ∃ x : ℝ → State, x 0 = init ∧ (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧ Solution B r x := by
  have hlevel (n : ℕ) : ∃ x, PartialSolution B r init rank n x := by
    induction n with
    | zero => exact ⟨fun _ => init, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      exact extend_level hs hn h₀ hx
  obtain ⟨x,hx⟩ := hlevel (Finset.univ.sup rank + 1)
  have hi (i : Fin 6) : rank i < Finset.univ.sup rank + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  exact ⟨x,funext fun i => (hx i (hi i)).1,
    fun t ht i => ((hx i (hi i)).2 t ht).1, fun t ht i => ((hx i (hi i)).2 t ht).2⟩

end
end Maths.SixSpeciesClassification
