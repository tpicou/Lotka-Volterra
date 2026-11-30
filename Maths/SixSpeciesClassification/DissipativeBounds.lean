import Maths.SixSpeciesClassification.Triangular
import Maths.SixSpeciesClassification.TerminalTrap

/-! Uniform eventual upper bounds for LV systems with acyclic positive arcs.
Negative off-diagonal interactions need not respect the rank. No equilibrium
or convergence assumption is needed. These are bounds for supplied solutions;
construction of a jointly continuous global semiflow is a separate step. -/
open Set Filter Topology MeasureTheory
namespace Maths.SixSpeciesClassification.DissipativeBounds
open Maths.Counterexample
noncomputable section

def PositiveRanked (B : Interaction) (rank : Fin 6 → ℕ) : Prop :=
  ∀ i j, j ≠ i → 0 < B i j → rank j < rank i

/-- A quadratic logistic inequality gives an explicit eventual upper bound.
The intrinsic upper bound A may have either sign. -/
theorem logistic_upper {y d : ℝ → ℝ} {A b : ℝ} (hb : 0 < b)
    (hd : ∀ᶠ t in atTop, HasDerivAt y (d t) t ∧ d t ≤ y t * (A-b*y t)) :
    ∀ᶠ t in atTop, y t < (A+1)^2/(4*b)+1 := by
  apply linear_upper (a := 1) (k := (A+1)^2/(4*b)) (by norm_num) (by linarith)
  filter_upwards [hd] with t ht
  refine ⟨ht.1, ?_⟩
  have he : 4*b*((A+1)^2/(4*b)) = (A+1)^2 := by
    field_simp
  have hs := sq_nonneg (2*b*y t-(A+1))
  have hq : y t * (A-b*y t) ≤ -(y t-(A+1)^2/(4*b)) := by
    nlinarith
  simpa using ht.2.trans hq

/-- Positivity for the actual original LV equations, with no sign restrictions. -/
theorem solution_positive (B : Interaction) (r : State) (x : ℝ → State)
    (hx : Solution B r x) (hinit : ∀ i, 0 < x 0 i) :
    ∀ t ≥ 0, ∀ i, 0 < x t i := by
  have hcont : ContinuousOn x (Ici 0) := fun t ht =>
    (continuousAt_pi.mpr (fun i => (hx t ht i).continuousAt)).continuousWithinAt
  have hc : Continuous (fun s : ℝ => x (max 0 s)) :=
    hcont.comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left 0 s)
  intro T hT i
  let y := fun s : ℝ => x (max 0 s) i
  let g := fun s : ℝ => perCapita B r (x (max 0 s)) i
  have hy : Continuous y := (continuous_apply i).comp hc
  have hg : Continuous g := by
    dsimp [g, perCapita]
    apply Continuous.const_add
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp hc).const_mul _
  have he := TerminalTrap.coordinate_evolution y g hy hg hT (by
    intro t ht
    have hm : (fun s : ℝ => max 0 s) =ᶠ[𝓝 t] id := by
      filter_upwards [eventually_gt_nhds ht.1] with s hs
      exact max_eq_right hs.le
    have heq : y =ᶠ[𝓝 t] (fun s => x s i) := hm.mono fun s hs => congrArg (fun u => x u i) hs
    have hd := (hx t ht.1.le i).congr_of_eventuallyEq heq
    simpa only [y, g, max_eq_right ht.1.le] using hd)
  have hp : 0 < y T := by
    rw [he]
    exact mul_pos (by simpa [y] using hinit i) (Real.exp_pos _)
  simpa [y, max_eq_right hT] using hp

def inputBound (B : Interaction) (r : State) (M : ℝ) (i : Fin 6) : ℝ :=
  r i + ∑ j ∈ Finset.univ.erase i, max (B i j) 0 * M

theorem growth_le (B : Interaction) (r z : State) (rank : Fin 6 → ℕ)
    (hrank : PositiveRanked B rank) (M : ℝ) (i : Fin 6)
    (hz : ∀ j, 0 ≤ z j) (hu : ∀ j, rank j < rank i → z j ≤ M) :
    perCapita B r z i ≤ inputBound B r M i + B i i*z i := by
  have he : perCapita B r z i =
      (r i + ∑ j ∈ Finset.univ.erase i, B i j*z j) + B i i*z i := by
    unfold perCapita
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [he]
  unfold inputBound
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j hj
  by_cases hp : 0 < B i j
  · rw [max_eq_left hp.le]
    exact mul_le_mul_of_nonneg_left (hu j (hrank i j (Finset.mem_erase.mp hj).1 hp)) hp.le
  · rw [max_eq_right (le_of_not_gt hp), zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (hz j)

/-- Each finite rank layer has a bound independent of the initial state and
the chosen solution. Entry times may depend on both. -/
theorem ranked_layer_bound (B : Interaction) (r : State) (rank : Fin 6 → ℕ)
    (hrank : PositiveRanked B rank) (hdiag : ∀ i, B i i < 0) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ → State, Solution B r x →
      (∀ t ≥ 0, ∀ i, 0 ≤ x t i) →
      ∀ᶠ t in atTop, ∀ i, rank i < n → x t i < M := by
  induction n with
  | zero => exact ⟨1, by norm_num, fun x hx hn => Filter.Eventually.of_forall (by simp)⟩
  | succ n ih =>
    obtain ⟨M,hM,hbound⟩ := ih
    let U := fun i => (inputBound B r M i+1)^2/(4*(-B i i))+1
    let M' := max M (Finset.univ.sup' Finset.univ_nonempty U)
    refine ⟨M', hM.trans_le (le_max_left _ _), ?_⟩
    intro x hx hn
    have old := hbound x hx hn
    have fresh (i : Fin 6) (hi : rank i = n) : ∀ᶠ t in atTop, x t i < U i := by
      apply logistic_upper (neg_pos.mpr (hdiag i))
      filter_upwards [old, eventually_ge_atTop (0:ℝ)] with t ht h0
      refine ⟨hx t h0 i, ?_⟩
      have hg := growth_le B r (x t) rank hrank M i (hn t h0) (by
        intro j hj
        exact (ht j (hi ▸ hj)).le)
      have hm := mul_le_mul_of_nonneg_left hg (hn t h0 i)
      simpa only [sub_neg_eq_add, neg_mul] using hm
    have new : ∀ᶠ t in atTop, ∀ i, rank i = n → x t i < U i :=
      Filter.eventually_all.mpr fun i => by
        by_cases hi : rank i = n
        · exact (fresh i hi).mono fun t ht _ => ht
        · exact Filter.Eventually.of_forall fun _ h => (hi h).elim
    filter_upwards [old, new] with t ht hn'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact (ht i hi).trans_le (le_max_left _ _)
    · exact (hn' i hi).trans_le ((Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _))

/-- Acyclic positive interactions and negative self-interactions give one
uniform eventual upper bound for every initially positive solution. -/
theorem uniform_eventual_upper (B : Interaction) (r : State) (rank : Fin 6 → ℕ)
    (hrank : PositiveRanked B rank) (hdiag : ∀ i, B i i < 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ → State, (∀ i, 0 < x 0 i) → Solution B r x →
      ∀ᶠ t in atTop, ∀ i, 0 < x t i ∧ x t i < M := by
  obtain ⟨M,hM,hbound⟩ := ranked_layer_bound B r rank hrank hdiag
    (Finset.univ.sup rank+1)
  refine ⟨M,hM,?_⟩
  intro x hinit hx
  have hp := solution_positive B r x hx hinit
  filter_upwards [hbound x hx (fun t ht i => (hp t ht i).le),
    eventually_ge_atTop (0:ℝ)] with t ht h0
  intro i
  exact ⟨hp t h0 i, ht i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩

end
end Maths.SixSpeciesClassification.DissipativeBounds
