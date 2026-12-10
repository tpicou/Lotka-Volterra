import Maths.SixSpeciesClassification.OrderedInvasion
import Maths.SixSpeciesClassification.Classification
import Maths.Counterexample.Permanence

namespace Maths.SixSpeciesClassification
open Finset Filter Topology Maths.Counterexample
noncomputable section

/-- An order for the original realization supplies the paper's full
ecological conclusion, including global existence from every positive start. -/
theorem common_permanence_of_ordered_invasion {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : RelayChain.Obstructions.Admissible (graph B hn)) (r : State) (σ : Equiv.Perm (Fin 6))
    (test : OrderedInvasion B r σ) : Maths.LotkaVolterra.Permanent B r :=
  ⟨(admissible_global_bounds hn ha r).1,
    (permanent_iff_eventual_box B r).mp (admissible_permanent_of_ordered_invasion hn ha r σ test)⟩

/-- When the first nonzero invasion rate in a common species order is
positive in every row of a finite table, a common strictly positive weight
vector exists. This also covers tables of exact rational rates in ℝ. -/
theorem common_weights_of_ordered_rows {ι : Type*} [Fintype ι]
    (g : ι → State) (σ : Equiv.Perm (Fin 6))
    (ordered : ∀ a, ∃ k : Fin 6, (∀ j < k, g a (σ j) = 0) ∧ 0 < g a (σ k)) :
    ∃ p : State, (∀ i, 0 < p i) ∧ ∀ a, 0 < ∑ i, p i * g a i := by
  classical
  have good (a : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ j : Fin 6, t ^ j.val * g a (σ j) := by
    obtain ⟨k,earlier,pk⟩ := ordered a
    let Q := fun t : ℝ => ∑ j : Fin 6, if k ≤ j then t ^ (j.val-k.val) * g a (σ j) else 0
    have cq : Continuous Q := by
      unfold Q
      apply continuous_finsetSum
      intro j _
      by_cases kj : k ≤ j <;> simp only [kj,ite_true,ite_false] <;> fun_prop
    have atZero : Q 0 = g a (σ k) := by
      unfold Q
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ ne
        by_cases kj : k ≤ j
        · have jk : k < j := lt_of_le_of_ne kj (Ne.symm ne)
          have nk : 0 < j.val - k.val := Nat.sub_pos_of_lt jk
          simp [kj,zero_pow nk.ne']
        · simp [kj]
      · simp
    have positive : ∀ᶠ t : ℝ in 𝓝 0, 0 < Q t :=
      cq.continuousAt.tendsto.eventually (Ioi_mem_nhds (by rwa [atZero]))
    filter_upwards [positive.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)] with t qt ht
    have eq : t ^ k.val * Q t = ∑ j : Fin 6, t ^ j.val * g a (σ j) := by
      unfold Q
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases kj : k ≤ j
      · rw [ite_eq_left kj,← mul_assoc,← pow_add,Nat.add_sub_of_le kj]
      · simp [kj,earlier j (lt_of_not_ge kj)]
    exact eq ▸ mul_pos (pow_pos ht _) qt
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hg⟩ := (pos.and (eventually_all.mpr good)).exists
  refine ⟨fun i => t ^ (σ.symm i).val,fun _ => pow_pos ht _,fun a => ?_⟩
  rw [← Equiv.sum_comp σ (fun i => t ^ (σ.symm i).val * g a i)]
  simpa using hg a

/-- Apply the finite-table result to actual proper boundary equilibria of
one realization. Thus exact infeasibility on even a subset of these rows
excludes a global ordered-invasion certificate for that realization. -/
theorem common_weights_for_ordered_equilibria {ι : Type*} [Fintype ι]
    {B : Interaction} {r : State} {σ : Equiv.Perm (Fin 6)} (order : OrderedInvasion B r σ)
    (S : ι → Finset (Fin 6)) (x : ι → State)
    (proper : ∀ a, ∃ i, i ∉ S a)
    (resident : ∀ a i, i ∈ S a → 0 < x a i ∧ perCapita B r (x a) i = 0)
    (zero : ∀ a i, i ∉ S a → x a i = 0) :
    ∃ p : State, (∀ i, 0 < p i) ∧ ∀ a, 0 < ∑ i, p i * perCapita B r (x a) i := by
  classical
  apply common_weights_of_ordered_rows _ σ
  intro a
  let M := Finset.univ.filter (fun j => σ j ∉ S a)
  obtain ⟨i,hi⟩ := proper a
  have nonempty : M.Nonempty := ⟨σ.symm i,by simpa [M] using hi⟩
  let k := M.min' nonempty
  have missing : σ k ∉ S a := (Finset.mem_filter.mp (M.min'_mem nonempty)).2
  have before (j : Fin 6) (hj : j < k) : σ j ∈ S a := by
    by_contra outside
    exact hj.not_ge (M.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩))
  exact ⟨k,fun j hj => (resident a _ (before j hj)).2,
    order (S a) (x a) (resident a) (zero a) k before missing⟩

end
end Maths.SixSpeciesClassification
