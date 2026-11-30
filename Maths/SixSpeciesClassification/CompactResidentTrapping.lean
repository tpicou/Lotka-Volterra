import Maths.SixSpeciesClassification.BoundaryRepulsion

/-! A boundary growth multiplier constructs a strictly trapped positive
core for the sampled map. This records the interior-entry property needed
for a resident attractor, beyond eventual persistence alone. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompactResidentTrapping
noncomputable section

theorem exists_trapping_threshold {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → X) (V g : X → ℝ) (hV : Continuous V) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ V x) (hgp : ∀ x, 0 < g x)
    (evolve : ∀ x, V (F x) = g x * V x)
    (boundary : ∀ x, V x = 0 → 1 < g x) :
    ∃ η > (0:ℝ), (∀ x, η ≤ V x → η < V (F x)) ∧
      ∀ x, 0 < V x → ∃ N : ℕ, ∀ n ≥ N, η ≤ V (F^[n] x) := by
  have compactZero : IsCompact {x | V x = 0} :=
    (isClosed_eq hV continuous_const).isCompact
  obtain ⟨a,ha,hbound⟩ := compactZero.exists_forall_le' hg.continuousOn
    (a := (1:ℝ)) (fun x hx => boundary x hx)
  let q := (a+1)/2
  have hq : 1 < q := by dsimp [q]; linarith
  have hqbd : ∀ x, V x = 0 → q < g x := by
    intro x hx
    have := hbound x hx
    dsimp [q]
    linarith
  obtain ⟨d,hd,hnear⟩ := TerminalTrap.compact_sublevel isCompact_univ
    (isOpen_lt continuous_const hg) hV (fun x _ => hn x)
    (fun x _ hx => hqbd x hx)
  obtain ⟨b,hb,hlow⟩ := isCompact_univ.exists_forall_le' hg.continuousOn
    (a := (0:ℝ)) (fun x _ => hgp x)
  let m := min b 1
  have hm : 0 < m := lt_min hb zero_lt_one
  have hm1 : m ≤ 1 := min_le_right _ _
  have loss (x : X) : m * V x ≤ V (F x) := by
    rw [evolve]
    exact mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (hlow x (mem_univ x))) (hn x)
  have expand (x : X) (hx : V x ≤ d) : q * V x ≤ V (F x) := by
    rw [evolve]
    exact mul_le_mul_of_nonneg_right (hnear x (mem_univ x) hx).le (hn x)
  refine ⟨m*d,mul_pos hm hd,?_,fun x hx => ?_⟩
  · intro x hx
    by_cases small : V x ≤ d
    · have positive : 0 < V x := (mul_pos hm hd).trans_le hx
      exact hx.trans_lt ((lt_mul_of_one_lt_left positive hq).trans_le (expand x small))
    · exact (mul_lt_mul_of_pos_left (lt_of_not_ge small) hm).trans_le (loss x)
  · apply BoundaryRepulsion.sequence_persistence (fun n => V (F^[n] x)) hd hq hm hm1
    · simpa using hx
    · intro n
      simpa only [iterate_succ_apply'] using loss (F^[n] x)
    · intro n hs
      simpa only [iterate_succ_apply'] using expand (F^[n] x) hs

end
end Maths.SixSpeciesClassification.CompactResidentTrapping
