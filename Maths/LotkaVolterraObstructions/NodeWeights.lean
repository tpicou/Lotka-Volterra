import Maths.LotkaVolterraObstructions.BrokenOrder

/-! Diagonal coercivity of the full interaction quadratic form on vectors
supported on the residents of any one of the four lifted equilibria. -/
namespace RelayChain.NodeWeights
open Family BrokenOrder
open _root_.RelayChain.Positive
noncomputable section

private theorem missing_at_node (m : ℕ) (k : Fin 4) :
    ∃ (v : Species m) (cut : Fin (m+3)), node m k v = 0 ∧ toLoop v = .inl cut := by
  fin_cases k
  · exact ⟨.inl 1,0,by norm_num [node,lift,nodeCore],rfl⟩
  · exact ⟨.inl 1,0,by norm_num [node,lift,nodeCore],rfl⟩
  · exact ⟨.inl 4,⟨m+1,by omega⟩,by norm_num [node,lift,nodeCore],rfl⟩
  · exact ⟨.inl 3,Fin.last (m+2),by norm_num [node,lift,nodeCore],rfl⟩

/-- Extending the diagonal weights by one away from the residents preserves the
coercivity bound whenever the displacement vanishes in absent coordinates. -/
theorem resident_weights (m : ℕ) (k : Fin 4) :
    ∃ (d : Species m → ℝ) (c : ℝ), (∀ i, 0 < d i) ∧ 0 < c ∧
      ∀ v : State m, (∀ i, node m k i = 0 → v i = 0) →
        (∑ i, d i*v i*(∑ j, (interaction i j : ℝ)*v j)) ≤ -c*(∑ i, v i^2) := by
  classical
  let R := Finset.univ.filter (fun i => 0 < node m k i)
  have mem (i : Species m) : i ∈ R ↔ 0 < node m k i := by simp [R]
  have out (i : Species m) (hi : i ∉ R) : node m k i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hi ((mem i).mpr h))) (node_nonnegative m k i)
  let B : R → R → ℝ := fun i j => interaction i.val j.val
  let G : SignedSubgraph m B := {
    embedding := ⟨Subtype.val,Subtype.val_injective⟩
    pos := fun i j _ h => by
      change 0 < (interaction i.val j.val : ℝ) at h
      exact_mod_cast h
    neg := fun i j _ h => by
      change (interaction i.val j.val : ℝ) < 0 at h
      exact_mod_cast h }
  obtain ⟨u,cut,hu,hcut⟩ := missing_at_node m k
  obtain ⟨d,c,hd,hc,cert⟩ := coercive_of_missing G cut (by
    intro i hi
    have eqn : i.val = u := (loopEquiv m).injective (hi.trans hcut.symm)
    exact ((mem i.val).mp i.2).ne' (eqn ▸ hu)) (fun i => by
      change (interaction i.val i.val : ℝ) < 0
      exact_mod_cast negative_diagonal i.val)
  let D (i : Species m) := if hi : i ∈ R then d ⟨i,hi⟩ else 1
  have extend (i : R) : D i.val = d i := by simp [D,i.property]
  refine ⟨D,c,?_,hc,?_⟩
  · intro i
    by_cases h : i ∈ R <;> simp [D,h,hd]
  intro v hv
  have restrict (f : Species m → ℝ) (h : ∀ i ∉ R, f i = 0) :
      (∑ i : R, f i.val) = ∑ i, f i := by
    rw [R.sum_coe_sort f]
    exact Finset.sum_subset (Finset.subset_univ R) (fun i _ hi => h i hi)
  have rows (i : R) : (∑ j, (interaction i.val j : ℝ)*v j) =
      ∑ j : R, B i j * v j.val :=
    (restrict (fun j => (interaction i.val j : ℝ)*v j)
      (fun j hj => by rw [hv _ (out _ hj),mul_zero])).symm
  rw [← restrict (fun i => D i * v i * ∑ j, (interaction i j : ℝ) * v j)
    (fun i hi => by simp [hv _ (out _ hi)])]
  rw [← restrict (fun i => v i^2) (fun i hi => by simp [hv _ (out _ hi)])]
  simpa only [quadratic, extend, rows] using cert (fun i : R => v i.val)

end
end RelayChain.NodeWeights

#print axioms RelayChain.NodeWeights.resident_weights
