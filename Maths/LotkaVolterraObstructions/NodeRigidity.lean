import Maths.LotkaVolterraObstructions.ResidentRigidity
import Maths.LotkaVolterraObstructions.BrokenOrder
import Maths.LotkaVolterraObstructions.Branch

/-! The positive residents at each of the four physical relay nodes miss a
ring vertex. Their actual interaction matrix consequently admits strict
diagonal weights, giving backward rigidity on the node's face. -/
namespace RelayChain.NodeRigidity
open Family Set
open _root_.RelayChain.Positive
open BrokenOrder
noncomputable section

private theorem missing_at_node (m : ℕ) (k : Fin 4) :
    ∃ (v : Species m) (cut : Fin (m+3)), node m k v = 0 ∧ toLoop v = .inl cut := by
  fin_cases k
  · exact ⟨.inl 1,0,by norm_num [node,lift,nodeCore],rfl⟩
  · exact ⟨.inl 1,0,by norm_num [node,lift,nodeCore],rfl⟩
  · exact ⟨.inl 4,⟨m+1,by omega⟩,by norm_num [node,lift,nodeCore],rfl⟩
  · exact ⟨.inl 3,Fin.last (m+2),by norm_num [node,lift,nodeCore],rfl⟩

/-- On the face of its exact residents, every lifted node is backward-rigid. -/
theorem node_rigid (m : ℕ) (k : Fin 4) (absent : Finset (Species m))
    (habs : ∀ i, node m k i = 0 → i ∈ absent) :
    Branch.ResidentRigid (node m k) absent := by
  classical
  intro y ode hbound hz hhalf
  obtain ⟨U,hU⟩ := hbound
  let R := Finset.univ.filter (fun i => 0 < node m k i)
  have mem (i : Species m) : i ∈ R ↔ 0 < node m k i := by simp [R]
  have out (i : Species m) (hi : i ∉ R) : node m k i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hi ((mem i).mpr h))) (node_nonnegative m k i)
  let B : R → R → ℝ := fun i j => interaction i.val j.val
  let r : R → ℝ := fun i => intrinsic m i.val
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
  have restrict (x : State m) (h : ∀ i ∉ R, x i = 0) (i : R) :
      growth B r (fun j => x j.val) i = rate x i.val := by
    rw [rate_matrix]
    unfold growth B r
    congr 1
    rw [R.sum_coe_sort (fun j => (interaction i.val j : ℝ)*x j)]
    exact Finset.sum_subset (Finset.subset_univ R) (fun j _ hj => by rw [h j hj,mul_zero])
  have resident_eq := ResidentRigidity.rigid (B := B) (r := r) (a := fun i : R => node m k i.val)
    (U := fun i => U i.val) (x := fun t i => y t i.val) hd hc cert
    (fun i => (mem i.val).mp i.2) (by
      intro i
      rw [restrict _ out]
      exact (node_rate_zero_iff_resident m k i.val).mpr ((mem i.val).mp i.2))
    (fun t ht i => ⟨hhalf t ht i.val,(hU t ht).2 i.val⟩) (by
      intro t ht i
      rw [restrict _ (fun j hj => hz t ht j (habs _ (out _ hj)))]
      exact hasDerivAt_pi.mp (ode t) i.val)
  funext i
  by_cases hi : i ∈ R
  · exact congrFun resident_eq ⟨i,hi⟩
  · exact (hz 0 le_rfl i (habs _ (out _ hi))).trans (out _ hi).symm

end
end RelayChain.NodeRigidity

#print axioms RelayChain.NodeRigidity.node_rigid
