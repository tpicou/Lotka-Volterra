import Maths.SixSpeciesClassification.CondensedMatch
import Maths.SixSpeciesClassification.CondensedExpand

/-! A strict polynomial comparison with two numerators. A single additional
slot contains a monomial in diagonal entries only, so it remains positive
even when some off-diagonal entries vanish. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
open Match

def slotCode (s : Slot) : Nat := s.foldl (fun n i => 64*n+i) 0

def accepts (S T P : List Poly) (d : Mon) (ss : List Slot) : Bool :=
  d.all (fun i => decide (i < 36 ∧ i % 7 = 0)) &&
  decide (ss.map slotCode).Nodup &&
  checkRows P [[]] (([],d) :: (rows S ++ rows T)) ss

theorem strict {S T P : List Poly} {d : Mon} {ss : List Slot}
    (h : accepts S T P d ss = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ i : Nat, i < 36 → i % 7 = 0 → 0 < x i) :
    value x S + value x T < value x P := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  have positive : 0 < mon x d := by
    have hs : ∀ i ∈ d, 0 < x i := by
      intro i hi
      obtain ⟨small,diag⟩ := of_decide_eq_true (List.all_eq_true.mp h.1.1 i hi)
      exact hd i small diag
    clear h
    induction d with
    | nil => simp [mon]
    | cons i d ih =>
      rw [mon,List.map_cons,List.prod_cons]
      exact mul_pos (hs i List.mem_cons_self) (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)))
  have noDup : ss.Nodup := List.Nodup.of_map slotCode h.1.2
  obtain ⟨used,eq,sub,w⟩ := extract x h.2
  have nd : used.Nodup := List.Nodup.of_map Prod.fst (eq.symm ▸ noDup)
  obtain ⟨a,perm,sl⟩ := nd.subperm sub
  have bound : (used.map (weight x)).sum ≤ ((targets P [[]]).map (weight x)).sum := by
    rw [← (perm.map (weight x)).sum_eq]
    apply (sl.map (weight x)).sum_le_sum
    intro r hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    change 0 ≤ mon x e.2
    generalize e.2 = m
    induction m with
    | nil => simp [mon]
    | cons i m ih =>
      rw [mon,List.map_cons,List.prod_cons]
      exact mul_nonneg (hx i) ih
  rw [← w,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
    sum_rows,sum_rows,sum_targets,show value x [[]] = 0 by simp [value,ev],add_zero] at bound
  exact lt_of_lt_of_le (lt_add_of_pos_left _ positive) bound

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss
