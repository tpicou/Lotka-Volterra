import Maths.SixSpeciesClassification.Hybrid.ADRecords
import Maths.SixSpeciesClassification.Hybrid.Joint60Cover

/-! Each selected record must explain each of its occupied masks. Outside
the seven-row table, we allow a mask only if every absent rate is positive.
Its weighted contribution to each mean is nonnegative. Such masks cannot
carry all the mass, by compensation. No choice of a maximal sublist is made. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.Drop
open Maths.Counterexample CondensedReturns ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open Joint60Support (Species)
open Raw (Point key index)
open Faces (mask Signs)
open Joint60Faces (population)
open Records (rows checkRow)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def safe (pt : Point) (d : Record) : Bool :=
  decide (∀ s : Mask, d.scope.testBit s.val = true →
    s ∈ rows.map (mask pt) ∨
      ∀ i : Fin 6, resident s i = false → d.high.testBit (64*i.val+s.val) = true) &&
    rows.all (checkRow pt d)

variable {pt : Point} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}
  {ds : List Record}

theorem reads (tests : ds.all (safe pt) = true)
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds))
    (s : Mask) (hs : 0 < v.w s) :
    ∃ d, safe pt d = true ∧ d.agrees (positive σ Q r) ∧ d.scope.testBit s.val = true := by
  obtain ⟨d,hd,scope⟩ := (combine_scope ds s).mp (v.inside s hs)
  exact ⟨d,List.all_eq_true.mp tests d hd,Joint60Cover.agrees_of_mem agree hd,scope⟩

theorem outside (tests : ds.all (safe pt) = true)
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds))
    (s : Mask) (hs : 0 < v.w s) (out : ¬ ∃ j, mask pt j = s) (i : Fin 6)
    (hi : resident s i = false) : positive σ Q r s i := by
  obtain ⟨d,ok,sign,z⟩ := reads tests agree v s hs
  unfold safe at ok
  rcases of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 s z with h | h
  · obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    exact (out ⟨j,eq⟩).elim
  · exact (sign s i hi).1 (h i hi)

theorem no_loss (tests : ds.all (safe pt) = true)
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds))
    (s : Mask) (hs : 0 < v.w s) (out : ¬ ∃ j, mask pt j = s) (i : Fin 6) :
    0 ≤ formalRate Q r (FamilyFaceGeometry.cell ((encode σ).symm s)) (σ i) := by
  cases hi : resident s i with
  | true => exact (v.resident_zero s hs i hi).ge
  | false => exact le_of_lt (outside tests agree v s hs out i hi)

theorem retained (tests : ds.all (safe pt) = true)
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds)) :
    ∃ j, 0 < v.w (mask pt j) := by
  obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
    (by rw [v.mass]; exact zero_lt_one)
  by_contra none
  have out (t : Mask) (ht : 0 < v.w t) : ¬ ∃ j, mask pt j = t := by
    rintro ⟨j,rfl⟩
    exact none ⟨j,ht⟩
  have miss : ∃ i, resident s i = false := by
    by_contra all
    apply v.proper s hs
    apply Finset.eq_univ_of_forall
    intro k
    obtain ⟨i,rfl⟩ := σ.surjective k
    exact (mem_display σ s i).mpr (Bool.eq_true_of_not_eq_false (fun f => all ⟨i,f⟩))
  obtain ⟨i,hi⟩ := miss
  obtain ⟨t,ht,loss⟩ := v.compensate s hs i (outside tests agree v s hs (out s hs) i hi)
  exact loss.not_ge (no_loss tests agree v t ht (out t ht) i)

theorem bound (tests : ds.all (safe pt) = true)
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds))
    (i : Fin 6) :
    total (fun j => v.w (mask pt j) *
      formalRate Q r (FamilyFaceGeometry.cell ((encode σ).symm (mask pt j))) (σ i)) ≤ 0 := by
  classical
  let f := fun s : Mask => formalRate Q r (FamilyFaceGeometry.cell ((encode σ).symm s)) (σ i)
  let u := fun s => if ∃ j, mask pt j = s then v.w s else 0
  have nn (s : Mask) : 0 ≤ u s := by
    unfold u
    split
    · exact v.nonneg s
    · exact le_rfl
  have inside (s : Mask) (h : 0 < u s) : ∃ j, mask pt j = s := by
    by_contra bad
    simp [u,bad] at h
  have cut := Faces.restrict_sum (l := pt) nn inside f
  have keep (j : Row) : u (mask pt j) = v.w (mask pt j) := ite_eq_left ⟨j,rfl⟩
  simp only [keep] at cut
  refine cut.symm.trans_le (le_trans ?_ (v.saturated i))
  unfold mixtureRate
  apply Finset.sum_le_sum
  intro s _
  by_cases g : ∃ j, mask pt j = s
  · rw [show u s = v.w s from ite_eq_left g]
  rw [show u s = 0 from ite_eq_right g,zero_mul]
  rcases (v.nonneg s).eq_or_lt with z|h
  · rw [← z,zero_mul]
  exact mul_nonneg h.le (no_loss tests agree v s h g i)

theorem reject (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (tests : ds.all (safe pt) = true)
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds)) : False := by
  apply Table.excludes
  apply Raw.normalized h (w := fun j => v.w (mask pt j))
    (x := fun j => population σ Q r (mask pt j)) (r := r ∘ σ)
  refine ⟨fun j => v.nonneg _,retained tests agree v,?_,?_⟩
  · intro j hj i
    have mark := Faces.marks pt j i
    refine Faces.read v.toWeightedFaces (mask pt j) hj (index pt i) (cell j i) mark ?_
    obtain ⟨d,ok,a,scope⟩ := reads tests agree v _ hj
    unfold safe at ok
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j (by cases j <;> decide)
    unfold checkRow at check
    exact Records.read_flag a _ _ _ mark
      (List.all_eq_true.mp (of_decide_eq_true check scope) i (by cases i <;> decide))
  · intro i
    simpa only [Joint60Faces.growth] using bound tests agree v i

open Lean Elab Command in
run_cmd do
  for decl in #[``reads, ``outside, ``no_loss, ``retained, ``bound, ``reject] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD.Drop
