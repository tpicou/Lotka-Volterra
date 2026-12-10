import Maths.SixSpeciesClassification.AdmissibleBoundary
import Maths.SixSpeciesClassification.AdmissibleSign

/-! Transfer ordered and common-weight invasion tests from autonomous
blocks with the upstream input frozen at its equilibrium mean. Stages in
one block may consist of one species or several with common weights. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample RelayChain.Obstructions

/-- A group of species is tested at each stage. Stages of a block are
consecutive. A test only uses growth rates of the frozen block. -/
def FrozenBlockTests (B : Interaction) (r z p : State) (stage block : Fin 6 → Fin 6) : Prop :=
  ∀ (k : Fin 6) (S : Finset (Fin 6)) (y : State),
    let inBlock := fun i => block (stage i) = block k
    let growth := perCapita B r (fun j => if inBlock j then y j else z j)
    (∀ i, inBlock i → i ∈ S → 0 < y i ∧ growth i = 0) →
    (∀ i, inBlock i → i ∉ S → y i = 0) →
    (∀ i, inBlock i → stage i < k → i ∈ S) →
    (∃ i, stage i = k ∧ i ∉ S) →
    0 < ∑ i ∈ Finset.univ.filter (fun i => stage i = k), p i * growth i

/-- A topological ordering can be supplied for the strong components.
The test on each component may be an invasion order, one common weight,
or successive groups of weighted invaders. The conclusion concerns every
positive trajectory of the coupled system. -/
theorem admissible_permanent_of_frozen_blocks {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r z p : State) (zeq : ∀ i, perCapita B r z i = 0)
    (hp : ∀ i, 0 ≤ p i) (stage block : Fin 6 → Fin 6) (mono : Monotone block)
    (closed : ∀ i j, block (stage i) < block (stage j) → B i j = 0)
    (tests : FrozenBlockTests B r z p stage block) : Permanent B r := by
  classical
  by_contra bad
  obtain ⟨w,x,nonneg,total,empty,residents,means⟩ := failure_face_weights hn ha r bad
  let growth S := perCapita B r (x S)
  let group k := Finset.univ.filter fun i => stage i = k
  let score k S := ∑ i ∈ group k, p i * growth S i
  have noGain (k) : (∑ S, w S * score k S) ≤ 0 := by
    simp only [score,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro i _
    calc
      (∑ S, w S * (p i * growth S i)) = p i * ∑ S, w S * growth S i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp i) (means i)
  have atStage (k : Fin 6) : ∀ S, 0 < w S → ∀ i, stage i = k → i ∈ S := by
    induction k using WellFoundedLT.induction with
    | ind k prev =>
      have strictly (S) (pos : 0 < w S) (missing : ∃ i, stage i = k ∧ i ∉ S) :
          0 < score k S := by
        let U := Finset.univ.filter fun j => block (stage j) < block k
        have earlier (j) (h : j ∈ U) : stage j < k :=
          lt_of_not_ge (fun opp => ((Finset.mem_filter.mp h).2).not_ge (mono opp))
        have same := initial_resident_agreement hn ha r (x S) z U
          (by
            intro i hi j hj
            apply closed
            have lt := (Finset.mem_filter.mp hi).2
            have le : block k ≤ block (stage j) := le_of_not_gt
              (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
            exact lt.trans_le le)
          (fun i hi => ((residents S pos).1 i (prev _ (earlier i hi) S pos i rfl)).2) zeq
        have rates (i) (inBlock : block (stage i) = block k) :
            perCapita B r (fun j => if block (stage j) = block k then x S j else z j) i =
            growth S i := by
          unfold growth perCapita
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rcases lt_trichotomy (block (stage j)) (block k) with lt | eq | gt
          · simp [lt.ne,same j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)]
          · simp [eq]
          · simp [gt.ne',closed i j (inBlock.trans_lt gt)]
        have test := tests k S (x S)
          (fun i hi mem => ⟨((residents S pos).1 i mem).1,(rates i hi).trans ((residents S pos).1 i mem).2⟩)
          (fun i _ mem => (residents S pos).2 i mem)
          (fun i _ hi => prev _ hi S pos i rfl) missing
        apply lt_of_lt_of_eq test
        apply Finset.sum_congr rfl
        intro i hi
        rw [rates i (congrArg block (Finset.mem_filter.mp hi).2)]
      have lower (S) : 0 ≤ w S * score k S := by
        by_cases pos : 0 < w S
        · by_cases missing : ∃ i, stage i = k ∧ i ∉ S
          · exact (mul_pos pos (strictly S pos missing)).le
          · have zero : score k S = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              have mem : i ∈ S := by
                by_contra h
                exact missing ⟨i,(Finset.mem_filter.mp hi).2,h⟩
              simp [growth,((residents S pos).1 i mem).2]
            simp [zero]
        · simp [le_antisymm (le_of_not_gt pos) (nonneg S)]
      intro S pos i hk
      by_contra missing
      have strict := mul_pos pos (strictly S pos ⟨i,hk,missing⟩)
      exact (noGain k).not_gt (strict.trans_le (Finset.single_le_sum
        (f := fun T => w T * score k T) (fun T _ => lower T) (Finset.mem_univ S)))
  have zero (S) : w S = 0 := by
    by_contra nz
    have pos := lt_of_le_of_ne (nonneg S) (Ne.symm nz)
    have full := Finset.eq_univ_of_forall (fun i => atStage _ S pos i rfl)
    exact nz (full ▸ empty)
  simp only [zero,Finset.sum_const_zero,zero_ne_one] at total

end Maths.SixSpeciesClassification
