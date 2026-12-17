import Maths.SixSpeciesClassification.MomentEliminationData

/-! A sign propagator for a finite family of faces. An equation only
needs the property that one strictly positive contribution forces a
negative one, and conversely. Contributions need not have equal scales. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
open Maths.Counterexample ResidentCovariance
open ProfileAUVWMixtures (Mask resident)
open ProfileACanonical (RealizesSign)
noncomputable section

abbrev Observation := Mask ⊕ Fin 6
abbrev Lit := Observation × Index × Bool

/-- Identify the two orders of a population covariance. -/
def literal (o : Observation) (j : Index) (neg : Bool) : Lit :=
  match o,j with
  | .inr k,.inl i => if i < k then (.inr i,.inl k,neg) else (o,j,neg)
  | _,_ => (o,j,neg)

def reverse (t : Lit) : Lit := (t.1,t.2.1,!t.2.2)

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} (w : WeightedFaces σ B r)

def measurement (o : Observation) : Index → ℝ :=
  match o with
  | .inl s => Sum.elim (fun j => center w (pop σ B r j) s)
      (fun i => center w (rate σ B r i) s)
  | .inr k => Sum.elim (fun j => cov w (pop σ B r k) (pop σ B r j))
      (fun i => cov w (pop σ B r k) (rate σ B r i))

def val (t : Lit) : ℝ :=
  if t.2.2 then -measurement w t.1 t.2.1 else measurement w t.1 t.2.1

theorem val_lit (o : Observation) (j : Index) (e : Bool) :
    val w (literal o j e) = if e then -measurement w o j else measurement w o j := by
  cases o with
  | inl s => cases j <;> rfl
  | inr k =>
    cases j with
    | inr i => rfl
    | inl i =>
      by_cases h : i < k
      · simp only [val,literal,h,ite_true,measurement,Sum.elim_inl]
        rw [cov_symm w (pop σ B r i) (pop σ B r k)]
      · simp only [val,literal,h,ite_false]

theorem val_reverse (t : Lit) : val w (reverse t) = -val w t := by
  rcases t with ⟨o,j,_ | _⟩ <;> simp [val,reverse]

def Balanced (L : List Lit) : Prop :=
  (∃ t ∈ L, 0 < val w t) ↔ ∃ t ∈ L, val w t < 0

theorem Balanced.negate {L : List Lit} (ok : Balanced w L) :
    Balanced w (L.map reverse) := by
  simp only [Balanced,List.mem_map,exists_exists_and_eq_and,val_reverse,neg_pos,neg_neg_iff_pos]
  exact ok.symm

theorem mul_negative {x : ℝ} (hx : 0 < x) (y : ℝ) : x * y < 0 ↔ y < 0 := by
  rw [← neg_pos,← mul_neg,mul_pos_iff_of_pos_left hx,neg_pos]

private def indices : List Index :=
  (List.finRange 6).map Sum.inl ++ (List.finRange 6).map Sum.inr

def signedRow (a : Row) (o : Observation) : List Lit :=
  (indices.filter fun j => a j != 0).map fun j => literal o j (a j == 2)

/-- Every signed zero sum gives the binary compensation test. -/
theorem signedRow_balanced (a : Row) (o : Observation)
    (law : Holds a (measurement w o)) : Balanced w (signedRow a o) := by
  obtain ⟨x,signs,sum⟩ := law
  have all (j : Index) : j ∈ indices := by cases j <;> simp [indices]
  let f (j : Index) := x j * measurement w o j
  have pair (j : Index) :
      (0 < f j ↔ a j ≠ 0 ∧ 0 < val w (literal o j (a j == 2))) ∧
      (f j < 0 ↔ a j ≠ 0 ∧ val w (literal o j (a j == 2)) < 0) := by
    rw [val_lit]
    have h := signs j
    unfold f
    generalize a j = v at *
    fin_cases v
    · rw [h.1 rfl]
      norm_num
    · have pos := h.2.1 rfl
      norm_num [mul_pos_iff_of_pos_left pos,mul_negative pos]
    · have neg := h.2.2 rfl
      rw [← neg_mul_neg (x j) (measurement w o j),
        mul_pos_iff_of_pos_left (neg_pos.mpr neg),mul_negative (neg_pos.mpr neg)]
      norm_num
  have totals : (∃ j, 0 < f j) ↔ ∃ j, f j < 0 := by
    change ∑ j, f j = 0 at sum
    constructor
    · rintro ⟨j,hj⟩
      by_contra! bad
      exact (Finset.sum_pos' (s := Finset.univ) (fun i _ => bad i)
        ⟨j,Finset.mem_univ _,hj⟩).ne' sum
    · rintro ⟨j,hj⟩
      by_contra! bad
      exact (Finset.sum_neg' (s := Finset.univ) (fun i _ => bad i)
        ⟨j,Finset.mem_univ _,hj⟩).ne sum
  simp only [Balanced,signedRow,List.mem_map,List.mem_filter,all,true_and,bne_iff_ne,
    exists_exists_and_eq_and]
  simpa only [fun j => (pair j).1,fun j => (pair j).2] using totals

/-- The first six entries are the original equations. A bad extra index
selects a direct equation, so no input can cause an unproved law to be used. -/
def lawAt (b : LawBatch) (n : Nat) : Row :=
  if n < 6 then original b.signs (Fin.ofNat 6 n)
  else ((b.codes[n-6]?).map unpack).getD (original b.signs 0)

theorem lawAt_balanced {b : LawBatch} (hb : b ∈ batches)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (o : Observation) (n : Nat) : Balanced w (signedRow (lawAt b n) o) := by
  apply signedRow_balanced
  have direct (i : Fin 6) : Holds (original b.signs i) (measurement w o) := by
    cases o with
    | inl s =>
      exact original_holds (p := b.signs) (B := relabel σ B)
        (u := fun j => center w (pop σ B r j) s)
        (v := fun j => center w (rate σ B r j) s) signed (fun i => center_rate w i s) i
    | inr k =>
      exact original_holds (p := b.signs) (B := relabel σ B)
        (u := fun j => cov w (pop σ B r k) (pop σ B r j))
        (v := fun j => cov w (pop σ B r k) (rate σ B r j)) signed
        (fun i => cov_rate w (pop σ B r k) i) i
  unfold lawAt
  split
  · exact direct _
  cases eq : b.codes[n-6]? with
  | none => exact direct _
  | some code =>
    have mem : code ∈ b.codes := List.mem_of_getElem? eq
    have th := equations_for_faces hb mem signed w
    cases o with
    | inl s => exact th.1 s
    | inr k => exact th.2 k

end
end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
