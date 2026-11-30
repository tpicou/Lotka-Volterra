import Maths.SixSpeciesClassification.ProfileAUVWRealization
import Maths.SixSpeciesClassification.ProfileAInvaders
import Maths.SixSpeciesClassification.PrincipalRestriction

namespace Maths.SixSpeciesClassification.ProfileAUVWPrincipal
open Matrix PrincipalGrowth ProfileAUVWRealization ProfileAUVWExclusion
open PositiveEquilibriumNormalization
noncomputable section

/-- Replace disabled rows by the corresponding rows of the identity. -/
def rows {n : ℕ} (A : Square n) (keep : Fin n → Bool) : Square n :=
  fun i j => if keep i then A i j else if i = j then 1 else 0

theorem principal_of_rows {n : ℕ} (A : Square n)
    (positive : ∀ keep, 0 < (rows A keep).det) : PrincipalPositive n A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · exact positive (fun _ => true)
    · intro i
      apply ih
      intro keep
      let extended := i.insertNth (α := fun _ => Bool) false keep
      have sub : (rows A extended).submatrix i.succAbove i.succAbove =
          rows (A.submatrix i.succAbove i.succAbove) keep := by
        ext j k
        simp [rows, extended, Matrix.submatrix, Fin.succAbove_right_injective.eq_iff]
      have h := positive extended
      rw [Matrix.det_succ_row (rows A extended) i] at h
      have row (j : Fin (n+1)) : rows A extended i j = if i = j then 1 else 0 := by
        simp [rows, extended]
      have sign : (-1:ℝ)^((i:ℕ)+i) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simpa [row, mul_ite, ite_mul, sub, sign] using h

private def keepParameters (p : Parameters) (t : Fin 6 → Bool) : Parameters :=
  let v (i : Fin 6) (x : ℝ) := if t i then x else 0
  ⟨v 0 p.a,v 0 p.b,v 0 p.c,v 1 p.d,v 1 p.e,v 2 p.f,v 2 p.g,v 3 p.h,
    v 3 p.i,v 4 p.j,v 5 p.k,v 5 p.l,v 5 p.w,v 0 p.u,v 1 p.v⟩

private theorem rows_matrix (p : Parameters) (t : Fin 6 → Bool) :
    rows (-matrix p) t = -matrix (keepParameters p t) := by
  ext i j
  by_cases h : t i = true <;> fin_cases i <;> fin_cases j <;>
    simp_all [rows, matrix, keepParameters]

/-- One determinant polynomial suffices after arbitrary row deletions because every
nonconstant coefficient is nonnegative, even when a formerly strict input vanishes. -/
private theorem det_positive (p : Parameters)
    (ha : 0 ≤ p.a) (hb : 0 ≤ p.b) (hc : 0 ≤ p.c) (hd : 0 ≤ p.d)
    (he : 0 ≤ p.e) (hf : 0 ≤ p.f) (hg : 0 ≤ p.g) (hh : 0 ≤ p.h)
    (hi : 0 ≤ p.i) (hj : 0 ≤ p.j) (hk : 0 ≤ p.k) (hl : 0 ≤ p.l)
    (hw : 0 ≤ p.w) (hu : 0 ≤ p.u) (hv : 0 ≤ p.v) : 0 < (-matrix p).det := by
  simp [matrix, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  ring_nf
  positivity

theorem displayed_principal (p : Parameters) (hp : Positive p) :
    PrincipalPositive 6 (-matrix p) := by
  apply principal_of_rows
  intro t
  rw [rows_matrix]
  apply det_positive
  all_goals dsimp [keepParameters]; split
  all_goals rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩; positivity

theorem original_principal {k : Relative} {B : Maths.Counterexample.Interaction}
    (hB : Realizes k B) : PrincipalPositive 6 (-B) := by
  let q : State := fun _ => 1
  have hq (i : Fin 6) : 0 < q i := zero_lt_one
  obtain ⟨hp,rep⟩ := normalized_representation hB q hq
  have h := ProfileAPrincipalMinors.principal_positive_relabel _
    (displayed_principal _ hp) (permutation k).symm
  have eqn : (-matrix (extract (normalizedDisplay k B q))).submatrix
      (permutation k).symm (permutation k).symm = (-interaction B q : Square 6) := by
    funext i j
    change -(matrix _ ((permutation k).symm i) ((permutation k).symm j)) = -interaction B q i j
    rw [rep]
    simp [normalizedDisplay]
  rw [eqn] at h
  have hs := speed_positive B q (diagonal_negative hB) hq
  have scale := ProfileAPrincipalMinors.principal_positive_row_scale _ h _ hs
  have eqs : (fun i j => speed B q i * (-interaction B q) i j) = -B := by
    funext i j
    change speed B q i * (-(B i j * 1 / speed B q i)) = -B i j
    field_simp [(hs i).ne']
  rwa [eqs] at scale

end
end Maths.SixSpeciesClassification.ProfileAUVWPrincipal
