import Maths.SixSpeciesClassification.ProfileAUVWPrincipal
import Maths.SixSpeciesClassification.Averaged4eRealization

namespace Maths.SixSpeciesClassification.Averaged4ePrincipal
open Matrix PrincipalGrowth BulkAveraged4e Averaged4eRealization PositiveEquilibriumNormalization
open ProfileAUVWPrincipal (rows principal_of_rows)
noncomputable section
private def keepParameters (p : Parameters) (t : Fin 6 → Bool) : Parameters :=
  let v (i : Fin 6) (x : ℝ) := if t i then x else 0
  ⟨v 0 p.a,v 0 p.b,v 1 p.c,v 2 p.d,v 2 p.e,v 3 p.f,v 3 p.g,v 4 p.h,
    v 4 p.i,v 4 p.j,v 5 p.k,v 5 p.l,v 0 p.u,v 1 p.v,v 5 p.t⟩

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
    (ht : 0 ≤ p.t) (hu : 0 ≤ p.u) (hv : 0 ≤ p.v) : 0 < (-matrix p).det := by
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
  all_goals rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,ht,hu,hv⟩; positivity

theorem original_principal {o : Fin 8} {B : Maths.Counterexample.Interaction} (hB : RealizesWith o B) :
    PrincipalPositive 6 (-B) := by
  let q : State := fun _ => 1
  have hq (i : Fin 6) : 0 < q i := zero_lt_one
  obtain ⟨hp, rep⟩ := normalized_representation hB q hq
  have h := displayed_principal _ hp
  rw [rep] at h
  have hs := speed_positive B q (diagonal_negative hB) hq
  have scale := ProfileAPrincipalMinors.principal_positive_row_scale _ h _ hs
  have eqs : (fun i j => speed B q i * (-interaction B q) i j) = -B := by
    funext i j
    change speed B q i * (-(B i j * 1 / speed B q i)) = -B i j
    field_simp [(hs i).ne']
  rw [← eqs]
  exact scale

end

end Maths.SixSpeciesClassification.Averaged4ePrincipal
