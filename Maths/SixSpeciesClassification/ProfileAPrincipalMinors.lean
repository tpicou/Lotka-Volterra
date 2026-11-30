import Maths.SixSpeciesClassification.ProfileAMatrix
import Maths.SixSpeciesClassification.PrincipalGrowth
import Maths.SixSpeciesClassification.ProfileARealization

/-! Every principal minor of the literal profile A negative interaction
matrix is positive. Generated polynomial identities and all deletion links
are proved by Lean; the generator is not part of the trusted proof. -/
namespace Maths.SixSpeciesClassification.ProfileAPrincipalMinors
open Matrix ProfileAExclusion PrincipalGrowth
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

private def minor1 (p : Parameters) : Square 1 :=
  !![1]

private theorem determinant1 (p : Parameters) : (minor1 p).det = 1 := by
  simp [minor1, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive1 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 1 (minor1 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant1]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    trivial

private def minor2 (p : Parameters) : Square 1 :=
  !![1]

private theorem determinant2 (p : Parameters) : (minor2 p).det = 1 := by
  simp [minor2, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive2 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 1 (minor2 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant2]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    trivial

private def minor4 (p : Parameters) : Square 1 :=
  !![1]

private theorem determinant4 (p : Parameters) : (minor4 p).det = 1 := by
  simp [minor4, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive4 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 1 (minor4 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant4]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    trivial

private def minor8 (p : Parameters) : Square 1 :=
  !![1]

private theorem determinant8 (p : Parameters) : (minor8 p).det = 1 := by
  simp [minor8, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive8 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 1 (minor8 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant8]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    trivial

private def minor16 (p : Parameters) : Square 1 :=
  !![1]

private theorem determinant16 (p : Parameters) : (minor16 p).det = 1 := by
  simp [minor16, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive16 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 1 (minor16 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant16]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    trivial

private def minor32 (p : Parameters) : Square 1 :=
  !![1]

private theorem determinant32 (p : Parameters) : (minor32 p).det = 1 := by
  simp [minor32, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive32 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 1 (minor32 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant32]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    trivial

private def minor3 (p : Parameters) : Square 2 :=
  !![1, (-1 * p.a);
    p.d, 1]

private theorem determinant3 (p : Parameters) : (minor3 p).det = (1 + (p.a * p.d)) := by
  simp [minor3, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive3 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor3 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant3]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor3 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor3 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor2 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor3,minor2,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive2 p hp
    · change PrincipalPositive 1 ((minor3 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor3 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor1 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor3,minor1,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive1 p hp

private def minor5 (p : Parameters) : Square 2 :=
  !![1, 0;
    0, 1]

private theorem determinant5 (p : Parameters) : (minor5 p).det = 1 := by
  simp [minor5, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive5 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor5 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant5]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor5 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor5 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor4 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor5,minor4,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive4 p hp
    · change PrincipalPositive 1 ((minor5 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor5 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor1 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor5,minor1,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive1 p hp

private def minor6 (p : Parameters) : Square 2 :=
  !![1, (-1 * p.e);
    0, 1]

private theorem determinant6 (p : Parameters) : (minor6 p).det = 1 := by
  simp [minor6, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive6 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor6 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant6]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor6 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor6 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor4 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor6,minor4,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive4 p hp
    · change PrincipalPositive 1 ((minor6 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor6 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor2 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor6,minor2,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive2 p hp

private def minor9 (p : Parameters) : Square 2 :=
  !![1, 0;
    0, 1]

private theorem determinant9 (p : Parameters) : (minor9 p).det = 1 := by
  simp [minor9, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive9 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor9 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant9]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor9 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor9 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor8 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor9,minor8,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive8 p hp
    · change PrincipalPositive 1 ((minor9 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor9 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor1 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor9,minor1,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive1 p hp

private def minor10 (p : Parameters) : Square 2 :=
  !![1, 0;
    0, 1]

private theorem determinant10 (p : Parameters) : (minor10 p).det = 1 := by
  simp [minor10, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive10 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor10 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant10]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor10 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor10 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor8 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor10,minor8,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive8 p hp
    · change PrincipalPositive 1 ((minor10 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor10 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor2 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor10,minor2,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive2 p hp

private def minor12 (p : Parameters) : Square 2 :=
  !![1, p.f;
    (-1 * p.h), 1]

private theorem determinant12 (p : Parameters) : (minor12 p).det = (1 + (p.f * p.h)) := by
  simp [minor12, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive12 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor12 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant12]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor12 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor12 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor8 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor12,minor8,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive8 p hp
    · change PrincipalPositive 1 ((minor12 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor12 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor4 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor12,minor4,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive4 p hp

private def minor17 (p : Parameters) : Square 2 :=
  !![1, p.b;
    (-1 * p.j), 1]

private theorem determinant17 (p : Parameters) : (minor17 p).det = (1 + (p.b * p.j)) := by
  simp [minor17, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive17 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor17 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant17]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor17 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor17 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor16 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor17,minor16,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive16 p hp
    · change PrincipalPositive 1 ((minor17 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor17 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor1 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor17,minor1,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive1 p hp

private def minor18 (p : Parameters) : Square 2 :=
  !![1, 0;
    0, 1]

private theorem determinant18 (p : Parameters) : (minor18 p).det = 1 := by
  simp [minor18, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive18 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor18 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant18]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor18 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor18 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor16 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor18,minor16,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive16 p hp
    · change PrincipalPositive 1 ((minor18 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor18 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor2 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor18,minor2,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive2 p hp

private def minor20 (p : Parameters) : Square 2 :=
  !![1, 0;
    0, 1]

private theorem determinant20 (p : Parameters) : (minor20 p).det = 1 := by
  simp [minor20, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive20 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor20 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant20]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor20 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor20 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor16 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor20,minor16,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive16 p hp
    · change PrincipalPositive 1 ((minor20 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor20 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor4 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor20,minor4,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive4 p hp

private def minor24 (p : Parameters) : Square 2 :=
  !![1, (-1 * p.i);
    0, 1]

private theorem determinant24 (p : Parameters) : (minor24 p).det = 1 := by
  simp [minor24, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive24 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor24 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant24]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor24 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor24 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor16 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor24,minor16,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive16 p hp
    · change PrincipalPositive 1 ((minor24 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor24 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor8 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor24,minor8,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive8 p hp

private def minor33 (p : Parameters) : Square 2 :=
  !![1, (-1 * p.c);
    p.k, 1]

private theorem determinant33 (p : Parameters) : (minor33 p).det = (1 + (p.c * p.k)) := by
  simp [minor33, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive33 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor33 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant33]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor33 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor33 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor32 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor33,minor32,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive32 p hp
    · change PrincipalPositive 1 ((minor33 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor33 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor1 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor33,minor1,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive1 p hp

private def minor34 (p : Parameters) : Square 2 :=
  !![1, 0;
    0, 1]

private theorem determinant34 (p : Parameters) : (minor34 p).det = 1 := by
  simp [minor34, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive34 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor34 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant34]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor34 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor34 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor32 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor34,minor32,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive32 p hp
    · change PrincipalPositive 1 ((minor34 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor34 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor2 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor34,minor2,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive2 p hp

private def minor36 (p : Parameters) : Square 2 :=
  !![1, (-1 * p.g);
    0, 1]

private theorem determinant36 (p : Parameters) : (minor36 p).det = 1 := by
  simp [minor36, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive36 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor36 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant36]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor36 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor36 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor32 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor36,minor32,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive32 p hp
    · change PrincipalPositive 1 ((minor36 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor36 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor4 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor36,minor4,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive4 p hp

private def minor40 (p : Parameters) : Square 2 :=
  !![1, 0;
    p.l, 1]

private theorem determinant40 (p : Parameters) : (minor40 p).det = 1 := by
  simp [minor40, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive40 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor40 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant40]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor40 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor40 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor32 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor40,minor32,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive32 p hp
    · change PrincipalPositive 1 ((minor40 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor40 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor8 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor40,minor8,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive8 p hp

private def minor48 (p : Parameters) : Square 2 :=
  !![1, 0;
    0, 1]

private theorem determinant48 (p : Parameters) : (minor48 p).det = 1 := by
  simp [minor48, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive48 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 2 (minor48 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant48]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 1 ((minor48 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove)
      have he : (minor48 p).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove = minor32 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor48,minor32,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive32 p hp
    · change PrincipalPositive 1 ((minor48 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove)
      have he : (minor48 p).submatrix (1 : Fin 2).succAbove (1 : Fin 2).succAbove = minor16 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor48,minor16,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive16 p hp

private def minor7 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.a), 0;
    p.d, 1, (-1 * p.e);
    0, 0, 1]

private theorem determinant7 (p : Parameters) : (minor7 p).det = (1 + (p.a * p.d)) := by
  simp [minor7, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive7 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor7 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant7]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor7 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor7 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor6 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor7,minor6,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive6 p hp
    · change PrincipalPositive 2 ((minor7 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor7 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor5 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor7,minor5,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive5 p hp
    · change PrincipalPositive 2 ((minor7 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor7 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor3 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor7,minor3,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive3 p hp

private def minor11 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.a), 0;
    p.d, 1, 0;
    0, 0, 1]

private theorem determinant11 (p : Parameters) : (minor11 p).det = (1 + (p.a * p.d)) := by
  simp [minor11, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive11 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor11 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant11]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor11 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor11 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor10 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor11,minor10,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive10 p hp
    · change PrincipalPositive 2 ((minor11 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor11 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor9 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor11,minor9,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive9 p hp
    · change PrincipalPositive 2 ((minor11 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor11 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor3 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor11,minor3,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive3 p hp

private def minor13 (p : Parameters) : Square 3 :=
  !![1, 0, 0;
    0, 1, p.f;
    0, (-1 * p.h), 1]

private theorem determinant13 (p : Parameters) : (minor13 p).det = (1 + (p.f * p.h)) := by
  simp [minor13, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive13 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor13 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant13]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor13 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor13 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor12 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor13,minor12,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive12 p hp
    · change PrincipalPositive 2 ((minor13 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor13 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor9 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor13,minor9,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive9 p hp
    · change PrincipalPositive 2 ((minor13 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor13 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor5 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor13,minor5,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive5 p hp

private def minor14 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.e), 0;
    0, 1, p.f;
    0, (-1 * p.h), 1]

private theorem determinant14 (p : Parameters) : (minor14 p).det = (1 + (p.f * p.h)) := by
  simp [minor14, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive14 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor14 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant14]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor14 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor14 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor12 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor14,minor12,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive12 p hp
    · change PrincipalPositive 2 ((minor14 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor14 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor10 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor14,minor10,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive10 p hp
    · change PrincipalPositive 2 ((minor14 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor14 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor6 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor14,minor6,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive6 p hp

private def minor19 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.a), p.b;
    p.d, 1, 0;
    (-1 * p.j), 0, 1]

private theorem determinant19 (p : Parameters) : (minor19 p).det = (1 + (p.a * p.d) + (p.b * p.j)) := by
  simp [minor19, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive19 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor19 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant19]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor19 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor19 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor18 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor19,minor18,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive18 p hp
    · change PrincipalPositive 2 ((minor19 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor19 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor17 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor19,minor17,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive17 p hp
    · change PrincipalPositive 2 ((minor19 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor19 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor3 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor19,minor3,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive3 p hp

private def minor21 (p : Parameters) : Square 3 :=
  !![1, 0, p.b;
    0, 1, 0;
    (-1 * p.j), 0, 1]

private theorem determinant21 (p : Parameters) : (minor21 p).det = (1 + (p.b * p.j)) := by
  simp [minor21, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive21 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor21 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant21]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor21 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor21 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor20 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor21,minor20,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive20 p hp
    · change PrincipalPositive 2 ((minor21 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor21 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor17 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor21,minor17,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive17 p hp
    · change PrincipalPositive 2 ((minor21 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor21 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor5 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor21,minor5,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive5 p hp

private def minor22 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.e), 0;
    0, 1, 0;
    0, 0, 1]

private theorem determinant22 (p : Parameters) : (minor22 p).det = 1 := by
  simp [minor22, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive22 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor22 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant22]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor22 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor22 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor20 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor22,minor20,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive20 p hp
    · change PrincipalPositive 2 ((minor22 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor22 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor18 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor22,minor18,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive18 p hp
    · change PrincipalPositive 2 ((minor22 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor22 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor6 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor22,minor6,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive6 p hp

private def minor25 (p : Parameters) : Square 3 :=
  !![1, 0, p.b;
    0, 1, (-1 * p.i);
    (-1 * p.j), 0, 1]

private theorem determinant25 (p : Parameters) : (minor25 p).det = (1 + (p.b * p.j)) := by
  simp [minor25, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive25 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor25 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant25]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor25 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor25 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor24 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor25,minor24,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive24 p hp
    · change PrincipalPositive 2 ((minor25 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor25 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor17 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor25,minor17,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive17 p hp
    · change PrincipalPositive 2 ((minor25 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor25 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor9 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor25,minor9,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive9 p hp

private def minor26 (p : Parameters) : Square 3 :=
  !![1, 0, 0;
    0, 1, (-1 * p.i);
    0, 0, 1]

private theorem determinant26 (p : Parameters) : (minor26 p).det = 1 := by
  simp [minor26, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive26 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor26 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant26]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor26 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor26 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor24 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor26,minor24,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive24 p hp
    · change PrincipalPositive 2 ((minor26 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor26 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor18 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor26,minor18,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive18 p hp
    · change PrincipalPositive 2 ((minor26 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor26 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor10 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor26,minor10,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive10 p hp

private def minor28 (p : Parameters) : Square 3 :=
  !![1, p.f, 0;
    (-1 * p.h), 1, (-1 * p.i);
    0, 0, 1]

private theorem determinant28 (p : Parameters) : (minor28 p).det = (1 + (p.f * p.h)) := by
  simp [minor28, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive28 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor28 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant28]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor28 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor28 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor24 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor28,minor24,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive24 p hp
    · change PrincipalPositive 2 ((minor28 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor28 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor20 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor28,minor20,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive20 p hp
    · change PrincipalPositive 2 ((minor28 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor28 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor12 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor28,minor12,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive12 p hp

private def minor35 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.a), (-1 * p.c);
    p.d, 1, 0;
    p.k, 0, 1]

private theorem determinant35 (p : Parameters) : (minor35 p).det = (1 + (p.a * p.d) + (p.c * p.k)) := by
  simp [minor35, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive35 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor35 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant35]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor35 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor35 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor34 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor35,minor34,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive34 p hp
    · change PrincipalPositive 2 ((minor35 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor35 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor33 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor35,minor33,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive33 p hp
    · change PrincipalPositive 2 ((minor35 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor35 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor3 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor35,minor3,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive3 p hp

private def minor37 (p : Parameters) : Square 3 :=
  !![1, 0, (-1 * p.c);
    0, 1, (-1 * p.g);
    p.k, 0, 1]

private theorem determinant37 (p : Parameters) : (minor37 p).det = (1 + (p.c * p.k)) := by
  simp [minor37, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive37 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor37 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant37]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor37 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor37 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor36 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor37,minor36,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive36 p hp
    · change PrincipalPositive 2 ((minor37 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor37 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor33 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor37,minor33,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive33 p hp
    · change PrincipalPositive 2 ((minor37 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor37 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor5 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor37,minor5,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive5 p hp

private def minor38 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.e), 0;
    0, 1, (-1 * p.g);
    0, 0, 1]

private theorem determinant38 (p : Parameters) : (minor38 p).det = 1 := by
  simp [minor38, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive38 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor38 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant38]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor38 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor38 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor36 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor38,minor36,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive36 p hp
    · change PrincipalPositive 2 ((minor38 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor38 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor34 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor38,minor34,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive34 p hp
    · change PrincipalPositive 2 ((minor38 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor38 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor6 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor38,minor6,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive6 p hp

private def minor41 (p : Parameters) : Square 3 :=
  !![1, 0, (-1 * p.c);
    0, 1, 0;
    p.k, p.l, 1]

private theorem determinant41 (p : Parameters) : (minor41 p).det = (1 + (p.c * p.k)) := by
  simp [minor41, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive41 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor41 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant41]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor41 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor41 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor40 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor41,minor40,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive40 p hp
    · change PrincipalPositive 2 ((minor41 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor41 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor33 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor41,minor33,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive33 p hp
    · change PrincipalPositive 2 ((minor41 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor41 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor9 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor41,minor9,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive9 p hp

private def minor42 (p : Parameters) : Square 3 :=
  !![1, 0, 0;
    0, 1, 0;
    0, p.l, 1]

private theorem determinant42 (p : Parameters) : (minor42 p).det = 1 := by
  simp [minor42, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive42 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor42 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant42]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor42 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor42 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor40 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor42,minor40,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive40 p hp
    · change PrincipalPositive 2 ((minor42 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor42 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor34 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor42,minor34,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive34 p hp
    · change PrincipalPositive 2 ((minor42 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor42 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor10 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor42,minor10,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive10 p hp

private def minor44 (p : Parameters) : Square 3 :=
  !![1, p.f, (-1 * p.g);
    (-1 * p.h), 1, 0;
    0, p.l, 1]

private theorem determinant44 (p : Parameters) : (minor44 p).det = (1 + (p.f * p.h) + (p.g * p.h * p.l)) := by
  simp [minor44, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive44 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor44 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant44]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor44 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor44 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor40 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor44,minor40,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive40 p hp
    · change PrincipalPositive 2 ((minor44 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor44 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor36 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor44,minor36,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive36 p hp
    · change PrincipalPositive 2 ((minor44 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor44 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor12 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor44,minor12,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive12 p hp

private def minor49 (p : Parameters) : Square 3 :=
  !![1, p.b, (-1 * p.c);
    (-1 * p.j), 1, 0;
    p.k, 0, 1]

private theorem determinant49 (p : Parameters) : (minor49 p).det = (1 + (p.b * p.j) + (p.c * p.k)) := by
  simp [minor49, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive49 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor49 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant49]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor49 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor49 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor48 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor49,minor48,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive48 p hp
    · change PrincipalPositive 2 ((minor49 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor49 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor33 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor49,minor33,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive33 p hp
    · change PrincipalPositive 2 ((minor49 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor49 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor17 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor49,minor17,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive17 p hp

private def minor50 (p : Parameters) : Square 3 :=
  !![1, 0, 0;
    0, 1, 0;
    0, 0, 1]

private theorem determinant50 (p : Parameters) : (minor50 p).det = 1 := by
  simp [minor50, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive50 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor50 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant50]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor50 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor50 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor48 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor50,minor48,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive48 p hp
    · change PrincipalPositive 2 ((minor50 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor50 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor34 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor50,minor34,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive34 p hp
    · change PrincipalPositive 2 ((minor50 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor50 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor18 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor50,minor18,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive18 p hp

private def minor52 (p : Parameters) : Square 3 :=
  !![1, 0, (-1 * p.g);
    0, 1, 0;
    0, 0, 1]

private theorem determinant52 (p : Parameters) : (minor52 p).det = 1 := by
  simp [minor52, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive52 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor52 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant52]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor52 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor52 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor48 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor52,minor48,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive48 p hp
    · change PrincipalPositive 2 ((minor52 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor52 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor36 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor52,minor36,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive36 p hp
    · change PrincipalPositive 2 ((minor52 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor52 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor20 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor52,minor20,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive20 p hp

private def minor56 (p : Parameters) : Square 3 :=
  !![1, (-1 * p.i), 0;
    0, 1, 0;
    p.l, 0, 1]

private theorem determinant56 (p : Parameters) : (minor56 p).det = 1 := by
  simp [minor56, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive56 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 3 (minor56 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant56]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 2 ((minor56 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove)
      have he : (minor56 p).submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove = minor48 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor56,minor48,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive48 p hp
    · change PrincipalPositive 2 ((minor56 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove)
      have he : (minor56 p).submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove = minor40 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor56,minor40,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive40 p hp
    · change PrincipalPositive 2 ((minor56 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove)
      have he : (minor56 p).submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove = minor24 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor56,minor24,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive24 p hp

private def minor15 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.a), 0, 0;
    p.d, 1, (-1 * p.e), 0;
    0, 0, 1, p.f;
    0, 0, (-1 * p.h), 1]

private theorem determinant15 (p : Parameters) : (minor15 p).det = (1 + (p.a * p.d) + (p.f * p.h) + (p.a * p.d * p.f * p.h)) := by
  simp [minor15, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive15 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor15 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant15]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor15 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor15 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor14 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor15,minor14,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive14 p hp
    · change PrincipalPositive 3 ((minor15 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor15 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor13 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor15,minor13,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive13 p hp
    · change PrincipalPositive 3 ((minor15 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor15 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor11 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor15,minor11,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive11 p hp
    · change PrincipalPositive 3 ((minor15 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor15 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor7 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor15,minor7,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive7 p hp

private def minor23 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.a), 0, p.b;
    p.d, 1, (-1 * p.e), 0;
    0, 0, 1, 0;
    (-1 * p.j), 0, 0, 1]

private theorem determinant23 (p : Parameters) : (minor23 p).det = (1 + (p.a * p.d) + (p.b * p.j)) := by
  simp [minor23, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive23 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor23 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant23]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor23 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor23 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor22 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor23,minor22,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive22 p hp
    · change PrincipalPositive 3 ((minor23 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor23 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor21 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor23,minor21,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive21 p hp
    · change PrincipalPositive 3 ((minor23 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor23 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor19 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor23,minor19,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive19 p hp
    · change PrincipalPositive 3 ((minor23 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor23 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor7 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor23,minor7,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive7 p hp

private def minor27 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.a), 0, p.b;
    p.d, 1, 0, 0;
    0, 0, 1, (-1 * p.i);
    (-1 * p.j), 0, 0, 1]

private theorem determinant27 (p : Parameters) : (minor27 p).det = (1 + (p.a * p.d) + (p.b * p.j)) := by
  simp [minor27, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive27 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor27 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant27]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor27 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor27 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor26 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor27,minor26,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive26 p hp
    · change PrincipalPositive 3 ((minor27 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor27 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor25 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor27,minor25,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive25 p hp
    · change PrincipalPositive 3 ((minor27 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor27 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor19 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor27,minor19,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive19 p hp
    · change PrincipalPositive 3 ((minor27 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor27 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor11 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor27,minor11,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive11 p hp

private def minor29 (p : Parameters) : Square 4 :=
  !![1, 0, 0, p.b;
    0, 1, p.f, 0;
    0, (-1 * p.h), 1, (-1 * p.i);
    (-1 * p.j), 0, 0, 1]

private theorem determinant29 (p : Parameters) : (minor29 p).det = (1 + (p.b * p.j) + (p.f * p.h) + (p.b * p.f * p.h * p.j)) := by
  simp [minor29, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive29 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor29 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant29]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor29 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor29 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor28 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor29,minor28,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive28 p hp
    · change PrincipalPositive 3 ((minor29 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor29 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor25 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor29,minor25,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive25 p hp
    · change PrincipalPositive 3 ((minor29 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor29 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor21 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor29,minor21,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive21 p hp
    · change PrincipalPositive 3 ((minor29 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor29 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor13 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor29,minor13,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive13 p hp

private def minor30 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.e), 0, 0;
    0, 1, p.f, 0;
    0, (-1 * p.h), 1, (-1 * p.i);
    0, 0, 0, 1]

private theorem determinant30 (p : Parameters) : (minor30 p).det = (1 + (p.f * p.h)) := by
  simp [minor30, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive30 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor30 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant30]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor30 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor30 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor28 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor30,minor28,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive28 p hp
    · change PrincipalPositive 3 ((minor30 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor30 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor26 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor30,minor26,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive26 p hp
    · change PrincipalPositive 3 ((minor30 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor30 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor22 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor30,minor22,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive22 p hp
    · change PrincipalPositive 3 ((minor30 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor30 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor14 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor30,minor14,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive14 p hp

private def minor39 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.a), 0, (-1 * p.c);
    p.d, 1, (-1 * p.e), 0;
    0, 0, 1, (-1 * p.g);
    p.k, 0, 0, 1]

private theorem determinant39 (p : Parameters) : (minor39 p).det = (1 + (p.a * p.d) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) := by
  simp [minor39, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive39 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor39 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant39]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor39 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor39 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor38 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor39,minor38,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive38 p hp
    · change PrincipalPositive 3 ((minor39 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor39 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor37 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor39,minor37,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive37 p hp
    · change PrincipalPositive 3 ((minor39 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor39 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor35 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor39,minor35,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive35 p hp
    · change PrincipalPositive 3 ((minor39 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor39 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor7 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor39,minor7,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive7 p hp

private def minor43 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.a), 0, (-1 * p.c);
    p.d, 1, 0, 0;
    0, 0, 1, 0;
    p.k, 0, p.l, 1]

private theorem determinant43 (p : Parameters) : (minor43 p).det = (1 + (p.a * p.d) + (p.c * p.k)) := by
  simp [minor43, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive43 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor43 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant43]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor43 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor43 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor42 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor43,minor42,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive42 p hp
    · change PrincipalPositive 3 ((minor43 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor43 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor41 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor43,minor41,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive41 p hp
    · change PrincipalPositive 3 ((minor43 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor43 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor35 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor43,minor35,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive35 p hp
    · change PrincipalPositive 3 ((minor43 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor43 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor11 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor43,minor11,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive11 p hp

private def minor45 (p : Parameters) : Square 4 :=
  !![1, 0, 0, (-1 * p.c);
    0, 1, p.f, (-1 * p.g);
    0, (-1 * p.h), 1, 0;
    p.k, 0, p.l, 1]

private theorem determinant45 (p : Parameters) : (minor45 p).det = (1 + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.c * p.f * p.h * p.k)) := by
  simp [minor45, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive45 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor45 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant45]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor45 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor45 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor44 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor45,minor44,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive44 p hp
    · change PrincipalPositive 3 ((minor45 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor45 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor41 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor45,minor41,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive41 p hp
    · change PrincipalPositive 3 ((minor45 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor45 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor37 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor45,minor37,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive37 p hp
    · change PrincipalPositive 3 ((minor45 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor45 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor13 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor45,minor13,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive13 p hp

private def minor46 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.e), 0, 0;
    0, 1, p.f, (-1 * p.g);
    0, (-1 * p.h), 1, 0;
    0, 0, p.l, 1]

private theorem determinant46 (p : Parameters) : (minor46 p).det = (1 + (p.f * p.h) + (p.g * p.h * p.l)) := by
  simp [minor46, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive46 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor46 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant46]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor46 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor46 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor44 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor46,minor44,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive44 p hp
    · change PrincipalPositive 3 ((minor46 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor46 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor42 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor46,minor42,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive42 p hp
    · change PrincipalPositive 3 ((minor46 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor46 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor38 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor46,minor38,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive38 p hp
    · change PrincipalPositive 3 ((minor46 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor46 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor14 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor46,minor14,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive14 p hp

private def minor51 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.a), p.b, (-1 * p.c);
    p.d, 1, 0, 0;
    (-1 * p.j), 0, 1, 0;
    p.k, 0, 0, 1]

private theorem determinant51 (p : Parameters) : (minor51 p).det = (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k)) := by
  simp [minor51, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive51 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor51 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant51]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor51 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor51 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor50 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor51,minor50,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive50 p hp
    · change PrincipalPositive 3 ((minor51 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor51 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor49 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor51,minor49,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive49 p hp
    · change PrincipalPositive 3 ((minor51 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor51 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor35 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor51,minor35,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive35 p hp
    · change PrincipalPositive 3 ((minor51 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor51 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor19 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor51,minor19,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive19 p hp

private def minor53 (p : Parameters) : Square 4 :=
  !![1, 0, p.b, (-1 * p.c);
    0, 1, 0, (-1 * p.g);
    (-1 * p.j), 0, 1, 0;
    p.k, 0, 0, 1]

private theorem determinant53 (p : Parameters) : (minor53 p).det = (1 + (p.b * p.j) + (p.c * p.k)) := by
  simp [minor53, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive53 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor53 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant53]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor53 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor53 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor52 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor53,minor52,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive52 p hp
    · change PrincipalPositive 3 ((minor53 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor53 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor49 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor53,minor49,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive49 p hp
    · change PrincipalPositive 3 ((minor53 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor53 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor37 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor53,minor37,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive37 p hp
    · change PrincipalPositive 3 ((minor53 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor53 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor21 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor53,minor21,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive21 p hp

private def minor54 (p : Parameters) : Square 4 :=
  !![1, (-1 * p.e), 0, 0;
    0, 1, 0, (-1 * p.g);
    0, 0, 1, 0;
    0, 0, 0, 1]

private theorem determinant54 (p : Parameters) : (minor54 p).det = 1 := by
  simp [minor54, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive54 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor54 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant54]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor54 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor54 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor52 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor54,minor52,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive52 p hp
    · change PrincipalPositive 3 ((minor54 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor54 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor50 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor54,minor50,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive50 p hp
    · change PrincipalPositive 3 ((minor54 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor54 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor38 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor54,minor38,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive38 p hp
    · change PrincipalPositive 3 ((minor54 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor54 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor22 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor54,minor22,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive22 p hp

private def minor57 (p : Parameters) : Square 4 :=
  !![1, 0, p.b, (-1 * p.c);
    0, 1, (-1 * p.i), 0;
    (-1 * p.j), 0, 1, 0;
    p.k, p.l, 0, 1]

private theorem determinant57 (p : Parameters) : (minor57 p).det = (1 + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) := by
  simp [minor57, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive57 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor57 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant57]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor57 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor57 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor56 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor57,minor56,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive56 p hp
    · change PrincipalPositive 3 ((minor57 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor57 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor49 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor57,minor49,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive49 p hp
    · change PrincipalPositive 3 ((minor57 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor57 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor41 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor57,minor41,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive41 p hp
    · change PrincipalPositive 3 ((minor57 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor57 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor25 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor57,minor25,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive25 p hp

private def minor58 (p : Parameters) : Square 4 :=
  !![1, 0, 0, 0;
    0, 1, (-1 * p.i), 0;
    0, 0, 1, 0;
    0, p.l, 0, 1]

private theorem determinant58 (p : Parameters) : (minor58 p).det = 1 := by
  simp [minor58, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive58 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor58 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant58]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor58 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor58 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor56 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor58,minor56,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive56 p hp
    · change PrincipalPositive 3 ((minor58 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor58 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor50 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor58,minor50,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive50 p hp
    · change PrincipalPositive 3 ((minor58 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor58 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor42 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor58,minor42,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive42 p hp
    · change PrincipalPositive 3 ((minor58 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor58 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor26 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor58,minor26,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive26 p hp

private def minor60 (p : Parameters) : Square 4 :=
  !![1, p.f, 0, (-1 * p.g);
    (-1 * p.h), 1, (-1 * p.i), 0;
    0, 0, 1, 0;
    0, p.l, 0, 1]

private theorem determinant60 (p : Parameters) : (minor60 p).det = (1 + (p.f * p.h) + (p.g * p.h * p.l)) := by
  simp [minor60, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive60 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 4 (minor60 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant60]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 3 ((minor60 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove)
      have he : (minor60 p).submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove = minor56 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor60,minor56,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive56 p hp
    · change PrincipalPositive 3 ((minor60 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove)
      have he : (minor60 p).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = minor52 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor60,minor52,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive52 p hp
    · change PrincipalPositive 3 ((minor60 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove)
      have he : (minor60 p).submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = minor44 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor60,minor44,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive44 p hp
    · change PrincipalPositive 3 ((minor60 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)
      have he : (minor60 p).submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = minor28 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor60,minor28,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive28 p hp

private def minor31 (p : Parameters) : Square 5 :=
  !![1, (-1 * p.a), 0, 0, p.b;
    p.d, 1, (-1 * p.e), 0, 0;
    0, 0, 1, p.f, 0;
    0, 0, (-1 * p.h), 1, (-1 * p.i);
    (-1 * p.j), 0, 0, 0, 1]

private theorem determinant31 (p : Parameters) : (minor31 p).det = (1 + (p.a * p.d) + (p.b * p.j) + (p.f * p.h) + (p.a * p.d * p.f * p.h) + (p.b * p.f * p.h * p.j) + (p.a * p.e * p.f * p.i * p.j)) := by
  simp [minor31, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive31 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 5 (minor31 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant31]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 4 ((minor31 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove)
      have he : (minor31 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove = minor30 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor31,minor30,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive30 p hp
    · change PrincipalPositive 4 ((minor31 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove)
      have he : (minor31 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = minor29 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor31,minor29,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive29 p hp
    · change PrincipalPositive 4 ((minor31 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove)
      have he : (minor31 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove = minor27 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor31,minor27,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive27 p hp
    · change PrincipalPositive 4 ((minor31 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove)
      have he : (minor31 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove = minor23 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor31,minor23,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive23 p hp
    · change PrincipalPositive 4 ((minor31 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)
      have he : (minor31 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove = minor15 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor31,minor15,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive15 p hp

private def minor47 (p : Parameters) : Square 5 :=
  !![1, (-1 * p.a), 0, 0, (-1 * p.c);
    p.d, 1, (-1 * p.e), 0, 0;
    0, 0, 1, p.f, (-1 * p.g);
    0, 0, (-1 * p.h), 1, 0;
    p.k, 0, 0, p.l, 1]

private theorem determinant47 (p : Parameters) : (minor47 p).det = (1 + (p.a * p.d) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.c * p.f * p.h * p.k) + (p.a * p.d * p.g * p.h * p.l)) := by
  simp [minor47, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive47 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 5 (minor47 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant47]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 4 ((minor47 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove)
      have he : (minor47 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove = minor46 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor47,minor46,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive46 p hp
    · change PrincipalPositive 4 ((minor47 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove)
      have he : (minor47 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = minor45 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor47,minor45,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive45 p hp
    · change PrincipalPositive 4 ((minor47 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove)
      have he : (minor47 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove = minor43 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor47,minor43,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive43 p hp
    · change PrincipalPositive 4 ((minor47 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove)
      have he : (minor47 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove = minor39 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor47,minor39,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive39 p hp
    · change PrincipalPositive 4 ((minor47 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)
      have he : (minor47 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove = minor15 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor47,minor15,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive15 p hp

private def minor55 (p : Parameters) : Square 5 :=
  !![1, (-1 * p.a), 0, p.b, (-1 * p.c);
    p.d, 1, (-1 * p.e), 0, 0;
    0, 0, 1, 0, (-1 * p.g);
    (-1 * p.j), 0, 0, 1, 0;
    p.k, 0, 0, 0, 1]

private theorem determinant55 (p : Parameters) : (minor55 p).det = (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.a * p.e * p.g * p.k)) := by
  simp [minor55, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive55 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 5 (minor55 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant55]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 4 ((minor55 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove)
      have he : (minor55 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove = minor54 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor55,minor54,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive54 p hp
    · change PrincipalPositive 4 ((minor55 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove)
      have he : (minor55 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = minor53 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor55,minor53,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive53 p hp
    · change PrincipalPositive 4 ((minor55 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove)
      have he : (minor55 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove = minor51 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor55,minor51,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive51 p hp
    · change PrincipalPositive 4 ((minor55 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove)
      have he : (minor55 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove = minor39 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor55,minor39,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive39 p hp
    · change PrincipalPositive 4 ((minor55 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)
      have he : (minor55 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove = minor23 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor55,minor23,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive23 p hp

private def minor59 (p : Parameters) : Square 5 :=
  !![1, (-1 * p.a), 0, p.b, (-1 * p.c);
    p.d, 1, 0, 0, 0;
    0, 0, 1, (-1 * p.i), 0;
    (-1 * p.j), 0, 0, 1, 0;
    p.k, 0, p.l, 0, 1]

private theorem determinant59 (p : Parameters) : (minor59 p).det = (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.c * p.i * p.j * p.l)) := by
  simp [minor59, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive59 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 5 (minor59 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant59]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 4 ((minor59 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove)
      have he : (minor59 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove = minor58 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor59,minor58,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive58 p hp
    · change PrincipalPositive 4 ((minor59 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove)
      have he : (minor59 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = minor57 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor59,minor57,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive57 p hp
    · change PrincipalPositive 4 ((minor59 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove)
      have he : (minor59 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove = minor51 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor59,minor51,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive51 p hp
    · change PrincipalPositive 4 ((minor59 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove)
      have he : (minor59 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove = minor43 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor59,minor43,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive43 p hp
    · change PrincipalPositive 4 ((minor59 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)
      have he : (minor59 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove = minor27 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor59,minor27,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive27 p hp

private def minor61 (p : Parameters) : Square 5 :=
  !![1, 0, 0, p.b, (-1 * p.c);
    0, 1, p.f, 0, (-1 * p.g);
    0, (-1 * p.h), 1, (-1 * p.i), 0;
    (-1 * p.j), 0, 0, 1, 0;
    p.k, 0, p.l, 0, 1]

private theorem determinant61 (p : Parameters) : (minor61 p).det = (1 + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.b * p.g * p.h * p.j * p.l)) := by
  simp [minor61, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive61 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 5 (minor61 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant61]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 4 ((minor61 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove)
      have he : (minor61 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove = minor60 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor61,minor60,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive60 p hp
    · change PrincipalPositive 4 ((minor61 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove)
      have he : (minor61 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = minor57 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor61,minor57,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive57 p hp
    · change PrincipalPositive 4 ((minor61 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove)
      have he : (minor61 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove = minor53 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor61,minor53,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive53 p hp
    · change PrincipalPositive 4 ((minor61 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove)
      have he : (minor61 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove = minor45 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor61,minor45,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive45 p hp
    · change PrincipalPositive 4 ((minor61 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)
      have he : (minor61 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove = minor29 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor61,minor29,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive29 p hp

private def minor62 (p : Parameters) : Square 5 :=
  !![1, (-1 * p.e), 0, 0, 0;
    0, 1, p.f, 0, (-1 * p.g);
    0, (-1 * p.h), 1, (-1 * p.i), 0;
    0, 0, 0, 1, 0;
    0, 0, p.l, 0, 1]

private theorem determinant62 (p : Parameters) : (minor62 p).det = (1 + (p.f * p.h) + (p.g * p.h * p.l)) := by
  simp [minor62, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive62 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 5 (minor62 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant62]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 4 ((minor62 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove)
      have he : (minor62 p).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove = minor60 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor62,minor60,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive60 p hp
    · change PrincipalPositive 4 ((minor62 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove)
      have he : (minor62 p).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = minor58 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor62,minor58,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive58 p hp
    · change PrincipalPositive 4 ((minor62 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove)
      have he : (minor62 p).submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove = minor54 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor62,minor54,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive54 p hp
    · change PrincipalPositive 4 ((minor62 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove)
      have he : (minor62 p).submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove = minor46 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor62,minor46,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive46 p hp
    · change PrincipalPositive 4 ((minor62 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove)
      have he : (minor62 p).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove = minor30 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor62,minor30,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive30 p hp

private def minor63 (p : Parameters) : Square 6 :=
  !![1, (-1 * p.a), 0, 0, p.b, (-1 * p.c);
    p.d, 1, (-1 * p.e), 0, 0, 0;
    0, 0, 1, p.f, 0, (-1 * p.g);
    0, 0, (-1 * p.h), 1, (-1 * p.i), 0;
    (-1 * p.j), 0, 0, 0, 1, 0;
    p.k, 0, 0, p.l, 0, 1]

private theorem determinant63 (p : Parameters) : (minor63 p).det = (1 + (p.a * p.d) + (p.b * p.j) + (p.c * p.k) + (p.f * p.h) + (p.g * p.h * p.l) + (p.a * p.d * p.f * p.h) + (p.a * p.e * p.g * p.k) + (p.b * p.f * p.h * p.j) + (p.c * p.f * p.h * p.k) + (p.c * p.i * p.j * p.l) + (p.a * p.d * p.g * p.h * p.l) + (p.a * p.e * p.f * p.i * p.j) + (p.b * p.g * p.h * p.j * p.l) + (p.a * p.e * p.g * p.i * p.j * p.l)) := by
  simp [minor63, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]
  <;> ring

private theorem positive63 (p : Parameters) (hp : Positive p) :
    PrincipalPositive 6 (minor63 p) := by
  refine ⟨?_, ?_⟩
  · rw [determinant63]
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    positivity
  · intro index
    fin_cases index
    · change PrincipalPositive 5 ((minor63 p).submatrix (0 : Fin 6).succAbove (0 : Fin 6).succAbove)
      have he : (minor63 p).submatrix (0 : Fin 6).succAbove (0 : Fin 6).succAbove = minor62 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor63,minor62,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive62 p hp
    · change PrincipalPositive 5 ((minor63 p).submatrix (1 : Fin 6).succAbove (1 : Fin 6).succAbove)
      have he : (minor63 p).submatrix (1 : Fin 6).succAbove (1 : Fin 6).succAbove = minor61 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor63,minor61,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive61 p hp
    · change PrincipalPositive 5 ((minor63 p).submatrix (2 : Fin 6).succAbove (2 : Fin 6).succAbove)
      have he : (minor63 p).submatrix (2 : Fin 6).succAbove (2 : Fin 6).succAbove = minor59 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor63,minor59,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive59 p hp
    · change PrincipalPositive 5 ((minor63 p).submatrix (3 : Fin 6).succAbove (3 : Fin 6).succAbove)
      have he : (minor63 p).submatrix (3 : Fin 6).succAbove (3 : Fin 6).succAbove = minor55 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor63,minor55,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive55 p hp
    · change PrincipalPositive 5 ((minor63 p).submatrix (4 : Fin 6).succAbove (4 : Fin 6).succAbove)
      have he : (minor63 p).submatrix (4 : Fin 6).succAbove (4 : Fin 6).succAbove = minor47 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor63,minor47,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive47 p hp
    · change PrincipalPositive 5 ((minor63 p).submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove)
      have he : (minor63 p).submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove = minor31 p := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp [minor63,minor31,Matrix.submatrix,Fin.succAbove]
      rw [he]
      exact positive31 p hp

/-- The actual twelve-parameter profile A matrix has strictly positive
principal determinants through every sequence of simultaneous deletions. -/
theorem principal_positive (p : Parameters) (hp : Positive p) :
    PrincipalPositive 6 (-ProfileAMatrix.matrix p) := by
  have he : -ProfileAMatrix.matrix p = minor63 p := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [minor63,ProfileAMatrix.matrix]
  rw [he]
  exact positive63 p hp


theorem principal_positive_relabel {n : ℕ} (A : Square n)
    (hA : PrincipalPositive n A) (sigma : Equiv.Perm (Fin n)) :
    PrincipalPositive n (A.submatrix sigma sigma) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.det_submatrix_equiv_self] using hA.1
    · intro i
      have hex (j : Fin n) : ∃ k : Fin n,
          (sigma i).succAbove k = sigma (i.succAbove j) :=
        Fin.exists_succAbove_eq (fun he => Fin.succAbove_ne i j (sigma.injective he))
      choose f hf using hex
      have hinj : Function.Injective f := by
        intro j k hjk
        apply Fin.succAbove_right_injective (p := i)
        apply sigma.injective
        rw [← hf j, ← hf k, hjk]
      have hsur : Function.Surjective f := by
        intro k
        have hne : sigma.symm ((sigma i).succAbove k) ≠ i := by
          intro he
          have hh := congrArg sigma he
          simp only [sigma.apply_symm_apply] at hh
          exact Fin.succAbove_ne (sigma i) k hh
        obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hne
        refine ⟨j, ?_⟩
        apply Fin.succAbove_right_injective (p := sigma i)
        rw [hf j,hj,sigma.apply_symm_apply]
      let tau : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hinj,hsur⟩
      have hh := ih (A.submatrix (sigma i).succAbove (sigma i).succAbove)
        (hA.2 (sigma i)) tau
      have he : (A.submatrix sigma sigma).submatrix i.succAbove i.succAbove =
          (A.submatrix (sigma i).succAbove (sigma i).succAbove).submatrix tau tau := by
        ext j k
        change A (sigma (i.succAbove j)) (sigma (i.succAbove k)) =
          A ((sigma i).succAbove (f j)) ((sigma i).succAbove (f k))
        rw [hf j,hf k]
      rw [he]
      exact hh

theorem principal_positive_row_scale {n : ℕ} (A : Square n)
    (hA : PrincipalPositive n A) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    PrincipalPositive n (fun i j => d i*A i j) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change 0 < Matrix.det (Matrix.of fun i j => d i*A i j)
      rw [Matrix.det_mul_column]
      exact mul_pos (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => hd i)) hA.1
    · intro i
      exact ih (A.submatrix i.succAbove i.succAbove) (hA.2 i)
        (fun j => d (i.succAbove j)) (fun j => hd _)

/-- Relabeling the literal matrix to its exact canonical key preserves all
principal minors, including every deletion order. -/
theorem canonical_principal_positive (p : ProfileAExclusion.Parameters)
    (hp : ProfileAExclusion.Positive p) :
    PrincipalPositive 6 (-ProfileACanonical.canonicalMatrix p) := by
  exact principal_positive_relabel (-ProfileAMatrix.matrix p)
    (principal_positive p hp) ProfileACanonical.sigma.symm

/-- Every original compatible canonical matrix, with arbitrary negative
diagonal magnitudes, has this property. No equilibrium assumption is needed:
the normalization vector is the auxiliary all-ones vector and this argument
transports only principal determinants, not a dynamical trajectory. -/
theorem original_principal_positive (B : ProfileARealization.Interaction)
    (hB : ProfileARealization.RealizesCanonical B) : PrincipalPositive 6 (-B) := by
  let q : Fin 6 → ℝ := fun _ => 1
  have hq : ∀ i, 0 < q i := fun _ => zero_lt_one
  have hdiag := ProfileARealization.diagonal_negative B hB
  have hs := PositiveEquilibriumNormalization.speed_positive B q hdiag hq
  obtain ⟨hp,hrep⟩ := ProfileARealization.normalized_representation B q hB hq
  have hnorm : PrincipalPositive 6 (-PositiveEquilibriumNormalization.interaction B q) := by
    rw [← hrep]
    exact canonical_principal_positive _ hp
  have hscaled := principal_positive_row_scale
    (-PositiveEquilibriumNormalization.interaction B q) hnorm
    (PositiveEquilibriumNormalization.speed B q) hs
  have he : (fun i j => PositiveEquilibriumNormalization.speed B q i *
      (-PositiveEquilibriumNormalization.interaction B q) i j) = -B := by
    funext i j
    change PositiveEquilibriumNormalization.speed B q i *
      (-(B i j*1/PositiveEquilibriumNormalization.speed B q i)) = -B i j
    field_simp [(hs i).ne']
  rw [he] at hscaled
  exact hscaled

/-- Full determinant nonsingularity is a consequence of the actual sign
matrix, not an unexplained input to a resident-equilibrium construction. -/
theorem original_determinant_positive (B : ProfileARealization.Interaction)
    (hB : ProfileARealization.RealizesCanonical B) : 0 < Matrix.det (-B) :=
  (original_principal_positive B hB).1

end
end Maths.SixSpeciesClassification.ProfileAPrincipalMinors
