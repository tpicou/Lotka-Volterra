import Maths.SixSpeciesClassification.ProfileAUVWPrincipal
import Maths.SixSpeciesClassification.ProfileAFlowExistence

namespace Maths.SixSpeciesClassification.OrderedLossFamily
open Maths.Counterexample ProfileACanonical

noncomputable section

/-- The two bits enable the losses in row zero from species four and five. -/
def pattern (o : Fin 4) (i j : Fin 6) : ArcSign :=
  if i = 0 ∧ ((j = 4 ∧ o.val.testBit 0) ∨ (j = 5 ∧ o.val.testBit 1)) then 2
  else if i = j ∨ (0x480421000 : Nat).testBit (6*j.val+i.val) then 2
  else if (0x5a84a1810 : Nat).testBit (6*j.val+i.val) then 1 else 0

def Realizes (o : Fin 4) (B : Interaction) := ∀ i j, RealizesSign (pattern o i j) (B i j)

theorem diagonal {o : Fin 4} {B : Interaction} (h : Realizes o B) (i : Fin 6) : B i i < 0 :=
  (h i i).2.2 ((by decide : ∀ k j, pattern k j j = 2) o i)

def rank : Fin 6 → ℕ := ![0,3,5,2,1,4]

theorem ranked {o : Fin 4} {B : Interaction} (h : Realizes o B) : DissipativeBounds.PositiveRanked B rank := by
  have order : ∀ k i j, pattern k i j = 1 → rank j < rank i := by decide
  exact fun i j _ pos => order o i j ((realizesSign_exact _ _ (h i j)).2.1.mp pos)

theorem normalized_signs {o : Fin 4} {B : Interaction} (h : Realizes o B) (q : State)
    (hq : ∀ i, 0 < q i) : Realizes o (PositiveEquilibriumNormalization.interaction B q) := by
  intro i j
  have same := PositiveEquilibriumNormalization.interaction_signs B q (diagonal h) hq i j
  exact ⟨fun z => same.2.2.mpr ((h i j).1 z),fun z => same.2.1.mpr ((h i j).2.1 z),
    fun z => same.1.mpr ((h i j).2.2 z)⟩

private def shape (a00 a02 a04 a05 a11 a13 a15 a22 a25 a33 a34 a40 a43 a44 a45 a51 a52 a54 a55 : ℝ) : PrincipalGrowth.Square 6 :=
  Matrix.of ![![a00,0,a02,0,a04,a05],
    ![0,a11,0,a13,0,a15],
    ![0,0,a22,0,0,a25],
    ![0,0,0,a33,a34,0],
    ![a40,0,0,a43,a44,a45],
    ![0,a51,a52,0,a54,a55]]

private theorem positive_det (a00 a02 a04 a05 a11 a13 a15 a22 a25 a33 a34 a40 a43 a44 a45 a51 a52 a54 a55 : ℝ)
    (h00 : 0 < a00)
    (h02 : 0 ≤ a02)
    (h04 : 0 ≤ a04)
    (h05 : 0 ≤ a05)
    (h11 : 0 < a11)
    (h13 : a13 ≤ 0)
    (h15 : 0 ≤ a15)
    (h22 : 0 < a22)
    (h25 : a25 ≤ 0)
    (h33 : 0 < a33)
    (h34 : a34 ≤ 0)
    (h40 : a40 ≤ 0)
    (h43 : 0 ≤ a43)
    (h44 : 0 < a44)
    (h45 : 0 ≤ a45)
    (h51 : a51 ≤ 0)
    (h52 : 0 ≤ a52)
    (h54 : a54 ≤ 0)
    (h55 : 0 < a55)
    : 0 < (shape a00 a02 a04 a05 a11 a13 a15 a22 a25 a33 a34 a40 a43 a44 a45 a51 a52 a54 a55).det := by
  obtain ⟨b13,hb13,e13⟩ : ∃ b : ℝ, 0 ≤ b ∧ a13 = -b := ⟨_,neg_nonneg.mpr h13,(neg_neg _).symm⟩
  subst a13
  obtain ⟨b25,hb25,e25⟩ : ∃ b : ℝ, 0 ≤ b ∧ a25 = -b := ⟨_,neg_nonneg.mpr h25,(neg_neg _).symm⟩
  subst a25
  obtain ⟨b34,hb34,e34⟩ : ∃ b : ℝ, 0 ≤ b ∧ a34 = -b := ⟨_,neg_nonneg.mpr h34,(neg_neg _).symm⟩
  subst a34
  obtain ⟨b40,hb40,e40⟩ : ∃ b : ℝ, 0 ≤ b ∧ a40 = -b := ⟨_,neg_nonneg.mpr h40,(neg_neg _).symm⟩
  subst a40
  obtain ⟨b51,hb51,e51⟩ : ∃ b : ℝ, 0 ≤ b ∧ a51 = -b := ⟨_,neg_nonneg.mpr h51,(neg_neg _).symm⟩
  subst a51
  obtain ⟨b54,hb54,e54⟩ : ∃ b : ℝ, 0 ≤ b ∧ a54 = -b := ⟨_,neg_nonneg.mpr h54,(neg_neg _).symm⟩
  subst a54
  unfold shape
  simp [Matrix.det_succ_row_zero,Matrix.submatrix,Fin.sum_univ_succ,Fin.succAbove]
  ring_nf
  positivity

/-- All principal minors remain strictly positive after any row is replaced by an identity row. -/
theorem principal {o : Fin 4} {B : Interaction} (h : Realizes o B) :
    PrincipalGrowth.PrincipalPositive 6 (-B) := by
  apply ProfileAUVWPrincipal.principal_of_rows
  intro t
  let C := ProfileAUVWPrincipal.rows (-B) t
  have z (i j : Fin 6) (ne : i ≠ j) (empty : ∀ k, pattern k i j = 0) : C i j = 0 := by
    simp [C,ProfileAUVWPrincipal.rows,ne,(h i j).1 (empty o)]
  have shapeC : C = shape (C 0 0) (C 0 2) (C 0 4) (C 0 5) (C 1 1) (C 1 3) (C 1 5) (C 2 2) (C 2 5) (C 3 3) (C 3 4) (C 4 0) (C 4 3) (C 4 4) (C 4 5) (C 5 1) (C 5 2) (C 5 4) (C 5 5) := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact z _ _ (by decide) (by decide)
  have diag (i : Fin 6) : 0 < C i i := by
    simp only [C,ProfileAUVWPrincipal.rows]
    split <;> simp [diagonal h i]
  have neg (i j : Fin 6) (ne : i ≠ j) (sign : ∀ k, pattern k i j ≠ 1) : 0 ≤ C i j := by
    have hb : B i j ≤ 0 := le_of_not_gt (fun g => sign o ((realizesSign_exact _ _ (h i j)).2.1.mp g))
    by_cases ht : t i = true <;> simp [C,ProfileAUVWPrincipal.rows,ne,ht,hb]
  have pos (i j : Fin 6) (ne : i ≠ j) (sign : ∀ k, pattern k i j ≠ 2) : C i j ≤ 0 := by
    have hb : 0 ≤ B i j := le_of_not_gt (fun g => sign o ((realizesSign_exact _ _ (h i j)).2.2.mp g))
    by_cases ht : t i = true <;> simp [C,ProfileAUVWPrincipal.rows,ne,ht,hb]
  change 0 < C.det
  rw [shapeC]
  apply positive_det
  all_goals first | exact diag _ | (apply neg <;> decide) | (apply pos <;> decide)

def censusKey : Fin 4 → Nat × Nat := ![(0x5a84a1810, 0x480421000),
    (0x56a462420, 0x62460000),
    (0x5e84a1810, 0x4c0421000),
    (0x5ea462420, 0x4c2422000)]

def permutation : Fin 4 → Equiv.Perm (Fin 6) := ![⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩,
    ⟨![0,1,3,2,5,4], ![0,1,3,2,5,4], by decide, by decide⟩,
    ⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩,
    ⟨![1,0,2,3,4,5], ![1,0,2,3,4,5], by decide, by decide⟩]

def canonicalPattern (o : Fin 4) (i j : Fin 6) : ArcSign :=
  if i = j ∨ (censusKey o).2.testBit (6*j.val+i.val) then 2
  else if (censusKey o).1.testBit (6*j.val+i.val) then 1 else 0

theorem binding : ∀ o i j, pattern o i j = canonicalPattern o (permutation o i) (permutation o j) := by decide

theorem distinct_keys : ∀ i j, censusKey i = censusKey j ↔ i = j := by decide

end

end Maths.SixSpeciesClassification.OrderedLossFamily
