import Maths.SixSpeciesClassification.OrderedLossAtlas
import Maths.SixSpeciesClassification.OrderedMixtureLaw
import Maths.SixSpeciesClassification.OrderedMixtureArithmetic

namespace Maths.SixSpeciesClassification.OrderedLossSelections
open Maths.Counterexample OrderedLossFamily OrderedLossAtlas FamilyOrderCertificate OrderedMixtureLaw

noncomputable section
set_option linter.unusedSimpArgs false

/-- The normalized per-capita equations at the occupied nodes and their weighted mean. -/
structure Conditions {nodes : List ProfileAUVWMixtures.Mask} (row : Row) (D : Interaction) (r : State)
    (L : Law nodes) : Prop where
  resident : ∀ s ∈ nodes, ∀ i, s.val.testBit i.val = true → perCapita D r (L.atNode s.val) i = 0
  sign : ∀ g ∈ row.rates, if g.2.2 then 0 < perCapita D r (L.atNode g.1.val) g.2.1
    else perCapita D r (L.atNode g.1.val) g.2.1 ≤ 0
  saturated : ∀ i, perCapita D r (L.atNode 64) i ≤ 0

private theorem magnitude_pos {o : Fin 4} {D : Interaction} (h : Realizes o D) (i j : Fin 6)
    (present : ∀ k, pattern k i j ≠ 0) : 0 < |D i j| :=
  abs_pos.mpr (fun z => present o ((ProfileACanonical.realizesSign_exact _ _ (h i j)).1.mp z))

private theorem growthRow1 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r x : State) : perCapita D r x 1 = r 1 + (-x 1) + (|D 1 3| * x 3) + -(|D 1 5| * x 5) := by
  have c0 := (h 1 0).1 ((by decide : ∀ k, pattern k 1 0 = 0) o)
  have c2 := (h 1 2).1 ((by decide : ∀ k, pattern k 1 2 = 0) o)
  have c3 := (h 1 3).2.1 ((by decide : ∀ k, pattern k 1 3 = 1) o)
  have c4 := (h 1 4).1 ((by decide : ∀ k, pattern k 1 4 = 0) o)
  have c5 := (h 1 5).2.2 ((by decide : ∀ k, pattern k 1 5 = 2) o)
  simp [perCapita,Fin.sum_univ_succ,diag,c0,c2,abs_of_pos c3,c4,abs_of_neg c5]
  ring

private theorem growthRow2 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r x : State) : perCapita D r x 2 = r 2 + (-x 2) + (|D 2 5| * x 5) := by
  have c0 := (h 2 0).1 ((by decide : ∀ k, pattern k 2 0 = 0) o)
  have c1 := (h 2 1).1 ((by decide : ∀ k, pattern k 2 1 = 0) o)
  have c3 := (h 2 3).1 ((by decide : ∀ k, pattern k 2 3 = 0) o)
  have c4 := (h 2 4).1 ((by decide : ∀ k, pattern k 2 4 = 0) o)
  have c5 := (h 2 5).2.1 ((by decide : ∀ k, pattern k 2 5 = 1) o)
  simp [perCapita,Fin.sum_univ_succ,diag,c0,c1,c3,c4,abs_of_pos c5]
  ring

private theorem growthRow3 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r x : State) : perCapita D r x 3 = r 3 + (-x 3) + (|D 3 4| * x 4) := by
  have c0 := (h 3 0).1 ((by decide : ∀ k, pattern k 3 0 = 0) o)
  have c1 := (h 3 1).1 ((by decide : ∀ k, pattern k 3 1 = 0) o)
  have c2 := (h 3 2).1 ((by decide : ∀ k, pattern k 3 2 = 0) o)
  have c4 := (h 3 4).2.1 ((by decide : ∀ k, pattern k 3 4 = 1) o)
  have c5 := (h 3 5).1 ((by decide : ∀ k, pattern k 3 5 = 0) o)
  simp [perCapita,Fin.sum_univ_succ,diag,c0,c1,c2,abs_of_pos c4,c5]
  ring

private theorem growthRow4 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r x : State) : perCapita D r x 4 = r 4 + (|D 4 0| * x 0) + -(|D 4 3| * x 3) + (-x 4) + -(|D 4 5| * x 5) := by
  have c0 := (h 4 0).2.1 ((by decide : ∀ k, pattern k 4 0 = 1) o)
  have c1 := (h 4 1).1 ((by decide : ∀ k, pattern k 4 1 = 0) o)
  have c2 := (h 4 2).1 ((by decide : ∀ k, pattern k 4 2 = 0) o)
  have c3 := (h 4 3).2.2 ((by decide : ∀ k, pattern k 4 3 = 2) o)
  have c5 := (h 4 5).2.2 ((by decide : ∀ k, pattern k 4 5 = 2) o)
  simp [perCapita,Fin.sum_univ_succ,diag,abs_of_pos c0,c1,c2,abs_of_neg c3,abs_of_neg c5]
  ring

private theorem growthRow5 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r x : State) : perCapita D r x 5 = r 5 + (|D 5 1| * x 1) + -(|D 5 2| * x 2) + (|D 5 4| * x 4) + (-x 5) := by
  have c0 := (h 5 0).1 ((by decide : ∀ k, pattern k 5 0 = 0) o)
  have c1 := (h 5 1).2.1 ((by decide : ∀ k, pattern k 5 1 = 1) o)
  have c2 := (h 5 2).2.2 ((by decide : ∀ k, pattern k 5 2 = 2) o)
  have c3 := (h 5 3).1 ((by decide : ∀ k, pattern k 5 3 = 0) o)
  have c4 := (h 5 4).2.1 ((by decide : ∀ k, pattern k 5 4 = 1) o)
  simp [perCapita,Fin.sum_univ_succ,diag,c0,abs_of_pos c1,abs_of_neg c2,c3,abs_of_pos c4]
  ring


theorem selection0 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row0.members) (H : Conditions row0 D r L) : False := by
  have z24_0 : L.atNode 24 0 = 0 := L.zero_at 24 0 (by decide)
  have z24_1 : L.atNode 24 1 = 0 := L.zero_at 24 1 (by decide)
  have z24_2 : L.atNode 24 2 = 0 := L.zero_at 24 2 (by decide)
  have z24_5 : L.atNode 24 5 = 0 := L.zero_at 24 5 (by decide)
  have z26_0 : L.atNode 26 0 = 0 := L.zero_at 26 0 (by decide)
  have z26_2 : L.atNode 26 2 = 0 := L.zero_at 26 2 (by decide)
  have z26_5 : L.atNode 26 5 = 0 := L.zero_at 26 5 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z50_0 : L.atNode 50 0 = 0 := L.zero_at 50 0 (by decide)
  have z50_2 : L.atNode 50 2 = 0 := L.zero_at 50 2 (by decide)
  have z50_3 : L.atNode 50 3 = 0 := L.zero_at 50 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  apply OrderedMixtureArithmetic.selection0
    (r 1) (r 2) (r 3) (r 4) (r 5)
    (|D 1 3| * L.atNode 64 3) (|D 1 5| * L.atNode 50 5) (|D 1 5| * L.atNode 52 5) (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 52 5)
    (|D 2 5| * L.atNode 64 5) (|D 3 4| * L.atNode 24 4) (|D 3 4| * L.atNode 26 4) (|D 3 4| * L.atNode 50 4) (|D 3 4| * L.atNode 52 4)
    (|D 4 5| * L.atNode 50 5) (|D 4 5| * L.atNode 52 5) (|D 5 1| * L.atNode 50 1) (|D 5 1| * L.atNode 64 1) (|D 5 2| * L.atNode 52 2)
    (|D 5 2| * L.atNode 64 2) (|D 5 4| * L.atNode 24 4) (|D 5 4| * L.atNode 26 4) (|D 5 4| * L.atNode 49 4) (|D 5 4| * L.atNode 50 4)
    (|D 5 4| * L.atNode 52 4) (|D 5 4| * L.atNode 64 4) (L.atNode 50 1) (L.atNode 64 1) (L.atNode 52 2)
    (L.atNode 64 2) (L.atNode 24 3) (L.atNode 26 3) (L.atNode 24 4) (L.atNode 26 4)
    (L.atNode 50 4) (L.atNode 52 4) (L.atNode 49 5) (L.atNode 50 5) (L.atNode 52 5)
    (L.atNode 64 5)
  · exact mul_pos (magnitude_pos h 5 1 (by decide)) (L.positive_bar 1 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 1 (by decide))).symm
  · exact L.positive_bar 2 (by decide)
  · exact L.positive_at 24 (by decide) 3 (by decide)
  · exact L.positive_at 26 (by decide) 3 (by decide)
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 3 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 3 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 3 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact L.positive_bar 5 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 50) 1 = 0 := H.resident 50 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row0, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 26 ∨ observe 64 < observe 49 ∨ observe 64 < observe 50 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 26 ∨ observe 64 > observe 49 ∨ observe 64 > observe 50 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z26_2, z49_2, z50_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 24) 3 = 0 := H.resident 24 (by decide) 3 (by decide)
    simpa only [growthRow3 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 26) 3 = 0 := H.resident 26 (by decide) 3 (by decide)
    simpa only [growthRow3 h diag, z26_0, z26_2, z26_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 50) 3 ≤ 0 := H.sign (50,3,false) (by decide)
    simpa only [growthRow3 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : 0 < perCapita D r (L.atNode 52) 3 := H.sign (52,3,true) (by decide)
    simpa only [growthRow3 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 50) 4 = 0 := H.resident 50 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 49) 5 = 0 := H.resident 49 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z49_1, z49_2, z49_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 50) 5 = 0 := H.resident 50 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 5 = 0 := H.resident 52 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 5 ≤ 0 := H.saturated 5
    simpa only [growthRow5 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (|D 5 2| * L.atNode n 2 + (-(|D 5 4| * L.atNode n 4)) + L.atNode n 5)
    have project (n : Nat) : (∑ j, (![0, 0, |D 5 2|, 0, -|D 5 4|, 1] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, |D 5 2|, 0, -|D 5 4|, 1] project
    simp only [row0, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 26 ∨ observe 64 < observe 49 ∨ observe 64 < observe 50 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 26 ∨ observe 64 > observe 49 ∨ observe 64 > observe 50 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z24_5, z26_2, z26_5, z49_2, z50_2, mul_zero, neg_zero, add_zero, zero_add] using bound

theorem selection1 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row1.members) (H : Conditions row1 D r L) : False := by
  have z24_0 : L.atNode 24 0 = 0 := L.zero_at 24 0 (by decide)
  have z24_1 : L.atNode 24 1 = 0 := L.zero_at 24 1 (by decide)
  have z24_2 : L.atNode 24 2 = 0 := L.zero_at 24 2 (by decide)
  have z24_5 : L.atNode 24 5 = 0 := L.zero_at 24 5 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z50_0 : L.atNode 50 0 = 0 := L.zero_at 50 0 (by decide)
  have z50_2 : L.atNode 50 2 = 0 := L.zero_at 50 2 (by decide)
  have z50_3 : L.atNode 50 3 = 0 := L.zero_at 50 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  apply OrderedMixtureArithmetic.selection1
    (r 1) (r 2) (r 3) (r 4) (r 5)
    (|D 1 3| * L.atNode 64 3) (|D 1 5| * L.atNode 50 5) (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 52 5) (|D 2 5| * L.atNode 64 5)
    (|D 3 4| * L.atNode 24 4) (|D 3 4| * L.atNode 50 4) (|D 4 5| * L.atNode 50 5) (|D 4 5| * L.atNode 52 5) (|D 4 5| * L.atNode 64 5)
    (|D 5 2| * L.atNode 52 2) (|D 5 2| * L.atNode 64 2) (|D 5 4| * L.atNode 24 4) (|D 5 4| * L.atNode 52 4) (L.atNode 50 1)
    (L.atNode 64 1) (L.atNode 52 2) (L.atNode 64 2) (L.atNode 24 3) (L.atNode 64 3)
    (L.atNode 24 4) (L.atNode 50 4) (L.atNode 52 4) (L.atNode 50 5) (L.atNode 52 5)
    (L.atNode 64 5)
  · exact L.positive_bar 1 (by decide)
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 5 2 (by decide)) (L.positive_bar 2 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 2 (by decide))).symm
  · exact L.positive_bar 3 (by decide)
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 3 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact L.positive_at 52 (by decide) 5 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 50) 1 = 0 := H.resident 50 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 1)
    have project (n : Nat) : (∑ j, (![0, 1, 0, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 1, 0, 0, 0, 0] project
    simp only [row1, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 49 ∨ observe 64 < observe 50 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 49 ∨ observe 64 > observe 50 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_1, z49_1, z52_1, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row1, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 49 ∨ observe 64 < observe 50 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 49 ∨ observe 64 > observe 50 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z49_2, z50_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 24) 3 = 0 := H.resident 24 (by decide) 3 (by decide)
    simpa only [growthRow3 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 50) 3 ≤ 0 := H.sign (50,3,false) (by decide)
    simpa only [growthRow3 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 3)
    have project (n : Nat) : (∑ j, (![0, 0, 0, 1, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 0, 1, 0, 0] project
    simp only [row1, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 49 ∨ observe 64 < observe 50 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 49 ∨ observe 64 > observe 50 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z49_3, z50_3, z52_3, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 50) 4 = 0 := H.resident 50 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 24) 5 ≤ 0 := H.sign (24,5,false) (by decide)
    simpa only [growthRow5 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 5 = 0 := H.resident 52 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq

theorem selection2 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row2.members) (H : Conditions row2 D r L) : False := by
  have z24_0 : L.atNode 24 0 = 0 := L.zero_at 24 0 (by decide)
  have z24_1 : L.atNode 24 1 = 0 := L.zero_at 24 1 (by decide)
  have z24_2 : L.atNode 24 2 = 0 := L.zero_at 24 2 (by decide)
  have z24_5 : L.atNode 24 5 = 0 := L.zero_at 24 5 (by decide)
  have z34_0 : L.atNode 34 0 = 0 := L.zero_at 34 0 (by decide)
  have z34_2 : L.atNode 34 2 = 0 := L.zero_at 34 2 (by decide)
  have z34_3 : L.atNode 34 3 = 0 := L.zero_at 34 3 (by decide)
  have z34_4 : L.atNode 34 4 = 0 := L.zero_at 34 4 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  apply OrderedMixtureArithmetic.selection2
    (r 1) (r 2) (r 4) (|D 1 3| * L.atNode 64 3) (|D 1 5| * L.atNode 34 5)
    (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 34 5) (|D 2 5| * L.atNode 52 5) (|D 2 5| * L.atNode 64 5) (|D 4 5| * L.atNode 34 5)
    (|D 4 5| * L.atNode 52 5) (L.atNode 34 1) (L.atNode 64 1) (L.atNode 52 2) (L.atNode 64 2)
    (L.atNode 52 4) (L.atNode 34 5) (L.atNode 52 5) (L.atNode 64 5)
  · exact L.positive_bar 1 (by decide)
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact L.positive_at 52 (by decide) 4 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 34) 1 = 0 := H.resident 34 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 1)
    have project (n : Nat) : (∑ j, (![0, 1, 0, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 1, 0, 0, 0, 0] project
    simp only [row2, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 34 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 34 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_1, z49_1, z52_1, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row2, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 34 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 34 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z34_2, z49_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 34) 4 ≤ 0 := H.sign (34,4,false) (by decide)
    simpa only [growthRow4 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq

theorem selection3 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row3.members) (H : Conditions row3 D r L) : False := by
  have z24_0 : L.atNode 24 0 = 0 := L.zero_at 24 0 (by decide)
  have z24_1 : L.atNode 24 1 = 0 := L.zero_at 24 1 (by decide)
  have z24_2 : L.atNode 24 2 = 0 := L.zero_at 24 2 (by decide)
  have z24_5 : L.atNode 24 5 = 0 := L.zero_at 24 5 (by decide)
  have z26_0 : L.atNode 26 0 = 0 := L.zero_at 26 0 (by decide)
  have z26_2 : L.atNode 26 2 = 0 := L.zero_at 26 2 (by decide)
  have z26_5 : L.atNode 26 5 = 0 := L.zero_at 26 5 (by decide)
  have z34_0 : L.atNode 34 0 = 0 := L.zero_at 34 0 (by decide)
  have z34_2 : L.atNode 34 2 = 0 := L.zero_at 34 2 (by decide)
  have z34_3 : L.atNode 34 3 = 0 := L.zero_at 34 3 (by decide)
  have z34_4 : L.atNode 34 4 = 0 := L.zero_at 34 4 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  apply OrderedMixtureArithmetic.selection3
    (r 1) (r 2) (r 4) (r 5) (|D 1 3| * L.atNode 64 3)
    (|D 1 5| * L.atNode 34 5) (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 34 5) (|D 2 5| * L.atNode 52 5) (|D 2 5| * L.atNode 64 5)
    (|D 4 5| * L.atNode 34 5) (|D 4 5| * L.atNode 52 5) (|D 5 1| * L.atNode 34 1) (|D 5 1| * L.atNode 64 1) (|D 5 2| * L.atNode 52 2)
    (|D 5 2| * L.atNode 64 2) (|D 5 4| * L.atNode 24 4) (|D 5 4| * L.atNode 26 4) (|D 5 4| * L.atNode 49 4) (|D 5 4| * L.atNode 52 4)
    (|D 5 4| * L.atNode 64 4) (L.atNode 34 1) (L.atNode 64 1) (L.atNode 52 2) (L.atNode 64 2)
    (L.atNode 24 4) (L.atNode 52 4) (L.atNode 34 5) (L.atNode 49 5) (L.atNode 52 5)
    (L.atNode 64 5)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 1 (by decide))).symm
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 5 2 (by decide)) (L.positive_bar 2 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 2 (by decide))).symm
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact L.positive_at 24 (by decide) 4 (by decide)
  · exact mul_pos (magnitude_pos h 5 4 (by decide)) (L.positive_at 24 (by decide) 4 (by decide))
  · exact mul_pos (magnitude_pos h 5 4 (by decide)) (L.positive_at 26 (by decide) 4 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact L.positive_at 52 (by decide) 5 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 34) 1 = 0 := H.resident 34 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row3, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 26 ∨ observe 64 < observe 34 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 26 ∨ observe 64 > observe 34 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z26_2, z34_2, z49_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 34) 4 ≤ 0 := H.sign (34,4,false) (by decide)
    simpa only [growthRow4 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 24) 5 ≤ 0 := H.sign (24,5,false) (by decide)
    simpa only [growthRow5 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 34) 5 = 0 := H.resident 34 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 49) 5 = 0 := H.resident 49 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z49_1, z49_2, z49_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 5 = 0 := H.resident 52 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 5 ≤ 0 := H.saturated 5
    simpa only [growthRow5 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (|D 5 2| * L.atNode n 2 + (-(|D 5 4| * L.atNode n 4)) + L.atNode n 5)
    have project (n : Nat) : (∑ j, (![0, 0, |D 5 2|, 0, -|D 5 4|, 1] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, |D 5 2|, 0, -|D 5 4|, 1] project
    simp only [row3, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 26 ∨ observe 64 < observe 34 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 26 ∨ observe 64 > observe 34 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z24_5, z26_2, z26_5, z34_2, z34_4, z49_2, mul_zero, neg_zero, add_zero, zero_add] using bound

theorem selection4 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row4.members) (H : Conditions row4 D r L) : False := by
  have z24_0 : L.atNode 24 0 = 0 := L.zero_at 24 0 (by decide)
  have z24_1 : L.atNode 24 1 = 0 := L.zero_at 24 1 (by decide)
  have z24_2 : L.atNode 24 2 = 0 := L.zero_at 24 2 (by decide)
  have z24_5 : L.atNode 24 5 = 0 := L.zero_at 24 5 (by decide)
  have z26_0 : L.atNode 26 0 = 0 := L.zero_at 26 0 (by decide)
  have z26_2 : L.atNode 26 2 = 0 := L.zero_at 26 2 (by decide)
  have z26_5 : L.atNode 26 5 = 0 := L.zero_at 26 5 (by decide)
  have z34_0 : L.atNode 34 0 = 0 := L.zero_at 34 0 (by decide)
  have z34_2 : L.atNode 34 2 = 0 := L.zero_at 34 2 (by decide)
  have z34_3 : L.atNode 34 3 = 0 := L.zero_at 34 3 (by decide)
  have z34_4 : L.atNode 34 4 = 0 := L.zero_at 34 4 (by decide)
  have z35_2 : L.atNode 35 2 = 0 := L.zero_at 35 2 (by decide)
  have z35_3 : L.atNode 35 3 = 0 := L.zero_at 35 3 (by decide)
  have z35_4 : L.atNode 35 4 = 0 := L.zero_at 35 4 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  apply OrderedMixtureArithmetic.selection4
    (r 1) (r 2) (r 3) (r 4) (r 5)
    (|D 1 3| * L.atNode 64 3) (|D 1 5| * L.atNode 34 5) (|D 1 5| * L.atNode 35 5) (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 34 5)
    (|D 2 5| * L.atNode 35 5) (|D 2 5| * L.atNode 52 5) (|D 2 5| * L.atNode 64 5) (|D 3 4| * L.atNode 24 4) (|D 3 4| * L.atNode 26 4)
    (|D 4 3| * L.atNode 24 3) (|D 4 3| * L.atNode 26 3) (|D 4 5| * L.atNode 34 5) (|D 4 5| * L.atNode 52 5) (|D 5 1| * L.atNode 34 1)
    (|D 5 1| * L.atNode 35 1) (|D 5 1| * L.atNode 64 1) (|D 5 2| * L.atNode 52 2) (|D 5 2| * L.atNode 64 2) (|D 5 4| * L.atNode 24 4)
    (|D 5 4| * L.atNode 26 4) (|D 5 4| * L.atNode 49 4) (|D 5 4| * L.atNode 52 4) (|D 5 4| * L.atNode 64 4) (L.atNode 34 1)
    (L.atNode 35 1) (L.atNode 64 1) (L.atNode 52 2) (L.atNode 64 2) (L.atNode 24 3)
    (L.atNode 26 3) (L.atNode 24 4) (L.atNode 26 4) (L.atNode 52 4) (L.atNode 34 5)
    (L.atNode 35 5) (L.atNode 49 5) (L.atNode 52 5) (L.atNode 64 5)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 1 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 1 (by decide))).symm
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 5 2 (by decide)) (L.positive_bar 2 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 2 (by decide))).symm
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 3 (by decide))).symm
  · exact L.positive_at 24 (by decide) 4 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 3 4 (by decide))).symm
  · exact mul_pos (magnitude_pos h 5 4 (by decide)) (L.positive_at 24 (by decide) 4 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact L.positive_at 52 (by decide) 5 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 34) 1 = 0 := H.resident 34 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 35) 1 = 0 := H.resident 35 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z35_2, z35_3, z35_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row4, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 26 ∨ observe 64 < observe 34 ∨ observe 64 < observe 35 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 26 ∨ observe 64 > observe 34 ∨ observe 64 > observe 35 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z26_2, z34_2, z35_2, z49_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 24) 3 = 0 := H.resident 24 (by decide) 3 (by decide)
    simpa only [growthRow3 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 26) 3 = 0 := H.resident 26 (by decide) 3 (by decide)
    simpa only [growthRow3 h diag, z26_0, z26_2, z26_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 24) 4 = 0 := H.resident 24 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 26) 4 = 0 := H.resident 26 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z26_0, z26_2, z26_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 34) 4 ≤ 0 := H.sign (34,4,false) (by decide)
    simpa only [growthRow4 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 24) 5 ≤ 0 := H.sign (24,5,false) (by decide)
    simpa only [growthRow5 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 34) 5 = 0 := H.resident 34 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 35) 5 = 0 := H.resident 35 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z35_2, z35_3, z35_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 49) 5 = 0 := H.resident 49 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z49_1, z49_2, z49_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 5 = 0 := H.resident 52 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 5 ≤ 0 := H.saturated 5
    simpa only [growthRow5 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (|D 5 2| * L.atNode n 2 + (-(|D 5 4| * L.atNode n 4)) + L.atNode n 5)
    have project (n : Nat) : (∑ j, (![0, 0, |D 5 2|, 0, -|D 5 4|, 1] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, |D 5 2|, 0, -|D 5 4|, 1] project
    simp only [row4, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 26 ∨ observe 64 < observe 34 ∨ observe 64 < observe 35 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 26 ∨ observe 64 > observe 34 ∨ observe 64 > observe 35 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z24_5, z26_2, z26_5, z34_2, z34_4, z35_2, z35_4, z49_2, mul_zero, neg_zero, add_zero, zero_add] using bound

theorem selection5 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row5.members) (H : Conditions row5 D r L) : False := by
  have z24_0 : L.atNode 24 0 = 0 := L.zero_at 24 0 (by decide)
  have z24_1 : L.atNode 24 1 = 0 := L.zero_at 24 1 (by decide)
  have z24_2 : L.atNode 24 2 = 0 := L.zero_at 24 2 (by decide)
  have z24_5 : L.atNode 24 5 = 0 := L.zero_at 24 5 (by decide)
  have z34_0 : L.atNode 34 0 = 0 := L.zero_at 34 0 (by decide)
  have z34_2 : L.atNode 34 2 = 0 := L.zero_at 34 2 (by decide)
  have z34_3 : L.atNode 34 3 = 0 := L.zero_at 34 3 (by decide)
  have z34_4 : L.atNode 34 4 = 0 := L.zero_at 34 4 (by decide)
  have z35_2 : L.atNode 35 2 = 0 := L.zero_at 35 2 (by decide)
  have z35_3 : L.atNode 35 3 = 0 := L.zero_at 35 3 (by decide)
  have z35_4 : L.atNode 35 4 = 0 := L.zero_at 35 4 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  apply OrderedMixtureArithmetic.selection5
    (r 1) (r 2) (r 3) (r 4) (r 5)
    (|D 1 3| * L.atNode 64 3) (|D 1 5| * L.atNode 34 5) (|D 1 5| * L.atNode 49 5) (|D 1 5| * L.atNode 52 5) (|D 1 5| * L.atNode 64 5)
    (|D 2 5| * L.atNode 52 5) (|D 2 5| * L.atNode 64 5) (|D 3 4| * L.atNode 24 4) (|D 3 4| * L.atNode 64 4) (|D 4 5| * L.atNode 34 5)
    (|D 4 5| * L.atNode 52 5) (|D 5 1| * L.atNode 34 1) (|D 5 1| * L.atNode 64 1) (|D 5 2| * L.atNode 52 2) (|D 5 2| * L.atNode 64 2)
    (|D 5 4| * L.atNode 24 4) (|D 5 4| * L.atNode 49 4) (|D 5 4| * L.atNode 52 4) (|D 5 4| * L.atNode 64 4) (L.atNode 34 1)
    (L.atNode 64 1) (L.atNode 52 2) (L.atNode 64 2) (L.atNode 24 3) (L.atNode 64 3)
    (L.atNode 24 4) (L.atNode 52 4) (L.atNode 64 4) (L.atNode 34 5) (L.atNode 49 5)
    (L.atNode 52 5) (L.atNode 64 5)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 1 (by decide))).symm
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 5 2 (by decide)) (L.positive_bar 2 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 2 (by decide))).symm
  · exact L.positive_bar 3 (by decide)
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact L.positive_bar 4 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 3 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 4 (by decide))).symm
  · exact L.positive_at 52 (by decide) 5 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 34) 1 = 0 := H.resident 34 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 49) 1 ≤ 0 := H.sign (49,1,false) (by decide)
    simpa only [growthRow1 h diag, z49_1, z49_2, z49_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : 0 < perCapita D r (L.atNode 52) 1 := H.sign (52,1,true) (by decide)
    simpa only [growthRow1 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row5, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 34 ∨ observe 64 < observe 35 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 34 ∨ observe 64 > observe 35 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z34_2, z35_2, z49_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 24) 3 = 0 := H.resident 24 (by decide) 3 (by decide)
    simpa only [growthRow3 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 3 ≤ 0 := H.saturated 3
    simpa only [growthRow3 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 3)
    have project (n : Nat) : (∑ j, (![0, 0, 0, 1, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 0, 1, 0, 0] project
    simp only [row5, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 34 ∨ observe 64 < observe 35 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 34 ∨ observe 64 > observe 35 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z34_3, z35_3, z49_3, z52_3, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 34) 4 ≤ 0 := H.sign (34,4,false) (by decide)
    simpa only [growthRow4 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 24) 5 ≤ 0 := H.sign (24,5,false) (by decide)
    simpa only [growthRow5 h diag, z24_0, z24_1, z24_2, z24_5, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 34) 5 = 0 := H.resident 34 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 49) 5 = 0 := H.resident 49 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z49_1, z49_2, z49_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 5 = 0 := H.resident 52 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 5 ≤ 0 := H.saturated 5
    simpa only [growthRow5 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (|D 5 2| * L.atNode n 2 + (-(|D 5 4| * L.atNode n 4)))
    have project (n : Nat) : (∑ j, (![0, 0, |D 5 2|, 0, -|D 5 4|, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, |D 5 2|, 0, -|D 5 4|, 0] project
    simp only [row5, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 24 ∨ observe 64 < observe 34 ∨ observe 64 < observe 35 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52) ↔
      (observe 64 > observe 24 ∨ observe 64 > observe 34 ∨ observe 64 > observe 35 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52) at bound
    simpa only [observe, z24_2, z34_2, z34_4, z35_2, z35_4, z49_2, mul_zero, neg_zero, add_zero, zero_add] using bound

theorem selection6 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row6.members) (H : Conditions row6 D r L) : False := by
  have z34_0 : L.atNode 34 0 = 0 := L.zero_at 34 0 (by decide)
  have z34_2 : L.atNode 34 2 = 0 := L.zero_at 34 2 (by decide)
  have z34_3 : L.atNode 34 3 = 0 := L.zero_at 34 3 (by decide)
  have z34_4 : L.atNode 34 4 = 0 := L.zero_at 34 4 (by decide)
  have z35_2 : L.atNode 35 2 = 0 := L.zero_at 35 2 (by decide)
  have z35_3 : L.atNode 35 3 = 0 := L.zero_at 35 3 (by decide)
  have z35_4 : L.atNode 35 4 = 0 := L.zero_at 35 4 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  have z56_0 : L.atNode 56 0 = 0 := L.zero_at 56 0 (by decide)
  have z56_1 : L.atNode 56 1 = 0 := L.zero_at 56 1 (by decide)
  have z56_2 : L.atNode 56 2 = 0 := L.zero_at 56 2 (by decide)
  apply OrderedMixtureArithmetic.selection6
    (r 1) (r 2) (r 4) (r 5) (|D 1 3| * L.atNode 64 3)
    (|D 1 5| * L.atNode 34 5) (|D 1 5| * L.atNode 49 5) (|D 1 5| * L.atNode 52 5) (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 52 5)
    (|D 2 5| * L.atNode 64 5) (|D 4 5| * L.atNode 34 5) (|D 4 5| * L.atNode 52 5) (|D 5 1| * L.atNode 34 1) (|D 5 1| * L.atNode 35 1)
    (|D 5 1| * L.atNode 64 1) (|D 5 4| * L.atNode 56 4) (L.atNode 34 1) (L.atNode 64 1) (L.atNode 52 2)
    (L.atNode 64 2) (L.atNode 52 4) (L.atNode 34 5) (L.atNode 35 5) (L.atNode 49 5)
    (L.atNode 52 5) (L.atNode 56 5) (L.atNode 64 5)
  · exact L.positive_at 34 (by decide) 1 (by decide)
  · exact mul_pos (magnitude_pos h 5 1 (by decide)) (L.positive_bar 1 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 5 1 (by decide))).symm
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact L.positive_at 52 (by decide) 4 (by decide)
  · exact mul_pos (magnitude_pos h 5 4 (by decide)) (L.positive_at 56 (by decide) 4 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 34) 1 = 0 := H.resident 34 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 49) 1 ≤ 0 := H.sign (49,1,false) (by decide)
    simpa only [growthRow1 h diag, z49_1, z49_2, z49_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row6, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 34 ∨ observe 64 < observe 35 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52 ∨ observe 64 < observe 56) ↔
      (observe 64 > observe 34 ∨ observe 64 > observe 35 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52 ∨ observe 64 > observe 56) at bound
    simpa only [observe, z34_2, z35_2, z49_2, z56_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 34) 4 ≤ 0 := H.sign (34,4,false) (by decide)
    simpa only [growthRow4 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 34) 5 = 0 := H.resident 34 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 35) 5 = 0 := H.resident 35 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z35_2, z35_3, z35_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 56) 5 = 0 := H.resident 56 (by decide) 5 (by decide)
    simpa only [growthRow5 h diag, z56_0, z56_1, z56_2, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (|D 5 1| * L.atNode n 1 + (-(L.atNode n 5)))
    have project (n : Nat) : (∑ j, (![0, |D 5 1|, 0, 0, 0, -1] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, |D 5 1|, 0, 0, 0, -1] project
    simp only [row6, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 34 ∨ observe 64 < observe 35 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52 ∨ observe 64 < observe 56) ↔
      (observe 64 > observe 34 ∨ observe 64 > observe 35 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52 ∨ observe 64 > observe 56) at bound
    simpa only [observe, z49_1, z52_1, z56_1, mul_zero, neg_zero, add_zero, zero_add] using bound

theorem selection7 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row7.members) (H : Conditions row7 D r L) : False := by
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z50_0 : L.atNode 50 0 = 0 := L.zero_at 50 0 (by decide)
  have z50_2 : L.atNode 50 2 = 0 := L.zero_at 50 2 (by decide)
  have z50_3 : L.atNode 50 3 = 0 := L.zero_at 50 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  have z56_0 : L.atNode 56 0 = 0 := L.zero_at 56 0 (by decide)
  have z56_1 : L.atNode 56 1 = 0 := L.zero_at 56 1 (by decide)
  have z56_2 : L.atNode 56 2 = 0 := L.zero_at 56 2 (by decide)
  apply OrderedMixtureArithmetic.selection7
    (r 1) (r 2) (r 3) (r 4) (|D 1 3| * L.atNode 64 3)
    (|D 1 5| * L.atNode 50 5) (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 50 5) (|D 2 5| * L.atNode 52 5) (|D 2 5| * L.atNode 64 5)
    (|D 3 4| * L.atNode 50 4) (|D 3 4| * L.atNode 52 4) (|D 4 5| * L.atNode 50 5) (|D 4 5| * L.atNode 52 5) (L.atNode 50 1)
    (L.atNode 64 1) (L.atNode 52 2) (L.atNode 64 2) (L.atNode 50 4) (L.atNode 52 4)
    (L.atNode 50 5) (L.atNode 52 5) (L.atNode 64 5)
  · exact L.positive_bar 1 (by decide)
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 3 4 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 50) 1 = 0 := H.resident 50 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 1)
    have project (n : Nat) : (∑ j, (![0, 1, 0, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 1, 0, 0, 0, 0] project
    simp only [row7, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 49 ∨ observe 64 < observe 50 ∨ observe 64 < observe 52 ∨ observe 64 < observe 56) ↔
      (observe 64 > observe 49 ∨ observe 64 > observe 50 ∨ observe 64 > observe 52 ∨ observe 64 > observe 56) at bound
    simpa only [observe, z49_1, z52_1, z56_1, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row7, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 49 ∨ observe 64 < observe 50 ∨ observe 64 < observe 52 ∨ observe 64 < observe 56) ↔
      (observe 64 > observe 49 ∨ observe 64 > observe 50 ∨ observe 64 > observe 52 ∨ observe 64 > observe 56) at bound
    simpa only [observe, z49_2, z50_2, z56_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 50) 3 ≤ 0 := H.sign (50,3,false) (by decide)
    simpa only [growthRow3 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : 0 < perCapita D r (L.atNode 52) 3 := H.sign (52,3,true) (by decide)
    simpa only [growthRow3 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 50) 4 = 0 := H.resident 50 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z50_0, z50_2, z50_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq

theorem selection8 {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (L : Law row8.members) (H : Conditions row8 D r L) : False := by
  have z34_0 : L.atNode 34 0 = 0 := L.zero_at 34 0 (by decide)
  have z34_2 : L.atNode 34 2 = 0 := L.zero_at 34 2 (by decide)
  have z34_3 : L.atNode 34 3 = 0 := L.zero_at 34 3 (by decide)
  have z34_4 : L.atNode 34 4 = 0 := L.zero_at 34 4 (by decide)
  have z49_1 : L.atNode 49 1 = 0 := L.zero_at 49 1 (by decide)
  have z49_2 : L.atNode 49 2 = 0 := L.zero_at 49 2 (by decide)
  have z49_3 : L.atNode 49 3 = 0 := L.zero_at 49 3 (by decide)
  have z52_0 : L.atNode 52 0 = 0 := L.zero_at 52 0 (by decide)
  have z52_1 : L.atNode 52 1 = 0 := L.zero_at 52 1 (by decide)
  have z52_3 : L.atNode 52 3 = 0 := L.zero_at 52 3 (by decide)
  have z56_0 : L.atNode 56 0 = 0 := L.zero_at 56 0 (by decide)
  have z56_1 : L.atNode 56 1 = 0 := L.zero_at 56 1 (by decide)
  have z56_2 : L.atNode 56 2 = 0 := L.zero_at 56 2 (by decide)
  apply OrderedMixtureArithmetic.selection8
    (r 1) (r 2) (r 4) (|D 1 3| * L.atNode 64 3) (|D 1 5| * L.atNode 34 5)
    (|D 1 5| * L.atNode 64 5) (|D 2 5| * L.atNode 34 5) (|D 2 5| * L.atNode 52 5) (|D 2 5| * L.atNode 64 5) (|D 4 5| * L.atNode 34 5)
    (|D 4 5| * L.atNode 52 5) (L.atNode 34 1) (L.atNode 64 1) (L.atNode 52 2) (L.atNode 64 2)
    (L.atNode 52 4) (L.atNode 34 5) (L.atNode 52 5) (L.atNode 64 5)
  · exact L.positive_bar 1 (by decide)
  · exact L.positive_bar 2 (by decide)
  · exact mul_pos (magnitude_pos h 1 3 (by decide)) (L.positive_bar 3 (by decide))
  · exact L.positive_at 52 (by decide) 4 (by decide)
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 1 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 2 5 (by decide))).symm
  · exact (mul_lt_mul_iff_right₀ (magnitude_pos h 4 5 (by decide))).symm
  · have eq : perCapita D r (L.atNode 34) 1 = 0 := H.resident 34 (by decide) 1 (by decide)
    simpa only [growthRow1 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 1 ≤ 0 := H.saturated 1
    simpa only [growthRow1 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 1)
    have project (n : Nat) : (∑ j, (![0, 1, 0, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 1, 0, 0, 0, 0] project
    simp only [row8, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 34 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52 ∨ observe 64 < observe 56) ↔
      (observe 64 > observe 34 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52 ∨ observe 64 > observe 56) at bound
    simpa only [observe, z49_1, z52_1, z56_1, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 52) 2 = 0 := H.resident 52 (by decide) 2 (by decide)
    simpa only [growthRow2 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 64) 2 ≤ 0 := H.saturated 2
    simpa only [growthRow2 h diag, mul_zero, neg_zero, add_zero, zero_add] using eq
  · let observe (n : Nat) := (L.atNode n 2)
    have project (n : Nat) : (∑ j, (![0, 0, 1, 0, 0, 0] : State) j * L.atNode n j) = observe n := by
      simp [observe, Fin.sum_univ_succ, neg_mul, add_assoc]
    have bound := L.projected observe ![0, 0, 1, 0, 0, 0] project
    simp only [row8, List.mem_cons, List.mem_nil_iff, or_false, or_and_right,
      exists_or, exists_eq_left, exists_false, false_and] at bound
    change (observe 64 < observe 34 ∨ observe 64 < observe 49 ∨ observe 64 < observe 52 ∨ observe 64 < observe 56) ↔
      (observe 64 > observe 34 ∨ observe 64 > observe 49 ∨ observe 64 > observe 52 ∨ observe 64 > observe 56) at bound
    simpa only [observe, z34_2, z49_2, z56_2, mul_zero, neg_zero, add_zero, zero_add] using bound
  · have eq : perCapita D r (L.atNode 34) 4 ≤ 0 := H.sign (34,4,false) (by decide)
    simpa only [growthRow4 h diag, z34_0, z34_2, z34_3, z34_4, mul_zero, neg_zero, add_zero, zero_add] using eq
  · have eq : perCapita D r (L.atNode 52) 4 = 0 := H.resident 52 (by decide) 4 (by decide)
    simpa only [growthRow4 h diag, z52_0, z52_1, z52_3, mul_zero, neg_zero, add_zero, zero_add] using eq

/-- The finite placement certificate lists exactly these nine alternatives. -/
theorem excludes {o : Fin 4} {D : Interaction} (h : Realizes o D) (diag : ∀ j, D j j = -1)
    (r : State) (R : Row) (hr : R ∈ rows) (L : Law R.members) (H : Conditions R D r L) : False := by
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact selection0 h diag r L H
  · exact selection1 h diag r L H
  · exact selection2 h diag r L H
  · exact selection3 h diag r L H
  · exact selection4 h diag r L H
  · exact selection5 h diag r L H
  · exact selection6 h diag r L H
  · exact selection7 h diag r L H
  · exact selection8 h diag r L H

end

end Maths.SixSpeciesClassification.OrderedLossSelections
