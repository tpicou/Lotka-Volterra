import Maths.SixSpeciesClassification.ResidentCovariance

/-! The two ordered-mixture rows differ only at entry (0,5).
A comparison uses its weak nonnegativity. Every other sign used below
is shared. Coordinates are zero-based, with the affected species first. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.OrderedPair
open Maths.Counterexample CondensedFacetTransport CondensedFacetRules

def Selected (A : Interaction) : Prop :=
  Realizes 0x7238b0210 0x221020200 A ∨ Realizes 0x7638b0210 0x221020200 A

variable {A : Interaction} {r x y z : State}

private theorem Selected.entry (h : Selected A) (i j : Fin 6)
    (s : ProfileACanonical.ArcSign)
    (same : pattern 0x7238b0210 0x221020200 i j = s ∧
      pattern 0x7638b0210 0x221020200 i j = s) :
    ProfileACanonical.RealizesSign s (A i j) := by
  rcases h with left | right
  · rw [← same.1]; exact left i j
  · rw [← same.2]; exact right i j

private theorem Selected.extra (h : Selected A) : 0 ≤ A 0 5 := by
  rcases h with left | right
  · exact ((left 0 5).1 (by decide)).ge
  · exact ((right 0 5).2.1 (by decide)).le

private theorem expand (A : Interaction) (r x : State) (i : Fin 6) :
    perCapita A r x i = r i + (A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2 +
      A i 3 * x 3 + A i 4 * x 4 + A i 5 * x 5) := by
  simp [perCapita, Fin.sum_univ_succ, add_assoc]

/-- If coordinate 2 and its growth rate are both ordered and at least
one comparison is strict, population 5 is strictly ordered. -/
theorem row2 (h : Selected A) (a : x 2 ≤ y 2)
    (b : perCapita A r x 2 ≤ perCapita A r y 2)
    (strict : x 2 < y 2 ∨ perCapita A r x 2 < perCapita A r y 2) : x 5 < y 5 := by
  by_contra! bad
  have neg := (h.entry 2 2 2 (by decide)).2.2 rfl
  have pos := (h.entry 2 5 1 (by decide)).2.1 rfl
  have c := mul_le_mul_of_nonneg_left bad pos.le
  simp only [expand, (h.entry 2 0 0 (by decide)).1 rfl, (h.entry 2 1 0 (by decide)).1 rfl,
    (h.entry 2 3 0 (by decide)).1 rfl, (h.entry 2 4 0 (by decide)).1 rfl, zero_mul] at b strict
  rcases strict with lt | lt
  · linarith only [b, c, mul_lt_mul_of_neg_left lt neg]
  · linarith only [lt, c, mul_le_mul_of_nonpos_left a neg.le]

private theorem row5 (h : Selected A) (a : x 2 ≤ y 2) (b : y 3 ≤ x 3) (c : x 5 < y 5)
    (d : perCapita A r x 5 ≤ perCapita A r y 5) : y 4 < x 4 := by
  by_contra! bad
  simp only [expand, (h.entry 5 0 0 (by decide)).1 rfl, (h.entry 5 1 0 (by decide)).1 rfl,
    zero_mul] at d
  linarith only [d, mul_le_mul_of_nonpos_left a ((h.entry 5 2 2 (by decide)).2.2 rfl).le,
    mul_le_mul_of_nonneg_left b ((h.entry 5 3 1 (by decide)).2.1 rfl).le,
    mul_le_mul_of_nonpos_left bad ((h.entry 5 4 2 (by decide)).2.2 rfl).le,
    mul_lt_mul_of_neg_left c ((h.entry 5 5 2 (by decide)).2.2 rfl)]

private theorem row1 (h : Selected A) (a : y 3 ≤ x 3)
    (b : perCapita A r x 1 ≤ perCapita A r y 1) :
    (y 4 < x 4 → y 1 < x 1) ∧ (x 1 < y 1 → x 4 < y 4) := by
  simp only [expand, (h.entry 1 0 0 (by decide)).1 rfl, (h.entry 1 2 0 (by decide)).1 rfl,
    (h.entry 1 5 0 (by decide)).1 rfl, zero_mul] at b
  have n := (h.entry 1 1 2 (by decide)).2.2 rfl
  have p := (h.entry 1 4 1 (by decide)).2.1 rfl
  have c := mul_le_mul_of_nonneg_left a ((h.entry 1 3 1 (by decide)).2.1 rfl).le
  constructor <;> intro lt <;> by_contra! bad
  · linarith only [b,c,mul_lt_mul_of_pos_left lt p,mul_le_mul_of_nonpos_left bad n.le]
  · linarith only [b,c,mul_lt_mul_of_neg_left lt n,mul_le_mul_of_nonneg_left bad p.le]

private theorem row0 (h : Selected A) (a : x 5 ≤ y 5)
    (b : perCapita A r y 0 ≤ perCapita A r x 0) :
    (y 0 < x 0 → x 4 < y 4) ∧ (y 4 < x 4 → x 0 < y 0) := by
  simp only [expand, (h.entry 0 1 0 (by decide)).1 rfl, (h.entry 0 2 0 (by decide)).1 rfl,
    (h.entry 0 3 0 (by decide)).1 rfl, zero_mul] at b
  have n := (h.entry 0 0 2 (by decide)).2.2 rfl
  have m := (h.entry 0 4 2 (by decide)).2.2 rfl
  have c := mul_le_mul_of_nonneg_left a h.extra
  constructor <;> intro lt <;> by_contra! bad
  · linarith only [b,c,mul_lt_mul_of_neg_left lt n,mul_le_mul_of_nonpos_left bad m.le]
  · linarith only [b,c,mul_lt_mul_of_neg_left lt m,mul_le_mul_of_nonpos_left bad n.le]

private theorem row3 (h : Selected A) (a : x 1 < y 1) (b : x 3 ≤ y 3)
    (c : perCapita A r x 3 ≤ perCapita A r y 3) : y 5 < x 5 := by
  by_contra! bad
  simp only [expand, (h.entry 3 0 0 (by decide)).1 rfl, (h.entry 3 2 0 (by decide)).1 rfl,
    (h.entry 3 4 0 (by decide)).1 rfl, zero_mul] at c
  linarith only [c,mul_lt_mul_of_neg_left a ((h.entry 3 1 2 (by decide)).2.2 rfl),
    mul_le_mul_of_nonpos_left b ((h.entry 3 3 2 (by decide)).2.2 rfl).le,
    mul_le_mul_of_nonpos_left bad ((h.entry 3 5 2 (by decide)).2.2 rfl).le]

private theorem row4 (h : Selected A) (a : x 0 ≤ y 0) (b : x 2 ≤ y 2)
    (c : y 4 < x 4) (d : x 5 ≤ y 5) : perCapita A r x 4 < perCapita A r y 4 := by
  simp only [expand, (h.entry 4 1 0 (by decide)).1 rfl, (h.entry 4 3 0 (by decide)).1 rfl,
    zero_mul]
  linarith only [mul_le_mul_of_nonneg_left a ((h.entry 4 0 1 (by decide)).2.1 rfl).le,
    mul_le_mul_of_nonneg_left b ((h.entry 4 2 1 (by decide)).2.1 rfl).le,
    mul_lt_mul_of_neg_left c ((h.entry 4 4 2 (by decide)).2.2 rfl),
    mul_le_mul_of_nonneg_left d ((h.entry 4 5 1 (by decide)).2.1 rfl).le]

/-- The two occupied faces, masks 17 or 49 and 54, cannot coexist. -/
theorem pair_conflict (h : Selected A)
    (h1 : x 1 < y 1) (h2 : x 2 < y 2) (h3 : x 3 = y 3)
    (f1 : perCapita A r x 1 ≤ perCapita A r y 1)
    (f2 : perCapita A r x 2 ≤ perCapita A r y 2)
    (f5 : perCapita A r x 5 ≤ perCapita A r y 5) : False := by
  have h5 := row2 h h2.le f2 (.inl h2)
  have h4 := row5 h h2.le h3.ge h5 f5
  exact h1.asymm ((row1 h h3.ge f1).1 h4)

/-- The third point is the mean of the occupied faces. -/
theorem mean_conflict (h : Selected A)
    (h1 : z 1 < y 1) (h2 : x 2 ≤ y 2) (hz : x 2 ≤ z 2)
    (h3 : x 3 = y 3) (hz3 : y 3 ≤ z 3) (h5 : x 5 ≤ z 5)
    (f0 : perCapita A r z 0 ≤ perCapita A r x 0)
    (f1 : perCapita A r z 1 ≤ perCapita A r y 1)
    (f2 : perCapita A r x 2 < perCapita A r y 2)
    (f4 : perCapita A r z 4 ≤ perCapita A r x 4)
    (f5 : perCapita A r x 5 ≤ perCapita A r y 5) : False := by
  have xy := row5 h h2 h3.ge (row2 h h2 f2.le (.inr f2)) f5
  have zx := ((row1 h hz3 f1).2 h1).trans xy
  have x0 := (row0 h h5 f0).2 zx
  exact f4.not_gt (row4 h x0.le hz zx h5)

/-- Masks 19 or 51, 38 or 54, and 58. No mean is needed here. -/
theorem triple_conflict (h : Selected A)
    (h0 : z 0 < x 0) (hy0 : y 0 = z 0) (h2 : x 2 < y 2) (hz2 : x 2 = z 2)
    (h3 : x 3 = y 3) (hz3 : x 3 ≤ z 3)
    (f0 : perCapita A r z 0 ≤ perCapita A r x 0)
    (f1 : perCapita A r y 1 = perCapita A r x 1)
    (fz1 : perCapita A r x 1 = perCapita A r z 1)
    (f2 : perCapita A r x 2 ≤ perCapita A r y 2)
    (fz2 : perCapita A r x 2 < perCapita A r z 2)
    (f3 : perCapita A r y 3 ≤ perCapita A r z 3)
    (f4 : perCapita A r y 4 ≤ perCapita A r z 4)
    (f5 : perCapita A r x 5 ≤ perCapita A r y 5) : False := by
  have xy := row5 h h2.le h3.ge (row2 h h2.le f2 (.inl h2)) f5
  have xz := (row0 h (row2 h hz2.le fz2.le (.inr fz2)).le f0).1 h0
  have y1 := (row1 h h3.ge f1.ge).1 xy
  have z1 := (row1 h hz3 fz1.ge).1 xz
  have y5 := row3 h (y1.trans z1) (h3.ge.trans hz3) f3
  exact f4.not_gt (row4 h hy0.ge (hz2.ge.trans h2.le) (xy.trans xz) y5.le)

end Maths.SixSpeciesClassification.CondensedReturns.OrderedPair
