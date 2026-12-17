import Maths.SixSpeciesClassification.CondensedMatch

/-! Divide a long occurrence check into short blocks. Uniqueness is
checked globally, including slots in different blocks. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.Match

private theorem nodup_of_halves (p : Nat → Bool) (xs : List Nat)
    (yes : (xs.filter p).Nodup) (no : (xs.filter (fun i => !(p i))).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    cases hx : p x with
    | true =>
      rw [List.filter_cons, ite_eq_left hx, List.nodup_cons] at yes
      rw [List.filter_cons, ite_eq_right (by simp [hx])] at no
      exact List.nodup_cons.mpr ⟨fun h => yes.1 (List.mem_filter.mpr ⟨h,hx⟩), ih yes.2 no⟩
    | false =>
      have hnx : (!(p x)) = true := by simp [hx]
      rw [List.filter_cons, ite_eq_right (by simp [hx])] at yes
      rw [List.filter_cons, ite_eq_left hnx, List.nodup_cons] at no
      exact List.nodup_cons.mpr ⟨fun h => no.1 (List.mem_filter.mpr ⟨h,hnx⟩), ih yes no.2⟩

private def short : List Nat → Bool
  | [] | [_] => true
  | _ => false

private theorem short_ok {xs : List Nat} (h : short xs = true) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons x xs => cases xs <;> simp [short] at *

private def separate : Nat → List Nat → Bool
  | 0, xs => short xs
  | k+1, xs =>
    short xs || (separate k (xs.filter fun i => i.testBit (25-k)) &&
      separate k (xs.filter fun i => !(i.testBit (25-k))))

private theorem separate_ok {k : Nat} {xs : List Nat}
    (h : separate k xs = true) : xs.Nodup := by
  induction k generalizing xs with
  | zero => exact short_ok h
  | succ k ih =>
    simp only [separate,Bool.or_eq_true,Bool.and_eq_true] at h
    exact h.elim short_ok fun both =>
      nodup_of_halves (fun i => i.testBit (25-k)) xs (ih both.1) (ih both.2)

private def slotKey (s : Slot) : Nat := s.foldl (fun k i => 32*k+i) 0

/-- One tag bit and five five-bit indices suffice here. The soundness
argument requires no bound on indices. A key collision fails the test. -/
def distinctSlots (ss : List Slot) : Bool := separate 26 (ss.map slotKey)

theorem accepts_of_distinct {S P Q : List Poly} {ss : List Slot}
    (nd : distinctSlots ss = true) (h : checkRows P Q (rows S) ss = true) :
    accepts S P Q ss = true := by
  have ok : ss.Nodup := List.Nodup.of_map slotKey (separate_ok (k := 26) nd)
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ok,h⟩

private theorem append_checked {P Q : List Poly} {rs rt : List Entry} {ss st : List Slot}
    (h : checkRows P Q rs ss = true) (t : checkRows P Q rt st = true) :
    checkRows P Q (rs ++ rt) (ss ++ st) = true := by
  induction rs generalizing ss with
  | nil =>
    cases ss with
    | nil => exact t
    | cons => simp [checkRows] at h
  | cons e rs ih =>
    cases ss with
    | nil => simp [checkRows] at h
    | cons s ss =>
      obtain ⟨i,m⟩ := e
      simp only [List.cons_append,checkRows,Bool.and_eq_true] at h ⊢
      exact ⟨h.1,ih h.2⟩

/-- Certify exactly `n` rows at offset `k*n`, then start at the next
offset. The last block must leave an empty remainder. -/
theorem check_block (rs : List Entry) (n k : Nat) {P Q : List Poly} {ss st : List Slot}
    (h : checkRows P Q ((rs.drop (k*n)).take n) ss = true)
    (t : checkRows P Q (rs.drop ((k+1)*n)) st = true) :
    checkRows P Q (rs.drop (k*n)) (ss ++ st) = true := by
  rw [Nat.add_mul,Nat.one_mul,← List.drop_drop] at t
  have both := append_checked h t
  rw [List.take_append_drop] at both
  exact both

end Maths.SixSpeciesClassification.CondensedReturns.Match
