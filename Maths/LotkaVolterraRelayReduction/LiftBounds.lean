import Maths.LotkaVolterraRelayReduction.NonnegativeLift

namespace Maths.LotkaVolterraRelayReduction.NonnegativeLift
open CertifiedFace SchurFaceTransfer

variable {n : ℕ} (D : Input (Fin (n+1))) (p : Fin (n+1)) (l : Fin n)

/-- A dual row identifies one coordinate of every solution on a support. -/
structure Bound (n : ℕ) where
  coord : Fin (n+1)
  row : Fin (n+1) → ℚ

def Bound.Valid (T : Finset (Fin n)) (b : Bound n) (lower : ℚ) : Prop :=
  (∀ i, i ∉ lift p T → b.row i = 0) ∧
  (∀ j ∈ lift p T, D.slope b.row j = if j = b.coord then 1 else 0) ∧
  ((b.coord = p ∧ lower ≤ -D.intercept b.row) ∨
   (∃ j ∈ T, b.coord = p.succAbove j ∧ 0 ≤ D.intercept b.row))

instance (T : Finset (Fin n)) (b : Bound n) (q : ℚ) : Decidable (b.Valid D p T q) := by
  unfold Bound.Valid; infer_instance

theorem bound_sound (hd : D.A p p ≠ 0) {T : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : OnSupport (reduce D p l) T x) {b : Bound n} {q : ℚ} (ok : b.Valid D p T q) :
    (q : ℝ) ≤ height D p x := by
  classical
  let y := point D p x
  have resident (i) (hi : i ∈ lift p T) : D.rate y i = 0 := by
    by_cases e : i = p
    · subst i; exact pivot_rate D p hd x
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
      rw [show y = point D p x from rfl, keep_rate D p l]
      exact (hx.1 j ((keep_mem_lift p T j).mp hi)).2
  have outside (i) (hi : i ∉ lift p T) : y i = 0 := by
    have ne : i ≠ p := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
    simpa [y] using hx.2 j (fun h => hi ((keep_mem_lift p T j).mpr h))
  have zero : (∑ i, (b.row i : ℝ) * D.rate y i) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    by_cases h : i ∈ lift p T
    · simp [resident i h]
    · simp [ok.1 i h]
  have term (j) : (D.slope b.row j : ℝ) * y j = if j = b.coord then y j else 0 := by
    by_cases h : j ∈ lift p T
    · rw [ok.2.1 j h]; split <;> simp
    · simp [outside j h]
  rw [D.weighted] at zero
  simp_rw [term] at zero
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at zero
  rcases ok.2.2 with ⟨e,low⟩ | ⟨j,hj,e,neg⟩
  · simp only [e, y, point_pivot] at zero
    exact (show (q : ℝ) ≤ -(D.intercept b.row : ℝ) by exact_mod_cast low).trans (by linarith)
  · rw [e] at zero
    have nonneg : (0:ℝ) ≤ D.intercept b.row := by exact_mod_cast neg
    have pos : 0 < y (p.succAbove j) := by simpa [y] using (hx.1 j hj).1
    linarith

theorem lifts_of_bounds {q : ℚ} (hq : 0 ≤ q) (hd : D.A p p ≠ 0)
    (rows : Finset (Fin n) → Bound n)
    (ok : ∀ T, ¬ (reduce D p l).target ⊆ T → (rows T).Valid D p T q) :
    NonnegativeLifts D p l := by
  intro T missing x hx
  exact (show (0:ℝ) ≤ q by exact_mod_cast hq).trans (bound_sound D p l hd hx (ok T missing))

theorem fails_at_origin (nonempty : (reduce D p l).target.Nonempty)
    (neg : -(D.r p) / D.A p p < 0) : ¬ NonnegativeLifts D p l := by
  intro lifts
  have h := lifts ∅ (fun sub => by obtain ⟨i,hi⟩ := nonempty; exact Finset.notMem_empty i (sub hi))
    (fun _ => 0) ⟨by simp, by simp⟩
  have hn : -((D.r p : ℝ)) / (D.A p p : ℝ) < 0 := by exact_mod_cast neg
  exact (not_lt_of_ge (by simpa [height] using h)) hn

end Maths.LotkaVolterraRelayReduction.NonnegativeLift
