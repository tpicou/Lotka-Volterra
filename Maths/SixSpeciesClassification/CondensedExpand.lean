import Maths.SixSpeciesClassification.CondensedRealMatch
import Maths.SixSpeciesClassification.CondensedFactors
import Mathlib.Algebra.BigOperators.Fin

/-! Signed Laplace expansion. Separate positive and negative monomials,
expanding along the last row so the factors in each monomial occur in
increasing row order, and the monomials in reverse lexicographic order. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.Expansion
open CondensedFacetRules (pattern)
noncomputable section

private def flipAt (k : Nat) (pos : Bool) : Bool := if k % 2 = 0 then pos else !pos

private def term (a b : Nat) (i j : Fin 6) (k : Nat) (p : Bool → Poly) (pos : Bool) : Poly :=
  if pattern a b i j = 2 then
    (p (flipAt k pos)).map (fun m => m ++ [6*i.val+j.val])
  else if pattern a b i j = 1 then
    (p (flipAt k (!pos))).map (fun m => m ++ [6*i.val+j.val])
  else []

def parts (a b : Nat) : ∀ {n : Nat}, (Fin n → Fin 6) → (Fin n → Fin 6) → Bool → Poly
  | 0, _, _, pos => if pos then [[]] else []
  | n+1, r, c, pos =>
    (List.ofFn fun j : Fin (n+1) =>
      term a b (r (Fin.last n)) (c j) (n+j.val)
        (parts a b (r ∘ (Fin.last n).succAbove) (c ∘ j.succAbove)) pos).flatten

private theorem ev_flat (x : Nat → ℝ) {n : Nat} (p : Fin n → Poly) :
    ev x (List.ofFn p).flatten = ∑ j, ev x (p j) := by
  have h (l : List Poly) : ev x l.flatten = (l.map (ev x)).sum := by
    induction l with
    | nil => simp [ev]
    | cons q l ih => simp [ev, List.sum_append] at ih ⊢; exact ih
  rw [h, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem ev_extend (x : Nat → ℝ) (p : Poly) (k : Nat) :
    ev x (p.map (fun m => m ++ [k])) = x k * ev x p := by
  induction p with
  | nil => simp [ev]
  | cons m p ih =>
    simp only [List.map_cons, ev, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    simp [mon, List.prod_append, mul_comm]

private theorem term_eq (a b : Nat) (x : Nat → ℝ) (i j : Fin 6) (k : Nat) (p : Bool → Poly) :
    (-1 : ℝ)^k * templateMatrix a b x i j * (ev x (p true) - ev x (p false)) =
      ev x (term a b i j k p true) - ev x (term a b i j k p false) := by
  simp only [templateMatrix, Matrix.of_apply, term, flipAt, neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> simp [ev_extend, show ev x [] = 0 by simp [ev]] <;> ring

theorem parts_eq (a b : Nat) (x : Nat → ℝ) {n : Nat} (r c : Fin n → Fin 6) :
    ((templateMatrix a b x).submatrix r c).det =
      ev x (parts a b r c true) - ev x (parts a b r c false) := by
  induction n with
  | zero => simp [parts, ev, mon]
  | succ n ih =>
    rw [Matrix.det_succ_row _ (Fin.last n), parts, parts, ev_flat, ev_flat, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.submatrix_apply, Matrix.submatrix_submatrix, ih]
    exact term_eq a b x _ _ _ _

private theorem nonneg (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (p : Poly) : 0 ≤ ev x p := by
  have hm (m : Mon) : 0 ≤ mon x m := by
    induction m with
    | nil => simp [mon]
    | cons i m ih =>
      change 0 ≤ x i * mon x m
      exact mul_nonneg (hx i) ih
  induction p with
  | nil => simp [ev]
  | cons m p ih =>
    change 0 ≤ mon x m + ev x p
    exact add_nonneg (hm m) ih

variable {a b : Nat} {p : Poly} {i j : Fin 6}

/-- The parity in the cofactor sign uses both subscripts. The deleted row
is the second subscript of the adjugate. -/
theorem upper (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i)
    (pos : parts a b j.succAbove i.succAbove (decide ((j.val+i.val) % 2 = 0)) = p) :
    (templateMatrix a b x).adjugate i j ≤ ev x p := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, parts_eq, ← pos]
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split
  · rename_i h
    simp only [h, decide_true, one_mul]
    exact sub_le_self _ (nonneg x hx _)
  · rename_i h
    simp only [h, decide_false, neg_one_mul, neg_sub]
    exact sub_le_self _ (nonneg x hx _)

theorem diagonal (x : Nat → ℝ)
    (pos : parts a b i.succAbove i.succAbove true = p)
    (neg : parts a b i.succAbove i.succAbove false = []) :
    (templateMatrix a b x).adjugate i i = ev x p := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, parts_eq, pos, neg,
      (show Even (i.val+i.val) from ⟨i.val,rfl⟩).neg_one_pow]
  simp [ev]

theorem full (x : Nat → ℝ)
    (pos : parts a b id id true = p) (neg : parts a b id id false = []) :
    (templateMatrix a b x).det = ev x p := by
  have h := parts_eq a b x (id : Fin 6 → Fin 6) id
  rw [pos,neg] at h
  simpa [ev] using h

/-- Deletion in `deletePair` uses a subtype. A simultaneous reindexing by
the four retained vertices preserves its determinant. -/
theorem pair (x : Nat → ℝ) (v : Fin 4 → Fin 6)
    (inj : ∀ k l, v k = v l → k = l)
    (ran : ∀ k, (¬(k = i ∨ k = j)) ↔ ∃ l, v l = k)
    (pos : parts a b v v true = p) (neg : parts a b v v false = []) :
    deletePair (templateMatrix a b x) i j = ev x p := by
  let f : Fin 4 → {k : Fin 6 // ¬(k = i ∨ k = j)} :=
    fun l => ⟨v l, (ran _).mpr ⟨l, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun k l h => inj k l (congrArg Subtype.val h), ?_⟩
    rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩ := (ran k).mp hk
    exact ⟨l,Subtype.ext hl⟩
  unfold deletePair
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf)]
  change ((templateMatrix a b x).submatrix v v).det = _
  rw [parts_eq,pos,neg]
  simp [ev]

end
end Maths.SixSpeciesClassification.CondensedReturns.Expansion
