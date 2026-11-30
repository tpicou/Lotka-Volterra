import Maths.SixSpeciesClassification.ProfileAUVWBasis

/-! Sparse integer polynomial certificates for signs of Cramer numerators.
Laplace expansion always removes the first row. Variables therefore appear
in row order in every monomial, also when subtracting two determinants. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWPolynomial
open Matrix

abbrev Monomial := List Nat
abbrev Poly := List (Monomial × Int)

def monoValue (v : Nat → ℝ) (m : Monomial) : ℝ := (m.map v).prod

def value (v : Nat → ℝ) : Poly → ℝ
  | [] => 0
  | (m,c) :: p => (c : ℝ) * monoValue v m + value v p

def insertTerm (m : Monomial) (c : Int) : Poly → Poly
  | [] => [(m,c)]
  | (n,d) :: p => if m = n then (m,c+d) :: p else (n,d) :: insertTerm m c p

theorem value_insert (v : Nat → ℝ) (m : Monomial) (c : Int) (p : Poly) :
    value v (insertTerm m c p) = (c : ℝ) * monoValue v m + value v p := by
  induction p with
  | nil => simp [insertTerm,value]
  | cons t p ih =>
    obtain ⟨n,d⟩ := t
    by_cases eq : m = n <;> simp [insertTerm,value,eq,ih] <;> ring

def add : Poly → Poly → Poly
  | [], q => q
  | (m,c) :: p, q => insertTerm m c (add p q)

theorem value_add (v : Nat → ℝ) (p q : Poly) : value v (add p q) = value v p + value v q := by
  induction p with
  | nil => simp [add,value]
  | cons t p ih => obtain ⟨m,c⟩ := t; simp [add,value_insert,value,ih,add_assoc]

/-- A matrix entry is an integer coefficient times a single monomial.
For the normalized interaction matrix the monomial is empty or a singleton. -/
abbrev Entry := Monomial × Int

def mulTerm (e : Entry) (p : Poly) : Poly :=
  if e.2 = 0 then [] else p.map (fun t => (e.1 ++ t.1,e.2*t.2))

def entryValue (v : Nat → ℝ) (e : Entry) : ℝ := (e.2 : ℝ) * monoValue v e.1

theorem value_mulTerm (v : Nat → ℝ) (e : Entry) (p : Poly) :
    value v (mulTerm e p) = entryValue v e * value v p := by
  by_cases h : e.2 = 0
  · simp [mulTerm,entryValue,h,value]
  · induction p with
    | nil => simp [mulTerm,h,value]
    | cons t p ih =>
      obtain ⟨m,c⟩ := t
      simp only [mulTerm,h,ite_false] at ih ⊢
      simp [value,entryValue,monoValue,ih,List.map_append,List.prod_append]
      ring

def sumPoly : List Poly → Poly
  | [] => []
  | p :: ps => add p (sumPoly ps)

theorem value_sumPoly (v : Nat → ℝ) (ps : List Poly) :
    value v (sumPoly ps) = (ps.map (value v)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumPoly,value_add,ih]

def detPoly : {n : Nat} → Matrix (Fin n) (Fin n) Entry → Poly
  | 0, _ => [([],1)]
  | n+1, M => sumPoly (List.ofFn (fun j : Fin (n+1) =>
      let e := M 0 j
      if e.2 = 0 then [] else mulTerm (e.1,(-1 : Int)^j.val * e.2)
        (detPoly (M.submatrix Fin.succ j.succAbove))))

theorem value_detPoly (v : Nat → ℝ) {n : Nat} (M : Matrix (Fin n) (Fin n) Entry) :
    value v (detPoly M) = (M.map (entryValue v)).det := by
  induction n with
  | zero => simp [detPoly,value,monoValue]
  | succ n ih =>
    rw [detPoly,value_sumPoly,List.map_ofFn, List.sum_ofFn,det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (M 0 j).2 = 0
    · simp [h,value,entryValue,Matrix.map_apply]
    · simp [h,value_mulTerm,entryValue,ih,Matrix.map_apply,submatrix_map,mul_assoc]

inductive Sign | zero | pos | neg | mixed deriving DecidableEq, Repr

def Sign.Holds : Sign → ℝ → Prop
  | .zero, x => x = 0
  | .pos, x => 0 < x
  | .neg, x => x < 0
  | .mixed, _ => True

def Sign.merge : Sign → Sign → Sign
  | .zero, b => b
  | a, .zero => a
  | .pos, .pos => .pos
  | .neg, .neg => .neg
  | _, _ => .mixed

def coeffSign (c : Int) : Sign := if c = 0 then .zero else if 0 < c then .pos else .neg

def classify : Poly → Sign
  | [] => .zero
  | (_,c) :: p => (coeffSign c).merge (classify p)

theorem Sign.merge_sound (a b : Sign) {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.merge b).Holds (x+y) := by cases a <;> cases b <;> simp_all [Sign.merge,Sign.Holds] <;> linarith

theorem classify_sound (v : Nat → ℝ) (hv : ∀ i, 0 < v i) (p : Poly) :
    (classify p).Holds (value v p) := by
  have hm (m : Monomial) : 0 < monoValue v m := by
    induction m with
    | nil => simp [monoValue]
    | cons i m ih => exact mul_pos (hv i) ih
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m,c⟩ := t
    apply Sign.merge_sound _ _ _ ih
    unfold coeffSign
    split_ifs with hz hp
    · simp [Sign.Holds,hz]
    · exact mul_pos (by exact_mod_cast hp) (hm m)
    · exact mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (le_of_not_gt hp) hz) (hm m)

end Maths.SixSpeciesClassification.ProfileAUVWPolynomial
