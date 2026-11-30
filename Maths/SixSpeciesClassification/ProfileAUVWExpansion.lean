import Maths.SixSpeciesClassification.ProfileAUVWSignedBasis

/-! A direct list-of-columns Laplace expansion. Removing a column retains
its labels explicitly throughout the calculation. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWExpansion
open ProfileAUVWPolynomial ProfileAUVWSignedBasis ProfileAUVWRealization ProfileAUVWMixtures

def entryWord : Relative → Nat
  | .uw => 9071927986182824265051220370340860435615745
  | .vw => 9071927986182824265051220370551966667952129
  | .uvw => 9071927986182824265051220370551966668148737
  | .w => 9071927986182824265051220370340860435419137
  | .u => 6284334836366496372359255586259815247368193
  | .v => 6284334836366496372359255586470921479704577
  | .uv => 6284334836366496372359255586470921479901185

def quickEntry (k : Relative) (row col : Nat) : Entry :=
  match ((entryWord k) >>> (2*(12*row+col))) % 4 with
  | 0 => ([],0)
  | 1 => ([],1)
  | 2 => ([6*row+(col-6)],1)
  | _ => ([6*row+(col-6)],-1)

theorem quickEntry_spec (k : Relative) : ∀ (i : Fin 6) (c : Fin 12),
    quickEntry k i.val c.val = columnEntry k i c.val := by cases k <;> decide

def expand (k : Relative) : Nat → Nat → List Nat → Poly
  | 0, _, _ => [([],1)]
  | n+1, row, cols => sumPoly (List.ofFn (fun j : Fin (n+1) =>
      let e := quickEntry k row (cols[j.val]?.getD 0)
      if e.2 = 0 then [] else mulTerm (e.1,(-1 : Int)^j.val * e.2)
        (expand k n (row+1) (cols.eraseIdx j.val))))

private theorem get_erased (cols : List Nat) (n : Nat) (len : cols.length = n+1)
    (i : Fin (n+1)) (j : Fin n) :
    (cols.eraseIdx i.val)[j.val]?.getD 0 = cols[(i.succAbove j).val]?.getD 0 := by
  have hi : i.val < cols.length := by omega
  have hj : j.val < (cols.eraseIdx i.val).length := by simp [List.length_eraseIdx,len,show i.val ≤ n by omega]
  simp only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show (i.succAbove j).val < cols.length by rw [len]; exact (i.succAbove j).isLt), Option.getD_some]
  rw [List.getElem_eraseIdx]
  split
  next h =>
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  next h =>
    rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ j.val; omega)]
    rfl

theorem expand_spec (k : Relative) (n row : Nat) (cols : List Nat) (len : cols.length = n) :
    expand k n row cols = detPoly (Matrix.of fun i j : Fin n =>
      quickEntry k (row+i.val) (cols[j.val]?.getD 0)) := by
  induction n generalizing row cols with
  | zero => rfl
  | succ n ih =>
    rw [expand]
    rw [detPoly]
    simp only [Matrix.of_apply]
    congr 1
    apply congrArg List.ofFn
    funext j
    simp only [Fin.val_zero,Nat.add_zero]
    by_cases zero : (quickEntry k row (cols[j.val]?.getD 0)).2 = 0
    · simp only [zero,ite_true]
    · simp only [zero,ite_false]
      congr 1
      rw [ih (row+1) _ (by simp [List.length_eraseIdx,len,j.isLt])]
      congr 1
      funext i c
      simp [Matrix.submatrix,get_erased cols n len j c,Nat.add_comm,Nat.add_left_comm]

def columns (t : Mask) (i : Fin 6) (c : Nat) : List Nat :=
  List.ofFn (fun j => if j = i then c else column t j)

def fast (k : Relative) (t : Mask) (i : Fin 6) (c : Fin 12) : Poly :=
  expand k 6 0 (columns t i c.val)

theorem fast_eq (k : Relative) (t : Mask) (i : Fin 6) (c : Fin 12) :
    fast k t i c = coefficient k t i c.val := by
  rw [fast,expand_spec k 6 0 _ (by simp [columns]),coefficient]
  congr 1
  funext a b
  have small : column t b < 12 := by unfold column; split <;> omega
  simp only [Nat.zero_add,columns,List.getElem?_ofFn]
  by_cases eq : b = i
  · subst b
    simp [quickEntry_spec,Matrix.updateCol_self]
  · simp [eq,Matrix.updateCol_ne,symbolic,quickEntry_spec k a (⟨column t b,small⟩ : Fin 12)]

end Maths.SixSpeciesClassification.ProfileAUVWExpansion
