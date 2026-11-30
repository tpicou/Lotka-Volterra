import Maths.SixSpeciesClassification.Averaged4eRealization
import Maths.SixSpeciesClassification.Averaged4eSignData
import Maths.SixSpeciesClassification.ProfileAUVWExpansion
import Maths.SixSpeciesClassification.ProfileAUVWSignEquation

namespace Maths.SixSpeciesClassification.Averaged4eCoefficients
open Matrix ProfileAUVWPolynomial ProfileAUVWBasis ProfileAUVWMixtures ProfileAUVWSignEquation
open ProfileAUVWSignedBasis (column magnitude magnitude_pos)
open ProfileAUVWExpansion (columns)
open Averaged4eSignData
def entry (i j : Fin 6) : Entry :=
  if i = j then ([],1)
  else if Averaged4eRealization.pattern i j = 0 then ([],0)
  else ([6*i.val+j.val], if Averaged4eRealization.pattern i j = 1 then -1 else 1)

def columnEntry (i : Fin 6) (c : Nat) : Entry :=
  if c < 6 then ([],if i.val = c then 1 else 0) else entry i (Fin.ofNat 6 (c-6))

def symbolic (s : Mask) : Matrix (Fin 6) (Fin 6) Entry :=
  fun i j => columnEntry i (column s j)

def coefficient (t : Mask) (i : Fin 6) (c : Nat) : Poly :=
  detPoly ((symbolic t).updateCol i (fun a => columnEntry a c))

theorem entry_value (A : PrincipalGrowth.Square 6) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (Averaged4eRealization.pattern i j) (A i j)) (i j : Fin 6) :
    entryValue (magnitude A) (entry i j) = -A i j := by
  have index : Fin.ofNat 6 ((6*i.val+j.val)/6) = i ∧ Fin.ofNat 6 (6*i.val+j.val) = j := by
    constructor <;> apply Fin.ext <;> change _ % 6 = _ <;> omega
  have mag : magnitude A (6*i.val+j.val) = if A i j = 0 then 1 else |A i j| := by
    dsimp only [magnitude]
    rw [index.1,index.2]
  by_cases eq : i = j
  · subst j
    simp [entry,entryValue,monoValue,hd]
  · have sign := hs i j
    by_cases zero : Averaged4eRealization.pattern i j = 0
    · simp [entry,eq,zero,entryValue,sign.1 zero]
    · by_cases pos : Averaged4eRealization.pattern i j = 1
      · have h := sign.2.1 pos
        simp [entry,eq,pos,entryValue,monoValue,mag,h.ne',abs_of_pos h]
      · have h2 : Averaged4eRealization.pattern i j = 2 := by
          fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (zero (by decide)) | exact False.elim (pos (by decide))
        have h := sign.2.2 h2
        simp [entry,eq,zero,pos,entryValue,monoValue,mag,h.ne,abs_of_neg h]

theorem column_value (A : PrincipalGrowth.Square 6) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (Averaged4eRealization.pattern i j) (A i j))
    (s : Mask) (i j : Fin 6) : entryValue (magnitude A) (columnEntry i (column s j)) =
      basis (-A) (resident s) i j := by
  cases mem : resident s j
  · by_cases eq : i = j <;> simp [column,columnEntry,mem,basis,j.isLt,eq,Fin.val_inj,monoValue,entryValue]
  · simp [column,mem,basis,columnEntry,entry_value A hd hs]

theorem coefficient_value (A : PrincipalGrowth.Square 6) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (Averaged4eRealization.pattern i j) (A i j))
    (s t : Mask) (i j : Fin 6) :
    value (magnitude A) (coefficient t i (column s j)) =
      ((basis (-A) (resident t)).updateCol i (fun a => basis (-A) (resident s) a j)).det := by
  rw [coefficient,value_detPoly]
  congr 1
  ext a b
  by_cases eq : b = i
  · subst b
    simp [column_value A hd hs]
  · simp [updateCol_ne eq,Matrix.map_apply,symbolic,column_value A hd hs]

theorem signed_exchange (A : PrincipalGrowth.Square 6)
    (hA : PrincipalGrowth.PrincipalPositive 6 (-A)) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (Averaged4eRealization.pattern i j) (A i j))
    (r : Fin 6 → ℝ) (s t : Mask) (i : Fin 6) :
    (basis (-A) (resident t)).det * coord (-A) r (resident t) i =
      ∑ j, value (magnitude A) (coefficient t i (column s j)) * coord (-A) r (resident s) j := by
  simp only [coefficient_value A hd hs]
  exact exchange (-A) hA r _ _ i

def quickEntry (row col : Nat) : Entry :=
  match (entryWord >>> (2*(12*row+col))) % 4 with
  | 0 => ([],0)
  | 1 => ([],1)
  | 2 => ([6*row+(col-6)],1)
  | _ => ([6*row+(col-6)],-1)

theorem quickEntry_spec : ∀ (i : Fin 6) (c : Fin 12),
    quickEntry i.val c.val = columnEntry i c.val := by decide

def expand : Nat → Nat → List Nat → Poly
  | 0, _, _ => [([],1)]
  | n+1, row, cols => sumPoly (List.ofFn (fun j : Fin (n+1) =>
      let e := quickEntry row (cols[j.val]?.getD 0)
      if e.2 = 0 then [] else mulTerm (e.1,(-1 : Int)^j.val * e.2)
        (expand n (row+1) (cols.eraseIdx j.val))))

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

theorem expand_spec (n row : Nat) (cols : List Nat) (len : cols.length = n) :
    expand n row cols = detPoly (Matrix.of fun i j : Fin n =>
      quickEntry (row+i.val) (cols[j.val]?.getD 0)) := by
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
    by_cases zero : (quickEntry row (cols[j.val]?.getD 0)).2 = 0
    · simp only [zero,ite_true]
    · simp only [zero,ite_false]
      congr 1
      rw [ih (row+1) _ (by simp [List.length_eraseIdx,len,j.isLt])]
      congr 1
      funext i c
      simp [Matrix.submatrix,get_erased cols n len j c,Nat.add_comm,Nat.add_left_comm]

def fast (t : Mask) (i : Fin 6) (c : Fin 12) : Poly :=
  expand 6 0 (columns t i c.val)

theorem fast_eq (t : Mask) (i : Fin 6) (c : Fin 12) :
    fast t i c = coefficient t i c.val := by
  rw [fast,expand_spec 6 0 _ (by simp [columns]),coefficient]
  congr 1
  funext a b
  have small : column t b < 12 := by unfold column; split <;> omega
  simp only [Nat.zero_add,columns,List.getElem?_ofFn]
  by_cases eq : b = i
  · subst b
    simp [quickEntry_spec,Matrix.updateCol_self]
  · simp [eq,Matrix.updateCol_ne,symbolic,quickEntry_spec a (⟨column t b,small⟩ : Fin 12)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_checked (t : Mask) : ∀ i, resident t i = false → ∀ c : Fin 12,
    coeffSign t i c = classify (fast t i c) := by
  fin_cases t <;> decide +kernel
theorem slots_realized (A : PrincipalGrowth.Square 6)
    (hA : PrincipalGrowth.PrincipalPositive 6 (-A)) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (Averaged4eRealization.pattern i j) (A i j))
    (r : Fin 6 → ℝ) (s t : Mask) (i : Fin 6) :
    Realized (fun a : Slot => coord (-A) r (resident a.1) a.2) (⟨.neg,t,i⟩ :: List.ofFn (fun j => (⟨classify (coefficient t i (column s j)),s,j⟩ : Term Slot))) := by
  let z := fun a : Slot => coord (-A) r (resident a.1) a.2
  let d := fun a : Mask => (basis (-A) (resident a)).det
  let v := magnitude A
  let p := fun j => coefficient t i (column s j)
  let tail := List.ofFn (fun j : Fin 6 =>
    ((⟨classify (p j),s,j⟩ : Term Slot),value v (p j)))
  have tailSigns : ∀ u ∈ tail, u.1.sign.Holds u.2 := by
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact classify_sound v (magnitude_pos A) _
  have total : (tail.map (fun u => u.2*z u.1.slot)).sum =
      ∑ j, value v (p j) * coord (-A) r (resident s) j := by
    simp only [tail,z,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  have dt : 0 < d t := basis_det_pos (-A) hA _
  let left : Term Slot × ℝ := (⟨.neg,t,i⟩,-d t)
  refine ⟨left :: tail,?_,?_,?_⟩
  · simp [tail,p,left]
  · simpa [List.forall_mem_cons,left,Sign.Holds,dt] using tailSigns
  · have h := signed_exchange A hA hd hs r s t i
    change -d t * z (t,i) + (tail.map (fun u => u.2*z u.1.slot)).sum = 0
    rw [total]
    simp only [p,d,z,v,neg_mul,← h,neg_add_cancel]

end Maths.SixSpeciesClassification.Averaged4eCoefficients
