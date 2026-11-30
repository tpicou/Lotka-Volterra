import Maths.SixSpeciesClassification.ProfileAUVWPolynomial
import Maths.SixSpeciesClassification.ProfileAUVWMixtures

/-! Integer-polynomial signs of each column in a displayed basis-exchange
identity and of differences of two such identities. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWSignedBasis
open Matrix ProfileAUVWRealization ProfileAUVWMixtures ProfileAUVWPolynomial ProfileAUVWBasis

def entry (k : Relative) (i j : Fin 6) : Entry :=
  if i = j then ([],1)
  else if display k i j = 0 then ([],0)
  else ([6*i.val+j.val], if display k i j = 1 then -1 else 1)

def columnEntry (k : Relative) (i : Fin 6) (c : Nat) : Entry :=
  if c < 6 then ([],if i.val = c then 1 else 0) else entry k i (Fin.ofNat 6 (c-6))

def column (s : Mask) (j : Fin 6) : Nat := if resident s j then 6+j.val else j.val

def symbolic (k : Relative) (s : Mask) : Matrix (Fin 6) (Fin 6) Entry :=
  fun i j => columnEntry k i (column s j)

def coefficient (k : Relative) (t : Mask) (i : Fin 6) (c : Nat) : Poly :=
  detPoly ((symbolic k t).updateCol i (fun a => columnEntry k a c))

def difference (k : Relative) (a b : Mask) (i : Fin 6) (c : Nat) : Poly :=
  add (coefficient k a i c) (mulTerm ([], -1) (coefficient k b i c))

noncomputable def magnitude (A : PrincipalGrowth.Square 6) (n : Nat) : ℝ :=
  let x := A (Fin.ofNat 6 (n/6)) (Fin.ofNat 6 n)
  if x = 0 then 1 else |x|

theorem magnitude_pos (A : PrincipalGrowth.Square 6) (n : Nat) : 0 < magnitude A n := by
  dsimp only [magnitude]
  split <;> simp_all

theorem entry_value (k : Relative) (A : PrincipalGrowth.Square 6) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (display k i j) (A i j)) (i j : Fin 6) :
    entryValue (magnitude A) (entry k i j) = -A i j := by
  have index : Fin.ofNat 6 ((6*i.val+j.val)/6) = i ∧ Fin.ofNat 6 (6*i.val+j.val) = j := by
    constructor <;> apply Fin.ext <;> change _ % 6 = _ <;> omega
  have mag : magnitude A (6*i.val+j.val) = if A i j = 0 then 1 else |A i j| := by
    dsimp only [magnitude]
    rw [index.1,index.2]
  by_cases eq : i = j
  · subst j
    simp [entry,entryValue,monoValue,hd]
  · have sign := hs i j
    by_cases zero : display k i j = 0
    · simp [entry,eq,zero,entryValue,sign.1 zero]
    · by_cases pos : display k i j = 1
      · have h := sign.2.1 pos
        simp [entry,eq,pos,entryValue,monoValue,mag,h.ne',abs_of_pos h]
      · have h2 : display k i j = 2 := by
          have all : ∀ k i j, display k i j = 0 ∨ display k i j = 1 ∨ display k i j = 2 := by
            intro k; cases k <;> decide
          exact ((all k i j).resolve_left zero).resolve_left pos
        have h := sign.2.2 h2
        simp [entry,eq,zero,pos,entryValue,monoValue,mag,h.ne,abs_of_neg h]

theorem column_value (k : Relative) (A : PrincipalGrowth.Square 6) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (display k i j) (A i j))
    (s : Mask) (i j : Fin 6) : entryValue (magnitude A) (columnEntry k i (column s j)) =
      basis (-A) (resident s) i j := by
  cases mem : resident s j
  · by_cases eq : i = j <;> simp [column,columnEntry,mem,basis,j.isLt,eq,Fin.val_inj,monoValue,entryValue]
  · simp [column,mem,basis,columnEntry,entry_value k A hd hs]

theorem coefficient_value (k : Relative) (A : PrincipalGrowth.Square 6) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (display k i j) (A i j))
    (s t : Mask) (i j : Fin 6) :
    value (magnitude A) (coefficient k t i (column s j)) =
      ((basis (-A) (resident t)).updateCol i (fun a => basis (-A) (resident s) a j)).det := by
  rw [coefficient,value_detPoly]
  congr 1
  ext a b
  by_cases eq : b = i
  · subst b
    simp [column_value k A hd hs]
  · simp [updateCol_ne eq,Matrix.map_apply,symbolic,column_value k A hd hs]

theorem signed_exchange (k : Relative) (A : PrincipalGrowth.Square 6)
    (hA : PrincipalGrowth.PrincipalPositive 6 (-A)) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (display k i j) (A i j))
    (r : Fin 6 → ℝ) (s t : Mask) (i : Fin 6) :
    (basis (-A) (resident t)).det * coord (-A) r (resident t) i =
      ∑ j, value (magnitude A) (coefficient k t i (column s j)) * coord (-A) r (resident s) j := by
  simp only [coefficient_value k A hd hs]
  exact exchange (-A) hA r _ _ i

theorem difference_value (v : Nat → ℝ) (k : Relative) (a b : Mask) (i : Fin 6) (c : Nat) :
    value v (difference k a b i c) = value v (coefficient k a i c) - value v (coefficient k b i c) := by
  simp [difference,value_add,value_mulTerm,entryValue,monoValue,sub_eq_add_neg]

end Maths.SixSpeciesClassification.ProfileAUVWSignedBasis
