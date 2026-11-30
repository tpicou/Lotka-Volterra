import Maths.SixSpeciesClassification.Averaged4eInterpretation

namespace Maths.SixSpeciesClassification.FamilyFaceOrders
open FamilyFaceGeometry Averaged4eInterpretation ProfileAUVWMixtures ProfileAUVWClauses
open ProfileAUVWInterpretation (Witness)
noncomputable section
variable {P : Type} [Family P]

abbrev Endpt := Option Mask

def presentAt (rate : Bool) (i : Fin 6) : Endpt → Bool
  | none => false
  | some s => resident s i != rate

def amount (p : P) (rate : Bool) (i : Fin 6) : Endpt → ℝ
  | none => 0
  | some s => if presentAt rate i (some s) then coordAt p s i else 0

def physicalPop (p : P) (s : Mask) (i : Fin 6) :=
  amount p false i (some s)

theorem pop_eq (p : P) (hp : Good p) (s : Mask) (i : Fin 6) :
    physicalPop p s i = ProfileAFormalFaces.formalFace (matrix p) (intrinsic p) (cell s) i := by
  rw [cell_apply,population_eq p hp]
  cases h : resident s i <;> simp [physicalPop,amount,presentAt,h]

theorem growth_eq (p : P) (hp : Good p) (s : Mask) (i : Fin 6) :
    amount p true i (some s) = intrinsic p i + ∑ j, matrix p i j * physicalPop p s j := by
  simp_rw [pop_eq p hp]
  change _ = ProfileAFormalFaces.formalRate (matrix p) (intrinsic p) (cell s) i
  rw [cell_apply,rate_eq p hp]
  cases h : resident s i <;> simp [amount,presentAt,rate,h]

def valueAt (p : P) (s t : Mask) (i : Fin 6) (k : Fin 7) : ℝ :=
  if k.val = 0 then amount p true i (some t) - amount p true i (some s)
  else let j := Fin.ofNat 6 (k.val-1)
       matrix p i j * (physicalPop p s j - physicalPop p t j)

theorem row_zero (p : P) (hp : Good p) (s t : Mask) (i : Fin 6) :
    ∑ k, valueAt p s t i k = 0 := by
  rw [Fin.sum_univ_succ]
  have tail (j : Fin 6) : valueAt p s t i j.succ =
      matrix p i j * (physicalPop p s j - physicalPop p t j) := by
    simp [valueAt,Fin.succ]
  simp_rw [tail,mul_sub,Finset.sum_sub_distrib]
  change (amount p true i (some t) - amount p true i (some s)) + _ = 0
  rw [growth_eq p hp,growth_eq p hp]
  ring

/-- An atom code for a strict comparison. Code 8193 denotes false. -/
def gtCode (d : Bool) (i : Fin 6) (s t : Endpt) : Nat :=
  if s = t then 8193 else
  match (s.filter (fun x => presentAt d i (some x))), (t.filter (fun x => presentAt d i (some x))) with
  | none, none => 8193
  | some x, none => (flag x i true).code
  | none, some y => (flag y i false).code
  | some x, some y => 10001 + (((if d then 6 else 0)+i.val)*64+x.val)*64+y.val

def truth (switch : Fin 6 → Bool) (p : P) (w : Witness) (code : Nat) : Prop :=
  if code < 8193 then interp p w (decode code)
  else if 9001 ≤ code ∧ code < 9007 then switch (Fin.ofNat 6 (code-9001)) = true
  else if 10001 ≤ code then
    let k := code-10001
    let i := Fin.ofNat 6 (k/4096)
    let s := Fin.ofNat 64 (k/64)
    let t := Fin.ofNat 64 k
    amount p (decide (6 ≤ k/4096)) i (some t) < amount p (decide (6 ≤ k/4096)) i (some s)
  else False

theorem truth_old (switch : Fin 6 → Bool) (p : P) (w : Witness) (a : Atom) :
    truth switch p w a.code ↔ interp p w a := by
  have small : a.code < 8193 := by cases a <;> simp [Atom.code] <;> (first | omega | split <;> omega)
  simp [truth,small,decode_code]

@[simp] theorem truth_bottom (switch : Fin 6 → Bool) (p : P) (w : Witness) : ¬truth switch p w 8193 := by
  simp [truth]

theorem truth_switch (switch : Fin 6 → Bool) (p : P) (w : Witness) (i : Fin 6) :
    truth switch p w (9001+i.val) ↔ switch i = true := by
  fin_cases i <;> rfl

private theorem truth_pair (switch : Fin 6 → Bool) (p : P) (w : Witness) (d : Bool)
    (i : Fin 6) (s t : Mask) :
    truth switch p w (10001+(((if d then 6 else 0)+i.val)*64+s.val)*64+t.val) ↔
    amount p d i (some t) < amount p d i (some s) := by
  let base := (((if d then 6 else 0)+i.val)*64+s.val)*64+t.val
  have decodeI : Fin.ofNat 6 (base/4096) = i := by
    apply Fin.ext; cases d <;> simp [base,Fin.ofNat] <;> omega
  have decodeS : Fin.ofNat 64 (base/64) = s := by
    apply Fin.ext; cases d <;> simp [base,Fin.ofNat] <;> omega
  have decodeT : Fin.ofNat 64 base = t := by
    apply Fin.ext; cases d <;> simp [base,Fin.ofNat]
  have decodeD : decide (6 ≤ base/4096) = d := by
    cases d <;> simp [base] <;> omega
  rw [Nat.add_assoc 10001 _ t.val]
  change truth switch p w (10001+base) ↔ _
  simp only [truth,show ¬10001+base < 8193 by omega,show ¬10001+base < 9007 by omega,
    and_false,ite_false,show 10001 ≤ 10001+base by omega,ite_true,Nat.add_sub_cancel_left,
    decodeD,decodeS,decodeT,decodeI]

theorem truth_gt (switch : Fin 6 → Bool) (p : P) (hp : Good p) (w : Witness)
    (d : Bool) (i : Fin 6) (s t : Endpt) :
    truth switch p w (gtCode d i s t) ↔ amount p d i t < amount p d i s := by
  by_cases e : s = t
  · subst t; simp [gtCode]
  · cases s with
    | none =>
      cases t with
      | none => exact False.elim (e rfl)
      | some t =>
        cases h : presentAt d i (some t) <;>
          simp [gtCode,Option.filter,amount,h,truth_old,interp_flag p hp]
    | some s =>
      cases t with
      | none =>
        cases h : presentAt d i (some s) <;>
          simp [gtCode,Option.filter,amount,h,truth_old,interp_flag p hp]
      | some t =>
        cases hs : presentAt d i (some s) <;> cases ht : presentAt d i (some t) <;>
          simp [gtCode,e,Option.filter,hs,ht,truth_old,interp_flag p hp,truth_pair,amount]

/-- The `reverse` flag selects the negative part of a row term. -/
def termCode (pattern : Fin 6 → Fin 6 → ProfileACanonical.ArcSign) (i : Fin 6) (s t : Mask) (rev : Bool) (k : Fin 7) : Nat :=
  let compare (d : Bool) (j : Fin 6) (a b : Mask) := if rev then gtCode d j (some b) (some a)
    else gtCode d j (some a) (some b)
  if k.val = 0 then compare true i t s else
    let j := Fin.ofNat 6 (k.val-1)
    let sign := pattern i j
    if sign = 1 then compare false j s t else if sign = 2 then compare false j t s else 8193

theorem term_spec (pattern : Fin 6 → Fin 6 → ProfileACanonical.ArcSign)
    (allowed : ∀ i j, pattern i j = 0 ∨ pattern i j = 1 ∨ pattern i j = 2)
    (switch : Fin 6 → Bool) (p : P) (hp : Good p)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (pattern i j) (matrix p i j))
    (w : Witness) (i : Fin 6) (s t : Mask) (rev : Bool) (k : Fin 7) :
    truth switch p w (termCode pattern i s t rev k) ↔
      if rev then valueAt p s t i k < 0 else 0 < valueAt p s t i k := by
  by_cases z : k.val = 0
  · cases rev <;> simp [termCode,valueAt,z,truth_gt switch p hp w]
  · simp only [termCode,valueAt,z,ite_false]
    generalize hj : Fin.ofNat 6 (k.val-1) = j
    have h := signs i j
    have cases' := allowed i j
    rcases cases' with h0 | h1 | h2
    · rw [h0, h.1 h0]
      cases rev <;> simp
    · rw [h1]
      have pos := h.2.1 h1
      cases rev <;> simp [truth_gt switch p hp w,physicalPop,mul_neg_iff,pos,not_lt_of_ge pos.le]
    · rw [h2]
      have neg := h.2.2 h2
      cases rev <;> simp [truth_gt switch p hp w,physicalPop,mul_pos_iff,mul_neg_iff,neg,not_lt_of_ge neg.le]

end

end Maths.SixSpeciesClassification.FamilyFaceOrders
