import Maths.SixSpeciesClassification.ProfileAUVWSignedBasis

/-! Boolean sign implications used by the finite localization checks. A mixed
coefficient can supply either sign when its input is nonzero. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWSignEquation
open ProfileAUVWPolynomial

def Sign.flip : Sign → Sign
  | .pos => .neg | .neg => .pos | s => s

theorem flip_sound (s : Sign) {c : ℝ} (h : s.Holds c) : (Sign.flip s).Holds (-c) := by
  cases s <;> simp_all [Sign.flip,Sign.Holds]

structure Term (α : Type) where
  sign : Sign
  slot : α

/-- Flags in this file specify the sign of the input at a slot. -/
abbrev Flag (α : Type) := α × Bool

def holds {α : Type} (z : α → ℝ) (l : Flag α) : Prop :=
  if l.2 then 0 < z l.1 else z l.1 < 0

def possible {α : Type} (t : Term α) : List (Flag α) :=
  match t.sign with
  | .zero => []
  | .pos => [(t.slot,true)]
  | .neg => [(t.slot,false)]
  | .mixed => [(t.slot,true),(t.slot,false)]

def forcedOpposite {α : Type} (t : Term α) : List (Flag α) :=
  match t.sign with
  | .pos => [(t.slot,false)]
  | .neg => [(t.slot,true)]
  | _ => []

theorem possible_of_pos {α : Type} (z : α → ℝ) (t : Term α) {c : ℝ}
    (hc : t.sign.Holds c) (hp : 0 < c*z t.slot) : ∃ l ∈ possible t, holds z l := by
  rcases t with ⟨s,a⟩
  cases s <;> simp_all [possible,holds,Sign.Holds,mul_pos_iff] <;> grind

theorem neg_of_forced {α : Type} (z : α → ℝ) (t : Term α) {c : ℝ}
    (hc : t.sign.Holds c) {l : Flag α} (hl : l ∈ forcedOpposite t) (hz : holds z l) :
    c*z t.slot < 0 := by
  obtain ⟨s,a⟩ := t
  cases s <;> simp_all [forcedOpposite,holds,Sign.Holds,mul_neg_iff]

/-- A selected strict negative term of a zero sum forces one of the
possible positive flags in the same row. -/
theorem compensated {α : Type} (z : α → ℝ) (terms : List (Term α × ℝ))
    (signs : ∀ u ∈ terms, u.1.sign.Holds u.2)
    (zero : (terms.map (fun u => u.2*z u.1.slot)).sum = 0)
    (l : Flag α) (must : l ∈ terms.flatMap (fun u => forcedOpposite u.1)) (neg : holds z l) :
    ∃ h ∈ terms.flatMap (fun u => possible u.1), holds z h := by
  obtain ⟨u,hu,hul⟩ := List.mem_flatMap.mp must
  have loss := neg_of_forced z u.1 (signs u hu) hul neg
  by_contra! none
  have nonpos (e) (he : e ∈ terms) : e.2*z e.1.slot ≤ 0 := by
    by_contra! pos
    obtain ⟨h,hh,hit⟩ := possible_of_pos z e.1 (signs e he) pos
    exact none h (List.mem_flatMap.mpr ⟨e,he,hh⟩) hit
  have strict : (terms.map (fun u => u.2*z u.1.slot)).sum < 0 := by
    conv_lhs => rw [← List.ofFn_get terms,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_neg'
    · intro i _
      exact nonpos _ (List.get_mem terms i)
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
      exact ⟨i,Finset.mem_univ _,by simpa only [Function.comp_apply,hi] using loss⟩
  exact (ne_of_lt strict) zero

def Realized {α : Type} (z : α → ℝ) (row : List (Term α)) : Prop :=
  ∃ terms : List (Term α × ℝ), terms.map Prod.fst = row ∧
    (∀ t ∈ terms, t.1.sign.Holds t.2) ∧ (terms.map (fun u => u.2*z u.1.slot)).sum = 0

def Term.reverse {α : Type} (t : Term α) : Term α := ⟨Sign.flip t.sign,t.slot⟩

theorem Realized.reverse {α : Type} {z : α → ℝ} {row : List (Term α)}
    (h : Realized z row) : Realized z (row.map Term.reverse) := by
  obtain ⟨terms,rfl,signs,zero⟩ := h
  let f := fun u : Term α × ℝ => (u.1.reverse,-u.2)
  refine ⟨terms.map f,by simp [f,List.map_map,Function.comp_def],?_,?_⟩
  · intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact flip_sound _ (signs _ he)
  · have hneg (xs : List ℝ) : (xs.map Neg.neg).sum = -xs.sum := by
      induction xs with
      | nil => simp
      | cons a xs ih => simp [ih,add_comm]
    have eq := hneg (terms.map (fun u => u.2*z u.1.slot))
    simpa [f,Term.reverse,List.map_map,Function.comp_def,neg_mul,zero] using eq

theorem Realized.implication {α : Type} {z : α → ℝ} {row : List (Term α)} (h : Realized z row)
    (l : Flag α) (must : l ∈ row.flatMap forcedOpposite) (neg : holds z l) :
    ∃ t ∈ row.flatMap possible, holds z t := by
  obtain ⟨terms,rfl,signs,zero⟩ := h
  rw [List.flatMap_map] at must ⊢
  exact compensated z terms signs zero l must neg

open ProfileAUVWSignedBasis ProfileAUVWBasis ProfileAUVWRealization ProfileAUVWMixtures

abbrev Slot := Mask × Fin 6

def slots (k : Relative) (s t : Mask) (i : Fin 6) (other : Option Mask) : List (Term Slot) :=
  let head : Term Slot := ⟨.neg,t,i⟩
  let tail := List.ofFn (fun j : Fin 6 =>
    let c := column s j
    let p := match other with
      | none => coefficient k t i c
      | some b => difference k t b i c
    (⟨classify p,s,j⟩ : Term Slot))
  head :: (match other with | none => tail | some b => ⟨.pos,b,i⟩ :: tail)

theorem slots_realized (k : Relative) (A : PrincipalGrowth.Square 6)
    (hA : PrincipalGrowth.PrincipalPositive 6 (-A)) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (display k i j) (A i j))
    (r : Fin 6 → ℝ) (s t : Mask) (i : Fin 6) (other : Option Mask) :
    Realized (fun a : Slot => coord (-A) r (resident a.1) a.2) (slots k s t i other) := by
  let z := fun a : Slot => coord (-A) r (resident a.1) a.2
  let d := fun a : Mask => (basis (-A) (resident a)).det
  let v := magnitude A
  let p := fun j => match other with
    | none => coefficient k t i (column s j)
    | some b => difference k t b i (column s j)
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
  cases ho : other with
  | none =>
    refine ⟨left :: tail,?_,?_,?_⟩
    · simp [slots,tail,p,ho,left]
    · simpa [List.forall_mem_cons,left,Sign.Holds,dt] using tailSigns
    · have h := signed_exchange k A hA hd hs r s t i
      change -d t * z (t,i) + (tail.map (fun u => u.2*z u.1.slot)).sum = 0
      rw [total]
      simp only [p,ho,d,z,v,neg_mul,← h,neg_add_cancel]
  | some b =>
    let right : Term Slot × ℝ := (⟨.pos,b,i⟩,d b)
    have db : 0 < d b := basis_det_pos (-A) hA _
    refine ⟨left :: right :: tail,?_,?_,?_⟩
    · simp [slots,tail,p,ho,left,right]
    · simpa [List.forall_mem_cons,left,right,Sign.Holds,dt,db] using tailSigns
    · change -d t * z (t,i) + (d b * z (b,i) + (tail.map (fun u => u.2*z u.1.slot)).sum) = 0
      rw [total]
      simp only [p,ho,difference_value,sub_mul,Finset.sum_sub_distrib,v,d,z,
        ← signed_exchange k A hA hd hs r]
      ring

end Maths.SixSpeciesClassification.ProfileAUVWSignEquation
