import Maths.SixSpeciesClassification.CondensedMonomial
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-! Check a sparse injection of product occurrences into one or two
products. The checker only enumerates the source. It locates a target
occurrence by one index per factor. Occurrences are distinguished even
if they have equal monomials. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.Match

abbrev Slot := List Nat
abbrev Entry := Slot × Mon

/-- A row consists of the chosen term indices and their concatenated monomial. -/
def extend (rs : List Entry) (mi : Mon × Nat) : List Entry :=
  rs.map fun sm => (mi.2 :: sm.1, mi.1 ++ sm.2)

def rows : List Poly → List Entry
  | [] => [([],[])]
  | p :: f => p.zipIdx.flatMap (extend (rows f))

def tag (i : Nat) (rs : List Entry) : List Entry :=
  rs.map fun sm => (i :: sm.1, sm.2)

def targets (P Q : List Poly) : List Entry :=
  tag 0 (rows P) ++ tag 1 (rows Q)

def select : List Poly → Slot → Option Mon
  | [], [] => some []
  | p :: f, i :: s => do return (← p[i]?) ++ (← select f s)
  | _, _ => none

def pick (P Q : List Poly) : Slot → Option Mon
  | 0 :: s => select P s
  | 1 :: s => select Q s
  | _ => none

theorem select_mem {f : List Poly} {s : Slot} {m : Mon} (h : select f s = some m) :
    (s,m) ∈ rows f := by
  induction f generalizing s m with
  | nil =>
    cases s <;> simp [select,rows] at *
    exact h
  | cons p f ih =>
    cases s with
    | nil => simp [select] at h
    | cons i s =>
      cases hp : p[i]? with
      | none => simp [select,hp] at h
      | some a =>
        cases ht : select f s with
        | none => simp [select,hp,ht] at h
        | some b =>
          simp [select,hp,ht] at h
          subst m
          refine List.mem_flatMap.mpr ⟨(a,i),List.mk_mem_zipIdx_iff_getElem?.mpr hp,?_⟩
          exact List.mem_map.mpr ⟨(s,b),ih ht,rfl⟩

theorem pick_mem {P Q : List Poly} {s : Slot} {m : Mon} (h : pick P Q s = some m) :
    (s,m) ∈ targets P Q := by
  cases s with
  | nil => simp [pick] at h
  | cons i s =>
    match i with
    | 0 => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(s,m),select_mem h,rfl⟩))
    | 1 => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(s,m),select_mem h,rfl⟩))
    | i+2 => simp [pick] at h

def checkRows (P Q : List Poly) : List Entry → List Slot → Bool
  | [], [] => true
  | (_,m) :: a, s :: ss =>
    (match pick P Q s with
      | some n => m.isPerm n
      | none => false) && checkRows P Q a ss
  | _, _ => false

def accepts (S P Q : List Poly) (ss : List Slot) : Bool :=
  decide ss.Nodup && checkRows P Q (rows S) ss

noncomputable section

def weight (x : Nat → ℝ) (e : Entry) : ℝ := mon x e.2

theorem sum_extend (x : Nat → ℝ) (rs : List Entry) (a : List (Mon × Nat)) :
    ((a.flatMap (extend rs)).map (weight x)).sum =
      ev x (a.map Prod.fst) * (rs.map (weight x)).sum := by
  induction a with
  | nil => simp [ev]
  | cons mi a ih =>
    have hh : ((extend rs mi).map (weight x)).sum =
        mon x mi.1 * (rs.map (weight x)).sum := by
      rw [← List.sum_map_mul_left]
      simp only [extend,List.map_map,Function.comp_def,weight,mon,List.map_append,List.prod_append]
    rw [List.flatMap_cons,List.map_append,List.sum_append,hh,ih]
    simp [ev,add_mul]

theorem sum_rows (x : Nat → ℝ) (f : List Poly) :
    ((rows f).map (weight x)).sum = value x f := by
  induction f with
  | nil => simp [rows,weight,mon,value]
  | cons p f ih =>
    rw [rows,sum_extend,List.zipIdx_map_fst,ih]
    simp [value]

theorem sum_targets (x : Nat → ℝ) (P Q : List Poly) :
    ((targets P Q).map (weight x)).sum = value x P + value x Q := by
  have h (i : Nat) (rs : List Entry) : (tag i rs).map (weight x) = rs.map (weight x) := by
    simp only [tag,List.map_map]
    rfl
  rw [targets,List.map_append,List.sum_append,h,h,sum_rows,sum_rows]

theorem extract (x : Nat → ℝ) {P Q : List Poly} {rs : List Entry} {ss : List Slot}
    (h : checkRows P Q rs ss = true) :
    ∃ used : List Entry, used.map Prod.fst = ss ∧ used ⊆ targets P Q ∧
      rs.map (weight x) = used.map (weight x) := by
  induction rs generalizing ss with
  | nil =>
    cases ss with
    | nil => exact ⟨[],rfl,List.nil_subset _,rfl⟩
    | cons => simp [checkRows] at h
  | cons e a ih =>
    obtain ⟨k,m⟩ := e
    cases ss with
    | nil => simp [checkRows] at h
    | cons s ss =>
      cases hp : pick P Q s with
      | none => simp [checkRows,hp] at h
      | some n =>
        simp only [checkRows,hp,Bool.and_eq_true,List.isPerm_iff] at h
        obtain ⟨used,eq,sub,w⟩ := ih h.2
        refine ⟨(s,n)::used,by rw [List.map_cons,eq],List.cons_subset.mpr ⟨pick_mem hp,sub⟩,?_⟩
        rw [List.map_cons,List.map_cons,w]
        exact congrArg (· :: used.map (weight x)) ((h.1.map x).prod_eq)

theorem le_add {S P Q : List Poly} (ss : List Slot) (h : accepts S P Q ss = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) :
    value x S ≤ value x P + value x Q := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨used,eq,sub,w⟩ := extract x h.2
  have nd : used.Nodup := List.Nodup.of_map Prod.fst (eq.symm ▸ h.1)
  obtain ⟨a,perm,sl⟩ := nd.subperm sub
  rw [← sum_rows,← sum_targets,w,← (perm.map (weight x)).sum_eq]
  apply (sl.map (weight x)).sum_le_sum
  intro r hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  change 0 ≤ mon x e.2
  generalize e.2 = m
  induction m with
  | nil => simp [mon]
  | cons i m ih =>
    rw [mon,List.map_cons,List.prod_cons]
    exact mul_nonneg (hx i) ih

theorem le {S P : List Poly} (ss : List Slot) (h : accepts S P [[]] ss = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : value x S ≤ value x P := by
  simpa only [show value x [[]] = 0 by simp [value,ev],add_zero] using le_add ss h x hx

end
end Maths.SixSpeciesClassification.CondensedReturns.Match
