import Maths.SixSpeciesClassification.Hybrid.MinorValues

/-! Propagate possible signs of determinants without assuming that any
optional interaction is present. Expanding one nonidentity column leaves
minors with one fewer nonidentity label. Any repeated label gives an
immediate zero. A proof can reuse the same sorted minor at several steps. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorSigns
open Maths.Counterexample
open scoped Matrix
open WallMinors (Square unitVec col)

/-- Multilinearity in an arbitrary position. No nonsingularity or
feasibility premise is needed. -/
theorem column_expansion (B : Interaction) (r : State) (c : Columns) (k : Species) :
    value B r c =
      ∑ i, value B r (Function.update c k (unitCode i)) * source B r (c k) i := by
  let X := matrix B r c
  have expand (v : State) : X.cramer v k = ∑ i, X.cramer (unitVec i) k * v i := by
    conv_lhs => rw [← Matrix.one_mulVec v]
    change X.cramer (fun j => ∑ i, (1 : Square) j i * v i) k = _
    rw [← Matrix.sum_cramer_apply]
    apply Finset.sum_congr rfl
    intro i _
    have scale : (fun j => (1 : Square) j i * v i) = v i • unitVec i := by
      funext j
      simp [unitVec,col,mul_comm]
    rw [scale,map_smul]
    simp [mul_comm]
  have update (j : Fin 13) :
      X.cramer (source B r j) k = value B r (Function.update c k j) := by
    rw [Matrix.cramer_apply,value,matrix_update]
  have e := expand (source B r (c k))
  rw [update,Function.update_eq_self] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  rw [← update,source_unit]

/-- Each field is permission for an actual sign. In particular the zero
field distinguishes weak information from a strict sign. -/
structure Choices where
  pos : Bool
  neg : Bool
  z : Bool
  deriving DecidableEq, Repr

namespace Choices

def onlyZero : Choices := ⟨false,false,true⟩
def onlyPos : Choices := ⟨true,false,false⟩
def onlyNeg : Choices := ⟨false,true,false⟩
def maybePos : Choices := ⟨true,false,true⟩
def maybeNeg : Choices := ⟨false,true,true⟩
def any : Choices := ⟨true,true,true⟩

def Holds (a : Choices) (x : ℝ) : Prop :=
  (0 < x → a.pos = true) ∧ (x < 0 → a.neg = true) ∧ (x = 0 → a.z = true)

theorem any_holds (x : ℝ) : any.Holds x := by simp [Holds,any]

theorem zero_iff (x : ℝ) : onlyZero.Holds x ↔ x = 0 := by
  simp only [Holds,onlyZero,Bool.false_eq_true,imp_false,not_lt,implies_true,and_true]
  exact le_antisymm_iff.symm

theorem pos_iff (x : ℝ) : onlyPos.Holds x ↔ 0 < x := by
  simp only [Holds,onlyPos,Bool.false_eq_true,imp_false,not_lt,implies_true,true_and]
  exact ⟨fun h => h.1.lt_of_ne' h.2,fun h => ⟨h.le,h.ne'⟩⟩

theorem neg_iff (x : ℝ) : onlyNeg.Holds x ↔ x < 0 := by
  simp only [Holds,onlyNeg,Bool.false_eq_true,imp_false,not_lt,implies_true,true_and]
  exact ⟨fun h => h.1.lt_of_ne h.2,fun h => ⟨h.le,h.ne⟩⟩

theorem nonneg_iff (x : ℝ) : maybePos.Holds x ↔ 0 ≤ x := by simp [Holds,maybePos]
theorem nonpos_iff (x : ℝ) : maybeNeg.Holds x ↔ x ≤ 0 := by simp [Holds,maybeNeg]

def reverse (a : Choices) : Choices := ⟨a.neg,a.pos,a.z⟩

def add (a b : Choices) : Choices :=
  ⟨a.pos || b.pos, a.neg || b.neg,
   (a.z && b.z) || ((a.pos && b.neg) || (a.neg && b.pos))⟩

def mul (a b : Choices) : Choices :=
  ⟨(a.pos && b.pos) || (a.neg && b.neg),
   (a.pos && b.neg) || (a.neg && b.pos), a.z || b.z⟩

variable {a b : Choices} {x y : ℝ}

theorem Holds.reverse (hx : a.Holds x) : a.reverse.Holds (-x) := by
  simp only [Holds,Choices.reverse,neg_pos,neg_lt_zero,neg_eq_zero]
  exact ⟨hx.2.1,hx.1,hx.2.2⟩

theorem Holds.mul (hx : a.Holds x) (hy : b.Holds y) : (a.mul b).Holds (x*y) := by
  simp only [Holds,Choices.mul,Bool.or_eq_true_iff,Bool.and_eq_true_iff]
  refine ⟨?_,?_,?_⟩
  · intro pos
    rcases mul_pos_iff.mp pos with ⟨p,q⟩ | ⟨p,q⟩
    · exact Or.inl ⟨hx.1 p,hy.1 q⟩
    · exact Or.inr ⟨hx.2.1 p,hy.2.1 q⟩
  · intro neg
    rcases mul_neg_iff.mp neg with ⟨p,q⟩ | ⟨p,q⟩
    · exact Or.inl ⟨hx.1 p,hy.2.1 q⟩
    · exact Or.inr ⟨hx.2.1 p,hy.1 q⟩
  · intro zero
    exact (mul_eq_zero.mp zero).imp hx.2.2 hy.2.2

/-- An exact cancellation needs opposite strict signs, unless both
summands are already zero. -/
theorem Holds.add (hx : a.Holds x) (hy : b.Holds y) : (a.add b).Holds (x+y) := by
  simp only [Holds,Choices.add,Bool.or_eq_true_iff,Bool.and_eq_true_iff]
  refine ⟨?_,?_,?_⟩
  · intro pos
    by_cases p : 0 < x
    · exact Or.inl (hx.1 p)
    · exact Or.inr (hy.1 (by linarith))
  · intro neg
    by_cases p : x < 0
    · exact Or.inl (hx.2.1 p)
    · exact Or.inr (hy.2.1 (by linarith))
  · intro zero
    rcases lt_trichotomy x 0 with p|p|p
    · exact Or.inr (Or.inr ⟨hx.2.1 p,hy.1 (by linarith)⟩)
    · exact Or.inl ⟨hx.2.2 p,hy.2.2 (by linarith)⟩
    · exact Or.inr (Or.inl ⟨hx.1 p,hy.2.1 (by linarith)⟩)

def collect : {n : ℕ} → (Fin n → Choices) → Choices
  | 0, _ => onlyZero
  | _ + 1, f => (f 0).add (collect (fun i => f i.succ))

theorem collect_holds {n : ℕ} (f : Fin n → Choices) (v : Fin n → ℝ)
    (h : ∀ i, (f i).Holds (v i)) : (collect f).Holds (∑ i, v i) := by
  induction n with
  | zero =>
    rw [collect,zero_iff]
    simp
  | succ n ih =>
    rw [collect,Fin.sum_univ_succ]
    exact (h 0).add (ih (fun i => f i.succ) (fun i => v i.succ) fun i => h i.succ)

def step (cofactor coefficient : Species → Choices) : Choices :=
  collect (fun i => (cofactor i).mul (coefficient i))

/-- One determinant expansion step with independently optional entries. -/
theorem step_holds (B : Interaction) (r : State) (c : Columns) (k : Species)
    (cofactor coefficient : Species → Choices)
    (smaller : ∀ i, (cofactor i).Holds (value B r (Function.update c k (unitCode i))))
    (entrySign : ∀ i, (coefficient i).Holds (source B r (c k) i)) :
    (step cofactor coefficient).Holds (value B r c) := by
  rw [column_expansion B r c k]
  exact collect_holds (fun i => (cofactor i).mul (coefficient i)) _
    (fun i => (smaller i).mul (entrySign i))

theorem sorted_holds (B : Interaction) (r : State) (c d : Columns)
    (p : Species → Species) (inj : Function.Injective p) (arranged : ∀ j, c j = d (p j))
    (ordered : Monotone d) (bound : a.Holds (value B r d)) :
    (if flip c then a.reverse else a).Holds (value B r c) := by
  rw [sorted_positions B r c d p inj arranged ordered,parity]
  by_cases odd : inversions c % 2 = 1
  · simpa [flip,odd] using bound.reverse
  · simpa [flip,odd] using bound

theorem repeated_holds (B : Interaction) (r : State) (c : Columns) {i j : Species}
    (ne : i ≠ j) (eq : c i = c j) : onlyZero.Holds (value B r c) :=
  (zero_iff _).mpr (repeated B r c ne eq)

theorem units_holds (B : Interaction) (r : State) : onlyPos.Holds (value B r unitCode) := by
  rw [pos_iff,value,matrix_units,Matrix.det_one]
  exact zero_lt_one

theorem unit_entry (B : Interaction) (r : State) (i j : Species) :
    (if i = j then onlyPos else onlyZero).Holds (source B r (unitCode j) i) := by
  rw [source_unit]
  by_cases eq : i = j
  · simp [eq,pos_iff,unitVec,col,Matrix.one_apply]
  · simp [eq,zero_iff,unitVec,col]

/-- The sign of an interaction is reversed in the determinant alphabet.
For a deleted interaction either weak sign accepts the resulting zero. -/
theorem interaction_entry (B : Interaction) (r : State) (i j : Species)
    (original : a.Holds (B i j)) :
    a.reverse.Holds (source B r (interactionCode j) i) := by
  rw [source_interaction]
  exact original.reverse

end Choices

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``column_expansion, ``Choices.any_holds, ``Choices.zero_iff, ``Choices.pos_iff, ``Choices.neg_iff, ``Choices.nonneg_iff, ``Choices.nonpos_iff, ``Choices.Holds.reverse, ``Choices.Holds.mul, ``Choices.Holds.add, ``Choices.collect_holds, ``Choices.step_holds, ``Choices.sorted_holds, ``Choices.repeated_holds, ``Choices.units_holds, ``Choices.unit_entry, ``Choices.interaction_entry] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.MinorSigns
