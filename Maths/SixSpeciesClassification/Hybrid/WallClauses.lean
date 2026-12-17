import Maths.SixSpeciesClassification.Hybrid.MinorLinks

/-! Check a collection of wall clauses with one common frame. The
determinant checks depend on the frame but not on the support mask.
A constant literal may be omitted only when it is false. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallClauses
open Maths.Counterexample
open Coverage.Points (Key)
open MinorLinks (Dictionary Binds Link test)
open MinorSigns (frameColumns unitCode interactionCode source strict)
open MinorFaces (Frame Allowed L)
open WallMinors (unitVec col)
open ProfileARowCertificates (maskFace)
open AveragedFamilyClauses (Literal holds)
noncomputable section

structure Bundle where
  frame : Frame
  offset : Link
  positive : Species → Link
  negative : Species → Link
  interaction : Species → Link

structure Row where
  mask : Fin 64
  clause : List Literal

def Active (v : Nat → Prop) (B : Interaction) (r : State) : Prop :=
  ∀ s : Fin 64, v (833 + s.val) → Allowed B r (maskFace s.val)

def link (key : Key) (t : Dictionary) (f : Frame) (j : Fin 13) (neg : Bool) (a : Link) : Bool :=
  MinorLinks.check key t (frameColumns f j) (if f.2.1 then !neg else neg) a

def checked (key : Key) (t : Dictionary) (b : Bundle) : Bool :=
  link key t b.frame 12 false b.offset &&
  (List.finRange 6).all fun j =>
    link key t b.frame (unitCode j) false (b.positive j) &&
    link key t b.frame (unitCode j) true (b.negative j) &&
    (decide (j = b.frame.2.2) || link key t b.frame (interactionCode j) false (b.interaction j))

structure Ready (b : Bundle) (v : Nat → Prop) (B : Interaction) (r : State) : Prop where
  offset : test v b.offset.id ↔ 0 < L B b.frame r
  positive : ∀ j, test v (b.positive j).id ↔ 0 < L B b.frame (unitVec j)
  negative : ∀ j, test v (b.negative j).id ↔ L B b.frame (unitVec j) < 0
  interaction : ∀ j, j ≠ b.frame.2.2 →
    (test v (b.interaction j).id ↔ 0 < L B b.frame (col (-B) j))

variable {key : Key} {t : Dictionary} {B : Interaction} {r : State}
    {v : Nat → Prop} {b : Bundle}

theorem link_sound (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : Binds t v B r) (f : Frame) (j : Fin 13) (neg : Bool) (a : Link)
    (ok : link key t f j neg a = true) :
    test v a.id ↔ strict (L B f (source B r j)) neg := by
  rw [MinorSigns.frame_value]
  refine (MinorLinks.check_sound diag fit bound _ _ _ ok).trans ?_
  cases rev : f.2.1 <;> simp [MinorFaces.sign,rev,MinorSigns.strict_reverse]

theorem checked_sound (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : Binds t v B r) (ok : checked key t b = true) :
    Ready b v B r := by
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true_iff,List.all_eq_true,List.mem_finRange,
    true_implies,decide_eq_true_eq] at ok
  obtain ⟨rhs,all⟩ := ok
  constructor
  · have h := link_sound diag fit bound _ _ _ _ rhs
    rw [MinorSigns.source_rhs] at h
    exact h
  · intro j
    have h := link_sound diag fit bound _ _ _ _ (all j).1.1
    rw [MinorSigns.source_unit] at h
    exact h
  · intro j
    have h := link_sound diag fit bound _ _ _ _ (all j).1.2
    rw [MinorSigns.source_unit] at h
    exact h
  · intro j ne
    have h := link_sound diag fit bound _ _ _ _ ((all j).2.resolve_left ne)
    rw [MinorSigns.source_interaction] at h
    exact h

def present (c : List Literal) (a : Link) (pol : Bool) : Bool :=
  if a.id = 0 then pol else if a.id = 1 then !pol else c.contains (a.id,pol)

def accepts (b : Bundle) (w : Row) : Bool :=
  w.clause.contains (833 + w.mask.val,false) &&
  decide (b.frame.2.2 ∉ maskFace w.mask.val) &&
  present w.clause b.offset false &&
  present w.clause (b.positive b.frame.2.2) false &&
  (List.finRange 6).all fun j =>
    decide (j = b.frame.2.2) ||
    (present w.clause (b.positive j) true &&
      present w.clause (b.interaction j) true &&
      (decide (j ∈ maskFace w.mask.val) || present w.clause (b.negative j) true))

def Satisfied (v : Nat → Prop) (w : Row) : Prop :=
  ∃ l ∈ w.clause, holds v l

private theorem absent {w : Row} (none : ¬ Satisfied v w) {a : Link} {pol : Bool}
    (ok : present w.clause a pol = true) :
    ¬ (if pol then test v a.id else ¬ test v a.id) := by
  by_cases zero : a.id = 0
  · cases pol <;> simp [present,test,zero] at ok ⊢
  by_cases one : a.id = 1
  · cases pol <;> simp [present,test,one] at ok ⊢
  rw [present,ite_eq_right zero,ite_eq_right one] at ok
  intro yes
  apply none
  refine ⟨(a.id,pol),List.contains_iff_mem.mp ok,?_⟩
  simpa only [holds,test,ite_eq_right zero,ite_eq_right one] using yes

theorem accepts_sound (ready : Ready b v B r) (active : Active v B r)
    (w : Row) (ok : accepts b w = true) : Satisfied v w := by
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true_iff,List.all_eq_true,
    List.mem_finRange,true_implies,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨listed,missing⟩,rhs⟩,trigger⟩,rest⟩ := ok
  by_contra none
  have marked : v (833 + w.mask.val) := by
    by_contra no
    exact none ⟨_,List.contains_iff_mem.mp listed,no⟩
  have others (j : Species) (ne : j ≠ b.frame.2.2) :
      L B b.frame (unitVec j) ≤ 0 :=
    le_of_not_gt fun pos => absent none ((rest j).resolve_left ne).1.1 ((ready.positive j).mpr pos)
  have columns (j : Species) (ne : j ≠ b.frame.2.2) :
      L B b.frame (col (-B) j) ≤ 0 :=
    le_of_not_gt fun pos => absent none ((rest j).resolve_left ne).1.2 ((ready.interaction j ne).mpr pos)
  refine active _ marked b.frame ⟨(ready.positive _).mp (not_not.mp (absent none trigger)),
    others,ready.offset.mp (not_not.mp (absent none rhs)),columns⟩ missing ?_
  intro j out ne
  have no := ((rest j).resolve_left ne).2.resolve_left out
  exact le_antisymm (others j ne)
    (le_of_not_gt fun neg => absent none no ((ready.negative j).mpr neg))

/-- Expensive signed links are checked once per frame, independently
of how many supports use the same comparison. -/
theorem group (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : Binds t v B r) (active : Active v B r)
    (links : checked key t b = true) {rows : List Row} (ok : rows.all (accepts b) = true) :
    ∀ w ∈ rows, Satisfied v w :=
  fun w mem => accepts_sound (checked_sound diag fit bound links) active w
    (List.all_eq_true.mp ok w mem)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``link_sound, ``checked_sound, ``accepts_sound, ``group] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallClauses
