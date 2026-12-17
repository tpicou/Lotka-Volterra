import Maths.SixSpeciesClassification.Hybrid.WallFamily
import Maths.SixSpeciesClassification.Hybrid.WallMinors

/-! A finite family of determinant comparisons on the original box.
Repeated frame columns are harmless because their determinants vanish.
There is no need to decide analytically which subfamily will have positive
offset for the given realization. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorFaces
open Maths.Counterexample WallMinors
open ProfileACompactFlow (vectorField)
open ProfileAStateSupport (support)
noncomputable section

/-- An ordered selection of five columns of [I | -B], a sign reversal
and the species whose absence the comparison may exclude. -/
abbrev Frame := (Fin 5 → Fin 12) × Bool × Species

def source (B : Interaction) (j : Fin 12) : State :=
  if h : j.val < 6 then unitVec ⟨j.val,h⟩ else col (-B) ⟨j.val-6,by omega⟩

def base (B : Interaction) (a : Frame) : WallMinors.Square :=
  fun k j => Fin.lastCases 0 (fun u => source B (a.1 u) k) j

def sign (a : Frame) : ℝ := if a.2.1 then -1 else 1

def L (B : Interaction) (a : Frame) := value (base B a) (sign a)

def Valid (B : Interaction) (r : State) (a : Frame) : Prop :=
  0 < L B a (unitVec a.2.2) ∧
  (∀ j, j ≠ a.2.2 → L B a (unitVec j) ≤ 0) ∧
  0 < L B a r ∧ (∀ j, j ≠ a.2.2 → L B a (col (-B) j) ≤ 0)

def Allowed (B : Interaction) (r : State) (S : Face) : Prop :=
  ∀ a, Valid B r a → a.2.2 ∉ S →
    ¬ ∀ j, j ∉ S → j ≠ a.2.2 → L B a (unitVec j) = 0

/-- The active-support restriction expressed just in terms of strict signs.
On the other absent coordinates the nonpositive bound is already available,
so the additional check is whether there is any negative coefficient. -/
theorem sign_test (B : Interaction) (r : State) (S : Face) :
    Allowed B r S ↔ ∀ a, Valid B r a → a.2.2 ∉ S →
      ∃ j, j ∉ S ∧ j ≠ a.2.2 ∧ L B a (unitVec j) < 0 := by
  constructor
  · intro ok a v miss
    by_contra! fails
    exact ok a v miss fun j out ne => le_antisymm (v.2.1 j ne) (fails j out ne)
  · intro shield a v miss zero
    obtain ⟨j,out,ne,neg⟩ := shield a v miss
    exact neg.ne (zero j out ne)

theorem allowed_full (B : Interaction) (r : State) : Allowed B r Finset.univ :=
  fun a _ miss => (miss (Finset.mem_univ a.2.2)).elim

theorem domain {B : Interaction} {r U : State}
    (model : CompactBoxFlow.Model (vectorField B r) U) :
    Nonempty (WallFamily.Domain model (Allowed B r)) := by
  let A := {a : Frame // Valid B r a}
  let h : A → State := fun a => weights (base B a.val) (sign a.val)
  let i : A → Species := fun a => a.val.2.2
  have valid : WallFamily.Valid B r h i := by
    intro a
    obtain ⟨pos,others,delta,residual⟩ := a.property
    exact wall_hypotheses (base B a.val) (sign a.val) B r (i a)
      pos others delta residual
  have same : Allowed B r = WallFamily.Allowed h i := by
    funext S
    apply propext
    rw [WallFamily.allowed_iff_no_wall valid]
    exact ⟨fun ok a => ok a.val a.property, fun ok a v => ok ⟨a,v⟩⟩
  rw [same]
  exact WallFamily.exists_domain model valid

/-- This region can be used for a full-support trajectory even when its
initial state lies outside every comparison region. -/
theorem eventual_allowed {B : Interaction} {r U : State}
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (z : CompactBoxFlow.Box U) (start : support U z = Finset.univ) :
    ∃ D : WallFamily.Domain model (Allowed B r),
      ∀ᶠ t in Filter.atTop, model.flow t z ∈ D.K := by
  obtain ⟨D⟩ := domain model
  exact ⟨D,D.entry z (by rw [start]; exact allowed_full B r)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``sign_test, ``allowed_full, ``domain, ``eventual_allowed] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorFaces
