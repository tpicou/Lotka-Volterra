import Maths.SixSpeciesClassification.Hybrid.LogWall

/-! Finite families of logarithmic barriers. The same closed subset of
the original compact box works simultaneously on all allowed faces.
The guard restricts the active supports, without changing the formal
feasibility of a prefix blocker. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallFamily
open Maths.Counterexample
open Set Filter
open CompactBoxFlow (Box)
open ProfileAStateSupport (support mem_support)
open ProfileACompactFlow (vectorField)
noncomputable section

def ValidSingle (B : Interaction) (r h : State) (i : Species) : Prop :=
  0 < h i ∧ (∀ j, i ≠ j → h j ≤ 0) ∧ 0 < LogWall.offset r h ∧
    ∀ k, k ≠ i → 0 ≤ LogWall.column B h k

def Valid {α : Type*} (B : Interaction) (r : State) (h : α → State) (i : α → Species) : Prop :=
  ∀ a, ValidSingle B r (h a) (i a)

def Allowed {α : Type*} (h : α → State) (i : α → Species) (S : Face) : Prop :=
  ∀ a, (∀ j, h a j < 0 → j ∈ S) → i a ∈ S

variable {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (vectorField B r) U}

/-- Interface for restricting a compact-chain argument. A state on an
allowed support eventually enters K even if its initial value is outside. -/
structure Domain {B : Interaction} {r U : State}
    (model : CompactBoxFlow.Model (vectorField B r) U) (good : Face → Prop) where
  K : Set (Box U)
  closed : IsClosed K
  forward : ∀ t ≥ 0, MapsTo (model.flow t) K K
  seen : ∀ z ∈ K, good (support U z)
  entry : ∀ z : Box U, good (support U z) → ∀ᶠ t in atTop, model.flow t z ∈ K

theorem support_flow (model : CompactBoxFlow.Model (vectorField B r) U)
    (z : Box U) (t : ℝ) (ht : 0 ≤ t) :
    support U (model.flow t z) = support U z := by
  ext j
  rw [mem_support,mem_support]
  have same := CompletePathSupport.flow_zero_iff B r U model j t ht z
  exact ⟨fun pos => (z.property.1 j).lt_of_ne' (fun h => pos.ne' (same.mpr h)),
    fun pos => ((model.flow t z).property.1 j).lt_of_ne' (fun h => pos.ne' (same.mp h))⟩

namespace Domain
variable {good : Face → Prop} (D : Domain model good)

theorem entry_iff (z : Box U) :
    (∀ᶠ t in atTop, model.flow t z ∈ D.K) ↔ good (support U z) := by
  refine ⟨?_,D.entry z⟩
  intro hit
  obtain ⟨t,ht,mem⟩ := ((eventually_ge_atTop (0 : ℝ)).and hit).exists
  have visible := D.seen _ mem
  rwa [support_flow model z t ht] at visible

theorem contains_hull {A : Set (Box U)} (sub : A ⊆ D.K) :
    closure (CompactFlowHull.hull model.flow 1 A) ⊆ D.K := by
  apply closure_minimal _ D.closed
  rintro _ ⟨t,ht,z,hz,rfl⟩
  exact D.forward t ht.1 (sub hz)

/-- An arbitrary eventual conclusion on K lifts to the entire stratum
of initial states with the specified allowed support. This is the step
needed to recover an ambient weak hit after restricted persistence. -/
theorem lift_eventual {S : Face} (ok : good S) (P : Box U → Prop)
    (inside : ∀ z ∈ D.K, support U z = S → ∀ᶠ t in atTop, P (model.flow t z))
    (z : Box U) (start : support U z = S) :
    ∀ᶠ t in atTop, P (model.flow t z) := by
  obtain ⟨s,hs,hit⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (D.entry z (by rw [start]; exact ok))).exists
  obtain ⟨T,after⟩ := eventually_atTop.mp
    (inside _ hit ((support_flow model z s hs).trans start))
  filter_upwards [eventually_ge_atTop (s + max 0 T)] with t ht
  have lower : 0 ≤ t - s := by linarith only [ht,le_max_left (0 : ℝ) T]
  have later : T ≤ t - s := by linarith only [ht,le_max_right (0 : ℝ) T]
  have final := after (t - s) later
  rwa [model.add (t-s) lower s hs z, show s + (t-s) = t by ring] at final

/-- The support index of every resident carrier meeting K is allowed. -/
theorem occupied (patch : ProfileAAmbientConnections.Patch B r U model)
    (s : Fin 64) {z : Box U} (inside : z ∈ D.K) (hit : z ∈ patch.carrier s) :
    good (ProfileARowCertificates.maskFace s.val) := by
  have idx := ProfileAStateSupport.exact_support_index U z s (patch.exact_support s z hit)
  have face := ProfileAStateSupport.index_face U z
  rw [idx] at face
  rw [face]
  exact D.seen z inside

end Domain

variable {α : Type*} {h : α → State} {i : α → Species}

theorem allowed_full (h : α → State) (i : α → Species) : Allowed h i Finset.univ :=
  fun a _ => Finset.mem_univ (i a)

theorem allowed_iff_guard (h : α → State) (i : α → Species) (z : Box U) :
    Allowed h i (support U z) ↔ ∀ a, LogWall.Guard (h a) (i a) z.val := by
  simp only [Allowed,LogWall.Guard,mem_support]

/-- This form reads the signs used in the exclusion clause. Equality to
zero is required only on the other missing coordinates. -/
theorem allowed_iff_no_wall (valid : Valid B r h i) (S : Face) :
    Allowed h i S ↔ ∀ a, i a ∉ S → ¬ ∀ j, j ∉ S → j ≠ i a → h a j = 0 := by
  constructor
  · intro allow a missing zero
    apply missing
    apply allow a
    intro j neg
    by_contra absent
    have diff : j ≠ i a := by rintro rfl; exact neg.not_gt (valid a).1
    exact neg.ne (zero j absent diff)
  · intro no a donors
    by_contra missing
    apply no a missing
    intro j absent diff
    exact le_antisymm ((valid a).2.1 j (Ne.symm diff))
      (le_of_not_gt fun neg => absent (donors j neg))

/-- All thresholds depend only on the realization, the box and the wall.
The time of entry may depend on the initial state. -/
def domain [Finite α] (model : CompactBoxFlow.Model (vectorField B r) U)
    {R : ℝ} (bound : ∀ j, U j ≤ R) (valid : Valid B r h i) :
    Domain model (Allowed h i) := by
  let K (a : α) := {z : Box U | z.val ∈ LogWall.region (h a) (i a)
    (LogWall.threshold B r (h a) (i a) R)}
  have one (a : α) : IsClosed (K a) ∧ (∀ t ≥ 0, MapsTo (model.flow t) (K a) (K a)) ∧
      (∀ z ∈ K a, LogWall.Guard (h a) (i a) z.val) ∧
      ∀ z : Box U, LogWall.Guard (h a) (i a) z.val → ∀ᶠ t in atTop, model.flow t z ∈ K a :=
    LogWall.model_wall model bound (valid a).1 (valid a).2.1 (valid a).2.2.1 (valid a).2.2.2
  refine ⟨⋂ a, K a,isClosed_iInter (fun a => (one a).1),?_,?_,?_⟩
  · intro t ht z hz
    exact mem_iInter.mpr fun a => (one a).2.1 t ht (mem_iInter.mp hz a)
  · intro z hz
    exact (allowed_iff_guard h i z).mpr fun a => (one a).2.2.1 z (mem_iInter.mp hz a)
  · intro z ok
    have guards := (allowed_iff_guard h i z).mp ok
    have all : ∀ᶠ t in atTop, ∀ a, model.flow t z ∈ K a :=
      Filter.eventually_all.mpr fun a => (one a).2.2.2 z (guards a)
    exact all.mono fun _ ht => mem_iInter.mpr ht

theorem exists_domain [Finite α] (model : CompactBoxFlow.Model (vectorField B r) U)
    (valid : Valid B r h i) : Nonempty (Domain model (Allowed h i)) := by
  let bound := Finset.univ.sup' Finset.univ_nonempty U
  have upper (j : Species) : U j ≤ bound := Finset.le_sup' U (Finset.mem_univ j)
  exact ⟨domain model upper valid⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``support_flow, ``Domain.entry_iff, ``Domain.contains_hull,
      ``Domain.lift_eventual, ``Domain.occupied, ``allowed_iff_guard, ``allowed_iff_no_wall,
      ``domain, ``exists_domain] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallFamily
