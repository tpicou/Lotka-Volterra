import Maths.SixSpeciesClassification.Hybrid.Joint30Local
import Maths.SixSpeciesClassification.Hybrid.JointPruning
import Maths.SixSpeciesClassification.Hybrid.CoveragePoints

/-! After excluding common zero-growth laws on mask 30, even the enlarged
edge test below has a strict rank for each of the three signed patterns.
The order may be reused across every compatible true-record choice. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Joint30
open Maths.Counterexample CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)
open Hybrid.Coverage.Points (PermanentKey representative)
open JointAnchor (Ranked)

/-- Ignore the common-missing-species and the single-scope restrictions.
Both endpoints must still belong to the combined scope. -/
def possibleEdge (d : Record) (s t : Mask) : Prop :=
  s ≠ t ∧
  (∃ i, resident 30 i = true ∧ resident s i = false ∧ resident t i = false) ∧
  (∀ i, resident t i = true → resident s i = false →
    d.low.testBit (64*i.val+s.val) ≠ true) ∧
  (∀ i, resident s i = true → resident t i = false →
    d.high.testBit (64*i.val+t.val) ≠ true)

instance (d : Record) (s t : Mask) : Decidable (possibleEdge d s t) := by
  unfold possibleEdge
  infer_instance

def ordered (order : List Mask) (d : Record) : Bool :=
  let xs := (List.finRange 64).filter fun s => d.scope.testBit s.val
  xs.all fun s => xs.all fun t =>
    decide (possibleEdge d s t → order.idxOf s < order.idxOf t)

theorem ranked {e : Entry} {order : List Mask}
    (excl : Excludes e) (test : (Uniform.candidateUnions e).all (ordered order) = true)
    {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} {ds : List Record}
    (signs : Realizes e.key.1 e.key.2 (relabel σ B)) (sub : ds.Sublist e.records)
    (pairs : ∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) (closed : ClosedSigns e ds)
    (agree : (CondensedReturns.combine ds).agrees (positive σ B r)) :
    Ranked σ B r ds := by
  apply JointAnchor.Ranked.direct (fun s => order.idxOf s)
  intro s t step
  rcases step with ⟨ne,⟨u,hu,hs,ht⟩,_,gain,loss,v,zero⟩
  let d := CondensedReturns.combine ds
  have omitted : ∃ i, resident 30 i = true ∧ resident s i = false ∧ resident t i = false := by
    by_contra missing
    apply excl signs sub pairs closed agree v
    intro i hi
    apply zero
    cases a : resident s i with
    | true => exact .inl rfl
    | false =>
      cases b : resident t i with
      | true => exact .inr rfl
      | false => exact (missing ⟨i,hi,a,b⟩).elim
  have possible : possibleEdge d s t := by
    refine ⟨ne,omitted,?_,?_⟩
    · intro i target absent low
      exact (agree s i absent).2 low (gain i target absent)
    · intro i source absent high
      exact loss i source absent ((agree t i absent).1 high)
  have check : ordered order d = true :=
    List.all_eq_true.mp test _ (Uniform.candidate_mem sub pairs closed)
  let xs := (List.finRange 64).filter fun s => d.scope.testBit s.val
  have mem (x : Mask) (hx : u.contains x) : x ∈ xs :=
    List.mem_filter.mpr ⟨List.mem_finRange _,(combine_scope ds x).mpr ⟨u,hu,hx⟩⟩
  unfold ordered at check
  have pass := List.all_eq_true.mp (List.all_eq_true.mp check s (mem s hs)) t (mem t ht)
  exact (of_decide_eq_true pass) possible

theorem permanent_of_order {e : Entry} {order : List Mask}
    (excl : Excludes e) (test : (Uniform.candidateUnions e).all (ordered order) = true)
    (valid : e.valid = true)
    (cycles : GraphDecision.cycleAccepts (signed e.key.1 e.key.2) = true)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid e.key.1 e.key.2 v)
    (returns : Refuted e.key.1 e.key.2 e.records) : PermanentKey e.key := by
  intro A matchesA
  refine JointAnchor.qualitative_of_pruning e facet cycles returns valid ?_ A matchesA
  intro B r q signs _ _ _ ds _ sub pairs closed agree
  exact ranked (σ := Equiv.refl _) excl test signs sub pairs closed agree

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def order887 : List Mask := [26,27,42,46,37,52,28,29]

theorem order887_ok : (Uniform.candidateUnions entry887).all
    (ordered order887) = true := by decide +kernel

theorem identified887 : representative 887 = entry887.key := by decide +kernel

theorem point887
    (facet : ∀ v, ¬ CondensedFacetRules.Valid entry887.key.1 entry887.key.2 v)
    (returns : Refuted entry887.key.1 entry887.key.2 entry887.records) :
    PermanentKey (representative 887) := by
  rw [identified887]
  exact permanent_of_order excludes887 order887_ok valid887 (by decide +kernel) facet returns

def order899 : List Mask := [26,27,56,60,37,38,14,15]

theorem order899_ok : (Uniform.candidateUnions entry899).all
    (ordered order899) = true := by decide +kernel

theorem identified899 : representative 899 = entry899.key := by decide +kernel

theorem point899
    (facet : ∀ v, ¬ CondensedFacetRules.Valid entry899.key.1 entry899.key.2 v)
    (returns : Refuted entry899.key.1 entry899.key.2 entry899.records) :
    PermanentKey (representative 899) := by
  rw [identified899]
  exact permanent_of_order excludes899 order899_ok valid899 (by decide +kernel) facet returns

def order1809 : List Mask := [28,29,44,46,35,50,22,23]

theorem order1809_ok : (Uniform.candidateUnions entry1809).all
    (ordered order1809) = true := by decide +kernel

theorem identified1809 : representative 1809 = entry1809.key := by decide +kernel

theorem point1809
    (facet : ∀ v, ¬ CondensedFacetRules.Valid entry1809.key.1 entry1809.key.2 v)
    (returns : Refuted entry1809.key.1 entry1809.key.2 entry1809.records) :
    PermanentKey (representative 1809) := by
  rw [identified1809]
  exact permanent_of_order excludes1809 order1809_ok valid1809 (by decide +kernel) facet returns

open Lean Elab Command in
run_cmd do
  for decl in #[``ranked, ``permanent_of_order, ``point887, ``point899, ``point1809] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Joint30
