import Maths.SixSpeciesClassification.Hybrid.CBCheck

/-! Apply the checked occupancy cases to the actual normalized law.
No closure or maximality hypothesis on the selected sublist is used. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Maths.Counterexample CondensedReturns
open CondensedFacetTransport (Realizes)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

variable {pt : Raw.Point} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

/-- The empty union cannot carry positive mass. Every other union has a
checked test for the exact set of supports carrying positive mass. -/
theorem select_of_sublist
    (h : Realizes (Raw.key pt).1 (Raw.key pt).2 (relabel σ Q))
    {ds : List Record} (sub : ds.Sublist (Unions.records pt))
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds)) :
    ∃ p t x c, Reads c p t v.w x (positive σ Q r) ∧ test c = true := by
  obtain ⟨p,t,x,law⟩ := face_law (pt := pt) h v.toWeightedFaces
  rcases Unions.cover (pt := pt) sub agree with empty | mem
  · obtain ⟨s,hs⟩ := law.occupied
    have inside := v.inside s hs
    rw [empty] at inside
    simp [Record.contains] at inside
  · refine ⟨p,t,x,?_⟩
    exact select (List.all_eq_true.mp (checked pt) _ mem) law agree v.inside

theorem excludes
    (h : Realizes (Raw.key pt).1 (Raw.key pt).2 (relabel σ Q))
    {ds : List Record} (sub : ds.Sublist (Unions.records pt))
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds)) :
    False := by
  obtain ⟨_,_,_,_,reads,ok⟩ := select_of_sublist (pt := pt) h sub agree v
  exact reject reads ok

/-- Both refutations are for the original signed key. The return proof
uses the raw record order, before any compatible unions are formed. -/
theorem permanent (pt : Raw.Point)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid (Raw.key pt).1 (Raw.key pt).2 v)
    (returns : Refuted (Raw.key pt).1 (Raw.key pt).2 (Unions.records pt))
    (Q : Interaction) (matchesQ : Realizes (Raw.key pt).1 (Raw.key pt).2 Q) :
    Maths.LotkaVolterra.QualitativelyPermanent Q := by
  refine qualitative_of_joint_exclusion (Unions.entry pt) facet ?_ returns (Unions.valid pt) ?_ Q matchesQ
  · cases pt <;> decide +kernel
  intro B r q signs _ _ _ ds _ sub _ _ agree v _
  exact excludes (pt := pt) (σ := Equiv.refl _) signs sub agree v

open Lean Elab Command in
run_cmd do
  for decl in #[``select_of_sublist, ``excludes, ``permanent] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraCB
