import Maths.SixSpeciesClassification.Hybrid.ADDrop
import Maths.SixSpeciesClassification.Hybrid.ADXBind
import Maths.SixSpeciesClassification.Hybrid.ADOtherMasks
import Maths.SixSpeciesClassification.Hybrid.Point1442Facet
import Maths.SixSpeciesClassification.Hybrid.Point1442Return
import Maths.SixSpeciesClassification.Hybrid.Point1743Facet
import Maths.SixSpeciesClassification.Hybrid.Point1743Return

/-! Every raw return record is either impossible by a comparison on formal
faces or satisfies the seven-support test, with the nonnegative exception
in ADDrop. This remains valid for an arbitrary sublist of the raw list. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD
open Maths.Counterexample CondensedReturns
open CondensedFacetTransport (Realizes signed)
open Raw (Point key index)
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

def records : Point → List Record
  | .p1442 => Point1442Rows.records
  | .p1743 => Point1743Rows.records

def entry (pt : Point) : Entry := ⟨key pt,records pt⟩

def test (pt : Point) (d : Record) : Bool :=
  X.check pt d || Other.check pt d || Drop.safe pt d

theorem checked (pt : Point) : (records pt).all (test pt) = true := by
  cases pt <;> decide +kernel

theorem valid (pt : Point) : (entry pt).valid = true := by
  cases pt <;> decide +kernel

theorem cycles (pt : Point) :
    GraphDecision.cycleAccepts (signed (key pt).1 (key pt).2) = true := by
  cases pt <;> decide +kernel

theorem safe_of_agrees (pt : Point) (Q : Interaction) (r q : State)
    (h : Realizes (key pt).1 (key pt).2 Q) (hq : ∀ i, 0 < q i)
    (eq : ∀ i, perCapita Q r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-Q))
    {ds : List Record} (sub : ds.Sublist (records pt))
    (agree : (combine ds).agrees (positive (Equiv.refl _) Q r)) :
    ds.all (Drop.safe pt) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have a := Joint60Cover.agrees_of_mem agree hd
  have t := Formal.law (pt := pt) (σ := Equiv.refl _) (Q := Q) (r := r) h principal a
  have ok := List.all_eq_true.mp (checked pt) d (sub.subset hd)
  simp only [test, Bool.or_eq_true] at ok
  rcases ok with (hx|ho)|hs
  · exact (X.reject t hx).elim
  · exact (Other.excludes t (fun i => q (index pt i)) (fun i => hq _) (Formal.equilibrium h eq) ho).elim
  · exact hs

theorem excludes (pt : Point) (Q : Interaction) (r q : State)
    (h : Realizes (key pt).1 (key pt).2 Q) (hq : ∀ i, 0 < q i)
    (eq : ∀ i, perCapita Q r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-Q))
    {ds : List Record} (sub : ds.Sublist (records pt))
    (agree : (combine ds).agrees (positive (Equiv.refl _) Q r)) :
    LocalMixture (Equiv.refl _) Q r (combine ds) → False :=
  Drop.reject (pt := pt) (σ := Equiv.refl _) (Q := Q) (r := r) h
    (safe_of_agrees pt Q r q h hq eq principal sub agree) agree

theorem permanent (pt : Point) (Q : Interaction)
    (h : Realizes (key pt).1 (key pt).2 Q) : Maths.LotkaVolterra.QualitativelyPermanent Q := by
  refine qualitative_of_joint_exclusion (entry pt) ?_ (cycles pt) ?_ (valid pt) ?_ Q h
  · cases pt
    · exact Point1442Rows.excludes_cycle
    · exact Point1743Rows.excludes_cycle
  · cases pt
    · exact Point1442Rows.covered
    · exact Point1743Rows.covered
  · intro B r q signs hq eq principal ds _ sub _ _ agree v _
    exact excludes pt B r q signs hq eq principal sub agree v

open Lean Elab Command in
run_cmd do
  for decl in #[``checked, ``valid, ``cycles, ``safe_of_agrees, ``excludes, ``permanent] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD
