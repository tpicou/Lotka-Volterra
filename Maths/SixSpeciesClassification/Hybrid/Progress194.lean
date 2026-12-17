import Maths.SixSpeciesClassification.Hybrid.SignedRoutes194
import Maths.SixSpeciesClassification.Hybrid.Combined680
import Maths.SixSpeciesClassification.Hybrid.WallDet48
import Maths.SixSpeciesClassification.Hybrid.YieldPairLink

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress194
open Points (Key PermanentKey)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Exact realizations are the identity-relabeling case of the orbit theorem. -/
theorem cohort_resolved : ∀ k ∈ Points.cohortRemainder, PermanentKey k := by
  intro k hk B signs
  have hc : k ∈ Points.cohortKeys := (Finset.mem_sdiff.mp hk).1
  exact Combined680.end_to_end B ⟨k,List.mem_toFinset.mp hc,Equiv.refl _,signs⟩

theorem carriers_resolved : Extra.Resolves carriers :=
  (Extra.join (Extra.join (Extra.join (Extra.join (Extra.join ExtraWeak11.resolved
    Extra.adaptive_resolved)
    (Extra.join Wall414.resolved
    Wall1347.resolved))
    (Extra.join (Extra.join WallExtra16.resolved
    WallTrio.resolved)
    (Extra.join Wall2028.resolved
    Wall1435.resolved)))
    (Extra.join (Extra.join (Extra.join WallPair.resolved
    GuardedEight.resolved)
    (Extra.join DriverSeven.resolved
    EightEleven.resolved))
    (Extra.join (Extra.join Portfolio91Keys.resolved
    Point368Section.resolved)
    (Extra.join Point1896Section.resolved
    Point1250Section.resolved))))
    (Extra.join (Extra.join (Extra.join (Extra.join Point551Section.resolved
    Point554Section.resolved)
    (Extra.join Point1726Section.resolved
    Point751Section.resolved))
    (Extra.join (Extra.join Point1711Section.resolved
    Point1697Section.resolved)
    (Extra.join Point2021Section.resolved
    Point1441Section.resolved)))
    (Extra.join (Extra.join (Extra.join Point1909Section.resolved
    Point1832Section.resolved)
    (Extra.join Point890Section.resolved
    Point1355Section.resolved))
    (Extra.join (Extra.join Point740Section.resolved
    Point1745Section.resolved)
    (Extra.join Extra107.resolved
    WallDet48.resolved)))))

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k :=
  required_iff_of_resolved carriers_resolved cohort_resolved

theorem old_pending_iff :
    (∀ k ∈ Progress91.pending, PermanentKey k) ↔ ∀ k ∈ pending, PermanentKey k :=
  Progress91.required_iff_pending.symm.trans required_iff_pending

theorem template_count : YieldPairLink.otherLeft.length = 430 :=
  YieldPairLink.other_count

theorem templates_iff :
    Assembly.Checked NextStrongEleven.otherLeft ↔ Assembly.Checked YieldPairLink.otherLeft :=
  StrongEightLink.checked_iff.trans <|
  StrongNextEightLink.checked_iff.trans <|
  SmallElevenLink.checked_iff.trans <|
  YieldSixLink.checked_iff.trans <|
  YieldFiveLink.checked_iff.trans <|
  YieldThreeLink.checked_iff.trans <|
  YieldEightLink.checked_iff.trans <|
  YieldTrioLink.checked_iff.trans <|
  YieldPlacesLink.checked_iff.trans <|
  YieldPairLink.checked_iff

/-- The two explicit hypotheses are the remaining classification obligations. -/
theorem classification_of_pending
    (other : Assembly.Checked YieldPairLink.otherLeft)
    (points : ∀ k ∈ pending, PermanentKey k) :
    Classification :=
  Progress91.classification_of_pending (templates_iff.mpr other) (old_pending_iff.mpr points)

open Lean Elab Command in
run_cmd do
  for decl in #[``cohort_resolved, ``carriers_resolved, ``required_iff_pending, ``old_pending_iff, ``template_count, ``templates_iff, ``classification_of_pending] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress194
