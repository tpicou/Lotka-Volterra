import Maths.Counterexample.Permanence
import Maths.SixSpeciesClassification.Classification

namespace Maths.SixSpeciesClassification
open Maths.Counterexample

/-- Unconditional correspondence. No cycle, equilibrium or existence
hypothesis is needed to identify the two formal statements. -/
theorem ecological_iff_common (A : Interaction) :
    EcologicalPermanence A ↔ Maths.LotkaVolterra.QualitativelyPermanent A := by
  constructor
  · intro h B signs r eq
    exact ⟨h.2 B signs r eq, (permanent_iff_eventual_box B r).mp (h.1 B signs r eq)⟩
  · intro h
    exact ⟨qualitative_of_common h, fun B signs r eq => (h B signs r eq).1⟩

end Maths.SixSpeciesClassification
