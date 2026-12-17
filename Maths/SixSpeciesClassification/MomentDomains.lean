import Maths.SixSpeciesClassification.MomentTraceIndex
import Maths.SixSpeciesClassification.JointCriterion

/-! Finite coverage obligations for the sign traces. The faces in a candidate
list describe exactly the supports of positive mass. The indicated rates
need only be a subset of the signs tested on the original record. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
open ProfileAUVWMixtures (Mask resident)

/-- A marked gain at one occupied support requires an unmarked, nonresident
support for the same species in this very law. -/
def Possible (d : Record) (ss : List Mask) : Prop :=
  ss ≠ [] ∧ (∀ s ∈ ss, d.contains s) ∧
  ∀ s ∈ ss, ∀ i, resident s i = false → marked d.high s i = true →
    ∃ t ∈ ss, resident t i = false ∧ marked d.high t i = false

/-- No zero-mean constraint is needed for the initial matching step.
The extra zeros for a second law come from its positive-mass anchor. -/
def Matches (d : Record) (ss : List Mask) (f : Family) : Prop :=
  f.zero = 0 ∧ (∀ s, s ∈ f.faces ↔ s ∈ ss) ∧
  ∀ s ∈ ss, ∀ i,
    (marked f.high s i = true → resident s i = false ∧ marked d.high s i = true) ∧
    (marked f.low s i = true → resident s i = false ∧ marked d.low s i = true)

/-- Fix the same list of candidates for all laws on the combined record.
Cases with a direct contradiction trace may be omitted from that list. -/
def Covers (D : Domain) (d : Record) : Prop :=
  ∃ gs ∈ D.candidates, ∀ ss, Possible d ss →
    (∃ f ∈ gs, Matches d ss f) ∨ ∃ c ∈ D.certificates, Matches d ss c.1

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
