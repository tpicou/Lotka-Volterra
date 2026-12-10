import Maths.Counterexample.Counterexample
import Maths.LotkaVolterra.Permanence

namespace Maths.Counterexample
open Filter

/-- The common definition implies the eventual inequalities in the original
witness theorem, including for every supplied forward trajectory. -/
theorem permanent_of_common {A : Interaction} {r : State}
    (h : Maths.LotkaVolterra.Permanent A r) : Permanent A r := by
  obtain ⟨lo, hi, hlo, gap, bound⟩ := h.2
  have hhi := hlo.trans gap
  let d := min lo (1 / hi)
  refine ⟨d, lt_min hlo (one_div_pos.mpr hhi), fun x hx sol i ε hε => ?_⟩
  have lower : d ≤ lo := min_le_left _ _
  have upper : hi ≤ 1 / d := by
    calc hi = 1 / (1 / hi) := by simp
         _ ≤ 1 / d := one_div_le_one_div_of_le (lt_min hlo (one_div_pos.mpr hhi)) (min_le_right _ _)
  filter_upwards [bound x hx sol] with t ht
  constructor <;> linarith [(ht i).1, (ht i).2]

theorem qualitative_of_common {A : Interaction}
    (h : Maths.LotkaVolterra.QualitativelyPermanent A) : QualitativelyPermanent A :=
  fun B signs r eq => permanent_of_common (h B signs r eq)

/-- The standalone witness refutes the shared definition for its actual system
and for its entire sign class. -/
theorem witness_fails_common_permanence :
    ¬ Maths.LotkaVolterra.Permanent realWitness intrinsic ∧
    ¬ Maths.LotkaVolterra.QualitativelyPermanent realWitness := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,hq⟩ := six_species_counterexample
  exact ⟨fun h => hp (permanent_of_common h), fun h => hq (qualitative_of_common h)⟩

end Maths.Counterexample
