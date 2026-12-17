import Maths.SixSpeciesClassification.Hybrid.CAProduct
import Maths.SixSpeciesClassification.Hybrid.CADCompare
import Maths.SixSpeciesClassification.Hybrid.CAOccupation
import Maths.SixSpeciesClassification.Hybrid.CATable

namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false

/-- No occupation of the grouped rows is possible. -/
theorem cycle_excludes {p : Parameters} {s l u z : Pop} {ws wl wu wz : ℝ}
    (c : Cycle p s l u z) (m : Mass p s l u z ws wl wu wz) : False :=
  four_impossible c m (ja_pos c) (pb_pos c) (d_compare c) (c_compare c)

variable {p : Parameters} {s l u v h j : Pop} {ws wl wu wv wh wj : ℝ}

theorem occupation_excludes (o : Occupation p s l u v h j ws wl wu wv wh wj) : False :=
  cycle_excludes o.cycle_mass.1 o.cycle_mass.2

/-- Every nonempty weighted selection in the original sign table has a strictly
positive mean in at least one coordinate. No equilibrium, growth vector
restriction, normalizing equation or unoccupied face hypothesis is needed. -/
theorem positive_mean (t : Table p s l u v h j ws wl wu wv wh wj) :
    ∃ i : Species, 0 < ws * rate p s i + wl * rate p l i +
      wu * rate p u i + wv * rate p v i + wh * rate p h i + wj * rate p j i := by
  by_contra! bad
  exact occupation_excludes (t.occupation bad)

open Lean Elab Command in
run_cmd do
  for decl in #[``cycle_excludes, ``occupation_excludes, ``positive_mean] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
