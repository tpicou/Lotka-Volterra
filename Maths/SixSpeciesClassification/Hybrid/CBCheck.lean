import Maths.SixSpeciesClassification.Hybrid.CBWitness
import Maths.SixSpeciesClassification.Hybrid.CBTable
import Maths.SixSpeciesClassification.Hybrid.CBRecords

/-! The finite cases are reduced in the kernel. Each test has a
semantic elimination theorem for the actual weighted restrictions. -/

namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Joint60Support (Species)
open Joint60Support.Species
open ExtraBE (Parameters rate Fits)
open CondensedReturns (Record)
open ProfileAUVWMixtures (Mask resident)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false

variable {c : Chart} {p : Parameters} {t : ℝ} {w : Mask → ℝ}
  {x : Mask → Pop} {P : Mask → Fin 6 → Prop} {s : Mask}

def test (c : Chart) : Bool :=
  c.testDF || c.testX || c.testPair || c.testRatios

theorem reject (h : Reads c p t w x P) (ok : test c = true) : False := by
  rcases Bool.or_eq_true_iff.mp ok with other | ratios
  · rcases Bool.or_eq_true_iff.mp other with first | pair
    · rcases Bool.or_eq_true_iff.mp first with df | xtz
      · exact h.excludeDF df
      exact h.excludeX xtz
    exact h.excludePair pair
  exact h.excludeRatios ratios

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem check523 : (Unions.unions .p523).all (accepted test .p523) = true := by
  decide +kernel

theorem check525 : (Unions.unions .p525).all (accepted test .p525) = true := by
  decide +kernel

theorem check1540 : (Unions.unions .p1540).all (accepted test .p1540) = true := by
  decide +kernel

theorem check1542 : (Unions.unions .p1542).all (accepted test .p1542) = true := by
  decide +kernel

theorem checked (pt : Raw.Point) : (Unions.unions pt).all (accepted test pt) = true := by
  cases pt with
  | p523 => exact check523
  | p525 => exact check525
  | p1540 => exact check1540
  | p1542 => exact check1542

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``reject, ``check523, ``check525, ``check1540, ``check1542, ``checked] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB
