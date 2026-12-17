import Maths.SixSpeciesClassification.Hybrid.MultiRefute1844
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1844
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 5762
def cramer : Clauses := (raw.drop 5762).take 390
def walls : Clauses := (raw.drop 6152).take 286
def columns : Clauses := (raw.drop 6438).take 831
def incidence : Clauses := (raw.drop 7269).take 6247
def gains : Clauses := (raw.drop 13516).take 1434
def ordered : Clauses := (raw.drop 14950).take 766
def connected : Clauses := (raw.drop 15716).take 1453
def saturation : Clauses := (raw.drop 17169).take 312
def portfolios : Clauses := raw.drop 17481
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 17482 ∧
    weak.length = 5762 ∧
    cramer.length = 390 ∧
    walls.length = 286 ∧
    columns.length = 831 ∧
    incidence.length = 6247 ∧
    gains.length = 1434 ∧
    ordered.length = 766 ∧
    connected.length = 1453 ∧
    saturation.length = 312 ∧
    portfolios.length = 1 := by
  have total : raw.length = 17482 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,portfolios,total]

theorem assemble {v : Nat → Prop}
    (h0 : All v weak)
    (h1 : All v cramer)
    (h2 : All v walls)
    (h3 : All v columns)
    (h4 : All v incidence)
    (h5 : All v gains)
    (h6 : All v ordered)
    (h7 : All v connected)
    (h8 : All v saturation)
    (h9 : All v portfolios) : All v raw := by
  refine join 5762 h0 ?_
  refine join 390 h1 ?_
  rw [List.drop_drop]
  refine join 286 h2 ?_
  rw [List.drop_drop]
  refine join 831 h3 ?_
  rw [List.drop_drop]
  refine join 6247 h4 ?_
  rw [List.drop_drop]
  refine join 1434 h5 ?_
  rw [List.drop_drop]
  refine join 766 h6 ?_
  rw [List.drop_drop]
  refine join 1453 h7 ?_
  rw [List.drop_drop]
  refine join 312 h8 ?_
  rw [List.drop_drop]
  exact h9

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``assemble] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1844
