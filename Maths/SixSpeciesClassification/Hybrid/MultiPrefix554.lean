import Maths.SixSpeciesClassification.Hybrid.MultiRefute554
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace554
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4599
def cramer : Clauses := (raw.drop 4599).take 268
def walls : Clauses := (raw.drop 4867).take 196
def columns : Clauses := (raw.drop 5063).take 251
def incidence : Clauses := (raw.drop 5314).take 2244
def gains : Clauses := (raw.drop 7558).take 963
def ordered : Clauses := (raw.drop 8521).take 114
def connected : Clauses := (raw.drop 8635).take 1355
def saturation : Clauses := (raw.drop 9990).take 146
def portfolios : Clauses := raw.drop 10136
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 10137 ∧
    weak.length = 4599 ∧
    cramer.length = 268 ∧
    walls.length = 196 ∧
    columns.length = 251 ∧
    incidence.length = 2244 ∧
    gains.length = 963 ∧
    ordered.length = 114 ∧
    connected.length = 1355 ∧
    saturation.length = 146 ∧
    portfolios.length = 1 := by
  have total : raw.length = 10137 := by decide +kernel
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
  refine join 4599 h0 ?_
  refine join 268 h1 ?_
  rw [List.drop_drop]
  refine join 196 h2 ?_
  rw [List.drop_drop]
  refine join 251 h3 ?_
  rw [List.drop_drop]
  refine join 2244 h4 ?_
  rw [List.drop_drop]
  refine join 963 h5 ?_
  rw [List.drop_drop]
  refine join 114 h6 ?_
  rw [List.drop_drop]
  refine join 1355 h7 ?_
  rw [List.drop_drop]
  refine join 146 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace554
