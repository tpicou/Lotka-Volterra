import Maths.SixSpeciesClassification.Hybrid.EightRefute43
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightTrace43
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 6425
def cramer : Clauses := (raw.drop 6425).take 406
def walls : Clauses := (raw.drop 6831).take 341
def columns : Clauses := (raw.drop 7172).take 811
def incidence : Clauses := (raw.drop 7983).take 6292
def gains : Clauses := (raw.drop 14275).take 1520
def ordered : Clauses := (raw.drop 15795).take 666
def connected : Clauses := (raw.drop 16461).take 1757
def saturation : Clauses := (raw.drop 18218).take 179
def portfolios : Clauses := raw.drop 18397
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 18401 ∧
    weak.length = 6425 ∧
    cramer.length = 406 ∧
    walls.length = 341 ∧
    columns.length = 811 ∧
    incidence.length = 6292 ∧
    gains.length = 1520 ∧
    ordered.length = 666 ∧
    connected.length = 1757 ∧
    saturation.length = 179 ∧
    portfolios.length = 4 := by
  have total : raw.length = 18401 := by decide +kernel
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
  refine join 6425 h0 ?_
  refine join 406 h1 ?_
  rw [List.drop_drop]
  refine join 341 h2 ?_
  rw [List.drop_drop]
  refine join 811 h3 ?_
  rw [List.drop_drop]
  refine join 6292 h4 ?_
  rw [List.drop_drop]
  refine join 1520 h5 ?_
  rw [List.drop_drop]
  refine join 666 h6 ?_
  rw [List.drop_drop]
  refine join 1757 h7 ?_
  rw [List.drop_drop]
  refine join 179 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.EightTrace43
