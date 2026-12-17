import Maths.SixSpeciesClassification.Hybrid.Optional
import Mathlib.Data.Fin.VecNotation

/-! One common weak-cycle certificate and nineteen signed assignments.
The table follows the order of the 124d3b07e/3803e/0 rows in coverage.tsv.
No orbit count for the surrounding census is used. -/

namespace Maths.SixSpeciesClassification.Hybrid.OptionalPilot
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.Optional

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The first input uses a three-cycle of the labels. Reading the first
map in the wrong direction would give a different signed subpattern. -/
theorem first_assignment :
    assigned 0x4104217e 0x178 0x10413b046 0x38006 0x124d3b07e 0x3803e
      ![2,0,1,3,4,5] ![1,2,0,3,4,5] = true := by
  decide +kernel

structure Row where
  key : Nat × Nat
  alignedArcs : Nat
  alignedNeg : Nat
  forward : Fin 6 → Fin 6
  back : Fin 6 → Fin 6

def Row.checked (w : Row) : Bool :=
  assigned w.key.1 w.key.2 w.alignedArcs w.alignedNeg 0x124d3b07e 0x3803e
    w.forward w.back

def rows : List Row :=
  [ ⟨(0x4104217e,0x178),0x10413b046,0x38006,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x4104237e,0x378),0x10413b04e,0x3800e,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x4104273e,0x738),0x10413b05a,0x3801a,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x4104277e,0x778),0x10413b05e,0x3801e,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x41042f3e,0xf38),0x10413b07a,0x3803a,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x41042f7e,0xf78),0x10413b07e,0x3803e,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x4310907e,0x9032),0x10453b046,0x38006,![2,4,0,1,3,5],![2,3,0,4,1,5]⟩,
    ⟨(0x4311907e,0x19032),0x10453b04e,0x3800e,![2,4,0,1,3,5],![2,3,0,4,1,5]⟩,
    ⟨(0x4312907c,0x29030),0x10452b066,0x28026,![2,4,0,1,3,5],![2,3,0,4,1,5]⟩,
    ⟨(0x4313807c,0x38030),0x10452b06a,0x2802a,![2,4,0,1,3,5],![2,3,0,4,1,5]⟩,
    ⟨(0x4313907c,0x39030),0x10452b06e,0x2802e,![2,4,0,1,3,5],![2,3,0,4,1,5]⟩,
    ⟨(0x4313807e,0x38032),0x10453b06a,0x3802a,![2,4,0,1,3,5],![2,3,0,4,1,5]⟩,
    ⟨(0xc310907c,0x9030),0x12491b046,0x18006,![2,5,0,1,3,4],![2,3,0,4,5,1]⟩,
    ⟨(0xc212ab52,0x2a840),0x12451b04e,0x1800e,![4,2,0,1,5,3],![2,3,1,5,0,4]⟩,
    ⟨(0x18844107e,0x440026),0x104c3b046,0x38006,![2,4,5,0,1,3],![3,4,0,5,1,2]⟩,
    ⟨(0x188c4107e,0xc40026),0x104c3b04e,0x3800e,![2,4,5,0,1,3],![3,4,0,5,1,2]⟩,
    ⟨(0x1c844107e,0x440026),0x104d3b046,0x38006,![2,4,5,0,1,3],![3,4,0,5,1,2]⟩,
    ⟨(0x18844307c,0x440024),0x124c1b046,0x18006,![2,5,4,0,1,3],![3,4,0,5,2,1]⟩,
    ⟨(0x1c844307c,0x440024),0x124d1b046,0x18006,![2,5,4,0,1,3],![3,4,0,5,2,1]⟩ ]

def keys : List (Nat × Nat) := rows.map Row.key

/-- Exclude malformed masks with ignored high bits, negative entries
outside the arc mask, or stored diagonal bits. -/
def wellFormed (a n : Nat) : Bool :=
  decide (a < 2^36 ∧ n &&& a = n ∧ ∀ i : Fin 6, a.testBit (7*i.val) = false)

theorem mask_format :
    wellFormed 0x124d3b07e 0x3803e = true ∧
    rows.all (fun w => wellFormed w.key.1 w.key.2 && wellFormed w.alignedArcs w.alignedNeg) = true := by
  decide +kernel

theorem inventory : keys.length = 19 ∧ keys.Nodup ∧ rows.all Row.checked = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed 0x124d3b07e 0x3803e) = true := by
  decide +kernel

optional_cycle_refutation weak_refuted 0x124d3b07e 0x3803e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/124d3b07e-3803e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/124d3b07e-3803e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/124d3b07e-3803e-0/weak.rules")

theorem first_permanent (B : Interaction) (signs : Realizes 0x4104217e 0x178 B) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_assignment first_assignment cycles weak_refuted B signs

/-- This implication covers arbitrary independent deletions of off-diagonal
edges, even those outside the nineteen assigned keys. -/
theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x124d3b07e 0x3803e)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

/-- Compose the checked map from template coordinates to input labels
with any map from input labels to the realization's species. -/
theorem permanent_for_assigned_keys (B : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  obtain ⟨k,hk,σ,matchB⟩ := member
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp inventory.2.2 w hw
  unfold Row.checked at ok
  exact permanent_of_assigned_relabel ok cycles weak_refuted B σ matchB

open Lean Elab Command in
run_cmd do
  for decl in #[``first_assignment, ``mask_format, ``inventory, ``cycles, ``weak_refuted,
      ``first_permanent, ``permanent_for_template, ``permanent_for_assigned_keys] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.OptionalPilot
