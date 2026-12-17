import Maths.SixSpeciesClassification.Hybrid.Wall414Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1347Permanent

/-! The earlier determinant panel counted only matches outside the 557
extra assignments. These sixteen matches inside that list also have
direct proofs via the optional 414 and 1347 templates. The masks,
two-sided permutations and ordered point indices are checked below. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallExtra16
open Maths.Counterexample
open Coverage.Points (Key representative)
open CondensedFacetTransport (Realizes signed)
open OptionalPilot (Row)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Point indices in the ordered coverage table, grouped by template. -/
def indices : List (Fin 2230) := [285,294,299,413,567,1022,2081,2100,1222,1223,1329,1346,2067,2068,2143,2144]

def rows414 : List Row :=
  [ ⟨(0x4e9c30520,0x440430400),0x663530c20,0x440430400,![0,3,2,1,4,5],![0,3,2,1,4,5]⟩,
    ⟨(0x5aac11820,0x480410020),0x663520c20,0x440420400,![2,0,3,1,4,5],![1,3,0,2,4,5]⟩,
    ⟨(0x6a6c70820,0x480c10020),0x663d20c20,0x440c20400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x665cb0c20,0x440c10c00),0x663d30c20,0x440c30400,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
    ⟨(0x6a9928820,0x2a8008020),0x662d20c20,0x440c20400,![2,0,1,4,3,5],![1,2,0,4,3,5]⟩,
    ⟨(0x66a928a20,0x268008a00),0x662d30c20,0x440c30400,![0,2,1,4,3,5],![0,2,1,4,3,5]⟩,
    ⟨(0x5a8c11820,0x480410020),0x662520c20,0x440420400,![2,0,3,1,4,5],![1,3,0,2,4,5]⟩,
    ⟨(0x4e8c30520,0x440430400),0x662530c20,0x440430400,![0,3,2,1,4,5],![0,3,2,1,4,5]⟩ ]

def rows1347 : List Row :=
  [ ⟨(0x5aa491820,0x480410020),0x663520460,0x440420400,![2,0,3,1,4,5],![1,3,0,2,4,5]⟩,
    ⟨(0x663870910,0x21830800),0x663530460,0x440430400,![0,3,2,1,5,4],![0,3,2,1,5,4]⟩,
    ⟨(0x6a6c52820,0x480c10020),0x663d20460,0x440c20400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
    ⟨(0x665c91c20,0x440c10c00),0x663d30460,0x440c30400,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
    ⟨(0x5a8491820,0x480410020),0x662520460,0x440420400,![2,0,3,1,4,5],![1,3,0,2,4,5]⟩,
    ⟨(0x6a990a820,0x2a8008020),0x662d20460,0x440c20400,![2,0,1,4,3,5],![1,2,0,4,3,5]⟩,
    ⟨(0x4e8470520,0x440430400),0x662530460,0x440430400,![0,3,2,1,4,5],![0,3,2,1,4,5]⟩,
    ⟨(0x66a909a20,0x268008a00),0x662d30460,0x440c30400,![0,2,1,4,3,5],![0,2,1,4,3,5]⟩ ]

def keys : List Key := rows414.map OptionalPilot.Row.key ++ rows1347.map OptionalPilot.Row.key

theorem aligned : keys = indices.map representative := by decide +kernel

theorem checked : keys.length = 16 ∧ keys.Nodup := by decide +kernel

theorem assignments414 :
    rows414.all (WeakInventory.checked MinorDictionary414.key.1 MinorDictionary414.key.2) = true := by
  decide +kernel

theorem assignments1347 :
    rows1347.all (WeakInventory.checked MinorDictionary1347.key.1 MinorDictionary1347.key.2) = true := by
  decide +kernel

private theorem resolveRows {k : Key} {rows : List Row}
    (test : rows.all (WeakInventory.checked k.1 k.2) = true)
    (cycles : GraphDecision.cycleAccepts (signed k.1 k.2) = true)
    (exclude : WallOptional.Excludes k) :
    Coverage.Extra.Resolves (rows.map OptionalPilot.Row.key) := by
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact WallOptional.of_assignment (k := k) (w := w)
    (List.all_eq_true.mp test w hw) cycles exclude

theorem resolved : Coverage.Extra.Resolves keys :=
  Coverage.Extra.join
    (resolveRows (k := MinorDictionary414.key) assignments414 Wall414.cycles Trace414.excludes)
    (resolveRows (k := MinorDictionary1347.key) assignments1347 Wall1347.cycles Trace1347.excludes)

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned,``checked,``assignments414,``assignments1347,``resolved,``end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallExtra16
