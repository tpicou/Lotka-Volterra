import Maths.SixSpeciesClassification.Hybrid.LastThreeConnectivity
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic

/-! Install the tree assignment after the dynamic one. The retained
dynamic rows never read a tree slot. Both extensions preserve every
determinant and product input in the earlier range. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample
open Coverage.Points (Key)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def away (d : Layout) (n : Nat) : Bool :=
  decide (n < d.first + 192) || decide (d.first + 47883 ≤ n)

theorem adding_connected {d : Layout} {k : Key} {table : MinorLinks.Dictionary}
    {hints : List Nat} {cs dynamic : Clauses}
    (ok : Tree.check d hints cs = true)
    (space : (dynamic.all fun c => c.all fun l => away d l.1) = true)
    (dyn : Tests k table d.first dynamic) :
    Tests k table d.first (cs ++ dynamic) := by
  intro B r a w v diag fit pp eq e p bind
  obtain ⟨u,keep,sat⟩ := dyn B r a w v diag fit pp eq e p bind
  have pc : Primaries B r a w u :=
    p.of_agree fun n hn => keep n (lt_trans hn (lt_of_le_of_lt d.large d.separate))
  obtain ⟨z,agree,connected⟩ := Tree.extension e.strong pc ok
  refine ⟨z,fun n hn => (agree n (.inl (by omega))).trans (keep n hn),all_append connected ?_⟩
  intro c hc
  obtain ⟨⟨n,b⟩,hl,hit⟩ := sat c hc
  have h : away d n = true := List.all_eq_true.mp (List.all_eq_true.mp space c hc) _ hl
  have free : n < d.first + 192 ∨ d.first + 47883 ≤ n := by simpa [away] using h
  refine ⟨(n,b),hl,?_⟩
  cases b
  · exact fun yes => hit ((agree n free).mp yes)
  · exact (agree n free).mpr hit

theorem combine {c w col inc conn dyn : Clauses} {v : Nat → Prop}
    (a : All v (c ++ (w ++ (col ++ inc)))) (t : All v (conn ++ dyn)) :
    All v (c ++ (w ++ (col ++ (inc ++ (conn ++ dyn))))) := by
  obtain ⟨C,h⟩ := split_all a
  obtain ⟨W,h⟩ := split_all h
  obtain ⟨Col,I⟩ := split_all h
  exact all_append C (all_append W (all_append Col (all_append I t)))

open Lean Elab Command in
run_cmd do
  for decl in #[``adding_connected,``combine] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
