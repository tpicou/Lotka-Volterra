import Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor

/-! The strict graph test for the three guarded inputs. Suggested source,
target and species are decoded from the literal numbers. Each case checks
the entire clause, including the direction and sign of every literal. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.GainTest
open Maths.Counterexample
open TraceBlocks (Clauses All)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWClauses (Atom flag isSub)
open AveragedFamilyClauses (Literal holds)
open PortfolioPredecessor (Strict)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def permitted (s t : Mask) (i : Species) (c : List Literal) : Bool :=
  c == [((Atom.active 0).code,false)] ||
    ((isSub t s && c == [((Atom.edge s t).code,false)]) ||
    ((resident t i && !(resident s i)) &&
      c == [((Atom.edge s t).code,false),((flag s i true).code,true)]))

theorem sound {v : Nat → Prop} (st : Strict v) (s t : Mask) (i : Species)
    (c : List Literal) (ok : permitted s t i c = true) :
    ∃ l ∈ c, holds v l := by
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  rcases ok with rfl | ⟨sub,rfl⟩ | ⟨⟨ht,hs⟩,rfl⟩
  · exact ⟨_,List.mem_cons_self,st.nonempty⟩
  · exact ⟨_,List.mem_cons_self,st.fresh s t sub⟩
  · by_cases h : v (Atom.edge s t).code
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,st.gain s t i ht hs h⟩
    · exact ⟨_,List.mem_cons_self,h⟩

def check (c : List Literal) : Bool :=
  let n := (c.headD (0,false)).1 - 961
  let rate := (c.tail.headD (0,false)).1 - 1
  permitted (Fin.ofNat 64 (n/64)) (Fin.ofNat 64 n) (Fin.ofNat 6 rate) c

theorem all_sound {v : Nat → Prop} (st : Strict v) {cs : Clauses}
    (ok : cs.all check = true) : All v cs := by
  intro c hc
  exact sound st _ _ _ c (List.all_eq_true.mp ok c hc)

open Lean Elab Command in
run_cmd do
  for decl in #[``sound,``all_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.GainTest
