import Maths.SixSpeciesClassification.Hybrid.LastThreeFrameBad
import Maths.SixSpeciesClassification.Hybrid.LastThreeFrameRise

/-! All distinguished-species frames on one model. The checked subsequence
contains precisely the retained clauses, in order and with the original polarity. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
open Maths.Counterexample
open Coverage.Points (Key)
open MinorSigns (Five unitCode interactionCode appendColumn)
open MinorLinks (Dictionary Link test)
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWClauses (Atom flag faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v u : Nat → Prop}

open Masks.Core (all_append all_flat all_one all_map)
variable {p : Panel}

def trigger (p : Panel) (s : Mask) (n : Nat) : List Literal :=
  ((Atom.chosen s).code,false) :: (emit n false ++ posM p.cert s ++ [(p.pos,true)])

def atFace (p : Panel) (s : Mask) : Clauses :=
  badRows p s ++ [trigger p s (rhs p.cert false)] ++
  ((List.finRange 6).filter fun i => resident s i).map fun i => trigger p s (col p.cert i true)

def clauses (p : Panel) : Clauses :=
  (losses p.cert).flatMap (riseRows p) ++ guardRows p ++ faces.flatMap (atFace p) ++
    [(p.allow,false) :: (bads p.cert).map fun s => (p.bad s,true)]

theorem trigger_sound (b : Binds B r w v) (g : Signs B r p.cert v) (h : Slots B r w p v)
    (s : Mask) (n : Nat)
    (fires : test v n → 0 < D B r p.f ∨ ∃ j ∈ supp s, C B r p.f j < 0) :
    Sat v (trigger p s n) := by
  simp only [trigger,sat_cons,sat_append,negative,positive,sat_nil,or_false]
  by_cases hit : v (Atom.chosen s).code
  · by_cases yes : test v n
    · by_cases pass : Sat v (posM p.cert s)
      · exact Or.inr (Or.inl (Or.inr pass))
      refine Or.inr (Or.inr (h.pos.mpr (Or.inr ⟨_,(b.chosen s).mp hit,fires yes,?_⟩)))
      intro i hi
      exact le_of_not_gt fun gain => pass (witness g hi gain).2
    exact Or.inr (Or.inl (Or.inl (emit_neg yes)))
  exact Or.inl hit

theorem sound (law : WeightedFaces B r w) (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (b : Binds B r w v) (g : Signs B r p.cert v) (h : Slots B r w p v) : All v (clauses p) := by
  refine all_append (all_append (all_append (all_flat _ _ (rise_sound pp b h))
    (guard_sound law pp g h)) ?_) (all_one (allow_sound g h))
  apply all_flat
  intro s _
  refine all_append (all_append (bad_sound g h s) (all_one
    (trigger_sound b g h s _ fun yes => Or.inl (g.pos.mp yes)))) ?_
  apply all_map
  intro i hi
  have mem := (present_iff s i).mpr (List.mem_filter.mp hi).2
  exact trigger_sound b g h s _ fun yes => Or.inr ⟨i,mem,(g.loss i).mp yes⟩

theorem tests {k : Key} {dict : Dictionary} {first : Nat} {cs : Clauses}
    (panels : List Panel) (table : Nat → Tag) (large : 60501 ≤ first)
    (audit : (panels.all (fun p => checked k dict first p.cert && verified first table p)) = true)
    (subset : Core.sub (panels.flatMap clauses) cs = true) : Core.Tests k dict first cs := by
  intro B r a w v diag fit pp _ e prim bind
  let u := extend first table B r w v
  have keep (n : Nat) (hn : n < first) : u n ↔ v n := by simp [u,extend,hn]
  have pc : Core.Primaries B r a w u :=
    prim.of_agree fun n hn => keep n (lt_of_lt_of_le hn large)
  refine ⟨u,keep,Core.sub_sound subset (all_flat _ _ ?_)⟩
  intro p hp
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit p hp)
  exact sound e.law pp pc.binds (signs diag fit bind keep ok.1) (fill ok.2)

open Lean Elab Command in
run_cmd do
  for decl in #[``trigger_sound,``sound,``tests] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
