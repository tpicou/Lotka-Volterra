import Maths.SixSpeciesClassification.Hybrid.LastThreeFrameGuard

/-! An actual loss with a positive resident coefficient uses a retained loss slot. -/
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

open Masks.Core (all_append all_one)
variable {p : Panel} {c : Certificate} {s : Mask} {i : Species}

def posM (c : Certificate) (s : Mask) : List Literal :=
  (possible c s).flatMap fun i => emit (col c i false) true

def badRows (p : Panel) (s : Mask) : Clauses :=
  if s ∈ bads p.cert then
    [[(p.bad s,false),(p.loss s,true)]] ++ [[(p.bad s,false)] ++ posM p.cert s]
  else []

theorem witness (g : Signs B r c v) (hi : i ∈ supp s) (gain : 0 < C B r c.frame i) :
    i ∈ possible c s ∧ Sat v (posM c s) := by
  have yes := (g.gain i).mpr gain
  have mem : i ∈ possible c s := (possible_iff c s i).mpr ⟨hi,
    fun zero => by simp [test,zero] at yes⟩
  obtain ⟨lit,hit,ok⟩ := emit_pos yes
  exact ⟨mem,lit,List.mem_flatMap.mpr ⟨i,mem,hit⟩,ok⟩

theorem bad_sound (g : Signs B r p.cert v) (h : Slots B r w p v) (s : Mask) :
    All v (badRows p s) := by
  unfold badRows
  split
  · rename_i hs
    have loss : s ∈ losses p.cert := (List.mem_filter.mp hs).1
    refine all_append (all_one ?_) (all_one ?_)
    · simp only [sat_cons,sat_nil,or_false,positive,negative]
      by_cases bad : v (p.bad s)
      · exact Or.inr ((h.loss _ loss).mpr ((h.bad _ hs).mp bad).1)
      exact Or.inl bad
    · rw [List.singleton_append,sat_cons,negative]
      by_cases bad : v (p.bad s)
      · obtain ⟨_,i,hi,pos⟩ := (h.bad s hs).mp bad
        exact Or.inr (witness g hi pos).2
      exact Or.inl bad
  intro c hc
  contradiction

theorem allow_sound (g : Signs B r p.cert v) (h : Slots B r w p v) :
    Sat v ((p.allow,false) :: (bads p.cert).map fun s => (p.bad s,true)) := by
  rw [sat_cons,negative]
  by_cases ok : v p.allow
  · obtain ⟨T,loss,i,hi,pos⟩ := h.allow.mp ok
    obtain ⟨s,rfl⟩ := ProfileAStateSupport.maskFace_surjective T
    obtain ⟨j,hj,abs,_⟩ := loss.2
    have hl := losses_mem ((out_iff p.cert s j).mpr ⟨hj,abs⟩)
    have hb := bads_mem hl (witness g hi pos).1
    exact Or.inr ⟨(p.bad s,true),List.mem_map.mpr ⟨s,hb,rfl⟩,
      (h.bad _ hb).mpr ⟨loss,i,hi,pos⟩⟩
  exact Or.inl ok

open Lean Elab Command in
run_cmd do
  for decl in #[``witness,``bad_sound,``allow_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
