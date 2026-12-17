import Maths.SixSpeciesClassification.Hybrid.LastThreeFrameSlots

/-! Loss summaries and strict gains for the distinguished species in a frame. -/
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

open ProfileAFormalFaces (formalRate_resident_of_principal)
open Masks.Core (all_append all_one all_map)
variable {p : Panel}

def decay (s : Mask) (i : Species) : Literal := ((flag s i false).code,true)

def riseRows (p : Panel) (s : Mask) : Clauses :=
  [[(p.loss s,false),((Atom.chosen s).code,true)]] ++
  [[(p.loss s,false)] ++ (out p.cert s).map (decay s)] ++
  (out p.cert s).map fun j =>
    [(p.rise,true),((Atom.chosen s).code,false),((flag s j true).code,false)] ++
    ((out p.cert s).filter (· != j)).map (decay s)

theorem rise_sound (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (b : Binds B r w v) (h : Slots B r w p v) (s : Mask) (hs : s ∈ losses p.cert) :
    All v (riseRows p s) := by
  refine all_append (all_append (all_one ?_) (all_one ?_)) ?_
  · simp only [sat_cons,negative,positive,sat_nil,or_false]
    exact or_iff_not_imp_left.mpr fun hit => (b.chosen _).mpr ((h.loss _ hs).mp (not_not.mp hit)).1
  · rw [List.singleton_append,sat_cons,negative]
    by_cases hl : v (p.loss s)
    · obtain ⟨_,i,hi,abs,bad⟩ := (h.loss _ hs).mp hl
      have mem := (out_iff p.cert s i).mpr ⟨hi,abs⟩
      exact Or.inr ⟨decay s i,List.mem_map.mpr ⟨i,mem,rfl⟩,(b.neg s i abs).mpr bad⟩
    exact Or.inl hl
  · apply all_map
    intro j hj
    obtain ⟨axis,abs⟩ := (out_iff p.cert s j).mp hj
    simp only [List.cons_append,List.nil_append,sat_cons,negative,positive]
    by_cases hit : v (Atom.chosen s).code
    · by_cases gain : v (flag s j true).code
      · have pos := (b.pos s j abs).mp gain
        by_cases rise : v p.rise
        · exact Or.inl rise
        have bad : ¬ ∀ i ∈ p.f.P, 0 ≤ rate B r (supp s) i :=
          fun hi => rise (h.rise.mpr ⟨_,(b.chosen s).mp hit,⟨j,axis,pos⟩,hi⟩)
        push Not at bad
        obtain ⟨i,hi,neg⟩ := bad
        have miss : i ∉ supp s := fun hmem =>
          neg.ne (formalRate_resident_of_principal B r pp _ i hmem)
        have ne : i ≠ j := fun eq => neg.not_ge (eq.symm ▸ pos.le)
        have mem := (out_iff p.cert s i).mpr ⟨hi,miss⟩
        refine Or.inr (Or.inr (Or.inr ⟨decay s i,List.mem_map.mpr ⟨i,?_,rfl⟩,
          (b.neg s i miss).mpr neg⟩))
        exact List.mem_filter.mpr ⟨mem,by simp [ne]⟩
      exact Or.inr (Or.inr (Or.inl gain))
    exact Or.inr (Or.inl hit)

open Lean Elab Command in
run_cmd do
  for decl in #[``rise_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Signed
