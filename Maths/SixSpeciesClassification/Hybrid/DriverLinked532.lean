import Maths.SixSpeciesClassification.Hybrid.LastThreeGlue
import Maths.SixSpeciesClassification.Hybrid.DriverGraph532
import Maths.SixSpeciesClassification.Hybrid.DriverRequired532

/-! Point 532. Keep all numbering from the original driver and line query.
Every retained ordered and saturation clause is a sublist member of
the full sound block with identical literal signs and order. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace532
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

def layout : Core.Layout := ⟨62369,467702,515585,by decide,by decide,by decide⟩

def rest : Clauses := cramer ++ (walls ++ (columns ++ (incidence ++ (connected ++ dynamic))))

theorem blocks_checked :
    Core.sub (Core.ordered layout) ordered = true ∧
    Core.sub (Core.saturation layout) saturation = true := by decide +kernel

theorem short : ((weak ++ gains).all fun c => c.all fun l => decide (l.1 < 60501)) = true := by
  decide +kernel

theorem free : (rest.all fun c => c.all fun l => Core.freeSlot layout l.1) = true := by
  decide +kernel

theorem join_rest {v : Nat → Prop} (graph : All v (weak ++ gains))
    (ord : All v ordered) (sat : All v saturation) (h : All v rest) : All v early := by
  obtain ⟨w,g⟩ := Core.split_all graph
  unfold rest at h
  obtain ⟨cr,h⟩ := Core.split_all h
  obtain ⟨wa,h⟩ := Core.split_all h
  obtain ⟨col,h⟩ := Core.split_all h
  obtain ⟨inc,h⟩ := Core.split_all h
  obtain ⟨conn,dyn⟩ := Core.split_all h
  exact assemble w cr wa col inc g ord conn sat dyn

theorem models_of_rest (h : Core.Remaining (0x7e6150810,0x4c0050000) rest) : Core.Models (0x7e6150810,0x4c0050000) early :=
  Core.models_of_remaining layout graph_sound gains_sound short
    blocks_checked.1 blocks_checked.2 free join_rest h

theorem required_of_rest (h : Core.Remaining (0x7e6150810,0x4c0050000) rest) : WallInput.Required (0x7e6150810,0x4c0050000) :=
  required (models_of_rest h)

open Lean Elab Command in
run_cmd do
  for decl in #[``blocks_checked,``short,``free,``join_rest,``models_of_rest,``required_of_rest] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace532
