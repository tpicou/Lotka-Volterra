import Maths.SixSpeciesClassification.Hybrid.Wall2028Keys
import Maths.SixSpeciesClassification.Hybrid.ProgressTrio

/-! The 17 additional keys are in the outstanding part of the 557-key
list. All 65 keys are separate from the previous three templates' newly
resolved keys. Work on the source lists before passing to the finsets. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall2028Keys
open Coverage
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem trio_disjoint : ∀ k ∈ keys, k ∉ WallTrioKeys.keys := by
  decide +kernel

theorem extra_status : ∀ k ∈ extraKeys, k ∈ Extra.splitRows ∧
    k ∉ ExtraWeak11.keys ∧ k ∉ WallExtra16.keys ∧ k ∉ ProgressTrio.extraKeys := by
  decide +kernel

theorem extra_fresh : extraKeys.toFinset ⊆ ProgressTrio.extraLeft := by
  intro k hk
  obtain ⟨inside,old,prior,trio⟩ := extra_status k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside,fun h => old (List.mem_toFinset.mp h)⟩,
    fun h => prior (List.mem_toFinset.mp h)⟩,fun h => trio (List.mem_toFinset.mp h)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``trio_disjoint,``extra_status,``extra_fresh] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall2028Keys
