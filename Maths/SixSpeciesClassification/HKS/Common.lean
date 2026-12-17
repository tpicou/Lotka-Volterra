import Maths.SixSpeciesClassification.Relabeling
import Maths.LotkaVolterra.Permanence

/-! Invariance of the common ecological predicate under a change of species
labels. This argument works for arbitrary matrices, including those whose
cycles violate the sign condition. -/
namespace Maths.SixSpeciesClassification.HKS
open Maths.Counterexample (Interaction State)
open Maths.LotkaVolterra

private theorem undo_relabel (σ : Equiv.Perm (Fin 6)) (B : Interaction) :
    relabel σ.symm (relabel σ B) = B := by
  ext i j
  simp [relabel]

private theorem growth_pull (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r z : State)
    (i : Fin 6) :
    growth (relabel σ B) (r ∘ σ) (z ∘ σ) i = growth B r z (σ i) := by
  unfold growth
  exact congrArg (r (σ i) + ·) (Equiv.sum_comp σ (fun j => B (σ i) j * z j))

private theorem solution_pull (σ : Equiv.Perm (Fin 6)) {B : Interaction} {r : State}
    {x : ℝ → State} (hx : Solution B r x) :
    Solution (relabel σ B) (r ∘ σ) (fun t => x t ∘ σ) := by
  intro t ht i
  rw [growth_pull]
  exact hx t ht (σ i)

private theorem permanent_pull (σ : Equiv.Perm (Fin 6)) {B : Interaction} {r : State}
    (hp : Permanent B r) : Permanent (relabel σ B) (r ∘ σ) := by
  obtain ⟨exists_sol,lo,hi,hlo,gap,bound⟩ := hp
  constructor
  · intro z hz
    obtain ⟨x,start,hx,positive⟩ := exists_sol (z ∘ σ.symm) (fun i => hz (σ.symm i))
    exact ⟨fun t => x t ∘ σ, by ext i; simp [start], solution_pull σ hx,
      fun t ht i => positive t ht (σ i)⟩
  · refine ⟨lo,hi,hlo,gap,?_⟩
    intro x hx sol
    have back : Solution B r (fun t => x t ∘ σ.symm) := by
      simpa [undo_relabel, Function.comp_def] using solution_pull σ.symm sol
    filter_upwards [bound _ (fun j => hx (σ.symm j)) back] with t ht i
    simpa using ht (σ i)

private theorem qualitative_pull (σ : Equiv.Perm (Fin 6)) {A : Interaction}
    (hp : QualitativelyPermanent A) : QualitativelyPermanent (relabel σ A) := by
  rintro B signs r ⟨z,hz,eq⟩
  have shape : SameSigns (relabel σ.symm B) A := by
    intro i j
    simpa [relabel] using signs (σ.symm i) (σ.symm j)
  have h := hp _ shape (r ∘ σ.symm)
    ⟨z ∘ σ.symm, fun i => hz (σ.symm i),
      fun i => (growth_pull σ.symm B r z i).trans (eq (σ.symm i))⟩
  simpa [Function.comp_def] using permanent_pull σ h

/-- Global existence from every positive start and the eventual uniform bounds
on all forward solutions are preserved in both directions. -/
theorem common_relabel_iff (σ : Equiv.Perm (Fin 6)) (A : Interaction) :
    Maths.LotkaVolterra.QualitativelyPermanent (relabel σ A) ↔
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  refine ⟨fun h => ?_, qualitative_pull σ⟩
  simpa only [undo_relabel] using qualitative_pull σ.symm h

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let decl := ``common_relabel_iff
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.HKS
