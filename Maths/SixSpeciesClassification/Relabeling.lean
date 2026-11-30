import Maths.Counterexample.Counterexample

/-! Relabeling acts simultaneously on species, parameters and solutions. -/

namespace Maths.SixSpeciesClassification
open Maths.Counterexample
noncomputable section

def relabel (σ : Equiv.Perm (Fin 6)) (B : Interaction) : Interaction :=
  fun i j => B (σ i) (σ j)

private def pull (σ : Equiv.Perm (Fin 6)) (z : State) : State := z ∘ σ

@[simp] private theorem relabel_inverse (σ : Equiv.Perm (Fin 6)) (B : Interaction) :
    relabel σ (relabel σ.symm B) = B := by ext i j; simp [relabel]

@[simp] private theorem pull_inverse (σ : Equiv.Perm (Fin 6)) (z : State) :
    pull σ (pull σ.symm z) = z := by ext i; simp [pull]

private theorem growth_relabel (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r z : State)
    (i : Fin 6) : perCapita (relabel σ B) (pull σ r) (pull σ z) i = perCapita B r z (σ i) := by
  unfold perCapita
  exact congrArg (r (σ i) + ·) (Equiv.sum_comp σ (fun j => B (σ i) j * z j))

private theorem permanent_pull (σ : Equiv.Perm (Fin 6)) {B : Interaction} {r : State}
    (hp : Permanent B r) : Permanent (relabel σ B) (pull σ r) := by
  obtain ⟨δ,hδ,h⟩ := hp
  refine ⟨δ,hδ,?_⟩
  intro x h₀ hx i ε hε
  let y (t : ℝ) := pull σ.symm (x t)
  have hy₀ (j : Fin 6) : 0 < y 0 j := h₀ (σ.symm j)
  have hy (t : ℝ) (ht : 0 ≤ t) (j : Fin 6) :
      HasDerivAt (fun s => y s j) (y t j * perCapita B r (y t) j) t := by
    have e := growth_relabel σ B r (y t) (σ.symm j)
    simp only [Equiv.apply_symm_apply] at e
    change perCapita (relabel σ B) (pull σ r) (pull σ (pull σ.symm (x t))) _ = _ at e
    rw [pull_inverse] at e
    rw [← e]
    exact hx t ht (σ.symm j)
  simpa only [y,pull,Function.comp_apply,Equiv.symm_apply_apply] using h y hy₀ hy (σ i) ε hε

private theorem qualitative_pull (σ : Equiv.Perm (Fin 6)) {A : Interaction}
    (hq : QualitativelyPermanent A) : QualitativelyPermanent (relabel σ A) := by
  intro C hC r hpos
  obtain ⟨z,hz,he⟩ := hpos
  have hshape (i j : Fin 6) :
      (relabel σ.symm C i j < 0 ↔ A i j < 0) ∧
      (0 < relabel σ.symm C i j ↔ 0 < A i j) := by
    simpa [relabel] using hC (σ.symm i) (σ.symm j)
  have hp := hq (relabel σ.symm C) hshape (pull σ.symm r)
    ⟨pull σ.symm z, fun i => hz (σ.symm i),
      fun i => (growth_relabel σ.symm C r z i).trans (he (σ.symm i))⟩
  simpa only [relabel_inverse,pull_inverse] using permanent_pull σ hp

/-- Qualitative permanence is invariant under simultaneous permutation of
species rows and columns, including all compatible parameter realizations. -/
theorem qualitative_relabel_iff (σ : Equiv.Perm (Fin 6)) (A : Interaction) :
    QualitativelyPermanent (relabel σ A) ↔ QualitativelyPermanent A := by
  refine ⟨fun h => ?_, qualitative_pull σ⟩
  have heq : relabel σ.symm (relabel σ A) = A := by ext i j; simp [relabel]
  simpa only [heq] using qualitative_pull σ.symm h

/-- Every species relabeling of the six-species counterexample fails. -/
theorem witness_relabel_fails (σ : Equiv.Perm (Fin 6)) :
    ¬ QualitativelyPermanent (relabel σ realWitness) := by
  have hf : ¬ QualitativelyPermanent realWitness := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hf⟩ := six_species_counterexample
    exact hf
  exact fun h => hf ((qualitative_relabel_iff σ realWitness).mp h)

end
end Maths.SixSpeciesClassification
