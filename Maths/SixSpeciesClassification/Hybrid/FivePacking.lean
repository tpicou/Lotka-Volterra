import Maths.SixSpeciesClassification.Hybrid.FiveOrder
import Maths.SixSpeciesClassification.Hybrid.CoverageClauses

/-! The topological order fixes the signs. Compress the 20 off-diagonal
positions among the first five labels and restore the isolated sixth label. -/
namespace Maths.SixSpeciesClassification.Hybrid.Five
open Maths.Counterexample Coverage
open Block (StrongOn Supported)

def panel : Face := ({5}ᶜ)

def dense (k : Slot) : Slot := ⟨4*(k.val / 5) + k.val % 5,by omega⟩

def sparse (k : Slot) : Slot :=
  ⟨if k.val < 20 then 5*(k.val / 4) + k.val % 4 else 0, by split <;> omega⟩

def compress (b : Bits) : Bits := fun k => b (sparse k)

def expand (b : Bits) : Bits := fun k =>
  if source k = 5 ∨ target k = 5 then false else b (dense k)

theorem dense_sparse :
    ∀ k : Slot, source k ≠ 5 → target k ≠ 5 →
      (dense k).val < 20 ∧ sparse (dense k) = k := by decide +kernel

theorem expand_mono {a b : Bits} (le : Below a b) : Below (expand a) (expand b) := by
  intro k
  unfold expand
  split
  · exact id
  · exact le _

theorem expand_compress (A : Interaction) (k : Vertex) (padK : Supported A ({k}ᶜ))
    (σ : Equiv.Perm Vertex) (last : σ 5 = k) :
    expand (compress (support (relabel σ A))) = support (relabel σ A) := by
  funext t
  by_cases outside : source t = 5 ∨ target t = 5
  · rw [expand,ite_eq_left outside]
    have zero : A (σ (target t)) (σ (source t)) = 0 := by
      by_contra nz
      obtain ⟨a,b⟩ := padK _ _ (σ.injective.ne (pair_slot t).1.symm) nz
      rcases outside with out|out
      · exact (Finset.mem_compl.mp b) (Finset.mem_singleton.mpr ((congrArg σ out).trans last))
      · exact (Finset.mem_compl.mp a) (Finset.mem_singleton.mpr ((congrArg σ out).trans last))
    change false = decide (A (σ (target t)) (σ (source t)) ≠ 0)
    simp [zero]
  · obtain ⟨hi,hj⟩ := not_or.mp outside
    rw [expand,ite_eq_right outside,compress,(dense_sparse t hi hj).2]

def ConnectedOnFive (b : Bits) : Prop :=
  ∀ S : Face, S.Nonempty → S ⊂ panel →
    ∃ i ∈ S, ∃ j ∈ panel, j ∉ S ∧ b (slot j i) = true

theorem connected_five {A : Interaction} {k : Vertex} (strong : StrongOn A ({k}ᶜ))
    (σ : Equiv.Perm Vertex) (last : σ 5 = k) :
    ConnectedOnFive (support (relabel σ A)) := by
  have onPanel (i : Vertex) : σ i ∈ ({k}ᶜ : Face) ↔ i ∈ panel := by
    rw [← last]
    simp [panel]
  intro S ne proper
  by_contra miss
  apply strong (S.map σ.toEmbedding) ne.map
  · constructor
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
      exact (onPanel a).mpr (proper.1 ha)
    · intro all
      apply proper.2
      intro i hi
      obtain ⟨j,hj,e⟩ := Finset.mem_map.mp (all ((onPanel i).mpr hi))
      exact σ.injective e ▸ hj
  · intro i hi j hj absent
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,rfl⟩ := σ.surjective j
    have hb : b ∉ S := fun h => absent (Finset.mem_map.mpr ⟨b,h,rfl⟩)
    have bn : b ≠ a := fun h => hb (h.symm ▸ ha)
    by_contra nz
    exact miss ⟨a,ha,b,(onPanel b).mp hj,hb,(support_slot (relabel σ A) bn).mpr nz⟩

def Viable (b : Bits) : Prop :=
  ConnectedOnFive (expand b) ∧ GraphDecision.accepts (input (expand b)) = true

theorem represent (A : Interaction) (hn : ∀ i, A i i < 0) (hc : Criterion (graph A hn))
    (k : Vertex) (padK : Supported A ({k}ᶜ)) (strong : StrongOn A ({k}ᶜ)) :
    ∃ (b : Bits) (σ : Equiv.Perm Vertex), Viable b ∧
      SameSigns (matrix (expand b)) (relabel σ A) := by
  obtain ⟨σ,last,forward⟩ := ordered_five A hn hc.1 k padK strong
  let b := compress (support (relabel σ A))
  have exactBits : expand b = support (relabel σ A) := expand_compress A k padK σ last
  have signs : SameSigns (matrix (expand b)) (relabel σ A) := by
    rw [exactBits]
    exact matrix_signs (relabel σ A) (fun i => hn (σ i)) forward
  refine ⟨b,σ,⟨?_,(accepts_iff _).mpr ?_⟩,signs⟩
  · rw [exactBits]
    exact connected_five strong σ last
  · exact criterion_of_embedding (H := graph A hn) ⟨σ.toEmbedding,fun i j _ =>
      ⟨(signs i j).2.mp,(signs i j).1.mp⟩⟩ hc

open Lean Elab Command in
run_cmd do
  for decl in #[``dense_sparse, ``expand_compress, ``connected_five, ``represent] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Five
