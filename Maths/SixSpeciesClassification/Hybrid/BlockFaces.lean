import Maths.SixSpeciesClassification.Hybrid.Singleton
import Maths.SixSpeciesClassification.AdmissibleSign

/-! Split a realization at a source cut. Formal resident systems on the
source can be padded on every support. Formal systems on the receiving
side can be padded whenever the source is present. -/
namespace Maths.SixSpeciesClassification.Hybrid.Block
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
open ProfileAFormalFaces (formalFace formalFace_absent formalFace_unique_of_principal
  formalFace_resident_of_principal)
open _root_.Maths.SixSpeciesClassification.Hybrid.Singleton (intrinsicAt intrinsic_eq)
noncomputable section

/-- No off-diagonal interaction outside D × D. -/
def Supported (B : Interaction) (D : Face) : Prop :=
  ∀ i j, i ≠ j → B i j ≠ 0 → i ∈ D ∧ j ∈ D

def pad (B : Interaction) (D : Face) : Interaction :=
  fun i j => if i = j ∨ (i ∈ D ∧ j ∈ D) then B i j else 0

theorem supported_pad (B : Interaction) (D : Face) : Supported (pad B D) D := by
  intro i j ne present
  by_contra absent
  exact present (by simp [pad,ne,absent])

theorem pad_neg {B : Interaction} (D : Face) (hn : ∀ i, B i i < 0) :
    ∀ i, pad B D i i < 0 := by
  intro i
  simpa [pad] using hn i

theorem pad_embeds {B : Interaction} (D : Face) (hn : ∀ i, B i i < 0) :
    Embeds (graph (pad B D) (pad_neg D hn)) (graph B hn) := by
  refine ⟨Function.Embedding.refl _, ?_⟩
  intro i j _
  change (0 < pad B D i j → 0 < B i j) ∧ (pad B D i j < 0 → B i j < 0)
  unfold pad
  split
  · exact ⟨id,id⟩
  · simp

private theorem centered (B : Interaction) (r q : State)
    (eq : ∀ i, perCapita B r q i = 0) (x : State) (i : Species) :
    perCapita B r x i = ∑ j, B i j * (x j - q j) := by
  have e := eq i
  unfold perCapita at e ⊢
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [e]

/-- No pointwise convergence is used. The outside coordinates are
replaced by q only on the formal resident system of this support. -/
theorem freeze (B : Interaction) (r q : State)
    (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (D S : Face) (fs : feasible B r S)
    (input : ∀ i ∈ D, ∀ j ∉ D, B i j * (formalFace B r S j - q j) = 0) :
    feasible (pad B D) (intrinsicAt (pad B D) q) (S ∪ Dᶜ) ∧
    ∀ i ∈ D, rate (pad B D) (intrinsicAt (pad B D) q) (S ∪ Dᶜ) i = rate B r S i := by
  let C := pad B D
  let s := intrinsicAt C q
  let x := formalFace B r S
  let y : State := fun i => if i ∈ D then x i else q i
  have principal := principal_of_admissible hn ha
  have adm : Admissible (graph C (pad_neg D hn)) :=
    RelayChain.Obstructions.admissible_of_embedding (pad_embeds D hn) ha
  have matchRate (i) (hi : i ∈ D) : perCapita C s y i = perCapita B r x i := by
    rw [centered C s q (intrinsic_eq C q) y i, centered B r q eq x i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ D
    · simp [y,C,pad,hi,hj]
    · have zero : B i j * (x j - q j) = 0 := input i hi j hj
      rw [zero]
      simp [y,hj]
  have outside (i) (hi : i ∉ D) : perCapita C s y i = 0 := by
    rw [centered C s q (intrinsic_eq C q) y i]
    apply Finset.sum_eq_zero
    intro j _
    by_cases same : i = j
    · subst j
      simp [y,hi]
    · simp [C,pad,hi,same]
  have xf : y = formalFace C s (S ∪ Dᶜ) := by
    apply formalFace_unique_of_principal C s (principal_of_admissible (pad_neg D hn) adm)
    · intro i hi
      simp only [Finset.mem_union,Finset.mem_compl,not_or,not_not] at hi
      simp [y,hi.2,x,hi.1]
    · intro i mem
      by_cases hi : i ∈ D
      · have hs := (Finset.mem_union.mp mem).resolve_right
          (fun h => (Finset.mem_compl.mp h) hi)
        exact (matchRate i hi).trans (formalFace_resident_of_principal B r principal S i hs)
      · exact outside i hi
  constructor
  · intro i mem
    change 0 < formalFace C s (S ∪ Dᶜ) i
    rw [← xf]
    by_cases hi : i ∈ D
    · have hs := (Finset.mem_union.mp mem).resolve_right (fun h => (Finset.mem_compl.mp h) hi)
      simpa only [y,ite_eq_left hi] using fs i hs
    · simpa only [y,ite_eq_right hi] using hq i
  · intro i hi
    change perCapita C s (formalFace C s (S ∪ Dᶜ)) i = perCapita B r x i
    rw [← xf]
    exact matchRate i hi

/-- On a source the padded formal equations apply on every support,
so a blocked prefix induces one for the padded source equations. -/
theorem source_blocked (B : Interaction) (r q : State)
    (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (U : Face) (closed : ∀ i ∈ U, ∀ j ∉ U, B i j = 0)
    (P : Face) (blocked : Blocked (feasible B r) (rate B r) P) :
    Blocked (feasible (pad B U) (intrinsicAt (pad B U) q))
      (rate (pad B U) (intrinsicAt (pad B U) q)) (P ∪ Uᶜ) := by
  intro i missing
  simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at missing
  obtain ⟨S,inc,absent,fs,nonpos⟩ := blocked i missing.1
  obtain ⟨valid,rates⟩ := freeze B r q hn ha hq eq U S fs
    (fun a h b g => by rw [closed a h b g,zero_mul])
  refine ⟨S ∪ Uᶜ,?_,?_,valid,?_⟩
  · intro j hj
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hj).imp_left (fun h => inc h))
  · simp [absent,missing.2]
  · rw [rates i missing.2]
    exact nonpos

/-- On the sink the padded formal equations apply above the source.
The rates outside the source are preserved exactly. -/
theorem sink_freeze (B : Interaction) (r q : State)
    (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (U : Face) (closed : ∀ i ∈ U, ∀ j ∉ U, B i j = 0)
    (S : Face) (inc : U ⊆ S) (fs : feasible B r S) :
    feasible (pad B Uᶜ) (intrinsicAt (pad B Uᶜ) q) S ∧
    ∀ i ∉ U, rate (pad B Uᶜ) (intrinsicAt (pad B Uᶜ) q) S i = rate B r S i := by
  have same := initial_resident_agreement hn ha r (formalFace B r S) q U closed
    (fun i hi => formalFace_resident_of_principal B r (principal_of_admissible hn ha) S i
      (inc hi)) eq
  have frozen := freeze B r q hn ha hq eq Uᶜ S fs (by
    intro i _ j hj
    have hu : j ∈ U := by simpa using hj
    rw [same j hu,sub_self,mul_zero])
  rw [compl_compl,Finset.union_eq_left.mpr inc] at frozen
  exact ⟨frozen.1,fun i hi => frozen.2 i (Finset.mem_compl.mpr hi)⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``pad_embeds, ``supported_pad, ``freeze, ``source_blocked, ``sink_freeze] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Block
