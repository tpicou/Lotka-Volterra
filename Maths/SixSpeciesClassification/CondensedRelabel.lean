import Maths.SixSpeciesClassification.CondensedCatalogue
import Maths.SixSpeciesClassification.ProfileAStateSupport

/-! Transfer the finite certificates into arbitrary species labels before
constructing any trajectories or resident sets. -/
namespace Maths.SixSpeciesClassification.CondensedCatalogue
open Maths.Counterexample ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules ProfileAProperGraphCommon CondensedFacetTransport
open RelayChain.Obstructions (Admissible)
noncomputable section

private theorem rate_relabel (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r x : State)
    (i : Fin 6) :
    perCapita (relabel σ B) (r ∘ σ) (x ∘ σ) i = perCapita B r x (σ i) := by
  unfold perCapita
  exact congrArg (r (σ i) + ·) (Equiv.sum_comp σ (fun j => B (σ i) j * x j))

private theorem sinks_relabel (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (permuted : PrincipalGrowth.PrincipalPositive 6 (-(relabel σ B)))
    (sinks : FacetSinks (relabel σ B) (r ∘ σ)) : FacetSinks B r := by
  classical
  let pull (s : Nat) := Finset.univ.filter (fun i => σ i ∈ maskFace s)
  let index (s : Nat) := Classical.choose (ProfileAStateSupport.maskFace_surjective (pull s))
  have mem (s : Nat) (i : Fin 6) : i ∈ maskFace (index s).val ↔ σ i ∈ maskFace s := by
    have eq : maskFace (index s).val = pull s :=
      Classical.choose_spec (ProfileAStateSupport.maskFace_surjective (pull s))
    rw [eq]
    simp [pull]
  have face (s : Nat) : formalFace B r (maskFace s) ∘ σ =
      formalFace (relabel σ B) (r ∘ σ) (maskFace (index s).val) := by
    apply formalFace_unique_of_principal _ _ permuted
    · intro i hi
      exact formalFace_absent _ _ _ _ (mt (mem s i).mpr hi)
    · intro i hi
      exact (rate_relabel σ B r _ i).trans
        (formalFace_resident_of_principal B r principal _ _ ((mem s i).mp hi))
  have rate (s : Nat) (i : Fin 6) :
      Rate (relabel σ B) (r ∘ σ) (index s).val i = Rate B r s (σ i) := by
    unfold Rate formalRate
    rw [← face]
    exact rate_relabel σ B r _ i
  intro k active bound absent nonempty phys
  let selected (n : Nat) := ∃ s, active s ∧ (index s).val = n
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨n,⟨s,hs,rfl⟩,terminal⟩ := sinks (σ.symm k) selected
    (by rintro _ ⟨s,_,rfl⟩; exact (index s).isLt)
    (by
      rintro _ ⟨s,hs,rfl⟩ present
      have member : σ.symm k ∈ maskFace (index s).val := by simpa [maskFace] using present
      apply absent s hs
      simpa [maskFace] using (mem s (σ.symm k)).mp member)
    ⟨(index x).val,x,hx,rfl⟩
    (by
      rintro _ ⟨s,hs,rfl⟩ i hi
      rw [← face]
      exact phys s hs _ ((mem s i).mp hi))
  refine ⟨s,hs,?_⟩
  intro t ht edge
  apply terminal (index t).val ⟨t,ht,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro eq
    have same : maskFace s = maskFace t := by
      ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [← mem s,← mem t,eq]
    have he : (⟨s,bound s hs⟩ : Fin 64) = ⟨t,bound t ht⟩ :=
      ProfileAStateSupport.maskFace_injective same
    exact edge.1 (congrArg Fin.val he)
  · intro i hi hj
    rw [rate]
    exact edge.2.1 _ ((mem t i).mp hi) (mt (mem s i).mpr hj)
  · intro i hi hj
    rw [rate]
    exact edge.2.2 _ ((mem s i).mp hi) (mt (mem t i).mpr hj)

/-- Signed membership is up to simultaneous permutation of recipients
and sources. No invariance assumption about the original flow is needed. -/
def Member (B : Interaction) : Prop :=
  ∃ k ∈ keys, ∃ σ : Equiv.Perm (Fin 6), Realizes k.1 k.2 (relabel σ B)

theorem Verified.facts (verified : Verified keys) {B : Interaction} (member : Member B)
    (r q : State) (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0) :
    ∃ hn : ∀ i, B i i < 0, Admissible (graph B hn) ∧ FacetSinks B r := by
  obtain ⟨k,mem,σ,h⟩ := member
  obtain ⟨refutation,test⟩ := verified.lookup k mem
  have ha : Admissible (graph (relabel σ B) (diagonal h)) := admissible h test
  have hn (i : Fin 6) : B i i < 0 := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact diagonal h j
  have original : Admissible (graph B hn) := by
    intro I _ _ v p orbit arrows
    let f : I ↪ Fin 6 := v.trans σ.symm.toEmbedding
    have entry (i j : I) : relabel σ B (f i) (f j) = B (v i) (v j) := by
      exact congrArg₂ B (σ.apply_symm_apply (v i)) (σ.apply_symm_apply (v j))
    have edges (i : I) : f i ≠ f (p i) ∧ relabel σ B (f (p i)) (f i) ≠ 0 := by
      rw [entry]
      exact ⟨fun h => (arrows i).1 (congrArg v (f.injective h)),(arrows i).2⟩
    have result : ∃! i, relabel σ B (f (p i)) (f i) < 0 := ha f p orbit edges
    simp only [entry] at result
    exact result
  refine ⟨hn,original,sinks_relabel σ B r (principal_of_admissible hn original)
    (principal_of_admissible (diagonal h) ha) ?_⟩
  exact facet_sinks h (r ∘ σ) (q ∘ σ) (fun i => hq (σ i))
    (fun i => (rate_relabel σ B r q i).trans (eq _)) test refutation

end
end Maths.SixSpeciesClassification.CondensedCatalogue
