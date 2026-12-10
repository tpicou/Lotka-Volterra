import Maths.SixSpeciesClassification.Classification

/-! Each catalogue graph is strongly connected in the cut formulation.
In a topological block ordering, an embedded seed lies in a single block. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample RelayChain.Obstructions

private def cutTest (s : Seed) : Prop :=
  ∀ S : Finset (Fin s.rows.length), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j ∉ S, s.integerEntry i j ≠ 0

private def row (i : Fin 49) := catalogue[i.val]'(by simpa only [catalogue_checked.1] using i.isLt)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem all_cuts : ∀ i : Fin 49, 5 ≤ (row i).rows.length ∧ cutTest (row i) := by
  intro i
  unfold cutTest
  fin_cases i <;> (as_aux_lemma => decide +kernel)

/-- Every nonempty proper vertex set of a catalogue entry receives an
edge from outside the set. -/
theorem catalogue_incoming_cut {s : Seed} (hs : s ∈ catalogue)
    (S : Finset s.graph.V) (inh : S.Nonempty) (proper : S ≠ Finset.univ) :
    ∃ i ∈ S, ∃ j ∉ S, s.graph.matrix i j ≠ 0 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
  let i : Fin 49 := ⟨k,by simpa only [catalogue_checked.1] using hk⟩
  obtain ⟨a,mem,b,outside,edge⟩ := (all_cuts i).2 S inh proper
  refine ⟨a,mem,b,outside,?_⟩
  change (row i).graph.matrix a b ≠ 0
  rw [matrix_eq_code (row i) a b]
  exact_mod_cast edge

/-- A host with a topological ordering by blocks of at most four species
avoids all 49 signed obstructions. -/
theorem catalogue_avoided_by_small_blocks {A : Interaction} (hn : ∀ i, A i i < 0)
    (block : Fin 6 → Fin 6)
    (small : ∀ k, (Finset.univ.filter (fun i => block i = k)).card ≤ 4)
    (closed : ∀ i j, block i < block j → A i j = 0) :
    ∀ s ∈ catalogue, ¬ Embeds s.graph (graph A hn) := by
  classical
  intro s hs copy
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
  let idx : Fin 49 := ⟨k,by simpa only [catalogue_checked.1] using hk⟩
  have size := (all_cuts idx).1
  obtain ⟨f,edges⟩ := copy
  let b (i : (row idx).graph.V) := block (f i)
  obtain ⟨i,_,min⟩ := Finset.exists_min_image Finset.univ b
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let S := Finset.univ.filter fun j => b j = b i
  have inh : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have all : S = Finset.univ := by
    by_contra proper
    have member : row idx ∈ catalogue := List.getElem_mem ..
    obtain ⟨a,mem,j,outside,nonzero⟩ := catalogue_incoming_cut member S inh proper
    have ne : a ≠ j := fun h => outside (h ▸ mem)
    have diff : b j ≠ b i := fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have lt : b a < b j := ((Finset.mem_filter.mp mem).2).trans_lt
      (lt_of_le_of_ne (min _ (Finset.mem_univ _)) diff.symm)
    have zero := closed (f a) (f j) lt
    rcases lt_or_gt_of_ne nonzero with neg | pos
    · exact ((edges a j ne).2 neg).ne zero
    · exact ((edges a j ne).1 pos).ne' zero
  have count : (row idx).rows.length ≤ (Finset.univ.filter (fun j => block j = b i)).card := by
    have inc := Finset.card_le_card_of_injOn (s := S)
      (t := Finset.univ.filter (fun j => block j = b i)) f
      (fun j h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩)
      f.injective.injOn
    simpa only [all,Finset.card_univ,Fintype.card_fin] using inc
  have bound := count.trans (small (b i))
  omega

end Maths.SixSpeciesClassification
