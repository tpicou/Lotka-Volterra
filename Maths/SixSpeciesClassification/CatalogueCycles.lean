import Maths.SixSpeciesClassification.GraphDecision
import Maths.SixSpeciesClassification.CatalogueAntichain

/-! Every catalogue entry passes the simple-cycle condition. Consequently
every proper edge deletion satisfies the complete graph criterion. -/
namespace Maths.SixSpeciesClassification.CatalogueCycles
open RelayChain.Obstructions (Pattern Admissible Embeds)
open Maths.Counterexample

private def padded (s : Seed) : GraphDecision.Input := fun i j => s.integerEntry i j

private theorem padded_diagonal (s : Seed) (i : Fin 6) : ((padded s i i : ℤ) : ℝ) < 0 := by
  simp [padded,Seed.integerEntry]

private theorem padded_embedding (s : Seed) (size : s.rows.length ≤ 6) : Embeds s.graph
    (graph (fun i j => (padded s i j : ℝ)) (padded_diagonal s)) := by
  let f : Fin s.rows.length ↪ Fin 6 := Fin.castLEEmb size
  refine ⟨f,fun i j _ => ?_⟩
  erw [matrix_eq_code s i j]
  exact ⟨id,id⟩

private def row (i : Fin 49) := catalogue[i.val]'(by simpa only [catalogue_checked.1] using i.isLt)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
private theorem rows : ∀ i : Fin 49,
    (row i).rows.length ≤ 6 ∧ GraphDecision.cycleAccepts (padded (row i)) = true := by
  intro i
  fin_cases i <;> (as_aux_lemma => decide +kernel)

theorem catalogue_admissible {s : Seed} (hs : s ∈ catalogue) : Admissible s.graph := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
  let i : Fin 49 := ⟨k,by simpa only [catalogue_checked.1] using hk⟩
  obtain ⟨size,yes⟩ := rows i
  change Admissible (row i).graph
  apply RelayChain.Obstructions.admissible_of_embedding (padded_embedding (row i) size)
  exact (GraphDecision.cycleAccepts_iff (padded (row i)) _ (padded_diagonal (row i))
    (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)).mp yes

/-- A strict signed edge subgraph of a listed seed passes both graph tests,
including every relabeling of all 49 entries. -/
theorem proper_subgraph_criterion {s : Seed} (hs : s ∈ catalogue) {P : Pattern}
    (sub : Embeds P s.graph) (strict : (CatalogueAntichain.arcs P).card <
      (CatalogueAntichain.arcs s.graph).card) : Criterion P :=
  ⟨RelayChain.Obstructions.admissible_of_embedding sub (catalogue_admissible hs),
    CatalogueAntichain.proper_subgraph_avoids hs sub strict⟩

/-- Every listed graph fails the criterion, and all its strict signed
subgraphs pass, whether vertices or only off-diagonal edges are removed. -/
theorem minimal_graph_failure {s : Seed} (hs : s ∈ catalogue) :
    ¬ Criterion s.graph ∧ ∀ P : Pattern, Embeds P s.graph →
      (Fintype.card P.V < s.rows.length ∨
        (CatalogueAntichain.arcs P).card < (CatalogueAntichain.arcs s.graph).card) →
      Criterion P := by
  refine ⟨fun h => h.2 s hs ⟨Function.Embedding.refl _,fun _ _ _ => ⟨id,id⟩⟩,?_⟩
  intro P sub strict
  rcases strict with size | edges
  · refine ⟨RelayChain.Obstructions.admissible_of_embedding sub (catalogue_admissible hs),?_⟩
    intro t ht copy
    obtain rfl := CatalogueAntichain.antichain ht hs (embeds_trans copy sub)
    obtain ⟨f,_⟩ := copy
    have le := Fintype.card_le_of_injective _ f.injective
    exact size.not_ge (by simpa only [Fintype.card_fin] using le)
  · exact proper_subgraph_criterion hs sub edges

end Maths.SixSpeciesClassification.CatalogueCycles
