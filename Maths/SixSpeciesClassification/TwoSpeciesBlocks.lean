import Maths.SixSpeciesClassification.ComponentInvasion
import Maths.SixSpeciesClassification.NecessaryFeedback
import Maths.SixSpeciesClassification.CatalogueConnectivity

/-! Permanence from the signs alone for a topological ordering of blocks
of size at most two. In a two-species block, a boundary equilibrium with
a resident has just one invader. Only the empty face constrains the weights. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample RelayChain.Obstructions

private def frozen (B : Interaction) (r z : State) (D : Finset (Fin 6)) (y : State) :=
  perCapita B r (fun j => if j ∈ D then y j else z j)

private theorem block_invader {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r z : State) (hz : ∀ i, 0 < z i)
    (eq : ∀ i, perCapita B r z i = 0) (D S : Finset (Fin 6)) (y : State)
    (resident : ∀ i ∈ D, i ∈ S → frozen B r z D y i = 0)
    (absent : ∀ i ∈ D, i ∉ S → y i = 0) (missing : ∃ i ∈ D, i ∉ S) :
    ∃ i ∈ D, i ∉ S ∧ 0 < frozen B r z D y i := by
  classical
  let x j := if j ∈ D then y j else z j
  let v j := x j - z j
  obtain ⟨j,hj,away⟩ := missing
  have nz : v ≠ 0 := by
    intro zero
    have h := congrFun zero j
    simp [v,x,hj,absent j hj away,(hz j).ne'] at h
  obtain ⟨i,h⟩ := admissible_sign_property hn ha v nz
  have diff : (∑ j, B i j * v j) = frozen B r z D y i := by
    simp only [v,mul_sub,Finset.sum_sub_distrib,frozen,perCapita,x]
    have e := eq i
    unfold perCapita at e
    linarith
  rw [diff] at h
  by_cases d : i ∈ D
  · by_cases s : i ∈ S
    · simp [resident i d s] at h
    · have neg : v i < 0 := by simpa [v,x,d,absent i d s] using hz i
      exact ⟨i,d,s,pos_of_mul_neg_right h neg.le⟩
  · simp [v,x,d] at h

private theorem weights_for_origin (D : Finset (Fin 6)) (g : State) (invader : ∃ i ∈ D, 0 < g i) :
    ∃ p : State, (∀ i, 0 < p i) ∧ 0 < ∑ i ∈ D, p i * g i := by
  classical
  obtain ⟨j,hj,pos⟩ := invader
  let rest := ∑ i ∈ D.erase j, g i
  let w := (|rest|+1)/g j
  have hw : 0 < w := div_pos (by positivity) pos
  let p i := if i = j then w else 1
  refine ⟨p,fun i => by dsimp [p]; split <;> positivity,?_⟩
  rw [← Finset.sum_erase_add _ _ hj]
  have eq : (∑ i ∈ D.erase j, p i * g i) = rest := Finset.sum_congr rfl (fun i hi =>
    by simp [p,(Finset.mem_erase.mp hi).1])
  rw [eq]
  simp only [p,ite_eq_left rfl,w,div_mul_cancel₀ _ pos.ne']
  linarith [neg_abs_le rest]

private theorem small_block_weights {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r z : State) (hz : ∀ i, 0 < z i)
    (eq : ∀ i, perCapita B r z i = 0) (D : Finset (Fin 6)) (small : D.card ≤ 2) :
    ∃ p : State, (∀ i, 0 < p i) ∧ ∀ (S : Finset (Fin 6)) (y : State),
      (∀ i ∈ D, i ∈ S → frozen B r z D y i = 0) → (∀ i ∈ D, i ∉ S → y i = 0) →
      (∃ i ∈ D, i ∉ S) → 0 < ∑ i ∈ D, p i * frozen B r z D y i := by
  classical
  by_cases inhabited : D.Nonempty
  · obtain ⟨j,hj⟩ := inhabited
    obtain ⟨i,hi,_,invades⟩ := block_invader hn ha r z hz eq D ∅ 0
      (by simp) (by simp) ⟨j,hj,by simp⟩
    obtain ⟨p,hp,origin⟩ := weights_for_origin D _ ⟨i,hi,invades⟩
    refine ⟨p,hp,fun S y resident absent missing => ?_⟩
    by_cases has : ∃ j ∈ D, j ∈ S
    · obtain ⟨residentIndex,member,alive⟩ := has
      obtain ⟨k,hk,away,pos⟩ := block_invader hn ha r z hz eq D S y resident absent missing
      have single : (D.erase residentIndex).card ≤ 1 := by
        rw [Finset.card_erase_of_mem member]; omega
      have leave (j) (hj : j ∈ D) (ne : j ≠ k) : j ∈ S := by
        by_contra missingJ
        have jk := Finset.card_le_one.mp single j (Finset.mem_erase.mpr
          ⟨fun e => missingJ (e ▸ alive),hj⟩) k (Finset.mem_erase.mpr
          ⟨fun e => away (e ▸ alive),hk⟩)
        exact ne jk
      rw [← Finset.sum_erase_add _ _ hk]
      have zero : (∑ j ∈ D.erase k, p j * frozen B r z D y j) = 0 := by
        apply Finset.sum_eq_zero
        intro j h
        obtain ⟨ne,hj⟩ := Finset.mem_erase.mp h
        simp [resident j hj (leave j hj ne)]
      simpa only [zero,zero_add] using mul_pos (hp k) pos
    · have same : frozen B r z D y = frozen B r z D 0 := by
        unfold frozen
        congr 1
        funext j
        by_cases hj : j ∈ D
        · simp [hj,absent j hj (fun mem => has ⟨j,hj,mem⟩)]
        · simp [hj]
      simpa only [same] using origin
  · exact ⟨fun _ => 1,fun _ => zero_lt_one,fun _ _ _ _ ⟨j,hj,_⟩ => (inhabited ⟨j,hj⟩).elim⟩

/-- No case-by-case positivity certificate is needed for these signs.
The topological block order may group mutually interacting species. -/
theorem qualitative_permanence_of_two_species_blocks {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (block : Fin 6 → Fin 6)
    (small : ∀ k, (Finset.univ.filter (fun i => block i = k)).card ≤ 2)
    (closed : ∀ i j, block i < block j → A i j = 0) : EcologicalPermanence A := by
  apply (ecological_iff_of_admissible hn ha).2
  intro B signs r eq
  obtain ⟨z,hz,zeq⟩ := eq
  have hB i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hB) (graph A hn) :=
    ⟨Function.Embedding.refl _,fun i j _ => ⟨(signs i j).2.mp,(signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hB) := admissible_of_embedding sub ha
  let D k := Finset.univ.filter fun i => block i = k
  choose weights positive localTest using fun k => small_block_weights hB adm r z hz zeq (D k) (small k)
  apply admissible_permanent_of_frozen_blocks hB adm r z (fun i => weights (block i) i) zeq
    (fun i => (positive _ i).le) block id monotone_id
  · intro i j lt
    have zero := closed i j lt
    rcases lt_trichotomy (B i j) 0 with neg | e | pos
    · exact False.elim (((signs i j).1.mp neg).ne zero)
    · exact e
    · exact False.elim (((signs i j).2.mp pos).ne' zero)
  · dsimp only [FrozenBlockTests,id_eq]
    intro k S y resident absent _ missing
    have test := localTest k S y (fun i hi mem => by
      simpa [frozen,D] using (resident i (Finset.mem_filter.mp hi).2 mem).2)
      (fun i hi h => absent i (Finset.mem_filter.mp hi).2 h)
      (by obtain ⟨i,hi,h⟩ := missing; exact ⟨i,by simpa [D] using hi,h⟩)
    apply lt_of_lt_of_eq test
    apply Finset.sum_congr rfl
    intro i hi
    have eq := (Finset.mem_filter.mp hi).2
    simp [frozen,D,eq]

private theorem reciprocal_nonpositive {A : Interaction} (hn : ∀ i, A i i < 0)
    (hp : QualitativelyPermanent A) {i j : Fin 6} (ne : i ≠ j) : A i j * A j i ≤ 0 := by
  classical
  by_contra! pos
  let S : Finset (Fin 6) := {i,j}
  let v k := if k = i then (1 : ℝ) else A i j
  apply not_permanent_of_aligned_feedback hn (T := S) (Finset.insert_nonempty _ _) (v := v) _ hp
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | mem
  · refine ⟨j,by simp [S],ne.symm,?_⟩
    have nz := (mul_ne_zero_iff.mp pos.ne').1
    simpa [v,ne.symm,← sq] using sq_pos_of_ne_zero nz
  · obtain rfl := Finset.mem_singleton.mp mem
    refine ⟨i,by simp [S],ne,?_⟩
    simpa [v,ne.symm,mul_comm] using pos

/-- On a topological ordering with at most two vertices in each block,
every nontrivial simple directed cycle is a reciprocal pair. -/
private theorem small_cycles {A : Interaction} (hn : ∀ i, A i i < 0)
    (block : Fin 6 → Fin 6) (small : ∀ k, (Finset.univ.filter (fun i => block i = k)).card ≤ 2)
    (closed : ∀ i j, block i < block j → A i j = 0)
    (opp : ∀ i j, i ≠ j → A i j * A j i ≤ 0) : Admissible (graph A hn) := by
  classical
  unfold Admissible graph
  dsimp only
  intro I _ _ v p orbit edges
  let i : I := Classical.arbitrary I
  let b j := block (v j)
  have increases (j) : b j ≤ b (p j) :=
    le_of_not_gt (fun h => (edges j).2 (closed _ _ h))
  have mono (j) (n : ℕ) : b j ≤ b (p^[n] j) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (increases _)
  have same (j) : b j = b i := by
    obtain ⟨n,h⟩ := orbit i j
    obtain ⟨m,g⟩ := orbit j i
    exact le_antisymm (g ▸ mono j m) (h ▸ mono i n)
  let D := Finset.univ.filter fun j => block j = b i
  have mem (j) : v j ∈ D := by simpa [D] using same j
  have single : (D.erase (v i)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (mem i)]
    have := small (b i)
    change D.card ≤ 2 at this
    omega
  have cases (j) : j = i ∨ j = p i := by
    by_cases eq : j = i
    · exact Or.inl eq
    · exact Or.inr (v.injective (Finset.card_le_one.mp single _ (Finset.mem_erase.mpr
        ⟨v.injective.ne eq,mem j⟩) _ (Finset.mem_erase.mpr ⟨(edges i).1.symm,mem _⟩)))
  have back : p (p i) = i := (cases _).resolve_right (fun e => (edges (p i)).1 (congrArg v e.symm))
  have opposite := opp (v (p i)) (v i) (edges i).1.symm
  have reverse : A (v i) (v (p i)) ≠ 0 := by
    simpa only [graph,back] using (edges (p i)).2
  rcases lt_or_gt_of_ne (edges i).2 with neg | pos
  · refine ⟨i,neg,fun j h => (cases j).resolve_right ?_⟩
    rintro rfl
    have both : A (v i) (v (p i)) < 0 := by simpa only [graph,back] using h
    exact opposite.not_gt (mul_pos_of_neg_of_neg neg both)
  · have neg : A (v i) (v (p i)) < 0 := lt_of_le_of_ne
        (le_of_not_gt (fun h => opposite.not_gt (mul_pos pos h))) reverse
    refine ⟨p i,by simpa only [graph,back] using neg,fun j h => (cases j).resolve_left ?_⟩
    rintro rfl
    exact pos.not_gt h

/-- The full classification equivalence for all topologically ordered
blocks of size at most two. The census counts representatives separately;
this proof applies to all coefficients without an enumeration. -/
theorem classification_of_two_species_blocks {A : Interaction} (hn : ∀ i, A i i < 0)
    (block : Fin 6 → Fin 6) (small : ∀ k, (Finset.univ.filter (fun i => block i = k)).card ≤ 2)
    (closed : ∀ i j, block i < block j → A i j = 0) :
    EcologicalPermanence A ↔ Criterion (graph A hn) := by
  refine ⟨fun hp => ⟨?_,?_⟩,fun hc => qualitative_permanence_of_two_species_blocks hn hc.1 block small closed⟩
  · exact small_cycles hn block small closed (fun _ _ ne => reciprocal_nonpositive hn hp.1 ne)
  · exact catalogue_avoided_by_small_blocks hn block (fun k => (small k).trans (by decide)) closed

end Maths.SixSpeciesClassification
