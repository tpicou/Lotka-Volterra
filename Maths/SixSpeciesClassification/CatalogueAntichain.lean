import Maths.SixSpeciesClassification.Classification

/-! Distinct entries of the published catalogue cannot embed in one another.
Rows are assigned to unused host vertices, rejecting a placement as soon as
one required sign between two assigned vertices fails. -/
namespace Maths.SixSpeciesClassification.CatalogueAntichain
open RelayChain.Obstructions (Embeds Pattern)

private def signsFit (s t : Seed) (i j a b : ℕ) : Bool :=
  let x := s.entry i j
  x == '0' || x == t.entry a b

private def search (s t : Seed) (assigned : List (Fin s.rows.length × Fin t.rows.length)) :
    List (Fin s.rows.length) → Bool
  | [] => true
  | i :: rest => (List.finRange t.rows.length).any fun a =>
    assigned.all (fun (j,b) => a != b && signsFit s t i j a b && signsFit s t j i b a) &&
      search s t ((i,a)::assigned) rest

private def canPlace (s t : Seed) : Bool :=
  s.rows.length ≤ t.rows.length && search s t [] (List.finRange s.rows.length)

private theorem signs_fit_of_embed {s t : Seed} (f : s.graph.V ↪ t.graph.V)
    (hf : ∀ i j, i ≠ j →
      (0 < s.graph.matrix i j → 0 < t.graph.matrix (f i) (f j)) ∧
      (s.graph.matrix i j < 0 → t.graph.matrix (f i) (f j) < 0))
    (valid : ∀ i j : Fin s.rows.length, s.entry i j = '+' ∨ s.entry i j = '-' ∨ s.entry i j = '0')
    (i j : Fin s.rows.length) (ne : i ≠ j) : signsFit s t i j (f i) (f j) = true := by
  have other := f.injective.ne ne
  have h := hf i j ne
  rcases valid i j with hp | hm | hz
  · have pos := h.1 (by simp [ne,hp])
    change 0 < (if f i = f j then (-1:ℝ) else _) at pos
    simp only [ite_eq_right other] at pos
    split at pos <;> simp_all [signsFit]
    all_goals norm_num at *
  · have neg := h.2 (by simp [ne,hm])
    change (if f i = f j then (-1:ℝ) else _) < 0 at neg
    simp only [ite_eq_right other] at neg
    split at neg <;> simp_all [signsFit]
    all_goals norm_num at *
  · simp [signsFit,hz]

private theorem search_includes {s t : Seed} (f : s.graph.V ↪ t.graph.V)
    (ok : ∀ i j : Fin s.rows.length, i ≠ j → signsFit s t i j (f i) (f j) = true)
    (todo : List (Fin s.rows.length)) (assigned : List (Fin s.rows.length × Fin t.rows.length))
    (nodup : (todo ++ assigned.map Prod.fst).Nodup)
    (agrees : ∀ pair ∈ assigned, pair.2 = f pair.1) : search s t assigned todo = true := by
  induction todo generalizing assigned with
  | nil => rfl
  | cons i rest ih =>
    have parts := List.nodup_cons.mp nodup
    apply List.any_eq_true.mpr
    refine ⟨f i,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · apply List.all_eq_true.mpr
      rintro ⟨j,b⟩ mem
      have ne : i ≠ j := fun eq => parts.1 (List.mem_append_right _ (List.mem_map.mpr ⟨(j,b),mem,eq.symm⟩))
      have eq := agrees (j,b) mem
      change b = f j at eq
      subst b
      simp [f.injective.ne ne, ok i j ne, ok j i ne.symm]
    · apply ih
      · simpa using ((List.perm_middle : (rest ++ i :: assigned.map Prod.fst).Perm
          (i :: rest ++ assigned.map Prod.fst)).nodup_iff.mpr nodup)
      · intro pair h
        rcases List.mem_cons.mp h with rfl | mem
        · rfl
        · exact agrees _ mem

private def legal (s : Seed) : Prop :=
  ∀ i j : Fin s.rows.length, s.entry i j = '+' ∨ s.entry i j = '-' ∨ s.entry i j = '0'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem legal_catalogue : ∀ s ∈ catalogue, legal s := by unfold legal; decide +kernel

private theorem embeds_pass {s t : Seed} (hs : s ∈ catalogue) (e : Embeds s.graph t.graph) :
    canPlace s t = true := by
  obtain ⟨f,hf⟩ := e
  have size := Fintype.card_le_of_injective _ f.injective
  simp only [Fintype.card_fin] at size
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true size,search_includes f
    (signs_fit_of_embed f hf (legal_catalogue s hs)) _ [] (by simpa using List.nodup_finRange s.rows.length) (by simp)⟩

private def row (i : Fin 49) :=
  catalogue[i.val]'(by simpa only [catalogue_checked.1] using i.isLt)

private def group (b : Fin 7) : List Seed := (catalogue.drop (7*b.val)).take 7

set_option maxRecDepth 16384 in
private theorem groups_cover : ∀ s ∈ catalogue, ∃ b : Fin 7, s ∈ group b := by decide +kernel

private class Checked (i : Fin 49) : Prop where
  proof : ∀ b : Fin 7, ∀ t ∈ group b, row i ≠ t → canPlace (row i) t = false

-- Each of the 49 × 7 blocks has its own kernel proof. The partition only
-- bounds kernel memory; groups_cover proves that no target is omitted.
open Lean Elab Command in
elab "check_seed_rows " ns:num* : command => do
  for n in ns do
    let i := quote n.getNat
    let decl := mkIdent (Name.mkSimple s!"checkedRow{n.getNat}")
    elabCommand (← `(set_option maxRecDepth 16384 in
      set_option maxHeartbeats 24000000 in
      private theorem $decl : Checked $i where
        proof := by intro b; fin_cases b <;> (as_aux_lemma => decide +kernel)))

check_seed_rows 0 1 2 3 4 5 6
check_seed_rows 7 8 9 10 11 12 13
check_seed_rows 14 15 16 17 18 19 20
check_seed_rows 21 22 23 24 25 26 27
check_seed_rows 28 29 30 31 32 33 34
check_seed_rows 35 36 37 38 39 40 41
check_seed_rows 42 43 44 45 46 47 48

private theorem distinct_fail : ∀ s ∈ catalogue, ∀ t ∈ catalogue, s ≠ t → canPlace s t = false := by
  have rows : ∀ i : Fin 49, Checked i := by
    intro i
    fin_cases i
    · exact checkedRow0
    · exact checkedRow1
    · exact checkedRow2
    · exact checkedRow3
    · exact checkedRow4
    · exact checkedRow5
    · exact checkedRow6
    · exact checkedRow7
    · exact checkedRow8
    · exact checkedRow9
    · exact checkedRow10
    · exact checkedRow11
    · exact checkedRow12
    · exact checkedRow13
    · exact checkedRow14
    · exact checkedRow15
    · exact checkedRow16
    · exact checkedRow17
    · exact checkedRow18
    · exact checkedRow19
    · exact checkedRow20
    · exact checkedRow21
    · exact checkedRow22
    · exact checkedRow23
    · exact checkedRow24
    · exact checkedRow25
    · exact checkedRow26
    · exact checkedRow27
    · exact checkedRow28
    · exact checkedRow29
    · exact checkedRow30
    · exact checkedRow31
    · exact checkedRow32
    · exact checkedRow33
    · exact checkedRow34
    · exact checkedRow35
    · exact checkedRow36
    · exact checkedRow37
    · exact checkedRow38
    · exact checkedRow39
    · exact checkedRow40
    · exact checkedRow41
    · exact checkedRow42
    · exact checkedRow43
    · exact checkedRow44
    · exact checkedRow45
    · exact checkedRow46
    · exact checkedRow47
    · exact checkedRow48
  intro s hs t ht ne
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨b,hb⟩ := groups_cover t ht
  exact (rows ⟨k,by simpa only [catalogue_checked.1] using hk⟩).proof b t hb ne
/-- Noncontainment under arbitrary relabeling and signed off-diagonal
edge additions. The separate ecological claim for a catalogue entry
requires a nonpermanence witness and a signed extension argument. -/
theorem antichain {s t : Seed} (hs : s ∈ catalogue) (ht : t ∈ catalogue)
    (e : Embeds s.graph t.graph) : s = t := by
  by_contra ne
  have yes := embeds_pass hs e
  rw [distinct_fail s hs t ht ne] at yes
  contradiction

/-- Count only off-diagonal directed edges, irrespective of sign. -/
noncomputable def arcs (P : Pattern) : Finset (P.V × P.V) := by
  classical
  exact Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧ P.matrix ij.1 ij.2 ≠ 0

theorem edge_count_mono {P H : Pattern} (e : Embeds P H) : (arcs P).card ≤ (arcs H).card := by
  classical
  obtain ⟨f,hf⟩ := e
  let g (ij : P.V × P.V) : H.V × H.V := (f ij.1,f ij.2)
  apply Finset.card_le_card_of_injOn g
  · rintro ⟨i,j⟩ hij
    obtain ⟨ne,nz⟩ := (Finset.mem_filter.mp hij).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,f.injective.ne ne,?_⟩
    rcases lt_or_gt_of_ne nz with neg | pos
    · exact ((hf i j ne).2 neg).ne
    · exact ((hf i j ne).1 pos).ne'
  · intro x _ y _ eq
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq))

/-- Any signed subgraph of a listed seed having fewer edges avoids the
whole catalogue, including placements using different vertex labels. -/
theorem proper_subgraph_avoids {s : Seed} (hs : s ∈ catalogue) {P : Pattern}
    (sub : Embeds P s.graph) (strict : (arcs P).card < (arcs s.graph).card) :
    ∀ t ∈ catalogue, ¬ Embeds t.graph P := by
  intro t ht copy
  obtain rfl := antichain ht hs (embeds_trans copy sub)
  exact strict.not_ge (edge_count_mono copy)

end Maths.SixSpeciesClassification.CatalogueAntichain
