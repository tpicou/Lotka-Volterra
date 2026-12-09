import Maths.LotkaVolterraObstructions.Family
import Maths.LotkaVolterraObstructions.RelayChain
import Maths.LotkaVolterraObstructions.Forest

/-! A leaf ordering after cutting any vertex of the distinguished feedback ring. -/

namespace RelayChain.BrokenOrder
open Family

private def ringStep {m : ℕ} (i j : Fin (m+3)) : Prop :=
  j.val = i.val+1 ∨ (i.val = m+2 ∧ j.val = 0)

/-- The underlying undirected host consists of the ring, a leaf at vertex
zero of the ring, and a second leaf attached to that first leaf. -/
private def linked {m : ℕ} : Vertex m → Vertex m → Prop
  | .inl i, .inl j => ringStep i j ∨ ringStep j i
  | .inl i, .inr b => i.val = 0 ∧ b.val = 0
  | .inr b, .inl i => i.val = 0 ∧ b.val = 0
  | .inr a, .inr b => a ≠ b

private theorem linked_comm {m : ℕ} (i j : Vertex m) : linked i j ↔ linked j i := by
  cases i <;> cases j <;> simp [linked, or_comm, ne_comm]

private theorem predecessor_label {m : ℕ} (j : Fin (m+1)) :
    toLoop (predecessor j) = Sum.inl ⟨j.val, by omega⟩ := by
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

private theorem positive_link {m : ℕ} (s t : Species m) (hp : positiveEdge s t) :
    linked (toLoop s) (toLoop t) := by
  cases t with
  | inr j =>
    change s = predecessor j.castSucc at hp
    rw [hp, predecessor_label]
    exact Or.inl (Or.inl rfl)
  | inl j =>
    fin_cases j
    · change s = .inl 1 ∨ s = .inl 2 at hp
      obtain rfl | rfl := hp <;> norm_num [toLoop, linked]
    · change s = .inl 3 at hp
      subst s
      exact Or.inl (Or.inr ⟨rfl,rfl⟩)
    · exact hp.elim
    · exact hp.elim
    · change s = predecessor (Fin.last m) at hp
      rw [hp, predecessor_label]
      exact Or.inl (Or.inl rfl)

private theorem negative_link {m : ℕ} (s t : Species m) (hn : negativeEdge s t) :
    linked (toLoop s) (toLoop t) := by
  cases t with
  | inr j => exact False.elim hn
  | inl j =>
    fin_cases j
    · exact False.elim hn
    · change s = .inl 0 at hn
      subst s
      exact ⟨rfl, rfl⟩
    · change s = .inl 0 at hn
      subst s
      norm_num [toLoop, linked]
    · change s = .inl 4 at hn
      subst s
      exact Or.inl (Or.inl rfl)
    · exact False.elim hn

/-- Rank the ring in cyclic order starting immediately after the cut. The cut
itself receives the highest ring rank. Append the off-ring species in path order. -/
private def ringRank {m : ℕ} (cut i : Fin (m+3)) : ℕ :=
  if cut.val < i.val then i.val else m+3+i.val

private def labelRank {m : ℕ} (cut : Fin (m+3)) : Vertex m → ℕ
  | .inl j => ringRank cut j
  | .inr b => 2*(m+3)+b.val

private theorem ringRank_lt {m : ℕ} (cut j : Fin (m+3)) :
    ringRank cut j < 2*(m+3) := by
  have h := j.isLt
  unfold ringRank
  split <;> omega

private theorem labelRank_injective {m : ℕ} (cut : Fin (m+3)) :
    Function.Injective (labelRank cut) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl
      apply Fin.ext
      change ringRank cut i = ringRank cut j at h
      have hi := i.isLt
      have hj := j.isLt
      unfold ringRank at h
      split at h <;> split at h <;> omega
    | inr b =>
      change ringRank cut i = 2*(m+3)+b.val at h
      have hlt := ringRank_lt cut i
      omega
  | inr b =>
    cases j with
    | inl j =>
      change 2*(m+3)+b.val = ringRank cut j at h
      have hlt := ringRank_lt cut j
      omega
    | inr c =>
      apply congrArg Sum.inr
      apply Fin.ext
      change 2*(m+3)+b.val = 2*(m+3)+c.val at h
      omega

private theorem step_increases {m : ℕ} (cut i j : Fin (m+3)) (hi : i ≠ cut)
    (hs : ringStep i j) : ringRank cut i < ringRank cut j := by
  have hc := cut.isLt
  have hi' := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ cut.val := fun h => hi (Fin.ext h)
  unfold ringRank
  rcases hs with hs | ⟨hlast,hzero⟩ <;> split <;> split <;> omega

private theorem ring_earlier {m : ℕ} (cut v i : Fin (m+3)) (hv : v ≠ cut)
    (hi : ringRank cut i < ringRank cut v) (h : linked (.inl v) (.inl i)) :
    ringStep i v :=
  h.elim (fun hs => ((not_lt_of_ge (step_increases cut v i hv hs).le) hi).elim) id

private theorem unique_predecessor {m : ℕ} (v i j : Fin (m+3))
    (hi : ringStep i v) (hj : ringStep j v) : i = j := by
  apply Fin.ext
  rcases hi with hi | ⟨hi,hv⟩ <;> rcases hj with hj | ⟨hj,hw⟩ <;> omega

private theorem earlier {m : ℕ} (cut : Fin (m+3)) (v i j : Vertex m)
    (hv : v ≠ .inl cut) (hi : labelRank cut i < labelRank cut v)
    (hj : labelRank cut j < labelRank cut v) (hiv : linked v i) (hjv : linked v j) :
    i = j := by
  cases v with
  | inl v =>
    have hv' : v ≠ cut := fun h => hv (congrArg Sum.inl h)
    have upper := ringRank_lt cut v
    cases i with
    | inr b =>
      change 2*(m+3)+b.val < ringRank cut v at hi
      omega
    | inl i =>
      cases j with
      | inr b =>
        change 2*(m+3)+b.val < ringRank cut v at hj
        omega
      | inl j =>
        exact congrArg Sum.inl (unique_predecessor v i j
          (ring_earlier cut v i hv' hi hiv) (ring_earlier cut v j hv' hj hjv))
  | inr b =>
    cases i with
    | inl i =>
      change i.val = 0 ∧ b.val = 0 at hiv
      cases j with
      | inl j =>
        exact congrArg Sum.inl (Fin.ext (hiv.1.trans hjv.1.symm))
      | inr c =>
        change 2*(m+3)+c.val < 2*(m+3)+b.val at hj
        omega
    | inr c =>
      change 2*(m+3)+c.val < 2*(m+3)+b.val at hi
      cases j with
      | inl j =>
        change j.val = 0 ∧ b.val = 0 at hjv
        omega
      | inr d =>
        change 2*(m+3)+d.val < 2*(m+3)+b.val at hj
        have hb := b.isLt
        exact congrArg Sum.inr (Fin.ext (by omega))

/-- The independently chosen nonzero interactions of B must preserve their
signs under simultaneous relabelling. Off-diagonal host arrows may be omitted. -/
structure SignedSubgraph {V : Type*} (m : ℕ) (B : V → V → ℝ) where
  embedding : V ↪ Species m
  pos : ∀ i j, i ≠ j → 0 < B i j → 0 < interaction (embedding i) (embedding j)
  neg : ∀ i j, i ≠ j → B i j < 0 → interaction (embedding i) (embedding j) < 0

private theorem linked_of_nonzero {V : Type*} {m : ℕ} {B : V → V → ℝ}
    (G : SignedSubgraph m B) {i j : V} (hne : i ≠ j) (h : B i j ≠ 0) :
    linked (toLoop (G.embedding j)) (toLoop (G.embedding i)) := by
  have ne : G.embedding i ≠ G.embedding j := G.embedding.injective.ne hne
  obtain ⟨hp, hn⟩ := interaction_edge_sign _ _ ne
  rcases lt_or_gt_of_ne h with hneg | hpos
  · exact negative_link _ _ (hn.mp (G.neg _ _ hne hneg))
  · exact positive_link _ _ (hp.mp (G.pos _ _ hne hpos))

theorem leaf_rank_of_missing {V : Type*} {m : ℕ} {B : V → V → ℝ}
    (G : SignedSubgraph m B) (cut : Fin (m+3))
    (missing : ∀ v, toLoop (G.embedding v) ≠ .inl cut) :
    ∃ rank : V ↪ ℕ, ∀ v i j, rank i < rank v → rank j < rank v →
      (B v i ≠ 0 ∨ B i v ≠ 0) → (B v j ≠ 0 ∨ B j v ≠ 0) → i = j := by
  let labels := G.embedding.trans (loopEquiv m).toEmbedding
  let rank := labels.trans ⟨labelRank cut, labelRank_injective cut⟩
  refine ⟨rank, ?_⟩
  intro v i j hi hj hiv hjv
  have edge (u : V) (hu : rank u < rank v) (h : B v u ≠ 0 ∨ B u v ≠ 0) :
      linked (labels v) (labels u) := by
    have huv : u ≠ v := fun e => (ne_of_lt hu) (congrArg rank e)
    rcases h with h | h
    · exact (linked_comm _ _).mp (linked_of_nonzero G huv.symm h)
    · exact linked_of_nonzero G huv h
  exact labels.injective (earlier cut _ _ _ (fun h => missing v h)
    hi hj (edge i hi hiv) (edge j hj hjv))

theorem leaf_rank {V : Type*} [Fintype V] {m : ℕ} {B : V → V → ℝ}
    (G : SignedSubgraph m B) (small : Fintype.card V < m+3) :
    ∃ rank : V ↪ ℕ, ∀ v i j, rank i < rank v → rank j < rank v →
      (B v i ≠ 0 ∨ B i v ≠ 0) → (B v j ≠ 0 ∨ B j v ≠ 0) → i = j := by
  obtain ⟨cut, missing⟩ := missesLoopVertex (fun v => toLoop (G.embedding v)) le_rfl small
  exact leaf_rank_of_missing G cut missing

private theorem negative_asymmetric {m : ℕ} (i j : Species m) :
    negativeEdge i j → ¬negativeEdge j i := by
  cases i with
  | inr i => cases j <;> simp [negativeEdge]
  | inl i =>
    cases j with
    | inr j => simp [negativeEdge]
    | inl j => fin_cases i <;> fin_cases j <;> norm_num [negativeEdge]

theorem reciprocal_nonpositive {V : Type*} {m : ℕ} {B : V → V → ℝ}
    (G : SignedSubgraph m B) (i j : V) (hne : i ≠ j) : B i j * B j i ≤ 0 := by
  have h := G.embedding.injective.ne hne
  obtain ⟨hp, hn⟩ := interaction_edge_sign _ _ h
  obtain ⟨hp', hn'⟩ := interaction_edge_sign _ _ h.symm
  by_contra! hab
  rcases mul_pos_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have a := rank_increases (hp.mp (G.pos i j hne ha))
    have b := rank_increases (hp'.mp (G.pos j i hne.symm hb))
    omega
  · exact negative_asymmetric _ _ (hn.mp (G.neg i j hne ha)) (hn'.mp (G.neg j i hne.symm hb))

open _root_.RelayChain.Positive

/-- The three easy connection faces and all resident blocks can use this
coercivity statement as soon as a missing ring coordinate is identified. -/
theorem coercive_of_missing {V : Type*} [Fintype V] {m : ℕ} {B : V → V → ℝ}
    (G : SignedSubgraph m B) (cut : Fin (m+3))
    (missing : ∀ v, toLoop (G.embedding v) ≠ .inl cut) (diag : ∀ i, B i i < 0) :
    ∃ (d : V → ℝ) (c : ℝ), (∀ i, 0 < d i) ∧ 0 < c ∧ Coercive B d c := by
  obtain ⟨rank, parent⟩ := leaf_rank_of_missing G cut missing
  exact Forest.ranked_weights B diag (reciprocal_nonpositive G) rank parent

/-- Attraction to a saturated equilibrium on a proper face of the host. -/
theorem saturated_attraction_of_missing {V : Type*} [Fintype V] {m : ℕ} {B : V → V → ℝ}
    (G : SignedSubgraph m B) (cut : Fin (m+3))
    (missing : ∀ v, toLoop (G.embedding v) ≠ .inl cut) (diag : ∀ i, B i i < 0)
    (r a : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hsat : ∀ i, growth B r a i ≤ 0)
    (heq : ∀ i, a i * growth B r a i = 0) (z : V → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ x, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      Filter.Tendsto x Filter.atTop (nhds a) ∧
      ∀ y, y 0 = z → Solution B r y → Set.EqOn y x (Set.Ici 0) := by
  obtain ⟨rank, parent⟩ := leaf_rank_of_missing G cut missing
  exact Forest.ranked_attraction B diag (reciprocal_nonpositive G) rank parent r a ha hsat heq z hz

/-- The positive half of the unbounded-obstruction theorem. All allowed
coefficients, growth vectors and positive initial points are quantified. -/
theorem small_subgraph_permanence {V : Type*} [Fintype V] {m : ℕ} {B : V → V → ℝ}
    (G : SignedSubgraph m B) (small : Fintype.card V < m+3) (diag : ∀ i, B i i < 0)
    (r a : V → ℝ) (ha : ∀ i, 0 < a i) (heq : ∀ i, growth B r a i = 0)
    (z : V → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ x, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      Filter.Tendsto x Filter.atTop (nhds a) ∧
      (∀ᶠ t in Filter.atTop, ∀ i, a i/2 < x t i ∧ x t i < 2*a i) ∧
      ∀ y, y 0 = z → Solution B r y → Set.EqOn y x (Set.Ici 0) := by
  obtain ⟨rank, parent⟩ := leaf_rank G small
  exact Forest.ranked_permanence B diag (reciprocal_nonpositive G) rank parent r a ha heq z hz

end RelayChain.BrokenOrder

#print axioms RelayChain.BrokenOrder.leaf_rank
#print axioms RelayChain.BrokenOrder.reciprocal_nonpositive
#print axioms RelayChain.BrokenOrder.small_subgraph_permanence
#print axioms RelayChain.BrokenOrder.saturated_attraction_of_missing
