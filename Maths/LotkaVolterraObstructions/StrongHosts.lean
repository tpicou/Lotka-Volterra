import Maths.LotkaVolterraObstructions.Theorem

/-! Strong connectivity for the test class in the forbidden-subgraph theorem. -/
namespace RelayChain.Obstructions
open Family Filter Topology
noncomputable section

def StronglyConnected (P : Pattern) : Prop :=
  ∀ a b, Relation.ReflTransGen (fun i j => i ≠ j ∧ P.matrix j i ≠ 0) a b

theorem host_strong (m : ℕ) : StronglyConnected (host m) := by
  intro u v
  have edge {a b : Species m} (h : Family.Arc a b) : a ≠ b ∧ (host m).matrix b a ≠ 0 := by
    refine ⟨h.1.symm, ?_⟩
    change (interaction b a : ℝ) ≠ 0
    exact_mod_cast h.2
  induction Family.strongly_connected u v with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (edge h)

private def Earlier {V : Type} (B : V → V → ℝ) (r : V ↪ ℕ) : Prop :=
  ∀ v i j, r i < r v → r j < r v →
    (B v i ≠ 0 ∨ B i v ≠ 0) → (B v j ≠ 0 ∨ B j v ≠ 0) → i = j

private theorem rank_admissible {H : Pattern} (r : H.V ↪ ℕ) (earlier : Earlier H.matrix r)
    (opp : ∀ i j, i ≠ j → H.matrix i j = -H.matrix j i) : Admissible H := by
  classical
  intro I _ _ v p orbit edges
  obtain ⟨k,_,mx⟩ := Finset.exists_max_image Finset.univ (fun i => r (v i)) Finset.univ_nonempty
  have ltmax {i : I} (hi : v i ≠ v k) : r (v i) < r (v k) :=
    lt_of_le_of_ne (mx _ (Finset.mem_univ _)) (fun h => hi (r.injective h))
  have back := edges (p.symm k)
  rw [p.apply_symm_apply] at back
  have order : p.symm k = p k := v.injective (earlier (v k) (v (p.symm k)) (v (p k))
    (ltmax back.1) (ltmax (edges k).1.symm) (Or.inl back.2) (Or.inr (edges k).2))
  have period : p (p k) = k := by rw [← order, p.apply_symm_apply]
  have casesAt (i : I) : i=k ∨ i=p k := by
    obtain ⟨n,hn⟩ := orbit k i
    rw [← hn]
    clear hn
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact .inr (congrArg p h)
      · exact .inl ((congrArg p h).trans period)
  have sign := opp (v (p k)) (v k) (edges k).1.symm
  rcases lt_or_gt_of_ne (edges k).2 with hneg|hpos
  · refine ⟨k,hneg,?_⟩
    intro i hi
    rcases casesAt i with rfl|rfl
    · rfl
    · rw [period] at hi
      linarith
  · refine ⟨p k,by change H.matrix (v (p (p k))) (v (p k)) < 0; rw [period]; linarith,?_⟩
    intro i hi
    rcases casesAt i with rfl|rfl
    · linarith
    · rfl

private theorem rank_permanent {H : Pattern} (rnk : H.V ↪ ℕ) (earlier : Earlier H.matrix rnk)
    (opp : ∀ i j, i ≠ j → H.matrix i j = -H.matrix j i) : QualitativelyPermanent H := by
  intro B signs r a ha heq
  have hn {i j} (h : B i j ≠ 0) : H.matrix i j ≠ 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ((signs i j).2.mp h).ne
    · exact ((signs i j).1.mp h).ne'
  have e : Earlier B rnk := fun v i j hi hj h g =>
    earlier _ _ _ hi hj (h.imp hn hn) (g.imp hn hn)
  have o (i j) (hne : i ≠ j) : B i j * B j i ≤ 0 := by
    have h := opp i j hne
    rcases lt_trichotomy (B i j) 0 with hi | hi | hi
    · have h₁ := (signs i j).2.mp hi
      have h₂ := (signs j i).1.mpr (show 0 < H.matrix j i by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg hi.le h₂.le
    · simp [hi]
    · have h₁ := (signs i j).1.mp hi
      have h₂ := (signs j i).2.mpr (show H.matrix j i < 0 by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos hi.le h₂.le
  refine ⟨fun i => a i/2, fun i => 2*a i, fun i => half_pos (ha i), ?_⟩
  intro z hz
  obtain ⟨x,h0,hsol,_,_,hb,_⟩ := Forest.ranked_permanence B (fun i => (signs i i).2.mpr (H.diagonal i))
    o rnk e r a ha heq z hz
  exact ⟨x,h0,hsol,hb.mono fun t h i => ⟨(h i).1.le,(h i).2.le⟩⟩

private def optionRank {V : Type} (r : V ↪ ℕ) : Option V ↪ ℕ where
  toFun := fun i => match i with | none => 0 | some j => r j + 1
  inj' := by
    rintro (a|a) (b|b) h <;> simp_all [r.injective.eq_iff]

private def Parent {V : Type} (p : V → Option V) : Option V → Option V → Prop
  | none, _ => False
  | some v, u => p v = u

private def completeMatrix {V : Type} (p : V → Option V) (w : V → ℝ) (i j : Option V) : ℝ := by
  classical
  exact if i = j then -1 else
    (if Parent p i j then i.elim 1 w else 0) - (if Parent p j i then j.elim 1 w else 0)

private theorem completion {P : Pattern} (r : P.V ↪ ℕ) (e : Earlier P.matrix r)
    (o : ∀ i j, i ≠ j → P.matrix i j * P.matrix j i ≤ 0) :
    ∃ H, Embeds P H ∧ StronglyConnected H ∧ Admissible H ∧ QualitativelyPermanent H := by
  classical
  let prior (v u : P.V) := r u < r v ∧ (P.matrix v u ≠ 0 ∨ P.matrix u v ≠ 0)
  let p (v : P.V) : Option P.V := if h : ∃ u, prior v u then some h.choose else none
  have chosen {u v} (hu : prior v u) : p v = some u := by
    have ex : ∃ j, prior v j := ⟨u,hu⟩
    simpa [p, ex] using e v ex.choose u ex.choose_spec.1 hu.1 ex.choose_spec.2 hu.2
  let rank := optionRank r
  have down {i j} (h : Parent p i j) : rank j < rank i := by
    cases i with
    | none => exact False.elim h
    | some v =>
      change p v = j at h
      subst j
      by_cases b : ∃ u, prior v u
      · have hp : p v = some b.choose := by simp [p,b]
        rw [hp]
        exact Nat.succ_lt_succ b.choose_spec.1
      · have hp : p v = none := by simp [p,b]
        rw [hp]
        exact Nat.zero_lt_succ _
  let w (v : P.V) : ℝ := match p v with
    | none => 1
    | some u => if P.matrix v u < 0 ∨ 0 < P.matrix u v then -1 else 1
  let H : Pattern := ⟨Option P.V,inferInstance,completeMatrix p w,fun i => by simp [completeMatrix]⟩
  have parentValue {i j} (h : Parent p i j) : H.matrix i j = i.elim 1 w := by
    have lt := down h
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
    have nr : ¬ Parent p j i := fun hh => (down hh).not_gt lt
    simp [H,completeMatrix,ne,h,nr]
  have skew (i j : H.V) (h : i ≠ j) : H.matrix i j = -H.matrix j i := by
    simp [H,completeMatrix,h,Ne.symm h]
  have low {v i : H.V} (h : rank i < rank v)
      (link : H.matrix v i ≠ 0 ∨ H.matrix i v ≠ 0) : Parent p v i := by
    by_contra n
    have ne : v ≠ i := by rintro rfl; exact lt_irrefl _ h
    have nr : ¬ Parent p i v := fun hh => (down hh).not_ge h.le
    rcases link with h | h <;> simp [H, completeMatrix, ne,Ne.symm ne,n,nr] at h
  have order : Earlier H.matrix rank := by
    intro v i j hi hj h g
    have a := low hi h
    have b := low hj g
    cases v with
    | none => exact False.elim a
    | some v => exact a.symm.trans b
  have weight (v : P.V) : w v ≠ 0 := by
    dsimp [w]
    split
    · norm_num
    · split_ifs <;> norm_num
  have arcs {v : P.V} : let i := some v; let j := p v;
      (i ≠ j ∧ H.matrix j i ≠ 0) ∧ (j ≠ i ∧ H.matrix i j ≠ 0) := by
    have h : Parent p (some v) (p v) := rfl
    have ne : some v ≠ p v := fun eq => (down h).ne (congrArg rank eq.symm)
    have nz : H.matrix (some v) (p v) ≠ 0 := by simpa [parentValue h] using weight v
    refine ⟨⟨ne, ?_⟩, ne.symm,nz⟩
    rw [skew _ _ ne.symm]
    exact neg_ne_zero.mpr nz
  have conn : StronglyConnected H := by
    let A := fun i j : H.V => i ≠ j ∧ H.matrix j i ≠ 0
    have both : ∀ n (i : H.V), rank i = n →
        Relation.ReflTransGen A none i ∧ Relation.ReflTransGen A i none := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rintro (i|i) eq
        · exact ⟨.refl,.refl⟩
        · have ll : rank (p i) < n := eq ▸ down (show Parent p (some i) (p i) from rfl)
          obtain ⟨l,rp⟩ := ih _ ll (p i) rfl
          exact ⟨l.tail (arcs (v:=i)).2, Relation.ReflTransGen.head (arcs (v:=i)).1 rp⟩
    intro i j
    exact (both _ i rfl).2.trans (both _ j rfl).1
  have inherited {v u : P.V} (h : prior v u) :
      (0 < P.matrix v u → 0 < H.matrix (some v) (some u)) ∧
      (P.matrix v u < 0 → H.matrix (some v) (some u) < 0) ∧
      (0 < P.matrix u v → 0 < H.matrix (some u) (some v)) ∧
      (P.matrix u v < 0 → H.matrix (some u) (some v) < 0) := by
    have vu := chosen h
    have ne : v ≠ u := fun he => h.1.ne (congrArg r he.symm)
    have ov := o v u ne
    have hne : some u ≠ some v := fun he => ne (Option.some.inj he).symm
    rw [skew _ _ hne, parentValue (show Parent p (some v) (some u) from vu)]
    simp only [Option.elim_some,w,vu]
    split_ifs with test
    · rcases test with h|h
      · have t : 0 ≤ P.matrix u v := by by_contra! neg; exact (mul_pos_of_neg_of_neg h neg).not_ge ov
        grind
      · have t : P.matrix v u ≤ 0 := by by_contra! pos; exact (mul_pos pos h).not_ge ov
        grind
    · grind
  refine ⟨H,⟨⟨Option.some,Option.some_injective _⟩,?_⟩,conn,rank_admissible rank order skew,
    rank_permanent rank order skew⟩
  intro i j hn
  have independent : r i ≠ r j := fun he => hn (r.injective he)
  constructor
  · intro hp
    rcases lt_or_gt_of_ne independent with less|more
    · exact (inherited (v:=j) (u:=i) ⟨less, .inr hp.ne'⟩).2.2.1 hp
    · exact (inherited (v:=i) (u:=j) ⟨more, .inl hp.ne'⟩).1 hp
  · intro hm
    rcases lt_or_gt_of_ne independent with less|more
    · exact (inherited (v:=j) (u:=i) ⟨less, .inr hm.ne⟩).2.2.2 hm
    · exact (inherited (v:=i) (u:=j) ⟨more, .inl hm.ne⟩).2.1 hm

/-- Every sufficiently small signed pattern in the relay host occurs in a strongly
connected admissible pattern that is qualitatively permanent. -/
theorem small_connected_completion {P : Pattern} {m : ℕ} (emb : Embeds P (host m))
    (small : Fintype.card P.V < m+3) :
    ∃ H, Embeds P H ∧ StronglyConnected H ∧ Admissible H ∧ QualitativelyPermanent H := by
  obtain ⟨f,hf⟩ := emb
  have G : BrokenOrder.SignedSubgraph m P.matrix :=
    ⟨f, fun i j hn hp => by
          have h := (hf i j hn).1 hp
          change 0 < (interaction _ _ : ℝ) at h
          exact_mod_cast h,
      fun i j hn hm => by
          have h := (hf i j hn).2 hm
          change (interaction _ _ : ℝ) < 0 at h
          exact_mod_cast h⟩
  obtain ⟨r,e⟩ := BrokenOrder.leaf_rank G small
  exact completion r e (BrokenOrder.reciprocal_nonpositive G)

/-- No uniformly bounded list of forbidden signed subgraphs characterizes
qualitative permanence even on strongly connected admissible hosts. -/
theorem no_bounded_strong_obstructions (k : ℕ) :
    ¬ ∃ forbidden : Set Pattern, (∀ P ∈ forbidden, Fintype.card P.V ≤ k) ∧
      ∀ H, StronglyConnected H → Admissible H →
        (QualitativelyPermanent H ↔ ∀ P ∈ forbidden, ¬ Embeds P H) := by
  rintro ⟨F,size,rule⟩
  let m := k-2
  have hit : ¬ ∀ P ∈ F, ¬ Embeds P (host m) := fun hall =>
    host_not_qualitatively_permanent m ((rule _ (host_strong m) (host_admissible m)).mpr hall)
  push Not at hit
  obtain ⟨P,hP,emb⟩ := hit
  obtain ⟨H,e,connected,admissible,permanent⟩ := small_connected_completion emb
    (by have := size P hP; dsimp [m]; omega)
  exact (rule H connected admissible).mp permanent P hP e

theorem no_finite_strong_obstructions :
    ¬ ∃ forbidden : Set Pattern, forbidden.Finite ∧
      ∀ H, StronglyConnected H → Admissible H →
        (QualitativelyPermanent H ↔ ∀ P ∈ forbidden, ¬ Embeds P H) := by
  classical
  rintro ⟨F,hF,rule⟩
  let k := hF.toFinset.sup (fun P => Fintype.card P.V)
  exact no_bounded_strong_obstructions k ⟨F,fun P hP =>
    Finset.le_sup (f := fun P => Fintype.card P.V) (hF.mem_toFinset.mpr hP),rule⟩

end
end RelayChain.Obstructions
#print axioms RelayChain.Obstructions.no_bounded_strong_obstructions
#print axioms RelayChain.Obstructions.no_finite_strong_obstructions
