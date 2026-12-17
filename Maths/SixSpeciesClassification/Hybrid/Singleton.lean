import Maths.SixSpeciesClassification.Hybrid.SingletonGraph
import Maths.SixSpeciesClassification.Hybrid.Permanence

/-! Freeze coupling to or from an isolated strong component of size one.
The complementary block may have arbitrary internal interactions, subject
to the cycle condition. The identity concerns formal faces, so it applies
also to the support witnesses used to block ordered invasion. -/
namespace Maths.SixSpeciesClassification.Hybrid.Singleton
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
open ProfileAFormalFaces (formalFace formalFace_absent formalFace_unique_of_principal
  formalFace_resident_of_principal)
noncomputable section

/-- No incoming edges to k, or no outgoing edges from k. -/
def Separated (B : Interaction) (k : Species) : Prop :=
  (∀ j, j ≠ k → B k j = 0) ∨ (∀ i, i ≠ k → B i k = 0)

/-- The five-species restriction padded by a singleton logistic equation. -/
def isolated (B : Interaction) (k : Species) : Interaction :=
  fun i j => if i = j then B i j else if i = k ∨ j = k then 0 else B i j

def intrinsicAt (C : Interaction) (q : State) : State := fun i => - ∑ j, C i j * q j

theorem intrinsic_eq (C : Interaction) (q : State) :
    ∀ i, perCapita C (intrinsicAt C q) q i = 0 := by
  intro i
  simp [perCapita, intrinsicAt]

theorem isolated_neg {B : Interaction} (k : Species) (hn : ∀ i, B i i < 0) :
    ∀ i, isolated B k i i < 0 := by
  intro i
  simpa [isolated] using hn i

theorem isolated_embeds {B : Interaction} (k : Species) (hn : ∀ i, B i i < 0) :
    Embeds (graph (isolated B k) (isolated_neg k hn)) (graph B hn) := by
  refine ⟨Function.Embedding.refl _, ?_⟩
  intro i j _
  change (0 < isolated B k i j → 0 < B i j) ∧ (isolated B k i j < 0 → B i j < 0)
  unfold isolated
  split
  · exact ⟨id,id⟩
  · split
    · simp
    · exact ⟨id,id⟩

theorem isolated_admissible {B : Interaction} (k : Species) (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) :
    Admissible (graph (isolated B k) (isolated_neg k hn)) :=
  RelayChain.Obstructions.admissible_of_embedding (isolated_embeds k hn) ha

theorem separated_same {A B : Interaction} {k : Species}
    (signs : Maths.LotkaVolterra.SameSigns B A) (sep : Separated A k) : Separated B k := by
  have zero (i j) (h : A i j = 0) : B i j = 0 := by
    apply le_antisymm
    · exact le_of_not_gt fun pos => (ne_of_gt ((signs i j).2.mp pos)) h
    · exact le_of_not_gt fun neg => (ne_of_lt ((signs i j).1.mp neg)) h
  exact sep.imp (fun s j h => zero k j (s j h)) (fun t i h => zero i k (t i h))

theorem isolated_same {A B : Interaction} (k : Species)
    (signs : Maths.LotkaVolterra.SameSigns B A) :
    Maths.LotkaVolterra.SameSigns (isolated B k) (isolated A k) := by
  intro i j
  unfold isolated
  split
  · exact signs i j
  · split
    · exact ⟨Iff.rfl,Iff.rfl⟩
    · exact signs i j

private theorem centered (B : Interaction) (r q : State)
    (eq : ∀ i, perCapita B r q i = 0) (x : State) (i : Species) :
    perCapita B r x i = ∑ j, B i j * (x j - q j) := by
  have e := eq i
  unfold perCapita at e ⊢
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [e]

private theorem singleton_rate (B : Interaction) (r q : State)
    (eq : ∀ i, perCapita B r q i = 0) (k : Species)
    (source : ∀ j, j ≠ k → B k j = 0) (x : State) :
    perCapita B r x k = B k k * (x k - q k) := by
  rw [centered B r q eq x k]
  apply Finset.sum_eq_single
  · intro j _ ne
    rw [source j ne,zero_mul]
  · intro missing
    exact (missing (Finset.mem_univ k)).elim

/-- For a source singleton any blocker must contain k. Its resident
abundance then equals q k on every support over the blocker.
For a sink singleton the other equations do not use it. -/
theorem freeze_on_support (B : Interaction) (r q : State) (k : Species)
    (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn)) (sep : Separated B k)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (P : Face) (blocked : Blocked (feasible B r) (rate B r) P)
    (S : Face) (inc : P ⊆ S) (fs : feasible B r S) :
    feasible (isolated B k) (intrinsicAt (isolated B k) q) (insert k S) ∧
    ∀ i, i ≠ k → rate (isolated B k) (intrinsicAt (isolated B k) q) (insert k S) i =
      rate B r S i := by
  let C := isolated B k
  let s := intrinsicAt C q
  let x := formalFace B r S
  let y : State := fun i => if i = k then q k else x i
  have principal := principal_of_admissible hn ha
  have zeroTerm (i) (hi : i ≠ k) : B i k * (x k - q k) = 0 := by
    rcases sep with source | sink
    · have member : k ∈ P := by
        by_contra missing
        obtain ⟨T,_,absent,_,nonpos⟩ := blocked k missing
        have gain : 0 < perCapita B r (formalFace B r T) k := by
          rw [singleton_rate B r q eq k source,formalFace_absent B r T k absent,zero_sub]
          exact mul_pos_of_neg_of_neg (hn k) (neg_neg_of_pos (hq k))
        exact nonpos.not_gt gain
      have res : perCapita B r x k = 0 :=
        formalFace_resident_of_principal B r principal S k (inc member)
      rw [singleton_rate B r q eq k source] at res
      rw [(mul_eq_zero.mp res).resolve_left (hn k).ne,mul_zero]
    · rw [sink i hi,zero_mul]
  have matchRate (i) (ne : i ≠ k) : perCapita C s y i = perCapita B r x i := by
    rw [centered C s q (intrinsic_eq C q) y i,centered B r q eq x i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = k
    · subst j
      rw [zeroTerm i ne]
      simp [y]
    · simp [y,hj,C,isolated,ne]
  have residentK : perCapita C s y k = 0 := by
    have alone : ∀ j, j ≠ k → C k j = 0 := by
      intro j ne
      simp [C,isolated,Ne.symm ne]
    rw [singleton_rate C s q (intrinsic_eq C q) k alone]
    simp [y]
  have principalC := principal_of_admissible (isolated_neg k hn) (isolated_admissible k hn ha)
  have xf : y = formalFace C s (insert k S) := by
    apply formalFace_unique_of_principal C s principalC
    · intro i hi
      simp only [Finset.mem_insert,not_or] at hi
      simp [y,hi.1,x,hi.2]
    · intro i mem
      by_cases ne : i = k
      · subst i
        exact residentK
      · exact (matchRate i ne).trans (formalFace_resident_of_principal B r principal S i
          ((Finset.mem_insert.mp mem).resolve_left ne))
  constructor
  · intro i hi
    change 0 < formalFace C s (insert k S) i
    rw [← xf]
    by_cases h : i = k
    · simp [y,h,hq]
    · simpa only [y,ite_eq_right h] using fs i ((Finset.mem_insert.mp hi).resolve_left h)
  · intro i hi
    change perCapita C s (formalFace C s (insert k S)) i = perCapita B r x i
    rw [← xf]
    exact matchRate i hi

/-- A marked witness survives freezing, even if the singleton is a sink
whose actual input depends on a nonstationary upstream solution. -/
theorem witness_of_coupled (B : Interaction) (r q : State) (k : Species)
    (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn)) (sep : Separated B k)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (bad : Witness (feasible B r) (rate B r)) :
    Witness (feasible (isolated B k) (intrinsicAt (isolated B k) q))
      (rate (isolated B k) (intrinsicAt (isolated B k) q)) := by
  obtain ⟨P,bl,m⟩ := bad
  exact project (k := k) bl m (freeze_on_support B r q k hn ha sep hq eq P bl)
    (subface_invader_of_principal _ _
      (principal_of_admissible (isolated_neg k hn) (isolated_admissible k hn ha)))

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``isolated_embeds, ``separated_same, ``isolated_same,
      ``freeze_on_support, ``witness_of_coupled] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Singleton
