import Maths.SixSpeciesClassification.Hybrid.StrongForm
import Maths.SixSpeciesClassification.GraphDecision

/-! Exhaustive reduction of CriterionSuffices to proper cuts and canonical
30-bit supports. Slot order agrees with the census order after omitting
the six diagonal bits. The diagonal is restored as −1. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage
open Maths.Counterexample

abbrev Slot := Fin 30
abbrev Bits := Slot → Bool

def bits (n : ℕ) : Bits := fun k => n.testBit k.val

def Below (b u : Bits) : Prop := ∀ k, b k = true → u k = true

/-- A slot is specified in source, target order. Only unequal vertices
encode an edge. Matrix access is in the opposite order. -/
def slot (j i : Vertex) : Slot :=
  ⟨5*j.val + (if i.val < j.val then i.val else i.val-1), by split <;> omega⟩

def source (k : Slot) : Vertex := ⟨k.val / 5, by omega⟩

def target (k : Slot) : Vertex :=
  ⟨if k.val % 5 < k.val / 5 then k.val % 5 else k.val % 5 + 1, by split <;> omega⟩

theorem slot_pair : ∀ j i : Vertex, j ≠ i →
    source (slot j i) = j ∧ target (slot j i) = i := by decide +kernel

theorem pair_slot : ∀ k : Slot, source k ≠ target k ∧ slot (source k) (target k) = k := by
  decide +kernel

def input (b : Bits) : GraphDecision.Input := fun i j =>
  if i = j then -1 else if b (slot j i) then (if j < i then 1 else -1) else 0

def matrix (b : Bits) : Interaction := fun i j => (input b i j : ℝ)

theorem diagonal (b : Bits) (i : Vertex) : matrix b i i < 0 := by
  simp [matrix,input]

noncomputable def support (A : Interaction) : Bits :=
  fun k => decide (A (target k) (source k) ≠ 0)

theorem support_slot (A : Interaction) {j i : Vertex} (ne : j ≠ i) :
    support A (slot j i) = true ↔ A i j ≠ 0 := by
  simp only [support,(slot_pair j i ne).1,(slot_pair j i ne).2,decide_eq_true_eq]

theorem support_matrix (b : Bits) : support (matrix b) = b := by
  funext k
  have ne := (pair_slot k).1.symm
  by_cases h : source k < target k <;> cases hb : b k <;>
    simp [support,matrix,input,ne,(pair_slot k).2,h,hb]

theorem matrix_signs (A : Interaction) (hn : ∀ i, A i i < 0) (hf : Forward A) :
    SameSigns (matrix (support A)) A := by
  intro i j
  by_cases eq : i = j
  · subst j
    simp [matrix,input,hn i,(hn i).not_gt]
  have nz := support_slot A (Ne.symm eq)
  rcases lt_trichotomy (A i j) 0 with neg | zero | pos
  · have lt := (hf i j eq).2 neg
    simp [matrix,input,eq,nz.mpr neg.ne,lt.not_gt,neg,neg.not_gt]
  · have no : support A (slot j i) ≠ true := fun h => (nz.mp h) zero
    simp [matrix,input,eq,no,zero]
  · have lt := (hf i j eq).1 pos
    simp [matrix,input,eq,nz.mpr pos.ne',lt,pos,pos.not_gt]

/-- Every nonempty proper cut must receive at least one arc. -/
def Connected (b : Bits) : Prop :=
  ∀ S : Finset Vertex, S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j ∉ S, b (slot j i) = true

theorem connected_relabel {A : Interaction} (strong : Strong A) (σ : Equiv.Perm Vertex) :
    Connected (support (relabel σ A)) := by
  intro S ne proper
  by_contra miss
  apply strong (S.map σ.toEmbedding)
  refine ⟨ne.map,?_,?_⟩
  · intro eq
    apply proper
    apply Finset.eq_univ_of_forall
    intro i
    have hi : σ i ∈ S.map σ.toEmbedding := eq.symm ▸ Finset.mem_univ _
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hi
    exact σ.injective e ▸ hj
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b,rfl⟩ := σ.surjective j
  have hb : b ∉ S := fun h => hj (Finset.mem_map.mpr ⟨b,h,rfl⟩)
  have bn : b ≠ a := fun h => hb (h.symm ▸ ha)
  by_contra nz
  exact miss ⟨a,ha,b,hb,(support_slot (relabel σ A) bn).mpr nz⟩

def permuteBits (f : Vertex → Vertex) (b : Bits) : Bits :=
  fun k => b (slot (f (source k)) (f (target k)))

theorem support_relabel (A : Interaction) (σ : Equiv.Perm Vertex) :
    support (relabel σ A) = permuteBits σ (support A) := by
  funext k
  have ne := σ.injective.ne (pair_slot k).1
  rw [Bool.eq_iff_iff,permuteBits,support_slot A ne]
  have h := support_slot (relabel σ A) (pair_slot k).1
  rw [(pair_slot k).2] at h
  exact h

/-- A permutation can compete for the minimum only when it preserves
the order of both endpoints of each occupied slot. -/
def Permitted (f : Vertex → Vertex) (b : Bits) : Prop :=
  ∀ j i, j ≠ i → b (slot (f j) (f i)) = true → (j < i ↔ f j < f i)

theorem forward_rename {A : Interaction} (hf : Forward A) (σ : Equiv.Perm Vertex)
    (allowed : Permitted σ (support A)) : Forward (relabel σ A) := by
  intro i j ne
  have signs := hf (σ i) (σ j) (σ.injective.ne ne)
  have orders := allowed j i ne.symm
  have nz := support_slot A (σ.injective.ne ne.symm)
  constructor
  · intro p
    exact (orders (nz.mpr p.ne')).mpr (signs.1 p)
  · intro n
    exact lt_of_le_of_ne (le_of_not_gt (fun bad =>
      (signs.2 n).not_gt ((orders (nz.mpr n.ne)).mp bad))) ne

/-- Binary score from least to most significant, with the six diagonal
positions omitted. Only comparison of scores is needed for the reduction. -/
def score (b : Bits) : ℕ := ∑ k : Slot, if b k then 2^k.val else 0

def Canonical (b : Bits) : Prop :=
  ∀ f : Vertex → Vertex, Function.Injective f → Permitted f b → score b ≤ score (permuteBits f b)

/-- Every orbit has a minimum. The proof does not need to count orbits or
assume trivial automorphism groups. -/
theorem canonical_coordinates (A : Interaction) (hn : ∀ i, A i i < 0)
    (ha : RelayChain.Obstructions.Admissible (graph A hn)) (strong : Strong A) :
    ∃ σ : Equiv.Perm Vertex, Forward (relabel σ A) ∧ Canonical (support (relabel σ A)) := by
  classical
  obtain ⟨σ₀,h₀⟩ := normal_coordinates A hn ha strong
  let allowed := Finset.univ.filter fun σ : Equiv.Perm Vertex => Forward (relabel σ A)
  have mem (σ : Equiv.Perm Vertex) : σ ∈ allowed ↔ Forward (relabel σ A) := by
    simp [allowed]
  obtain ⟨σ,hσ,least⟩ := Finset.exists_min_image allowed
    (fun τ => score (support (relabel τ A))) ⟨σ₀,(mem _).mpr h₀⟩
  have hf := (mem _).mp hσ
  refine ⟨σ,hf,?_⟩
  intro f inj normal
  let π := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have h := forward_rename hf π normal
  have cmp := least (π.trans σ) ((mem _).mpr h)
  change score (support (relabel σ A)) ≤ score (support (relabel π (relabel σ A))) at cmp
  rw [support_relabel (relabel σ A) π] at cmp
  exact cmp

theorem accepts_iff (b : Bits) :
    GraphDecision.accepts (input b) = true ↔ Criterion (graph (matrix b) (diagonal b)) :=
  GraphDecision.accepts_iff (input b) (matrix b) (diagonal b) (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)

/-- The surviving domain is finite and uses only Boolean and integer data. -/
def Candidate (b : Bits) : Prop :=
  Connected b ∧ Canonical b ∧ GraphDecision.accepts (input b) = true

private def finiteForall {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a ∈ (Finset.univ : Finset α), p a)
    ⟨fun h a => h a (Finset.mem_univ _),fun h a _ => h a⟩

instance (b : Bits) : Decidable (Connected b) := by
  unfold Connected
  exact finiteForall _

instance (b : Bits) : Decidable (Canonical b) := by
  unfold Canonical Permitted Function.Injective
  exact finiteForall _

instance (b : Bits) : Decidable (Candidate b) := by
  unfold Candidate
  infer_instance

theorem represents (A : Interaction) (hn : ∀ i, A i i < 0)
    (criterion : Criterion (graph A hn)) (strong : Strong A) :
    ∃ (b : Bits) (σ : Equiv.Perm Vertex), Candidate b ∧ SameSigns (matrix b) (relabel σ A) := by
  obtain ⟨σ,hf,canonical⟩ := canonical_coordinates A hn criterion.1 strong
  let b := support (relabel σ A)
  have signs := matrix_signs (relabel σ A) (fun i => hn (σ i)) hf
  refine ⟨b,σ,⟨connected_relabel strong σ,canonical,(accepts_iff b).mpr ?_⟩,signs⟩
  exact criterion_of_embedding (H := graph A hn) ⟨σ.toEmbedding,fun i j _ =>
    ⟨(signs i j).2.mp,(signs i j).1.mp⟩⟩ criterion

/-- Transport requires every zero and both nonzero signs to agree. -/
theorem transfer {A B : Interaction} (σ : Equiv.Perm Vertex)
    (signs : SameSigns B (relabel σ A)) (hp : Maths.LotkaVolterra.QualitativelyPermanent B) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  apply (HKS.common_relabel_iff σ A).mp
  intro C shape r eq
  exact hp C (fun i j =>
    ⟨(shape i j).1.trans (signs i j).1.symm,(shape i j).2.trans (signs i j).2.symm⟩) r eq

def StrongSuffices : Prop :=
  ∀ b : Bits, Candidate b → Maths.LotkaVolterra.QualitativelyPermanent (matrix b)

/-- A signed template supplies this statement only when its proof actually
permits every indicated deletion. -/
def Solved (u : Bits) : Prop :=
  ∀ b, Candidate b → Below b u → Maths.LotkaVolterra.QualitativelyPermanent (matrix b)

/-- Exact reduction of the positive direction for the locked six-species
target. The right-hand obligations include no count or classification premise. -/
theorem suffices_iff : CriterionSuffices ↔ ReducibleSuffices ∧ StrongSuffices := by
  constructor
  · intro h
    exact ⟨fun A hn c _ _ => h A hn c,
      fun b hb => h (matrix b) (diagonal b) ((accepts_iff b).mp hb.2.2)⟩
  · rintro ⟨cuts,finite⟩ A hn c
    by_cases strong : Strong A
    · obtain ⟨b,σ,hb,signs⟩ := represents A hn c strong
      exact transfer σ signs (finite b hb)
    · unfold Strong at strong
      push Not at strong
      obtain ⟨S,hS⟩ := strong
      exact cuts A hn c S hS

/-- A user-supplied test can discharge the remaining strong cases once
its accepted certificates are proved sound and exhaustive on Candidate. -/
theorem criterion_of_test (cuts : ReducibleSuffices) (test : Bits → Bool)
    (sound : ∀ b, Candidate b → test b = true →
      Maths.LotkaVolterra.QualitativelyPermanent (matrix b))
    (exhaustive : ∀ b, Candidate b → test b = true) :
    CriterionSuffices :=
  suffices_iff.mpr ⟨cuts,fun b hb => sound b hb (exhaustive b hb)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``support_matrix, ``matrix_signs, ``connected_relabel, ``canonical_coordinates,
      ``represents, ``transfer, ``suffices_iff, ``criterion_of_test] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
