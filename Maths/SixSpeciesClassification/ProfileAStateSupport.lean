import Maths.SixSpeciesClassification.ProfileAAmbientResidentCores
import Maths.SixSpeciesClassification.CompletePathSupport

/-! Exact finite support indices for actual box states and resident cores. -/
namespace Maths.SixSpeciesClassification.ProfileAStateSupport
open Set Filter Function Topology
open ProfileAFormalFaces ProfileARowCertificates ProfileAAmbientResidentCores
  ProfileARealization PositiveEquilibriumNormalization
noncomputable section

set_option maxRecDepth 100000 in
theorem maskFace_injective : Function.Injective (fun s : Fin 64 => maskFace s.val) := by decide
set_option maxRecDepth 100000 in
theorem maskFace_surjective : Function.Surjective (fun s : Fin 64 => maskFace s.val) := by decide

def support (U : State) (z : CompactBoxFlow.Box U) : Face :=
  Finset.univ.filter (fun i => 0 < z.val i)

def index (U : State) (z : CompactBoxFlow.Box U) : Fin 64 :=
  Classical.choose (maskFace_surjective (support U z))

theorem index_face (U : State) (z : CompactBoxFlow.Box U) :
    maskFace (index U z).val = support U z :=
  Classical.choose_spec (maskFace_surjective (support U z))

theorem mem_support (U : State) (z : CompactBoxFlow.Box U) (i : Fin 6) :
    i ∈ support U z ↔ 0 < z.val i := by simp [support]

theorem exact_support (U : State) (z : CompactBoxFlow.Box U) :
    ExactSupport U (index U z) z := by
  rw [ExactSupport,index_face]
  constructor
  · intro i hi
    exact (mem_support U z i).mp hi
  · intro i hi
    exact le_antisymm (le_of_not_gt (fun h => hi ((mem_support U z i).mpr h))) (z.property.1 i)

theorem exact_support_index (U : State) (z : CompactBoxFlow.Box U) (s : Fin 64)
    (hs : ExactSupport U s z) : index U z = s := by
  apply maskFace_injective
  change maskFace (index U z).val = maskFace s.val
  rw [index_face]
  ext i
  rw [mem_support]
  constructor
  · intro hi
    by_contra hnot
    exact hi.ne' (hs.2 i hnot)
  · exact hs.1 i

theorem core_index {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U}
    (D : Data B r U model) (s : Fin 64) {z : CompactBoxFlow.Box U}
    (hz : z ∈ (D s).carrier) : index U z = s :=
  exact_support_index U z s ((D s).exact_support hz)

theorem cores_pairwise_disjoint {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U}
    (D : Data B r U model) : Pairwise (fun s t => Disjoint (D s).carrier (D t).carrier) := by
  intro s t hne
  apply Set.disjoint_left.mpr
  intro z hs ht
  exact hne ((core_index D s hs).symm.trans (core_index D t ht))

theorem boundary_iff (U : State) (z : CompactBoxFlow.Box U) :
    (index U z).val < 63 ↔ ∃ i, z.val i = 0 := by
  have full : ∀ s : Fin 64, maskFace s.val = Finset.univ ↔ s.val = 63 := by decide
  have hfull : support U z = Finset.univ ↔ ∀ i, 0 < z.val i := by
    constructor
    · intro h i
      exact (mem_support U z i).mp (h ▸ Finset.mem_univ i)
    · intro h
      ext i
      simp [mem_support,h i]
  constructor
  · intro hlt
    by_contra! hp
    have hpos (i : Fin 6) : 0 < z.val i := lt_of_le_of_ne (z.property.1 i) (Ne.symm (hp i))
    have he := (full (index U z)).mp (by rw [index_face]; exact hfull.mpr hpos)
    omega
  · rintro ⟨i,hi⟩
    have hn : (index U z).val ≠ 63 := by
      intro he
      have hf := (full (index U z)).mpr he
      rw [index_face] at hf
      exact (hfull.mp hf i).ne' hi
    have bound := (index U z).isLt
    omega

theorem support_subset_of_absent (U : State) (z : CompactBoxFlow.Box U) (S : Face)
    (absent : ∀ i ∉ S, z.val i = 0) : support U z ⊆ S := by
  intro i hi
  by_contra hnot
  exact ((mem_support U z i).mp hi).ne' (absent i hnot)

theorem support_card_lt_of_not_exact (U : State) (z : CompactBoxFlow.Box U) (s : Fin 64)
    (absent : ∀ i ∉ maskFace s.val, z.val i = 0)
    (not_exact : ¬ExactSupport U s z) : (support U z).card < (maskFace s.val).card := by
  have sub := support_subset_of_absent U z (maskFace s.val) absent
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨sub,?_⟩
  intro heq
  apply not_exact
  refine ⟨?_,absent⟩
  intro i hi
  exact (mem_support U z i).mp (heq.symm ▸ hi)

theorem path_support (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (p : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (p t) = p (t+s)) (a b : ℝ) :
    support U (p a) = support U (p b) := by
  ext i
  simpa only [mem_support] using CompletePathSupport.path_positive_iff B r U model p complete i a b

end
end Maths.SixSpeciesClassification.ProfileAStateSupport
