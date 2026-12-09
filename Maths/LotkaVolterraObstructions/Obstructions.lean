import Maths.LotkaVolterraObstructions.BrokenOrder
import Maths.LotkaVolterraObstructions.Semiflow

/-! Logical endpoint of the arbitrary-size theorem. The missing dynamical
input is stated as an explicit proposition about positive forward orbits. -/
namespace RelayChain.Obstructions
open Filter Topology Family

structure Pattern where
  V : Type
  finite : Fintype V
  matrix : V → V → ℝ
  diagonal : ∀ i, matrix i i < 0
attribute [instance] Pattern.finite

def Embeds (P H : Pattern) : Prop :=
  ∃ e : P.V ↪ H.V, ∀ i j, i ≠ j →
    (0 < P.matrix i j → 0 < H.matrix (e i) (e j)) ∧
    (P.matrix i j < 0 → H.matrix (e i) (e j) < 0)

theorem embeds_self (P : Pattern) : Embeds P P :=
  ⟨Function.Embedding.refl _, fun _ _ _ => ⟨id,id⟩⟩

def Admissible (P : Pattern) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (v : I ↪ P.V) (p : Equiv.Perm I),
    (∀ i j, ∃ n : ℕ, p^[n] i = j) →
    (∀ i, v i ≠ v (p i) ∧ P.matrix (v (p i)) (v i) ≠ 0) →
    ∃! i, P.matrix (v (p i)) (v i) < 0

def QualitativelyPermanent (P : Pattern) : Prop :=
  ∀ (B : P.V → P.V → ℝ),
    (∀ i j, (0 < B i j ↔ 0 < P.matrix i j) ∧ (B i j < 0 ↔ P.matrix i j < 0)) →
    ∀ (r a : P.V → ℝ), (∀ i, 0 < a i) → (∀ i, Positive.growth B r a i = 0) →
      ∃ lo hi : P.V → ℝ, (∀ i, 0 < lo i) ∧ ∀ (z : P.V → ℝ), (∀ i, 0 < z i) →
        ∃ x, x 0 = z ∧ Positive.Solution B r x ∧
          (∀ᶠ t : ℝ in atTop, ∀ i, lo i ≤ x t i ∧ x t i ≤ hi i)

def host (m : ℕ) : Pattern where
  V := Species m
  finite := inferInstance
  matrix := fun i j => (interaction i j : ℝ)
  diagonal := fun i => by exact_mod_cast negative_diagonal (m := m) i

theorem host_admissible (m : ℕ) : Admissible (host m) := by
  intro I _ _ v p orbit arrows
  have he (i : I) : Arc (v i) (v (p i)) := by
    obtain ⟨hne,hn⟩ := arrows i
    exact ⟨hne.symm,fun zero => hn (by change (interaction _ _ : ℝ) = 0; simp [zero])⟩
  obtain ⟨i,hi,hu⟩ := exactly_one_negative_on_cycle v p orbit he
  refine ⟨i,?_,?_⟩
  · change (interaction _ _ : ℝ) < 0
    exact_mod_cast hi
  · intro j hj
    apply hu
    change (interaction _ _ : ℝ) < 0 at hj
    exact_mod_cast hj

theorem admissible_of_embedding {P H : Pattern} (e : Embeds P H) (h : Admissible H) :
    Admissible P := by
  obtain ⟨f,hf⟩ := e
  intro I _ _ v p horbit hedge
  have sign (i : I) := hf (v (p i)) (v i) (hedge i).1.symm
  have hne (i : I) : H.matrix (f (v (p i))) (f (v i)) ≠ 0 := by
    rcases lt_or_gt_of_ne (hedge i).2 with hn | hp
    · exact (sign i).2 hn |>.ne
    · exact ((sign i).1 hp).ne'
  obtain ⟨i,hi,hu⟩ := h (v.trans f) p horbit (fun i => ⟨f.injective.ne (hedge i).1,hne i⟩)
  have neg : P.matrix (v (p i)) (v i) < 0 := by
    rcases lt_or_gt_of_ne (hedge i).2 with hn | hp
    · exact hn
    · exact (hi.not_gt ((sign i).1 hp)).elim
  exact ⟨i,neg,fun j hj => hu j ((sign j).2 hj)⟩

theorem embedded_permanent {P : Pattern} {m : ℕ} (emb : Embeds P (host m))
    (small : Fintype.card P.V < m+3) : QualitativelyPermanent P := by
  obtain ⟨f,hf⟩ := emb
  intro B signs r a ha heq
  have G : BrokenOrder.SignedSubgraph m B :=
    ⟨f,fun i j hn hp => by
       have h := (hf i j hn).1 ((signs i j).1.mp hp)
       change 0 < (interaction _ _ : ℝ) at h
       exact_mod_cast h,
     fun i j hn hn' => by
       have h := (hf i j hn).2 ((signs i j).2.mp hn')
       change (interaction _ _ : ℝ) < 0 at h
       exact_mod_cast h⟩
  refine ⟨(fun i => a i/2),(fun i => 2*a i),fun i => half_pos (ha i),?_⟩
  intro z hz
  obtain ⟨x,hzero,hx,_,_,hbox,_⟩ := BrokenOrder.small_subgraph_permanence G small
    (fun i => (signs i i).2.mpr (P.diagonal i)) r a ha heq z hz
  exact ⟨x,hzero,hx,hbox.mono fun t ht i => ⟨(ht i).1.le,(ht i).2.le⟩⟩

/-- The orbit must start strictly inside the orthant, and have a coordinate
arbitrarily close to zero arbitrarily late. -/
def SmallPopulationOrbit (m : ℕ) : Prop :=
  ∃ z : Orthant m, (∀ i, 0 < z.val i) ∧
    ∀ d : ℝ, 0 < d → ∀ L : ℝ, ∃ t ≥ L, ∃ i, (flow t z).val i < d

theorem host_failure {m : ℕ} (bad : SmallPopulationOrbit m) :
    ¬ QualitativelyPermanent (host m) := by
  obtain ⟨z,hpos,dips⟩ := bad
  intro hQ
  let B := (host m).matrix
  let r := fun i => (intrinsic m i : ℝ)
  have growth (y : State m) (i : Species m) : Positive.growth B r y i = rate y i :=
    (rate_matrix y i).symm
  obtain ⟨lo,hi,hlo,boxes⟩ := hQ B (fun i j => ⟨Iff.rfl,Iff.rfl⟩) r (interior m)
    (interior_pos m) (fun i => (growth _ _).trans (interior_rate_zero m i))
  obtain ⟨x,hzero,ode,hbox⟩ := boxes z.val hpos
  have sol : Solution x := fun t ht => hasDerivAt_pi.mpr fun i => by
    change HasDerivAt _ (x t i * rate (x t) i) t
    exact (growth (x t) i) ▸ ode t ht i
  let : Nonempty (host m).V := ⟨Sum.inl 0⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ lo Finset.univ_nonempty
  obtain ⟨L,hL⟩ := eventually_atTop.mp hbox
  obtain ⟨t,ht,j,hd⟩ := dips _ (hlo i) (max L 0)
  have ht0 := (le_max_right _ _).trans ht
  have he : x t = (flow t z).val := by
    rw [flow_val ht0]
    exact BoxFlow.forward_unique _ (smooth_field _) sol (orbit_sol z)
      (hzero.trans (orbit_zero z).symm) ht0
  exact hd.not_ge ((hmin j (Finset.mem_univ _)).trans (by rw [← he]; exact (hL t ((le_max_left _ _).trans ht) j).1))

/-- A forbidden family can be infinite. Its order bound is uniform. -/
theorem no_bounded_forbidden_family (unbounded : ∀ m, SmallPopulationOrbit m) (k : ℕ) :
    ¬ ∃ forbidden : Set Pattern, (∀ P ∈ forbidden, Fintype.card P.V ≤ k) ∧
      ∀ H, Admissible H → (QualitativelyPermanent H ↔ ∀ P ∈ forbidden, ¬ Embeds P H) := by
  rintro ⟨F,size,rule⟩
  let m := k-2
  have ha : Admissible (host m) := host_admissible m
  have hn := host_failure (unbounded m)
  have hit : ¬ ∀ P ∈ F, ¬ Embeds P (host m) := fun hall => hn ((rule _ ha).mpr hall)
  push Not at hit
  obtain ⟨P,hP,emb⟩ := hit
  have hp := embedded_permanent emb (by have := size P hP; dsimp [m]; omega)
  exact (rule P (admissible_of_embedding emb ha)).mp hp P hP (embeds_self P)

end RelayChain.Obstructions
#print axioms RelayChain.Obstructions.no_bounded_forbidden_family
