import Maths.SixSpeciesClassification.BoundaryRepulsion

/-! A compact forward-invariant core has a maximal compact invariant
attractor obtained from nested images. Strict trapping puts that attractor
in the interior of the core. No chain decomposition is assumed. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompactTrappingAttractor
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def attractor (F : X → X) (K : Set X) : Set X := ⋂ n : ℕ, (F^[n]) '' K

omit [TopologicalSpace X] [T2Space X] in
private theorem images_decrease (F : X → X) {K : Set X} (keep : MapsTo F K K) (n : ℕ) :
    (F^[n+1]) '' K ⊆ (F^[n]) '' K := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨F x,keep hx,by rw [iterate_succ_apply]⟩

theorem compact_nonempty (F : X → X) (hF : Continuous F) {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (keep : MapsTo F K K) :
    IsCompact (attractor F K) ∧ (attractor F K).Nonempty := by
  have hc (n : ℕ) : IsCompact ((F^[n]) '' K) := hK.image (hF.iterate n)
  have closed : IsClosed (attractor F K) := isClosed_iInter (fun n => (hc n).isClosed)
  have sub : attractor F K ⊆ K := by
    intro x hx
    simpa using mem_iInter.mp hx 0
  refine ⟨hK.of_isClosed_subset closed sub,?_⟩
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (F^[n]) '' K) (images_decrease F keep)
    (fun n => hne.image _) (hc 0) (fun n => (hc n).isClosed)

theorem image_eq (F : X → X) (hF : Continuous F) {K : Set X}
    (hK : IsCompact K) (keep : MapsTo F K K) :
    F '' attractor F K = attractor F K := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply mem_iInter.mpr
    intro n
    rcases n with _ | n
    · have hxK : x ∈ K := by simpa using mem_iInter.mp hx 0
      simpa using keep hxK
    · obtain ⟨z,hz,hzx⟩ := mem_iInter.mp hx n
      exact ⟨z,hz,by rw [iterate_succ_apply',hzx]⟩
  · intro y hy
    let D := fun n : ℕ => (F^[n]) '' K ∩ F ⁻¹' {y}
    have hc (n : ℕ) : IsCompact (D n) :=
      (hK.image (hF.iterate n)).inter_right (isClosed_singleton.preimage hF)
    have nonempty (n : ℕ) : (D n).Nonempty := by
      obtain ⟨z,hz,hzy⟩ := mem_iInter.mp hy (n+1)
      refine ⟨(F^[n]) z,⟨z,hz,rfl⟩,?_⟩
      change F ((F^[n]) z) = y
      simpa only [iterate_succ_apply'] using hzy
    have decrease (n : ℕ) : D (n+1) ⊆ D n := by
      intro x hx
      exact ⟨images_decrease F keep n hx.1,hx.2⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      D decrease nonempty (hc 0) (fun n => (hc n).isClosed)
    exact ⟨x,mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1),
      (mem_iInter.mp hx 0).2⟩

omit [TopologicalSpace X] [T2Space X] in
/-- Every fully invariant subset of the core lies in its attractor.
No compactness of that subset is required. -/
theorem maximal (F : X → X) {K A : Set X} (hAK : A ⊆ K)
    (invariant : F '' A = A) : A ⊆ attractor F K := by
  have iterates (n : ℕ) : (F^[n]) '' A = A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show F^[n+1] = F ∘ F^[n] from iterate_succ' F n,
        image_comp,ih,invariant]
  intro x hx
  apply mem_iInter.mpr
  intro n
  have hmem : x ∈ (F^[n]) '' A := by rwa [iterates]
  exact image_mono hAK hmem

omit [T2Space X] in
theorem subset_interior (F : X → X) {K : Set X}
    (trap : F '' K ⊆ interior K) : attractor F K ⊆ interior K := by
  intro x hx
  apply trap
  simpa using mem_iInter.mp hx 1

/-- Every open neighborhood of the nested-image attractor contains all
sufficiently late images of the compact core, uniformly in its start. -/
theorem attracts_core (F : X → X) (hF : Continuous F) {K : Set X}
    (hK : IsCompact K) (keep : MapsTo F K K) {O : Set X}
    (hO : IsOpen O) (contains : attractor F K ⊆ O) :
    ∀ᶠ n : ℕ in atTop, (F^[n]) '' K ⊆ O := by
  let D := fun n : ℕ => (F^[n]) '' K ∩ Oᶜ
  have hc (n : ℕ) : IsCompact (D n) :=
    (hK.image (hF.iterate n)).inter_right hO.isClosed_compl
  have decrease (n : ℕ) : D (n+1) ⊆ D n := by
    intro x hx
    exact ⟨images_decrease F keep n hx.1,hx.2⟩
  have exists_empty : ∃ N, D N = ∅ := by
    by_contra! hn
    have nonempty (n : ℕ) : (D n).Nonempty := hn n
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      D decrease nonempty (hc 0) (fun n => (hc n).isClosed)
    exact (mem_iInter.mp hx 0).2
      (contains (mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1)))
  obtain ⟨N,hN⟩ := exists_empty
  have mono : Antitone D := antitone_nat_of_succ_le decrease
  refine eventually_atTop.mpr ⟨N,fun n hn x hx => ?_⟩
  by_contra ho
  have hmem : x ∈ D N := mono hn ⟨hx,ho⟩
  rw [hN] at hmem
  exact hmem

end
end Maths.SixSpeciesClassification.CompactTrappingAttractor
