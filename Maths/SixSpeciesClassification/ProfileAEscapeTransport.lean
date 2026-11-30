import Maths.SixSpeciesClassification.ProfileAGlobalMixtures
import Maths.SixSpeciesClassification.ProfileARealization

/-! Transport arbitrary original-coefficient face mixtures to the displayed
positive-equilibrium coordinates. Every species retains its own positive
growth speed; no time conjugacy or mixture-support restriction is used. -/
namespace Maths.SixSpeciesClassification.ProfileAEscapeTransport
open ProfileAFormalFaces ProfileACanonical
open ProfileARealization (RealizesCanonical normalizedParameters Interaction State)
open PositiveEquilibriumNormalization
noncomputable section

def point (B : Interaction) (r q : State) (S : Face) : State :=
  pullCoordinates (coordinates q (formalFace B r S))

theorem point_growth (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (S : Face) (i : Fin 6) :
    formalRate B r S (sigma i) = speed B q (sigma i) *
      ProfileAMatrix.growth (normalizedParameters B q) (point B r q S) i := by
  rw [formalRate, ProfileARealization.original_growth_identity B r q _ hB hq heq,
    canonical_growth_pull]
  rfl

theorem point_nonnegative (B : Interaction) (r q : State)
    (hq : ∀ i, 0 < q i) (S : Face)
    (hS : ∀ i ∈ S, 0 < formalFace B r S i) (i : Fin 6) :
    0 ≤ point B r q S i := by
  change 0 ≤ formalFace B r S (sigma i) / q (sigma i)
  apply div_nonneg _ (hq _).le
  by_cases hi : sigma i ∈ S
  · exact (hS _ hi).le
  · rw [formalFace_absent B r S _ hi]

theorem point_stationary (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (S : Face) (i : Fin 6) :
    point B r q S i *
      ProfileAMatrix.growth (normalizedParameters B q) (point B r q S) i = 0 := by
  by_cases hi : sigma i ∈ S
  · have hr : formalRate B r S (sigma i) = 0 :=
      formalFace_resident B r hB S _ hi
    rw [point_growth B r q hB hq heq] at hr
    have hs := speed_positive B q (ProfileARealization.diagonal_negative B hB) hq (sigma i)
    rw [(mul_eq_zero.mp hr).resolve_left hs.ne', mul_zero]
  · have hx : point B r q S i = 0 := by
      change formalFace B r S (sigma i) / q (sigma i) = 0
      rw [formalFace_absent B r S _ hi, zero_div]
    rw [hx, zero_mul]

theorem point_boundary (B : Interaction) (r q : State) (S : Face)
    (hS : S ≠ Finset.univ) : ∃ i, point B r q S i = 0 := by
  have missing : ∃ j : Fin 6, j ∉ S := by
    by_contra! hn
    apply hS
    ext j
    simp [hn j]
  obtain ⟨j,hj⟩ := missing
  refine ⟨sigma.symm j, ?_⟩
  change formalFace B r S (sigma (sigma.symm j)) / q (sigma (sigma.symm j)) = 0
  rw [sigma.apply_symm_apply, formalFace_absent B r S j hj, zero_div]

theorem point_physical27 (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0)
    (hphys : ∀ i ∈ Finset.univ.filter (present 43),
      0 < formalFace B r (Finset.univ.filter (present 43)) i) :
    ProfileAMatrix.FacePhysical (normalizedParameters B q) 27
      (point B r q (Finset.univ.filter (present 43))) := by
  apply physical_face_pull _ 27 (by decide)
  have hface : ProfileARealization.FacePhysical B r 43
      (formalFace B r (Finset.univ.filter (present 43))) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact formalFace_absent B r _ i (by simpa using hi)
    · intro i hi
      exact hphys i (by simpa using hi)
    · intro i hi
      exact formalFace_resident B r hB _ i (by simpa using hi)
  have h := (ProfileARealization.physical_normalization B r q _ hB hq heq 43).mp hface
  simpa only [show mapMask 27 = 43 from by decide] using h

theorem weighted_growth (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Face → ℝ) (i : Fin 6) :
    (∑ S, w S * formalRate B r S (sigma i)) = speed B q (sigma i) *
      ∑ S, w S * ProfileAMatrix.growth (normalizedParameters B q) (point B r q S) i := by
  simp_rw [point_growth B r q hB hq heq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem saturated_rows (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Face → ℝ)
    (hrows : ∀ i, ∑ S, w S * formalRate B r S i ≤ 0) :
    ∀ i, ∑ S, w S * ProfileAMatrix.growth (normalizedParameters B q) (point B r q S) i ≤ 0 := by
  intro i
  have h := hrows (sigma i)
  rw [weighted_growth B r q hB hq heq] at h
  have hs := speed_positive B q (ProfileARealization.diagonal_negative B hB) hq (sigma i)
  by_contra! hpos
  exact (not_lt_of_ge h) (mul_pos hs hpos)

end
end Maths.SixSpeciesClassification.ProfileAEscapeTransport
