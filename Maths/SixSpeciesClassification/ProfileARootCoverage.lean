import Maths.SixSpeciesClassification.ProfileASupportCoverage

/-! Elementary coverage of the profile A root-local support families.
The strict escape signs below are explicit guards; their global realization
and completeness of the scanner roots are not asserted by this module. -/
namespace Maths.SixSpeciesClassification.ProfileARootCoverage
open ProfileACanonical (present)
open ProfileAActualMeans (masks)
open ProfileASupportCoverage ProfileARealization PositiveEquilibriumNormalization
noncomputable section

/-- A strictly positive missing-species growth row at each canonical face,
as specified in the four current scanner records. -/
def escapeSpecies : Fin 8 → Fin 6 := ![1,1,3,2,4,0,0,5]

theorem escape_species_missing : ∀ k, ¬ present (masks k) (escapeSpecies k) := by decide

/-- Every active face's strict positive contribution must have an active
distinct face missing the same species in order to compensate its row. -/
def Compensated (A : Finset (Fin 8)) : Prop :=
  A.Nonempty ∧ ∀ k ∈ A, ∃ l ∈ A,
    escapeSpecies l ≠ escapeSpecies k ∧ ¬ present (masks l) (escapeSpecies k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem compensated_family : ∀ A : Finset (Fin 8), Compensated A →
    A.image masks ∈ ProfileACanonical.canonicalFamilies := by
  unfold Compensated
  decide

/-- This proves support closure from the actual weak saturated rows. Only
positive-weight faces need resident zeros and the strict escape guard. -/
theorem saturated_compensated (w : Fin 8 → ℝ) (g : Fin 8 → Fin 6 → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hweight : 0 < ∑ k, w k)
    (hresident : ∀ k, 0 < w k → ∀ i, present (masks k) i → g k i = 0)
    (hescape : ∀ k, 0 < w k → 0 < g k (escapeSpecies k))
    (hrows : ∀ i, ∑ k, w k*g k i ≤ 0) :
    Compensated (Finset.univ.filter (fun k => 0 < w k)) := by
  classical
  let A := Finset.univ.filter (fun k => 0 < w k)
  have hactive (k : Fin 8) : k ∈ A ↔ 0 < w k := by simp [A]
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hz : ∀ k, w k = 0 := by
      intro k
      have hnot : ¬ 0 < w k := by
        intro hk
        exact hn ⟨k, (hactive k).mpr hk⟩
      exact le_antisymm (le_of_not_gt hnot) (hw k)
    simp only [hz, Finset.sum_const_zero, lt_self_iff_false] at hweight
  · intro k hk
    have hkpos := (hactive k).mp hk
    by_contra hn
    have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin 8)),
        0 ≤ w l*g l (escapeSpecies k) := by
      intro l _
      by_cases hl : 0 < w l
      · by_cases heq : escapeSpecies l = escapeSpecies k
        · rw [← heq]
          exact (mul_pos hl (hescape l hl)).le
        · have hp : present (masks l) (escapeSpecies k) := by
            by_contra hp
            exact hn ⟨l, (hactive l).mpr hl, heq, hp⟩
          rw [hresident l hl _ hp, mul_zero]
      · have hz : w l = 0 := le_antisymm (le_of_not_gt hl) (hw l)
        rw [hz, zero_mul]
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ k)
    have hpos := mul_pos hkpos (hescape k hkpos)
    have hsum := hrows (escapeSpecies k)
    linarith

/-- With the eight physical-face labels and escape guards, a saturated
nonzero mixture necessarily selects one of the proved 49 local families.
This replaces a root-local Boolean/linear selection search by a Lean proof. -/
theorem saturated_local_family (w : Fin 8 → ℝ) (g : Fin 8 → Fin 6 → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hweight : 0 < ∑ k, w k)
    (hresident : ∀ k, 0 < w k → ∀ i, present (masks k) i → g k i = 0)
    (hescape : ∀ k, 0 < w k → 0 < g k (escapeSpecies k))
    (hrows : ∀ i, ∑ k, w k*g k i ≤ 0) :
    (Finset.univ.filter (fun k => 0 < w k)).image masks ∈
      ProfileACanonical.canonicalFamilies :=
  compensated_family _ (saturated_compensated w g hw hweight hresident hescape hrows)

#print axioms saturated_local_family
end
end Maths.SixSpeciesClassification.ProfileARootCoverage
