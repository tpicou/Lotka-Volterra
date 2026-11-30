import Maths.SixSpeciesClassification.ProfileARootRecords

/-! The sole extra root produced by sign-only enumeration is impossible
from the actual resident equations. This removes the need for the external
anchor-arithmetic pruning step for this particular branch. -/
namespace Maths.SixSpeciesClassification.ProfileAExtraRoot
open ProfileAExclusion ProfileACanonical
open ProfileARealization PositiveEquilibriumNormalization
noncomputable section

/-- The displayed face13 has both populations4 and5 absent. Its resident
rows2,3 force its population3 strictly below the positive equilibrium value1. -/
theorem face13_population3_lt_one (p : Parameters) (hp : Positive p)
    (x : ProfileAMatrix.State) (hx : ProfileAMatrix.FacePhysical p 13 x) : x 3 < 1 := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.absent 4 (by decide)
  have h5 := hx.absent 5 (by decide)
  simp [ProfileAMatrix.growth,h4,h5] at h2 h3
  have hi : (1+p.f*p.h)*(1-x 3) = p.h*p.g+p.i := by
    linear_combination p.h*h2+h3
  have hd : 0 < 1+p.f*p.h := by have := hp.f; have := hp.h; positivity
  have hn : 0 < p.h*p.g+p.i := by have := hp.h; have := hp.g; have := hp.i; positivity
  have hg : 0 < 1-x 3 := (mul_pos_iff_of_pos_left hd).mp (hi ▸ hn)
  linarith

/-- On this physical face at least one of displayed rates4,5 is strictly
positive. In particular the two nonpositive flags of the extra root conflict. -/
theorem face13_rates_positive (p : Parameters) (hp : Positive p)
    (x : ProfileAMatrix.State) (hx : ProfileAMatrix.FacePhysical p 13 x) :
    0 < ProfileAMatrix.growth p x 4 ∨ 0 < ProfileAMatrix.growth p x 5 := by
  by_cases h4 : 0 < ProfileAMatrix.growth p x 4
  · exact Or.inl h4
  right
  have h4le := le_of_not_gt h4
  have hx4 := hx.absent 4 (by decide)
  have hx5 := hx.absent 5 (by decide)
  have hx3 := face13_population3_lt_one p hp x hx
  simp [ProfileAMatrix.growth,hx4] at h4le
  have hmul : 0 < p.j*(1-x 0) := by nlinarith only [h4le]
  have hx0 : 0 < 1-x 0 := (mul_pos_iff_of_pos_left hp.j).mp hmul
  have hterm : 0 < 1+p.k*(1-x 0)+p.l*(1-x 3) := by
    have := hp.k
    have := hp.l
    have : 0 < 1-x 3 := sub_pos.mpr hx3
    positivity
  simp [ProfileAMatrix.growth,hx5]
  nlinarith only [hterm]

theorem face13_maps_to_56 : mapMask 13 = 56 := by decide

/-- The contradiction is transported back to arbitrary compatible original
coefficients, with positive species speeds explicitly retained. -/
theorem original_face56_rates_positive (B : Interaction) (r q x : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hx : FacePhysical B r 56 x) :
    0 < growth B r x 1 ∨ 0 < growth B r x 2 := by
  let p := normalizedParameters B q
  have hp : Positive p := (normalized_representation B q hB hq).1
  have hn := (physical_normalization B r q x hB hq heq 56).mp hx
  have hd : ProfileAMatrix.FacePhysical p 13 (pullCoordinates (coordinates q x)) := by
    apply physical_face_pull p 13 (by decide)
    simpa only [face13_maps_to_56] using hn
  have hg4 := canonical_growth_pull p (coordinates q x) 4
  have hg5 := canonical_growth_pull p (coordinates q x) 5
  have hs4 : sigma 4 = 1 := by decide
  have hs5 : sigma 5 = 2 := by decide
  rw [hs4] at hg4
  rw [hs5] at hg5
  rcases face13_rates_positive p hp _ hd with h | h
  · left
    rw [original_growth_identity B r q x hB hq heq 1]
    apply mul_pos (speed_positive B q (diagonal_negative B hB) hq 1)
    exact hg4.symm ▸ h
  · right
    rw [original_growth_identity B r q x hB hq heq 2]
    apply mul_pos (speed_positive B q (diagonal_negative B hB) hq 2)
    exact hg5.symm ▸ h

theorem extra_root_infeasible (B : Interaction) (r q x : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hx : FacePhysical B r 56 x)
    (h1 : growth B r x 1 ≤ 0) (h2 : growth B r x 2 ≤ 0) : False := by
  rcases original_face56_rates_positive B r q x hB hq heq hx with h | h
  · exact (not_lt_of_ge h1) h
  · exact (not_lt_of_ge h2) h

#print axioms original_face56_rates_positive
#print axioms extra_root_infeasible
end
end Maths.SixSpeciesClassification.ProfileAExtraRoot
