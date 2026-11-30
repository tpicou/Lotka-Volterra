import Maths.SixSpeciesClassification.ProfileAMatrix
import Maths.SixSpeciesClassification.ProfileASourceCompensation

/-! Exact displayed source-six identities and the population comparison
needed by the compensated Profile A exclusion. No unverified support
enumerator or sign propagation is used in these identities. -/

namespace Maths.SixSpeciesClassification.ProfileASourceSix
open ProfileAExclusion ProfileAMatrix

/-- The additional source has positive missing-species-zero growth
whenever any physical old source is available. The identity simultaneously
covers old supports 7, 15 and 23. -/
theorem source6_growth0_identity (p : Parameters) (x y : State)
    (hx : FacePhysical p 6 x)
    (hy0 : growth p y 0 = 0) (hy1 : growth p y 1 = 0)
    (hy2 : growth p y 2 = 0) (hy5 : y 5 = 0) :
    growth p x 0 = p.P*y 0+p.a*p.e*p.f*y 3+p.b*y 4 := by
  have hr1 := hx.resident 1 (by decide)
  have hr2 := hx.resident 2 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz4 := hx.absent 4 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz3,hz4,hz5,hy5,Parameters.P] at hr1 hr2 hy0 hy1 hy2 ⊢
  linear_combination hy0+p.a*hy1+p.a*p.e*hy2-p.a*hr1-p.a*p.e*hr2

theorem source6_growth0_positive (p : Parameters) (hp : Positive p) (x y : State)
    (hx : FacePhysical p 6 x) (hypos : 0 < y 0)
    (hy3 : 0 ≤ y 3) (hy4 : 0 ≤ y 4)
    (hy0 : growth p y 0 = 0) (hy1 : growth p y 1 = 0)
    (hy2 : growth p y 2 = 0) (hy5 : y 5 = 0) : 0 < growth p x 0 := by
  rw [source6_growth0_identity p x y hx hy0 hy1 hy2 hy5]
  have hP : 0 < p.P := by dsimp [Parameters.P]; exact add_pos zero_lt_one (mul_pos hp.a hp.d)
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hP hypos)
      (mul_nonneg (mul_pos (mul_pos hp.a hp.e) hp.f).le hy3))
    (mul_nonneg hp.b.le hy4)

/-- Source six alone cannot supply a nonpositive row five. -/
theorem source6_growth5_positive (p : Parameters) (hp : Positive p) (x : State)
    (hx : FacePhysical p 6 x) : 0 < growth p x 5 := by
  have hz0 := hx.absent 0 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz3,hz5]
  linarith [hp.k,hp.l]

/-- The shared resident equations force a positive fourth-coordinate
difference before any row-zero growth sign is used. -/
theorem source_gap_positive (f h i X R V EB G3 : ℝ)
    (hf : 0 < f) (hh : 0 < h) (hi : 0 < i) (hX : 0 < X)
    (hEB : 0 < EB) (hG3 : G3 ≤ 0)
    (hr2 : EB = f*R-X) (hr3 : G3 = h*X+R-i*V) : 0 < R ∧ 0 < V := by
  have hfR : 0 < f*R := by linarith
  have hR : 0 < R := (mul_pos_iff_of_pos_left hf).mp hfR
  have hiV : 0 < i*V := by nlinarith [mul_pos hh hX]
  exact ⟨hR,(mul_pos_iff_of_pos_left hi).mp hiV⟩

/-- Actual source and fixed-face populations give the strict comparison
that pays for the source-zero residual in the product argument. -/
theorem population_comparison (j k l A0 A3 B0 B3 T V GA UA : ℝ)
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hB0 : B0 < 1) (hB3 : B3 < 1) (hA3 : A3 < B3)
    (hV : 0 < V) (hUA : 0 < UA)
    (hT : T = A0-B0) (hGA : GA = j*T+V)
    (hrow5 : UA = k*(A0-1)+l*(A3-1)-1) :
    0 < GA ∧ j*UA < k*GA := by
  have hsmall : A3-1 < 0 := by linarith
  have hnegative : l*(A3-1) < 0 := mul_neg_of_pos_of_neg hl hsmall
  have hB : 0 < k*(1-B0) := mul_pos hk (by linarith)
  have hkT := congrArg (fun z : ℝ => k*z) hT
  have hgain : UA < k*T := by nlinarith only [hrow5,hkT,hnegative,hB]
  have hTpos : 0 < T := (mul_pos_iff_of_pos_left hk).mp (hUA.trans hgain)
  have hpositive : 0 < GA := by rw [hGA]; positivity
  have h1 := mul_lt_mul_of_pos_left hgain hj
  have h2 := mul_pos hk hV
  have hkGA := congrArg (fun z : ℝ => k*z) hGA
  exact ⟨hpositive,by nlinarith only [h1,h2,hkGA]⟩

end Maths.SixSpeciesClassification.ProfileASourceSix
