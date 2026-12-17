import Maths.SixSpeciesClassification.ProfileAExclusion

/-! A positive source row-zero residual can be retained in the two
Profile A comparisons where it occurs. The residual cancels through a
strict population comparison; it need not be discarded or assumed zero. -/

namespace Maths.SixSpeciesClassification.ProfileASourceCompensation
open ProfileAExclusion

/-- The exact source comparison retains the additional source row-zero
growth, allowing a source without resident species zero. -/
theorem source_comparison_with_residual (p : Parameters) (hp : Positive p)
    (X T V R GA EB G3 z : ℝ) (hX : 0 < X) (hG3 : G3 ≤ 0)
    (hr0 : p.P * T = p.a * p.e * X + p.b * V - z)
    (hr4 : GA = p.j * T + V) (hr2 : EB = p.f * R - X)
    (hr3 : G3 = p.h * X + R - p.i * V) :
    p.Q * EB < p.f * p.i * (p.P * GA + p.j * z) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  have hid : p.f * p.i * (p.P * GA + p.j * z) - p.Q * EB =
      (p.f * p.i * p.j * p.a * p.e + p.Q * (1 + p.f * p.h)) * X -
        p.Q * p.f * G3 := by
    dsimp [Parameters.P,Parameters.Q] at *
    linear_combination p.f * p.i * p.j * hr0 +
      (1+p.a*p.d) * p.f * p.i * hr4 -
      (1+p.a*p.d+p.b*p.j) * hr2 +
      (1+p.a*p.d+p.b*p.j) * p.f * hr3
  have hQ : 0 < p.Q := by dsimp [Parameters.Q,Parameters.P]; positivity
  have hnegative : 0 ≤ -G3 := neg_nonneg.mpr hG3
  apply sub_pos.mp
  rw [hid]
  have heq : (p.f*p.i*p.j*p.a*p.e+p.Q*(1+p.f*p.h))*X-p.Q*p.f*G3 =
      (p.f*p.i*p.j*p.a*p.e+p.Q*(1+p.f*p.h))*X+p.Q*p.f*(-G3) := by ring
  rw [heq]
  positivity

/-- Retaining the source residual strengthens the cross-block comparison.
The positive remainder is the sum of positive terminal populations and
the nonnegative source/terminal residual terms. -/
theorem cross_comparison_with_residual (P a k UA GC T z G0 rem : ℝ)
    (hP : 0 < P) (hk : 0 < k) (hrem : 0 < rem) (hG0 : G0 ≤ 0)
    (hgain : UA < k*T) (hidentity : a*GC = P*T+rem+z-G0) :
    P*UA+k*z < a*k*GC := by
  have hfirst := mul_lt_mul_of_pos_left hgain hP
  have hsecond := mul_lt_mul_of_pos_left
    (show P*T+z < a*GC by linarith only [hidentity,hrem,hG0]) hk
  nlinarith only [hfirst,hsecond]

/-- The residual in the first comparison is paid for by its strengthening
of the third. The actual comparison `k*GA > j*UA` has exactly the sign
needed to eliminate it without division. -/
theorem compensated_pair_comparison (p : Parameters) (hp : Positive p)
    (GA UA EB GC z : ℝ) (hGA : 0 < GA) (hUA : 0 < UA) (hz : 0 ≤ z)
    (hpopulation : p.j*UA < p.k*GA)
    (hfirst : p.Q*EB < p.f*p.i*(p.P*GA+p.j*z))
    (hthird : p.P*UA+p.k*z < p.a*p.k*GC) :
    p.Q*EB*UA < p.f*p.i*p.a*p.k*GA*GC := by
  have hpaid := mul_le_mul_of_nonneg_right hpopulation.le hz
  have hthirdScaled := mul_lt_mul_of_pos_right hthird hGA
  have heffective : (p.P*GA+p.j*z)*UA < p.a*p.k*GA*GC := by
    nlinarith only [hpaid,hthirdScaled]
  have h1 := mul_lt_mul_of_pos_right hfirst hUA
  have h2 := mul_lt_mul_of_pos_left heffective (mul_pos hp.f hp.i)
  have hstep : p.f*p.i*(p.P*GA+p.j*z)*UA < p.f*p.i*p.a*p.k*GA*GC := by
    convert h2 using 1 <;> ring
  exact h1.trans hstep

/-- The compensated two-comparison product, together with the unchanged
terminal and fixed-face comparisons, excludes positive saturated masses.
This is the source-six extension of the old four-comparison arithmetic. -/
theorem compensated_product_exclusion (p : Parameters) (hp : Positive p)
    (GA UA EB GB GC VC GD ID z : ℝ)
    (hGA : 0 < GA) (hUA : 0 < UA) (hEB : 0 < EB) (_hGB : 0 < GB)
    (hGC : 0 < GC) (hVC : 0 < VC) (hGD : 0 < GD) (hID : 0 < ID)
    (hz : 0 ≤ z) (hpopulation : p.j*UA < p.k*GA)
    (h1 : p.Q*EB < p.f*p.i*(p.P*GA+p.j*z))
    (h2 : p.L*VC < p.j*p.c*p.l*p.h*GD)
    (h3 : p.P*UA+p.k*z < p.a*p.k*GC)
    (h4 : p.a*p.M*ID < p.Q*GB)
    (hsat : GA*GD*GC*GB ≤ EB*VC*UA*ID) : False := by
  have hpair := compensated_pair_comparison p hp GA UA EB GC z hGA hUA hz hpopulation h1 h3
  have hconstant := comparison_constant p hp
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  have hQ : 0 < p.Q := by dsimp [Parameters.Q,Parameters.P]; positivity
  have hL : 0 < p.L := by dsimp [Parameters.L,Parameters.K]; positivity
  have hM : 0 < p.M := by dsimp [Parameters.M]; positivity
  have hscale : 0 < p.scale := by dsimp [Parameters.scale]; positivity
  have hA : 0 < p.f*p.i*p.a*p.k*GA*GC := by positivity
  have hB : 0 < p.j*p.c*p.l*p.h*GD := by positivity
  have hAB := (mul_lt_mul_of_pos_right hpair (mul_pos hL hVC)).trans
    (mul_lt_mul_of_pos_left h2 hA)
  have hABC := (mul_lt_mul_of_pos_right hAB (mul_pos (mul_pos ha hM) hID)).trans
    (mul_lt_mul_of_pos_left h4 (mul_pos hA hB))
  have hnormalized : (p.Q*p.a)*((p.L*p.M)*(EB*VC*UA*ID)) <
      (p.Q*p.a)*(p.scale*(GA*GD*GC*GB)) := by
    convert hABC using 1 <;> (try dsimp [Parameters.scale]) <;> ring
  have hgap : 0 < (p.Q*p.a)*(p.scale*(GA*GD*GC*GB)-(p.L*p.M)*(EB*VC*UA*ID)) := by
    nlinarith only [hnormalized]
  have hstrict := sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hQ ha)).mp hgap)
  have hconstantScaled := mul_lt_mul_of_pos_right hconstant
    (show 0 < EB*VC*UA*ID by positivity)
  have hsaturated := mul_le_mul_of_nonneg_left hsat hscale.le
  linarith only [hstrict,hconstantScaled,hsaturated]

end Maths.SixSpeciesClassification.ProfileASourceCompensation
