import Maths.SixSpeciesClassification.BulkDistinctExclusion

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

/-- The two possible terminal faces contribute linearly with their actual weights.
The F-only case allows either sign of its species-zero growth. -/
private theorem pooled_source {z : Parameters} (hz : Positives z) (f e : ℝ)
    (hf : 0 ≤ f) (he : 0 ≤ e) (nonempty : 0 < f+e)
    (f2 : 0 < f → 0 < z.F2n) (e2 : 0 < e → 0 < z.E2n)
    (both : 0 < f → 0 < e → 0 < z.F0n)
    (ha : 0 < z.A2n) (g3 : 0 < z.F3n*f+z.E3n*e) :
    (z.e+z.b)*(z.F3n*f+z.E3n*e)*z.Q <
      z.g*(z.A0n*(z.F2n*f+z.E2n*e)+z.A2n*(z.F0n*f)) ∧ 0 < z.q := by
  have hcoef : 0 < z.e+z.b := add_pos hz.e hz.b
  have hQ := Q_pos hz
  have hA0 : 0 < z.A0n := lt_trans (mul_pos (by linarith [hz.b]) hQ) (A0n_lower hz)
  have qual : 0 < z.F3n ∨ 0 < z.E3n := by
    by_contra! no
    exact g3.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg no.1 hf)
      (mul_nonpos_of_nonpos_of_nonneg no.2 he))
  refine ⟨?_,qual.elim (F3n_forces_q hz) (E3n_forces_q hz)⟩
  rcases he.eq_or_lt with h | epos
  · rw [← h] at nonempty g3 ⊢
    simp only [mul_zero,add_zero] at nonempty g3 ⊢
    have hit := compensated_source_F hz ha (f2 nonempty) ((mul_pos_iff_of_pos_right nonempty).mp g3)
    nlinarith only [mul_lt_mul_of_pos_right hit nonempty]
  rcases hf.eq_or_lt with h | fpos
  · rw [← h] at g3 ⊢
    simp only [mul_zero,zero_add,add_zero] at g3 ⊢
    have hit := compensated_source_E hz ha (e2 epos) ((mul_pos_iff_of_pos_right epos).mp g3)
    nlinarith only [mul_lt_mul_of_pos_right hit epos]
  have F : (z.e+z.b)*z.F3n*z.Q < z.g*(z.A0n*z.F2n+z.A2n*z.F0n) := by
    by_cases h : 0 < z.F3n
    · exact compensated_source_F hz ha (f2 fpos) h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hcoef.le (le_of_not_gt h)) hQ.le)
        (mul_pos hz.g (add_pos (mul_pos hA0 (f2 fpos)) (mul_pos ha (both fpos epos))))
  have E : (z.e+z.b)*z.E3n*z.Q < z.g*(z.A0n*z.E2n) := by
    by_cases h : 0 < z.E3n
    · exact compensated_source_E hz ha (e2 epos) h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hcoef.le (le_of_not_gt h)) hQ.le)
        (mul_pos hz.g (mul_pos hA0 (e2 epos)))
  nlinarith only [mul_lt_mul_of_pos_right F fpos,mul_lt_mul_of_pos_right E epos]

/-- A strict surplus in the combined zero/five row suffices even if face 44
has zero mass. The proof first shows that saturation would force its mass positive. -/
theorem pooled_cycle_exclusion {z : Parameters} (hz : Positives z) (a c d f e : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d) (hf : 0 ≤ f) (he : 0 ≤ e)
    (nonempty : 0 < f+e) (f2 : 0 < f → 0 < z.F2n) (e2 : 0 < e → 0 < z.E2n)
    (both : 0 < f → 0 < e → 0 < z.F0n)
    (C2 : 0 < z.C2n) (D2 : 0 < d → 0 < z.D2n) (B5 : 0 < z.B5n) (D4 : 0 < z.D4n)
    (row0 : z.A0n*a + z.F0n*f < z.D0n*d)
    (row2 : z.F2n*f + z.E2n*e ≤ z.A2n*a)
    (row3 : z.C3n*c ≤ z.F3n*f + z.E3n*e)
    (row4 : z.D4n*d ≤ z.C4n*c) : False := by
  have A0 : 0 < z.A0n := lt_trans (mul_pos (by linarith [hz.b]) (Q_pos hz)) (A0n_lower hz)
  have G2 : 0 < z.F2n*f + z.E2n*e := by
    rcases hf.eq_or_lt with h | fpos
    · rw [← h] at nonempty ⊢
      simp only [mul_zero,zero_add] at nonempty ⊢
      exact mul_pos (e2 nonempty) nonempty
    rcases he.eq_or_lt with h | epos
    · rw [← h]; simpa using mul_pos (f2 fpos) fpos
    exact add_pos (mul_pos (f2 fpos) fpos) (mul_pos (e2 epos) epos)
  have A2 := (mul_pos_iff_of_pos_right ha).mp (lt_of_lt_of_le G2 row2)
  have G3 := lt_of_lt_of_le (mul_pos (C3n_pos hz) hc) row3
  obtain ⟨source,qpos⟩ := pooled_source hz f e hf he nonempty f2 e2 both A2 G3
  have S : 0 < z.A0n*(z.F2n*f+z.E2n*e) + z.A2n*(z.F0n*f) :=
    (mul_pos_iff_of_pos_left hz.g).mp (lt_trans (mul_pos (mul_pos (add_pos hz.e hz.b) G3) (Q_pos hz)) source)
  have dpos : 0 < d := by
    rcases hd.eq_or_lt with h | h
    · rw [← h,mul_zero] at row0
      nlinarith only [S,mul_lt_mul_of_pos_left row0 A2,mul_le_mul_of_nonneg_left row2 A0.le]
    · exact h
  let slack := z.D0n*d - (z.A0n*a + z.F0n*f)
  apply Internal.numerator_cycle_exclusion_of_loss z hz (h50_pos z hz) C2 (D2 dpos) A0 B5
    (show 0 < slack from sub_pos.mpr row0) (C3n_pos hz) D4 (z.F0n*f)
    (z.F2n*f+z.E2n*e) (z.F3n*f+z.E3n*e) a 1 c d 1 G2 ha zero_lt_one hc dpos zero_lt_one
  · exact fun _ _ => source
  · exact fun _ => qpos
  · dsimp [slack]; linarith
  · simpa using row2
  · simpa using row3
  · exact row4

end Maths.SixSpeciesClassification.BulkDistinct
