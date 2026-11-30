import Maths.SixSpeciesClassification.Averaged4eRealization

/-! Three-support exclusions for the base averaged matrix. Eliminate the
two common resident equations, then compare species 0, 1 and 3 on their
respective axes. The auxiliary terminal need not be a physical equilibrium. -/
namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section

namespace Residual
private def D (p : Parameters) := 1 + p.d*p.g + p.e*p.g*p.i
private def V (p : Parameters) := 1 + p.j*p.l

/-- Growth rows after eliminating residents 2 and 4. Arguments are the
populations of species 0, 1, 3 and 5, in that order. -/
private def f0 (p : Parameters) (x y z v : ℝ) :=
  -(x-1) - p.a*p.e*p.h*(y-1) - p.a*(p.d+p.e*p.i)*(z-1) - (p.b+p.a*p.e*p.j)*(v-1)
private def f1 (p : Parameters) (y v : ℝ) := -(y-1) + p.c*(v-1)
private def f3 (p : Parameters) (y z v : ℝ) :=
  (p.f-p.e*p.g*p.h)*(y-1) - D p*(z-1) - p.e*p.g*p.j*(v-1)
private def f5 (p : Parameters) (x y z v : ℝ) :=
  p.k*(x-1) - p.l*p.h*(y-1) - p.l*p.i*(z-1) - V p*(v-1)

private theorem eliminate (p : Parameters) (h0 : p.u=0 ∧ p.v=0 ∧ p.t=0)
    (x : State) (r2 : growth p x 2 = 0) (r4 : growth p x 4 = 0) :
    growth p x 0 = f0 p (x 0) (x 1) (x 3) (x 5) ∧
    growth p x 1 = f1 p (x 1) (x 5) ∧
    growth p x 3 = f3 p (x 1) (x 3) (x 5) ∧
    growth p x 5 = f5 p (x 0) (x 1) (x 3) (x 5) := by
  rcases h0 with ⟨hu,hv,ht⟩
  simp [growth, hu,hv,ht, f0,f1,f3,f5,D,V] at r2 r4 ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination -p.a*r2 - p.a*p.e*r4
  · linear_combination -p.g*r2 - p.g*p.e*r4
  · linear_combination -p.l*r4

private theorem axis_exclusion (p : Parameters) (hp : Positive p)
    (x y z vx vy vz : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (x0 : f0 p x 0 0 vx = 0) (y0 : f0 p 0 y 0 vy ≤ 0)
    (y1 : f1 p y vy = 0) (z1 : f1 p 0 vz ≤ 0)
    (z3 : f3 p 0 z vz = 0) (x3 : f3 p 0 0 vx ≤ 0)
    (x5 : f5 p x 0 0 vx = 0) (y5 : f5 p 0 y 0 vy = 0)
    (z5 : f5 p 0 0 z vz = 0) : False := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,_,_,_⟩
  dsimp [f0,f1,f3,f5,D,V] at *
  have vpos : 0 < 1+p.j*p.l := by positivity
  have first : p.j*p.k*x < p.h*y := by
    apply lt_of_mul_lt_mul_left (a := p.a*p.e) _ (by positivity)
    have loss := mul_nonpos_of_nonneg_of_nonpos vpos.le y0
    have loss' : (1+p.j*p.l+p.b*p.k+p.a*p.e*p.j*p.k)*x ≤
        p.h*(p.a*p.e-p.b*p.l)*y := by
      linear_combination loss - (1+p.j*p.l)*x0 + (p.b+p.a*p.e*p.j)*(x5-y5)
    nlinarith only [loss',hx,mul_pos (mul_pos hj hl) hx,mul_pos (mul_pos hb hk) hx,
      mul_pos (mul_pos (mul_pos hh hb) hl) hy]
  have second : p.h*y < p.i*z := by
    apply lt_of_mul_lt_mul_left (a := p.c*p.l) _ (by positivity)
    have loss := mul_nonpos_of_nonneg_of_nonpos vpos.le z1
    have loss' : (1+p.j*p.l+p.c*p.l*p.h)*y ≤ p.c*p.l*p.i*z := by
      linear_combination loss - (1+p.j*p.l)*y1 - p.c*(y5-z5)
    nlinarith only [loss',hy,mul_pos (mul_pos hj hl) hy]
  have third : p.i*z < p.j*p.k*x := by
    apply lt_of_mul_lt_mul_left (a := p.e*p.g) _ (by positivity)
    have loss := mul_nonpos_of_nonneg_of_nonpos vpos.le x3
    have loss' : ((1+p.j*p.l)*(1+p.d*p.g)+p.e*p.g*p.i)*z ≤ p.e*p.g*p.j*p.k*x := by
      linear_combination loss - (1+p.j*p.l)*z3 + p.e*p.g*p.j*(z5-x5)
    nlinarith only [loss',hz,mul_pos (mul_pos hd hg) hz,mul_pos (mul_pos hj hl) hz,
      mul_pos (mul_pos (mul_pos hj hl) (mul_pos hd hg)) hz]
  exact (lt_irrefl _) (first.trans (second.trans third))

/-- Faces 53 and 54 are physical. The terminal can be 60, 28, or a mean
of 28 and 29. Its 5-growth may be weakly negative and its species 0 present. -/
theorem exclusion (p : Parameters) (hp : Positive p) (h0 : p.u=0 ∧ p.v=0 ∧ p.t=0)
    (X Y Z : State) (hX : FacePhysical p 53 X) (hY : FacePhysical p 54 Y)
    (x0 : 0 ≤ Z 0) (y0 : Z 1 = 0) (zpos : 0 < Z 3)
    (r2 : growth p Z 2 = 0) (r3 : growth p Z 3 = 0) (r4 : growth p Z 4 = 0)
    (lossX : growth p X 3 ≤ 0) (lossY : growth p Y 0 ≤ 0)
    (lossZ : growth p Z 1 ≤ 0) (rate5 : growth p Z 5 ≤ 0) : False := by
  have Dpos : 0 < D p := by dsimp [D]; positivity [hp.d,hp.e,hp.g,hp.i]
  let det := V p*D p - p.l*p.i*p.e*p.g*p.j
  have detpos : 0 < det := by
    have id : det = (1+p.j*p.l)*(1+p.d*p.g)+p.e*p.g*p.i := by dsimp [det,D,V]; ring
    rw [id]; positivity [hp.d,hp.e,hp.g,hp.i,hp.j,hp.l]
  let delta := (growth p Z 5-p.k*Z 0)/det
  have nonpos : delta ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (rate5.trans (mul_nonneg hp.k.le x0))) detpos.le
  let vz := Z 5 + D p * delta
  let z := Z 3 - p.e*p.g*p.j * delta
  have hz : 0 < z := sub_pos.mpr <| lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos hp.e hp.g) hp.j).le nonpos) zpos
  have Xrows := eliminate p h0 X (hX.resident 2 (by decide)) (hX.resident 4 (by decide))
  have Yrows := eliminate p h0 Y (hY.resident 2 (by decide)) (hY.resident 4 (by decide))
  have Zrows := eliminate p h0 Z r2 r4
  rw [hX.absent 1 (by decide),hX.absent 3 (by decide)] at Xrows
  rw [hY.absent 0 (by decide),hY.absent 3 (by decide)] at Yrows
  rw [y0] at Zrows
  have final1 : f1 p 0 vz ≤ 0 := by
    rw [Zrows.2.1] at lossZ
    dsimp only [f1,vz] at lossZ ⊢
    linarith only [lossZ,mul_nonpos_of_nonneg_of_nonpos (mul_pos hp.c Dpos).le nonpos]
  have final3 : f3 p 0 z vz = 0 := by
    rw [Zrows.2.2.1] at r3
    dsimp only [f3,z,vz] at r3 ⊢
    linear_combination r3
  have final5 : f5 p 0 0 z vz = 0 := by
    have eq : det*delta = growth p Z 5 - p.k * Z 0 := by
      dsimp only [delta]; field_simp [detpos.ne']
    rw [Zrows.2.2.2] at eq
    dsimp only [f5,det] at eq
    dsimp only [f5,z,vz]
    linear_combination -eq
  exact axis_exclusion p hp (X 0) (Y 1) z (X 5) (Y 5) vz
    (hX.positive 0 (by decide)) (hY.positive 1 (by decide)) hz
    (Xrows.1.symm.trans (hX.resident 0 (by decide))) (Yrows.1 ▸ lossY)
    (Yrows.2.1.symm.trans (hY.resident 1 (by decide))) final1
    final3 (Xrows.2.2.1 ▸ lossX)
    (Xrows.2.2.2.symm.trans (hX.resident 5 (by decide)))
    (Yrows.2.2.2.symm.trans (hY.resident 5 (by decide))) final5

end Residual
end
end Maths.SixSpeciesClassification.BulkAveraged4e


namespace Maths.SixSpeciesClassification.Averaged4eRealization
open Maths.Counterexample PositiveEquilibriumNormalization

/-- In original population units, the two guarded source faces force positive
growth of species 5 at the terminal mean. Both source faces have species 5
resident, so a mixture giving the terminal positive weight cannot be saturated. -/
theorem residual_terminal_gain {B : Interaction} (hB : Realizes B) (r q X Y Z : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (hX : ProfileARealization.FacePhysical B r 53 X) (hY : ProfileARealization.FacePhysical B r 54 Y)
    (x0 : 0 ≤ Z 0) (y0 : Z 1 = 0) (zpos : 0 < Z 3)
    (r2 : perCapita B r Z 2 = 0) (r3 : perCapita B r Z 3 = 0) (r4 : perCapita B r Z 4 = 0)
    (lossX : perCapita B r X 3 ≤ 0) (lossY : perCapita B r Y 0 ≤ 0)
    (lossZ : perCapita B r Z 1 ≤ 0) : 0 < perCapita B r Z 5 := by
  by_contra! loss5
  have row (T : State) (i : Fin 6) := original_growth hB r q T hq heq i
  have pos (i : Fin 6) := speed_positive B q (diagonal_negative hB) hq i
  have zero (T : State) (i : Fin 6) (h : perCapita B r T i = 0) :
      BulkAveraged4e.growth (params B q) (coordinates q T) i = 0 := by
    rw [row T i] at h
    exact (mul_eq_zero.mp h).resolve_left (pos i).ne'
  have loss (T : State) (i : Fin 6) (h : perCapita B r T i ≤ 0) :
      BulkAveraged4e.growth (params B q) (coordinates q T) i ≤ 0 := by
    rw [row T i] at h
    exact nonpos_of_mul_nonpos_right h (pos i)
  exact BulkAveraged4e.Residual.exclusion (params B q) (normalized_representation hB q hq).1
    (base_optional_zero hB q hq) _ _ _ (physical hB r q hq heq hX) (physical hB r q hq heq hY)
    ((coordinates_nonnegative_iff q Z hq 0).mpr x0) ((coordinates_zero_iff q Z hq 1).mpr y0)
    ((coordinates_positive_iff q Z hq 3).mpr zpos) (zero Z 2 r2) (zero Z 3 r3) (zero Z 4 r4)
    (loss X 3 lossX) (loss Y 0 lossY) (loss Z 1 lossZ) (loss Z 5 loss5)

end Maths.SixSpeciesClassification.Averaged4eRealization
