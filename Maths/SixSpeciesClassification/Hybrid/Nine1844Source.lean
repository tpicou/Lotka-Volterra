import Maths.SixSpeciesClassification.Hybrid.Nine1844Tail

/-! At least one of faces 3 and 11 has positive mass. Face 11 precludes
both faces 3 and 7. Each alternative gives the same weighted inequalities
with a different positive source contribution. -/
namespace Maths.SixSpeciesClassification.Hybrid.Nine1844
noncomputable section
set_option maxHeartbeats 4000000

structure Source (s : Data) where
  u : ℝ
  pop : ℝ
  rho : ℝ
  E : ℝ
  h : ℝ
  C : ℝ
  A : ℝ
  S : ℝ
  sourceQ : ℝ
  residual : ℝ
  uPos : 0 < u
  popPos : 0 < pop
  rhoPos : 0 < rho
  hPos : 0 < h
  C0 : 0 ≤ C
  Apos : 0 < A
  nonneg : 0 ≤ sourceQ
  residualPos : 0 < s.y → 0 < residual
  dominance : s.i + s.m < s.h
  middle : 0 < s.gamma → 0 < s.I ∧ 0 < s.a * s.I - s.H
  difference : s.c * (s.x - u) - s.F = pop + s.p * (rho + s.X)
  gain : E - h * s.f * (rho + s.X) = sourceQ * (s.x - u) + residual
  sum : s.G + C = s.j * (rho + s.X)
  row2 : A ≤ s.M * s.omega + s.M2 * s.w2
  row5 : s.J * s.gamma ≤ s.D * (S + s.beta)
  row4 : s.G * s.beta ≤ C * S
  source : E * S ≤ h * A

namespace Law
variable {s : Data} (r : Law s)
include r

theorem source_present : 0 < s.alpha ∨ 0 < s.lam := by
  by_contra! bad
  have za := le_antisymm bad.1 r.alpha0
  have zl := le_antisymm bad.2 r.lam0
  have ze : s.eta = 0 := by
    have q := r.row3
    rw [za, mul_zero] at q
    refine le_antisymm ?_ r.eta0
    by_contra! h
    exact (mul_pos r.Epos h).not_ge q
  have zb : s.beta = 0 := by
    have q := r.row4
    simp only [za, ze, zl, add_zero, mul_zero] at q
    refine le_antisymm ?_ r.beta0
    by_contra! h
    exact (mul_pos r.Gpos h).not_ge q
  have zg : s.gamma = 0 := by
    have q := r.row5
    simp only [za, ze, zl, zb, add_zero, mul_zero] at q
    refine le_antisymm ?_ r.gamma0
    by_contra! h
    exact (mul_pos r.Jpos h).not_ge q
  have ho : 0 < s.W := by
    unfold Data.W Data.omega
    linarith only [r.mass, za, ze, zl, zb, zg]
  have hm : 0 ≤ s.M * s.omega + s.M2 * s.w2 := by
    have q := r.row2
    rw [za, zl, mul_zero, mul_zero, add_zero] at q
    exact q
  exact r.no_terminal_only ho hm zb zg

theorem eleven_alone (hl : 0 < s.lam) : s.alpha = 0 ∧ s.eta = 0 := by
  have gap : 0 ≤ s.theta - s.theta1 := by
    have eq : s.D0 * (s.theta - s.theta1) = (s.b + s.a * s.p) * (1 - s.sigma) := by
      have hr := congrArg (fun z : ℝ => s.a * z) r.eqR
      have hr1 := congrArg (fun z : ℝ => s.a * z) r.eqR1
      unfold Data.D0 Data.theta Data.theta1
      linarith only [r.eqU, r.eqU1, hr, hr1]
    apply nonneg_of_mul_nonneg_right _ r.D0pos
    rw [eq]
    exact mul_nonneg (add_nonneg r.b0 (mul_nonneg r.a0 r.p0)) (r.face11 hl).2.2.le
  have bv : s.Bv < 0 := by
    unfold Data.Bv
    linarith only [r.eqSigma, (r.face11 hl).2.2, mul_nonneg r.g0 gap]
  have za : s.alpha = 0 := by
    refine le_antisymm ?_ r.alpha0
    by_contra! bad
    exact (mul_neg_of_neg_of_pos bv bad).not_ge
      ((mul_nonneg r.Epos.le r.eta0).trans r.row3)
  refine ⟨za, le_antisymm ?_ r.eta0⟩
  by_contra! bad
  have q := r.row3
  rw [za, mul_zero] at q
  exact (mul_pos r.Epos bad).not_ge q

/-- The gain of species 0 at mask 30 strengthens the middle bound. -/
theorem middle (u pop rho : ℝ) (hu : 0 < u) (hr : 0 < pop)
    (hy : 0 < rho + s.Y) (h4 : 0 < s.x4)
    (eq : s.I = pop + s.c * u + s.p * (rho + s.Y) + s.q * s.x4)
    (eq0 : u = 1 + s.a * (pop - 1) - s.b * rho - s.ell) :
    0 < s.I ∧ 0 < s.a * s.I - s.H := by
  refine ⟨RowOneExtension.middle_input_positive s.I pop s.c u s.p rho s.Y s.q s.x4
    hr r.c0 hu r.p0 hy r.q0 h4 eq, ?_⟩
  have h : s.a * s.I - s.H =
      s.D0 * u + (s.b + s.a * s.p) * (rho + s.Y) + s.a * s.q * s.x4 := by
    unfold Data.H Data.D0
    linarith only [eq0, congrArg (fun z : ℝ => s.a * z) eq]
  rw [h]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos r.D0pos hu)
      (mul_nonneg (add_nonneg r.b0 (mul_nonneg r.a0 r.p0)) hy.le))
    (mul_nonneg (mul_nonneg r.a0 r.q0) h4.le)

theorem from_three (ha : 0 < s.alpha) : Nonempty (Source s) := by
  obtain ⟨hu,hr⟩ := r.face3 ha
  have zl : s.lam = 0 := by
    refine le_antisymm ?_ r.lam0
    by_contra! bad
    exact ha.ne' (r.eleven_alone bad).1
  have bv := nonneg_of_mul_nonneg_left ((mul_nonneg r.Epos.le r.eta0).trans r.row3) ha
  have dom : s.i + s.m < s.h := by
    unfold Data.Bv at bv
    linarith only [bv, mul_nonneg r.g0 r.theta0]
  have hh := (add_nonneg r.i0 r.m0).trans_lt dom
  have c4 := r.row4
  rw [zl, mul_zero, add_zero] at c4
  have hc := nonneg_of_mul_nonneg_left ((mul_nonneg r.Gpos.le r.beta0).trans c4)
    (add_pos_of_pos_of_nonneg ha r.eta0)
  refine ⟨⟨s.u,s.r,1,s.E,s.h,s.C,s.A * s.alpha,s.alpha + s.eta,s.Q,1 + s.X,
    hu,hr,zero_lt_one,hh,hc,mul_pos r.Apos ha,r.Q0,
    fun _ => add_pos_of_pos_of_nonneg zero_lt_one r.X0,dom,?_,?_,?_,?_,?_,?_,c4,?_⟩⟩
  · intro hg
    obtain ⟨hy,h4⟩ := r.face28 hg
    apply r.middle s.u s.r 1 hu hr hy h4
    · unfold Data.I
      linarith only [r.eqR]
    · simpa only [mul_one] using r.eqU
  · unfold Data.F
    linarith only [r.eqR]
  · have eq := r.eqX
    rw [Eeq]
    unfold Data.L Data.theta
    unfold Data.L at eq
    linarith only [eq]
  · unfold Data.G Data.C
    ring
  · simpa only [zl, mul_zero, add_zero] using r.row2
  · simpa only [zl, add_zero] using r.row5
  · have identity : (s.E + s.Bv) * s.alpha = s.h * s.A * s.alpha := by
      unfold Data.E
      ring
    linarith only [identity, r.row3]

theorem from_eleven (hl : 0 < s.lam) : Nonempty (Source s) := by
  obtain ⟨hu,hr,_⟩ := r.face11 hl
  obtain ⟨za,ze⟩ := r.eleven_alone hl
  have c4 := r.row4
  simp only [za, ze, add_zero, mul_zero, zero_add] at c4
  have hc := nonneg_of_mul_nonneg_left ((mul_nonneg r.Gpos.le r.beta0).trans c4) hl
  have hs : 0 < s.sigma := by
    unfold Data.C1 at hc
    exact pos_of_mul_pos_right (by linarith only [hc, r.k0] : 0 < s.j * s.sigma) r.j0
  have ht : 0 ≤ s.theta1 := by
    apply nonneg_of_mul_nonneg_right _ r.D0pos
    rw [r.theta1_formula]
    exact add_nonneg (add_nonneg
      (mul_nonneg (add_nonneg r.b0 (mul_nonneg r.a0 r.p0)) hs.le) r.ell0)
      (mul_nonneg r.a0 (add_nonneg r.t0 r.q0))
  have dom : s.i + s.m < s.h := by
    linarith only [r.eqSigma, hs, mul_nonneg r.g0 ht]
  have hh := (add_nonneg r.i0 r.m0).trans_lt dom
  have a1 : 0 < s.A1 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.f0 hs.le))
      (mul_nonneg r.d0 ht)
  refine ⟨⟨s.u1,s.r1,s.sigma,s.A1,1,s.C1,s.A1 * s.lam,s.lam,s.d,s.y,
    hu,hr,hs,zero_lt_one,hc,mul_pos a1 hl,r.d0,
    fun h => h,dom,?_,?_,?_,?_,?_,?_,c4,?_⟩⟩
  · intro hg
    have identity : s.D2 * (s.sigma + s.Y) = s.h * s.A1 + s.Q * s.u1 + s.i * s.C1 := by
      have eq := r.eqY
      have h := r.eqSigma
      unfold Data.D2 Data.L Data.A1 Data.C1 Data.Q Data.theta1
      unfold Data.D2 Data.L Data.Q at eq
      unfold Data.theta1 at h
      linarith only [eq, h]
    have hsY := RowOneExtension.source_eleven_population_sum s.D2 s.sigma s.Y s.h s.A1
      s.Q s.u1 s.i s.C1 r.D2pos hh a1 r.Q0 hu r.i0 hc identity
    refine r.middle s.u1 s.r1 s.sigma hu hr hsY (r.face28 hg).2 ?_ r.eqU1
    unfold Data.I
    linarith only [r.eqR1]
  · unfold Data.F
    linarith only [r.eqR1]
  · unfold Data.A1 Data.theta1
    linarith only [r.eqY2]
  · unfold Data.G Data.C1
    ring
  · simpa only [za, mul_zero, zero_add] using r.row2
  · simpa only [za, ze, zero_add] using r.row5
  · rw [one_mul]

theorem source : Nonempty (Source s) := r.source_present.elim r.from_three r.from_eleven

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.source_present, ``Law.eleven_alone, ``Law.middle, ``Law.from_three, ``Law.from_eleven, ``Law.source] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nine1844
