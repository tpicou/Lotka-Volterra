import Maths.SixSpeciesClassification.Hybrid.EightLaw368

/-! Bounds for A = {6,22,38} when its weighted x-coordinate is negative.
The sum of the fifth growth inequalities on A suffices. No coefficient
or individual weight is required to be strictly positive. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eight
noncomputable section
set_option maxHeartbeats 4000000

variable {d : Data} {δ : ℝ}

theorem a_order368 (r : Law368 d δ) (hv : d.v38 ≤ 1) : d.x6 ≤ d.x38 := by
  have c : 0 < 1+d.b*d.f :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.b0 r.f0)
  apply le_of_mul_le_mul_left _ c
  rw [r.a6,r.a38]
  linarith only [mul_le_mul_of_nonneg_left hv r.k0]

/-- If HA were nonpositive, VA would also be nonpositive. The first
term on the right of the balance identity below is then strictly
positive, since some weight must lie on masks 6 or 22. -/
theorem a_height368 (r : Law368 d δ) (ha : d.XA < 0) : 0 < d.HA := by
  have hn := add_nonneg r.n0 (mul_nonneg r.h0 r.f0)
  by_contra! bad
  have hv : d.VA ≤ 0 := by
    linarith only [r.sum5, mul_nonpos_of_nonneg_of_nonpos hn ha.le,
      mul_nonneg r.s0 r.A0, mul_nonpos_of_nonneg_of_nonpos r.p0 bad]
  have live : 0 < d.w6+d.w22 := by
    by_contra! none
    have z6 : d.w6 = 0 := by linarith only [r.w60,r.w220,none]
    have z22 : d.w22 = 0 := by linarith only [r.w60,r.w220,none]
    have z38 : d.w38 = 0 := by
      have h : d.w38 ≤ 0 := by simpa [Data.HA,z6,z22] using bad
      exact le_antisymm h r.w380
    simp [Data.XA,z6,z22,z38] at ha
  have v : d.v38 ≤ 0 := by
    by_contra! pos
    exact (not_le_of_gt (add_pos_of_pos_of_nonneg live (mul_nonneg r.w380 pos.le))) hv
  have xy := a_order368 r (v.trans zero_le_one)
  have strict : 0 < 1-d.v38 + (d.n+d.h*d.f)*(d.x38-d.x6) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_lt v zero_lt_one))
      (mul_nonneg hn (sub_nonneg.mpr xy))
  have balance :
      d.VA-(d.n+d.h*d.f)*d.XA+d.s*d.wA-d.p*d.HA =
        (d.w6+d.w22)*(1-d.v38+(d.n+d.h*d.f)*(d.x38-d.x6)) + d.p*(d.wA-d.HA) := by
    rw [Data.VA,Data.XA,Data.wA,r.v38]
    ring
  have bound := r.sum5
  rw [balance] at bound
  exact (not_le_of_gt (add_pos_of_pos_of_nonneg (mul_pos live strict)
    (mul_nonneg r.p0 (sub_nonneg.mpr (bad.trans r.A0))))) bound

theorem a_bounds368 (r : Law368 d δ) (ha : d.XA < 0) :
    0 < d.HA ∧ d.VA ≤ (d.p-d.s)*d.wA := by
  refine ⟨a_height368 r ha,?_⟩
  have hn := add_nonneg r.n0 (mul_nonneg r.h0 r.f0)
  rcases le_or_gt d.HA d.wA with small | large
  · rw [sub_mul]
    linarith only [r.sum5, mul_nonpos_of_nonneg_of_nonpos hn ha.le,
      mul_le_mul_of_nonneg_left small r.p0]
  have pos : 0 < d.x6 := by
    by_contra! bad
    have h : d.t*d.x6-d.m ≤ 1 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos r.t0 bad, r.m0]
    have bound := mul_le_mul_of_nonneg_left h r.w220
    rw [Data.HA,Data.wA] at large
    linarith only [bound,large]
  have hw := add_nonneg r.w60 r.w220
  have neg : d.x38 < 0 := by
    by_contra! bad
    exact (not_lt_of_ge (add_nonneg (mul_nonneg hw pos.le) (mul_nonneg r.w380 bad))) ha
  have bigger : 1 < d.v38 := by
    by_contra! bad
    exact (not_le_of_gt (neg.trans pos)) (a_order368 r bad)
  have v : d.v38 ≤ d.p-d.s := by
    linarith only [r.v38, mul_nonpos_of_nonneg_of_nonpos hn neg.le]
  have first := mul_le_mul_of_nonneg_right (bigger.le.trans v) hw
  rw [one_mul] at first
  rw [Data.VA,Data.wA,mul_add,mul_comm d.w38 d.v38]
  exact add_le_add first (mul_le_mul_of_nonneg_right v r.w380)

open Lean Elab Command in
run_cmd do
  for decl in #[``a_order368, ``a_height368, ``a_bounds368] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eight
