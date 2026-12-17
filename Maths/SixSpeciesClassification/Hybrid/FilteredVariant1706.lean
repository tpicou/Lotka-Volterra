import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! A positive rescaling of formal face 60 replaces a normalized average
of faces 56 and 57. Coordinate 2 becomes zero. The only comparisons
needed on other coordinates are 0 and 1, since rows 3, 4, 5 vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredVariant1706
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Magnitudes as in VARIANTS.md. The normalized group x has x1=x2=1.
The formal face y has y0=y1=1. No feasibility bound is required on y2. -/
structure Data where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  x0 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  y2 : ℝ
  y3 : ℝ
  y4 : ℝ
  y5 : ℝ

namespace Data
variable (p : Data)
def L := 1+p.h*(p.j+p.k*p.m)
def A := (p.j+p.k*p.m)*p.g+p.k*p.l
def C := p.l*(1+p.h*p.j)+p.m*p.g
def D := p.m*p.h*p.i
def old0 := p.x0+p.a-p.b*p.x5
def old1 := 1-p.c*p.x4+p.d*p.x5
def new0 := 1+p.a*p.y2-p.b*p.y5
def new1 := 1-p.c*p.y4+p.d*p.y5
end Data

structure Law (p : Data) : Prop where
  a : 0 ≤ p.a
  b : 0 ≤ p.b
  c : 0 ≤ p.c
  d : 0 ≤ p.d
  e : 0 ≤ p.e
  f : 0 ≤ p.f
  g : 0 ≤ p.g
  h : 0 ≤ p.h
  i : 0 ≤ p.i
  j : 0 ≤ p.j
  k : 0 ≤ p.k
  l : 0 ≤ p.l
  m : 0 ≤ p.m
  upper : p.x0 ≤ 1
  loss : p.old1 < 0
  mean2 : 1 ≤ p.e*p.x0+p.f*p.x5
  x3 : p.x3 = p.g+p.h*p.x4
  x4 : p.x4 = -p.i-p.j*p.x3-p.k*p.x5
  x5 : p.x5 = p.l+p.m*p.x3
  y2 : p.y2 = p.e+p.f*p.y5
  y3 : p.y3 = p.g+p.h*p.y4
  y4 : p.y4 = -p.i*p.y2-p.j*p.y3-p.k*p.y5
  y5 : p.y5 = p.l+p.m*p.y3

namespace Law
variable {p : Data} (r : Law p)
include r

theorem Lpos : 0 < p.L :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.h (add_nonneg r.j (mul_nonneg r.k r.m)))

theorem Anonneg : 0 ≤ p.A :=
  add_nonneg (mul_nonneg (add_nonneg r.j (mul_nonneg r.k r.m)) r.g) (mul_nonneg r.k r.l)

theorem Cnonneg : 0 ≤ p.C :=
  add_nonneg (mul_nonneg r.l (add_nonneg zero_le_one (mul_nonneg r.h r.j))) (mul_nonneg r.m r.g)

theorem Dnonneg : 0 ≤ p.D :=
  mul_nonneg (mul_nonneg r.m r.h) r.i

theorem rows4 : p.L*p.x4 = -p.A-p.i ∧ p.L*p.y4 = -p.A-p.i*p.y2 := by
  have h := r.x4
  have k := r.y4
  rw [r.x5,r.x3] at h
  rw [r.y5,r.y3] at k
  unfold Data.L Data.A
  exact ⟨by linarith only [h], by linarith only [k]⟩

theorem rows5 : p.L*p.x5 = p.C-p.D ∧ p.L*p.y5 = p.C-p.D*p.y2 := by
  have h := congrArg (fun v : ℝ => p.m*p.h*v) r.rows4.1
  have k := congrArg (fun v : ℝ => p.m*p.h*v) r.rows4.2
  rw [r.x5,r.x3,r.y5,r.y3]
  unfold Data.L Data.A at h k
  unfold Data.L Data.C Data.D
  exact ⟨by linarith only [h], by linarith only [k]⟩

theorem xneg : p.x5 < 0 := by
  have x4 : p.x4 ≤ 0 := by
    apply le_of_mul_le_mul_left _ r.Lpos
    linarith only [r.rows4.1,r.Anonneg,r.i]
  have k := r.loss
  unfold Data.old1 at k
  by_contra! bad
  linarith only [k,mul_nonneg r.d bad,mul_nonpos_of_nonneg_of_nonpos r.c x4]

theorem lower : 1 ≤ p.e+p.f*p.x5 := by
  linarith only [r.mean2,mul_le_mul_of_nonneg_left r.upper r.e]

theorem ylower : 1 ≤ p.y2 := by
  by_contra! bad
  have lead : p.x5 ≤ p.y5 := by
    apply le_of_mul_le_mul_left _ r.Lpos
    linarith only [r.rows5.1,r.rows5.2,mul_le_mul_of_nonneg_left bad.le r.Dnonneg]
  linarith only [bad,r.y2,r.lower,mul_le_mul_of_nonneg_left lead r.f]

theorem compare5 : p.y5 ≤ p.y2*p.x5 := by
  apply le_of_mul_le_mul_left _ r.Lpos
  linarith only [r.rows5.2,congrArg (fun v : ℝ => p.y2*v) r.rows5.1,
    mul_le_mul_of_nonneg_right r.ylower r.Cnonneg]

theorem yneg : p.y5 < 0 :=
  lt_of_le_of_lt r.compare5 (mul_neg_of_pos_of_neg (lt_of_lt_of_le one_pos r.ylower) r.xneg)

theorem scale : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ*p.y2 ≤ 1 ∧ ρ*p.y5 = p.x5 := by
  let ρ := p.x5/p.y5
  have pos : 0 < ρ := div_pos_of_neg_of_neg r.xneg r.yneg
  have eq : ρ*p.y5 = p.x5 := div_mul_cancel₀ _ r.yneg.ne
  have prod : ρ*p.y2 ≤ 1 := by
    by_contra! bad
    linarith only [mul_lt_mul_of_neg_right bad r.xneg,
      mul_le_mul_of_nonneg_left r.compare5 pos.le,eq]
  exact ⟨ρ,pos,by linarith only [prod,mul_le_mul_of_nonneg_left r.ylower pos.le],prod,eq⟩

theorem replace :
    1 ≤ p.y2 ∧ p.y5 < 1 ∧ 0 < p.new0 ∧ p.new1 < 0 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ*p.new0 ≤ p.old0 ∧ ρ*p.new1 ≤ p.old1 := by
  obtain ⟨ρ,pos,small,prod,eq⟩ := r.scale
  have c4 : p.x4 ≤ ρ*p.y4 := by
    apply le_of_mul_le_mul_left _ r.Lpos
    linarith only [r.rows4.1,congrArg (fun v : ℝ => ρ*v) r.rows4.2,
      mul_le_mul_of_nonneg_left small r.Anonneg,mul_le_mul_of_nonneg_left prod r.i]
  have c1 : ρ*p.new1 ≤ p.old1 := by
    unfold Data.new1 Data.old1
    linarith only [small,mul_le_mul_of_nonneg_left c4 r.c,congrArg (fun v : ℝ => p.d*v) eq]
  have loss : p.new1 < 0 := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [c1,r.loss]
  have ep : 0 < p.e := by
    linarith only [r.lower,mul_nonpos_of_nonneg_of_nonpos r.f r.xneg.le]
  have bound : ρ ≤ p.x0 := by
    apply le_of_mul_le_mul_left _ ep
    linarith only [prod,r.mean2,congrArg (fun v : ℝ => ρ*v) r.y2,
      congrArg (fun v : ℝ => p.f*v) eq]
  have c0 : ρ*p.new0 ≤ p.old0 := by
    unfold Data.new0 Data.old0
    linarith only [bound,mul_le_mul_of_nonneg_left prod r.a,congrArg (fun v : ℝ => p.b*v) eq]
  have gain : 0 < p.new0 := by
    unfold Data.new0
    linarith only [mul_nonneg r.a (zero_le_one.trans r.ylower),
      mul_nonpos_of_nonneg_of_nonpos r.b r.yneg.le]
  exact ⟨r.ylower,r.yneg.trans one_pos,gain,loss,ρ,pos,small,c0,c1⟩

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.Lpos, ``Law.Anonneg, ``Law.Cnonneg, ``Law.Dnonneg, ``Law.rows4, ``Law.rows5, ``Law.xneg, ``Law.lower, ``Law.ylower, ``Law.compare5, ``Law.yneg, ``Law.scale, ``Law.replace] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredVariant1706
