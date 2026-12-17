import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Replace the normalized 50/58 average by a positive multiple of
formal face 54. Compare coordinates 0 and 3. Coordinate 2 becomes
zero, while coordinates 1, 4, 5 already vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredVariant1723
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- The normalized group x has x0=x2=1. Formal face y has y0=y3=1.
No upper bound on y2 is assumed. -/
structure Data where
  a : ℝ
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
  o : ℝ
  x1 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  y1 : ℝ
  y2 : ℝ
  y4 : ℝ
  y5 : ℝ

namespace Data
variable (p : Data)
def K := 1+p.l*p.d+p.l*p.c*p.k
def J := p.l*p.c*p.j-p.m
def V := p.K+p.f*p.l*p.c*p.i
def old0 := 1-p.a
def old3 := p.x3-p.g*p.x1-p.h*p.x4
def new0 := 1-p.a*p.y2
def new3 := 1-p.g*p.y1-p.h*p.y4
end Data

/-- Face 50 contributes x3=1. Only the occupied part of 58 needs
resident equations and feasibility. The weights need not sum to one. -/
theorem average {p : Data} {w v z1 z3 z4 z5 : ℝ}
    (c : 0 ≤ p.c) (d : 0 ≤ p.d) (g : 0 ≤ p.g) (h : 0 ≤ p.h)
    (i : 0 ≤ p.i) (j : 0 ≤ p.j) (k : 0 ≤ p.k) (l : 0 ≤ p.l)
    (m : 0 ≤ p.m) (o : 0 ≤ p.o)
    (pos : 0 < w) (nn : 0 ≤ v)
    (avg : (w+v)*p.x3 = w+v*z3)
    (face : 0 < v → z3 < 1 ∧ z1 = p.c*z4-p.d*z5 ∧ z3 = p.g*z1+p.h*z4 ∧
      z4 = p.o+p.i-p.j*z3-p.k*z5 ∧ z5 = p.l*z1+p.m*z3) :
    0 < p.x3 ∧ p.x3 ≤ 1 := by
  have mass := add_pos_of_pos_of_nonneg pos nn
  have bounds : 0 ≤ v*z3 ∧ v*z3 ≤ v := by
    rcases nn.eq_or_lt with zero | pv
    · rw [← zero,zero_mul]
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨up,h1,h3,h4,h5⟩ := face pv
    have hp : 0 ≤ z3 := by
      by_contra! bad
      have p4 : 0 ≤ z4 := by
        by_contra! neg4
        have b4 : z4 < 0 := neg4
        have p5 : 0 < z5 := by
          by_contra! n5
          linarith only [h4,b4,o,i,mul_nonpos_of_nonneg_of_nonpos j bad.le,
            mul_nonpos_of_nonneg_of_nonpos k n5]
        have n1 : z1 ≤ 0 := by
          linarith only [h1,mul_nonpos_of_nonneg_of_nonpos c b4.le,mul_nonneg d p5.le]
        linarith only [h5,p5,mul_nonpos_of_nonneg_of_nonpos l n1,
          mul_nonpos_of_nonneg_of_nonpos m bad.le]
      have p1 : 0 ≤ z1 := by
        by_contra! neg1
        have n5 : z5 ≤ 0 := by
          linarith only [h5,mul_nonpos_of_nonneg_of_nonpos l neg1.le,
            mul_nonpos_of_nonneg_of_nonpos m bad.le]
        linarith only [h1,neg1,mul_nonneg c p4,mul_nonpos_of_nonneg_of_nonpos d n5]
      linarith only [h3,bad,mul_nonneg g p1,mul_nonneg h p4]
    exact ⟨mul_nonneg nn hp,by linarith only [mul_le_mul_of_nonneg_left up.le nn]⟩
  constructor
  · apply pos_of_mul_pos_right _ mass.le
    linarith only [avg,bounds.1,pos]
  · apply le_of_mul_le_mul_left _ mass
    linarith only [avg,bounds.2]

structure Law (p : Data) : Prop where
  a : 0 ≤ p.a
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
  o : 0 ≤ p.o
  pos : 0 < p.x3
  upper : p.x3 ≤ 1
  loss : p.old0 < 0
  mean2 : p.e+1+p.f*p.x5 ≤ 0
  x1 : p.x1 = p.c*p.x4-p.d*p.x5
  x4 : p.x4 = p.o+p.i-p.j*p.x3-p.k*p.x5
  x5 : p.x5 = p.l*p.x1+p.m*p.x3
  y1 : p.y1 = p.c*p.y4-p.d*p.y5
  y2 : p.e+p.y2+p.f*p.y5 = 0
  y4 : p.y4 = p.o+p.i*p.y2-p.j-p.k*p.y5
  y5 : p.y5 = p.l*p.y1+p.m

namespace Law
variable {p : Data} (r : Law p)
include r

theorem Kpos : 0 < p.K :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (mul_nonneg r.l r.d))
    (mul_nonneg (mul_nonneg r.l r.c) r.k)

theorem Vpos : 0 < p.V :=
  add_pos_of_pos_of_nonneg r.Kpos (mul_nonneg (mul_nonneg (mul_nonneg r.f r.l) r.c) r.i)

theorem rows5 :
    p.K*p.x5 = p.l*p.c*(p.o+p.i)-p.J*p.x3 ∧ p.K*p.y5 = p.l*p.c*(p.o+p.i*p.y2)-p.J := by
  have h := r.x5
  have g := r.y5
  rw [r.x1,r.x4] at h
  rw [r.y1,r.y4] at g
  unfold Data.K Data.J
  exact ⟨by linarith only [h],by linarith only [g]⟩

theorem xneg : p.x5 < 0 := by
  by_contra! bad
  linarith only [r.mean2,r.e,mul_nonneg r.f bad]

theorem signs : 0 < p.f ∧ 0 < p.l ∧ 0 < p.c := by
  have f : 0 < p.f := by
    by_contra! bad
    linarith only [r.mean2,r.e,mul_nonneg_of_nonpos_of_nonpos bad r.xneg.le]
  have x1 : p.x1 < 0 := by
    by_contra! bad
    linarith only [r.x5,r.xneg,mul_nonneg r.l bad,mul_nonneg r.m r.pos.le]
  have l : 0 < p.l := by
    by_contra! bad
    linarith only [r.x5,r.xneg,mul_nonneg_of_nonpos_of_nonpos bad x1.le,mul_nonneg r.m r.pos.le]
  have c : 0 < p.c := by
    rcases r.c.eq_or_lt with z | h
    · have h := r.x1
      rw [← z,zero_mul] at h
      linarith only [h,x1,mul_nonpos_of_nonneg_of_nonpos r.d r.xneg.le]
    exact h
  exact ⟨f,l,c⟩

theorem Jpos : 0 < p.J := by
  by_contra! bad
  linarith only [r.rows5.1,mul_neg_of_pos_of_neg r.Kpos r.xneg,
    mul_nonneg (mul_nonneg r.l r.c) (add_nonneg r.o r.i),
    mul_nonpos_of_nonpos_of_nonneg bad r.pos.le]

theorem ylower : 1 ≤ p.y2 := by
  apply le_of_mul_le_mul_left _ r.Vpos
  unfold Data.V
  linarith only [congrArg (fun v : ℝ => p.K*v) r.y2,
    mul_nonpos_of_nonneg_of_nonpos r.Kpos.le r.mean2,
    congrArg (fun v : ℝ => p.f*v) r.rows5.1,
    congrArg (fun v : ℝ => p.f*v) r.rows5.2,
    mul_le_mul_of_nonneg_left r.upper (mul_nonneg r.f r.Jpos.le)]

theorem yneg : p.y5 < 0 ∧ p.y1 < 0 ∧ p.y4 < 0 := by
  have y5 : p.y5 < 0 := by
    by_contra! bad
    linarith only [r.y2,r.e,r.ylower,mul_nonneg r.f bad]
  have y1 : p.y1 < 0 := by
    by_contra! bad
    linarith only [r.y5,r.m,y5,mul_nonneg r.l bad]
  have y4 : p.y4 < 0 := by
    by_contra! bad
    linarith only [r.y1,y1,mul_nonneg r.c bad,mul_nonpos_of_nonneg_of_nonpos r.d y5.le]
  exact ⟨y5,y1,y4⟩

theorem scale : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ*p.y2 = 1 := by
  have pos := lt_of_lt_of_le one_pos r.ylower
  have eq := inv_mul_cancel₀ pos.ne'
  have hp := inv_pos.mpr pos
  exact ⟨p.y2⁻¹,hp,by linarith only [eq,mul_le_mul_of_nonneg_left r.ylower hp.le],eq⟩

theorem replace :
    1 ≤ p.y2 ∧ p.y5 < 1 ∧ 0 < p.new3 ∧ p.new0 < 0 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ*p.new0 ≤ p.old0 ∧ ρ*p.new3 ≤ p.old3 := by
  obtain ⟨ρ,pos,small,eq⟩ := r.scale
  have c5 : p.x5 ≤ ρ*p.y5 := by
    apply le_of_mul_le_mul_left _ r.signs.1
    linarith only [r.mean2,congrArg (fun v : ℝ => ρ*v) r.y2,eq,
      mul_le_mul_of_nonneg_left small r.e]
  have c3 : ρ ≤ p.x3 := by
    apply le_of_mul_le_mul_left _ r.Jpos
    linarith only [r.rows5.1,congrArg (fun v : ℝ => ρ*v) r.rows5.2,
      mul_le_mul_of_nonneg_left small (mul_nonneg (mul_nonneg r.l r.c) r.o),
      mul_le_mul_of_nonneg_left c5 r.Kpos.le,congrArg (fun v : ℝ => p.l*p.c*p.i*v) eq]
  have c1 : p.x1 ≤ ρ*p.y1 := by
    apply le_of_mul_le_mul_left _ r.signs.2.1
    linarith only [r.x5,congrArg (fun v : ℝ => ρ*v) r.y5,c5,mul_le_mul_of_nonneg_left c3 r.m]
  have c4 : p.x4 ≤ ρ*p.y4 := by
    apply le_of_mul_le_mul_left _ r.signs.2.2
    linarith only [r.x1,congrArg (fun v : ℝ => ρ*v) r.y1,c1,mul_le_mul_of_nonneg_left c5 r.d]
  have gain : 0 < p.new3 := by
    unfold Data.new3
    linarith only [mul_nonpos_of_nonneg_of_nonpos r.g r.yneg.2.1.le,
      mul_nonpos_of_nonneg_of_nonpos r.h r.yneg.2.2.le]
  have loss : p.new0 < 0 := by
    have neg := r.loss
    unfold Data.old0 at neg
    unfold Data.new0
    linarith only [neg,mul_le_mul_of_nonneg_left r.ylower r.a]
  have g0 : ρ*p.new0 ≤ p.old0 := by
    unfold Data.old0 Data.new0
    linarith only [small,congrArg (fun v : ℝ => p.a*v) eq]
  have g3 : ρ*p.new3 ≤ p.old3 := by
    unfold Data.old3 Data.new3
    linarith only [c3,mul_le_mul_of_nonneg_left c1 r.g,mul_le_mul_of_nonneg_left c4 r.h]
  exact ⟨r.ylower,r.yneg.1.trans one_pos,gain,loss,ρ,pos,small,g0,g3⟩

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``average, ``Law.Kpos, ``Law.Vpos, ``Law.rows5, ``Law.xneg, ``Law.signs, ``Law.Jpos, ``Law.ylower, ``Law.yneg, ``Law.scale, ``Law.replace] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredVariant1723
